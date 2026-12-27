import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Proof of OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H3 of Erdős Problem 1062 (Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

namespace Erdos1062Closure
open scoped Classical
abbrev QRat:=Int×Nat
abbrev NRat:=Nat×Nat
def qLe (x y:QRat):Bool:=decide (x.1 * (y.2:Int) ≤ y.1 * (x.2:Int))
def qLt (x y:QRat):Bool:=decide (x.1 * (y.2:Int) < y.1 * (x.2:Int))
def qEq (x y:QRat):Bool:=decide (x.1 * (y.2:Int)=y.1 * (x.2:Int))
def qAdd (x y:QRat):QRat :=
  if x.1 == 0 then y
  else if y.1 == 0 then x
  else if x.2 == y.2 then (x.1 + y.1,x.2)
  else if x.2 % y.2 == 0 then (x.1 + y.1 * (x.2 / y.2:Nat),x.2)
  else if y.2 % x.2 == 0 then (x.1 * (y.2 / x.2:Nat) + y.1,y.2)
  else (x.1 * y.2 + y.1 * x.2,x.2 * y.2)
def qSub (x y:QRat):QRat :=
  if y.1 == 0 then x
  else if x.2 == y.2 then (x.1 - y.1,x.2)
  else if x.2 % y.2 == 0 then (x.1 - y.1 * (x.2 / y.2:Nat),x.2)
  else if y.2 % x.2 == 0 then (x.1 * (y.2 / x.2:Nat) - y.1,y.2)
  else (x.1 * y.2 - y.1 * x.2,x.2 * y.2)
def qMul (x y:QRat):QRat :=
  if x.1 == 0 || y.1 == 0 then (0,1)
  else if x.2 == 1 && y.2 == 1 then (x.1 * y.1,1)
  else (x.1 * y.1,x.2 * y.2)
def qNeg (x:QRat):QRat:=(-x.1,x.2)
def nLe (x y:NRat):Bool:=Nat.ble (x.1 * y.2) (y.1 * x.2)
def nLt (x y:NRat):Bool:=Nat.ble (x.1 * y.2 + 1) (y.1 * x.2)
def nMax (x y:NRat):NRat:=if nLe x y then y else x
def nMin (x y:NRat):NRat:=if nLe x y then x else y
def nMul (x y:NRat):NRat :=
  if x.1 == 0 || y.1 == 0 then (0,1)
  else if x.2 == 1 && y.2 == 1 then (x.1 * y.1,1)
  else (x.1 * y.1,x.2 * y.2)
def toNRat (q:QRat):NRat:=(q.1.toNat,q.2)
structure Info4 where
  a4:Int
  p4:Bool
  a4p:Int
  q4:Bool
structure Info3 where
  b3:Int
  d3:Bool
  b3p:Int
  q3:Bool
def nodeIdx (ij:Nat×Nat):Nat :=
  let s:=ij.1 + ij.2
  2 + s * (s + 1) / 2 + ij.1
def allNodes:List (Nat×Nat) :=
  [(0,0),(0,1),(1,0),(0,2),(1,1),(2,0),
   (0,3),(1,2),(2,1),(3,0),(0,4),(1,3),(2,2),(3,1),(4,0),
   (0,5),(1,4),(2,3),(3,2),(4,1),(5,0)]
def leavesOrder:List (Nat×Nat) :=
  [(0,5),(1,4),(2,3),(3,2),(4,1),(5,0)]
def internalOrder:List (Nat×Nat) :=
  [(0,4),(1,3),(2,2),(3,1),(4,0),
   (0,3),(1,2),(2,1),(3,0),
   (0,2),(1,1),(2,0),
   (0,1),(1,0)]
def fullOrder:List (Nat×Nat):=leavesOrder++internalOrder
def vNode (ij:Nat×Nat):QRat:=(1,5 ^ ij.1 * 7 ^ ij.2)
def pow4Z (a:Int):QRat :=
  if 0 ≤ a then ((4:Int) ^ a.toNat,1) else (1,4 ^ (-a).toNat)
def pow3Z (b:Int):QRat :=
  if 0 ≤ b then ((3:Int) ^ b.toNat,1) else (1,3 ^ (-b).toNat)
def listGetD {α:Type} (l:List α) (n:Nat) (d:α):α :=
  match l,n with
  | [],_ => d
  | x :: _,0 => x
  | _ :: xs,k + 1 => listGetD xs k d
def checkXIntNode (xl xr:NRat) (ij:Nat×Nat) (i4:Info4):Bool :=
  let v:NRat:=(1,5 ^ ij.1 * 7 ^ ij.2)
  let p4l:=toNRat (pow4Z (i4.a4 + 1))
  let p4r:=toNRat (pow4Z i4.a4)
  let c1:=nLe (nMul v (p4l.2,p4l.1)) xl && nLe xr (nMul v (p4r.2,p4r.1))
  let halfP4:NRat:=(2 * p4r.1,p4r.2)
  let c2:=if i4.p4 then nLe xr (nMul v (halfP4.2,halfP4.1))
            else nLe (nMul v (halfP4.2,halfP4.1)) xl
  let p4pl:=toNRat (pow4Z (i4.a4p + 1))
  let p4pr:=toNRat (pow4Z i4.a4p)
  let v5:NRat:=(5 * v.1,v.2)
  let v4:NRat:=(4 * v.1,v.2)
  let c3:=nLe (nMul v5 (p4pl.2,p4pl.1)) xl && nLe xr (nMul v5 (p4pr.2,p4pr.1))
  let c4:=if i4.q4 then nLe (nMul v4 (p4pr.2,p4pr.1)) xl
            else nLe xr (nMul v4 (p4pr.2,p4pr.1))
  c1 && c2 && c3 && c4
def checkYIntNode (yl yr:NRat) (ij:Nat×Nat) (i3:Info3):Bool :=
  let v:NRat:=(1,5 ^ ij.1 * 7 ^ ij.2)
  let p3l:=toNRat (pow3Z (i3.b3 + 1))
  let p3r:=toNRat (pow3Z i3.b3)
  let c1:=nLe (nMul v (p3l.2,p3l.1)) yl && nLe yr (nMul v (p3r.2,p3r.1))
  let halfP3:NRat:=(2 * p3r.1,p3r.2)
  let c2:=if i3.d3 then nLe yr (nMul v (halfP3.2,halfP3.1))
            else nLe (nMul v (halfP3.2,halfP3.1)) yl
  let p3pl:=toNRat (pow3Z (i3.b3p + 1))
  let p3pr:=toNRat (pow3Z i3.b3p)
  let v5:NRat:=(5 * v.1,v.2)
  let c3:=nLe (nMul v5 (p3pl.2,p3pl.1)) yl && nLe yr (nMul v5 (p3pr.2,p3pr.1))
  let p3m2:=toNRat (pow3Z (i3.b3p - 2))
  let loThr:=nMul (5 * v.1,12 * v.2) (p3m2.2,p3m2.1)
  let hiThr:=nMul (5 * v.1,10 * v.2) (p3m2.2,p3m2.1)
  let c4:=if i3.q3 then nLe loThr yl && nLe yr hiThr
            else nLe yr loThr || nLe hiThr yl
  c1 && c2 && c3 && c4
def checkChainGo (hi prev:QRat):List QRat → Bool
  | [] => qEq prev hi
  | y :: ys => decide (0 < y.2) && qLt prev y && checkChainGo hi y ys
def checkChain (l:List QRat) (lo hi:QRat):Bool :=
  match l with
  | [] => false
  | x :: xs => decide (0 < x.2) && qEq x lo && checkChainGo hi x xs
def noEpsDep (info4:List Info4) (info3:List Info3):Bool :=
  [0,1,3,6,10,15].all fun k =>
    !((listGetD info4 k ⟨0,false,0,false⟩).q4 &&
      (listGetD info3 k ⟨0,false,0,false⟩).q3)
def xIntOk (xl xr:QRat) (i4s:List Info4):Bool :=
  decide (0 < xl.1) && decide (0 < xl.2) && decide (0 < xr.1) && decide (0 < xr.2) &&
  i4s.length == 21 && (List.range 21).all fun k =>
    checkXIntNode (toNRat xl) (toNRat xr) (listGetD allNodes k (0,0))
      (listGetD i4s k ⟨0,false,0,false⟩)
def yIntOk (yl yr:QRat) (i3s:List Info3):Bool :=
  decide (0 < yl.1) && decide (0 < yl.2) && decide (0 < yr.1) && decide (0 < yr.2) &&
  i3s.length == 21 && (List.range 21).all fun k =>
    checkYIntNode (toNRat yl) (toNRat yr) (listGetD allNodes k (0,0))
      (listGetD i3s k ⟨0,false,0,false⟩)
def xIntsSliceOk (xb:List QRat) (xi:List (List Info4)) (lo hi:QRat):Bool :=
  checkChain xb lo hi && xb.length == xi.length + 1 &&
  (List.range xi.length).all fun i => xIntOk (listGetD xb i (0,1)) (listGetD xb (i + 1) (0,1)) (listGetD xi i [])
def yIntsSliceOk (yb:List QRat) (yi:List (List Info3)) (lo hi:QRat):Bool :=
  checkChain yb lo hi && yb.length == yi.length + 1 &&
  (List.range yi.length).all fun i => yIntOk (listGetD yb i (0,1)) (listGetD yb (i + 1) (0,1)) (listGetD yi i [])
def qVal (x:QRat):ℚ:=(x.1:ℚ) / (x.2:ℚ)
def nVal (x:NRat):ℚ:=(x.1:ℚ) / (x.2:ℚ)
def scP (x y:ℚ) (p:Bool) (d:ℤ) (w:ℚ):Prop :=
  ∃ a b:ℤ,a + b + (if p then 1 else 0)=d ∧
    let t:=if p then w / 2 else w
    4 ^ a * x ≤ t∧t < 4 ^ (a + 1) * x∧3 ^ b * y ≤ t∧t < 3 ^ (b + 1) * y
def tgP (x y:ℚ) (e:Bool) (v:ℚ) (d:ℤ) (p4:Bool):Prop :=
  ∃ a b:ℤ,4 ^ a * x ≤ v∧v < 4 ^ (a + 1) * x∧3 ^ b * y ≤ v∧v < 3 ^ (b + 1) * y ∧
    p4=decide (2 * 4 ^ a * x ≤ v) ∧
    d=a + b + (if 2 * 4 ^ a * x ≤ v∧2 * 3 ^ b * y ≤ v then 1 else 0) -
      (if e=true∧(∃ i:ℤ,4 ^ i * x ≤ 5 * v∧4 * v < 4 ^ i * x) ∧
        (∃ j:ℤ,2 * 3 ^ j * y ≤ v∧5 * v < 12 * 3 ^ j * y) then 1 else 0)
def lbP (v:ℚ) (q:Bool) (a b:Bool×ℚ):ℚ :=
  max (3 / 4 * v) (max ((if q=a.1 then 4 else 6) * a.2) ((if q=b.1 then 4 else 6) * b.2))
def solP (e:Bool) (x y:ℚ):Prop :=
  ∃ s:ℕ×ℕ → Bool×ℚ,
    (∀ i j,1 ≤ i + j → i + j ≤ 5 →
      let v:ℚ:=1 / (5 ^ i * 7 ^ j); ∃ d p4,tgP x y (if i=0 then e else true) v d p4 ∧
      3 / 4 * v ≤ (s (i,j)).2∧(s (i,j)).2 ≤ v∧scP x y (s (i,j)).1 d (s (i,j)).2 ∧
      (i + j < 5 → let a:=s (i + 1,j); let b:=s (i,j + 1); let r:=s (i,j)
        lbP v r.1 a b ≤ r.2∧(∀ w,lbP v r.1 a b ≤ w → scP x y r.1 d w → r.2 ≤ w) ∧
        (r.1≠p4 → ∀ w,lbP v p4 a b ≤ w → w ≤ v → ¬ scP x y p4 d w))) ∧
    ∃ d p4,tgP x y e 1 d p4∧∀ q w,lbP 1 q (s (1,0)) (s (0,1)) ≤ w → w ≤ 1 → ¬ scP x y q d w
lemma qLe_iff {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qLe x y=true↔qVal x ≤ qVal y:=by
  simp only [qLe,decide_eq_true_eq,qVal]
  rw [div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]; exact_mod_cast Iff.rfl
lemma qLt_iff {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qLt x y=true↔qVal x < qVal y:=by
  simp only [qLt,decide_eq_true_eq,qVal]
  rw [div_lt_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]; exact_mod_cast Iff.rfl
lemma qEq_iff {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qEq x y=true↔qVal x=qVal y:=by
  simp only [qEq,decide_eq_true_eq,qVal]
  rw [div_eq_div_iff (by exact_mod_cast hx.ne') (by exact_mod_cast hy.ne')]; exact_mod_cast Iff.rfl
lemma qAdd_pos {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):0 < (qAdd x y).2:=by
  unfold qAdd; split_ifs <;> simp_all
lemma qAdd_val {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qVal (qAdd x y)=qVal x + qVal y:=by
  have hx0:(x.2:ℚ)≠0:=by exact_mod_cast hx.ne'
  have hy0:(y.2:ℚ)≠0:=by exact_mod_cast hy.ne'
  unfold qAdd qVal; split_ifs with h1 h2 h3 h4 h5
  · simp_all
  · simp_all
  · have:x.2=y.2:=by simpa using h3
    rw [this]; push_cast; field_simp
  · have hmul:(y.2:ℚ) * (((x.2:ℤ) / (y.2:ℤ):ℤ):ℚ)=(x.2:ℚ):=by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero (by simpa using h4)))
    push_cast; field_simp; rw [← hmul]; ring
  · have hmul:(x.2:ℚ) * (((y.2:ℤ) / (x.2:ℤ):ℤ):ℚ)=(y.2:ℚ):=by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero (by simpa using h5)))
    push_cast; field_simp; rw [← hmul]; ring
  · push_cast; field_simp
lemma qSub_pos {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):0 < (qSub x y).2:=by
  unfold qSub; split_ifs <;> simp_all
lemma qSub_val {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qVal (qSub x y)=qVal x - qVal y:=by
  have hx0:(x.2:ℚ)≠0:=by exact_mod_cast hx.ne'
  have hy0:(y.2:ℚ)≠0:=by exact_mod_cast hy.ne'
  unfold qSub qVal; split_ifs with h2 h3 h4 h5
  · simp_all
  · have:x.2=y.2:=by simpa using h3
    rw [this]; push_cast; field_simp
  · have hmul:(y.2:ℚ) * (((x.2:ℤ) / (y.2:ℤ):ℤ):ℚ)=(x.2:ℚ):=by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero (by simpa using h4)))
    push_cast; field_simp; rw [← hmul]; ring
  · have hmul:(x.2:ℚ) * (((y.2:ℤ) / (x.2:ℤ):ℤ):ℚ)=(y.2:ℚ):=by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero (by simpa using h5)))
    push_cast; field_simp; rw [← hmul]; ring
  · push_cast; field_simp
lemma qMul_pos {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):0 < (qMul x y).2:=by
  unfold qMul; split_ifs <;> simp_all
lemma qMul_val {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qVal (qMul x y)=qVal x * qVal y:=by
  unfold qMul qVal; split_ifs with h1 h2
  · simp only [Bool.or_eq_true,beq_iff_eq] at h1; rcases h1 with h1 | h1 <;> simp [h1]
  · simp only [Bool.and_eq_true,beq_iff_eq] at h2; simp [h2.1,h2.2]
  · push_cast; ring
lemma qNeg_pos {x:QRat} (hx:0 < x.2):0 < (qNeg x).2:=hx
lemma qNeg_val (x:QRat):qVal (qNeg x) = -qVal x:=by simp [qNeg,qVal,neg_div]
lemma nVal_nonneg (x:NRat):0 ≤ nVal x:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
lemma nLe_iff {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):nLe x y=true↔nVal x ≤ nVal y:=by
  simp only [nLe,Nat.ble_eq,nVal]
  rw [div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]; exact_mod_cast Iff.rfl
lemma nLt_iff {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):nLt x y=true↔nVal x < nVal y:=by
  simp only [nLt,Nat.ble_eq,nVal]
  rw [div_lt_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]
  have h:x.1 * y.2 + 1 ≤ y.1 * x.2↔x.1 * y.2 < y.1 * x.2:=by omega
  rw [h]; exact_mod_cast Iff.rfl
lemma nMax_pos {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):0 < (nMax x y).2:=by
  unfold nMax; split_ifs <;> assumption
lemma nMax_val {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):nVal (nMax x y)=max (nVal x) (nVal y):=by
  unfold nMax; split_ifs with h
  · exact (max_eq_right ((nLe_iff hx hy).mp h)).symm
  · have hlt:nVal y < nVal x:=lt_of_not_ge (fun hle => h ((nLe_iff hx hy).mpr hle))
    exact (max_eq_left hlt.le).symm
lemma nMin_pos {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):0 < (nMin x y).2:=by
  unfold nMin; split_ifs <;> assumption
lemma nMin_val {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):nVal (nMin x y)=min (nVal x) (nVal y):=by
  unfold nMin; split_ifs with h
  · exact (min_eq_left ((nLe_iff hx hy).mp h)).symm
  · have hlt:nVal y < nVal x:=lt_of_not_ge (fun hle => h ((nLe_iff hx hy).mpr hle))
    exact (min_eq_right hlt.le).symm
lemma nMul_pos {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):0 < (nMul x y).2:=by
  unfold nMul; split_ifs <;> simp_all
lemma nMul_val {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):nVal (nMul x y)=nVal x * nVal y:=by
  unfold nMul nVal; split_ifs with h1 h2
  · simp only [Bool.or_eq_true,beq_iff_eq] at h1; rcases h1 with h1 | h1 <;> simp [h1]
  · simp only [Bool.and_eq_true,beq_iff_eq] at h2; simp [h2.1,h2.2]
  · push_cast; ring
lemma toNRat_pos {q:QRat} (hq:0 < q.2):0 < (toNRat q).2:=hq
lemma toNRat_val {q:QRat} (hn:0 ≤ q.1):nVal (toNRat q)=qVal q:=by
  simp only [toNRat,nVal,qVal]
  have:((q.1.toNat:ℕ):ℚ)=(q.1:ℚ):=by exact_mod_cast Int.toNat_of_nonneg hn
  rw [this]
lemma listGetD_eq_getElem {α:Type} (l:List α) (n:Nat) (d:α) (hn:n < l.length) :
    listGetD l n d=l[n]:=by
  induction l generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hn)
lemma pow4Z_pos (a:Int):0 < (pow4Z a).1∧0 < (pow4Z a).2:=by
  unfold pow4Z; split_ifs <;> refine ⟨by positivity,by positivity⟩
lemma pow4Z_val (a:Int):qVal (pow4Z a)=(4:ℚ) ^ a:=by
  unfold pow4Z qVal; split_ifs with h
  · rw [show a=(a.toNat:Int) from (Int.toNat_of_nonneg h).symm,zpow_natCast]; simp [Nat.cast_pow,Int.toNat_of_nonneg h]
  · have hneg:a = -((-a).toNat:Int):=by omega
    rw [hneg,zpow_neg,zpow_natCast]; simp [Int.toNat_of_nonneg (show 0 ≤ -a by omega)]
lemma pow3Z_pos (b:Int):0 < (pow3Z b).1∧0 < (pow3Z b).2:=by
  unfold pow3Z; split_ifs <;> refine ⟨by positivity,by positivity⟩
lemma pow3Z_val (b:Int):qVal (pow3Z b)=(3:ℚ) ^ b:=by
  unfold pow3Z qVal; split_ifs with h
  · rw [show b=(b.toNat:Int) from (Int.toNat_of_nonneg h).symm,zpow_natCast]; simp [Nat.cast_pow,Int.toNat_of_nonneg h]
  · have hneg:b = -((-b).toNat:Int):=by omega
    rw [hneg,zpow_neg,zpow_natCast]; simp [Int.toNat_of_nonneg (show 0 ≤ -b by omega)]
lemma vNode_pos (ij:Nat×Nat):0 < (vNode ij).1∧0 < (vNode ij).2:=⟨by simp [vNode],by unfold vNode; positivity⟩
lemma vNode_val (ij:Nat×Nat):qVal (vNode ij)=1 / ((5:ℚ) ^ ij.1 * (7:ℚ) ^ ij.2):=by
  simp [vNode,qVal]
lemma zpow_uniq {b:ℚ} (hb:1 < b) {v:ℚ} {n m:ℤ}
    (hn1:b ^ n ≤ v) (hn2:v < b ^ (n + 1)) (hm1:b ^ m ≤ v) (hm2:v < b ^ (m + 1)):n=m:=by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have:=zpow_le_zpow_right₀ hb.le (show n + 1 ≤ m by omega); linarith
  · have:=zpow_le_zpow_right₀ hb.le (show m + 1 ≤ n by omega); linarith
lemma nMul_inv_val {v p:NRat} (hv:0 < v.2) (hp1:0 < p.1) (hp2:0 < p.2) :
    nVal (nMul v (p.2,p.1))=nVal v / nVal p:=by
  rw [nMul_val hv hp1]; simp only [nVal]; field_simp
lemma checkXIntNode_sound {xl xr:QRat} {ij:Nat×Nat} {i4:Info4} {x:ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr)
    (hchk:checkXIntNode (toNRat xl) (toNRat xr) ij i4=true) :
    let v:=qVal (vNode ij)
    (4:ℚ) ^ i4.a4 * x ≤ v∧v < (4:ℚ) ^ (i4.a4 + 1) * x ∧
    i4.p4=decide (2 * (4:ℚ) ^ i4.a4 * x ≤ v) ∧
    ((∃ i:ℤ,(4:ℚ) ^ i * x ≤ 5 * v∧4 * v < (4:ℚ) ^ i * x)↔i4.q4=true):=by
  unfold checkXIntNode at hchk; simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hc1a,hc1b⟩,hc2⟩,⟨hc3a,hc3b⟩⟩,hc4⟩
  have hvp:=vNode_pos ij
  have hvn_p:(0:ℕ) < (1,5 ^ ij.1 * 7 ^ ij.2).2:=hvp.2
  have hvn_v:nVal (1,5 ^ ij.1 * 7 ^ ij.2)=qVal (vNode ij):=by simp [nVal,qVal,vNode]
  have hp4lp:=pow4Z_pos (i4.a4 + 1); have hp4rp:=pow4Z_pos i4.a4
  have hp4lv:=toNRat_val hp4lp.1.le |>.trans (pow4Z_val (i4.a4 + 1))
  have hp4rv:=toNRat_val hp4rp.1.le |>.trans (pow4Z_val i4.a4)
  have hp4plp:=pow4Z_pos (i4.a4p + 1); have hp4prp:=pow4Z_pos i4.a4p
  have hp4plv:=toNRat_val hp4plp.1.le |>.trans (pow4Z_val (i4.a4p + 1))
  have hp4prv:=toNRat_val hp4prp.1.le |>.trans (pow4Z_val i4.a4p)
  have hxlv:=toNRat_val hxl_p.1.le; have hxrv:=toNRat_val hxr_p.1.le
  have hp4l_n1:0 < (toNRat (pow4Z (i4.a4 + 1))).1:=by simp [toNRat]; omega
  have hp4r_n1:0 < (toNRat (pow4Z i4.a4)).1:=by simp [toNRat]; omega
  have hp4pl_n1:0 < (toNRat (pow4Z (i4.a4p + 1))).1:=by simp [toNRat]; omega
  have hp4pr_n1:0 < (toNRat (pow4Z i4.a4p)).1:=by simp [toNRat]; omega
  have h1a:qVal (vNode ij) / (4:ℚ) ^ (i4.a4 + 1) ≤ qVal xl:=by
    have:=(nLe_iff (nMul_pos hvn_p hp4l_n1) hxl_p.2).mp hc1a
    rwa [nMul_inv_val hvn_p hp4l_n1 hp4lp.2,hvn_v,hp4lv,hxlv] at this
  have h1b:qVal xr ≤ qVal (vNode ij) / (4:ℚ) ^ i4.a4:=by
    have:=(nLe_iff hxr_p.2 (nMul_pos hvn_p hp4r_n1)).mp hc1b
    rwa [nMul_inv_val hvn_p hp4r_n1 hp4rp.2,hvn_v,hp4rv,hxrv] at this
  have hlo:(4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij):=by
    have:x ≤ qVal (vNode ij) / (4:ℚ) ^ i4.a4:=le_trans hx_hi h1b
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hhi:qVal (vNode ij) < (4:ℚ) ^ (i4.a4 + 1) * x:=by
    have:qVal (vNode ij) / (4:ℚ) ^ (i4.a4 + 1) < x:=lt_of_le_of_lt h1a hx_lo
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hp4:i4.p4=decide (2 * (4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)):=by
    have hhalf_v:nVal (2 * (toNRat (pow4Z i4.a4)).1,(toNRat (pow4Z i4.a4)).2)=2 * (4:ℚ) ^ i4.a4:=by
      have:nVal (2 * (toNRat (pow4Z i4.a4)).1,(toNRat (pow4Z i4.a4)).2)=2 * nVal (toNRat (pow4Z i4.a4)):=by
        simp [nVal]; ring
      rw [this,hp4rv]
    have hhalf_n1:0 < 2 * (toNRat (pow4Z i4.a4)).1:=by omega
    cases hb:i4.p4 <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at hc2
    · have:=(nLe_iff (nMul_pos hvn_p hhalf_n1) hxl_p.2).mp hc2
      rw [nMul_inv_val (p:=(2 * (toNRat (pow4Z i4.a4)).1,(toNRat (pow4Z i4.a4)).2)) hvn_p hhalf_n1 hp4rp.2,hvn_v,hhalf_v,hxlv] at this
      have hlt:qVal (vNode ij) / (2 * (4:ℚ) ^ i4.a4) < x:=lt_of_le_of_lt this hx_lo
      rw [div_lt_iff₀ (by positivity)] at hlt; exact (decide_eq_false (by linarith)).symm
    · have:=(nLe_iff hxr_p.2 (nMul_pos hvn_p hhalf_n1)).mp hc2
      rw [nMul_inv_val (p:=(2 * (toNRat (pow4Z i4.a4)).1,(toNRat (pow4Z i4.a4)).2)) hvn_p hhalf_n1 hp4rp.2,hvn_v,hhalf_v,hxrv] at this
      have hle:x ≤ qVal (vNode ij) / (2 * (4:ℚ) ^ i4.a4):=le_trans hx_hi this
      rw [le_div_iff₀ (by positivity)] at hle; exact (decide_eq_true (by linarith)).symm
  have h5v:nVal (5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)=5 * qVal (vNode ij):=by simp [nVal,qVal,vNode]; ring
  have h4v:nVal (4 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)=4 * qVal (vNode ij):=by simp [nVal,qVal,vNode]; ring
  have h3a:5 * qVal (vNode ij) / (4:ℚ) ^ (i4.a4p + 1) ≤ qVal xl:=by
    have:=(nLe_iff (nMul_pos (x:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pl_n1) hxl_p.2).mp hc3a
    rwa [nMul_inv_val (v:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pl_n1 hp4plp.2,h5v,hp4plv,hxlv] at this
  have h3b:qVal xr ≤ 5 * qVal (vNode ij) / (4:ℚ) ^ i4.a4p:=by
    have:=(nLe_iff hxr_p.2 (nMul_pos (x:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1)).mp hc3b
    rwa [nMul_inv_val (v:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1 hp4prp.2,h5v,hp4prv,hxrv] at this
  have h5lo:(4:ℚ) ^ i4.a4p * x ≤ 5 * qVal (vNode ij):=by
    have:x ≤ 5 * qVal (vNode ij) / (4:ℚ) ^ i4.a4p:=le_trans hx_hi h3b
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have h5hi:5 * qVal (vNode ij) < (4:ℚ) ^ (i4.a4p + 1) * x:=by
    have:5 * qVal (vNode ij) / (4:ℚ) ^ (i4.a4p + 1) < x:=lt_of_le_of_lt h3a hx_lo
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hq4:(∃ i:ℤ,(4:ℚ) ^ i * x ≤ 5 * qVal (vNode ij)∧4 * qVal (vNode ij) < (4:ℚ) ^ i * x)↔i4.q4=true:=by
    have hx_pos:0 < x:=lt_trans (div_pos (by exact_mod_cast hxl_p.1) (by exact_mod_cast hxl_p.2)) hx_lo
    cases hb:i4.q4 <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at hc4
    · constructor
      · rintro ⟨i,hi1,hi2⟩
        have:=(nLe_iff hxr_p.2 (nMul_pos (x:=(4 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1)).mp hc4
        rw [nMul_inv_val (v:=(4 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1 hp4prp.2,h4v,hp4prv,hxrv] at this
        have h4le:(4:ℚ) ^ i4.a4p * x ≤ 4 * qVal (vNode ij):=by
          have h1:x ≤ 4 * qVal (vNode ij) / (4:ℚ) ^ i4.a4p:=le_trans hx_hi this
          rw [le_div_iff₀ (by positivity)] at h1; linarith
        have hi_eq:i=i4.a4p:=by
          have hhi_i:5 * qVal (vNode ij) < (4:ℚ) ^ (i + 1) * x:=by
            rw [zpow_add_one₀ (by norm_num:(4:ℚ)≠0)]; linarith
          exact zpow_uniq (b:=4) (by norm_num) (v:=5 * qVal (vNode ij) / x)
            (by rw [le_div_iff₀ hx_pos]; linarith) (by rw [div_lt_iff₀ hx_pos]; linarith)
            (by rw [le_div_iff₀ hx_pos]; linarith) (by rw [div_lt_iff₀ hx_pos]; linarith)
        subst hi_eq; linarith
      · intro h; simp at h
    · constructor
      · intro _; rfl
      · intro _
        have:=(nLe_iff (nMul_pos (x:=(4 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1) hxl_p.2).mp hc4
        rw [nMul_inv_val (v:=(4 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1 hp4prp.2,h4v,hp4prv,hxlv] at this
        have h4lt:4 * qVal (vNode ij) < (4:ℚ) ^ i4.a4p * x:=by
          have h1:4 * qVal (vNode ij) / (4:ℚ) ^ i4.a4p < x:=lt_of_le_of_lt this hx_lo
          rw [div_lt_iff₀ (by positivity)] at h1; linarith
        exact ⟨i4.a4p,h5lo,h4lt⟩
  exact ⟨hlo,hhi,hp4,hq4⟩
lemma checkYIntNode_sound {yl yr:QRat} {ij:Nat×Nat} {i3:Info3} {y:ℚ}
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr)
    (hchk:checkYIntNode (toNRat yl) (toNRat yr) ij i3=true) :
    let v:=qVal (vNode ij)
    (3:ℚ) ^ i3.b3 * y ≤ v∧v < (3:ℚ) ^ (i3.b3 + 1) * y ∧
    i3.d3=decide (2 * (3:ℚ) ^ i3.b3 * y ≤ v) ∧
    ((∃ j:ℤ,2 * (3:ℚ) ^ j * y ≤ v∧5 * v < 12 * (3:ℚ) ^ j * y)↔i3.q3=true):=by
  unfold checkYIntNode at hchk; simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hc1a,hc1b⟩,hc2⟩,⟨hc3a,hc3b⟩⟩,hc4⟩
  have hvp:=vNode_pos ij
  have hvn_p:(0:ℕ) < (1,5 ^ ij.1 * 7 ^ ij.2).2:=hvp.2
  have hvn_v:nVal (1,5 ^ ij.1 * 7 ^ ij.2)=qVal (vNode ij):=by simp [nVal,qVal,vNode]
  have hp3lp:=pow3Z_pos (i3.b3 + 1); have hp3rp:=pow3Z_pos i3.b3
  have hp3lv:=toNRat_val hp3lp.1.le |>.trans (pow3Z_val (i3.b3 + 1))
  have hp3rv:=toNRat_val hp3rp.1.le |>.trans (pow3Z_val i3.b3)
  have hp3plp:=pow3Z_pos (i3.b3p + 1); have hp3prp:=pow3Z_pos i3.b3p
  have hp3plv:=toNRat_val hp3plp.1.le |>.trans (pow3Z_val (i3.b3p + 1))
  have hp3prv:=toNRat_val hp3prp.1.le |>.trans (pow3Z_val i3.b3p)
  have hp3m2p:=pow3Z_pos (i3.b3p - 2)
  have hp3m2v:=toNRat_val hp3m2p.1.le |>.trans (pow3Z_val (i3.b3p - 2))
  have hylv:=toNRat_val hyl_p.1.le; have hyrv:=toNRat_val hyr_p.1.le
  have hp3l_n1:0 < (toNRat (pow3Z (i3.b3 + 1))).1:=by simp [toNRat]; omega
  have hp3r_n1:0 < (toNRat (pow3Z i3.b3)).1:=by simp [toNRat]; omega
  have hp3pl_n1:0 < (toNRat (pow3Z (i3.b3p + 1))).1:=by simp [toNRat]; omega
  have hp3pr_n1:0 < (toNRat (pow3Z i3.b3p)).1:=by simp [toNRat]; omega
  have hp3m2_n1:0 < (toNRat (pow3Z (i3.b3p - 2))).1:=by simp [toNRat]; omega
  have h1a:qVal (vNode ij) / (3:ℚ) ^ (i3.b3 + 1) ≤ qVal yl:=by
    have:=(nLe_iff (nMul_pos hvn_p hp3l_n1) hyl_p.2).mp hc1a
    rwa [nMul_inv_val hvn_p hp3l_n1 hp3lp.2,hvn_v,hp3lv,hylv] at this
  have h1b:qVal yr ≤ qVal (vNode ij) / (3:ℚ) ^ i3.b3:=by
    have:=(nLe_iff hyr_p.2 (nMul_pos hvn_p hp3r_n1)).mp hc1b
    rwa [nMul_inv_val hvn_p hp3r_n1 hp3rp.2,hvn_v,hp3rv,hyrv] at this
  have hlo:(3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij):=by
    have:y ≤ qVal (vNode ij) / (3:ℚ) ^ i3.b3:=le_trans hy_hi h1b
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hhi:qVal (vNode ij) < (3:ℚ) ^ (i3.b3 + 1) * y:=by
    have:qVal (vNode ij) / (3:ℚ) ^ (i3.b3 + 1) < y:=lt_of_le_of_lt h1a hy_lo
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hd3:i3.d3=decide (2 * (3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)):=by
    have hhalf_v:nVal (2 * (toNRat (pow3Z i3.b3)).1,(toNRat (pow3Z i3.b3)).2)=2 * (3:ℚ) ^ i3.b3:=by
      have:nVal (2 * (toNRat (pow3Z i3.b3)).1,(toNRat (pow3Z i3.b3)).2)=2 * nVal (toNRat (pow3Z i3.b3)):=by
        simp [nVal]; ring
      rw [this,hp3rv]
    have hhalf_n1:0 < 2 * (toNRat (pow3Z i3.b3)).1:=by omega
    cases hb:i3.d3 <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at hc2
    · have:=(nLe_iff (nMul_pos hvn_p hhalf_n1) hyl_p.2).mp hc2
      rw [nMul_inv_val (p:=(2 * (toNRat (pow3Z i3.b3)).1,(toNRat (pow3Z i3.b3)).2)) hvn_p hhalf_n1 hp3rp.2,hvn_v,hhalf_v,hylv] at this
      have hlt:qVal (vNode ij) / (2 * (3:ℚ) ^ i3.b3) < y:=lt_of_le_of_lt this hy_lo
      rw [div_lt_iff₀ (by positivity)] at hlt; exact (decide_eq_false (by linarith)).symm
    · have:=(nLe_iff hyr_p.2 (nMul_pos hvn_p hhalf_n1)).mp hc2
      rw [nMul_inv_val (p:=(2 * (toNRat (pow3Z i3.b3)).1,(toNRat (pow3Z i3.b3)).2)) hvn_p hhalf_n1 hp3rp.2,hvn_v,hhalf_v,hyrv] at this
      have hle:y ≤ qVal (vNode ij) / (2 * (3:ℚ) ^ i3.b3):=le_trans hy_hi this
      rw [le_div_iff₀ (by positivity)] at hle; exact (decide_eq_true (by linarith)).symm
  have h5v:nVal (5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)=5 * qVal (vNode ij):=by simp [nVal,qVal,vNode]; ring
  have h3a:5 * qVal (vNode ij) / (3:ℚ) ^ (i3.b3p + 1) ≤ qVal yl:=by
    have:=(nLe_iff (nMul_pos (x:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp3pl_n1) hyl_p.2).mp hc3a
    rwa [nMul_inv_val (v:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp3pl_n1 hp3plp.2,h5v,hp3plv,hylv] at this
  have h3b:qVal yr ≤ 5 * qVal (vNode ij) / (3:ℚ) ^ i3.b3p:=by
    have:=(nLe_iff hyr_p.2 (nMul_pos (x:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp3pr_n1)).mp hc3b
    rwa [nMul_inv_val (v:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp3pr_n1 hp3prp.2,h5v,hp3prv,hyrv] at this
  have h5lo:(3:ℚ) ^ i3.b3p * y ≤ 5 * qVal (vNode ij):=by
    have:y ≤ 5 * qVal (vNode ij) / (3:ℚ) ^ i3.b3p:=le_trans hy_hi h3b
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have h5hi:5 * qVal (vNode ij) < (3:ℚ) ^ (i3.b3p + 1) * y:=by
    have:5 * qVal (vNode ij) / (3:ℚ) ^ (i3.b3p + 1) < y:=lt_of_le_of_lt h3a hy_lo
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hloT_p:(0:ℕ) < (5 * 1,12 * (1,5 ^ ij.1 * 7 ^ ij.2).2).2:=by omega
  have hhiT_p:(0:ℕ) < (5 * 1,10 * (1,5 ^ ij.1 * 7 ^ ij.2).2).2:=by omega
  have hloT_v:nVal (nMul (5 * 1,12 * (1,5 ^ ij.1 * 7 ^ ij.2).2) ((toNRat (pow3Z (i3.b3p - 2))).2,(toNRat (pow3Z (i3.b3p - 2))).1)) =
      5 * qVal (vNode ij) / (12 * (3:ℚ) ^ (i3.b3p - 2)):=by
    rw [nMul_inv_val hloT_p hp3m2_n1 hp3m2p.2,hp3m2v]; simp [nVal,qVal,vNode]; ring
  have hhiT_v:nVal (nMul (5 * 1,10 * (1,5 ^ ij.1 * 7 ^ ij.2).2) ((toNRat (pow3Z (i3.b3p - 2))).2,(toNRat (pow3Z (i3.b3p - 2))).1)) =
      qVal (vNode ij) / (2 * (3:ℚ) ^ (i3.b3p - 2)):=by
    rw [nMul_inv_val hhiT_p hp3m2_n1 hp3m2p.2,hp3m2v]; simp [nVal,qVal,vNode]; ring
  have hq3:(∃ j:ℤ,2 * (3:ℚ) ^ j * y ≤ qVal (vNode ij)∧5 * qVal (vNode ij) < 12 * (3:ℚ) ^ j * y)↔i3.q3=true:=by
    have hy_pos:0 < y:=lt_trans (div_pos (by exact_mod_cast hyl_p.1) (by exact_mod_cast hyl_p.2)) hy_lo
    cases hb:i3.q3 <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at hc4
    · constructor
      · rintro ⟨j,hj1,hj2⟩
        have hj_eq:j=i3.b3p - 2:=by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hp:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 3) (show j ≤ i3.b3p - 3 by omega)) hy_pos.le
            have h3:(3:ℚ) ^ i3.b3p * y=27 * ((3:ℚ) ^ (i3.b3p - 3) * y):=by
              rw [show i3.b3p=(i3.b3p - 3) + 3 by omega,zpow_add₀ (by norm_num:(3:ℚ)≠0)]; norm_num; ring
            have hpos3:0 < (3:ℚ) ^ (i3.b3p - 3) * y:=by positivity
            linarith
          · have hp:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 3) (show i3.b3p - 1 ≤ j by omega)) hy_pos.le
            have h3:(3:ℚ) ^ (i3.b3p + 1) * y=9 * ((3:ℚ) ^ (i3.b3p - 1) * y):=by
              rw [show i3.b3p + 1=(i3.b3p - 1) + 2 by omega,zpow_add₀ (by norm_num:(3:ℚ)≠0)]; norm_num; ring
            have hpos3:0 < (3:ℚ) ^ (i3.b3p - 1) * y:=by positivity
            linarith
        subst hj_eq
        simp only [Bool.or_eq_true] at hc4
        rcases hc4 with hcl | hch
        · have:=(nLe_iff hyr_p.2 (nMul_pos hloT_p hp3m2_n1)).mp hcl
          rw [hloT_v,hyrv] at this
          have:y ≤ 5 * qVal (vNode ij) / (12 * (3:ℚ) ^ (i3.b3p - 2)):=le_trans hy_hi this
          rw [le_div_iff₀ (by positivity)] at this; linarith
        · have:=(nLe_iff (nMul_pos hhiT_p hp3m2_n1) hyl_p.2).mp hch
          rw [hhiT_v,hylv] at this
          have:qVal (vNode ij) / (2 * (3:ℚ) ^ (i3.b3p - 2)) < y:=lt_of_le_of_lt this hy_lo
          rw [div_lt_iff₀ (by positivity)] at this; linarith
      · intro h; simp at h
    · constructor
      · intro _; rfl
      · intro _
        simp only [Bool.and_eq_true] at hc4
        have hcl:=(nLe_iff (nMul_pos hloT_p hp3m2_n1) hyl_p.2).mp hc4.1; rw [hloT_v,hylv] at hcl
        have hch:=(nLe_iff hyr_p.2 (nMul_pos hhiT_p hp3m2_n1)).mp hc4.2; rw [hhiT_v,hyrv] at hch
        have h1:5 * qVal (vNode ij) / (12 * (3:ℚ) ^ (i3.b3p - 2)) < y:=lt_of_le_of_lt hcl hy_lo
        have h2:y ≤ qVal (vNode ij) / (2 * (3:ℚ) ^ (i3.b3p - 2)):=le_trans hy_hi hch
        rw [div_lt_iff₀ (by positivity)] at h1; rw [le_div_iff₀ (by positivity)] at h2
        exact ⟨i3.b3p - 2,by linarith,by linarith⟩
  exact ⟨hlo,hhi,hd3,hq3⟩
lemma checkChain_pos_cover {l:List QRat} {lo hi:QRat} {x:ℚ}
    (hl_p:0 < lo.1∧0 < lo.2) (hh_p:0 < hi.1∧0 < hi.2)
    (hch:checkChain l lo hi=true) (hlo:qVal lo < x) (hhi:x ≤ qVal hi) :
    ∃ i:Nat,∃ _:i + 1 < l.length,
      (0 < l[i].1∧0 < l[i].2)∧(0 < l[i + 1].1∧0 < l[i + 1].2) ∧
      qVal l[i] < x∧x ≤ qVal l[i + 1]:=by
  have hgo:∀ (prev:QRat) (ys:List QRat),0 < prev.1∧0 < prev.2 →
      checkChainGo hi prev ys=true → qVal prev < x → x ≤ qVal hi →
      ∃ i:Nat,∃ _:i + 1 < (prev :: ys).length,
        (0 < (prev :: ys)[i].1∧0 < (prev :: ys)[i].2) ∧
        (0 < (prev :: ys)[i + 1].1∧0 < (prev :: ys)[i + 1].2) ∧
        qVal (prev :: ys)[i] < x∧x ≤ qVal (prev :: ys)[i + 1]:=by
    intro prev ys; induction ys generalizing prev with
    | nil => intro hpp hcg hpl hph; have:=(qEq_iff hpp.2 hh_p.2).mp hcg; linarith
    | cons y ys ih =>
      intro hpp hcg hpl hph; simp only [checkChainGo,Bool.and_eq_true,decide_eq_true_eq] at hcg
      have hyp:0 < y.2:=hcg.1.1
      have hlt:=(qLt_iff hpp.2 hyp).mp hcg.1.2
      have hy1:0 < y.1:=by
        have:(0:ℚ) < qVal prev:=div_pos (by exact_mod_cast hpp.1) (by exact_mod_cast hpp.2)
        have:=mul_pos (by linarith:0 < qVal y) (by exact_mod_cast hyp:(0:ℚ) < y.2)
        simp only [qVal,div_mul_cancel₀ _ (by exact_mod_cast hyp.ne':(y.2:ℚ)≠0)] at this
        exact_mod_cast this
      by_cases hxy:x ≤ qVal y
      · exact ⟨0,by simp,hpp,⟨hy1,hyp⟩,hpl,hxy⟩
      · rcases ih y ⟨hy1,hyp⟩ hcg.2 (lt_of_not_ge hxy) hph with ⟨j,hj,hjp,hj1p,hjl,hjr⟩
        exact ⟨j + 1,by simp only [List.length_cons] at hj ⊢; omega,hjp,hj1p,hjl,hjr⟩
  cases l with
  | nil => simp [checkChain] at hch
  | cons a rest =>
    simp only [checkChain,Bool.and_eq_true,decide_eq_true_eq] at hch
    have ha2:0 < a.2:=hch.1.1
    have haeq:=(qEq_iff ha2 hl_p.2).mp hch.1.2
    have ha1:0 < a.1:=by
      have:(0:ℚ) < qVal lo:=div_pos (by exact_mod_cast hl_p.1) (by exact_mod_cast hl_p.2)
      have:=mul_pos (by linarith:0 < qVal a) (by exact_mod_cast ha2:(0:ℚ) < a.2)
      simp only [qVal,div_mul_cancel₀ _ (by exact_mod_cast ha2.ne':(a.2:ℚ)≠0)] at this
      exact_mod_cast this
    exact hgo a rest ⟨ha1,ha2⟩ hch.2 (by linarith) hhi
lemma tg_unique {x y:ℚ} {e:Bool} {ij:Nat×Nat} {i4:Info4} {i3:Info3} {d:ℤ} {p4:Bool}
    (hx:0 < x) (hy:0 < y)
    (h4:(4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)∧qVal (vNode ij) < (4:ℚ) ^ (i4.a4 + 1) * x ∧
      i4.p4=decide (2 * (4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)) ∧
      ((∃ i:ℤ,(4:ℚ) ^ i * x ≤ 5 * qVal (vNode ij)∧4 * qVal (vNode ij) < (4:ℚ) ^ i * x)↔i4.q4=true))
    (h3:(3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)∧qVal (vNode ij) < (3:ℚ) ^ (i3.b3 + 1) * y ∧
      i3.d3=decide (2 * (3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)) ∧
      ((∃ j:ℤ,2 * (3:ℚ) ^ j * y ≤ qVal (vNode ij)∧5 * qVal (vNode ij) < 12 * (3:ℚ) ^ j * y)↔i3.q3=true))
    (htg:tgP x y e (qVal (vNode ij)) d p4) :
    p4=i4.p4 ∧
    d=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if e && i4.q4 && i3.q3 then 1 else 0):=by
  rcases htg with ⟨a,b,ha1,ha2,hb1,hb2,hp4_eq,hd_eq⟩
  have ha_eq:a=i4.a4:=zpow_uniq (b:=4) (by norm_num) (v:=qVal (vNode ij) / x)
    (by rw [le_div_iff₀ hx]; exact ha1) (by rw [div_lt_iff₀ hx]; exact ha2)
    (by rw [le_div_iff₀ hx]; exact h4.1) (by rw [div_lt_iff₀ hx]; exact h4.2.1)
  have hb_eq:b=i3.b3:=zpow_uniq (b:=3) (by norm_num) (v:=qVal (vNode ij) / y)
    (by rw [le_div_iff₀ hy]; exact hb1) (by rw [div_lt_iff₀ hy]; exact hb2)
    (by rw [le_div_iff₀ hy]; exact h3.1) (by rw [div_lt_iff₀ hy]; exact h3.2.1)
  subst ha_eq hb_eq
  refine ⟨hp4_eq.trans h4.2.2.1.symm,?_⟩
  rw [hd_eq]
  have h1:(2 * (4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)∧2 * (3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)) ↔
      (i4.p4 && i3.d3)=true:=by
    rw [Bool.and_eq_true,h4.2.2.1,h3.2.2.1,decide_eq_true_eq,decide_eq_true_eq]
  have h2:(e=true∧(∃ i:ℤ,(4:ℚ) ^ i * x ≤ 5 * qVal (vNode ij)∧4 * qVal (vNode ij) < (4:ℚ) ^ i * x) ∧
      (∃ j:ℤ,2 * (3:ℚ) ^ j * y ≤ qVal (vNode ij)∧5 * qVal (vNode ij) < 12 * (3:ℚ) ^ j * y)) ↔
      (e && i4.q4 && i3.q3)=true:=by
    simp only [Bool.and_eq_true,h4.2.2.2,h3.2.2.2,and_assoc]
  by_cases ha:(i4.p4 && i3.d3)=true <;> by_cases hb:(e && i4.q4 && i3.q3)=true
  · rw [if_pos (h1.mpr ha),if_pos ha,if_pos (h2.mpr hb),if_pos hb]
  · rw [if_pos (h1.mpr ha),if_pos ha,if_neg (fun h => hb (h2.mp h)),if_neg hb]
  · rw [if_neg (fun h => ha (h1.mp h)),if_neg ha,if_pos (h2.mpr hb),if_pos hb]
  · rw [if_neg (fun h => ha (h1.mp h)),if_neg ha,if_neg (fun h => hb (h2.mp h)),if_neg hb]
lemma allNodes_len:allNodes.length=21:=rfl
lemma nodeIdx_allNodes_eq:∀ k < 21,nodeIdx (listGetD allNodes k (0,0)) - 2=k:=by decide +kernel
lemma nodeIdx_allNodes_idx {ij:Nat×Nat} (hij:ij ∈ allNodes) :
    ∃ k:Nat,k < 21∧listGetD allNodes k (0,0)=ij∧nodeIdx ij - 2=k:=by
  rcases List.mem_iff_getElem.mp hij with ⟨k,hk,heq⟩
  have hk21:k < 21:=by simpa [allNodes_len] using hk
  have hg:listGetD allNodes k (0,0)=ij:=(listGetD_eq_getElem allNodes k (0,0) hk).trans heq
  exact ⟨k,hk21,hg,by rw [← hg]; exact nodeIdx_allNodes_eq k hk21⟩
lemma allNodes_mem_iff {ij:Nat×Nat} (h1:ij.1 + ij.2 ≤ 5):ij ∈ allNodes:=by
  have h:((List.range 6).all fun a => (List.range 6).all fun b => !(decide (a + b ≤ 5)) || allNodes.contains (a,b))=true:=by decide +kernel
  have h2:=List.all_eq_true.mp (List.all_eq_true.mp h ij.1 (List.mem_range.mpr (by omega))) ij.2 (List.mem_range.mpr (by omega))
  simpa [h1] using h2
lemma nodeIdx_lt23 {ij:Nat×Nat} (h:ij.1 + ij.2 ≤ 5):nodeIdx ij < 23:=by
  have hall:((List.range 6).all fun a => (List.range 6).all fun b => !(decide (a + b ≤ 5)) || decide (nodeIdx (a,b) < 23))=true:=by decide +kernel
  have h2:=List.all_eq_true.mp (List.all_eq_true.mp hall ij.1 (List.mem_range.mpr (by omega))) ij.2 (List.mem_range.mpr (by omega))
  simpa [h] using h2
lemma nodeIdx_inj {a b:Nat×Nat} (ha:a ∈ allNodes) (hb:b ∈ allNodes) (h:nodeIdx a=nodeIdx b):a=b:=by
  have hall:(allNodes.all fun x => allNodes.all fun y => !(nodeIdx x == nodeIdx y) || x == y)=true:=by decide +kernel
  have h1:=List.all_eq_true.mp (List.all_eq_true.mp hall a ha) b hb
  simp only [h,beq_self_eq_true,Bool.not_true,Bool.false_or,beq_iff_eq] at h1
  exact h1
lemma fullOrder_mem_allNodes {ij:Nat×Nat} (h:ij ∈ fullOrder):ij ∈ allNodes:=by
  have:fullOrder.all (fun x => allNodes.contains x)=true:=by decide +kernel
  simpa using List.all_eq_true.mp this ij h
lemma fullOrder_sum_range:fullOrder.all (fun ij => decide (1 ≤ ij.1 + ij.2) && decide (ij.1 + ij.2 ≤ 5))=true:=by decide +kernel
lemma fullOrder_nodup:fullOrder.Nodup:=by decide +kernel
lemma fullOrder_sorted:fullOrder.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2):=by decide +kernel
lemma fullOrder_children:(fullOrder.all fun ij =>
    if ij.1 + ij.2 < 5 then fullOrder.contains (ij.1 + 1,ij.2) && fullOrder.contains (ij.1,ij.2 + 1) else true)=true:=by decide +kernel
lemma fullOrder_complete:∀ ij ∈ allNodes,ij≠(0,0) → ij ∈ fullOrder:=by
  have:(allNodes.all fun ij => ij == (0,0) || fullOrder.contains ij)=true:=by decide +kernel
  intro ij hm hne
  have h:=List.all_eq_true.mp this ij hm
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  exact h.resolve_left hne
lemma find_fullOrder_nodeIdx {ij:Nat×Nat} (hij:ij ∈ fullOrder) :
    fullOrder.find? (fun x => nodeIdx x == nodeIdx ij)=some ij:=by
  have hall:∀ x ∈ fullOrder,(nodeIdx x == nodeIdx ij)=true → x=ij:=fun x hx hb =>
    nodeIdx_inj (fullOrder_mem_allNodes hx) (fullOrder_mem_allNodes hij) (beq_iff_eq.mp hb)
  have hgen:∀ l:List (Nat×Nat),ij ∈ l → (∀ x ∈ l,(nodeIdx x == nodeIdx ij)=true → x=ij) →
      l.find? (fun x => nodeIdx x == nodeIdx ij)=some ij:=by
    intro l; induction l with
    | nil => intro hm; simp at hm
    | cons a rest ih =>
      intro hm ha_inj; simp only [List.find?]
      by_cases hb:(nodeIdx a == nodeIdx ij)=true
      · rw [hb,ha_inj a List.mem_cons_self hb]
      · have hn:=Bool.eq_false_iff.mpr hb; rw [hn]
        rcases List.mem_cons.mp hm with rfl | hm'
        · simp at hn
        · exact ih hm' (fun x hx => ha_inj x (List.mem_cons_of_mem _ hx))
  exact hgen fullOrder hij hall
lemma fullOrder_child_not_in_tail:∀ a rest ij,
    List.Pairwise (fun x y:Nat×Nat => y.1 + y.2 ≤ x.1 + x.2) (a :: rest) →
    (a :: rest).Nodup → ij=a → ij.1 + ij.2 < 5 →
    (ij.1 + 1,ij.2) ∉ (a :: rest)∧(ij.1,ij.2 + 1) ∉ (a :: rest):=by
  intro a rest ij hp _ heq hlt; subst heq
  have hpair:=(List.pairwise_cons.mp hp).1
  constructor <;> intro hm <;> rcases List.mem_cons.mp hm with h1 | h1
  · have:=congrArg Prod.fst h1; dsimp at this; omega
  · have:=hpair _ h1; dsimp at this; omega
  · have:=congrArg Prod.snd h1; dsimp at this; omega
  · have:=hpair _ h1; dsimp at this; omega
lemma checkX_at {xl xr:QRat} {info4:List Info4} {x:ℚ} {ij:Nat×Nat}
    (hx_p:0 < xl.1∧0 < xl.2) (hr_p:0 < xr.1∧0 < xr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr) (hij:ij ∈ allNodes) (hchk:xIntOk xl xr info4=true) :
    let i4:=listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩
    (4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)∧qVal (vNode ij) < (4:ℚ) ^ (i4.a4 + 1) * x ∧
    i4.p4=decide (2 * (4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)) ∧
    ((∃ i:ℤ,(4:ℚ) ^ i * x ≤ 5 * qVal (vNode ij)∧4 * qVal (vNode ij) < (4:ℚ) ^ i * x)↔i4.q4=true):=by
  simp only [xIntOk,Bool.and_eq_true,beq_iff_eq] at hchk
  rcases nodeIdx_allNodes_idx hij with ⟨k,hk21,hget,hk_eq⟩
  have hc:=List.all_eq_true.mp hchk.2 k (List.mem_range.mpr hk21)
  rw [hget] at hc; dsimp only; rw [hk_eq]; exact checkXIntNode_sound hx_p hr_p hx_lo hx_hi hc
lemma checkY_at {yl yr:QRat} {info3:List Info3} {y:ℚ} {ij:Nat×Nat}
    (hy_p:0 < yl.1∧0 < yl.2) (hr_p:0 < yr.1∧0 < yr.2)
    (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr) (hij:ij ∈ allNodes) (hchk:yIntOk yl yr info3=true) :
    let i3:=listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩
    (3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)∧qVal (vNode ij) < (3:ℚ) ^ (i3.b3 + 1) * y ∧
    i3.d3=decide (2 * (3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)) ∧
    ((∃ j:ℤ,2 * (3:ℚ) ^ j * y ≤ qVal (vNode ij)∧5 * qVal (vNode ij) < 12 * (3:ℚ) ^ j * y)↔i3.q3=true):=by
  simp only [yIntOk,Bool.and_eq_true,beq_iff_eq] at hchk
  rcases nodeIdx_allNodes_idx hij with ⟨k,hk21,hget,hk_eq⟩
  have hc:=List.all_eq_true.mp hchk.2 k (List.mem_range.mpr hk21)
  rw [hget] at hc; dsimp only; rw [hk_eq]; exact checkYIntNode_sound hy_p hr_p hy_lo hy_hi hc
def GoodLo (z q:ℚ):Prop:=q < z∨∃ m n:ℕ,3 ∣ m∧¬ (3 ∣ n)∧q=(m:ℚ) / (n:ℚ)
lemma goodLo_of_le {z q1 q2:ℚ} (h12:q1 ≤ q2) (h2z:q2 ≤ z) (h:GoodLo z q2):GoodLo z q1:=by
  rcases h with hlt | ⟨m,n,hm,hn,rfl⟩
  · exact Or.inl (lt_of_le_of_lt h12 hlt)
  · rcases lt_or_eq_of_le h12 with hlt | rfl
    · exact Or.inl (lt_of_lt_of_le hlt h2z)
    · exact Or.inr ⟨m,n,hm,hn,rfl⟩
lemma goodLo_max {z q1 q2:ℚ} (h1:GoodLo z q1) (h2:GoodLo z q2):GoodLo z (max q1 q2):=by
  rcases le_total q1 q2 with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1
lemma not_three_dvd_457 (a b:ℕ):¬ (3 ∣ 4 * (5 ^ a * 7 ^ b)):=by
  intro h
  rcases (Nat.Prime.dvd_mul (by decide:Nat.Prime 3)).mp h with h4 | h57
  · exact absurd h4 (by decide)
  · rcases (Nat.Prime.dvd_mul (by decide:Nat.Prime 3)).mp h57 with h5 | h7
    · exact absurd ((by decide:Nat.Prime 3).dvd_of_dvd_pow h5) (by decide)
    · exact absurd ((by decide:Nat.Prime 3).dvd_of_dvd_pow h7) (by decide)
lemma goodLo_baseVn (ij:ℕ×ℕ) (z:ℚ):GoodLo z (nVal (3,4 * (5 ^ ij.1 * 7 ^ ij.2))) :=
  Or.inr ⟨3,4 * (5 ^ ij.1 * 7 ^ ij.2),dvd_refl 3,not_three_dvd_457 ij.1 ij.2,by simp [nVal]⟩
lemma goodLo_mul_nat {g:ℕ} (hg:0 < g) {zc z q:ℚ} (hgc:GoodLo zc q) (hch:(g:ℚ) * zc ≤ z) :
    GoodLo z ((g:ℚ) * q):=by
  rcases hgc with hlt | ⟨m,n,hm,hn,rfl⟩
  · exact Or.inl (lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (by exact_mod_cast hg)) hch)
  · exact Or.inr ⟨g * m,n,dvd_mul_of_dvd_right hm g,hn,by push_cast; ring⟩
lemma lt_vn_of_goodLo {ij:ℕ×ℕ} {z q:ℚ} (hqz:q ≤ z) (hzv:z ≤ nVal (1,5 ^ ij.1 * 7 ^ ij.2))
    (hg:GoodLo z q):q < nVal (1,5 ^ ij.1 * 7 ^ ij.2):=by
  rcases hg with hlt | ⟨m,n,hm,hn,rfl⟩
  · exact lt_of_lt_of_le hlt hzv
  · refine lt_of_le_of_ne (le_trans hqz hzv) ?_
    intro heq
    have hn0:n≠0:=fun h0 => hn (h0 ▸ dvd_zero 3)
    have hd0:5 ^ ij.1 * 7 ^ ij.2≠0:=by positivity
    simp only [nVal,Nat.cast_one] at heq
    rw [div_eq_div_iff (by exact_mod_cast hn0) (by exact_mod_cast hd0)] at heq
    have hnat:m * (5 ^ ij.1 * 7 ^ ij.2)=n:=by exact_mod_cast (by linarith:(m:ℚ) * (5 ^ ij.1 * 7 ^ ij.2:ℕ)=n)
    exact hn (hnat ▸ dvd_mul_of_dvd_left hm _)
lemma listGetD_flatMap2 {α β:Type} (l:List α) (f0 f1:α → List β) (d:α) (k:Nat) (b:Bool) (hk:k < l.length) :
    listGetD (l.flatMap fun a => [f0 a,f1 a]) (2 * k + if b then 1 else 0) [] =
      if b then f1 (listGetD l k d) else f0 (listGetD l k d):=by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero => cases b <;> simp [listGetD]
    | succ k' =>
      have hk':k' < rest.length:=Nat.lt_of_succ_lt_succ hk
      have heq:2 * (k' + 1) + (if b then 1 else 0)=(2 * k' + (if b then 1 else 0)) + 2:=by omega
      rw [List.flatMap_cons,List.cons_append,List.cons_append,List.nil_append,heq]
      change listGetD (rest.flatMap fun a => [f0 a,f1 a]) (2 * k' + if b then 1 else 0) []=_
      simpa [listGetD] using ih k' hk'
lemma sc_window_cases {x y v w:ℚ} {p epsNu:Bool} {i4:Info4} {i3:Info3}
    (hx:0 < x) (hy:0 < y) (hwl:3 / 4 * v ≤ w) (hwh:w ≤ v)
    (h4:(4:ℚ) ^ i4.a4 * x ≤ v∧v < (4:ℚ) ^ (i4.a4 + 1) * x)
    (h3:(3:ℚ) ^ i3.b3 * y ≤ v∧v < (3:ℚ) ^ (i3.b3 + 1) * y) :
    let d1:Int:=if i4.p4 && i3.d3 then 1 else 0
    let d2:Int:=if epsNu && i4.q4 && i3.q3 then 1 else 0
    let d:Int:=i4.a4 + i3.b3 + d1 - d2
    let eff:Int:=if p then d1 - d2 - 1 else d1 - d2
    let s:ℚ:=if p then 2 else 1
    let t4:=s * (4:ℚ) ^ i4.a4 * x
    let t3:=s * (3:ℚ) ^ i3.b3 * y
    (scP x y p d w ↔
      if eff=0 then (max t4 t3 ≤ w∧w < min (4 * t4) (3 * t3))
      else if eff=1 then ((4 * t4 ≤ w∧w < 3 * t3)∨(3 * t3 ≤ w∧w < 4 * t4))
      else if eff = -1 then ((t4 ≤ w∧w < t3)∨(t3 ≤ w∧w < t4))
      else if eff = -2 then (max (t4 / 4) (t3 / 3) ≤ w∧w < min t4 t3)
      else False):=by
  intro d1 d2 d eff s t4 t3
  have hs_pos:0 < s:=by simp only [s]; split_ifs <;> norm_num
  have hts_eq:∀ q:ℚ,q ≤ (if p then w / 2 else w)↔s * q ≤ w:=by
    intro q; simp only [s]; cases p <;> simp <;> constructor <;> intro h <;> linarith
  have hts_lt:∀ q:ℚ,(if p then w / 2 else w) < q↔w < s * q:=by
    intro q; simp only [s]; cases p <;> simp <;> constructor <;> intro h <;> linarith
  have h4p:(4:ℚ) ^ (i4.a4 + 1) * x=4 * (4:ℚ) ^ i4.a4 * x:=by
    rw [zpow_add_one₀ (by norm_num:(4:ℚ)≠0)]; ring
  have h3p:(3:ℚ) ^ (i3.b3 + 1) * y=3 * (3:ℚ) ^ i3.b3 * y:=by
    rw [zpow_add_one₀ (by norm_num:(3:ℚ)≠0)]; ring
  have h4m:(4:ℚ) ^ (i4.a4 - 1) * x=(4:ℚ) ^ i4.a4 * x / 4:=by
    have:(4:ℚ) ^ i4.a4=4 * (4:ℚ) ^ (i4.a4 - 1):=by
      rw [show i4.a4=(i4.a4 - 1) + 1 by omega,zpow_add_one₀ (by norm_num:(4:ℚ)≠0)]; ring
    rw [this]; ring
  have h3m:(3:ℚ) ^ (i3.b3 - 1) * y=(3:ℚ) ^ i3.b3 * y / 3:=by
    have:(3:ℚ) ^ i3.b3=3 * (3:ℚ) ^ (i3.b3 - 1):=by
      rw [show i3.b3=(i3.b3 - 1) + 1 by omega,zpow_add_one₀ (by norm_num:(3:ℚ)≠0)]; ring
    rw [this]; ring
  have h4_pos:0 < (4:ℚ) ^ i4.a4 * x:=by positivity
  have h3_pos:0 < (3:ℚ) ^ i3.b3 * y:=by positivity
  have hv_pos:0 < v:=by linarith
  have hsum_eff:d - (if p then 1 else 0)=i4.a4 + i3.b3 + eff:=by
    simp only [d,eff]; cases p <;> simp <;> omega
  have heff_rng:eff=0∨eff=1∨eff = -1∨eff = -2:=by
    simp only [eff,d1,d2]; split_ifs <;> omega
  constructor
  · rintro ⟨a,b,hab,ha1,ha2,hb1,hb2⟩
    have ha1':=(hts_eq _).mp ha1; have ha2':=(hts_lt _).mp ha2
    have hb1':=(hts_eq _).mp hb1; have hb2':=(hts_lt _).mp hb2
    have hab_eq:(a - i4.a4) + (b - i3.b3)=eff:=by omega
    have ha_lo:i4.a4 - 1 ≤ a:=by
      by_contra hlt
      have:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 4) (show a + 1 ≤ i4.a4 - 1 by omega)) hx.le
      have:w < s * ((4:ℚ) ^ (i4.a4 - 1) * x):=lt_of_lt_of_le ha2' (by nlinarith)
      rw [h4m] at this
      have:s * ((4:ℚ) ^ i4.a4 * x / 4) ≤ 2 * (v / 4):=by simp only [s]; cases p <;> simp <;> nlinarith
      linarith
    have hb_lo:i3.b3 - 1 ≤ b:=by
      by_contra hlt
      have:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 3) (show b + 1 ≤ i3.b3 - 1 by omega)) hy.le
      have:w < s * ((3:ℚ) ^ (i3.b3 - 1) * y):=lt_of_lt_of_le hb2' (by nlinarith)
      rw [h3m] at this
      have:s * ((3:ℚ) ^ i3.b3 * y / 3) ≤ 2 * (v / 3):=by simp only [s]; cases p <;> simp <;> nlinarith
      linarith
    have ha_le0:a ≤ i4.a4:=by
      by_contra hgt
      have:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 4) (show i4.a4 + 1 ≤ a by omega)) hx.le
      have:s * ((4:ℚ) ^ (i4.a4 + 1) * x) ≤ w:=le_trans (by nlinarith) ha1'
      simp only [s] at this; cases p <;> simp at this <;> linarith
    have hb_le0:b ≤ i3.b3:=by
      by_contra hgt
      have:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 3) (show i3.b3 + 1 ≤ b by omega)) hy.le
      have:s * ((3:ℚ) ^ (i3.b3 + 1) * y) ≤ w:=le_trans (by nlinarith) hb1'
      simp only [s] at this; cases p <;> simp at this <;> linarith
    rcases heff_rng with he | he | he | he
    · rw [if_pos he]
      have hae:a=i4.a4:=by omega
      have hbe:b=i3.b3:=by omega
      subst hae hbe; rw [h4p] at ha2'; rw [h3p] at hb2'
      exact ⟨max_le (by simp only [t4]; linarith) (by simp only [t3]; linarith),
             lt_min (by simp only [t4]; linarith) (by simp only [t3]; linarith)⟩
    · omega
    · rw [if_neg (by omega),if_neg (by omega),if_pos he]
      rcases (show (a=i4.a4∧b=i3.b3 - 1)∨(a=i4.a4 - 1∧b=i3.b3) by omega) with ⟨hae,hbe⟩ | ⟨hae,hbe⟩
      · subst hae hbe; left
        have:(3:ℚ) ^ (i3.b3 - 1 + 1) * y=(3:ℚ) ^ i3.b3 * y:=by rw [show i3.b3 - 1 + 1=i3.b3 by omega]
        rw [this] at hb2'; exact ⟨by simp only [t4]; linarith,by simp only [t3]; linarith⟩
      · subst hae hbe; right
        have:(4:ℚ) ^ (i4.a4 - 1 + 1) * x=(4:ℚ) ^ i4.a4 * x:=by rw [show i4.a4 - 1 + 1=i4.a4 by omega]
        rw [this] at ha2'; exact ⟨by simp only [t3]; linarith,by simp only [t4]; linarith⟩
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he]
      have hae:a=i4.a4 - 1:=by omega
      have hbe:b=i3.b3 - 1:=by omega
      subst hae hbe
      have ha2_eq:(4:ℚ) ^ (i4.a4 - 1 + 1) * x=(4:ℚ) ^ i4.a4 * x:=by rw [show i4.a4 - 1 + 1=i4.a4 by omega]
      have hb2_eq:(3:ℚ) ^ (i3.b3 - 1 + 1) * y=(3:ℚ) ^ i3.b3 * y:=by rw [show i3.b3 - 1 + 1=i3.b3 by omega]
      rw [h4m] at ha1'; rw [h3m] at hb1'; rw [ha2_eq] at ha2'; rw [hb2_eq] at hb2'
      exact ⟨max_le (by simp only [t4]; linarith) (by simp only [t3]; linarith),
             lt_min (by simp only [t4]; linarith) (by simp only [t3]; linarith)⟩
  · intro hw
    rcases heff_rng with he | he | he | he
    · rw [if_pos he] at hw
      refine ⟨i4.a4,i3.b3,by omega,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_⟩
      · have:=le_trans (le_max_left t4 t3) hw.1; simp only [t4] at this; linarith
      · rw [h4p]; have:=lt_of_lt_of_le hw.2 (min_le_left (4 * t4) (3 * t3)); simp only [t4] at this; linarith
      · have:=le_trans (le_max_right t4 t3) hw.1; simp only [t3] at this; linarith
      · rw [h3p]; have:=lt_of_lt_of_le hw.2 (min_le_right (4 * t4) (3 * t3)); simp only [t3] at this; linarith
    · rw [if_neg (by omega),if_pos he] at hw
      rcases hw with ⟨hl,_⟩ | ⟨hl,_⟩
      · exfalso; simp only [t4,s] at hl; cases p <;> simp at hl <;> linarith
      · exfalso; simp only [t3,s] at hl; cases p <;> simp at hl <;> linarith
    · rw [if_neg (by omega),if_neg (by omega),if_pos he] at hw
      rcases hw with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · refine ⟨i4.a4,i3.b3 - 1,by omega,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_⟩
        · simp only [t4] at hl; linarith
        · rw [h4p]; have hs1:1 ≤ s:=by simp only [s]; split_ifs <;> norm_num
          have h4v:4 * (4:ℚ) ^ i4.a4 * x ≤ s * (4 * (4:ℚ) ^ i4.a4 * x):=le_mul_of_one_le_left (by positivity) hs1
          linarith
        · rw [h3m]; simp only [s]; cases p <;> simp <;> linarith
        · have:(3:ℚ) ^ (i3.b3 - 1 + 1) * y=(3:ℚ) ^ i3.b3 * y:=by rw [show i3.b3 - 1 + 1=i3.b3 by omega]
          rw [this]; simp only [t3] at hr; linarith
      · refine ⟨i4.a4 - 1,i3.b3,by omega,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_⟩
        · rw [h4m]; simp only [s]; cases p <;> simp <;> linarith
        · have:(4:ℚ) ^ (i4.a4 - 1 + 1) * x=(4:ℚ) ^ i4.a4 * x:=by rw [show i4.a4 - 1 + 1=i4.a4 by omega]
          rw [this]; simp only [t4] at hr; linarith
        · simp only [t3] at hl; linarith
        · rw [h3p]; have hs1:1 ≤ s:=by simp only [s]; split_ifs <;> norm_num
          have h3v:3 * (3:ℚ) ^ i3.b3 * y ≤ s * (3 * (3:ℚ) ^ i3.b3 * y):=le_mul_of_one_le_left (by positivity) hs1
          linarith
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he] at hw
      refine ⟨i4.a4 - 1,i3.b3 - 1,by omega,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_⟩
      · rw [h4m,show s * ((4:ℚ) ^ i4.a4 * x / 4)=t4 / 4 by dsimp only [t4]; ring]
        exact le_trans (le_max_left (t4 / 4) (t3 / 3)) hw.1
      · have heq:(4:ℚ) ^ (i4.a4 - 1 + 1) * x=(4:ℚ) ^ i4.a4 * x:=by rw [show i4.a4 - 1 + 1=i4.a4 by omega]
        rw [heq]; have hlt:=lt_of_lt_of_le hw.2 (min_le_left t4 t3); dsimp only [t4] at hlt; linarith
      · rw [h3m,show s * ((3:ℚ) ^ i3.b3 * y / 3)=t3 / 3 by dsimp only [t3]; ring]
        exact le_trans (le_max_right (t4 / 4) (t3 / 3)) hw.1
      · have heq:(3:ℚ) ^ (i3.b3 - 1 + 1) * y=(3:ℚ) ^ i3.b3 * y:=by rw [show i3.b3 - 1 + 1=i3.b3 by omega]
        rw [heq]; have hlt:=lt_of_lt_of_le hw.2 (min_le_right t4 t3); dsimp only [t3] at hlt; linarith
lemma solP_to_cell_hyps {e:Bool} {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3} {x y:ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr) (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (hsol:solP e x y) :
    ∃ s:ℕ×ℕ → Bool×ℚ,
      (∀ i j,1 ≤ i + j → i + j ≤ 5 →
        let v:=qVal (vNode (i,j)); let epsNu:=if i == 0 then e else true
        let i4:=listGetD info4 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
        let i3:=listGetD info3 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
        let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if epsNu && i4.q4 && i3.q3 then 1 else 0)
        3 / 4 * v ≤ (s (i,j)).2∧(s (i,j)).2 ≤ v∧scP x y (s (i,j)).1 d (s (i,j)).2 ∧
        (i + j < 5 → let a:=s (i + 1,j); let b:=s (i,j + 1); let r:=s (i,j)
          lbP v r.1 a b ≤ r.2∧(∀ w,lbP v r.1 a b ≤ w → scP x y r.1 d w → r.2 ≤ w) ∧
          (r.1≠i4.p4 → ∀ w,lbP v i4.p4 a b ≤ w → w ≤ v → ¬ scP x y i4.p4 d w))) ∧
      (let i4:=listGetD info4 0 ⟨0,false,0,false⟩; let i3:=listGetD info3 0 ⟨0,false,0,false⟩
       let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if e && i4.q4 && i3.q3 then 1 else 0)
       ∀ q w,lbP 1 q (s (1,0)) (s (0,1)) ≤ w → w ≤ 1 → ¬ scP x y q d w):=by
  have hx_pos:0 < x:=lt_trans (div_pos (by exact_mod_cast hxl_p.1) (by exact_mod_cast hxl_p.2)) hx_lo
  have hy_pos:0 < y:=lt_trans (div_pos (by exact_mod_cast hyl_p.1) (by exact_mod_cast hyl_p.2)) hy_lo
  rcases hsol with ⟨s,hnodes,d0,p40,htg0,hroot0⟩
  refine ⟨s,fun i j h1 h5 => ?_,?_⟩
  · have hn:=hnodes i j h1 h5
    have hmem:(i,j) ∈ allNodes:=allNodes_mem_iff h5
    have hcx:=checkX_at hxl_p hxr_p hx_lo hx_hi hmem hchk4
    have hcy:=checkY_at hyl_p hyr_p hy_lo hy_hi hmem hchk3
    rcases hn with ⟨d,p4,htg,hlo,hhi,hsc,hlt⟩
    have hv_eq:qVal (vNode (i,j))=1 / ((5:ℚ) ^ i * (7:ℚ) ^ j):=vNode_val (i,j)
    rw [← hv_eq] at htg hlo hhi hlt
    have he_eq:(if i=0 then e else true)=(if i == 0 then e else true):=by cases i <;> rfl
    rw [he_eq] at htg
    rcases tg_unique hx_pos hy_pos hcx hcy htg with ⟨rfl,rfl⟩
    exact ⟨hlo,hhi,hsc,hlt⟩
  · have hmem:(0,0) ∈ allNodes:=allNodes_mem_iff (by omega)
    have hcx:=checkX_at hxl_p hxr_p hx_lo hx_hi hmem hchk4
    have hcy:=checkY_at hyl_p hyr_p hy_lo hy_hi hmem hchk3
    have hv_eq:qVal (vNode (0,0))=1:=by simp [vNode,qVal]
    rw [← hv_eq] at htg0
    rcases tg_unique hx_pos hy_pos hcx hcy htg0 with ⟨_,rfl⟩
    simpa [nodeIdx] using hroot0
abbrev Term:=List (Nat×QRat)×QRat
structure Ineq where
  coeffs:List (Nat×QRat)
  rhs:QRat
  strict:Bool
def evalTermBounds (t:Term) (xl xr yl yr:QRat):QRat×QRat :=
  t.1.foldl (fun (lo,hi) (k,c) =>
    let (vlo,vhi):=if k == 0 then (xl,xr) else if k == 1 then (yl,yr) else ((0,1),(0,1))
    if qLe (0,1) c then (qAdd lo (qMul c vlo),qAdd hi (qMul c vhi))
    else (qAdd lo (qMul c vhi),qAdd hi (qMul c vlo))) (t.2,t.2)
def cmpPossible (a b:Term) (strict:Bool) (xl xr yl yr:QRat):Bool :=
  let (alo,_):=evalTermBounds a xl xr yl yr
  let (_,bhi):=evalTermBounds b xl xr yl yr
  if strict then qLt alo bhi else qLe alo bhi
def windowExprs (ij:Nat×Nat) (p epsRoot:Bool)
    (info4:List Info4) (info3:List Info3)
    (xl xr yl yr:QRat):List (List Ineq×List Term×Term×Bool) :=
  let k:=nodeIdx ij - 2
  let i4:=listGetD info4 k ⟨0,false,0,false⟩
  let i3:=listGetD info3 k ⟨0,false,0,false⟩
  let epsNu:=if ij.1 == 0 then epsRoot else true
  let d1:Int:=if i4.p4 && i3.d3 then 1 else 0
  let d2:Int:=if epsNu && i4.q4 && i3.q3 then 1 else 0
  let effDelta:Int:=if p then d1 - d2 - 1 else d1 - d2
  let scale:QRat:=if p then (2,1) else (1,1)
  let c4:=qMul scale (pow4Z i4.a4); let c3:=qMul scale (pow3Z i3.b3)
  let t4:Term:=([(0,c4)],(0,1)); let t3:Term:=([(1,c3)],(0,1))
  let t4Up:Term:=([(0,qMul (4,1) c4)],(0,1)); let t3Up:Term:=([(1,qMul (3,1) c3)],(0,1))
  let t4Dn:Term:=([(0,qMul (1,4) c4)],(0,1)); let t3Dn:Term:=([(1,qMul (1,3) c3)],(0,1))
  if effDelta == 0 then
    (if cmpPossible t4Up t3Up false xl xr yl yr then
      [([⟨[(0,qMul (4,1) c4),(1,qNeg (qMul (3,1) c3))],(0,1),false⟩],[t4,t3],t4Up,true)] else []) ++
    (if cmpPossible t3Up t4Up true xl xr yl yr then
      [([⟨[(1,qMul (3,1) c3),(0,qNeg (qMul (4,1) c4))],(0,1),true⟩],[t4,t3],t3Up,true)] else [])
  else if effDelta == 1 then
    let st1 := !cmpPossible t3Up t4Up true xl xr yl yr
    (if cmpPossible t4Up t3Up true xl xr yl yr then
      [([⟨[(0,qMul (4,1) c4),(1,qNeg (qMul (3,1) c3))],(0,1),st1⟩],[t4Up],t3Up,true)] else []) ++
    (if cmpPossible t3Up t4Up true xl xr yl yr then
      [([⟨[(1,qMul (3,1) c3),(0,qNeg (qMul (4,1) c4))],(0,1),true⟩],[t3Up],t4Up,true)] else [])
  else if effDelta == -1 then
    let st1 := !cmpPossible t3 t4 true xl xr yl yr
    (if cmpPossible t4 t3 true xl xr yl yr then
      [([⟨[(0,c4),(1,qNeg c3)],(0,1),st1⟩],[t4],t3,true)] else []) ++
    (if cmpPossible t3 t4 true xl xr yl yr then
      [([⟨[(1,c3),(0,qNeg c4)],(0,1),true⟩],[t3],t4,true)] else [])
  else if effDelta == -2 then
    (if cmpPossible t4 t3 false xl xr yl yr then
      [([⟨[(0,c4),(1,qNeg c3)],(0,1),false⟩],[t4Dn,t3Dn],t4,true)] else []) ++
    (if cmpPossible t3 t4 true xl xr yl yr then
      [([⟨[(1,c3),(0,qNeg c4)],(0,1),true⟩],[t4Dn,t3Dn],t3,true)] else [])
  else []
def lowerTermsFor (ij:Nat×Nat) (p p5 p7:Bool) (loTerms:List Term):List Term :=
  let v:=vNode ij
  let g5:QRat:=if p == p5 then (4,1) else (6,1)
  let g7:QRat:=if p == p7 then (4,1) else (6,1)
  ([],qMul (3,4) v) :: loTerms ++
    [([(nodeIdx (ij.1 + 1,ij.2),g5)],(0,1)),([(nodeIdx (ij.1,ij.2 + 1),g7)],(0,1))]
def addGeTerm (ineqs:List Ineq) (varIdx:Nat) (t:Term):List Ineq :=
  ⟨t.1++[(varIdx,(-1,1))],qNeg t.2,false⟩ :: ineqs
def addLeTerm (ineqs:List Ineq) (varIdx:Nat) (t:Term):List Ineq :=
  ⟨t.1.map (fun (k,c) => (k,qNeg c))++[(varIdx,(1,1))],t.2,false⟩ :: ineqs
def addWindowUpper (ineqs:List Ineq) (varIdx:Nat) (v:QRat) (hiTerm:Term) (hiStrict:Bool):List Ineq :=
  ⟨hiTerm.1.map (fun (k,c) => (k,qNeg c))++[(varIdx,(1,1))],hiTerm.2,hiStrict⟩ ::
  ⟨[(varIdx,(1,1))],v,false⟩ :: ineqs
def revAppend {α:Type}:List α → List α → List α
  | [],acc => acc
  | x :: xs,acc => revAppend xs (x :: acc)
def failIneqSecond (t hiTerm:Term) (hiStrict:Bool):Ineq :=
  ⟨hiTerm.1++t.1.map (fun (k,c) => (k,qNeg c)),qSub t.2 hiTerm.2,!hiStrict⟩
def failIneqFirst (t:Term) (v:QRat):Ineq :=
  ⟨t.1.map (fun (k,c) => (k,qNeg c)),qSub t.2 v,true⟩
def iNonneg:Int → Bool | Int.ofNat _ => true | Int.negSucc _ => false
def iNeg:Int → Bool | Int.ofNat _ => false | Int.negSucc _ => true
def iZero:Int → Bool | Int.ofNat 0 => true | _ => false
def qAddF (x y:QRat):QRat :=
  if iZero x.1 then y else if iZero y.1 then x
  else if Nat.beq x.2 y.2 then (Int.add x.1 y.1,x.2)
  else if Nat.beq (Nat.mod x.2 y.2) 0 then (Int.add x.1 (Int.mul y.1 (Int.ofNat (Nat.div x.2 y.2))),x.2)
  else if Nat.beq (Nat.mod y.2 x.2) 0 then (Int.add (Int.mul x.1 (Int.ofNat (Nat.div y.2 x.2))) y.1,y.2)
  else (Int.add (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2)),Nat.mul x.2 y.2)
def qMulNatF (x:QRat) (w:Nat):QRat :=
  if iZero x.1 then (0,1) else (Int.mul x.1 (Int.ofNat w),x.2)
def listSetAdd (l:List QRat) (idx:Nat) (dv:QRat):List QRat :=
  match l,idx with
  | [],_ => []
  | x :: xs,0 => qAddF x dv :: xs
  | x :: xs,k + 1 => x :: listSetAdd xs k dv
def checkFarkasGo (ineqs:List Ineq) (nLen:Nat):List (Nat×Nat) → List QRat → QRat → Bool → Bool
  | [],cols,rhsSum,hasStrict => cols.all (fun c => iNonneg c.1) && (iNeg rhsSum.1 || (iZero rhsSum.1 && hasStrict))
  | (idx,w) :: rest,cols,rhsSum,hasStrict =>
    if Nat.beq w 0 then false else if Nat.ble nLen idx then false
    else
      let ineq:=listGetD ineqs (Nat.sub (Nat.sub nLen 1) idx) ⟨[],(0,1),false⟩
      let cols':=ineq.coeffs.foldl (fun cs (k,c) => listSetAdd cs k (qMulNatF c w)) cols
      let rhs':=qAddF rhsSum (qMulNatF ineq.rhs w)
      checkFarkasGo ineqs nLen rest cols' rhs' (hasStrict || ineq.strict)
def checkFarkas (ineqs:List Ineq) (pairs:List (Nat×Nat)):Bool :=
  match pairs with
  | [] => false
  | _ => checkFarkasGo ineqs ineqs.length pairs (List.replicate 23 (0,1)) (0,1) false
inductive TaggedTree where
  | early (targetIdx:Nat) (pairs:List (Nat×Nat))
  | leaf (pairs:List (Nat×Nat))
  | split (pos:Nat) (children:List TaggedTree)
def readPairs:Nat → List Nat → Option (List (Nat×Nat)×List Nat)
  | 0,r => some ([],r)
  | k + 1,i :: w :: r =>
    match readPairs k r with
    | some (ps,r2) => some ((i,w) :: ps,r2)
    | none => none
  | _,_ => none
def decodeStep (fuel:Nat) (stream:List Nat)
    (stack:List (Nat×Nat×List TaggedTree)) (top:List TaggedTree):Option (List TaggedTree) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match stack with
    | (pos,0,acc) :: restStack =>
      let node:=TaggedTree.split pos acc.reverse
      match restStack with
      | [] => decodeStep fuel' stream [] (node :: top)
      | (p2,r2,a2) :: rs2 => decodeStep fuel' stream ((p2,r2,node :: a2) :: rs2) top
    | (pos,k + 1,acc) :: restStack =>
      match stream with
      | 0 :: tidx :: n :: rest =>
        match readPairs n rest with
        | some (ps,r2) => decodeStep fuel' r2 ((pos,k,.early tidx ps :: acc) :: restStack) top
        | none => none
      | 1 :: n :: rest =>
        match readPairs n rest with
        | some (ps,r2) => decodeStep fuel' r2 ((pos,k,.leaf ps :: acc) :: restStack) top
        | none => none
      | 2 :: pos2 :: m :: rest => decodeStep fuel' rest ((pos2,m,[]) :: (pos,k,acc) :: restStack) top
      | _ => none
    | [] =>
      match stream with
      | [] => some top.reverse
      | 0 :: tidx :: n :: rest =>
        match readPairs n rest with
        | some (ps,r2) => decodeStep fuel' r2 [] (.early tidx ps :: top)
        | none => none
      | 1 :: n :: rest =>
        match readPairs n rest with
        | some (ps,r2) => decodeStep fuel' r2 [] (.leaf ps :: top)
        | none => none
      | 2 :: pos2 :: m :: rest => decodeStep fuel' rest [(pos2,m,[])] top
      | _ => none
def decodeWordVarints:Nat → Nat → Nat → Nat → List Nat → (Nat×Nat×List Nat)
  | 0,_,cur,shift,acc => (cur,shift,acc)
  | k + 1,v,cur,shift,acc =>
    let b:=Nat.land v 255; let v':=Nat.shiftRight v 8
    let cur':=Nat.add cur (Nat.mul (Nat.land b 127) shift)
    if Nat.ble b 127 then decodeWordVarints k v' 0 1 (cur' :: acc)
    else decodeWordVarints k v' cur' (Nat.shiftLeft shift 7) acc
def decodeChunkVarints:List Nat → Nat → Nat → Nat → List Nat → (Nat×Nat×List Nat)
  | [],_,cur,shift,acc => (cur,shift,acc)
  | v :: vs,rem,cur,shift,acc =>
    let take:=if Nat.ble 128 rem then 128 else rem
    let (cur',shift',acc'):=decodeWordVarints take v cur shift acc
    decodeChunkVarints vs (Nat.sub rem take) cur' shift' acc'
def decodeAllVarintsGo:List (List Nat) → Nat → Nat → Nat → List Nat → List Nat
  | [],_,_,_,acc => acc.reverse
  | c :: cs,rem,cur,shift,acc =>
    let clen:=Nat.mul c.length 128
    let used:=if Nat.ble clen rem then clen else rem
    let (cur',shift',acc'):=decodeChunkVarints c used cur shift acc
    decodeAllVarintsGo cs (Nat.sub rem used) cur' shift' acc'
def decodeTrees (nBytes:Nat) (l:List (List Nat)):Option (List TaggedTree) :=
  match decodeAllVarintsGo l nBytes 0 1 [] with
  | m :: rest =>
    match decodeStep (Nat.add rest.length 2) rest [] [] with
    | some ts => if Nat.beq ts.length m then some ts else none
    | none => none
  | [] => none
mutual
def checkTree:TaggedTree → List Ineq → List ((Nat×Nat)×List Term) → Bool
  | .early _ _,_,_ => false
  | .leaf pairs,ineqs,_ => checkFarkas ineqs pairs
  | .split pos children,ineqs,imax =>
    match imax[pos]? with
    | none => false
    | some (ij,terms) => checkTreeList children terms ineqs (nodeIdx ij) (imax.take pos++imax.drop (pos + 1))
def checkTreeList:List TaggedTree → List Term → List Ineq → Nat → List ((Nat×Nat)×List Term) → Bool
  | [],[],_,_,_ => true
  | ch :: chs,t :: ts,ineqs,zIdx,rem =>
    checkTree ch (addLeTerm ineqs zIdx t) rem && checkTreeList chs ts ineqs zIdx rem
  | _,_,_,_,_ => false
end
def getPiMap (piMap:List ((Nat×Nat)×Bool)) (ij:Nat×Nat):Bool :=
  match piMap.find? (fun (k,_) => k == ij) with | some (_,b) => b | none => false
def evalTermBoundsN (t:Term) (xl xr yl yr:NRat):NRat×NRat :=
  match t.1 with
  | [] => (toNRat t.2,toNRat t.2)
  | [(k,c)] =>
    let (vlo,vhi):=if k == 0 then (xl,xr) else if k == 1 then (yl,yr) else ((0,1),(0,1))
    let cn:=toNRat c; (nMul cn vlo,nMul cn vhi)
  | _ => ((0,1),(0,1))
structure PreWin where
  bIneqs:List Ineq
  loTerms:List Term
  loMin:NRat
  loMax:NRat
  hiTerm:Term
  hiLo:NRat
  hiHi:NRat
  hiStrict:Bool
def precomputeWin (xl xr yl yr:QRat) (w:List Ineq×List Term×Term×Bool):PreWin :=
  let (bIneqs,loTerms,hiTerm,hiStrict):=w
  let xln:=toNRat xl; let xrn:=toNRat xr; let yln:=toNRat yl; let yrn:=toNRat yr
  let lbs:=loTerms.map (fun lt => evalTermBoundsN lt xln xrn yln yrn)
  let loMin:=lbs.foldl (fun m (l,_) => nMax m l) (0,1)
  let loMax:=lbs.foldl (fun m (_,h) => nMax m h) (0,1)
  let (hiLo,hiHi):=evalTermBoundsN hiTerm xln xrn yln yrn
  ⟨bIneqs,loTerms,loMin,loMax,hiTerm,hiLo,hiHi,hiStrict⟩
def getNB (nodeBounds:List (Nat×NRat×NRat)) (k:Nat):NRat×NRat :=
  match nodeBounds.find? (fun x => x.1 == k) with | some (_,b) => b | none => ((0,1),(0,1))
def evalChildBound (nodeBounds:List (Nat×NRat×NRat)) (k g:Nat):NRat×NRat :=
  let (l,h):=getNB nodeBounds k; ((g * l.1,l.2),(g * h.1,h.2))
inductive LazyIneq where
  | raw (ineqs:List Ineq)
  | leaf (bIneqs:List Ineq) (zIdx:Nat) (baseV:QRat) (loTerms:List Term) (v:QRat) (hiTerm:Term) (hs:Bool)
  | node (bIneqs:List Ineq) (zIdx:Nat) (terms:List Term) (v:QRat) (hiTerm:Term) (hs:Bool)
def evalLazyIneqs:List LazyIneq → List Ineq
  | [] => []
  | act :: rest =>
    let base:=evalLazyIneqs rest
    match act with
    | .raw l => revAppend l base
    | .leaf bIneqs zIdx baseV loTerms v hiTerm hs =>
      let b1:=addGeTerm (revAppend bIneqs base) zIdx ([],baseV)
      addWindowUpper (loTerms.foldl (fun ineqs lt => addGeTerm ineqs zIdx lt) b1) zIdx v hiTerm hs
    | .node bIneqs zIdx terms v hiTerm hs =>
      addWindowUpper (terms.foldl (fun ineqs t => addGeTerm ineqs zIdx t) (revAppend bIneqs base)) zIdx v hiTerm hs
def checkDfsGo (xl xr yl yr:QRat) (xln xrn yln yrn:NRat) (info4:List Info4)
    (winMap:List (List PreWin)) (idx remLeaves:Nat) (order:List (Nat×Nat))
    (curActs:List LazyIneq) (piMap:List ((Nat×Nat)×Bool))
    (nodeBounds:List (Nat×NRat×NRat)) (imax:List ((Nat×Nat)×List Term))
    (ts:List TaggedTree):Option (List TaggedTree) :=
  let getWins (ij:Nat×Nat) (p:Bool):List PreWin :=
    listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
  let hitEarly:Option (Option (List TaggedTree)) :=
    match remLeaves,ts with
    | 0,.early tidx pairs :: rest =>
      if idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs then some (some rest) else none
    | _,_ => none
  match hitEarly with
  | some res => res
  | none =>
    match order with
    | ij :: restOrder =>
      let v:=vNode ij; let vn:NRat:=(1,5 ^ ij.1 * 7 ^ ij.2); let zIdx:=nodeIdx ij
      match remLeaves with
      | rL + 1 =>
        [false,true].foldl (fun st p =>
          (getWins ij p).foldl (fun st2 pw =>
            match st2 with
            | none => none
            | some curTs =>
              let baseVn:NRat:=(3,4 * (5 ^ ij.1 * 7 ^ ij.2))
              let loB:=nMax baseVn pw.loMin; let hiB:=nMin vn pw.hiHi
              if (if pw.hiStrict then nLe hiB loB else nLt hiB loB) then some curTs
              else
                let act:=LazyIneq.leaf pw.bIneqs zIdx (qMul (3,4) v) pw.loTerms v pw.hiTerm pw.hiStrict
                checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap (idx + 1) rL restOrder
                  (act :: curActs) ((ij,p) :: piMap) ((zIdx,(loB,hiB)) :: nodeBounds) imax curTs) st) (some ts)
      | 0 =>
        let pPref:=(listGetD info4 (zIdx - 2) ⟨0,false,0,false⟩).p4
        let idx5:=nodeIdx (ij.1 + 1,ij.2); let idx7:=nodeIdx (ij.1,ij.2 + 1)
        let p5:=getPiMap piMap (ij.1 + 1,ij.2); let p7:=getPiMap piMap (ij.1,ij.2 + 1)
        let winsPref:=getWins ij pPref; let baseVn:NRat:=(3,4 * (5 ^ ij.1 * 7 ^ ij.2))
        let (stAfterPref,prefCanFail) :=
          winsPref.foldl (fun (st,cf) pw =>
            match st with
            | none => (none,cf)
            | some curTs =>
              let g5:Nat:=if pPref == p5 then 4 else 6; let g7:Nat:=if pPref == p7 then 4 else 6
              let (l5,h5):=evalChildBound nodeBounds idx5 g5
              let (l7,h7):=evalChildBound nodeBounds idx7 g7
              let zLo:=nMax (nMax baseVn pw.loMin) (nMax l5 l7)
              let zHi:=nMax (nMax baseVn pw.loMax) (nMax h5 h7)
              if nLt vn zLo || (if pw.hiStrict then nLe pw.hiHi zLo else nLt pw.hiHi zLo) then (some curTs,true)
              else
                let cf':=cf || nLt vn zHi || (if pw.hiStrict then nLe pw.hiLo zHi else nLt pw.hiLo zHi)
                let terms:=lowerTermsFor ij pPref p5 p7 pw.loTerms
                let act:=LazyIneq.node pw.bIneqs zIdx terms v pw.hiTerm pw.hiStrict
                (checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap (idx + 1) 0 restOrder (act :: curActs)
                  ((ij,pPref) :: piMap) ((zIdx,(zLo,nMin zHi (nMin vn pw.hiHi))) :: nodeBounds)
                  (imax++[(ij,terms)]) curTs,cf')) (some ts,winsPref.isEmpty)
        if !prefCanFail then stAfterPref
        else
          let winsAlt:=getWins ij (!pPref)
          let stAfter1:=winsPref.foldl (fun st pw =>
            let g5:Nat:=if pPref == p5 then 4 else 6; let g7:Nat:=if pPref == p7 then 4 else 6
            let h5:=(evalChildBound nodeBounds idx5 g5).2; let h7:=(evalChildBound nodeBounds idx7 g7).2
            let terms:=lowerTermsFor ij pPref p5 p7 pw.loTerms
            let getTHi (t:Term):NRat :=
              match t.1 with
              | [] => baseVn
              | [(k,_)] => if k == 0 || k == 1 then (evalTermBoundsN t xln xrn yln yrn).2 else if k == idx5 then h5 else h7
              | _ => (0,1)
            let failOpts:=terms.foldl (fun facc t =>
              let tHi:=getTHi t
              let f1:=if nLt vn tHi then facc++[[failIneqFirst t v]] else facc
              if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then f1++[[failIneqSecond t pw.hiTerm pw.hiStrict]] else f1) []
            failOpts.foldl (fun st2 fIneqs =>
              winsAlt.foldl (fun st3 pw2 =>
                match st3 with
                | none => none
                | some curTs =>
                  let g5a:Nat:=if (!pPref) == p5 then 4 else 6; let g7a:Nat:=if (!pPref) == p7 then 4 else 6
                  let (l5a,h5a):=evalChildBound nodeBounds idx5 g5a
                  let (l7a,h7a):=evalChildBound nodeBounds idx7 g7a
                  let z2Lo:=nMax (nMax baseVn pw2.loMin) (nMax l5a l7a)
                  let z2Hi:=nMax (nMax baseVn pw2.loMax) (nMax h5a h7a)
                  if nLt vn z2Lo || (if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) then some curTs
                  else
                    let terms2:=lowerTermsFor ij (!pPref) p5 p7 pw2.loTerms
                    let act:=LazyIneq.node pw2.bIneqs zIdx terms2 v pw2.hiTerm pw2.hiStrict
                    checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap (idx + 1) 0 restOrder
                      (act :: LazyIneq.raw fIneqs :: LazyIneq.raw pw.bIneqs :: curActs) ((ij,!pPref) :: piMap)
                      ((zIdx,(z2Lo,nMin z2Hi (nMin vn pw2.hiHi))) :: nodeBounds) (imax++[(ij,terms2)]) curTs) st2) st) stAfterPref
          if !winsPref.isEmpty then stAfter1
          else
            winsAlt.foldl (fun st3 pw2 =>
              match st3 with
              | none => none
              | some curTs =>
                let g5a:Nat:=if (!pPref) == p5 then 4 else 6; let g7a:Nat:=if (!pPref) == p7 then 4 else 6
                let (l5a,h5a):=evalChildBound nodeBounds idx5 g5a
                let (l7a,h7a):=evalChildBound nodeBounds idx7 g7a
                let z2Lo:=nMax (nMax baseVn pw2.loMin) (nMax l5a l7a)
                let z2Hi:=nMax (nMax baseVn pw2.loMax) (nMax h5a h7a)
                if nLt vn z2Lo || (if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) then some curTs
                else
                  let terms2:=lowerTermsFor ij (!pPref) p5 p7 pw2.loTerms
                  let act:=LazyIneq.node pw2.bIneqs zIdx terms2 v pw2.hiTerm pw2.hiStrict
                  checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap (idx + 1) 0 restOrder
                    (act :: curActs) ((ij,!pPref) :: piMap)
                    ((zIdx,(z2Lo,nMin z2Hi (nMin vn pw2.hiHi))) :: nodeBounds) (imax++[(ij,terms2)]) curTs) stAfter1
    | [] =>
      let p5:=getPiMap piMap (1,0); let p7:=getPiMap piMap (0,1)
      let idx5:=nodeIdx (1,0); let idx7:=nodeIdx (0,1)
      let h5:=(getNB nodeBounds idx5).2; let h7:=(getNB nodeBounds idx7).2
      let getOpts (pRoot:Bool):List (List Ineq) :=
        let wins:=getWins (0,0) pRoot
        if wins.isEmpty then [[]]
        else
          wins.foldl (fun acc pw =>
            let tsR:=lowerTermsFor (0,0) pRoot p5 p7 pw.loTerms
            tsR.foldl (fun acc2 t =>
              let tHi:NRat:=match t.1 with
                | [] => (3,4)
                | [(k,_)] =>
                  if k == 0 || k == 1 then (evalTermBoundsN t xln xrn yln yrn).2
                  else if k == idx5 then nMul (if pRoot == p5 then (4,1) else (6,1)) h5
                  else nMul (if pRoot == p7 then (4,1) else (6,1)) h7
                | _ => (0,1)
              let a1:=if nLt (1,1) tHi then acc2++[pw.bIneqs++[failIneqFirst t (1,1)]] else acc2
              if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then
                a1++[pw.bIneqs++[failIneqSecond t pw.hiTerm pw.hiStrict]] else a1) acc) []
      let opts0:=getOpts false; let opts1:=getOpts true
      if opts0.isEmpty || opts1.isEmpty then some ts
      else
        let curIneqs:=evalLazyIneqs curActs
        opts0.foldl (fun st o0 =>
          opts1.foldl (fun st2 o1 =>
            match st2 with
            | some (tr :: rest) => if checkTree tr (revAppend o1 (revAppend o0 curIneqs)) imax then some rest else none
            | _ => none) st) (some ts)
def mkWinMap (epsRoot:Bool) (xl xr yl yr:QRat) (info4:List Info4) (info3:List Info3):List (List PreWin) :=
  allNodes.flatMap fun ij =>
    [(windowExprs ij false epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr),
     (windowExprs ij true epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr)]
def checkDfs (epsRoot:Bool) (xl xr yl yr:QRat) (info4:List Info4) (info3:List Info3)
    (trees:List TaggedTree):Bool :=
  let baseIneqs:List Ineq :=
    [⟨[(0,(-1,1))],qNeg xl,true⟩,⟨[(0,(1,1))],xr,false⟩,
     ⟨[(1,(-1,1))],qNeg yl,true⟩,⟨[(1,(1,1))],yr,false⟩]
  match checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
      info4 (mkWinMap epsRoot xl xr yl yr info4 info3) 0 6 fullOrder [LazyIneq.raw baseIneqs] [] [] [] trees with
  | some [] => true | _ => false
def evalTerm (env:Nat → ℚ) (t:Term):ℚ :=
  t.1.foldl (fun acc (k,c) => acc + qVal c * env k) (qVal t.2)
def termPos (t:Term):Prop:=0 < t.2.2∧∀ p ∈ t.1,0 < p.2.2
def termVarsLt23 (t:Term):Prop:=∀ p ∈ t.1,p.1 < 23
def termNonneg (t:Term):Prop:=0 ≤ t.2.1∧∀ p ∈ t.1,0 ≤ p.2.1
def termValid23 (t:Term):Prop:=termPos t∧termVarsLt23 t
def evalIneq (env:Nat → ℚ) (iq:Ineq):Prop :=
  let lhs:=iq.coeffs.foldl (fun acc (k,c) => acc + qVal c * env k) 0
  if iq.strict then lhs < qVal iq.rhs else lhs ≤ qVal iq.rhs
def ineqPos (iq:Ineq):Prop:=0 < iq.rhs.2∧∀ p ∈ iq.coeffs,0 < p.2.2
def ineqVarsLt23 (iq:Ineq):Prop:=∀ p ∈ iq.coeffs,p.1 < 23
def ineqOk (env:Nat → ℚ) (iq:Ineq):Prop:=ineqPos iq∧ineqVarsLt23 iq∧evalIneq env iq
lemma revAppend_mem {α:Type} {a b:List α} {x:α}:x ∈ revAppend a b↔x ∈ a∨x ∈ b:=by
  induction a generalizing b with
  | nil => simp [revAppend]
  | cons h t ih => simp only [revAppend,ih,List.mem_cons]; tauto
lemma foldl_add_shift (env:Nat → ℚ) (l:List (Nat×QRat)) (a:ℚ) :
    l.foldl (fun acc (k,c) => acc + qVal c * env k) a =
    a + l.foldl (fun acc (k,c) => acc + qVal c * env k) 0:=by
  induction l generalizing a with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons,zero_add]
    rw [ih (a + qVal p.2 * env p.1),ih (qVal p.2 * env p.1)]; ring
lemma evalTerm_eq (env:Nat → ℚ) (t:Term) :
    evalTerm env t=t.1.foldl (fun acc (k,c) => acc + qVal c * env k) 0 + qVal t.2:=by
  simp only [evalTerm,foldl_add_shift env t.1 (qVal t.2)]; ring
lemma evalTerm_cons (env:Nat → ℚ) (k:Nat) (c:QRat) (tl:List (Nat×QRat)) (cn:QRat) :
    evalTerm env ((k,c) :: tl,cn)=qVal c * env k + evalTerm env (tl,cn):=by
  simp only [evalTerm,List.foldl_cons,foldl_add_shift env tl (qVal cn + qVal c * env k),
    foldl_add_shift env tl (qVal cn)]; ring
lemma coeffs_append (env:Nat → ℚ) (l1 l2:List (Nat×QRat)) (a:ℚ) :
    (l1++l2).foldl (fun acc (k,c) => acc + qVal c * env k) a =
    l1.foldl (fun acc (k,c) => acc + qVal c * env k) a + l2.foldl (fun acc (k,c) => acc + qVal c * env k) 0:=by
  rw [List.foldl_append,foldl_add_shift]
lemma coeffs_map_neg (env:Nat → ℚ) (l:List (Nat×QRat)) (a:ℚ) :
    (l.map fun (k,c) => (k,qNeg c)).foldl (fun acc (k,c) => acc + qVal c * env k) a =
    a - l.foldl (fun acc (k,c) => acc + qVal c * env k) 0:=by
  induction l generalizing a with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.foldl_cons,qNeg_val,neg_mul,zero_add]
    rw [ih (a + -(qVal p.2 * env p.1)),foldl_add_shift env ps (qVal p.2 * env p.1)]; ring
lemma iNonneg_iff (z:Int):iNonneg z=true↔0 ≤ z:=by cases z <;> simp [iNonneg] <;> omega
lemma iNeg_iff (z:Int):iNeg z=true↔z < 0:=by cases z <;> simp [iNeg] <;> omega
lemma iZero_iff (z:Int):iZero z=true↔z=0:=by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | succ m => constructor <;> intro h <;> cases h
  | negSucc n => simp [iZero]
lemma qAddF_eq (x y:QRat):qAddF x y=qAdd x y:=by
  unfold qAddF qAdd
  have h1:iZero x.1=(x.1 == 0):=by cases x.1 with | ofNat n => cases n <;> rfl | negSucc _ => rfl
  have h2:iZero y.1=(y.1 == 0):=by cases y.1 with | ofNat n => cases n <;> rfl | negSucc _ => rfl
  have h3:Nat.beq x.2 y.2=(x.2 == y.2):=Bool.eq_iff_iff.mpr (by rw [Nat.beq_eq,beq_iff_eq])
  have h4:Nat.beq (Nat.mod x.2 y.2) 0=(x.2 % y.2 == 0):=Bool.eq_iff_iff.mpr (by rw [Nat.beq_eq,beq_iff_eq]; rfl)
  have h5:Nat.beq (Nat.mod y.2 x.2) 0=(y.2 % x.2 == 0):=Bool.eq_iff_iff.mpr (by rw [Nat.beq_eq,beq_iff_eq]; rfl)
  rw [h1,h2,h3,h4,h5]; rfl
lemma qMulNatF_pos {x:QRat} {w:Nat} (hx:0 < x.2):0 < (qMulNatF x w).2:=by
  unfold qMulNatF; split_ifs; decide; exact hx
lemma qMulNatF_val (x:QRat) (w:Nat):qVal (qMulNatF x w)=(w:ℚ) * qVal x:=by
  unfold qMulNatF qVal; split_ifs with h
  · have:=(iZero_iff x.1).mp h; simp [this]
  · simp [Int.mul_def]; push_cast; ring
lemma listSetAdd_spec (cols:List QRat) (k:Nat) (dv:QRat) (env:Nat → ℚ)
    (hlen:cols.length=23) (hk:k < 23) (hc:∀ c ∈ cols,0 < c.2) (hdv:0 < dv.2) :
    (listSetAdd cols k dv).length=23∧(∀ c ∈ listSetAdd cols k dv,0 < c.2) ∧
    (∑ j ∈ Finset.range 23,qVal (listGetD (listSetAdd cols k dv) j (0,1)) * env j) =
    (∑ j ∈ Finset.range 23,qVal (listGetD cols j (0,1)) * env j) + qVal dv * env k:=by
  have hgen:∀ (l:List QRat) (i:Nat),i < l.length → (∀ c ∈ l,0 < c.2) →
      (listSetAdd l i dv).length=l.length∧(∀ c ∈ listSetAdd l i dv,0 < c.2) ∧
      ∀ j,listGetD (listSetAdd l i dv) j (0,1) =
        if j=i then qAdd (listGetD l i (0,1)) dv else listGetD l j (0,1):=by
    intro l; induction l with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi hxs; cases i with
      | zero =>
        refine ⟨rfl,fun c hcm => ?_,fun j => ?_⟩
        · rcases List.mem_cons.mp hcm with rfl | hcm'
          · rw [qAddF_eq]; exact qAdd_pos (hxs x List.mem_cons_self) hdv
          · exact hxs c (List.mem_cons_of_mem _ hcm')
        · cases j with | zero => simp [listSetAdd,listGetD,qAddF_eq] | succ j' => simp [listSetAdd,listGetD]
      | succ i' =>
        have ht:=ih i' (Nat.lt_of_succ_lt_succ hi) (fun c hc' => hxs c (List.mem_cons_of_mem _ hc'))
        refine ⟨by simp [listSetAdd,ht.1],fun c hcm => ?_,fun j => ?_⟩
        · rcases List.mem_cons.mp hcm with rfl | hcm'
          · exact hxs _ List.mem_cons_self
          · exact ht.2.1 c hcm'
        · cases j with
          | zero => simp [listSetAdd,listGetD]
          | succ j' => simp only [listSetAdd,listGetD,ht.2.2 j']; by_cases hj:j'=i' <;> simp [hj]
  have hg:=hgen cols k (by omega) hc
  refine ⟨hg.1.trans hlen,hg.2.1,?_⟩
  have hsum:∀ j ∈ Finset.range 23,
      qVal (listGetD (listSetAdd cols k dv) j (0,1)) * env j =
      qVal (listGetD cols j (0,1)) * env j + if j=k then qVal dv * env k else 0:=by
    intro j _; rw [hg.2.2 j]; split_ifs with hj
    · subst hj
      have hkp:0 < (listGetD cols j (0,1)).2:=by
        rw [listGetD_eq_getElem cols j (0,1) (by omega)]; exact hc _ (List.getElem_mem _)
      rw [qAdd_val hkp hdv]; ring
    · ring
  rw [Finset.sum_congr rfl hsum,Finset.sum_add_distrib,Finset.sum_ite_eq' _ k]; simp [hk]
lemma checkFarkas_sound (ineqs:List Ineq) (pairs:List (Nat×Nat)) (env:Nat → ℚ)
    (hineq:∀ iq ∈ ineqs,ineqOk env iq) (henv:∀ k < 23,0 ≤ env k)
    (hchk:checkFarkas ineqs pairs=true):False:=by
  have hgo:∀ (ps:List (Nat×Nat)) (cols:List QRat) (rhs:QRat) (hs:Bool),
      cols.length=23 → (∀ c ∈ cols,0 < c.2) → 0 < rhs.2 →
      (∑ j ∈ Finset.range 23,qVal (listGetD cols j (0,1)) * env j) ≤ qVal rhs →
      (hs=true → (∑ j ∈ Finset.range 23,qVal (listGetD cols j (0,1)) * env j) < qVal rhs) →
      checkFarkasGo ineqs ineqs.length ps cols rhs hs=true → False:=by
    intro ps; induction ps with
    | nil =>
      intro cols rhs hs hlen hc hr hle hlt hg
      simp only [checkFarkasGo,Bool.and_eq_true,Bool.or_eq_true] at hg
      have hnn:0 ≤ ∑ j ∈ Finset.range 23,qVal (listGetD cols j (0,1)) * env j:=by
        apply Finset.sum_nonneg; intro j hj
        have hjl:=List.mem_range.mp (Finset.mem_range.mp hj |> List.mem_range.mpr)
        have hcj:listGetD cols j (0,1) ∈ cols:=by rw [listGetD_eq_getElem cols j (0,1) (by omega)]; exact List.getElem_mem _
        have hcn:0 ≤ (listGetD cols j (0,1)).1:=(iNonneg_iff _).mp (List.all_eq_true.mp hg.1 _ hcj)
        exact mul_nonneg (div_nonneg (by exact_mod_cast hcn) (by exact_mod_cast (hc _ hcj).le)) (henv j (Finset.mem_range.mp hj))
      rcases hg.2 with hneg | ⟨hz,hst⟩
      · have:qVal rhs < 0:=div_neg_of_neg_of_pos (by exact_mod_cast (iNeg_iff _).mp hneg) (by exact_mod_cast hr)
        linarith
      · have:qVal rhs=0:=by simp [qVal,(iZero_iff _).mp hz]
        linarith [hlt hst]
    | cons p rest ih =>
      rcases p with ⟨idx,w⟩; intro cols rhs hs hlen hc hr hle hlt hg
      unfold checkFarkasGo at hg
      by_cases hw0:Nat.beq w 0=true
      · simp [hw0] at hg
      · rw [if_neg (by simpa using hw0)] at hg
        by_cases hge:Nat.ble ineqs.length idx=true
        · simp [hge] at hg
        · rw [if_neg (by simpa using hge)] at hg
          have hw_pos:0 < w:=Nat.pos_of_ne_zero (fun h => hw0 (Nat.beq_eq.mpr h))
          have hidx_lt:idx < ineqs.length:=Nat.lt_of_not_ge (fun h => hge (Nat.ble_eq.mpr h))
          set iq:=listGetD ineqs (Nat.sub (Nat.sub ineqs.length 1) idx) ⟨[],(0,1),false⟩
          have hiq_mem:iq ∈ ineqs:=by
            have hlt_i:ineqs.length - 1 - idx < ineqs.length:=by omega
            change listGetD ineqs (ineqs.length - 1 - idx) _ ∈ ineqs
            rw [listGetD_eq_getElem ineqs _ _ hlt_i]; exact List.getElem_mem hlt_i
          have hiq:=hineq iq hiq_mem
          have hfold:∀ (cs:List (Nat×QRat)) (acc:List QRat),
              (∀ c ∈ cs,0 < c.2.2∧c.1 < 23) → acc.length=23 → (∀ c ∈ acc,0 < c.2) →
              let res:=cs.foldl (fun a (k,c) => listSetAdd a k (qMulNatF c w)) acc
              res.length=23∧(∀ c ∈ res,0 < c.2) ∧
              (∑ j ∈ Finset.range 23,qVal (listGetD res j (0,1)) * env j) =
              (∑ j ∈ Finset.range 23,qVal (listGetD acc j (0,1)) * env j) +
                (w:ℚ) * cs.foldl (fun s (k,c) => s + qVal c * env k) 0:=by
            intro cs; induction cs with
            | nil => intro acc _ hl hc'; exact ⟨hl,hc',by simp⟩
            | cons q qs ihq =>
              intro acc hcs hl hc'; have hq:=hcs q List.mem_cons_self
              have hst:=listSetAdd_spec acc q.1 (qMulNatF q.2 w) env hl hq.2 hc' (qMulNatF_pos hq.1)
              have ht:=ihq (listSetAdd acc q.1 (qMulNatF q.2 w)) (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hst.1 hst.2.1
              refine ⟨ht.1,ht.2.1,?_⟩
              dsimp only at ht ⊢; rw [List.foldl_cons,ht.2.2,hst.2.2,qMulNatF_val,List.foldl_cons,zero_add,
                foldl_add_shift env qs (qVal q.2 * env q.1)]; ring
          have hf:=hfold iq.coeffs cols (fun q hq => ⟨hiq.1.2 q hq,hiq.2.1 q hq⟩) hlen hc
          dsimp only [iq] at hg ⊢; simp only [qAddF_eq] at hg
          have hr':=qAdd_pos hr (qMulNatF_pos (w:=w) hiq.1.1)
          have hrv:qVal (qAdd rhs (qMulNatF iq.rhs w))=qVal rhs + (w:ℚ) * qVal iq.rhs:=by
            rw [qAdd_val hr (qMulNatF_pos (w:=w) hiq.1.1),qMulNatF_val]
          have hwq:(0:ℚ) < w:=by exact_mod_cast hw_pos
          have hev:=hiq.2.2; unfold evalIneq at hev
          apply ih _ _ (hs || iq.strict) hf.1 hf.2.1 hr'
          · rw [hf.2.2,hrv]
            cases hs':iq.strict
            · simp only [hs',Bool.false_eq_true,↓reduceIte] at hev; linarith [hle,mul_le_mul_of_nonneg_left hev hwq.le]
            · simp only [hs',↓reduceIte] at hev; linarith [hle,mul_le_mul_of_nonneg_left hev.le hwq.le]
          · intro hor; rw [hf.2.2,hrv]
            cases hs
            · cases hs2:iq.strict
              · simp only [Bool.false_or,hs2] at hor; cases hor
              · simp only [hs2,↓reduceIte] at hev; linarith [hle,mul_lt_mul_of_pos_left hev hwq]
            · cases hs2:iq.strict
              · simp only [hs2,Bool.false_eq_true,↓reduceIte] at hev; linarith [hlt rfl,mul_le_mul_of_nonneg_left hev hwq.le]
              · simp only [hs2,↓reduceIte] at hev; linarith [hlt rfl,mul_lt_mul_of_pos_left hev hwq]
          · exact hg
  cases pairs with
  | nil => simp [checkFarkas] at hchk
  | cons p ps =>
    unfold checkFarkas at hchk; dsimp only at hchk
    have h0 : ∑ j ∈ Finset.range 23,qVal (listGetD (List.replicate 23 (0,1)) j (0,1)) * env j=0:=by
      apply Finset.sum_eq_zero; intro j hj
      have hj':=Finset.mem_range.mp hj
      rw [listGetD_eq_getElem _ j _ (by simp [hj']),List.getElem_replicate]; simp [qVal]
    exact hgo (p :: ps) (List.replicate 23 (0,1)) (0,1) false (by simp)
      (fun c hc => by rw [List.mem_replicate] at hc; rw [hc.2]; decide) (by decide)
      (by rw [h0]; simp only [qVal]; norm_num) (fun h => by simp at h) hchk
lemma addGeTerm_ok {env:Nat → ℚ} {ineqs:List Ineq} {z:Nat} {t:Term}
    (hi:∀ iq ∈ ineqs,ineqOk env iq) (ht:termValid23 t) (hz:z < 23) (hle:evalTerm env t ≤ env z) :
    ∀ iq ∈ addGeTerm ineqs z t,ineqOk env iq:=by
  intro iq hm; rcases List.mem_cons.mp hm with rfl | hm'
  · refine ⟨⟨qNeg_pos ht.1.1,fun p hp => by
      rcases List.mem_append.mp hp with hp | hp; exact ht.1.2 p hp
      simp only [List.mem_singleton] at hp; rw [hp]; exact Nat.one_pos⟩,
      fun p hp => by
        rcases List.mem_append.mp hp with hp | hp; exact ht.2 p hp
        simp only [List.mem_singleton] at hp; subst hp; exact hz,?_⟩
    simp only [evalIneq,Bool.false_eq_true,↓reduceIte,coeffs_append,List.foldl_cons,List.foldl_nil,
      zero_add,qNeg_val]
    rw [show qVal (-1,1) = -1 by simp [qVal]]; rw [evalTerm_eq] at hle; linarith
  · exact hi iq hm'
lemma addLeTerm_ok {env:Nat → ℚ} {ineqs:List Ineq} {z:Nat} {t:Term}
    (hi:∀ iq ∈ ineqs,ineqOk env iq) (ht:termValid23 t) (hz:z < 23) (hle:env z ≤ evalTerm env t) :
    ∀ iq ∈ addLeTerm ineqs z t,ineqOk env iq:=by
  intro iq hm; rcases List.mem_cons.mp hm with rfl | hm'
  · refine ⟨⟨ht.1.1,fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨⟨k,c⟩,hm0,rfl⟩; exact qNeg_pos (ht.1.2 (k,c) hm0)
      · simp only [List.mem_singleton] at hp; rw [hp]; exact Nat.one_pos⟩,
      fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · rcases List.mem_map.mp hp with ⟨⟨k,c⟩,hm0,rfl⟩; exact ht.2 (k,c) hm0
        · simp only [List.mem_singleton] at hp; subst hp; exact hz,?_⟩
    simp only [evalIneq,Bool.false_eq_true,↓reduceIte,coeffs_append,coeffs_map_neg,List.foldl_cons,
      List.foldl_nil,zero_add]
    rw [evalTerm_eq] at hle; simp only [qVal] at hle ⊢; push_cast; ring_nf at hle ⊢; linarith
  · exact hi iq hm'
lemma addWindowUpper_ok {env:Nat → ℚ} {ineqs:List Ineq} {z:Nat} {v:QRat} {ht:Term} {hs:Bool}
    (hi:∀ iq ∈ ineqs,ineqOk env iq) (hv:0 < v.2) (htt:termValid23 ht) (hz:z < 23)
    (hzv:env z ≤ qVal v) (hzh:if hs then env z < evalTerm env ht else env z ≤ evalTerm env ht) :
    ∀ iq ∈ addWindowUpper ineqs z v ht hs,ineqOk env iq:=by
  intro iq hm; rcases List.mem_cons.mp hm with rfl | hm
  · refine ⟨⟨htt.1.1,fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨⟨k,c⟩,hm0,rfl⟩; exact qNeg_pos (htt.1.2 (k,c) hm0)
      · simp only [List.mem_singleton] at hp; rw [hp]; exact Nat.one_pos⟩,
      fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · rcases List.mem_map.mp hp with ⟨⟨k,c⟩,hm0,rfl⟩; exact htt.2 (k,c) hm0
        · simp only [List.mem_singleton] at hp; subst hp; exact hz,?_⟩
    simp only [evalIneq,coeffs_append,coeffs_map_neg,List.foldl_cons,List.foldl_nil,zero_add]
    rw [evalTerm_eq] at hzh; cases hs <;> simp only [Bool.false_eq_true,↓reduceIte] at hzh ⊢ <;>
      (simp only [qVal] at hzh ⊢; push_cast; ring_nf at hzh ⊢; linarith)
  · rcases List.mem_cons.mp hm with rfl | hm'
    · refine ⟨⟨hv,fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact Nat.one_pos⟩,
        fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hz,?_⟩
      simpa [evalIneq,qVal] using hzv
    · exact hi iq hm'
lemma failIneqFirst_ok {env:Nat → ℚ} {t:Term} {v:QRat}
    (ht:termValid23 t) (hv:0 < v.2) (hlt:qVal v < evalTerm env t) :
    ineqOk env (failIneqFirst t v):=by
  refine ⟨⟨qSub_pos ht.1.1 hv,fun p hp => by
    rcases List.mem_map.mp hp with ⟨⟨k,c⟩,hm0,rfl⟩; exact qNeg_pos (ht.1.2 (k,c) hm0)⟩,
    fun p hp => by rcases List.mem_map.mp hp with ⟨⟨k,c⟩,hm0,rfl⟩; exact ht.2 (k,c) hm0,?_⟩
  simp only [evalIneq,failIneqFirst,↓reduceIte,coeffs_map_neg,qSub_val ht.1.1 hv]
  rw [evalTerm_eq] at hlt; linarith
lemma failIneqSecond_ok {env:Nat → ℚ} {t hiTerm:Term} {hs:Bool}
    (ht:termValid23 t) (hh:termValid23 hiTerm)
    (hf:if hs then evalTerm env hiTerm ≤ evalTerm env t else evalTerm env hiTerm < evalTerm env t) :
    ineqOk env (failIneqSecond t hiTerm hs):=by
  refine ⟨⟨qSub_pos ht.1.1 hh.1.1,fun p hp => by
    rcases List.mem_append.mp hp with hp | hp; exact hh.1.2 p hp
    rcases List.mem_map.mp hp with ⟨⟨k,c⟩,hm0,rfl⟩; exact qNeg_pos (ht.1.2 (k,c) hm0)⟩,
    fun p hp => by
      rcases List.mem_append.mp hp with hp | hp; exact hh.2 p hp
      rcases List.mem_map.mp hp with ⟨⟨k,c⟩,hm0,rfl⟩; exact ht.2 (k,c) hm0,?_⟩
  simp only [evalIneq,failIneqSecond,coeffs_append,coeffs_map_neg,qSub_val ht.1.1 hh.1.1]
  rw [evalTerm_eq env t,evalTerm_eq env hiTerm] at hf
  cases hs <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at hf ⊢ <;> linarith
mutual
lemma checkTree_sound {env:Nat → ℚ} (henv:∀ k < 23,0 ≤ env k) :
    ∀ (tr:TaggedTree) (ineqs:List Ineq) (imax:List ((Nat×Nat)×List Term)),
      (∀ iq ∈ ineqs,ineqOk env iq) →
      (∀ p ∈ imax,p.1 ∈ allNodes∧∃ t ∈ p.2,termValid23 t∧env (nodeIdx p.1) ≤ evalTerm env t) →
      checkTree tr ineqs imax=true → False
  | .early _ _,_,_,_,_,h => by simp [checkTree] at h
  | .leaf ps,ineqs,_,hi,_,h => checkFarkas_sound ineqs ps env hi henv h
  | .split pos chs,ineqs,imax,hi,hm,h => by
    unfold checkTree at h; cases hget:imax[pos]? with
    | none => rw [hget] at h; simp at h
    | some p =>
      rw [hget] at h
      have hp_mem:p ∈ imax:=List.mem_of_getElem? hget
      have hpm:=hm p hp_mem
      rcases hpm.2 with ⟨t,htm,htv,htle⟩
      have hrem:∀ q ∈ imax.take pos++imax.drop (pos + 1),
          q.1 ∈ allNodes∧∃ t ∈ q.2,termValid23 t∧env (nodeIdx q.1) ≤ evalTerm env t:=fun q hq =>
        hm q (by rcases List.mem_append.mp hq with hq | hq; exact List.mem_of_mem_take hq; exact List.mem_of_mem_drop hq)
      have hzlt:nodeIdx p.1 < 23:=nodeIdx_lt23 (by
        have hall:(allNodes.all fun a => decide (a.1 + a.2 ≤ 5))=true:=by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall p.1 hpm.1))
      exact checkTreeList_sound henv chs p.2 ineqs (nodeIdx p.1) (imax.take pos++imax.drop (pos + 1))
        hi hzlt hrem h t htm htv htle
termination_by tr _ _ _ _ _ => sizeOf tr
lemma checkTreeList_sound {env:Nat → ℚ} (henv:∀ k < 23,0 ≤ env k) :
    ∀ (cs:List TaggedTree) (ts:List Term) (ineqs:List Ineq) (zIdx:Nat)
      (rem:List ((Nat×Nat)×List Term)),
      (∀ iq ∈ ineqs,ineqOk env iq) → zIdx < 23 →
      (∀ q ∈ rem,q.1 ∈ allNodes∧∃ t ∈ q.2,termValid23 t∧env (nodeIdx q.1) ≤ evalTerm env t) →
      checkTreeList cs ts ineqs zIdx rem=true →
      ∀ t0 ∈ ts,termValid23 t0 → env zIdx ≤ evalTerm env t0 → False
  | [],ts,_,_,_,_,_,_,h,t0,ht0,_,_ => by cases ts with | nil => simp at ht0 | cons _ _ => simp [checkTreeList] at h
  | _ :: _,[],_,_,_,_,_,_,h,_,_,_,_ => by simp [checkTreeList] at h
  | c :: cs',t1 :: ts',ineqs,zIdx,rem,hi,hz,hr,h,t0,ht0,htv0,hle0 => by
    simp only [checkTreeList,Bool.and_eq_true] at h
    rcases List.mem_cons.mp ht0 with rfl | ht0'
    · exact checkTree_sound henv c _ _ (addLeTerm_ok hi htv0 hz hle0) hr h.1
    · exact checkTreeList_sound henv cs' ts' ineqs zIdx rem hi hz hr h.2 t0 ht0' htv0 hle0
termination_by cs _ _ _ _ _ _ _ _ _ _ _ _ => sizeOf cs
end
def actValid (env:Nat → ℚ):LazyIneq → Prop
  | .raw l => ∀ iq ∈ l,ineqOk env iq
  | .leaf bi z bv lo v ht hs =>
    (∀ iq ∈ bi,ineqOk env iq)∧0 < bv.2∧0 < v.2∧z < 23∧termValid23 ht ∧
    (∀ t ∈ lo,termValid23 t∧evalTerm env t ≤ env z) ∧
    qVal bv ≤ env z∧env z ≤ qVal v∧(if hs then env z < evalTerm env ht else env z ≤ evalTerm env ht)
  | .node bi z ts v ht hs =>
    (∀ iq ∈ bi,ineqOk env iq)∧0 < v.2∧z < 23∧termValid23 ht ∧
    (∀ t ∈ ts,termValid23 t∧evalTerm env t ≤ env z) ∧
    env z ≤ qVal v∧(if hs then env z < evalTerm env ht else env z ≤ evalTerm env ht)
lemma evalLazyIneqs_ok {env:Nat → ℚ} {acts:List LazyIneq} (ha:∀ a ∈ acts,actValid env a) :
    ∀ iq ∈ evalLazyIneqs acts,ineqOk env iq:=by
  induction acts with
  | nil => intro _ h; simp [evalLazyIneqs] at h
  | cons a rest ih =>
    have hb:=ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    have h0:=ha a List.mem_cons_self
    cases a with
    | raw l =>
      intro iq hm; rcases revAppend_mem.mp hm with h1 | h2
      · exact h0 iq h1
      · exact hb iq h2
    | leaf bi z bv lo v ht hs =>
      dsimp only [actValid] at h0; rcases h0 with ⟨hbi,hbv,hv,hz,htt,hlo,hbl,hzv,hzh⟩
      have hb0:∀ iq ∈ revAppend bi (evalLazyIneqs rest),ineqOk env iq:=fun iq hm =>
        (revAppend_mem.mp hm).elim (hbi iq) (hb iq)
      have ht0:termValid23 ([],bv):=⟨⟨hbv,fun _ h => by simp at h⟩,fun _ h => by simp at h⟩
      have hb1:=addGeTerm_ok hb0 ht0 hz (by simpa [evalTerm] using hbl)
      have hfold:∀ (ls:List Term) (acc:List Ineq),(∀ iq ∈ acc,ineqOk env iq) →
          (∀ t ∈ ls,termValid23 t∧evalTerm env t ≤ env z) →
          ∀ iq ∈ ls.foldl (fun ineqs lt => addGeTerm ineqs z lt) acc,ineqOk env iq:=by
        intro ls; induction ls with
        | nil => intro acc hacc _; exact hacc
        | cons t ts iht =>
          intro acc hacc hls; exact iht _ (addGeTerm_ok hacc (hls t List.mem_cons_self).1 hz (hls t List.mem_cons_self).2)
            (fun x hx => hls x (List.mem_cons_of_mem _ hx))
      exact addWindowUpper_ok (hfold lo _ hb1 hlo) hv htt hz hzv hzh
    | node bi z ts v ht hs =>
      dsimp only [actValid] at h0; rcases h0 with ⟨hbi,hv,hz,htt,hts,hzv,hzh⟩
      have hb0:∀ iq ∈ revAppend bi (evalLazyIneqs rest),ineqOk env iq:=fun iq hm =>
        (revAppend_mem.mp hm).elim (hbi iq) (hb iq)
      have hfold:∀ (ls:List Term) (acc:List Ineq),(∀ iq ∈ acc,ineqOk env iq) →
          (∀ t ∈ ls,termValid23 t∧evalTerm env t ≤ env z) →
          ∀ iq ∈ ls.foldl (fun ineqs lt => addGeTerm ineqs z lt) acc,ineqOk env iq:=by
        intro ls; induction ls with
        | nil => intro acc hacc _; exact hacc
        | cons t ts iht =>
          intro acc hacc hls; exact iht _ (addGeTerm_ok hacc (hls t List.mem_cons_self).1 hz (hls t List.mem_cons_self).2)
            (fun x hx => hls x (List.mem_cons_of_mem _ hx))
      exact addWindowUpper_ok (hfold ts _ hb0 hts) hv htt hz hzv hzh
lemma evalTermBounds_sound {t:Term} {xl xr yl yr:QRat} {env:Nat → ℚ}
    (ht:termPos t) (hxl_p:0 < xl.2) (hxr_p:0 < xr.2) (hyl_p:0 < yl.2) (hyr_p:0 < yr.2)
    (hx1:qVal xl ≤ env 0) (hx2:env 0 ≤ qVal xr) (hy1:qVal yl ≤ env 1) (hy2:env 1 ≤ qVal yr)
    (hv0:∀ p ∈ t.1,p.1=0∨p.1=1) :
    let (lo,hi):=evalTermBounds t xl xr yl yr
    0 < lo.2∧0 < hi.2∧qVal lo ≤ evalTerm env t∧evalTerm env t ≤ qVal hi:=by
  have hf:∀ (l:List (Nat×QRat)) (a b:QRat) (s:ℚ),
      (∀ p ∈ l,0 < p.2.2∧(p.1=0∨p.1=1)) → 0 < a.2 → 0 < b.2 → qVal a ≤ s → s ≤ qVal b →
      let r:=l.foldl (fun (lo,hi) (k,c) =>
        let (vlo,vhi):=if k == 0 then (xl,xr) else if k == 1 then (yl,yr) else ((0,1),(0,1))
        if qLe (0,1) c then (qAdd lo (qMul c vlo),qAdd hi (qMul c vhi))
        else (qAdd lo (qMul c vhi),qAdd hi (qMul c vlo))) (a,b)
      0 < r.1.2∧0 < r.2.2∧qVal r.1 ≤ l.foldl (fun acc (k,c) => acc + qVal c * env k) s ∧
        l.foldl (fun acc (k,c) => acc + qVal c * env k) s ≤ qVal r.2:=by
    intro l; induction l with
    | nil => intro a b s _ ha hb h1 h2; exact ⟨ha,hb,h1,h2⟩
    | cons p ps ih =>
      intro a b s hl ha hb h1 h2; rcases p with ⟨k,c⟩
      have hp:=hl (k,c) List.mem_cons_self
      have hvb:0 < (if k == 0 then (xl,xr) else if k == 1 then (yl,yr) else ((0,1),(0,1))).1.2 ∧
          0 < (if k == 0 then (xl,xr) else if k == 1 then (yl,yr) else ((0,1),(0,1))).2.2 ∧
          qVal (if k == 0 then (xl,xr) else if k == 1 then (yl,yr) else ((0,1),(0,1))).1 ≤ env k ∧
          env k ≤ qVal (if k == 0 then (xl,xr) else if k == 1 then (yl,yr) else ((0,1),(0,1))).2:=by
        rcases hp.2 with rfl | rfl <;> simp [hxl_p,hxr_p,hyl_p,hyr_p,hx1,hx2,hy1,hy2]
      simp only [List.foldl_cons]
      have hvb_p1:0 < (if k == 0 then (xl,xr) else if k == 1 then (yl,yr) else ((0,1),(0,1))).1.2:=hvb.1
      have hvb_p2:0 < (if k == 0 then (xl,xr) else if k == 1 then (yl,yr) else ((0,1),(0,1))).2.2:=hvb.2.1
      by_cases hc:qLe (0,1) c=true
      · rw [if_pos hc]
        have hcn:0 ≤ qVal c:=by simpa [qVal] using (qLe_iff (by decide:0 < (0,1).2) hp.1).mp hc
        exact ih _ _ _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          (qAdd_pos ha (qMul_pos hp.1 hvb_p1)) (qAdd_pos hb (qMul_pos hp.1 hvb_p2))
          (by rw [qAdd_val ha (qMul_pos hp.1 hvb_p1),qMul_val hp.1 hvb_p1]; nlinarith [hvb.2.2.1])
          (by rw [qAdd_val hb (qMul_pos hp.1 hvb_p2),qMul_val hp.1 hvb_p2]; nlinarith [hvb.2.2.2])
      · rw [if_neg hc]
        have hcn:qVal c < 0:=lt_of_not_ge (fun hle => hc ((qLe_iff (by decide:0 < (0,1).2) hp.1).mpr (by simpa [qVal] using hle)))
        exact ih _ _ _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          (qAdd_pos ha (qMul_pos hp.1 hvb_p2)) (qAdd_pos hb (qMul_pos hp.1 hvb_p1))
          (by rw [qAdd_val ha (qMul_pos hp.1 hvb_p2),qMul_val hp.1 hvb_p2]; nlinarith [hvb.2.2.2])
          (by rw [qAdd_val hb (qMul_pos hp.1 hvb_p1),qMul_val hp.1 hvb_p1]; nlinarith [hvb.2.2.1])
  exact hf t.1 t.2 t.2 (qVal t.2) (fun p hp => ⟨ht.2 p hp,hv0 p hp⟩) ht.1 ht.1 le_rfl le_rfl
lemma evalTermBoundsN_sound {t:Term} {xl xr yl yr:QRat} {env:Nat → ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx1:qVal xl < env 0) (hx2:env 0 ≤ qVal xr) (hy1:qVal yl < env 1) (hy2:env 1 ≤ qVal yr)
    (hshape:(t.1=[]∧0 ≤ t.2.1∧0 < t.2.2)∨(∃ k c,t=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2)) :
    let (lo,hi):=evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
    0 < lo.2∧0 < hi.2∧nVal lo ≤ evalTerm env t∧evalTerm env t ≤ nVal hi ∧
    (t.1≠[] → nVal lo < evalTerm env t):=by
  rcases hshape with ⟨ht1,hnn,hdp⟩ | ⟨k,c,rfl,hk,hc1,hc2⟩
  · simp only [evalTermBoundsN,ht1,evalTerm,List.foldl_nil,toNRat_val hnn,toNRat_pos hdp]
    exact ⟨trivial,trivial,le_rfl,le_rfl,fun h => absurd rfl h⟩
  · have hcp:0 < qVal c:=div_pos (by exact_mod_cast hc1) (by exact_mod_cast hc2)
    rcases hk with rfl | rfl
    · simp only [evalTermBoundsN,evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal,beq_self_eq_true,↓reduceIte]
      have hlp:=nMul_pos (toNRat_pos hc2) (toNRat_pos hxl_p.2); have hhp:=nMul_pos (toNRat_pos hc2) (toNRat_pos hxr_p.2)
      have hlv:nVal (nMul (toNRat c) (toNRat xl))=qVal c * qVal xl:=by rw [nMul_val hc2 hxl_p.2,toNRat_val hc1.le,toNRat_val hxl_p.1.le]
      have hhv:nVal (nMul (toNRat c) (toNRat xr))=qVal c * qVal xr:=by rw [nMul_val hc2 hxr_p.2,toNRat_val hc1.le,toNRat_val hxr_p.1.le]
      have hlt:qVal c * qVal xl < qVal c * env 0:=mul_lt_mul_of_pos_left hx1 hcp
      have hle:qVal c * env 0 ≤ qVal c * qVal xr:=mul_le_mul_of_nonneg_left hx2 hcp.le
      exact ⟨hlp,hhp,by simp only [qVal] at hlv hlt ⊢; linarith,by simp only [qVal] at hhv hle ⊢; linarith,
        fun _ => by simp only [qVal] at hlv hlt ⊢; linarith⟩
    · simp only [evalTermBoundsN,evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal,
        show (1 == 0)=false from rfl,beq_self_eq_true,Bool.false_eq_true,↓reduceIte]
      have hlp:=nMul_pos (toNRat_pos hc2) (toNRat_pos hyl_p.2); have hhp:=nMul_pos (toNRat_pos hc2) (toNRat_pos hyr_p.2)
      have hlv:nVal (nMul (toNRat c) (toNRat yl))=qVal c * qVal yl:=by rw [nMul_val hc2 hyl_p.2,toNRat_val hc1.le,toNRat_val hyl_p.1.le]
      have hhv:nVal (nMul (toNRat c) (toNRat yr))=qVal c * qVal yr:=by rw [nMul_val hc2 hyr_p.2,toNRat_val hc1.le,toNRat_val hyr_p.1.le]
      have hlt:qVal c * qVal yl < qVal c * env 1:=mul_lt_mul_of_pos_left hy1 hcp
      have hle:qVal c * env 1 ≤ qVal c * qVal yr:=mul_le_mul_of_nonneg_left hy2 hcp.le
      exact ⟨hlp,hhp,by simp only [qVal] at hlv hlt ⊢; linarith,by simp only [qVal] at hhv hle ⊢; linarith,
        fun _ => by simp only [qVal] at hlv hlt ⊢; linarith⟩
lemma qMul_pos_num {x y:QRat} (hx:0 < x.1) (hy:0 < y.1):0 < (qMul x y).1:=by
  unfold qMul; split_ifs with h1 h2
  · simp only [Bool.or_eq_true,beq_iff_eq] at h1; rcases h1 with h1 | h1 <;> omega
  · exact mul_pos hx hy
  · exact mul_pos hx hy
lemma qVal_zero:qVal (0,1)=0:=by simp [qVal]
lemma nVal_nMax_le_left {a b:NRat} (ha:0 < a.2) (hb:0 < b.2):nVal a ≤ nVal (nMax a b):=by
  rw [nMax_val ha hb]; exact le_max_left _ _
lemma nVal_nMax_le_right {a b:NRat} (ha:0 < a.2) (hb:0 < b.2):nVal b ≤ nVal (nMax a b):=by
  rw [nMax_val ha hb]; exact le_max_right _ _
lemma nVal_nMax_lt {a b:NRat} {z:ℚ} (ha:0 < a.2) (hb:0 < b.2) (h1:nVal a < z) (h2:nVal b < z) :
    nVal (nMax a b) < z:=by
  rw [nMax_val ha hb]; exact max_lt h1 h2
lemma windowExprs_sound {ij:Nat×Nat} {p epsRoot:Bool} {info4:List Info4} {info3:List Info3}
    {xl xr yl yr:QRat} {env:Nat → ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < env 0) (hx_hi:env 0 ≤ qVal xr) (hy_lo:qVal yl < env 1) (hy_hi:env 1 ≤ qVal yr)
    (h4:(4:ℚ) ^ (listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩).a4 * env 0 ≤ qVal (vNode ij) ∧
          qVal (vNode ij) < (4:ℚ) ^ ((listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩).a4 + 1) * env 0)
    (h3:(3:ℚ) ^ (listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩).b3 * env 1 ≤ qVal (vNode ij) ∧
          qVal (vNode ij) < (3:ℚ) ^ ((listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩).b3 + 1) * env 1) :
    let i4:=listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩
    let i3:=listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩
    let epsNu:=if ij.1 == 0 then epsRoot else true
    let d:Int:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if epsNu && i4.q4 && i3.q3 then 1 else 0)
    let ws:=(windowExprs ij p epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr)
    (∀ pw ∈ ws,
      (∀ iq ∈ pw.bIneqs,ineqPos iq∧ineqVarsLt23 iq) ∧
      (∀ t ∈ pw.loTerms,termValid23 t∧∃ k c,t=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2) ∧
      termValid23 pw.hiTerm∧(∃ k c,pw.hiTerm=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2) ∧
      0 < pw.loMin.2∧0 < pw.loMax.2∧0 < pw.hiLo.2∧0 < pw.hiHi.2 ∧
      (∀ t ∈ pw.loTerms,evalTerm env t ≤ nVal pw.loMax) ∧
      (∀ z:ℚ,(∀ t ∈ pw.loTerms,evalTerm env t ≤ z) → nVal pw.loMin ≤ z∧(pw.loTerms≠[] → nVal pw.loMin < z)) ∧
      nVal pw.hiLo ≤ evalTerm env pw.hiTerm∧evalTerm env pw.hiTerm ≤ nVal pw.hiHi ∧
      (nVal pw.hiLo < evalTerm env pw.hiTerm) ∧
      ((∀ iq ∈ pw.bIneqs,evalIneq env iq) →
        ∀ w,3 / 4 * qVal (vNode ij) ≤ w → w ≤ qVal (vNode ij) →
          (scP (env 0) (env 1) p d w ↔
            (∀ t ∈ pw.loTerms,evalTerm env t ≤ w) ∧
            (if pw.hiStrict then w < evalTerm env pw.hiTerm else w ≤ evalTerm env pw.hiTerm)))) ∧
    (∃ pw ∈ ws,∀ iq ∈ pw.bIneqs,evalIneq env iq) ∧
    (∀ w,3 / 4 * qVal (vNode ij) ≤ w → w ≤ qVal (vNode ij) → scP (env 0) (env 1) p d w →
      ∃ pw ∈ ws,(∀ iq ∈ pw.bIneqs,evalIneq env iq) ∧
        (∀ t ∈ pw.loTerms,evalTerm env t ≤ w) ∧
        (if pw.hiStrict then w < evalTerm env pw.hiTerm else w ≤ evalTerm env pw.hiTerm)):=by
  intro i4 i3 epsNu d ws
  have hs_p:0 < (if p then (2,1) else (1,1):QRat).1∧0 < (if p then (2,1) else (1,1):QRat).2:=by
    cases p <;> decide
  set s:ℚ:=if p then 2 else 1
  have hs_v:qVal (if p then (2,1) else (1,1):QRat)=s:=by cases p <;> simp [s,qVal]
  have hp4p:=pow4Z_pos i4.a4; have hp3p:=pow3Z_pos i3.b3
  have hc4_p:0 < (qMul (if p then (2,1) else (1,1)) (pow4Z i4.a4)).1 ∧
      0 < (qMul (if p then (2,1) else (1,1)) (pow4Z i4.a4)).2:=⟨qMul_pos_num hs_p.1 hp4p.1,qMul_pos hs_p.2 hp4p.2⟩
  have hc3_p:0 < (qMul (if p then (2,1) else (1,1)) (pow3Z i3.b3)).1 ∧
      0 < (qMul (if p then (2,1) else (1,1)) (pow3Z i3.b3)).2:=⟨qMul_pos_num hs_p.1 hp3p.1,qMul_pos hs_p.2 hp3p.2⟩
  set c4:=qMul (if p then (2,1) else (1,1)) (pow4Z i4.a4)
  set c3:=qMul (if p then (2,1) else (1,1)) (pow3Z i3.b3)
  have hc4_v:qVal c4=s * (4:ℚ) ^ i4.a4:=by rw [qMul_val hs_p.2 hp4p.2,hs_v,pow4Z_val]
  have hc3_v:qVal c3=s * (3:ℚ) ^ i3.b3:=by rw [qMul_val hs_p.2 hp3p.2,hs_v,pow3Z_val]
  have hc4u_p:0 < (qMul (4,1) c4).1∧0 < (qMul (4,1) c4).2:=⟨qMul_pos_num (by decide) hc4_p.1,qMul_pos (by decide) hc4_p.2⟩
  have hc3u_p:0 < (qMul (3,1) c3).1∧0 < (qMul (3,1) c3).2:=⟨qMul_pos_num (by decide) hc3_p.1,qMul_pos (by decide) hc3_p.2⟩
  have hc4d_p:0 < (qMul (1,4) c4).1∧0 < (qMul (1,4) c4).2:=⟨qMul_pos_num (by decide) hc4_p.1,qMul_pos (by decide) hc4_p.2⟩
  have hc3d_p:0 < (qMul (1,3) c3).1∧0 < (qMul (1,3) c3).2:=⟨qMul_pos_num (by decide) hc3_p.1,qMul_pos (by decide) hc3_p.2⟩
  set t4:Term:=([(0,c4)],(0,1)); set t3:Term:=([(1,c3)],(0,1))
  set t4u:Term:=([(0,qMul (4,1) c4)],(0,1)); set t3u:Term:=([(1,qMul (3,1) c3)],(0,1))
  set t4d:Term:=([(0,qMul (1,4) c4)],(0,1)); set t3d:Term:=([(1,qMul (1,3) c3)],(0,1))
  have ht4_v:evalTerm env t4=s * (4:ℚ) ^ i4.a4 * env 0:=by simp [t4,evalTerm,hc4_v,qVal_zero]
  have ht3_v:evalTerm env t3=s * (3:ℚ) ^ i3.b3 * env 1:=by simp [t3,evalTerm,hc3_v,qVal_zero]
  have ht4u_v:evalTerm env t4u=4 * (s * (4:ℚ) ^ i4.a4 * env 0):=by
    simp only [t4u,evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal_zero,qMul_val (by decide:(0:Nat) < ((4,1):QRat).2) hc4_p.2,hc4_v]; simp only [qVal]; norm_num; ring
  have ht3u_v:evalTerm env t3u=3 * (s * (3:ℚ) ^ i3.b3 * env 1):=by
    simp only [t3u,evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal_zero,qMul_val (by decide:(0:Nat) < ((3,1):QRat).2) hc3_p.2,hc3_v]; simp only [qVal]; norm_num; ring
  have ht4d_v:evalTerm env t4d=(s * (4:ℚ) ^ i4.a4 * env 0) / 4:=by
    simp only [t4d,evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal_zero,qMul_val (by decide:(0:Nat) < ((1,4):QRat).2) hc4_p.2,hc4_v]; simp only [qVal]; norm_num; ring
  have ht3d_v:evalTerm env t3d=(s * (3:ℚ) ^ i3.b3 * env 1) / 3:=by
    simp only [t3d,evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal_zero,qMul_val (by decide:(0:Nat) < ((1,3):QRat).2) hc3_p.2,hc3_v]; simp only [qVal]; norm_num; ring
  have hmk_t:∀ (k:Nat) (c:QRat),(k=0∨k=1) → 0 < c.1∧0 < c.2 →
      termValid23 ([(k,c)],(0,1))∧∃ k' c',(([(k,c)],(0,1)):Term)=([(k',c')],(0,1))∧(k'=0∨k'=1)∧0 < c'.1∧0 < c'.2:=by
    intro k c hk hc
    refine ⟨⟨⟨Nat.one_pos,fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hc.2⟩,
      fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rcases hk with rfl | rfl <;> omega⟩,
      k,c,rfl,hk,hc.1,hc.2⟩
  have hmk_iq:∀ (k1 k2:Nat) (a b:QRat) (st:Bool),(k1=0∨k1=1) → (k2=0∨k2=1) → 0 < a.2 → 0 < b.2 →
      ineqPos ⟨[(k1,a),(k2,qNeg b)],(0,1),st⟩∧ineqVarsLt23 ⟨[(k1,a),(k2,qNeg b)],(0,1),st⟩:=by
    intro k1 k2 a b st h1 h2 ha hb
    refine ⟨⟨Nat.one_pos,fun p hp => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl; exact ha; exact qNeg_pos hb⟩,fun p hp => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl; rcases h1 with rfl | rfl <;> omega; rcases h2 with rfl | rfl <;> omega⟩
  have hev_iq:∀ (k1 k2:Nat) (a b:QRat) (st:Bool),
      evalIneq env ⟨[(k1,a),(k2,qNeg b)],(0,1),st⟩ ↔
        if st then evalTerm env ([(k1,a)],(0,1)) < evalTerm env ([(k2,b)],(0,1))
        else evalTerm env ([(k1,a)],(0,1)) ≤ evalTerm env ([(k2,b)],(0,1)):=by
    intro k1 k2 a b st; simp only [evalIneq,evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal_zero,qNeg_val,neg_mul]
    cases st <;> simp only [Bool.false_eq_true,↓reduceIte] <;> constructor <;> intro h <;> linarith
  have hcmp_b:∀ (ka kb:Nat) (ca cb:QRat),
      (ka=0∨ka=1) → (kb=0∨kb=1) → 0 < ca.1∧0 < ca.2 → 0 < cb.1∧0 < cb.2 →
      (evalTerm env ([(ka,ca)],(0,1)) ≤ evalTerm env ([(kb,cb)],(0,1)) →
        cmpPossible ([(ka,ca)],(0,1)) ([(kb,cb)],(0,1)) false xl xr yl yr=true) ∧
      (evalTerm env ([(ka,ca)],(0,1)) ≤ evalTerm env ([(kb,cb)],(0,1)) →
        cmpPossible ([(ka,ca)],(0,1)) ([(kb,cb)],(0,1)) true xl xr yl yr=true) ∧
      (cmpPossible ([(kb,cb)],(0,1)) ([(ka,ca)],(0,1)) true xl xr yl yr=false →
        evalTerm env ([(ka,ca)],(0,1)) < evalTerm env ([(kb,cb)],(0,1))):=by
    intro ka kb ca cb hka hkb hca hcb
    have hba:=evalTermBounds_sound (t:=([(ka,ca)],(0,1))) ⟨Nat.one_pos,fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hca.2⟩
      hxl_p.2 hxr_p.2 hyl_p.2 hyr_p.2 hx_lo.le hx_hi hy_lo.le hy_hi (fun p hp => by simp at hp; subst hp; exact hka)
    have hbb:=evalTermBounds_sound (t:=([(kb,cb)],(0,1))) ⟨Nat.one_pos,fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hcb.2⟩
      hxl_p.2 hxr_p.2 hyl_p.2 hyr_p.2 hx_lo.le hx_hi hy_lo.le hy_hi (fun p hp => by simp at hp; subst hp; exact hkb)
    have hbaN:=evalTermBoundsN_sound hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi (Or.inr ⟨ka,ca,rfl,hka,hca.1,hca.2⟩)
    have hbbN:=evalTermBoundsN_sound hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi (Or.inr ⟨kb,cb,rfl,hkb,hcb.1,hcb.2⟩)
    have hqeq:∀ (k:Nat) (c:QRat),(k=0∨k=1) → 0 < c.1∧0 < c.2 →
        qVal (evalTermBounds ([(k,c)],(0,1)) xl xr yl yr).1=nVal (evalTermBoundsN ([(k,c)],(0,1)) (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).1:=by
      intro k c hk hc
      have hcp:qLe (0,1) c=true:=(qLe_iff (by decide) hc.2).mpr (by simp only [qVal,Int.cast_zero,Nat.cast_one,div_one]; exact div_nonneg (Int.cast_nonneg hc.1.le) (Nat.cast_nonneg _))
      rcases hk with rfl | rfl
      · simp only [evalTermBounds,evalTermBoundsN,List.foldl_cons,List.foldl_nil,beq_self_eq_true,↓reduceIte,hcp]
        rw [qAdd_val (by decide) (qMul_pos hc.2 hxl_p.2),qMul_val hc.2 hxl_p.2,nMul_val hc.2 hxl_p.2,
            toNRat_val hc.1.le,toNRat_val hxl_p.1.le]; simp [qVal]
      · simp only [evalTermBounds,evalTermBoundsN,List.foldl_cons,List.foldl_nil,show (1 == 0)=false from rfl,
            beq_self_eq_true,Bool.false_eq_true,↓reduceIte,hcp]
        rw [qAdd_val (by decide) (qMul_pos hc.2 hyl_p.2),qMul_val hc.2 hyl_p.2,nMul_val hc.2 hyl_p.2,
            toNRat_val hc.1.le,toNRat_val hyl_p.1.le]; simp [qVal]
    have ha_lt:qVal (evalTermBounds ([(ka,ca)],(0,1)) xl xr yl yr).1 < evalTerm env ([(ka,ca)],(0,1)):=by
      rw [hqeq ka ca hka hca]; exact hbaN.2.2.2.2 (by simp)
    have hb_lt:qVal (evalTermBounds ([(kb,cb)],(0,1)) xl xr yl yr).1 < evalTerm env ([(kb,cb)],(0,1)):=by
      rw [hqeq kb cb hkb hcb]; exact hbbN.2.2.2.2 (by simp)
    refine ⟨?_,?_,?_⟩
    · intro h; unfold cmpPossible; simp only [Bool.false_eq_true,↓reduceIte]
      exact (qLe_iff hba.1 hbb.2.1).mpr (by linarith [hba.2.2.1,hbb.2.2.2])
    · intro h; unfold cmpPossible; simp only [↓reduceIte]
      exact (qLt_iff hba.1 hbb.2.1).mpr (lt_of_lt_of_le ha_lt (le_trans h hbb.2.2.2))
    · intro h; unfold cmpPossible at h; simp only [↓reduceIte] at h
      have hge:qVal (evalTermBounds ([(ka,ca)],(0,1)) xl xr yl yr).2 ≤ qVal (evalTermBounds ([(kb,cb)],(0,1)) xl xr yl yr).1 :=
        le_of_not_gt (fun hlt => by
          have ht:qLt (evalTermBounds ([(kb,cb)],(0,1)) xl xr yl yr).1 (evalTermBounds ([(ka,ca)],(0,1)) xl xr yl yr).2=true :=
            (qLt_iff hbb.1 hba.2.1).mpr hlt
          rw [ht] at h; cases h)
      exact lt_of_le_of_lt (le_trans hba.2.2.2 hge) hb_lt
  have hpre1:∀ (bi:List Ineq) (t1 hit:Term) (hs:Bool)
      (hbi:∀ iq ∈ bi,ineqPos iq∧ineqVarsLt23 iq)
      (ht1:termValid23 t1∧∃ k c,t1=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2)
      (hhit:termValid23 hit∧∃ k c,hit=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2),
      let pw:=precomputeWin xl xr yl yr (bi,[t1],hit,hs)
      (∀ iq ∈ pw.bIneqs,ineqPos iq∧ineqVarsLt23 iq) ∧
      (∀ t ∈ pw.loTerms,termValid23 t∧∃ k c,t=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2) ∧
      termValid23 pw.hiTerm∧(∃ k c,pw.hiTerm=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2) ∧
      0 < pw.loMin.2∧0 < pw.loMax.2∧0 < pw.hiLo.2∧0 < pw.hiHi.2 ∧
      (∀ t ∈ pw.loTerms,evalTerm env t ≤ nVal pw.loMax) ∧
      (∀ z:ℚ,(∀ t ∈ pw.loTerms,evalTerm env t ≤ z) → nVal pw.loMin ≤ z∧(pw.loTerms≠[] → nVal pw.loMin < z)) ∧
      nVal pw.hiLo ≤ evalTerm env pw.hiTerm∧evalTerm env pw.hiTerm ≤ nVal pw.hiHi ∧
      (nVal pw.hiLo < evalTerm env pw.hiTerm):=by
    intro bi t1 hit hs hbi ht1 hhit
    rcases ht1.2 with ⟨k1,c1,ht1e,hk1,hc11,hc12⟩
    rcases hhit.2 with ⟨kh,ch,hhite,hkh,hch1,hch2⟩
    have hb1:=evalTermBoundsN_sound hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi (Or.inr ⟨k1,c1,ht1e,hk1,hc11,hc12⟩)
    have hbh:=evalTermBoundsN_sound hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi (Or.inr ⟨kh,ch,hhite,hkh,hch1,hch2⟩)
    have hnn1:0 ≤ evalTerm env t1:=le_trans (nVal_nonneg _) hb1.2.2.1
    have hlt1:nVal (evalTermBoundsN t1 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).1 < evalTerm env t1 :=
      hb1.2.2.2.2 (by rw [ht1e]; simp)
    have hlth:nVal (evalTermBoundsN hit (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).1 < evalTerm env hit :=
      hbh.2.2.2.2 (by rw [hhite]; simp)
    have hm1p:=nMax_pos (by decide:0 < (0,1).2) hb1.1
    have hx1p:=nMax_pos (by decide:0 < (0,1).2) hb1.2.1
    refine ⟨hbi,fun t hm => by rcases List.mem_singleton.mp hm with rfl; exact ht1,hhit.1,hhit.2,
      hm1p,hx1p,hbh.1,hbh.2.1,
      fun t hm => by dsimp only [precomputeWin] at hm ⊢; rw [List.mem_singleton.mp hm]; exact le_trans hb1.2.2.2.1 (nVal_nMax_le_right (by decide:(0:Nat) < ((0,1):NRat).2) hb1.2.1),
      fun z hz => by
        have h1z:=hz t1 List.mem_cons_self
        have hltz:nVal (nMax (0,1) (evalTermBoundsN t1 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).1) < z :=
          nVal_nMax_lt (by decide:(0:Nat) < ((0,1):NRat).2) hb1.1 (by simp only [nVal,Nat.cast_zero,zero_div]; exact lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (lt_of_lt_of_le hlt1 h1z)) (lt_of_lt_of_le hlt1 h1z)
        exact ⟨hltz.le,fun _ => hltz⟩,
      hbh.2.2.1,hbh.2.2.2.1,hlth⟩
  have hpre2:∀ (bi:List Ineq) (t1 t2 hit:Term) (hs:Bool)
      (hbi:∀ iq ∈ bi,ineqPos iq∧ineqVarsLt23 iq)
      (ht1:termValid23 t1∧∃ k c,t1=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2)
      (ht2:termValid23 t2∧∃ k c,t2=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2)
      (hhit:termValid23 hit∧∃ k c,hit=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2),
      let pw:=precomputeWin xl xr yl yr (bi,[t1,t2],hit,hs)
      (∀ iq ∈ pw.bIneqs,ineqPos iq∧ineqVarsLt23 iq) ∧
      (∀ t ∈ pw.loTerms,termValid23 t∧∃ k c,t=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2) ∧
      termValid23 pw.hiTerm∧(∃ k c,pw.hiTerm=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2) ∧
      0 < pw.loMin.2∧0 < pw.loMax.2∧0 < pw.hiLo.2∧0 < pw.hiHi.2 ∧
      (∀ t ∈ pw.loTerms,evalTerm env t ≤ nVal pw.loMax) ∧
      (∀ z:ℚ,(∀ t ∈ pw.loTerms,evalTerm env t ≤ z) → nVal pw.loMin ≤ z∧(pw.loTerms≠[] → nVal pw.loMin < z)) ∧
      nVal pw.hiLo ≤ evalTerm env pw.hiTerm∧evalTerm env pw.hiTerm ≤ nVal pw.hiHi ∧
      (nVal pw.hiLo < evalTerm env pw.hiTerm):=by
    intro bi t1 t2 hit hs hbi ht1 ht2 hhit
    rcases ht1.2 with ⟨k1,c1,ht1e,hk1,hc11,hc12⟩
    rcases ht2.2 with ⟨k2,c2,ht2e,hk2,hc21,hc22⟩
    rcases hhit.2 with ⟨kh,ch,hhite,hkh,hch1,hch2⟩
    have hb1:=evalTermBoundsN_sound hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi (Or.inr ⟨k1,c1,ht1e,hk1,hc11,hc12⟩)
    have hb2:=evalTermBoundsN_sound hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi (Or.inr ⟨k2,c2,ht2e,hk2,hc21,hc22⟩)
    have hbh:=evalTermBoundsN_sound hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi (Or.inr ⟨kh,ch,hhite,hkh,hch1,hch2⟩)
    have hlt1:=hb1.2.2.2.2 (by rw [ht1e]; simp)
    have hlt2:=hb2.2.2.2.2 (by rw [ht2e]; simp)
    have hlth:=hbh.2.2.2.2 (by rw [hhite]; simp)
    have hnn1:0 ≤ evalTerm env t1:=le_trans (nVal_nonneg _) hb1.2.2.1
    have hm1p:=nMax_pos (by decide:0 < (0,1).2) hb1.1
    have hx1p:=nMax_pos (by decide:0 < (0,1).2) hb1.2.1
    refine ⟨hbi,fun t hm => by dsimp only [precomputeWin] at hm; rcases List.mem_cons.mp hm with rfl | hm2; exact ht1; rw [List.mem_singleton.mp hm2]; exact ht2,
      hhit.1,hhit.2,nMax_pos hm1p hb2.1,nMax_pos hx1p hb2.2.1,hbh.1,hbh.2.1,
      fun t hm => by
        dsimp only [precomputeWin] at hm ⊢
        rcases List.mem_cons.mp hm with rfl | hm2
        · exact le_trans hb1.2.2.2.1 (le_trans (nVal_nMax_le_right (by decide:(0:Nat) < ((0,1):NRat).2) hb1.2.1) (nVal_nMax_le_left hx1p hb2.2.1))
        · rw [List.mem_singleton.mp hm2]; exact le_trans hb2.2.2.2.1 (nVal_nMax_le_right hx1p hb2.2.1),
      fun z hz => by
        have h1z:=hz t1 List.mem_cons_self; have h2z:=hz t2 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hltz:nVal (nMax (nMax (0,1) (evalTermBoundsN t1 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).1)
            (evalTermBoundsN t2 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).1) < z :=
          nVal_nMax_lt hm1p hb2.1 (nVal_nMax_lt (by decide:(0:Nat) < ((0,1):NRat).2) hb1.1 (by simp only [nVal,Nat.cast_zero,zero_div]; exact lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (lt_of_lt_of_le hlt1 h1z)) (lt_of_lt_of_le hlt1 h1z)) (lt_of_lt_of_le hlt2 h2z)
        exact ⟨hltz.le,fun _ => hltz⟩,
      hbh.2.2.1,hbh.2.2.2.1,hlth⟩
  have hx_pos:0 < env 0:=lt_trans (div_pos (by exact_mod_cast hxl_p.1) (by exact_mod_cast hxl_p.2)) hx_lo
  have hy_pos:0 < env 1:=lt_trans (div_pos (by exact_mod_cast hyl_p.1) (by exact_mod_cast hyl_p.2)) hy_lo
  set d1:Int:=if i4.p4 && i3.d3 then 1 else 0
  set d2:Int:=if epsNu && i4.q4 && i3.q3 then 1 else 0
  set eff:Int:=if p then d1 - d2 - 1 else d1 - d2
  have hsc_eq:∀ w,3 / 4 * qVal (vNode ij) ≤ w → w ≤ qVal (vNode ij) →
      (scP (env 0) (env 1) p d w ↔
        if eff=0 then max (s * (4:ℚ) ^ i4.a4 * env 0) (s * (3:ℚ) ^ i3.b3 * env 1) ≤ w∧w < min (4 * (s * (4:ℚ) ^ i4.a4 * env 0)) (3 * (s * (3:ℚ) ^ i3.b3 * env 1))
        else if eff=1 then 4 * (s * (4:ℚ) ^ i4.a4 * env 0) ≤ w∧w < 3 * (s * (3:ℚ) ^ i3.b3 * env 1)∨3 * (s * (3:ℚ) ^ i3.b3 * env 1) ≤ w∧w < 4 * (s * (4:ℚ) ^ i4.a4 * env 0)
        else if eff = -1 then s * (4:ℚ) ^ i4.a4 * env 0 ≤ w∧w < s * (3:ℚ) ^ i3.b3 * env 1∨s * (3:ℚ) ^ i3.b3 * env 1 ≤ w∧w < s * (4:ℚ) ^ i4.a4 * env 0
        else if eff = -2 then max (s * (4:ℚ) ^ i4.a4 * env 0 / 4) (s * (3:ℚ) ^ i3.b3 * env 1 / 3) ≤ w∧w < min (s * (4:ℚ) ^ i4.a4 * env 0) (s * (3:ℚ) ^ i3.b3 * env 1)
        else False):=fun w hwl hwh => sc_window_cases (p:=p) (epsNu:=epsNu) (i4:=i4) (i3:=i3) hx_pos hy_pos hwl hwh h4 h3
  have heff_rng:eff=0∨eff=1∨eff = -1∨eff = -2:=by simp only [eff,d1,d2]; split_ifs <;> omega
  have hws_eq:ws =
      (if eff=0 then
        (if cmpPossible t4u t3u false xl xr yl yr then
          [([⟨[(0,qMul (4,1) c4),(1,qNeg (qMul (3,1) c3))],(0,1),false⟩],[t4,t3],t4u,true)] else []) ++
        (if cmpPossible t3u t4u true xl xr yl yr then
          [([⟨[(1,qMul (3,1) c3),(0,qNeg (qMul (4,1) c4))],(0,1),true⟩],[t4,t3],t3u,true)] else [])
      else if eff=1 then
        let st1 := !cmpPossible t3u t4u true xl xr yl yr
        (if cmpPossible t4u t3u true xl xr yl yr then
          [([⟨[(0,qMul (4,1) c4),(1,qNeg (qMul (3,1) c3))],(0,1),st1⟩],[t4u],t3u,true)] else []) ++
        (if cmpPossible t3u t4u true xl xr yl yr then
          [([⟨[(1,qMul (3,1) c3),(0,qNeg (qMul (4,1) c4))],(0,1),true⟩],[t3u],t4u,true)] else [])
      else if eff = -1 then
        let st1 := !cmpPossible t3 t4 true xl xr yl yr
        (if cmpPossible t4 t3 true xl xr yl yr then
          [([⟨[(0,c4),(1,qNeg c3)],(0,1),st1⟩],[t4],t3,true)] else []) ++
        (if cmpPossible t3 t4 true xl xr yl yr then
          [([⟨[(1,c3),(0,qNeg c4)],(0,1),true⟩],[t3],t4,true)] else [])
      else if eff = -2 then
        (if cmpPossible t4 t3 false xl xr yl yr then
          [([⟨[(0,c4),(1,qNeg c3)],(0,1),false⟩],[t4d,t3d],t4,true)] else []) ++
        (if cmpPossible t3 t4 true xl xr yl yr then
          [([⟨[(1,c3),(0,qNeg c4)],(0,1),true⟩],[t4d,t3d],t3,true)] else [])
      else []).map (precomputeWin xl xr yl yr):=by
    simp only [ws,windowExprs,i4,i3,epsNu,eff,d1,d2,c4,c3,t4,t3,t4u,t3u,t4d,t3d,beq_iff_eq]
  have hcb4u3u:=hcmp_b 0 1 (qMul (4,1) c4) (qMul (3,1) c3) (Or.inl rfl) (Or.inr rfl) hc4u_p hc3u_p
  have hcb3u4u:=hcmp_b 1 0 (qMul (3,1) c3) (qMul (4,1) c4) (Or.inr rfl) (Or.inl rfl) hc3u_p hc4u_p
  have hcb43:=hcmp_b 0 1 c4 c3 (Or.inl rfl) (Or.inr rfl) hc4_p hc3_p
  have hcb34:=hcmp_b 1 0 c3 c4 (Or.inr rfl) (Or.inl rfl) hc3_p hc4_p
  have ht4_val_eq:evalTerm env t4=(if p then 2 else 1) * (4:ℚ) ^ i4.a4 * env 0:=ht4_v
  have ht3_val_eq:evalTerm env t3=(if p then 2 else 1) * (3:ℚ) ^ i3.b3 * env 1:=ht3_v
  refine ⟨?_,?_,?_⟩
  · intro pw hpw; rw [hws_eq] at hpw
    rcases heff_rng with he | he | he | he
    · rw [if_pos he,List.map_append] at hpw; rcases List.mem_append.mp hpw with hpw | hpw
      · split_ifs at hpw with hc
        · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hpw; subst hpw
          have hp:=hpre2 _ t4 t3 t4u true (fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact hmk_iq 0 1 _ _ false (Or.inl rfl) (Or.inr rfl) hc4u_p.2 hc3u_p.2)
            (hmk_t 0 c4 (Or.inl rfl) hc4_p) (hmk_t 1 c3 (Or.inr rfl) hc3_p) (hmk_t 0 _ (Or.inl rfl) hc4u_p)
          refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.2,?_⟩
          intro hiq w hwl hwh; have hle:=(hev_iq 0 1 _ _ false).mp (hiq _ List.mem_cons_self)
          simp only [Bool.false_eq_true,↓reduceIte] at hle; rw [hsc_eq w hwl hwh]; rw [if_pos he]
          simp only [precomputeWin,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,↓reduceIte]
          rw [ht4_v,ht3_v,ht4u_v]; rw [ht4u_v,ht3u_v] at hle
          constructor
          · intro h; exact ⟨⟨le_trans (le_max_left _ _) h.1,le_trans (le_max_right _ _) h.1⟩,lt_of_lt_of_le h.2 (min_le_left _ _)⟩
          · intro h; exact ⟨max_le h.1.1 h.1.2,lt_min h.2 (lt_of_lt_of_le h.2 hle)⟩
        · simp at hpw
      · split_ifs at hpw with hc
        · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hpw; subst hpw
          have hp:=hpre2 _ t4 t3 t3u true (fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact hmk_iq 1 0 _ _ true (Or.inr rfl) (Or.inl rfl) hc3u_p.2 hc4u_p.2)
            (hmk_t 0 c4 (Or.inl rfl) hc4_p) (hmk_t 1 c3 (Or.inr rfl) hc3_p) (hmk_t 1 _ (Or.inr rfl) hc3u_p)
          refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.2,?_⟩
          intro hiq w hwl hwh; have hlt:=(hev_iq 1 0 _ _ true).mp (hiq _ List.mem_cons_self)
          simp only [↓reduceIte] at hlt; rw [hsc_eq w hwl hwh]; rw [if_pos he]
          simp only [precomputeWin,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,↓reduceIte]
          rw [ht4_v,ht3_v,ht3u_v]; rw [ht4u_v,ht3u_v] at hlt
          constructor
          · intro h; exact ⟨⟨le_trans (le_max_left _ _) h.1,le_trans (le_max_right _ _) h.1⟩,lt_of_lt_of_le h.2 (min_le_right _ _)⟩
          · intro h; exact ⟨max_le h.1.1 h.1.2,lt_min (lt_trans h.2 hlt) h.2⟩
        · simp at hpw
    · rw [if_neg (by omega),if_pos he,List.map_append] at hpw; rcases List.mem_append.mp hpw with hpw | hpw
      · split_ifs at hpw with hc
        · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hpw; subst hpw
          have hp:=hpre1 [⟨[(0,qMul (4,1) c4),(1,qNeg (qMul (3,1) c3))],(0,1),!cmpPossible t3u t4u true xl xr yl yr⟩] t4u t3u true (fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact hmk_iq 0 1 _ _ _ (Or.inl rfl) (Or.inr rfl) hc4u_p.2 hc3u_p.2)
            (hmk_t 0 _ (Or.inl rfl) hc4u_p) (hmk_t 1 _ (Or.inr rfl) hc3u_p)
          refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.2,?_⟩
          intro hiq w hwl hwh; have hle0:=(hev_iq 0 1 _ _ _).mp (hiq _ List.mem_cons_self)
          have hle:evalTerm env t4u ≤ evalTerm env t3u:=by by_cases hst:(!cmpPossible t3u t4u true xl xr yl yr)=true <;> [rw [if_pos hst] at hle0; rw [if_neg hst] at hle0] <;> linarith
          rw [hsc_eq w hwl hwh]; rw [if_neg (by omega),if_pos he]
          simp only [precomputeWin,List.mem_singleton,forall_eq,↓reduceIte]; rw [ht4u_v,ht3u_v] at hle ⊢
          constructor
          · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩); exact ⟨h1,h2⟩; linarith
          · intro h; exact Or.inl h
        · simp at hpw
      · split_ifs at hpw with hc
        · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hpw; subst hpw
          have hp:=hpre1 _ t3u t4u true (fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact hmk_iq 1 0 _ _ true (Or.inr rfl) (Or.inl rfl) hc3u_p.2 hc4u_p.2)
            (hmk_t 1 _ (Or.inr rfl) hc3u_p) (hmk_t 0 _ (Or.inl rfl) hc4u_p)
          refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.2,?_⟩
          intro hiq w hwl hwh; have hlt:=(hev_iq 1 0 _ _ true).mp (hiq _ List.mem_cons_self)
          simp only [↓reduceIte] at hlt; rw [hsc_eq w hwl hwh]; rw [if_neg (by omega),if_pos he]
          simp only [precomputeWin,List.mem_singleton,forall_eq,↓reduceIte]; rw [ht4u_v,ht3u_v] at hlt ⊢
          constructor
          · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩); linarith; exact ⟨h1,h2⟩
          · intro h; exact Or.inr h
        · simp at hpw
    · rw [if_neg (by omega),if_neg (by omega),if_pos he,List.map_append] at hpw; rcases List.mem_append.mp hpw with hpw | hpw
      · split_ifs at hpw with hc
        · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hpw; subst hpw
          have hp:=hpre1 [⟨[(0,c4),(1,qNeg c3)],(0,1),!cmpPossible t3 t4 true xl xr yl yr⟩] t4 t3 true (fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact hmk_iq 0 1 _ _ _ (Or.inl rfl) (Or.inr rfl) hc4_p.2 hc3_p.2)
            (hmk_t 0 _ (Or.inl rfl) hc4_p) (hmk_t 1 _ (Or.inr rfl) hc3_p)
          refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.2,?_⟩
          intro hiq w hwl hwh; have hle0:=(hev_iq 0 1 _ _ _).mp (hiq _ List.mem_cons_self)
          have hle:evalTerm env t4 ≤ evalTerm env t3:=by by_cases hst:(!cmpPossible t3 t4 true xl xr yl yr)=true <;> [rw [if_pos hst] at hle0; rw [if_neg hst] at hle0] <;> linarith
          rw [hsc_eq w hwl hwh]; rw [if_neg (by omega),if_neg (by omega),if_pos he]
          simp only [precomputeWin,List.mem_singleton,forall_eq,↓reduceIte]; rw [ht4_v,ht3_v] at hle ⊢
          constructor
          · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩); exact ⟨h1,h2⟩; linarith
          · intro h; exact Or.inl h
        · simp at hpw
      · split_ifs at hpw with hc
        · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hpw; subst hpw
          have hp:=hpre1 _ t3 t4 true (fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact hmk_iq 1 0 _ _ true (Or.inr rfl) (Or.inl rfl) hc3_p.2 hc4_p.2)
            (hmk_t 1 _ (Or.inr rfl) hc3_p) (hmk_t 0 _ (Or.inl rfl) hc4_p)
          refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.2,?_⟩
          intro hiq w hwl hwh; have hlt:=(hev_iq 1 0 _ _ true).mp (hiq _ List.mem_cons_self)
          simp only [↓reduceIte] at hlt; rw [hsc_eq w hwl hwh]; rw [if_neg (by omega),if_neg (by omega),if_pos he]
          simp only [precomputeWin,List.mem_singleton,forall_eq,↓reduceIte]; rw [ht4_v,ht3_v] at hlt ⊢
          constructor
          · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩); linarith; exact ⟨h1,h2⟩
          · intro h; exact Or.inr h
        · simp at hpw
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he,List.map_append] at hpw; rcases List.mem_append.mp hpw with hpw | hpw
      · split_ifs at hpw with hc
        · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hpw; subst hpw
          have hp:=hpre2 _ t4d t3d t4 true (fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact hmk_iq 0 1 _ _ false (Or.inl rfl) (Or.inr rfl) hc4_p.2 hc3_p.2)
            (hmk_t 0 _ (Or.inl rfl) hc4d_p) (hmk_t 1 _ (Or.inr rfl) hc3d_p) (hmk_t 0 _ (Or.inl rfl) hc4_p)
          refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.2,?_⟩
          intro hiq w hwl hwh; have hle:=(hev_iq 0 1 _ _ false).mp (hiq _ List.mem_cons_self)
          simp only [Bool.false_eq_true,↓reduceIte] at hle; rw [hsc_eq w hwl hwh]; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he]
          simp only [precomputeWin,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,↓reduceIte]
          rw [ht4d_v,ht3d_v,ht4_v]; rw [ht4_v,ht3_v] at hle
          constructor
          · intro h; exact ⟨⟨le_trans (le_max_left _ _) h.1,le_trans (le_max_right _ _) h.1⟩,lt_of_lt_of_le h.2 (min_le_left _ _)⟩
          · intro h; exact ⟨max_le h.1.1 h.1.2,lt_min h.2 (lt_of_lt_of_le h.2 hle)⟩
        · simp at hpw
      · split_ifs at hpw with hc
        · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hpw; subst hpw
          have hp:=hpre2 _ t4d t3d t3 true (fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact hmk_iq 1 0 _ _ true (Or.inr rfl) (Or.inl rfl) hc3_p.2 hc4_p.2)
            (hmk_t 0 _ (Or.inl rfl) hc4d_p) (hmk_t 1 _ (Or.inr rfl) hc3d_p) (hmk_t 1 _ (Or.inr rfl) hc3_p)
          refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2.2.2.2,?_⟩
          intro hiq w hwl hwh; have hlt:=(hev_iq 1 0 _ _ true).mp (hiq _ List.mem_cons_self)
          simp only [↓reduceIte] at hlt; rw [hsc_eq w hwl hwh]; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he]
          simp only [precomputeWin,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,↓reduceIte]
          rw [ht4d_v,ht3d_v,ht3_v]; rw [ht4_v,ht3_v] at hlt
          constructor
          · intro h; exact ⟨⟨le_trans (le_max_left _ _) h.1,le_trans (le_max_right _ _) h.1⟩,lt_of_lt_of_le h.2 (min_le_right _ _)⟩
          · intro h; exact ⟨max_le h.1.1 h.1.2,lt_min (lt_trans h.2 hlt) h.2⟩
        · simp at hpw
  · rw [hws_eq]; rcases heff_rng with he | he | he | he
    · rw [if_pos he,List.map_append]
      by_cases hle:evalTerm env t4u ≤ evalTerm env t3u
      · have hc:=hcb4u3u.1 hle; refine ⟨_,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_cons_self),fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 0 1 _ _ false).mpr hle⟩
      · have hlt:=lt_of_not_ge hle; have hc:=hcb3u4u.2.1 hlt.le
        refine ⟨_,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_cons_self),fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 1 0 _ _ true).mpr hlt⟩
    · rw [if_neg (by omega),if_pos he,List.map_append]
      by_cases hle:evalTerm env t4u ≤ evalTerm env t3u
      · have hc:=hcb4u3u.2.1 hle
        refine ⟨_,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_cons_self),fun iq hm => by
          dsimp only [precomputeWin] at hm; rcases List.mem_singleton.mp hm with rfl; rw [hev_iq 0 1 _ _ _]
          cases hst:cmpPossible t3u t4u true xl xr yl yr
          · simp only [Bool.not_false,↓reduceIte]; exact hcb4u3u.2.2 hst
          · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]; exact hle⟩
      · have hlt:=lt_of_not_ge hle; have hc:=hcb3u4u.2.1 hlt.le
        refine ⟨_,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_cons_self),fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 1 0 _ _ true).mpr hlt⟩
    · rw [if_neg (by omega),if_neg (by omega),if_pos he,List.map_append]
      by_cases hle:evalTerm env t4 ≤ evalTerm env t3
      · have hc:=hcb43.2.1 hle
        refine ⟨_,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_cons_self),fun iq hm => by
          dsimp only [precomputeWin] at hm; rcases List.mem_singleton.mp hm with rfl; rw [hev_iq 0 1 _ _ _]
          cases hst:cmpPossible t3 t4 true xl xr yl yr
          · simp only [Bool.not_false,↓reduceIte]; exact hcb43.2.2 hst
          · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]; exact hle⟩
      · have hlt:=lt_of_not_ge hle; have hc:=hcb34.2.1 hlt.le
        refine ⟨_,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_cons_self),fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 1 0 _ _ true).mpr hlt⟩
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he,List.map_append]
      by_cases hle:evalTerm env t4 ≤ evalTerm env t3
      · have hc:=hcb43.1 hle; refine ⟨_,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_cons_self),fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 0 1 _ _ false).mpr hle⟩
      · have hlt:=lt_of_not_ge hle; have hc:=hcb34.2.1 hlt.le
        refine ⟨_,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_cons_self),fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 1 0 _ _ true).mpr hlt⟩
  · intro w hwl hwh hsc; rw [hsc_eq w hwl hwh] at hsc; rw [hws_eq]
    rcases heff_rng with he | he | he | he
    · rw [if_pos he] at hsc ⊢; rw [List.map_append]
      by_cases hle:evalTerm env t4u ≤ evalTerm env t3u
      · have hc:=hcb4u3u.1 hle
        refine ⟨_,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_cons_self),
          fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 0 1 _ _ false).mpr hle,
          fun t hm => by dsimp only [precomputeWin] at hm; rcases List.mem_cons.mp hm with rfl | hm2; rw [ht4_v]; exact le_trans (le_max_left _ _) hsc.1; rw [List.mem_singleton.mp hm2,ht3_v]; exact le_trans (le_max_right _ _) hsc.1,
          by dsimp only [precomputeWin]; simp only [if_true]; rw [ht4u_v]; exact lt_of_lt_of_le hsc.2 (min_le_left _ _)⟩
      · have hlt:=lt_of_not_ge hle; have hc:=hcb3u4u.2.1 hlt.le
        refine ⟨_,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_cons_self),
          fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 1 0 _ _ true).mpr hlt,
          fun t hm => by dsimp only [precomputeWin] at hm; rcases List.mem_cons.mp hm with rfl | hm2; rw [ht4_v]; exact le_trans (le_max_left _ _) hsc.1; rw [List.mem_singleton.mp hm2,ht3_v]; exact le_trans (le_max_right _ _) hsc.1,
          by dsimp only [precomputeWin]; simp only [if_true]; rw [ht3u_v]; exact lt_of_lt_of_le hsc.2 (min_le_right _ _)⟩
    · rw [if_neg (by omega),if_pos he] at hsc ⊢; rw [List.map_append]
      rcases hsc with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · have hlt:evalTerm env t4u < evalTerm env t3u:=by rw [ht4u_v,ht3u_v]; linarith
        have hc:=hcb4u3u.2.1 hlt.le
        refine ⟨_,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_cons_self),
          fun iq hm => by rcases List.mem_singleton.mp hm with rfl; rw [hev_iq 0 1 _ _ _]; cases hb:(!cmpPossible t3u t4u true xl xr yl yr) <;> simp only [Bool.false_eq_true,↓reduceIte] <;> first | exact hlt | exact hlt.le,
          fun t hm => by rcases List.mem_singleton.mp hm with rfl; rw [ht4u_v]; exact hl,
          by dsimp only [precomputeWin]; simp only [if_true]; rw [ht3u_v]; exact hr⟩
      · have hlt:evalTerm env t3u < evalTerm env t4u:=by rw [ht4u_v,ht3u_v]; linarith
        have hc:=hcb3u4u.2.1 hlt.le
        refine ⟨_,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_cons_self),
          fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 1 0 _ _ true).mpr hlt,
          fun t hm => by rcases List.mem_singleton.mp hm with rfl; rw [ht3u_v]; exact hl,
          by dsimp only [precomputeWin]; simp only [if_true]; rw [ht4u_v]; exact hr⟩
    · rw [if_neg (by omega),if_neg (by omega),if_pos he] at hsc ⊢; rw [List.map_append]
      rcases hsc with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · have hlt:evalTerm env t4 < evalTerm env t3:=by rw [ht4_v,ht3_v]; linarith
        have hc:=hcb43.2.1 hlt.le
        refine ⟨_,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_cons_self),
          fun iq hm => by rcases List.mem_singleton.mp hm with rfl; rw [hev_iq 0 1 _ _ _]; cases hb:(!cmpPossible t3 t4 true xl xr yl yr) <;> simp only [Bool.false_eq_true,↓reduceIte] <;> first | exact hlt | exact hlt.le,
          fun t hm => by rcases List.mem_singleton.mp hm with rfl; rw [ht4_v]; exact hl,
          by dsimp only [precomputeWin]; simp only [if_true]; rw [ht3_v]; exact hr⟩
      · have hlt:evalTerm env t3 < evalTerm env t4:=by rw [ht4_v,ht3_v]; linarith
        have hc:=hcb34.2.1 hlt.le
        refine ⟨_,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_cons_self),
          fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 1 0 _ _ true).mpr hlt,
          fun t hm => by rcases List.mem_singleton.mp hm with rfl; rw [ht3_v]; exact hl,
          by dsimp only [precomputeWin]; simp only [if_true]; rw [ht4_v]; exact hr⟩
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he] at hsc ⊢; rw [List.map_append]
      by_cases hle:evalTerm env t4 ≤ evalTerm env t3
      · have hc:=hcb43.1 hle
        refine ⟨_,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_cons_self),
          fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 0 1 _ _ false).mpr hle,
          fun t hm => by dsimp only [precomputeWin] at hm; rcases List.mem_cons.mp hm with rfl | hm2; rw [ht4d_v]; exact le_trans (le_max_left _ _) hsc.1; rw [List.mem_singleton.mp hm2,ht3d_v]; exact le_trans (le_max_right _ _) hsc.1,
          by dsimp only [precomputeWin]; simp only [if_true]; rw [ht4_v]; exact lt_of_lt_of_le hsc.2 (min_le_left _ _)⟩
      · have hlt:=lt_of_not_ge hle; have hc:=hcb34.2.1 hlt.le
        refine ⟨_,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_cons_self),
          fun iq hm => by rcases List.mem_singleton.mp hm with rfl; exact (hev_iq 1 0 _ _ true).mpr hlt,
          fun t hm => by dsimp only [precomputeWin] at hm; rcases List.mem_cons.mp hm with rfl | hm2; rw [ht4d_v]; exact le_trans (le_max_left _ _) hsc.1; rw [List.mem_singleton.mp hm2,ht3d_v]; exact le_trans (le_max_right _ _) hsc.1,
          by dsimp only [precomputeWin]; simp only [if_true]; rw [ht3_v]; exact lt_of_lt_of_le hsc.2 (min_le_right _ _)⟩
lemma foldl_opt_none {α β:Type} (l:List α) (f:Option β → α → Option β) (hf:∀ a,f none a=none) :
    l.foldl f none=none:=by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.foldl_cons,hf,ih]
lemma foldl_opt_elim {α β:Type} (l:List α) (f:Option β → α → Option β)
    (hf:∀ a,f none a=none) (a0:α) (ha0:a0 ∈ l)
    (hbad:∀ s:β,f (some s) a0=none) (init:Option β) :
    l.foldl f init=none:=by
  induction l generalizing init with
  | nil => simp at ha0
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha0 with rfl | hrest
    · cases init with
      | none => rw [hf]; exact foldl_opt_none rest f hf
      | some s => rw [hbad s]; exact foldl_opt_none rest f hf
    · exact ih hrest (f init a)
lemma foldl_opt_pass {α β:Type} (l:List α) (f:Option β → α → Option β)
    (hf:∀ a,f none a=none) (a0:α) (ha0:a0 ∈ l)
    (hstep:∀ s:β,(∀ s',f (some s) a0≠some s') → f (some s) a0=none)
    (init:Option β) (res:β) (hfin:l.foldl f init=some res) :
    ∃ s s',f (some s) a0=some s':=by
  by_contra hno
  have hbad:∀ s:β,f (some s) a0=none:=fun s => hstep s (fun s' he => hno ⟨s,s',he⟩)
  rw [foldl_opt_elim l f hf a0 ha0 hbad init] at hfin; cases hfin
lemma opt_none_of_not_some {β:Type} {o:Option β} (h:∀ t,o≠some t):o=none:=by
  cases o with | none => rfl | some t => exact absurd rfl (h t)
lemma foldl_opt_none_pres {α β:Type} (l:List α) (f:Option β → α → Option β)
    (hf:∀ a,f none a=none) {init:Option β} {res:β} (h:l.foldl f init=some res) :
    ∃ r0,init=some r0:=by
  cases init with
  | some r0 => exact ⟨r0,rfl⟩
  | none => rw [foldl_opt_none l f hf] at h; cases h
lemma foldl_opt_fst_none {α β:Type} (l:List α) (f:Option β×Bool → α → Option β×Bool)
    (hf:∀ b a,(f (none,b) a).1=none) (b:Bool) :
    (l.foldl f (none,b)).1=none:=by
  induction l generalizing b with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have h1:=hf b a
    cases he:f (none,b) a with
    | mk o b' => rw [he] at h1; dsimp only at h1; subst h1; exact ih b'
lemma foldl_opt_fst_elim {α β:Type} (l:List α) (f:Option β×Bool → α → Option β×Bool)
    (hf:∀ b a,(f (none,b) a).1=none) (a0:α) (ha0:a0 ∈ l)
    (hbad:∀ s b,(f (some s,b) a0).1=none) (init:Option β×Bool) :
    (l.foldl f init).1=none:=by
  induction l generalizing init with
  | nil => simp at ha0
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha0 with rfl | hrest
    · rcases init with ⟨o,b⟩
      cases o with
      | none =>
        have h1:=hf b a0; cases he:f (none,b) a0 with
        | mk o' b' => rw [he] at h1; dsimp only at h1; subst h1; exact foldl_opt_fst_none rest f hf b'
      | some s =>
        have h1:=hbad s b; cases he:f (some s,b) a0 with
        | mk o' b' => rw [he] at h1; dsimp only at h1; subst h1; exact foldl_opt_fst_none rest f hf b'
    · exact ih hrest (f init a)
lemma foldl_opt_fst_pass {α β:Type} (l:List α) (f:Option β×Bool → α → Option β×Bool)
    (hf:∀ b a,(f (none,b) a).1=none) (a0:α) (ha0:a0 ∈ l)
    (hstep:∀ s b,(∀ s' b',f (some s,b) a0≠(some s',b')) → (f (some s,b) a0).1=none)
    (init:Option β×Bool) (res:β) (bRes:Bool) (hfin:l.foldl f init=(some res,bRes)) :
    ∃ s b s' b',f (some s,b) a0=(some s',b'):=by
  by_contra hno
  have hbad:∀ s b,(f (some s,b) a0).1=none:=fun s b => hstep s b (fun s' b' he => hno ⟨s,b,s',b',he⟩)
  have h:=foldl_opt_fst_elim l f hf a0 ha0 hbad init
  rw [hfin] at h; cases h
lemma foldl_opt_fst_stay {α β:Type} (l:List α) (f:Option β×Bool → α → Option β×Bool)
    (hmono:∀ o a,(f (o,true) a).2=true) (o:Option β) :
    (l.foldl f (o,true)).2=true:=by
  induction l generalizing o with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have h1:=hmono o a
    cases he:f (o,true) a with
    | mk o' b' => rw [he] at h1; dsimp only at h1; subst h1; exact ih o'
lemma foldl_opt_fst_cf {α β:Type} (l:List α) (f:Option β×Bool → α → Option β×Bool)
    (hf:∀ b a,(f (none,b) a).1=none)
    (hmono:∀ o a,(f (o,true) a).2=true) (a0:α) (ha0:a0 ∈ l)
    (htrig:∀ s,(f (some s,false) a0).2=true)
    (init:Option β×Bool) (res:β) (hfin:l.foldl f init=(some res,false)) :
    False:=by
  have hgen:∀ (ls:List α) (o:Option β) (b:Bool),
      a0 ∈ ls → (ls.foldl f (o,b)).1=some res → (ls.foldl f (o,b)).2=true:=by
    intro ls; induction ls with
    | nil => intro _ _ hm; simp at hm
    | cons a rest ih =>
      intro o b hm h1; simp only [List.foldl_cons] at h1 ⊢
      rcases List.mem_cons.mp hm with rfl | hrest
      · cases b with
        | true =>
          have h2:=hmono o a0
          cases he:f (o,true) a0 with
          | mk o' b' => rw [he] at h2; dsimp only at h2; subst h2; exact foldl_opt_fst_stay rest f hmono o'
        | false =>
          cases o with
          | none =>
            have h2:=hf false a0
            cases he:f (none,false) a0 with
            | mk o' b' =>
              rw [he] at h2 h1; dsimp only at h2; subst h2
              rw [foldl_opt_fst_none rest f hf b'] at h1; cases h1
          | some s =>
            have h2:=htrig s
            cases he:f (some s,false) a0 with
            | mk o' b' => rw [he] at h2; dsimp only at h2; subst h2; exact foldl_opt_fst_stay rest f hmono o'
      · cases he:f (o,b) a with
        | mk o' b' => rw [he] at h1; exact ih o' b' hrest h1
  rcases init with ⟨o,b⟩
  have h:=hgen l o b ha0 (by rw [hfin])
  rw [hfin] at h; cases h
lemma getWins_mkWinMap (e:Bool) (xl xr yl yr:QRat) (info4:List Info4) (info3:List Info3)
    {ij:Nat×Nat} (hij:ij ∈ allNodes) (p:Bool) :
    listGetD (mkWinMap e xl xr yl yr info4 info3) (2 * (nodeIdx ij - 2) + if p then 1 else 0) [] =
    (windowExprs ij p e info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr):=by
  rcases nodeIdx_allNodes_idx hij with ⟨k,hk21,hget,hk_eq⟩
  unfold mkWinMap
  rw [hk_eq,listGetD_flatMap2 allNodes _ _ (0,0) k p (by rw [allNodes_len]; exact hk21),hget]
  cases p <;> rfl
lemma max_foldl_ge {env:Nat → ℚ} (ls:List Term) (a:ℚ) :
    a ≤ ls.foldl (fun m t => max m (evalTerm env t)) a ∧
    ∀ t ∈ ls,evalTerm env t ≤ ls.foldl (fun m t => max m (evalTerm env t)) a:=by
  induction ls generalizing a with
  | nil => exact ⟨le_rfl,fun _ h => by simp at h⟩
  | cons t ts ih =>
    have ht:=ih (max a (evalTerm env t))
    exact ⟨le_trans (le_max_left _ _) ht.1,fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact le_trans (le_max_right _ _) ht.1
      · exact ht.2 x hxr⟩
lemma foldl_max_le_of_all {env:Nat → ℚ} {ls:List Term} {a u:ℚ} (ha:a ≤ u)
    (hls:∀ t ∈ ls,evalTerm env t ≤ u) :
    ls.foldl (fun m t => max m (evalTerm env t)) a ≤ u:=by
  induction ls generalizing a with
  | nil => exact ha
  | cons t ts ih => exact ih (max_le ha (hls t List.mem_cons_self)) (fun x hx => hls x (List.mem_cons_of_mem _ hx))
lemma lowerTermsFor_valid {env:Nat → ℚ} {ij:Nat×Nat} {p p5 p7:Bool}
    {loTerms:List Term} {v5 v7:ℚ}
    (hlt5:ij.1 + ij.2 < 5)
    (hv5:env (nodeIdx (ij.1 + 1,ij.2))=v5) (hv7:env (nodeIdx (ij.1,ij.2 + 1))=v7)
    (hlo:∀ t ∈ loTerms,termValid23 t) :
    (∀ t ∈ lowerTermsFor ij p p5 p7 loTerms,termValid23 t) ∧
    ((∀ t ∈ loTerms,evalTerm env t ≤ env (nodeIdx ij)) →
      max (3 / 4 * qVal (vNode ij)) (max ((if p=p5 then (4:ℚ) else 6) * v5)
        ((if p=p7 then (4:ℚ) else 6) * v7)) ≤ env (nodeIdx ij) →
      ∀ t ∈ lowerTermsFor ij p p5 p7 loTerms,evalTerm env t ≤ env (nodeIdx ij)):=by
  have hi5:nodeIdx (ij.1 + 1,ij.2) < 23:=nodeIdx_lt23 (by omega)
  have hi7:nodeIdx (ij.1,ij.2 + 1) < 23:=nodeIdx_lt23 (by omega)
  have hvp:=vNode_pos ij
  have hbase_t:termValid23 ([],qMul (3,4) (vNode ij)) :=
    ⟨⟨qMul_pos (by decide) hvp.2,fun _ h => by simp at h⟩,fun _ h => by simp at h⟩
  have hbase_v:evalTerm env ([],qMul (3,4) (vNode ij))=3 / 4 * qVal (vNode ij):=by
    simp only [evalTerm,List.foldl_nil,qMul_val (by decide:(0:Nat) < ((3,4):QRat).2) hvp.2]; simp only [qVal]; norm_num
  have hg5_t:termValid23 ([(nodeIdx (ij.1 + 1,ij.2),if p == p5 then (4,1) else (6,1))],(0,1)) :=
    ⟨⟨Nat.one_pos,fun _ h => by simp only [List.mem_singleton] at h; rw [h]; cases p <;> cases p5 <;> exact Nat.one_pos⟩,
     fun _ h => by simp at h; subst h; exact hi5⟩
  have hg7_t:termValid23 ([(nodeIdx (ij.1,ij.2 + 1),if p == p7 then (4,1) else (6,1))],(0,1)) :=
    ⟨⟨Nat.one_pos,fun _ h => by simp only [List.mem_singleton] at h; rw [h]; cases p <;> cases p7 <;> exact Nat.one_pos⟩,
     fun _ h => by simp at h; subst h; exact hi7⟩
  have hg5_v:evalTerm env ([(nodeIdx (ij.1 + 1,ij.2),if p == p5 then (4,1) else (6,1))],(0,1)) =
      (if p=p5 then (4:ℚ) else 6) * v5:=by
    simp only [evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal_zero,hv5]
    cases p <;> cases p5 <;> norm_num [qVal]
  have hg7_v:evalTerm env ([(nodeIdx (ij.1,ij.2 + 1),if p == p7 then (4,1) else (6,1))],(0,1)) =
      (if p=p7 then (4:ℚ) else 6) * v7:=by
    simp only [evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal_zero,hv7]
    cases p <;> cases p7 <;> norm_num [qVal]
  refine ⟨fun t hm => ?_,fun hlo_le hmin_le t hm => ?_⟩
  · simp only [lowerTermsFor,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hm
    rcases hm with (h1 | h2) | h3 | h4
    · rw [h1]; exact hbase_t
    · exact hlo t h2
    · rw [h3]; exact hg5_t
    · rw [h4]; exact hg7_t
  · simp only [lowerTermsFor,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hm
    rcases hm with (h1 | h2) | h3 | h4
    · rw [h1,hbase_v]; exact le_trans (le_max_left _ _) hmin_le
    · exact hlo_le t h2
    · rw [h3,hg5_v]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmin_le
    · rw [h4,hg7_v]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmin_le
lemma lowerTermsFor_max_ex {env:Nat → ℚ} {ij:Nat×Nat} {p p5 p7:Bool}
    {loTerms:List Term} {v5 v7:ℚ}
    (hv5:env (nodeIdx (ij.1 + 1,ij.2))=v5) (hv7:env (nodeIdx (ij.1,ij.2 + 1))=v7) :
    let m:=max (max (3 / 4 * qVal (vNode ij))
      (max ((if p=p5 then (4:ℚ) else 6) * v5) ((if p=p7 then (4:ℚ) else 6) * v7)))
      (loTerms.foldl (fun a t => max a (evalTerm env t)) 0)
    ∃ t ∈ lowerTermsFor ij p p5 p7 loTerms,evalTerm env t=m:=by
  have hvp:=vNode_pos ij
  have hbase_v:evalTerm env ([],qMul (3,4) (vNode ij))=3 / 4 * qVal (vNode ij):=by
    simp only [evalTerm,List.foldl_nil,qMul_val (by decide:(0:Nat) < ((3,4):QRat).2) hvp.2]; simp only [qVal]; norm_num
  have hg5_v:evalTerm env ([(nodeIdx (ij.1 + 1,ij.2),if p == p5 then (4,1) else (6,1))],(0,1)) =
      (if p=p5 then (4:ℚ) else 6) * v5:=by
    simp only [evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal_zero,hv5]
    cases p <;> cases p5 <;> norm_num [qVal]
  have hg7_v:evalTerm env ([(nodeIdx (ij.1,ij.2 + 1),if p == p7 then (4,1) else (6,1))],(0,1)) =
      (if p=p7 then (4:ℚ) else 6) * v7:=by
    simp only [evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal_zero,hv7]
    cases p <;> cases p7 <;> norm_num [qVal]
  have hmax_lo:∀ (ls:List Term) (a:ℚ),
      ls.foldl (fun m t => max m (evalTerm env t)) a=a ∨
        ∃ t ∈ ls,evalTerm env t=ls.foldl (fun m t => max m (evalTerm env t)) a:=by
    intro ls; induction ls with
    | nil => intro a; exact Or.inl rfl
    | cons t ts ih =>
      intro a
      rcases ih (max a (evalTerm env t)) with h1 | ⟨x,hx,he⟩
      · rcases max_cases a (evalTerm env t) with ⟨hm,_⟩ | ⟨hm,_⟩
        · exact Or.inl (by simpa [List.foldl_cons,hm] using h1)
        · exact Or.inr ⟨t,List.mem_cons_self,by simp only [List.foldl_cons]; linarith⟩
      · exact Or.inr ⟨x,List.mem_cons_of_mem _ hx,by simpa only [List.foldl_cons] using he⟩
  have hb_nn:0 ≤ 3 / 4 * qVal (vNode ij):=by
    have:0 < qVal (vNode ij):=div_pos (by exact_mod_cast hvp.1) (by exact_mod_cast hvp.2)
    linarith
  rcases max_cases (max (3 / 4 * qVal (vNode ij))
      (max ((if p=p5 then (4:ℚ) else 6) * v5) ((if p=p7 then (4:ℚ) else 6) * v7)))
      (loTerms.foldl (fun a t => max a (evalTerm env t)) 0) with ⟨heq,_⟩ | ⟨heq,_⟩
  · rcases max_cases (3 / 4 * qVal (vNode ij))
        (max ((if p=p5 then (4:ℚ) else 6) * v5) ((if p=p7 then (4:ℚ) else 6) * v7)) with ⟨he2,_⟩ | ⟨he2,_⟩
    · exact ⟨([],qMul (3,4) (vNode ij)),by simp [lowerTermsFor],by linarith⟩
    · rcases max_cases ((if p=p5 then (4:ℚ) else 6) * v5) ((if p=p7 then (4:ℚ) else 6) * v7) with ⟨he3,_⟩ | ⟨he3,_⟩
      · exact ⟨([(nodeIdx (ij.1 + 1,ij.2),if p == p5 then (4,1) else (6,1))],(0,1)),by simp [lowerTermsFor],by rw [hg5_v]; linarith⟩
      · exact ⟨([(nodeIdx (ij.1,ij.2 + 1),if p == p7 then (4,1) else (6,1))],(0,1)),by simp [lowerTermsFor],by rw [hg7_v]; linarith⟩
  · rcases hmax_lo loTerms 0 with h0 | ⟨t,htm,htv⟩
    · exact ⟨([],qMul (3,4) (vNode ij)),by simp [lowerTermsFor],
        by linarith [le_max_left (3 / 4 * qVal (vNode ij)) (max ((if p=p5 then (4:ℚ) else 6) * v5) ((if p=p7 then (4:ℚ) else 6) * v7))]⟩
    · exact ⟨t,by simp [lowerTermsFor,htm],by linarith⟩
lemma mem_foldl_push {α β:Type} (l:List α) (g:List β → α → List β) (acc:List β) (x:β)
    (hkeep:∀ ac a,x ∈ ac → x ∈ g ac a) (a0:α) (ha0:a0 ∈ l) (hadd:∀ ac,x ∈ g ac a0) :
    x ∈ l.foldl g acc:=by
  have hall:∀ (ls:List α) (ac:List β),x ∈ ac → x ∈ ls.foldl g ac:=by
    intro ls; induction ls with
    | nil => intro ac h; exact h
    | cons a r ih => intro ac h; exact ih _ (hkeep ac a h)
  induction l generalizing acc with
  | nil => simp at ha0
  | cons a r ih =>
    rcases List.mem_cons.mp ha0 with rfl | hr
    · exact hall r _ (hadd acc)
    · exact ih (g acc a) hr
lemma hpi_cons {pm:List ((Nat×Nat)×Bool)} {a b:Nat×Nat} {p:Bool} :
    getPiMap ((a,p) :: pm) b=if b == a then p else getPiMap pm b:=by
  unfold getPiMap; simp only [List.find?]
  by_cases h:(a == b)=true
  · have he:a=b:=beq_iff_eq.mp h; subst he; simp
  · have hb:(b == a)=false :=
      Bool.eq_false_iff.mpr fun h2 => h (beq_iff_eq.mpr (beq_iff_eq.mp h2).symm)
    simp [h,hb]
lemma hnb_cons {nb:List (Nat×NRat×NRat)} {ka kb:Nat} {ba:NRat×NRat} :
    getNB ((ka,ba) :: nb) kb=if kb == ka then ba else getNB nb kb:=by
  unfold getNB; simp only [List.find?]
  by_cases h:(ka == kb)=true
  · have he:ka=kb:=beq_iff_eq.mp h; subst he; simp
  · have hb:(kb == ka)=false :=
      Bool.eq_false_iff.mpr fun h2 => h (beq_iff_eq.mpr (beq_iff_eq.mp h2).symm)
    simp [h,hb]
lemma eval_failOpts_ok {env:Nat → ℚ} {xl xr yl yr:QRat} {ij:Nat×Nat} {p p5 p7:Bool}
    {h5 h7:NRat} {pw:PreWin}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < env 0) (hx_hi:env 0 ≤ qVal xr) (hy_lo:qVal yl < env 1) (hy_hi:env 1 ≤ qVal yr)
    (hlt5:ij.1 + ij.2 < 5)
    (hh5p:0 < h5.2) (hh7p:0 < h7.2)
    (h5le:(if p=p5 then (4:ℚ) else 6) * env (nodeIdx (ij.1 + 1,ij.2)) ≤ nVal h5)
    (h7le:(if p=p7 then (4:ℚ) else 6) * env (nodeIdx (ij.1,ij.2 + 1)) ≤ nVal h7)
    (hlo_v:∀ t ∈ pw.loTerms,termValid23 t∧∃ k c,t=([(k,c)],(0,1))∧(k=0∨k=1)∧0 < c.1∧0 < c.2)
    (hlo_m:∀ t ∈ pw.loTerms,evalTerm env t ≤ nVal pw.loMax)
    (hht_v:termValid23 pw.hiTerm) (hhl_p:0 < pw.hiLo.2) (hhl_lt:nVal pw.hiLo < evalTerm env pw.hiTerm)
    (hfail:∀ w,max (3 / 4 * qVal (vNode ij)) (max ((if p=p5 then (4:ℚ) else 6) * env (nodeIdx (ij.1 + 1,ij.2)))
        ((if p=p7 then (4:ℚ) else 6) * env (nodeIdx (ij.1,ij.2 + 1)))) ≤ w →
      w ≤ qVal (vNode ij) →
      ¬ ((∀ t ∈ pw.loTerms,evalTerm env t ≤ w) ∧
         (if pw.hiStrict then w < evalTerm env pw.hiTerm else w ≤ evalTerm env pw.hiTerm)))
    (hlmxp:0 < pw.loMax.2) :
    let v:=vNode ij; let vn:NRat:=(1,5 ^ ij.1 * 7 ^ ij.2)
    let baseVn:NRat:=(3,4 * (5 ^ ij.1 * 7 ^ ij.2))
    let terms:=lowerTermsFor ij p p5 p7 pw.loTerms
    let getTHi (t:Term):NRat :=
      match t.1 with
      | [] => baseVn
      | [(k,_)] => if k == 0 || k == 1 then (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
        else if k == nodeIdx (ij.1 + 1,ij.2) then h5 else h7
      | _ => (0,1)
    let zHi:=nMax (nMax baseVn pw.loMax) (nMax h5 h7)
    (nLt vn zHi || (if pw.hiStrict then nLe pw.hiLo zHi else nLt pw.hiLo zHi))=true ∧
    ∃ fi ∈ terms.foldl (fun facc t =>
      let tHi:=getTHi t
      let f1:=if nLt vn tHi then facc++[[failIneqFirst t v]] else facc
      if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then f1++[[failIneqSecond t pw.hiTerm pw.hiStrict]] else f1) [],
      ∀ iq ∈ fi,ineqOk env iq:=by
  intro v vn baseVn terms getTHi zHi
  have hvp:=vNode_pos ij
  have hbp:0 < baseVn.2:=by dsimp only [baseVn]; positivity
  have hbv:nVal baseVn=3 / 4 * qVal v:=by dsimp only [baseVn,v]; simp [nVal,qVal,vNode]; ring
  have hvnp:0 < vn.2:=hvp.2
  have hvnv:nVal vn=qVal v:=by dsimp only [vn,v]; simp [nVal,qVal,vNode]
  have hzhip:0 < zHi.2:=nMax_pos (nMax_pos hbp hlmxp) (nMax_pos hh5p hh7p)
  have hzhiv:nVal zHi=max (max (3 / 4 * qVal v) (nVal pw.loMax)) (max (nVal h5) (nVal h7)):=by
    dsimp only [zHi]; rw [nMax_val (nMax_pos hbp hlmxp) (nMax_pos hh5p hh7p),nMax_val hbp hlmxp,nMax_val hh5p hh7p,hbv]
  set m:=max (max (3 / 4 * qVal v) (max ((if p=p5 then (4:ℚ) else 6) * env (nodeIdx (ij.1 + 1,ij.2)))
      ((if p=p7 then (4:ℚ) else 6) * env (nodeIdx (ij.1,ij.2 + 1)))))
    (pw.loTerms.foldl (fun a t => max a (evalTerm env t)) 0)
  have hm_le_zHi:m ≤ nVal zHi:=by
    rw [hzhiv]
    refine max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
      (max_le (le_trans h5le (le_trans (le_max_left _ _) (le_max_right _ _)))
              (le_trans h7le (le_trans (le_max_right _ _) (le_max_right _ _))))) ?_
    exact foldl_max_le_of_all (le_trans (nVal_nonneg _) (le_trans (le_max_right _ _) (le_max_left _ _)))
      (fun t ht => le_trans (hlo_m t ht) (le_trans (le_max_right _ _) (le_max_left _ _)))
  rcases lowerTermsFor_max_ex (env:=env) (ij:=ij) (p:=p) (p5:=p5) (p7:=p7) rfl rfl (loTerms:=pw.loTerms) with ⟨t0,ht0m,ht0v⟩
  have htv0:=(lowerTermsFor_valid (env:=env) hlt5 rfl rfl (fun t ht => (hlo_v t ht).1)).1 t0 ht0m
  have hth_bd:0 < (getTHi t0).2∧evalTerm env t0 ≤ nVal (getTHi t0):=by
    dsimp only [terms,lowerTermsFor] at ht0m
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ht0m
    rcases ht0m with (h1 | hlm) | h3 | h4
    · rw [h1]; refine ⟨hbp,?_⟩
      simp only [getTHi,hbv,evalTerm,List.foldl_nil,qMul_val (by decide:(0:Nat) < ((3,4):QRat).2) hvp.2,v]; simp only [qVal]; norm_num
    · rcases (hlo_v t0 hlm).2 with ⟨k,c,rfl,hk,hc1,hc2⟩
      have hb:=evalTermBoundsN_sound hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi (Or.inr ⟨k,c,rfl,hk,hc1,hc2⟩)
      have hc01:(k == 0 || k == 1)=true:=by rcases hk with rfl | rfl <;> rfl
      simp only [getTHi,hc01,↓reduceIte]; exact ⟨hb.2.1,hb.2.2.2.1⟩
    · rw [h3]; have hc01:(nodeIdx (ij.1 + 1,ij.2) == 0 || nodeIdx (ij.1 + 1,ij.2) == 1)=false:=by
        simp only [nodeIdx,Bool.or_eq_false_iff,beq_eq_false_iff_ne]; omega
      simp only [getTHi,hc01,Bool.false_eq_true,↓reduceIte,beq_self_eq_true]
      refine ⟨hh5p,?_⟩
      simp only [evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal_zero]
      have:qVal (if p == p5 then (4,1) else (6,1))=(if p=p5 then (4:ℚ) else 6):=by
        cases p <;> cases p5 <;> norm_num [qVal]
      rw [this]; exact h5le
    · rw [h4]; have hc01:(nodeIdx (ij.1,ij.2 + 1) == 0 || nodeIdx (ij.1,ij.2 + 1) == 1)=false:=by
        simp only [nodeIdx,Bool.or_eq_false_iff,beq_eq_false_iff_ne]; omega
      have hne5:(nodeIdx (ij.1,ij.2 + 1) == nodeIdx (ij.1 + 1,ij.2))=false:=by
        simp only [nodeIdx,beq_eq_false_iff_ne]; rw [show ij.1 + (ij.2 + 1)=(ij.1 + 1) + ij.2 by omega]; omega
      simp only [getTHi,hc01,hne5,Bool.false_eq_true,↓reduceIte]
      refine ⟨hh7p,?_⟩
      simp only [evalTerm,List.foldl_cons,List.foldl_nil,zero_add,qVal_zero]
      have:qVal (if p == p7 then (4,1) else (6,1))=(if p=p7 then (4:ℚ) else 6):=by
        cases p <;> cases p7 <;> norm_num [qVal]
      rw [this]; exact h7le
  have hkeep:∀ (x:List Ineq) (ac:List (List Ineq)) (t:Term),x ∈ ac →
      x ∈ (let tHi:=getTHi t; let f1:=if nLt vn tHi then ac++[[failIneqFirst t v]] else ac
           if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then f1++[[failIneqSecond t pw.hiTerm pw.hiStrict]] else f1):=by
    intro x ac t h; dsimp only; split_ifs <;> simp [h]
  by_cases hgt:qVal v < m
  · have hcf:(nLt vn zHi || (if pw.hiStrict then nLe pw.hiLo zHi else nLt pw.hiLo zHi))=true:=by
      have:nLt vn zHi=true:=(nLt_iff hvnp hzhip).mpr (by linarith)
      rw [this]; rfl
    have hlt_t0:nLt vn (getTHi t0)=true:=(nLt_iff hvnp hth_bd.1).mpr (by linarith [hth_bd.2])
    refine ⟨hcf,[failIneqFirst t0 v],
      mem_foldl_push _ _ [] _ (hkeep _) t0 ht0m (fun ac => by dsimp only; rw [if_pos hlt_t0]; split_ifs <;> simp),
      fun iq hm => by simp only [List.mem_singleton] at hm; subst hm; exact failIneqFirst_ok htv0 hvp.2 (by linarith)⟩
  · have hle:m ≤ qVal v:=le_of_not_gt hgt
    have hlo_all:∀ t ∈ pw.loTerms,evalTerm env t ≤ m:=fun t ht =>
      le_trans ((max_foldl_ge (env:=env) pw.loTerms 0).2 t ht) (le_max_right _ _)
    have hns:=hfail m (le_max_left _ _) hle
    have hfh:if pw.hiStrict then evalTerm env pw.hiTerm ≤ m else evalTerm env pw.hiTerm < m:=by
      by_contra hc
      have hok:if pw.hiStrict then m < evalTerm env pw.hiTerm else m ≤ evalTerm env pw.hiTerm:=by
        cases hs:pw.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hc ⊢ <;> linarith
      exact hns ⟨hlo_all,hok⟩
    have hc_zHi:(if pw.hiStrict then nLe pw.hiLo zHi else nLt pw.hiLo zHi)=true:=by
      cases hs:pw.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hfh ⊢
      · exact (nLt_iff hhl_p hzhip).mpr (by linarith)
      · exact (nLe_iff hhl_p hzhip).mpr (by linarith)
    have hc_t0:(if pw.hiStrict then nLe pw.hiLo (getTHi t0) else nLt pw.hiLo (getTHi t0))=true:=by
      cases hs:pw.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hfh ⊢
      · exact (nLt_iff hhl_p hth_bd.1).mpr (by linarith [hth_bd.2])
      · exact (nLe_iff hhl_p hth_bd.1).mpr (by linarith [hth_bd.2])
    refine ⟨by rw [hc_zHi]; simp,[failIneqSecond t0 pw.hiTerm pw.hiStrict],
      mem_foldl_push _ _ [] _ (hkeep _) t0 ht0m (fun ac => by dsimp only; rw [if_pos hc_t0]; simp),
      fun iq hm => by
        simp only [List.mem_singleton] at hm; subst hm
        exact failIneqSecond_ok htv0 hht_v (by rwa [ht0v])⟩
lemma windowExprs_loTerms_ne (ij:Nat×Nat) (p e:Bool) (info4:List Info4) (info3:List Info3)
    (xl xr yl yr:QRat) :
    ∀ pw ∈ (windowExprs ij p e info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr),pw.loTerms≠[]:=by
  intro pw hpw
  unfold windowExprs at hpw
  rw [List.mem_map] at hpw
  rcases hpw with ⟨w,hw,rfl⟩
  have hmem_if:∀ {α:Type} {c:Bool} {a b:α},b ∈ (if c then [a] else []) → b=a:=by
    intro _ c a b hm; cases c <;> simp at hm; exact hm
  dsimp only [precomputeWin] at hw ⊢
  generalize heff:(if p then (if (listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩).p4 && (listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩).d3 then (1:Int) else 0) - (if (if ij.1 == 0 then e else true) && (listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩).q4 && (listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩).q3 then 1 else 0) - 1 else (if (listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩).p4 && (listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩).d3 then 1 else 0) - (if (if ij.1 == 0 then e else true) && (listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩).q4 && (listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩).q3 then 1 else 0))=eff at hw
  by_cases h0:(eff == 0)=true
  · rw [if_pos h0,List.mem_append] at hw; rcases hw with h | h <;> (have:=hmem_if h; subst this; simp)
  · rw [if_neg h0] at hw
    by_cases h1:(eff == 1)=true
    · rw [if_pos h1,List.mem_append] at hw; rcases hw with h | h <;> (have:=hmem_if h; subst this; simp)
    · rw [if_neg h1] at hw
      by_cases hm1:(eff == -1)=true
      · rw [if_pos hm1,List.mem_append] at hw; rcases hw with h | h <;> (have:=hmem_if h; subst this; simp)
      · rw [if_neg hm1] at hw
        by_cases hm2:(eff == -2)=true
        · rw [if_pos hm2,List.mem_append] at hw; rcases hw with h | h <;> (have:=hmem_if h; subst this; simp)
        · rw [if_neg hm2] at hw; cases hw
def SatBranch (s:Nat×Nat → Bool×ℚ) (env:Nat → ℚ)
    (order:List (Nat×Nat)) (remLeaves:Nat)
    (curActs:List LazyIneq) (piMap:List ((Nat×Nat)×Bool))
    (nodeBounds:List (Nat×NRat×NRat)) (imax:List ((Nat×Nat)×List Term)):Prop :=
  remLeaves=(order.filter fun ij => ij.1 + ij.2 == 5).length ∧
  order.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2)∧order.Nodup ∧
  (∀ ij ∈ order,1 ≤ ij.1 + ij.2∧ij.1 + ij.2 ≤ 5) ∧
  (∀ a ∈ curActs,actValid env a) ∧
  (∀ ij ∈ allNodes,ij≠(0,0) → ij ∉ order →
    getPiMap piMap ij=(s ij).1 ∧
    0 < (getNB nodeBounds (nodeIdx ij)).1.2∧0 < (getNB nodeBounds (nodeIdx ij)).2.2 ∧
    nVal (getNB nodeBounds (nodeIdx ij)).1 ≤ env (nodeIdx ij) ∧
    env (nodeIdx ij) ≤ nVal (getNB nodeBounds (nodeIdx ij)).2 ∧
    GoodLo (env (nodeIdx ij)) (nVal (getNB nodeBounds (nodeIdx ij)).1)) ∧
  (∀ p ∈ imax,p.1 ∈ allNodes∧∃ t ∈ p.2,termValid23 t∧env (nodeIdx p.1) ≤ evalTerm env t)
lemma checkDfsGo_sound_aux {e:Bool} {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3}
    {s:Nat×Nat → Bool×ℚ} {env:Nat → ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < env 0) (hx_hi:env 0 ≤ qVal xr) (hy_lo:qVal yl < env 1) (hy_hi:env 1 ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (henv_nn:∀ k < 23,0 ≤ env k)
    (henv_s:∀ ij,1 ≤ ij.1 + ij.2 → ij.1 + ij.2 ≤ 5 → env (nodeIdx ij)=(s ij).2)
    (hnodes:∀ i j,1 ≤ i + j → i + j ≤ 5 →
      let v:=qVal (vNode (i,j)); let epsNu:=if i == 0 then e else true
      let i4:=listGetD info4 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
      let i3:=listGetD info3 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
      let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if epsNu && i4.q4 && i3.q3 then 1 else 0)
      3 / 4 * v ≤ (s (i,j)).2∧(s (i,j)).2 ≤ v∧scP (env 0) (env 1) (s (i,j)).1 d (s (i,j)).2 ∧
      (i + j < 5 → let a:=s (i + 1,j); let b:=s (i,j + 1); let r:=s (i,j)
        lbP v r.1 a b ≤ r.2∧(∀ w,lbP v r.1 a b ≤ w → scP (env 0) (env 1) r.1 d w → r.2 ≤ w) ∧
        (r.1≠i4.p4 → ∀ w,lbP v i4.p4 a b ≤ w → w ≤ v → ¬ scP (env 0) (env 1) i4.p4 d w)))
    (hroot:let i4:=listGetD info4 0 ⟨0,false,0,false⟩; let i3:=listGetD info3 0 ⟨0,false,0,false⟩
      let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if e && i4.q4 && i3.q3 then 1 else 0)
      ∀ q w,lbP 1 q (s (1,0)) (s (0,1)) ≤ w → w ≤ 1 → ¬ scP (env 0) (env 1) q d w)
    (order:List (Nat×Nat)) :
    ∀ (idx remLeaves:Nat) (curActs:List LazyIneq) (piMap:List ((Nat×Nat)×Bool))
      (nodeBounds:List (Nat×NRat×NRat)) (imax:List ((Nat×Nat)×List Term))
      (ts rest:List TaggedTree),
      SatBranch s env order remLeaves curActs piMap nodeBounds imax →
      checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4
        (mkWinMap e xl xr yl yr info4 info3) idx remLeaves order curActs piMap nodeBounds imax ts=some rest →
      False:=by
  have hgetW:=fun {ij} (hij:ij ∈ allNodes) p => getWins_mkWinMap e xl xr yl yr info4 info3 hij p
  have hws_all:=fun {ij} (hij:ij ∈ allNodes) p =>
    let hcx:=checkX_at hxl_p hxr_p hx_lo hx_hi hij hchk4
    let hcy:=checkY_at hyl_p hyr_p hy_lo hy_hi hij hchk3
    windowExprs_sound (ij:=ij) (p:=p) (epsRoot:=e) hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi
      ⟨hcx.1,hcx.2.1⟩ ⟨hcy.1,hcy.2.1⟩
  have hkill_early:∀ {idx:Nat} {curActs:List LazyIneq} {tidx:Nat} {pairs:List (Nat×Nat)},
      (∀ a ∈ curActs,actValid env a) →
      (idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs)=true → False:=by
    intro idx curActs tidx pairs ha hok
    simp only [Bool.and_eq_true] at hok
    exact checkFarkas_sound _ _ env (evalLazyIneqs_ok ha) henv_nn hok.2
  induction order with
  | nil =>
    intro idx remLeaves curActs piMap nodeBounds imax ts rest hsat hres
    rcases hsat with ⟨hrl,_,_,_,hacts,hdone,himax⟩
    unfold checkDfsGo at hres; dsimp only at hres
    cases he:(match remLeaves,ts with
      | 0,TaggedTree.early tidx pairs :: rest' =>
        if idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs then some (some rest') else none
      | _,_ => none) with
    | some o =>
      rw [he] at hres; cases o with
      | none => cases hres
      | some rs =>
        cases remLeaves with
        | succ _ => cases ts <;> cases he
        | zero =>
          cases ts with
          | nil => cases he
          | cons tr trs =>
            cases tr with
            | leaf _ => cases he
            | split _ _ => cases he
            | early tidx ps =>
              by_cases hok:(idx == tidx && checkFarkas (evalLazyIneqs curActs) ps)=true
              · exact hkill_early hacts hok
              · simp only [hok,Bool.false_eq_true,↓reduceIte] at he; cases he
    | none =>
      rw [he] at hres; dsimp only at hres
      have h0m:(0,0) ∈ allNodes:=by decide +kernel
      have h5d:=hdone (1,0) (allNodes_mem_iff (by omega)) (by decide) (by simp)
      have h7d:=hdone (0,1) (allNodes_mem_iff (by omega)) (by decide) (by simp)
      set p5:=getPiMap piMap (1,0); set p7:=getPiMap piMap (0,1)
      have h5v:env (nodeIdx (1,0))=(s (1,0)).2:=henv_s (1,0) (by omega) (by omega)
      have h7v:env (nodeIdx (0,1))=(s (0,1)).2:=henv_s (0,1) (by omega) (by omega)
      set h5:=(getNB nodeBounds (nodeIdx (1,0))).2
      set h7:=(getNB nodeBounds (nodeIdx (0,1))).2
      have hopts:∀ pr:Bool,∃ o ∈ (let wins:=listGetD (mkWinMap e xl xr yl yr info4 info3) (2 * (nodeIdx (0,0) - 2) + if pr then 1 else 0) []
          if wins.isEmpty then [[]]
          else wins.foldl (fun acc pw =>
            let tsR:=lowerTermsFor (0,0) pr p5 p7 pw.loTerms
            tsR.foldl (fun acc2 t =>
              let tHi:NRat:=match t.1 with
                | [] => (3,4)
                | [(k,_)] => if k == 0 || k == 1 then (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                  else if k == nodeIdx (1,0) then nMul (if pr == p5 then (4,1) else (6,1)) h5
                  else nMul (if pr == p7 then (4,1) else (6,1)) h7
                | _ => (0,1)
              let a1:=if nLt (1,1) tHi then acc2++[pw.bIneqs++[failIneqFirst t (1,1)]] else acc2
              if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then
                a1++[pw.bIneqs++[failIneqSecond t pw.hiTerm pw.hiStrict]] else a1) acc) []),
          ∀ iq ∈ o,ineqOk env iq:=by
        intro pr; dsimp only; rw [hgetW h0m pr]
        have hws:=hws_all h0m pr
        rcases hws.2.1 with ⟨pw0,hpw0,hbi0⟩
        have hne:((windowExprs (0,0) pr e info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr)).isEmpty=false:=by
          cases hew:(windowExprs (0,0) pr e info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr) with
          | nil => rw [hew] at hpw0; simp at hpw0
          | cons _ _ => rfl
        rw [if_neg (by rw [hne]; decide)]
        have hp0:=hws.1 pw0 hpw0
        have hg5_p:0 < (nMul (if pr == p5 then (4,1) else (6,1)) h5).2 :=
          nMul_pos (by cases (pr == p5) <;> decide) h5d.2.2.1
        have hg7_p:0 < (nMul (if pr == p7 then (4,1) else (6,1)) h7).2 :=
          nMul_pos (by cases (pr == p7) <;> decide) h7d.2.2.1
        have h5_bd:(if pr=p5 then (4:ℚ) else 6) * env (nodeIdx (1,0)) ≤ nVal (nMul (if pr == p5 then (4,1) else (6,1)) h5):=by
          rw [nMul_val (by cases (pr == p5) <;> decide) h5d.2.2.1]
          have:nVal (if pr == p5 then (4,1) else (6,1))=(if pr=p5 then (4:ℚ) else 6):=by
            cases pr <;> cases p5 <;> norm_num [nVal]
          rw [this]; exact mul_le_mul_of_nonneg_left h5d.2.2.2.2.1 (by split_ifs <;> norm_num)
        have h7_bd:(if pr=p7 then (4:ℚ) else 6) * env (nodeIdx (0,1)) ≤ nVal (nMul (if pr == p7 then (4,1) else (6,1)) h7):=by
          rw [nMul_val (by cases (pr == p7) <;> decide) h7d.2.2.1]
          have:nVal (if pr == p7 then (4,1) else (6,1))=(if pr=p7 then (4:ℚ) else 6):=by
            cases pr <;> cases p7 <;> norm_num [nVal]
          rw [this]; exact mul_le_mul_of_nonneg_left h7d.2.2.2.2.1 (by split_ifs <;> norm_num)
        have hfo:=eval_failOpts_ok (ij:=(0,0)) (p:=pr) (p5:=p5) (p7:=p7)
          (h5:=nMul (if pr == p5 then (4,1) else (6,1)) h5)
          (h7:=nMul (if pr == p7 then (4,1) else (6,1)) h7)
          (pw:=pw0) hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi (by omega)
          hg5_p hg7_p h5_bd h7_bd hp0.2.1 hp0.2.2.2.2.2.2.2.2.1 hp0.2.2.1 hp0.2.2.2.2.2.2.1
          hp0.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun w hw1 hw2 ⟨hlo_w,hhi_w⟩ => by
            have hlb:lbP 1 pr (s (1,0)) (s (0,1)) ≤ w:=by
              simp only [lbP,mul_one,← h5d.1,← h7d.1,← h5v,← h7v]; simpa [vNode,qVal] using hw1
            have hsc:=(hp0.2.2.2.2.2.2.2.2.2.2.2.2.2 hbi0 w (by simpa [vNode,qVal] using le_trans (le_max_left _ _) hw1) hw2).mpr ⟨hlo_w,hhi_w⟩
            exact hroot pr w hlb (by simpa [vNode,qVal] using hw2) (by simpa [nodeIdx] using hsc))
          hp0.2.2.2.2.2.1
        rcases hfo.2 with ⟨fi,hfim,hfiok⟩
        refine ⟨pw0.bIneqs++fi,?_,fun iq hm => by
          rcases List.mem_append.mp hm with h1 | h2
          · exact ⟨(hp0.1 iq h1).1,(hp0.1 iq h1).2,hbi0 iq h1⟩
          · exact hfiok iq h2⟩
        apply mem_foldl_push _ _ [] _ (fun ac pw h => by
          have hk:∀ (ls:List Term) (ac':List (List Ineq)),pw0.bIneqs++fi ∈ ac' → pw0.bIneqs++fi ∈ ls.foldl (fun acc2 t => let tHi:NRat:=match t.1 with | [] => (3,4) | [(k,_)] => if k == 0 || k == 1 then (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2 else if k == nodeIdx (1,0) then nMul (if pr == p5 then (4,1) else (6,1)) h5 else nMul (if pr == p7 then (4,1) else (6,1)) h7 | _ => (0,1); let a1:=if nLt (1,1) tHi then acc2++[pw.bIneqs++[failIneqFirst t (1,1)]] else acc2; if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then a1++[pw.bIneqs++[failIneqSecond t pw.hiTerm pw.hiStrict]] else a1) ac':=by
            intro ls; induction ls with
            | nil => intro ac' h; exact h
            | cons t r ihr =>
              intro ac' h; apply ihr; dsimp only
              have hmem1:∀ (c:Bool) (l:List (List Ineq)) (x:List Ineq),pw0.bIneqs++fi ∈ l → pw0.bIneqs++fi ∈ (if c then l++[x] else l):=by
                intro c l x hm
                cases c
                · exact hm
                · exact List.mem_append_left _ hm
              exact hmem1 _ _ _ (hmem1 _ _ _ h)
          exact hk _ ac h) pw0 hpw0
        intro ac
        have hfold_pair:∀ (ls:List Term) (ac1 ac2:List (List Ineq)),
            (∀ x ∈ ac1,pw0.bIneqs++x ∈ ac2) →
            ∀ x ∈ ls.foldl (fun facc t =>
              let tHi:NRat:=match t.1 with
                | [] => (3,4 * (5 ^ 0 * 7 ^ 0))
                | [(k,_)] => if k == 0 || k == 1 then (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                  else if k == nodeIdx (1,0) then nMul (if pr == p5 then (4,1) else (6,1)) h5
                  else nMul (if pr == p7 then (4,1) else (6,1)) h7
                | _ => (0,1)
              let f1:=if nLt (1,1) tHi then facc++[[failIneqFirst t (1,1)]] else facc
              if (if pw0.hiStrict then nLe pw0.hiLo tHi else nLt pw0.hiLo tHi) then f1++[[failIneqSecond t pw0.hiTerm pw0.hiStrict]] else f1) ac1,
            pw0.bIneqs++x ∈ ls.foldl (fun acc2 t =>
              let tHi:NRat:=match t.1 with
                | [] => (3,4)
                | [(k,_)] => if k == 0 || k == 1 then (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                  else if k == nodeIdx (1,0) then nMul (if pr == p5 then (4,1) else (6,1)) h5
                  else nMul (if pr == p7 then (4,1) else (6,1)) h7
                | _ => (0,1)
              let a1:=if nLt (1,1) tHi then acc2++[pw0.bIneqs++[failIneqFirst t (1,1)]] else acc2
              if (if pw0.hiStrict then nLe pw0.hiLo tHi else nLt pw0.hiLo tHi) then
                a1++[pw0.bIneqs++[failIneqSecond t pw0.hiTerm pw0.hiStrict]] else a1) ac2:=by
          intro ls; induction ls with
          | nil => intro ac1 ac2 hsub x hx; exact hsub x hx
          | cons t r ihr =>
            intro ac1 ac2 hsub x hx
            apply ihr _ _ (fun y hy => ?_) x hx
            dsimp only at hy ⊢
            rw [show (3,4 * (5 ^ 0 * 7 ^ 0))=(3,4) by decide] at hy
            set th:NRat:=match t.1 with | [] => (3,4) | [(k,_)] => if k == 0 || k == 1 then (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2 else if k == nodeIdx (1,0) then nMul (if pr == p5 then (4,1) else (6,1)) h5 else nMul (if pr == p7 then (4,1) else (6,1)) h7 | _ => (0,1)
            change y ∈ (if (if pw0.hiStrict then nLe pw0.hiLo th else nLt pw0.hiLo th) then (if nLt (1,1) th then ac1++[[failIneqFirst t (1,1)]] else ac1)++[[failIneqSecond t pw0.hiTerm pw0.hiStrict]] else (if nLt (1,1) th then ac1++[[failIneqFirst t (1,1)]] else ac1)) at hy
            change pw0.bIneqs++y ∈ (if (if pw0.hiStrict then nLe pw0.hiLo th else nLt pw0.hiLo th) then (if nLt (1,1) th then ac2++[pw0.bIneqs++[failIneqFirst t (1,1)]] else ac2)++[pw0.bIneqs++[failIneqSecond t pw0.hiTerm pw0.hiStrict]] else (if nLt (1,1) th then ac2++[pw0.bIneqs++[failIneqFirst t (1,1)]] else ac2))
            have hpush:∀ (c:Bool) (l1 l2:List (List Ineq)) (f:List Ineq),
                (∀ z ∈ l1,pw0.bIneqs++z ∈ l2) →
                ∀ z ∈ (if c then l1++[f] else l1),pw0.bIneqs++z ∈ (if c then l2++[pw0.bIneqs++f] else l2):=by
              intro c l1 l2 f hs z hz; cases c
              · exact hs z hz
              · rcases List.mem_append.mp hz with h1 | h2
                · exact List.mem_append_left _ (hs z h1)
                · rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ (List.mem_singleton_self _)
            exact hpush _ _ _ _ (hpush _ _ _ _ hsub) y hy
        exact hfold_pair _ [] ac (fun _ h => by simp at h) fi hfim
      rcases hopts false with ⟨o0,ho0m,ho0ok⟩
      rcases hopts true with ⟨o1,ho1m,ho1ok⟩
      have hne0:∀ (l:List (List Ineq)),o0 ∈ l → l.isEmpty=false:=fun l h => by cases l; simp at h; rfl
      have hne1:∀ (l:List (List Ineq)),o1 ∈ l → l.isEmpty=false:=fun l h => by cases l; simp at h; rfl
      rw [if_neg (by rw [hne0 _ ho0m,hne1 _ ho1m]; decide)] at hres
      have ho0_p:=(by
        apply foldl_opt_pass _ _ _ o0 ho0m _ (some ts) rest hres
        · intro _; exact foldl_opt_none _ _ (fun _ => rfl)
        · intro _ hno; exact opt_none_of_not_some hno)
      rcases ho0_p with ⟨ts0,ts1,hstep0⟩
      have ho1_p:=foldl_opt_pass _ _ (fun _ => rfl) o1 ho1m
        (fun s' hno => by
          cases s' with
          | nil => rfl
          | cons tr rs => dsimp only; split_ifs with hct; exact absurd (by simp [hct]) (hno rs); rfl)
        (some ts0) ts1 hstep0
      rcases ho1_p with ⟨ts2,ts3,hstep1⟩
      cases ts2 with
      | nil => simp at hstep1
      | cons tr rs =>
        dsimp only at hstep1; split_ifs at hstep1 with hct
        · have hall_iq:∀ iq ∈ revAppend o1 (revAppend o0 (evalLazyIneqs curActs)),ineqOk env iq:=by
            intro iq hm; rcases revAppend_mem.mp hm with h1 | h2
            · exact ho1ok iq h1
            · rcases revAppend_mem.mp h2 with h3 | h4; exact ho0ok iq h3; exact evalLazyIneqs_ok hacts iq h4
          exact checkTree_sound henv_nn tr _ imax hall_iq himax hct
  | cons ij restOrder ih =>
    intro idx remLeaves curActs piMap nodeBounds imax ts rest hsat hres
    rcases hsat with ⟨hrl,hpw,hndup,hord,hacts,hdone,himax⟩
    unfold checkDfsGo at hres; dsimp only at hres
    cases he:(match remLeaves,ts with
      | 0,TaggedTree.early tidx pairs :: rest' =>
        if idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs then some (some rest') else none
      | _,_ => none) with
    | some o =>
      rw [he] at hres; cases o with
      | none => cases hres
      | some rs =>
        cases remLeaves with
        | succ _ => cases ts <;> cases he
        | zero =>
          cases ts with
          | nil => cases he
          | cons tr trs =>
            cases tr with
            | leaf _ => cases he
            | split _ _ => cases he
            | early tidx ps =>
              by_cases hok:(idx == tidx && checkFarkas (evalLazyIneqs curActs) ps)=true
              · exact hkill_early hacts hok
              · simp only [hok,Bool.false_eq_true,↓reduceIte] at he; cases he
    | none =>
      rw [he] at hres; dsimp only at hres
      have hij_b:=hord ij List.mem_cons_self
      have hij_mem:ij ∈ allNodes:=allNodes_mem_iff hij_b.2
      have hnd:=hnodes ij.1 ij.2 hij_b.1 hij_b.2
      have hij_v:env (nodeIdx ij)=(s ij).2:=henv_s ij hij_b.1 hij_b.2
      have hvp:=vNode_pos ij
      have hbase_p:(0:ℕ) < (3,4 * (5 ^ ij.1 * 7 ^ ij.2)).2:=by positivity
      have hbase_v:nVal (3,4 * (5 ^ ij.1 * 7 ^ ij.2))=3 / 4 * qVal (vNode ij):=by simp [nVal,qVal,vNode]; ring
      have hvn_p:(0:ℕ) < (1,5 ^ ij.1 * 7 ^ ij.2).2:=hvp.2
      have hvn_v:nVal (1,5 ^ ij.1 * 7 ^ ij.2)=qVal (vNode ij):=by simp [nVal,qVal,vNode]
      have hzlt:nodeIdx ij < 23:=nodeIdx_lt23 hij_b.2
      cases remLeaves with
      | succ rL =>
        cases hrl0:(ij.1 + ij.2 == 5)
        · have hpw_l:=(List.pairwise_cons.mp hpw).1
          have hzero:((ij :: restOrder).filter fun a => a.1 + a.2 == 5)=[]:=by
            apply List.filter_eq_nil_iff.mpr; intro a ha; simp only [beq_iff_eq]
            rcases List.mem_cons.mp ha with rfl | hr
            · exact beq_eq_false_iff_ne.mp hrl0
            · have:=hpw_l a hr; have:=beq_eq_false_iff_ne.mp hrl0; omega
          rw [hzero] at hrl; simp at hrl
        · have hrl_rest:rL=(restOrder.filter fun a => a.1 + a.2 == 5).length:=by
            rw [List.filter_cons,hrl0] at hrl; simp at hrl; omega
          set p:=(s ij).1
          have hws:=hws_all hij_mem p
          rcases hws.2.2 (s ij).2 hnd.1 hnd.2.1 hnd.2.2.1 with ⟨pw0,hpw0,hbi0,hlo0,hhi0⟩
          have hp0:=hws.1 pw0 hpw0
          have hne_lo:=windowExprs_loTerms_ne ij p e info4 info3 xl xr yl yr pw0 hpw0
          have hlo_gl:GoodLo (s ij).2 (nVal (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin)):=by
            rw [nMax_val hbase_p hp0.2.2.2.2.1]
            exact goodLo_max (goodLo_baseVn ij _) (Or.inl ((hp0.2.2.2.2.2.2.2.2.2.1 (s ij).2 hlo0).2 hne_lo))
          have hlo_le:nVal (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) ≤ (s ij).2:=by
            rw [nMax_val hbase_p hp0.2.2.2.2.1,hbase_v]; exact max_le hnd.1 (hp0.2.2.2.2.2.2.2.2.2.1 (s ij).2 hlo0).1
          have hhi_ge:(s ij).2 ≤ nVal (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi):=by
            rw [nMin_val hvn_p hp0.2.2.2.2.2.2.2.1,hvn_v]
            have h1:=hp0.2.2.2.2.2.2.2.2.2.2.2.2.1
            exact le_min hnd.2.1 (by cases hs:pw0.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hhi0 <;> linarith)
          have hnoskip:(if pw0.hiStrict then nLe (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi) (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin)
              else nLt (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi) (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin))=false:=by
            have hltv:=lt_vn_of_goodLo hlo_le (by rw [hvn_v]; exact hnd.2.1) hlo_gl
            have h1:=hp0.2.2.2.2.2.2.2.2.2.2.2.2.1
            cases hs:pw0.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hhi0 ⊢
            · exact Bool.eq_false_iff.mpr fun h => by have:=(nLt_iff (nMin_pos hvn_p hp0.2.2.2.2.2.2.2.1) (nMax_pos hbase_p hp0.2.2.2.2.1)).mp h; linarith
            · exact Bool.eq_false_iff.mpr fun h => by
                have:=(nLe_iff (nMin_pos hvn_p hp0.2.2.2.2.2.2.2.1) (nMax_pos hbase_p hp0.2.2.2.2.1)).mp h
                rw [nMin_val hvn_p hp0.2.2.2.2.2.2.2.1,hvn_v] at this
                rcases min_cases (qVal (vNode ij)) (nVal pw0.hiHi) with ⟨hm,_⟩ | ⟨hm,_⟩ <;> linarith
          have h_p:=foldl_opt_pass [false,true] _ (fun _ => foldl_opt_none _ _ (fun _ => rfl)) p (by cases p <;> simp)
            (fun _ hno => opt_none_of_not_some hno) (some ts) rest hres
          rcases h_p with ⟨ts0,ts1,hst_p⟩
          rw [hgetW hij_mem p] at hst_p
          have h_pw:=foldl_opt_pass _ _ (fun _ => rfl) pw0 hpw0
            (fun _ hno => opt_none_of_not_some hno)
            (some ts0) ts1 hst_p
          rcases h_pw with ⟨ts2,ts3,hst_pw⟩
          dsimp only at hst_pw; rw [if_neg (by rw [hnoskip]; decide)] at hst_pw
          apply ih (idx + 1) rL
            (LazyIneq.leaf pw0.bIneqs (nodeIdx ij) (qMul (3,4) (vNode ij)) pw0.loTerms (vNode ij) pw0.hiTerm pw0.hiStrict :: curActs)
            ((ij,p) :: piMap)
            ((nodeIdx ij,(nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin,nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi)) :: nodeBounds)
            imax ts2 ts3
          · refine ⟨hrl_rest,(List.pairwise_cons.mp hpw).2,(List.nodup_cons.mp hndup).2,
              fun a ha => hord a (List.mem_cons_of_mem _ ha),
              fun a ha => by
                rcases List.mem_cons.mp ha with rfl | hr
                · exact ⟨fun iq hm => ⟨(hp0.1 iq hm).1,(hp0.1 iq hm).2,hbi0 iq hm⟩,
                    qMul_pos (by decide) hvp.2,hvp.2,hzlt,hp0.2.2.1,
                    fun t ht => ⟨(hp0.2.1 t ht).1,by rw [hij_v]; exact hlo0 t ht⟩,
                    by rw [hij_v,qMul_val (by decide:0 < (3,4).2) hvp.2]; simpa [qVal] using hnd.1,
                    by rw [hij_v]; exact hnd.2.1,by rw [hij_v]; exact hhi0⟩
                · exact hacts a hr,
              fun a ha ha0 hna => by
                by_cases heq:a=ij
                · subst heq; simp only [hpi_cons,hnb_cons,beq_self_eq_true,↓reduceIte]
                  exact ⟨rfl,nMax_pos hbase_p hp0.2.2.2.2.1,nMin_pos hvn_p hp0.2.2.2.2.2.2.2.1,
                    by rw [hij_v]; exact hlo_le,by rw [hij_v]; exact hhi_ge,by rw [hij_v]; exact hlo_gl⟩
                · have hnb:(a == ij)=false:=beq_eq_false_iff_ne.mpr heq
                  have hni:(nodeIdx a == nodeIdx ij)=false:=beq_eq_false_iff_ne.mpr (fun h => heq (nodeIdx_inj ha hij_mem h))
                  simp only [hpi_cons,hnb_cons,hnb,hni,Bool.false_eq_true,↓reduceIte]
                  exact hdone a ha ha0 (fun hm => by rcases List.mem_cons.mp hm with rfl | hr; exact heq rfl; exact hna hr),
              himax⟩
          · exact hst_pw
      | zero =>
        cases hrl0:(ij.1 + ij.2 == 5)
        · have hlt5:ij.1 + ij.2 < 5:=by have:=beq_eq_false_iff_ne.mp hrl0; omega
          have hrl_rest:0=(restOrder.filter fun a => a.1 + a.2 == 5).length:=by
            rw [List.filter_cons,hrl0] at hrl; simpa using hrl
          have hno:=fullOrder_child_not_in_tail ij restOrder ij hpw hndup rfl hlt5
          have h5m:(ij.1 + 1,ij.2) ∈ allNodes:=allNodes_mem_iff (by omega)
          have h7m:(ij.1,ij.2 + 1) ∈ allNodes:=allNodes_mem_iff (by omega)
          have h5d:=hdone _ h5m (by intro h; have hf:=congrArg Prod.fst h; dsimp at hf; omega) (fun hm => by
            rcases List.mem_cons.mp hm with h | h
            · have hf:=congrArg Prod.fst h; dsimp at hf; omega
            · exact hno.1 (List.mem_cons_of_mem _ h))
          have h7d:=hdone _ h7m (by intro h; have hs:=congrArg Prod.snd h; dsimp at hs; omega) (fun hm => by
            rcases List.mem_cons.mp hm with h | h
            · have hs:=congrArg Prod.snd h; dsimp at hs; omega
            · exact hno.2 (List.mem_cons_of_mem _ h))
          have h5v:env (nodeIdx (ij.1 + 1,ij.2))=(s (ij.1 + 1,ij.2)).2:=henv_s _ (by omega) (by omega)
          have h7v:env (nodeIdx (ij.1,ij.2 + 1))=(s (ij.1,ij.2 + 1)).2:=henv_s _ (by omega) (by omega)
          set pPref:=(listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩).p4
          set p5:=getPiMap piMap (ij.1 + 1,ij.2); set p7:=getPiMap piMap (ij.1,ij.2 + 1)
          set idx5:=nodeIdx (ij.1 + 1,ij.2); set idx7:=nodeIdx (ij.1,ij.2 + 1)
          have hch_bd:∀ p:Bool,
              let g5:Nat:=if p == p5 then 4 else 6; let g7:Nat:=if p == p7 then 4 else 6
              let (l5,h5):=evalChildBound nodeBounds idx5 g5; let (l7,h7):=evalChildBound nodeBounds idx7 g7
              0 < l5.2∧0 < h5.2∧0 < l7.2∧0 < h7.2 ∧
              nVal l5 ≤ (if p=(s (ij.1 + 1,ij.2)).1 then (4:ℚ) else 6) * (s (ij.1 + 1,ij.2)).2 ∧
              (if p=(s (ij.1 + 1,ij.2)).1 then (4:ℚ) else 6) * (s (ij.1 + 1,ij.2)).2 ≤ nVal h5 ∧
              nVal l7 ≤ (if p=(s (ij.1,ij.2 + 1)).1 then (4:ℚ) else 6) * (s (ij.1,ij.2 + 1)).2 ∧
              (if p=(s (ij.1,ij.2 + 1)).1 then (4:ℚ) else 6) * (s (ij.1,ij.2 + 1)).2 ≤ nVal h7 ∧
              ((s ij).1=p → GoodLo (s ij).2 (nVal l5)∧GoodLo (s ij).2 (nVal l7)):=by
            intro p; dsimp only [evalChildBound]
            have hg5:((if p == p5 then (4:Nat) else 6:Nat):ℚ)=(if p=(s (ij.1 + 1,ij.2)).1 then (4:ℚ) else 6):=by
              rw [← h5d.1]; cases p <;> cases p5 <;> norm_num
            have hg7:((if p == p7 then (4:Nat) else 6:Nat):ℚ)=(if p=(s (ij.1,ij.2 + 1)).1 then (4:ℚ) else 6):=by
              rw [← h7d.1]; cases p <;> cases p7 <;> norm_num
            have hv5l:nVal ((if p == p5 then 4 else 6) * (getNB nodeBounds idx5).1.1,(getNB nodeBounds idx5).1.2) =
                ((if p == p5 then 4 else 6:Nat):ℚ) * nVal (getNB nodeBounds idx5).1:=by simp only [nVal,Nat.cast_mul]; ring
            have hv5h:nVal ((if p == p5 then 4 else 6) * (getNB nodeBounds idx5).2.1,(getNB nodeBounds idx5).2.2) =
                ((if p == p5 then 4 else 6:Nat):ℚ) * nVal (getNB nodeBounds idx5).2:=by simp only [nVal,Nat.cast_mul]; ring
            have hv7l:nVal ((if p == p7 then 4 else 6) * (getNB nodeBounds idx7).1.1,(getNB nodeBounds idx7).1.2) =
                ((if p == p7 then 4 else 6:Nat):ℚ) * nVal (getNB nodeBounds idx7).1:=by simp only [nVal,Nat.cast_mul]; ring
            have hv7h:nVal ((if p == p7 then 4 else 6) * (getNB nodeBounds idx7).2.1,(getNB nodeBounds idx7).2.2) =
                ((if p == p7 then 4 else 6:Nat):ℚ) * nVal (getNB nodeBounds idx7).2:=by simp only [nVal,Nat.cast_mul]; ring
            refine ⟨h5d.2.1,h5d.2.2.1,h7d.2.1,h7d.2.2.1,?_,?_,?_,?_,fun hsp => ?_⟩
            · rw [hv5l,hg5]; exact mul_le_mul_of_nonneg_left (by rw [← h5v]; exact h5d.2.2.2.1) (by split_ifs <;> norm_num)
            · rw [hv5h,hg5]; exact mul_le_mul_of_nonneg_left (by rw [← h5v]; exact h5d.2.2.2.2.1) (by split_ifs <;> norm_num)
            · rw [hv7l,hg7]; exact mul_le_mul_of_nonneg_left (by rw [← h7v]; exact h7d.2.2.2.1) (by split_ifs <;> norm_num)
            · rw [hv7h,hg7]; exact mul_le_mul_of_nonneg_left (by rw [← h7v]; exact h7d.2.2.2.2.1) (by split_ifs <;> norm_num)
            · have hlr:=(hnd.2.2.2 hlt5).1; rw [hsp] at hlr
              refine ⟨?_,?_⟩
              · change GoodLo (s ij).2 (nVal ((if p == p5 then 4 else 6) * (getNB nodeBounds idx5).1.1,(getNB nodeBounds idx5).1.2))
                rw [hv5l]
                exact goodLo_mul_nat (by cases (p == p5) <;> decide) h5d.2.2.2.2.2
                  (by rw [h5v,hg5]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlr)
              · change GoodLo (s ij).2 (nVal ((if p == p7 then 4 else 6) * (getNB nodeBounds idx7).1.1,(getNB nodeBounds idx7).1.2))
                rw [hv7l]
                exact goodLo_mul_nat (by cases (p == p7) <;> decide) h7d.2.2.2.2.2
                  (by rw [h7v,hg7]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlr)
          have hnode_step:∀ (p:Bool) (extra:List LazyIneq) (pw0:PreWin) (ts0 ts1:List TaggedTree),
              (∀ a ∈ extra,actValid env a) →
              (s ij).1=p →
              pw0 ∈ (windowExprs ij p e info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr) →
              (∀ iq ∈ pw0.bIneqs,evalIneq env iq) →
              (∀ t ∈ pw0.loTerms,evalTerm env t ≤ (s ij).2) →
              (if pw0.hiStrict then (s ij).2 < evalTerm env pw0.hiTerm else (s ij).2 ≤ evalTerm env pw0.hiTerm) →
              (let g5:=if p == p5 then 4 else 6; let g7:=if p == p7 then 4 else 6
               let (l5,h5):=evalChildBound nodeBounds idx5 g5; let (l7,h7):=evalChildBound nodeBounds idx7 g7
               let zLo:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax l5 l7)
               let zHi:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMax) (nMax h5 h7)
               (nLt (1,5 ^ ij.1 * 7 ^ ij.2) zLo || if pw0.hiStrict then nLe pw0.hiHi zLo else nLt pw0.hiHi zLo)=false ∧
               (checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4
                 (mkWinMap e xl xr yl yr info4 info3) (idx + 1) 0 restOrder
                 (LazyIneq.node pw0.bIneqs (nodeIdx ij) (lowerTermsFor ij p p5 p7 pw0.loTerms) (vNode ij) pw0.hiTerm pw0.hiStrict :: extra++curActs)
                 ((ij,p) :: piMap) ((nodeIdx ij,(zLo,nMin zHi (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi))) :: nodeBounds)
                 (imax++[(ij,lowerTermsFor ij p p5 p7 pw0.loTerms)]) ts0=some ts1 → False)):=by
            intro p extra pw0 ts0 ts1 hex hsp hpw0 hbi0 hlo0 hhi0
            dsimp only
            have hws:=hws_all hij_mem p; have hp0:=hws.1 pw0 hpw0; have hcb:=hch_bd p
            dsimp only at hcb
            have hlr:=(hnd.2.2.2 hlt5).1; rw [hsp] at hlr
            have h5lp:0 < (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).1.2:=hcb.1
            have h5hp:0 < (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).2.2:=hcb.2.1
            have h7lp:0 < (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).1.2:=hcb.2.2.1
            have h7hp:0 < (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).2.2:=hcb.2.2.2.1
            have hlo_p:=nMax_pos (nMax_pos hbase_p hp0.2.2.2.2.1) (nMax_pos h5lp h7lp)
            have hhi_p:=nMax_pos (nMax_pos hbase_p hp0.2.2.2.2.2.1) (nMax_pos h5hp h7hp)
            have hne_lo:=windowExprs_loTerms_ne ij p e info4 info3 xl xr yl yr pw0 hpw0
            have hlo_gl:GoodLo (s ij).2 (nVal (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin)
                (nMax (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).1))):=by
              rw [nMax_val (nMax_pos hbase_p hp0.2.2.2.2.1) (nMax_pos h5lp h7lp),
                nMax_val hbase_p hp0.2.2.2.2.1,nMax_val h5lp h7lp]
              exact goodLo_max (goodLo_max (goodLo_baseVn ij _) (Or.inl ((hp0.2.2.2.2.2.2.2.2.2.1 (s ij).2 hlo0).2 hne_lo)))
                (goodLo_max (hcb.2.2.2.2.2.2.2.2 hsp).1 (hcb.2.2.2.2.2.2.2.2 hsp).2)
            have hlo_le:nVal (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin)
                (nMax (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).1)) ≤ (s ij).2:=by
              rw [nMax_val (nMax_pos hbase_p hp0.2.2.2.2.1) (nMax_pos h5lp h7lp),
                nMax_val hbase_p hp0.2.2.2.2.1,nMax_val h5lp h7lp,hbase_v]
              exact max_le (max_le hnd.1 (hp0.2.2.2.2.2.2.2.2.2.1 (s ij).2 hlo0).1)
                (max_le (le_trans hcb.2.2.2.2.1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlr)))
                        (le_trans hcb.2.2.2.2.2.2.1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlr))))
            have hhi_ge:(s ij).2 ≤ nVal (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMax)
                (nMax (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).2 (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).2)):=by
              rw [nMax_val (nMax_pos hbase_p hp0.2.2.2.2.2.1) (nMax_pos h5hp h7hp),
                nMax_val hbase_p hp0.2.2.2.2.2.1,nMax_val h5hp h7hp,hbase_v]
              set u:=max (max (3 / 4 * qVal (vNode ij)) (nVal pw0.loMax))
                (max (nVal (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).2)
                     (nVal (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).2))
              by_contra hlt; have hlt':=lt_of_not_ge hlt
              have hlb_u:lbP (qVal (vNode ij)) p (s (ij.1 + 1,ij.2)) (s (ij.1,ij.2 + 1)) ≤ u:=by
                simp only [lbP]; exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
                  (max_le (le_trans hcb.2.2.2.2.2.1 (le_trans (le_max_left _ _) (le_max_right _ _)))
                          (le_trans hcb.2.2.2.2.2.2.2.1 (le_trans (le_max_right _ _) (le_max_right _ _))))
              have hhi_u:if pw0.hiStrict then u < evalTerm env pw0.hiTerm else u ≤ evalTerm env pw0.hiTerm:=by
                cases hs:pw0.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hhi0 ⊢ <;> linarith
              have hsc_u:=(hp0.2.2.2.2.2.2.2.2.2.2.2.2.2 hbi0 u (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hlt'.le hnd.2.1)).mpr
                ⟨fun t ht => le_trans (hp0.2.2.2.2.2.2.2.2.1 t ht) (le_trans (le_max_right _ _) (le_max_left _ _)),hhi_u⟩
              have hmin_r:=(hnd.2.2.2 hlt5).2.1; rw [hsp] at hmin_r
              exact absurd (hmin_r u hlb_u hsc_u) (not_le_of_gt hlt')
            have hhiB_ge:(s ij).2 ≤ nVal (nMin
                (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMax)
                  (nMax (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).2 (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).2))
                (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi)):=by
              have hvh:=nMin_pos hvn_p hp0.2.2.2.2.2.2.2.1
              rw [nMin_val hhi_p hvh,nMin_val hvn_p hp0.2.2.2.2.2.2.2.1,hvn_v]
              have h1:=hp0.2.2.2.2.2.2.2.2.2.2.2.2.1
              exact le_min hhi_ge (le_min hnd.2.1 (by cases hs:pw0.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hhi0 <;> linarith))
            have hltv:=lt_vn_of_goodLo hlo_le (by rw [hvn_v]; exact hnd.2.1) hlo_gl
            have hno1:nLt (1,5 ^ ij.1 * 7 ^ ij.2) (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin)
                (nMax (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).1))=false :=
              Bool.eq_false_iff.mpr fun h => by have:=(nLt_iff hvn_p hlo_p).mp h; linarith [hvn_v,hnd.2.1,hlo_le]
            have hno2:(if pw0.hiStrict then nLe pw0.hiHi (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin)
                (nMax (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).1))
              else nLt pw0.hiHi (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin)
                (nMax (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).1)))=false:=by
              have h1:=hp0.2.2.2.2.2.2.2.2.2.2.2.2.1
              cases hs:pw0.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hhi0 ⊢
              · exact Bool.eq_false_iff.mpr fun h => by have:=(nLt_iff hp0.2.2.2.2.2.2.2.1 hlo_p).mp h; linarith
              · exact Bool.eq_false_iff.mpr fun h => by have:=(nLe_iff hp0.2.2.2.2.2.2.2.1 hlo_p).mp h; linarith
            refine ⟨by rw [hno1,hno2]; rfl,fun hnext => ?_⟩
            have hltv_props:=lowerTermsFor_valid (env:=env) (ij:=ij) (p:=p) (p5:=p5) (p7:=p7)
              hlt5 h5v h7v (fun t ht => (hp0.2.1 t ht).1)
            have hts_ok:∀ t ∈ lowerTermsFor ij p p5 p7 pw0.loTerms,termValid23 t∧evalTerm env t ≤ env (nodeIdx ij) :=
              fun t ht => ⟨hltv_props.1 t ht,hltv_props.2 (fun u hu => by rw [hij_v]; exact hlo0 u hu)
                (by rw [hij_v]; simpa only [lbP,← h5d.1,← h7d.1] using hlr) t ht⟩
            apply ih (idx + 1) 0
              (LazyIneq.node pw0.bIneqs (nodeIdx ij) (lowerTermsFor ij p p5 p7 pw0.loTerms) (vNode ij) pw0.hiTerm pw0.hiStrict :: extra++curActs)
              ((ij,p) :: piMap)
              ((nodeIdx ij,(nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin)
                (nMax (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).1),
                nMin (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMax)
                  (nMax (evalChildBound nodeBounds idx5 (if p == p5 then 4 else 6)).2 (evalChildBound nodeBounds idx7 (if p == p7 then 4 else 6)).2))
                  (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi))) :: nodeBounds)
              (imax++[(ij,lowerTermsFor ij p p5 p7 pw0.loTerms)]) ts0 ts1
            · refine ⟨hrl_rest,(List.pairwise_cons.mp hpw).2,(List.nodup_cons.mp hndup).2,
                fun a ha => hord a (List.mem_cons_of_mem _ ha),
                fun a ha => by
                  rcases List.mem_cons.mp ha with rfl | hr
                  · exact ⟨fun iq hm => ⟨(hp0.1 iq hm).1,(hp0.1 iq hm).2,hbi0 iq hm⟩,hvp.2,hzlt,hp0.2.2.1,
                      hts_ok,by rw [hij_v]; exact hnd.2.1,by rw [hij_v]; exact hhi0⟩
                  · rcases List.mem_append.mp hr with he' | hc'
                    · exact hex a he'
                    · exact hacts a hc',
                fun a ha ha0 hna => by
                  by_cases heq:a=ij
                  · subst heq; simp only [hpi_cons,hnb_cons,beq_self_eq_true,↓reduceIte]
                    exact ⟨hsp.symm,hlo_p,nMin_pos hhi_p (nMin_pos hvn_p hp0.2.2.2.2.2.2.2.1),
                      by rw [hij_v]; exact hlo_le,by rw [hij_v]; exact hhiB_ge,by rw [hij_v]; exact hlo_gl⟩
                  · have hnb:(a == ij)=false:=beq_eq_false_iff_ne.mpr heq
                    have hni:(nodeIdx a == nodeIdx ij)=false:=beq_eq_false_iff_ne.mpr (fun h => heq (nodeIdx_inj ha hij_mem h))
                    simp only [hpi_cons,hnb_cons,hnb,hni,Bool.false_eq_true,↓reduceIte]
                    exact hdone a ha ha0 (fun hm => by
                      rcases List.mem_cons.mp hm with rfl | hr
                      · exact heq rfl
                      · exact hna hr),
                fun q hq => by
                  rcases List.mem_append.mp hq with h1 | h2
                  · exact himax q h1
                  · simp only [List.mem_singleton] at h2; subst h2
                    rcases lowerTermsFor_max_ex (env:=env) (ij:=ij) (p:=p) (p5:=p5) (p7:=p7) (loTerms:=pw0.loTerms) h5v h7v with ⟨tm,htmm,htmeq⟩
                    have hle_tm:env (nodeIdx ij) ≤ evalTerm env tm:=by
                      rw [hij_v,htmeq]
                      set m:=max (max (3 / 4 * qVal (vNode ij)) (max ((if p=p5 then (4:ℚ) else 6) * (s (ij.1 + 1,ij.2)).2) ((if p=p7 then (4:ℚ) else 6) * (s (ij.1,ij.2 + 1)).2)))
                        (pw0.loTerms.foldl (fun a t => max a (evalTerm env t)) 0)
                      by_contra hlt; have hlt':=lt_of_not_ge hlt
                      have hlb_m:lbP (qVal (vNode ij)) p (s (ij.1 + 1,ij.2)) (s (ij.1,ij.2 + 1)) ≤ m:=by
                        simpa only [lbP,← h5d.1,← h7d.1] using le_max_left _ _
                      have hfold_ge:∀ (ls:List Term) (init:ℚ),init ≤ ls.foldl (fun a t => max a (evalTerm env t)) init∧∀ t ∈ ls,evalTerm env t ≤ ls.foldl (fun a t => max a (evalTerm env t)) init:=by
                        intro ls; induction ls with
                        | nil => intro init; exact ⟨le_rfl,fun _ h => by simp at h⟩
                        | cons u us ihu =>
                          intro init
                          have hr:=ihu (max init (evalTerm env u))
                          refine ⟨le_trans (le_max_left _ _) hr.1,fun t ht => ?_⟩
                          rcases List.mem_cons.mp ht with rfl | hts
                          · exact le_trans (le_max_right _ _) hr.1
                          · exact hr.2 t hts
                      have hlo_m:∀ t ∈ pw0.loTerms,evalTerm env t ≤ m :=
                        fun t ht => le_trans ((hfold_ge pw0.loTerms 0).2 t ht) (le_max_right _ _)
                      have hhi_m:if pw0.hiStrict then m < evalTerm env pw0.hiTerm else m ≤ evalTerm env pw0.hiTerm:=by
                        cases hs:pw0.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hhi0 ⊢ <;> linarith
                      have hsc_m:=(hp0.2.2.2.2.2.2.2.2.2.2.2.2.2 hbi0 m (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hlt'.le hnd.2.1)).mpr ⟨hlo_m,hhi_m⟩
                      have hmin_r:=(hnd.2.2.2 hlt5).2.1; rw [hsp] at hmin_r
                      exact absurd (hmin_r m hlb_m hsc_m) (not_le_of_gt hlt')
                    exact ⟨hij_mem,tm,htmm,(hts_ok tm htmm).1,hle_tm⟩⟩
            · exact hnext
          set winsPref:=listGetD (mkWinMap e xl xr yl yr info4 info3) (2 * (nodeIdx ij - 2) + if pPref then 1 else 0) []
          set winsAlt:=listGetD (mkWinMap e xl xr yl yr info4 info3) (2 * (nodeIdx ij - 2) + if !pPref then 1 else 0) []
          set prefF:Option (List TaggedTree)×Bool → PreWin → Option (List TaggedTree)×Bool :=
            fun (st,cf) pw =>
              match st with
              | none => (none,cf)
              | some curTs =>
                let g5:Nat:=if pPref == p5 then 4 else 6; let g7:Nat:=if pPref == p7 then 4 else 6
                let (l5,h5):=evalChildBound nodeBounds idx5 g5; let (l7,h7):=evalChildBound nodeBounds idx7 g7
                let zLo:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin) (nMax l5 l7)
                let zHi:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMax) (nMax h5 h7)
                if nLt (1,5 ^ ij.1 * 7 ^ ij.2) zLo || (if pw.hiStrict then nLe pw.hiHi zLo else nLt pw.hiHi zLo) then (some curTs,true)
                else
                  let cf':=cf || nLt (1,5 ^ ij.1 * 7 ^ ij.2) zHi || (if pw.hiStrict then nLe pw.hiLo zHi else nLt pw.hiLo zHi)
                  let terms:=lowerTermsFor ij pPref p5 p7 pw.loTerms
                  let act:=LazyIneq.node pw.bIneqs (nodeIdx ij) terms (vNode ij) pw.hiTerm pw.hiStrict
                  (checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4
                    (mkWinMap e xl xr yl yr info4 info3) (idx + 1) 0 restOrder (act :: curActs)
                    ((ij,pPref) :: piMap) ((nodeIdx ij,(zLo,nMin zHi (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw.hiHi))) :: nodeBounds)
                    (imax++[(ij,terms)]) curTs,cf')
          have hpref_none:∀ b a,(prefF (none,b) a).1=none:=fun _ _ => rfl
          have hpref_mono:∀ o a,(prefF (o,true) a).2=true:=fun o a => by
            cases o
            · simp only [prefF]
            · simp only [prefF]; split_ifs <;> simp
          set prefRes:=winsPref.foldl prefF (some ts,winsPref.isEmpty)
          have halt_none:∀ (st:Option (List TaggedTree)) (extraF:List LazyIneq) (l:List PreWin),
              st=none → l.foldl (fun st3 pw2 =>
                match st3 with
                | none => none
                | some curTs =>
                  let g5a:Nat:=if (!pPref) == p5 then 4 else 6; let g7a:Nat:=if (!pPref) == p7 then 4 else 6
                  let (l5a,h5a):=evalChildBound nodeBounds idx5 g5a; let (l7a,h7a):=evalChildBound nodeBounds idx7 g7a
                  let z2Lo:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw2.loMin) (nMax l5a l7a)
                  let z2Hi:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw2.loMax) (nMax h5a h7a)
                  if nLt (1,5 ^ ij.1 * 7 ^ ij.2) z2Lo || (if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) then some curTs
                  else
                    let terms2:=lowerTermsFor ij (!pPref) p5 p7 pw2.loTerms
                    let act:=LazyIneq.node pw2.bIneqs (nodeIdx ij) terms2 (vNode ij) pw2.hiTerm pw2.hiStrict
                    checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4
                      (mkWinMap e xl xr yl yr info4 info3) (idx + 1) 0 restOrder
                      (act :: extraF++curActs) ((ij,!pPref) :: piMap)
                      ((nodeIdx ij,(z2Lo,nMin z2Hi (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw2.hiHi))) :: nodeBounds)
                      (imax++[(ij,terms2)]) curTs) st=none:=by
            intro st extraF l hst; subst hst; exact foldl_opt_none l _ (fun _ => rfl)
          have hst1_none:∀ (st:Option (List TaggedTree)),
              st=none →
              winsPref.foldl (fun st pw =>
                let g5:=if pPref == p5 then 4 else 6; let g7:=if pPref == p7 then 4 else 6
                let h5:=(evalChildBound nodeBounds idx5 g5).2; let h7:=(evalChildBound nodeBounds idx7 g7).2
                let terms:=lowerTermsFor ij pPref p5 p7 pw.loTerms
                let getTHi (t:Term):NRat :=
                  match t.1 with
                  | [] => (3,4 * (5 ^ ij.1 * 7 ^ ij.2))
                  | [(k,_)] => if k == 0 || k == 1 then (evalTermBoundsN t (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)).2
                    else if k == idx5 then h5 else h7
                  | _ => (0,1)
                let failOpts:=terms.foldl (fun facc t =>
                  let tHi:=getTHi t
                  let f1:=if nLt (1,5 ^ ij.1 * 7 ^ ij.2) tHi then facc++[[failIneqFirst t (vNode ij)]] else facc
                  if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then f1++[[failIneqSecond t pw.hiTerm pw.hiStrict]] else f1) []
                failOpts.foldl (fun st2 fIneqs =>
                  winsAlt.foldl (fun st3 pw2 =>
                    match st3 with
                    | none => none
                    | some curTs =>
                      let g5a:=if (!pPref) == p5 then 4 else 6; let g7a:=if (!pPref) == p7 then 4 else 6
                      let (l5a,h5a):=evalChildBound nodeBounds idx5 g5a; let (l7a,h7a):=evalChildBound nodeBounds idx7 g7a
                      let z2Lo:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw2.loMin) (nMax l5a l7a)
                      let z2Hi:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw2.loMax) (nMax h5a h7a)
                      if nLt (1,5 ^ ij.1 * 7 ^ ij.2) z2Lo || (if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo) then some curTs
                      else
                        let terms2:=lowerTermsFor ij (!pPref) p5 p7 pw2.loTerms
                        let act:=LazyIneq.node pw2.bIneqs (nodeIdx ij) terms2 (vNode ij) pw2.hiTerm pw2.hiStrict
                        checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4
                          (mkWinMap e xl xr yl yr info4 info3) (idx + 1) 0 restOrder
                          (act :: LazyIneq.raw fIneqs :: LazyIneq.raw pw.bIneqs :: curActs) ((ij,!pPref) :: piMap)
                          ((nodeIdx ij,(z2Lo,nMin z2Hi (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw2.hiHi))) :: nodeBounds)
                          (imax++[(ij,terms2)]) curTs) st2) st) st=none:=by
            intro st hst; subst hst
            apply foldl_opt_none; intro pw
            apply foldl_opt_none; intro fIneqs
            exact foldl_opt_none _ _ (fun _ => rfl)
          have hpref_ne:∃ r0,prefRes.1=some r0:=by
            cases h1:prefRes.1 with
            | some r0 => exact ⟨r0,rfl⟩
            | none =>
              exfalso
              change (if !prefRes.2 then prefRes.1 else _)=some rest at hres
              rw [h1] at hres
              cases h2:prefRes.2 with
              | false => simp [h2] at hres
              | true =>
                simp only [h2,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hres
                cases hne:winsPref.isEmpty with
                | false =>
                  have hne':(listGetD (mkWinMap e xl xr yl yr info4 info3) (2 * (nodeIdx ij - 2) + if pPref then 1 else 0) []).isEmpty=false:=hne
                  simp only [hne',Bool.not_false,↓reduceIte] at hres; rw [hst1_none none rfl] at hres; cases hres
                | true =>
                  have hne':(listGetD (mkWinMap e xl xr yl yr info4 info3) (2 * (nodeIdx ij - 2) + if pPref then 1 else 0) []).isEmpty=true:=hne
                  simp only [hne',Bool.not_true,Bool.false_eq_true,↓reduceIte] at hres; rw [hst1_none none rfl] at hres; rw [foldl_opt_none _ _ (fun _ => rfl)] at hres; cases hres
          rcases hpref_ne with ⟨r0,hr0⟩
          have hpref_eq:prefRes=(some r0,prefRes.2):=Prod.ext hr0 rfl
          by_cases hsp_pref:(s ij).1=pPref
          · have hws:=hws_all hij_mem pPref
            rcases hws.2.2 (s ij).2 hnd.1 hnd.2.1 (by rw [← hsp_pref]; exact hnd.2.2.1) with ⟨pw0,hpw0,hbi0,hlo0,hhi0⟩
            have hpw0':pw0 ∈ winsPref:=by dsimp only [winsPref]; rw [hgetW hij_mem pPref]; exact hpw0
            have hstep:=hnode_step pPref [] pw0
            have hpass:=foldl_opt_fst_pass winsPref prefF hpref_none pw0 hpw0'
              (fun s' b hno => by
                by_cases hsk:(nLt (1,5 ^ ij.1 * 7 ^ ij.2) (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).1)) || (if pw0.hiStrict then nLe pw0.hiHi (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).1)) else nLt pw0.hiHi (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).1))))=true
                · exfalso; exact hno s' true (by dsimp only [prefF]; rw [if_pos hsk])
                · dsimp only [prefF]; rw [if_neg hsk]
                  cases hgo:checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4
                      (mkWinMap e xl xr yl yr info4 info3) (idx + 1) 0 restOrder
                      (LazyIneq.node pw0.bIneqs (nodeIdx ij) (lowerTermsFor ij pPref p5 p7 pw0.loTerms) (vNode ij) pw0.hiTerm pw0.hiStrict :: curActs)
                      ((ij,pPref) :: piMap)
                      ((nodeIdx ij,(nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).1),
                        nMin (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMax) (nMax (evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).2 (evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).2))
                          (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi))) :: nodeBounds)
                      (imax++[(ij,lowerTermsFor ij pPref p5 p7 pw0.loTerms)]) s' with
                  | none => rfl
                  | some t' => exfalso; exact hno t' _ (by dsimp only [prefF]; rw [if_neg hsk,hgo]))
              (some ts,winsPref.isEmpty) r0 prefRes.2 hpref_eq
            rcases hpass with ⟨ts0,b0,ts1,b1,hst⟩
            have hns:=(hstep ts0 ts1 (fun _ h => by simp at h) hsp_pref hpw0 hbi0 hlo0 hhi0)
            dsimp only [prefF] at hst
            have hns1:(nLt (1,5 ^ ij.1 * 7 ^ ij.2) (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).1)) || (if pw0.hiStrict then nLe pw0.hiHi (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).1)) else nLt pw0.hiHi (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).1))))=false:=hns.1
            rw [if_neg (by rw [hns1]; decide)] at hst
            exact hns.2 (by have h:=congrArg Prod.fst hst; dsimp only [evalChildBound,getNB] at h hns ⊢; simpa only [List.singleton_append] using h)
          · have hws_pref:=hws_all hij_mem pPref
            rcases hws_pref.2.1 with ⟨pw0,hpw0,hbi0⟩
            have hp0:=hws_pref.1 pw0 hpw0
            have hpw0':pw0 ∈ winsPref:=by dsimp only [winsPref]; rw [hgetW hij_mem pPref]; exact hpw0
            have hne_wp:winsPref.isEmpty=false:=by cases hew:winsPref with | nil => rw [hew] at hpw0'; simp at hpw0' | cons _ _ => rfl
            have hcb:=hch_bd pPref
            have hfo:=eval_failOpts_ok (ij:=ij) (p:=pPref) (p5:=p5) (p7:=p7)
              (h5:=(evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).2)
              (h7:=(evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).2)
              (pw:=pw0) hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi hlt5
              hcb.2.1 hcb.2.2.2.1
              (by rw [h5v,h5d.1]; dsimp only [evalChildBound,getNB]; simpa only [← h5d.1] using hcb.2.2.2.2.2.1) (by rw [h7v,h7d.1]; dsimp only [evalChildBound,getNB]; simpa only [← h7d.1] using hcb.2.2.2.2.2.2.2.1)
              hp0.2.1 hp0.2.2.2.2.2.2.2.2.1 hp0.2.2.1 hp0.2.2.2.2.2.2.1
              hp0.2.2.2.2.2.2.2.2.2.2.2.2.1
              (fun w hw1 hw2 ⟨hlo_w,hhi_w⟩ => by
                have hlb:lbP (qVal (vNode ij)) pPref (s (ij.1 + 1,ij.2)) (s (ij.1,ij.2 + 1)) ≤ w:=by
                  simp only [lbP]; rw [h5v,h7v,h5d.1,h7d.1] at hw1; exact hw1
                have hsc:=(hp0.2.2.2.2.2.2.2.2.2.2.2.2.2 hbi0 w (le_trans (le_max_left _ _) hw1) hw2).mpr ⟨hlo_w,hhi_w⟩
                exact (hnd.2.2.2 hlt5).2.2 hsp_pref w hlb hw2 hsc)
              hp0.2.2.2.2.2.1
            have hcf_true:prefRes.2=true:=by
              cases hcf:prefRes.2 with
              | true => rfl
              | false =>
                exfalso
                exact foldl_opt_fst_cf winsPref prefF hpref_none hpref_mono pw0 hpw0'
                  (fun s' => by
                    by_cases hsk:(nLt (1,5 ^ ij.1 * 7 ^ ij.2) (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).1)) || (if pw0.hiStrict then nLe pw0.hiHi (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).1)) else nLt pw0.hiHi (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (evalChildBound nodeBounds idx5 (if pPref == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if pPref == p7 then 4 else 6)).1))))=true
                    · dsimp only [prefF]; rw [if_pos hsk]
                    · dsimp only [prefF]; rw [if_neg hsk,Bool.or_assoc,Bool.false_or]; exact hfo.1)
                  (some ts,winsPref.isEmpty) r0 (by exact Prod.ext hr0 hcf)
            change (if !prefRes.2 then prefRes.1 else _)=some rest at hres
            rw [hcf_true,hr0] at hres
            have hne_wp':(listGetD (mkWinMap e xl xr yl yr info4 info3) (2 * (nodeIdx ij - 2) + if pPref then 1 else 0) []).isEmpty=false:=hne_wp
            simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,hne_wp',Bool.not_false] at hres
            rcases hfo.2 with ⟨fi,hfim,hfiok⟩
            have hws_alt:=hws_all hij_mem (!pPref)
            have hsp_alt:(s ij).1 = !pPref:=by
              cases h1:(s ij).1 <;> cases h2:pPref
              · exact absurd (h1.trans h2.symm) hsp_pref
              · rfl
              · rfl
              · exact absurd (h1.trans h2.symm) hsp_pref
            rcases hws_alt.2.2 (s ij).2 hnd.1 hnd.2.1 (by rw [← hsp_alt]; exact hnd.2.2.1) with ⟨pw2,hpw2,hbi2,hlo2,hhi2⟩
            have hpw2':pw2 ∈ winsAlt:=by dsimp only [winsAlt]; rw [hgetW hij_mem (!pPref)]; exact hpw2
            have hp_w:=(by
              apply foldl_opt_pass _ _ _ pw0 hpw0' _ (some r0) rest hres
              · intro _; exact foldl_opt_none _ _ (fun _ => foldl_opt_none _ _ (fun _ => rfl))
              · intro _ hno; exact opt_none_of_not_some hno)
            rcases hp_w with ⟨ts0,ts1,hst_w⟩
            have hp_f:=(by
              apply foldl_opt_pass _ _ _ fi hfim _ (some ts0) ts1 hst_w
              · intro _; exact foldl_opt_none _ _ (fun _ => rfl)
              · intro _ hno; exact opt_none_of_not_some hno)
            rcases hp_f with ⟨ts2,ts3,hst_f⟩
            have hp_a:=foldl_opt_pass winsAlt _ (fun _ => rfl) pw2 hpw2'
              (fun _ hno => opt_none_of_not_some hno) (some ts2) ts3 hst_f
            rcases hp_a with ⟨ts4,ts5,hst_a⟩
            have hex:∀ a ∈ [LazyIneq.raw fi,LazyIneq.raw pw0.bIneqs],actValid env a:=fun a ha => by
              simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
              rcases ha with rfl | rfl
              · exact hfiok
              · exact fun iq hm => ⟨(hp0.1 iq hm).1,(hp0.1 iq hm).2,hbi0 iq hm⟩
            have hns:=hnode_step (!pPref) [LazyIneq.raw fi,LazyIneq.raw pw0.bIneqs] pw2 ts4 ts5 hex hsp_alt hpw2 hbi2 hlo2 hhi2
            dsimp only at hst_a
            have hns1:(nLt (1,5 ^ ij.1 * 7 ^ ij.2) (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw2.loMin) (nMax (evalChildBound nodeBounds idx5 (if (!pPref) == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if (!pPref) == p7 then 4 else 6)).1)) || (if pw2.hiStrict then nLe pw2.hiHi (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw2.loMin) (nMax (evalChildBound nodeBounds idx5 (if (!pPref) == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if (!pPref) == p7 then 4 else 6)).1)) else nLt pw2.hiHi (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw2.loMin) (nMax (evalChildBound nodeBounds idx5 (if (!pPref) == p5 then 4 else 6)).1 (evalChildBound nodeBounds idx7 (if (!pPref) == p7 then 4 else 6)).1))))=false:=hns.1
            rw [if_neg (by rw [hns1]; decide)] at hst_a
            exact hns.2 (by dsimp only [evalChildBound,getNB] at hst_a hns ⊢; exact hst_a)
        · have:ij ∈ (ij :: restOrder).filter fun a => a.1 + a.2 == 5:=by simp [hrl0]
          rw [List.filter_cons,hrl0] at hrl; simp at hrl
lemma initBranch_sat {e:Bool} {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3}
    {s:Nat×Nat → Bool×ℚ} {env:Nat → ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < env 0) (hx_hi:env 0 ≤ qVal xr) (hy_lo:qVal yl < env 1) (hy_hi:env 1 ≤ qVal yr) :
    SatBranch s env fullOrder 6
      [LazyIneq.raw [⟨[(0,(-1,1))],qNeg xl,true⟩,⟨[(0,(1,1))],xr,false⟩,
                     ⟨[(1,(-1,1))],qNeg yl,true⟩,⟨[(1,(1,1))],yr,false⟩]] [] [] []:=by
  refine ⟨by decide +kernel,fullOrder_sorted,fullOrder_nodup,?_,?_,?_,fun _ h => by simp at h⟩
  · intro ij hij; have h:=List.all_eq_true.mp fullOrder_sum_range ij hij
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h; exact h
  · intro a ha; simp only [List.mem_singleton] at ha; subst ha
    intro iq hm; simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨⟨qNeg_pos hxl_p.2,fun p hp => by simp at hp; subst hp; decide⟩,
        fun p hp => by simp at hp; subst hp; omega,
        by simp only [evalIneq,↓reduceIte,List.foldl_cons,List.foldl_nil,zero_add,qNeg_val]; rw [show qVal (-1,1) = -1 by simp [qVal]]; linarith⟩
    · exact ⟨⟨hxr_p.2,fun p hp => by simp at hp; subst hp; decide⟩,
        fun p hp => by simp at hp; subst hp; omega,
        by simp only [evalIneq,Bool.false_eq_true,↓reduceIte,List.foldl_cons,List.foldl_nil,zero_add]; rw [show qVal (1,1)=1 by simp [qVal]]; linarith⟩
    · exact ⟨⟨qNeg_pos hyl_p.2,fun p hp => by simp at hp; subst hp; decide⟩,
        fun p hp => by simp at hp; subst hp; omega,
        by simp only [evalIneq,↓reduceIte,List.foldl_cons,List.foldl_nil,zero_add,qNeg_val]; rw [show qVal (-1,1) = -1 by simp [qVal]]; linarith⟩
    · exact ⟨⟨hyr_p.2,fun p hp => by simp at hp; subst hp; decide⟩,
        fun p hp => by simp at hp; subst hp; omega,
        by simp only [evalIneq,Bool.false_eq_true,↓reduceIte,List.foldl_cons,List.foldl_nil,zero_add]; rw [show qVal (1,1)=1 by simp [qVal]]; linarith⟩
  · intro ij hij h0 hno; exact absurd (fullOrder_complete ij hij h0) hno
lemma solP_build_env {e:Bool} {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3} {x y:ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr) (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (hsol:solP e x y) :
    ∃ (s:Nat×Nat → Bool×ℚ) (env:Nat → ℚ),
      env 0=x∧env 1=y∧(∀ k < 23,0 ≤ env k) ∧
      (∀ ij,1 ≤ ij.1 + ij.2 → ij.1 + ij.2 ≤ 5 → env (nodeIdx ij)=(s ij).2) ∧
      (∀ i j,1 ≤ i + j → i + j ≤ 5 →
        let v:=qVal (vNode (i,j)); let epsNu:=if i == 0 then e else true
        let i4:=listGetD info4 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
        let i3:=listGetD info3 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
        let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if epsNu && i4.q4 && i3.q3 then 1 else 0)
        3 / 4 * v ≤ (s (i,j)).2∧(s (i,j)).2 ≤ v∧scP (env 0) (env 1) (s (i,j)).1 d (s (i,j)).2 ∧
        (i + j < 5 → let a:=s (i + 1,j); let b:=s (i,j + 1); let r:=s (i,j)
          lbP v r.1 a b ≤ r.2∧(∀ w,lbP v r.1 a b ≤ w → scP (env 0) (env 1) r.1 d w → r.2 ≤ w) ∧
          (r.1≠i4.p4 → ∀ w,lbP v i4.p4 a b ≤ w → w ≤ v → ¬ scP (env 0) (env 1) i4.p4 d w))) ∧
      (let i4:=listGetD info4 0 ⟨0,false,0,false⟩; let i3:=listGetD info3 0 ⟨0,false,0,false⟩
        let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if e && i4.q4 && i3.q3 then 1 else 0)
        ∀ q w,lbP 1 q (s (1,0)) (s (0,1)) ≤ w → w ≤ 1 → ¬ scP (env 0) (env 1) q d w):=by
  rcases solP_to_cell_hyps hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi hchk4 hchk3 hsol with ⟨s,hnodes,hroot⟩
  let env:Nat → ℚ:=fun k =>
    if k == 0 then x else if k == 1 then y else if k == 2 then 0
    else match allNodes.find? (fun ij => nodeIdx ij == k) with
      | some ij => (s ij).2 | none => 0
  have he0:env 0=x:=rfl
  have he1:env 1=y:=rfl
  have hes:∀ ij,1 ≤ ij.1 + ij.2 → ij.1 + ij.2 ≤ 5 → env (nodeIdx ij)=(s ij).2:=by
    intro ij h1 h5
    have hge:3 ≤ nodeIdx ij:=by
      have hm0:=allNodes_mem_iff h5
      have h2:(allNodes.all fun a => decide (a.1 + a.2=0 || 3 ≤ nodeIdx a))=true:=by decide +kernel
      have h3:=List.all_eq_true.mp h2 ij hm0
      simp only [Bool.or_eq_true,decide_eq_true_eq] at h3
      rcases h3 with h3 | h3
      · omega
      · exact h3
    have h0f:(nodeIdx ij == 0)=false:=beq_eq_false_iff_ne.mpr (by omega)
    have h1f:(nodeIdx ij == 1)=false:=beq_eq_false_iff_ne.mpr (by omega)
    have h2f:(nodeIdx ij == 2)=false:=beq_eq_false_iff_ne.mpr (by omega)
    have hm:ij ∈ allNodes:=allNodes_mem_iff h5
    dsimp only [env]; rw [h0f,h1f,h2f]; simp only [Bool.false_eq_true,↓reduceIte]
    cases hf:allNodes.find? (fun a => nodeIdx a == nodeIdx ij) with
    | none =>
      have:=List.find?_eq_none.mp hf ij hm; simp at this
    | some a =>
      have ha_m:=List.mem_of_find?_eq_some hf
      have ha_eq:nodeIdx a=nodeIdx ij:=beq_iff_eq.mp (List.find?_some (p:=fun x => nodeIdx x == nodeIdx ij) hf)
      rw [nodeIdx_inj ha_m hm ha_eq]
  have hnn:∀ k < 23,0 ≤ env k:=by
    intro k hk; by_cases h0:k=0
    · subst h0; rw [he0]; exact le_of_lt (lt_trans (div_pos (by exact_mod_cast hxl_p.1) (by exact_mod_cast hxl_p.2)) hx_lo)
    · by_cases h1:k=1
      · subst h1; rw [he1]; exact le_of_lt (lt_trans (div_pos (by exact_mod_cast hyl_p.1) (by exact_mod_cast hyl_p.2)) hy_lo)
      · by_cases h2:k=2
        · subst h2; rfl
        · dsimp only [env]; rw [beq_eq_false_iff_ne.mpr h0,beq_eq_false_iff_ne.mpr h1,beq_eq_false_iff_ne.mpr h2]; simp only [Bool.false_eq_true,↓reduceIte]
          cases hf:allNodes.find? (fun a => nodeIdx a == k) with
          | none => exact le_rfl
          | some a =>
            have ha_m:=List.mem_of_find?_eq_some hf
            have hsum:a.1 + a.2 ≤ 5:=of_decide_eq_true (List.all_eq_true.mp (by decide +kernel:(allNodes.all fun q => decide (q.1 + q.2 ≤ 5))=true) a ha_m)
            by_cases ha0:a=(0,0)
            · subst ha0
              have hk2:(2:Nat)=k:=beq_iff_eq.mp (List.find?_some (p:=fun x => nodeIdx x == k) hf)
              exact absurd hk2.symm h2
            · have hge1:1 ≤ a.1 + a.2:=by
                rcases a with ⟨ai,aj⟩
                by_cases h1:ai=0
                · by_cases h2:aj=0
                  · exact absurd (by simp [h1,h2]) ha0
                  · omega
                · omega
              have hvp:=vNode_pos a
              have:0 < qVal (vNode a):=div_pos (by exact_mod_cast hvp.1) (by exact_mod_cast hvp.2)
              linarith [(hnodes a.1 a.2 hge1 hsum).1]
  exact ⟨s,env,he0,he1,hnn,hes,hnodes,hroot⟩
lemma checkDfs_sound {e:Bool} {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3}
    {trees:List TaggedTree} {x y:ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr) (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (hdfs:checkDfs e xl xr yl yr info4 info3 trees=true) :
    ¬ solP e x y:=by
  intro hsol
  rcases solP_build_env hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi hchk4 hchk3 hsol with
    ⟨s,env,he0,he1,hnn,hes,hnodes,hroot⟩
  unfold checkDfs at hdfs; dsimp only at hdfs
  cases hgo:checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4
      (mkWinMap e xl xr yl yr info4 info3) 0 6 fullOrder
      [LazyIneq.raw [⟨[(0,(-1,1))],qNeg xl,true⟩,⟨[(0,(1,1))],xr,false⟩,
                     ⟨[(1,(-1,1))],qNeg yl,true⟩,⟨[(1,(1,1))],yr,false⟩]] [] [] [] trees with
  | none => rw [hgo] at hdfs; cases hdfs
  | some rs =>
    exact checkDfsGo_sound_aux hxl_p hxr_p hyl_p hyr_p (by rwa [he0]) (by rwa [he0]) (by rwa [he1]) (by rwa [he1])
      hchk4 hchk3 hnn hes hnodes hroot fullOrder 0 6 _ [] [] [] trees rs
      (initBranch_sat (e:=e) (info4:=info4) (info3:=info3) hxl_p hxr_p hyl_p hyr_p (by rwa [he0]) (by rwa [he0]) (by rwa [he1]) (by rwa [he1])) hgo
lemma windowExprs_noEps {ij:Nat×Nat} {p:Bool} {info4:List Info4} {info3:List Info3}
    {xl xr yl yr:QRat} (hij:ij ∈ allNodes) (hnd:noEpsDep info4 info3=true) (e:Bool) :
    windowExprs ij p e info4 info3 xl xr yl yr=windowExprs ij p false info4 info3 xl xr yl yr:=by
  unfold windowExprs; dsimp only
  by_cases hi0:ij.1=0
  · have hk:nodeIdx ij - 2 ∈ [0,1,3,6,10,15]:=by
      have h:(allNodes.all fun a => !(a.1 == 0) || [0,1,3,6,10,15].contains (nodeIdx a - 2))=true:=by decide +kernel
      simpa [hi0] using List.all_eq_true.mp h ij hij
    have hq:=List.all_eq_true.mp hnd _ hk
    simp only [Bool.not_eq_true',Bool.and_eq_false_iff] at hq
    have h0b:(ij.1 == 0)=true:=beq_iff_eq.mpr hi0
    simp only [h0b,↓reduceIte]
    rcases hq with hq4 | hq3
    · simp [hq4]
    · simp [hq3]
  · simp [beq_eq_false_iff_ne.mpr hi0]
lemma mkWinMap_noEps {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3}
    (hnd:noEpsDep info4 info3=true) (e:Bool) :
    mkWinMap e xl xr yl yr info4 info3=mkWinMap false xl xr yl yr info4 info3:=by
  unfold mkWinMap
  have hf:∀ l:List (Nat×Nat),(∀ a ∈ l,a ∈ allNodes) →
      l.flatMap (fun ij => [(windowExprs ij false e info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr),
                            (windowExprs ij true e info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr)]) =
      l.flatMap (fun ij => [(windowExprs ij false false info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr),
                            (windowExprs ij true false info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr)]):=by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a r ih =>
      intro hl; simp only [List.flatMap_cons,windowExprs_noEps (hl a List.mem_cons_self) hnd e,
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
  exact hf allNodes (fun _ h => h)
lemma checkDfs_noEps {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3}
    {trees:List TaggedTree} {e:Bool} {x y:ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr) (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (hnoE:noEpsDep info4 info3=true)
    (hdfs:checkDfs false xl xr yl yr info4 info3 trees=true) :
    ¬ solP e x y:=by
  have heq:checkDfs e xl xr yl yr info4 info3 trees=checkDfs false xl xr yl yr info4 info3 trees:=by
    unfold checkDfs; rw [mkWinMap_noEps hnoE e]
  exact checkDfs_sound hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi hchk4 hchk3 (heq ▸ hdfs)
structure BranchState where
  idx:Nat
  remLeaves:Nat
  order:List (Nat×Nat)
  curActs:List LazyIneq
  piMap:List ((Nat×Nat)×Bool)
  nodeBounds:List (Nat×NRat×NRat)
  imax:List ((Nat×Nat)×List Term)
def initBranch (xl xr yl yr:QRat):BranchState :=
  let baseIneqs:List Ineq :=
    [⟨[(0,(-1,1))],qNeg xl,true⟩,⟨[(0,(1,1))],xr,false⟩,
     ⟨[(1,(-1,1))],qNeg yl,true⟩,⟨[(1,(1,1))],yr,false⟩]
  ⟨0,6,fullOrder,[LazyIneq.raw baseIneqs],[],[],[]⟩
def expandOne (winMap:List (List PreWin)) (b:BranchState):List BranchState :=
  let getWins (ij:Nat×Nat) (p:Bool):List PreWin :=
    listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
  match b.order,b.remLeaves with
  | ij :: restOrder,rL + 1 =>
    let v:=vNode ij; let vn:NRat:=(1,5 ^ ij.1 * 7 ^ ij.2); let zIdx:=nodeIdx ij
    let baseVn:NRat:=(3,4 * (5 ^ ij.1 * 7 ^ ij.2))
    [false,true].flatMap fun p =>
      (getWins ij p).flatMap fun pw =>
        let loB:=nMax baseVn pw.loMin; let hiB:=nMin vn pw.hiHi
        if (if pw.hiStrict then nLe hiB loB else nLt hiB loB) then []
        else
          let act:=LazyIneq.leaf pw.bIneqs zIdx (qMul (3,4) v) pw.loTerms v pw.hiTerm pw.hiStrict
          [⟨b.idx + 1,rL,restOrder,act :: b.curActs,(ij,p) :: b.piMap,
            (zIdx,(loB,hiB)) :: b.nodeBounds,b.imax⟩]
  | _,_ => [b]
def expandDepth (winMap:List (List PreWin)):Nat → List BranchState → List BranchState
  | 0,bs => bs
  | d + 1,bs => expandDepth winMap d (bs.flatMap (expandOne winMap))
def runBranch (xl xr yl yr:QRat) (xln xrn yln yrn:NRat) (info4:List Info4)
    (winMap:List (List PreWin)) (b:BranchState) (ts:List TaggedTree):Option (List TaggedTree) :=
  checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap
    b.idx b.remLeaves b.order b.curActs b.piMap b.nodeBounds b.imax ts
def runBranchList (xl xr yl yr:QRat) (xln xrn yln yrn:NRat) (info4:List Info4)
    (winMap:List (List PreWin)) (bs:List BranchState) (ts:List TaggedTree):Option (List TaggedTree) :=
  bs.foldl (fun st b => match st with | none => none | some curTs => runBranch xl xr yl yr xln xrn yln yrn info4 winMap b curTs) (some ts)
def sliceRunOk (epsRoot:Bool) (xl xr yl yr:QRat) (info4:List Info4) (info3:List Info3)
    (depth start len nb:Nat) (bytes:List (List Nat)) (nextEarly:Option (Nat×List (Nat×Nat))):Bool :=
  let winMap:=mkWinMap epsRoot xl xr yl yr info4 info3
  let bs:=expandDepth winMap depth [initBranch xl xr yl yr]
  match decodeTrees nb bytes with
  | none => false
  | some ts =>
    let ts':=match nextEarly with | none => ts | some (t,ps) => ts++[.early t ps]
    (runBranchList xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4 winMap
      ((bs.drop start).take len) ts').isSome
def coverOk (pos total:Nat):List (Nat×Nat) → Bool
  | [] => Nat.beq pos total
  | (s,l) :: rest => Nat.beq s pos && coverOk (Nat.add pos l) total rest
lemma coverOk_mem {pos total:Nat} {ivs:List (Nat×Nat)} (h:coverOk pos total ivs=true)
    {i:Nat} (h1:pos ≤ i) (h2:i < total) :
    ∃ iv ∈ ivs,iv.1 ≤ i∧i < iv.1 + iv.2:=by
  induction ivs generalizing pos with
  | nil => simp [coverOk,Nat.beq_eq] at h; omega
  | cons iv rest ih =>
    rcases iv with ⟨st,ln⟩
    simp only [coverOk,Bool.and_eq_true,Nat.beq_eq] at h
    by_cases hlt:i < pos + ln
    · exact ⟨(st,ln),List.mem_cons_self,by omega,by omega⟩
    · rcases ih h.2 (by change pos + ln ≤ i; omega) with ⟨iv',hm',hlo,hhi⟩
      exact ⟨iv',List.mem_cons_of_mem _ hm',hlo,hhi⟩
lemma expandOne_sound {e:Bool} {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3}
    {s:Nat×Nat → Bool×ℚ} {env:Nat → ℚ} {b:BranchState}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < env 0) (hx_hi:env 0 ≤ qVal xr) (hy_lo:qVal yl < env 1) (hy_hi:env 1 ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (henv_s:∀ ij,1 ≤ ij.1 + ij.2 → ij.1 + ij.2 ≤ 5 → env (nodeIdx ij)=(s ij).2)
    (hnodes:∀ i j,1 ≤ i + j → i + j ≤ 5 →
      let v:=qVal (vNode (i,j)); let epsNu:=if i == 0 then e else true
      let i4:=listGetD info4 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
      let i3:=listGetD info3 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
      let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if epsNu && i4.q4 && i3.q3 then 1 else 0)
      3 / 4 * v ≤ (s (i,j)).2∧(s (i,j)).2 ≤ v∧scP (env 0) (env 1) (s (i,j)).1 d (s (i,j)).2)
    (hsat:SatBranch s env b.order b.remLeaves b.curActs b.piMap b.nodeBounds b.imax) :
    ∃ b' ∈ expandOne (mkWinMap e xl xr yl yr info4 info3) b,
      SatBranch s env b'.order b'.remLeaves b'.curActs b'.piMap b'.nodeBounds b'.imax:=by
  cases ho:b.order with
  | nil => simp only [expandOne,ho]; exact ⟨b,List.mem_singleton_self _,by simpa [ho] using hsat⟩
  | cons ij restOrder =>
    cases hr:b.remLeaves with
    | zero => simp only [expandOne,ho,hr]; exact ⟨b,List.mem_singleton_self _,by simpa [ho,hr] using hsat⟩
    | succ rL =>
      rcases hsat with ⟨hrl,hpw,hndup,hord,hacts,hdone,himax⟩
      rw [ho,hr] at hrl; rw [ho] at hpw hndup hord hdone
      have hij_b:=hord ij List.mem_cons_self
      have hij_mem:ij ∈ allNodes:=allNodes_mem_iff hij_b.2
      have hnd:=hnodes ij.1 ij.2 hij_b.1 hij_b.2
      have hij_v:env (nodeIdx ij)=(s ij).2:=henv_s ij hij_b.1 hij_b.2
      have hvp:=vNode_pos ij
      have hbase_p:(0:ℕ) < (3,4 * (5 ^ ij.1 * 7 ^ ij.2)).2:=by positivity
      have hbase_v:nVal (3,4 * (5 ^ ij.1 * 7 ^ ij.2))=3 / 4 * qVal (vNode ij):=by simp [nVal,qVal,vNode]; ring
      have hvn_p:(0:ℕ) < (1,5 ^ ij.1 * 7 ^ ij.2).2:=hvp.2
      have hvn_v:nVal (1,5 ^ ij.1 * 7 ^ ij.2)=qVal (vNode ij):=by simp [nVal,qVal,vNode]
      have hzlt:nodeIdx ij < 23:=nodeIdx_lt23 hij_b.2
      cases hrl0:(ij.1 + ij.2 == 5)
      · have hpw_l:=(List.pairwise_cons.mp hpw).1
        have hzero:((ij :: restOrder).filter fun a => a.1 + a.2 == 5)=[]:=by
          apply List.filter_eq_nil_iff.mpr; intro a ha; simp only [beq_iff_eq]
          rcases List.mem_cons.mp ha with rfl | hr'
          · exact beq_eq_false_iff_ne.mp hrl0
          · have:=hpw_l a hr'; have:=beq_eq_false_iff_ne.mp hrl0; omega
        rw [hzero] at hrl; simp at hrl
      · have hrl_rest:rL=(restOrder.filter fun a => a.1 + a.2 == 5).length:=by
          rw [List.filter_cons,hrl0] at hrl; simp at hrl; omega
        set p:=(s ij).1
        have hcx:=checkX_at hxl_p hxr_p hx_lo hx_hi hij_mem hchk4
        have hcy:=checkY_at hyl_p hyr_p hy_lo hy_hi hij_mem hchk3
        have hws:=windowExprs_sound (ij:=ij) (p:=p) (epsRoot:=e) hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi
          ⟨hcx.1,hcx.2.1⟩ ⟨hcy.1,hcy.2.1⟩
        rcases hws.2.2 (s ij).2 hnd.1 hnd.2.1 hnd.2.2 with ⟨pw0,hpw0,hbi0,hlo0,hhi0⟩
        have hp0:=hws.1 pw0 hpw0
        have hne_lo:=windowExprs_loTerms_ne ij p e info4 info3 xl xr yl yr pw0 hpw0
        have hlo_gl:GoodLo (s ij).2 (nVal (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin)):=by
          rw [nMax_val hbase_p hp0.2.2.2.2.1]
          exact goodLo_max (goodLo_baseVn ij _) (Or.inl ((hp0.2.2.2.2.2.2.2.2.2.1 (s ij).2 hlo0).2 hne_lo))
        have hlo_le:nVal (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) ≤ (s ij).2:=by
          rw [nMax_val hbase_p hp0.2.2.2.2.1,hbase_v]; exact max_le hnd.1 (hp0.2.2.2.2.2.2.2.2.2.1 (s ij).2 hlo0).1
        have hhi_ge:(s ij).2 ≤ nVal (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi):=by
          rw [nMin_val hvn_p hp0.2.2.2.2.2.2.2.1,hvn_v]
          have h1:=hp0.2.2.2.2.2.2.2.2.2.2.2.2.1
          exact le_min hnd.2.1 (by cases hs:pw0.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hhi0 <;> linarith)
        have hnoskip:(if pw0.hiStrict then nLe (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi) (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin)
            else nLt (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi) (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin))=false:=by
          have hltv:=lt_vn_of_goodLo hlo_le (by rw [hvn_v]; exact hnd.2.1) hlo_gl
          have h1:=hp0.2.2.2.2.2.2.2.2.2.2.2.2.1
          cases hs:pw0.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hhi0 ⊢
          · exact Bool.eq_false_iff.mpr fun h => by have:=(nLt_iff (nMin_pos hvn_p hp0.2.2.2.2.2.2.2.1) (nMax_pos hbase_p hp0.2.2.2.2.1)).mp h; linarith
          · exact Bool.eq_false_iff.mpr fun h => by
              have:=(nLe_iff (nMin_pos hvn_p hp0.2.2.2.2.2.2.2.1) (nMax_pos hbase_p hp0.2.2.2.2.1)).mp h
              rw [nMin_val hvn_p hp0.2.2.2.2.2.2.2.1,hvn_v] at this
              rcases min_cases (qVal (vNode ij)) (nVal pw0.hiHi) with ⟨hm,_⟩ | ⟨hm,_⟩ <;> linarith
        refine ⟨⟨b.idx + 1,rL,restOrder,
          LazyIneq.leaf pw0.bIneqs (nodeIdx ij) (qMul (3,4) (vNode ij)) pw0.loTerms (vNode ij) pw0.hiTerm pw0.hiStrict :: b.curActs,
          (ij,p) :: b.piMap,(nodeIdx ij,(nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin,nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi)) :: b.nodeBounds,
          b.imax⟩,?_,?_⟩
        · simp only [expandOne,ho,hr,List.mem_flatMap]
          refine ⟨p,by cases p <;> simp,pw0,by rw [getWins_mkWinMap e xl xr yl yr info4 info3 hij_mem p]; exact hpw0,?_⟩
          rw [if_neg (by rw [hnoskip]; decide)]; exact List.mem_singleton_self _
        · refine ⟨hrl_rest,(List.pairwise_cons.mp hpw).2,(List.nodup_cons.mp hndup).2,
            fun a ha => hord a (List.mem_cons_of_mem _ ha),
            fun a ha => by
              rcases List.mem_cons.mp ha with rfl | hr'
              · exact ⟨fun iq hm => ⟨(hp0.1 iq hm).1,(hp0.1 iq hm).2,hbi0 iq hm⟩,
                  qMul_pos (by decide) hvp.2,hvp.2,hzlt,hp0.2.2.1,
                  fun t ht => ⟨(hp0.2.1 t ht).1,by rw [hij_v]; exact hlo0 t ht⟩,
                  by rw [hij_v,qMul_val (by decide:0 < (3,4).2) hvp.2]; simpa [qVal] using hnd.1,
                  by rw [hij_v]; exact hnd.2.1,by rw [hij_v]; exact hhi0⟩
              · exact hacts a hr',
            fun a ha ha0 hna => by
              by_cases heq:a=ij
              · subst heq; simp only [hpi_cons,hnb_cons,beq_self_eq_true,↓reduceIte]
                exact ⟨rfl,nMax_pos hbase_p hp0.2.2.2.2.1,nMin_pos hvn_p hp0.2.2.2.2.2.2.2.1,
                  by rw [hij_v]; exact hlo_le,by rw [hij_v]; exact hhi_ge,by rw [hij_v]; exact hlo_gl⟩
              · have hnb:(a == ij)=false:=beq_eq_false_iff_ne.mpr heq
                have hni:(nodeIdx a == nodeIdx ij)=false:=beq_eq_false_iff_ne.mpr (fun h => heq (nodeIdx_inj ha hij_mem h))
                simp only [hpi_cons,hnb_cons,hnb,hni,Bool.false_eq_true,↓reduceIte]
                exact hdone a ha ha0 (fun hm => by rcases List.mem_cons.mp hm with rfl | hr'; exact heq rfl; exact hna hr'),
            himax⟩
lemma expandDepth_sound {e:Bool} {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3}
    {s:Nat×Nat → Bool×ℚ} {env:Nat → ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < env 0) (hx_hi:env 0 ≤ qVal xr) (hy_lo:qVal yl < env 1) (hy_hi:env 1 ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (henv_s:∀ ij,1 ≤ ij.1 + ij.2 → ij.1 + ij.2 ≤ 5 → env (nodeIdx ij)=(s ij).2)
    (hnodes:∀ i j,1 ≤ i + j → i + j ≤ 5 →
      let v:=qVal (vNode (i,j)); let epsNu:=if i == 0 then e else true
      let i4:=listGetD info4 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
      let i3:=listGetD info3 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
      let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if epsNu && i4.q4 && i3.q3 then 1 else 0)
      3 / 4 * v ≤ (s (i,j)).2∧(s (i,j)).2 ≤ v∧scP (env 0) (env 1) (s (i,j)).1 d (s (i,j)).2)
    (d:Nat) :
    ∀ bs,(∃ b ∈ bs,SatBranch s env b.order b.remLeaves b.curActs b.piMap b.nodeBounds b.imax) →
      ∃ b' ∈ expandDepth (mkWinMap e xl xr yl yr info4 info3) d bs,
        SatBranch s env b'.order b'.remLeaves b'.curActs b'.piMap b'.nodeBounds b'.imax:=by
  induction d with
  | zero => intro bs h; exact h
  | succ d' ih =>
    intro bs ⟨b,hbm,hsat⟩
    rcases expandOne_sound hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi hchk4 hchk3 henv_s hnodes hsat with ⟨b1,hb1m,hsat1⟩
    exact ih _ ⟨b1,List.mem_flatMap.mpr ⟨b,hbm,hb1m⟩,hsat1⟩
lemma sliceRunOk_sound {e:Bool} {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3}
    {s:Nat×Nat → Bool×ℚ} {env:Nat → ℚ}
    {depth start len nb:Nat} {bytes:List (List Nat)} {nextEarly:Option (Nat×List (Nat×Nat))}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < env 0) (hx_hi:env 0 ≤ qVal xr) (hy_lo:qVal yl < env 1) (hy_hi:env 1 ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (henv_nn:∀ k < 23,0 ≤ env k)
    (henv_s:∀ ij,1 ≤ ij.1 + ij.2 → ij.1 + ij.2 ≤ 5 → env (nodeIdx ij)=(s ij).2)
    (hnodes:∀ i j,1 ≤ i + j → i + j ≤ 5 →
      let v:=qVal (vNode (i,j)); let epsNu:=if i == 0 then e else true
      let i4:=listGetD info4 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
      let i3:=listGetD info3 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
      let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if epsNu && i4.q4 && i3.q3 then 1 else 0)
      3 / 4 * v ≤ (s (i,j)).2∧(s (i,j)).2 ≤ v∧scP (env 0) (env 1) (s (i,j)).1 d (s (i,j)).2 ∧
      (i + j < 5 → let a:=s (i + 1,j); let b:=s (i,j + 1); let r:=s (i,j)
        lbP v r.1 a b ≤ r.2∧(∀ w,lbP v r.1 a b ≤ w → scP (env 0) (env 1) r.1 d w → r.2 ≤ w) ∧
        (r.1≠i4.p4 → ∀ w,lbP v i4.p4 a b ≤ w → w ≤ v → ¬ scP (env 0) (env 1) i4.p4 d w)))
    (hroot:let i4:=listGetD info4 0 ⟨0,false,0,false⟩; let i3:=listGetD info3 0 ⟨0,false,0,false⟩
      let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if e && i4.q4 && i3.q3 then 1 else 0)
      ∀ q w,lbP 1 q (s (1,0)) (s (0,1)) ≤ w → w ≤ 1 → ¬ scP (env 0) (env 1) q d w)
    (hok:sliceRunOk e xl xr yl yr info4 info3 depth start len nb bytes nextEarly=true)
    {b:BranchState}
    (hb:b ∈ ((expandDepth (mkWinMap e xl xr yl yr info4 info3) depth [initBranch xl xr yl yr]).drop start).take len)
    (hsat:SatBranch s env b.order b.remLeaves b.curActs b.piMap b.nodeBounds b.imax):False:=by
  unfold sliceRunOk at hok; dsimp only at hok
  cases hd:decodeTrees nb bytes with
  | none => rw [hd] at hok; cases hok
  | some ts =>
    rw [hd] at hok; dsimp only at hok
    set ts':=match nextEarly with | none => ts | some (t,ps) => ts++[TaggedTree.early t ps]
    cases hr:runBranchList xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4
        (mkWinMap e xl xr yl yr info4 info3)
        (((expandDepth (mkWinMap e xl xr yl yr info4 info3) depth [initBranch xl xr yl yr]).drop start).take len) ts' with
    | none => simp only [ts'] at hr; rw [hr] at hok; cases hok
    | some rs =>
      unfold runBranchList at hr
      rcases foldl_opt_pass _ _ (fun _ => rfl) b hb (fun s' hno => by cases h2:runBranch xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4 (mkWinMap e xl xr yl yr info4 info3) b s' with | none => dsimp only; rw [h2] | some t' => exact absurd h2 (hno t')) (some ts') rs hr with ⟨ts0,ts1,hst⟩
      exact checkDfsGo_sound_aux hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi hchk4 hchk3 henv_nn henv_s hnodes hroot
        b.order b.idx b.remLeaves b.curActs b.piMap b.nodeBounds b.imax ts0 ts1 hsat hst
lemma allSlices_sound {e:Bool} {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3} {x y:ℚ}
    (depth:Nat) (slices:List (Nat×Nat×Nat×List (List Nat)×Option (Nat×List (Nat×Nat))))
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr) (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (hcov:coverOk 0 (expandDepth (mkWinMap e xl xr yl yr info4 info3) depth [initBranch xl xr yl yr]).length
      (slices.map fun (st,ln,_,_,_) => (st,ln))=true)
    (hall:slices.all (fun (st,ln,nb,bs,nx) => sliceRunOk e xl xr yl yr info4 info3 depth st ln nb bs nx)=true) :
    ¬ solP e x y:=by
  intro hsol
  rcases solP_build_env hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi hchk4 hchk3 hsol with
    ⟨s,env,he0,he1,hnn,hes,hnodes,hroot⟩
  have hinit:SatBranch s env (initBranch xl xr yl yr).order (initBranch xl xr yl yr).remLeaves
      (initBranch xl xr yl yr).curActs (initBranch xl xr yl yr).piMap (initBranch xl xr yl yr).nodeBounds (initBranch xl xr yl yr).imax :=
    initBranch_sat (e:=e) (info4:=info4) (info3:=info3) hxl_p hxr_p hyl_p hyr_p (by rwa [he0]) (by rwa [he0]) (by rwa [he1]) (by rwa [he1])
  rcases expandDepth_sound hxl_p hxr_p hyl_p hyr_p (by rwa [he0]) (by rwa [he0]) (by rwa [he1]) (by rwa [he1])
      hchk4 hchk3 hes (fun i j h1 h5 => ⟨(hnodes i j h1 h5).1,(hnodes i j h1 h5).2.1,(hnodes i j h1 h5).2.2.1⟩)
      depth [initBranch xl xr yl yr] ⟨initBranch xl xr yl yr,List.mem_singleton_self _,hinit⟩ with ⟨b,hbm,hsat⟩
  rcases List.mem_iff_getElem.mp hbm with ⟨i,hi,hbi⟩
  rcases coverOk_mem hcov (Nat.zero_le i) hi with ⟨iv,hivm,hlo,hhi⟩
  rcases List.mem_map.mp hivm with ⟨sl,hslm,hsleq⟩
  rcases sl with ⟨st,ln,nb,bytes,nx⟩
  simp only at hsleq; subst hsleq
  have hok:=List.all_eq_true.mp hall _ hslm
  have hmem_sl:b ∈ ((expandDepth (mkWinMap e xl xr yl yr info4 info3) depth [initBranch xl xr yl yr]).drop st).take ln:=by
    apply List.mem_iff_getElem.mpr
    refine ⟨i - st,?_,?_⟩
    · simp only [List.length_take,List.length_drop]; omega
    · simp only [List.getElem_take,List.getElem_drop]; convert hbi using 2; omega
  exact sliceRunOk_sound hxl_p hxr_p hyl_p hyr_p (by rwa [he0]) (by rwa [he0]) (by rwa [he1]) (by rwa [he1])
    hchk4 hchk3 hnn hes hnodes hroot hok hmem_sl hsat
lemma allSlices_noEps {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3} {e:Bool} {x y:ℚ}
    (depth:Nat) (slices:List (Nat×Nat×Nat×List (List Nat)×Option (Nat×List (Nat×Nat))))
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr) (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (hnoE:noEpsDep info4 info3=true)
    (hcov:coverOk 0 (expandDepth (mkWinMap false xl xr yl yr info4 info3) depth [initBranch xl xr yl yr]).length
      (slices.map fun (st,ln,_,_,_) => (st,ln))=true)
    (hall:slices.all (fun (st,ln,nb,bs,nx) => sliceRunOk false xl xr yl yr info4 info3 depth st ln nb bs nx)=true) :
    ¬ solP e x y:=by
  have he:mkWinMap e xl xr yl yr info4 info3=mkWinMap false xl xr yl yr info4 info3:=mkWinMap_noEps hnoE e
  have hall':slices.all (fun (st,ln,nb,bs,nx) => sliceRunOk e xl xr yl yr info4 info3 depth st ln nb bs nx)=true:=by
    refine List.all_eq_true.mpr fun sl hsm => ?_
    rcases sl with ⟨st,ln,nb,bs,nx⟩
    have:=List.all_eq_true.mp hall _ hsm
    simpa only [sliceRunOk,he] using this
  exact allSlices_sound depth slices hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi hchk4 hchk3 (by rwa [he]) hall'
def dI4 (c:Nat):Info4 :=
  ⟨Int.ofNat (Nat.land c 15) - 10,Nat.testBit c 8,
   Int.ofNat (Nat.land (Nat.shiftRight c 4) 15) - 10,Nat.testBit c 9⟩
def dI3 (c:Nat):Info3 :=
  ⟨Int.ofNat (Nat.land c 15) - 10,Nat.testBit c 8,
   Int.ofNat (Nat.land (Nat.shiftRight c 4) 15) - 10,Nat.testBit c 9⟩
def inlRun (xb yb:List QRat) (xi:List (List Info4)) (yi:List (List Info3))
    (e:Bool) (ix iy nb:Nat) (bs:List (List Nat)):Bool :=
  match decodeTrees nb bs with
  | none => false
  | some ts => checkDfs e (listGetD xb ix (0,1)) (listGetD xb (ix + 1) (0,1))
      (listGetD yb iy (0,1)) (listGetD yb (iy + 1) (0,1)) (listGetD xi ix []) (listGetD yi iy []) ts
def neOk (xi:List (List Info4)) (yi:List (List Info3)) (ix iy:Nat):Bool :=
  noEpsDep (listGetD xi ix []) (listGetD yi iy [])
lemma inl_sound_e {xb yb:List QRat} {xi:List (List Info4)} {yi:List (List Info3)}
    {e:Bool} {ix iy nb:Nat} {bs:List (List Nat)} {x y:ℚ}
    (hxl:0 < (listGetD xb ix (0,1)).1∧0 < (listGetD xb ix (0,1)).2)
    (hxr:0 < (listGetD xb (ix + 1) (0,1)).1∧0 < (listGetD xb (ix + 1) (0,1)).2)
    (hyl:0 < (listGetD yb iy (0,1)).1∧0 < (listGetD yb iy (0,1)).2)
    (hyr:0 < (listGetD yb (iy + 1) (0,1)).1∧0 < (listGetD yb (iy + 1) (0,1)).2)
    (hxlo:qVal (listGetD xb ix (0,1)) < x) (hxhi:x ≤ qVal (listGetD xb (ix + 1) (0,1)))
    (hylo:qVal (listGetD yb iy (0,1)) < y) (hyhi:y ≤ qVal (listGetD yb (iy + 1) (0,1)))
    (hc4:xIntOk (listGetD xb ix (0,1)) (listGetD xb (ix + 1) (0,1)) (listGetD xi ix [])=true)
    (hc3:yIntOk (listGetD yb iy (0,1)) (listGetD yb (iy + 1) (0,1)) (listGetD yi iy [])=true)
    (hok:inlRun xb yb xi yi e ix iy nb bs=true):¬ solP e x y:=by
  unfold inlRun at hok
  cases hd:decodeTrees nb bs with
  | none => simp only [hd] at hok; cases hok
  | some ts => simp only [hd] at hok; exact checkDfs_sound hxl hxr hyl hyr hxlo hxhi hylo hyhi hc4 hc3 hok
lemma inl_noEps_e {xb yb:List QRat} {xi:List (List Info4)} {yi:List (List Info3)}
    {e:Bool} {ix iy nb:Nat} {bs:List (List Nat)} {x y:ℚ}
    (hxl:0 < (listGetD xb ix (0,1)).1∧0 < (listGetD xb ix (0,1)).2)
    (hxr:0 < (listGetD xb (ix + 1) (0,1)).1∧0 < (listGetD xb (ix + 1) (0,1)).2)
    (hyl:0 < (listGetD yb iy (0,1)).1∧0 < (listGetD yb iy (0,1)).2)
    (hyr:0 < (listGetD yb (iy + 1) (0,1)).1∧0 < (listGetD yb (iy + 1) (0,1)).2)
    (hxlo:qVal (listGetD xb ix (0,1)) < x) (hxhi:x ≤ qVal (listGetD xb (ix + 1) (0,1)))
    (hylo:qVal (listGetD yb iy (0,1)) < y) (hyhi:y ≤ qVal (listGetD yb (iy + 1) (0,1)))
    (hc4:xIntOk (listGetD xb ix (0,1)) (listGetD xb (ix + 1) (0,1)) (listGetD xi ix [])=true)
    (hc3:yIntOk (listGetD yb iy (0,1)) (listGetD yb (iy + 1) (0,1)) (listGetD yi iy [])=true)
    (hne:neOk xi yi ix iy=true)
    (hok:inlRun xb yb xi yi false ix iy nb bs=true):¬ solP e x y:=by
  unfold inlRun at hok
  cases hd:decodeTrees nb bs with
  | none => simp only [hd] at hok; cases hok
  | some ts => simp only [hd] at hok; exact checkDfs_noEps hxl hxr hyl hyr hxlo hxhi hylo hyhi hc4 hc3 hne hok
def slRun (xb yb:List QRat) (xi:List (List Info4)) (yi:List (List Info3))
    (e:Bool) (ix iy d st ln nb:Nat) (bs:List (List Nat)) (nx:Option (Nat×List (Nat×Nat))):Bool :=
  sliceRunOk e (listGetD xb ix (0,1)) (listGetD xb (ix + 1) (0,1))
    (listGetD yb iy (0,1)) (listGetD yb (iy + 1) (0,1)) (listGetD xi ix []) (listGetD yi iy []) d st ln nb bs nx
def cvOk (xb yb:List QRat) (xi:List (List Info4)) (yi:List (List Info3))
    (e:Bool) (ix iy d:Nat) (ivs:List (Nat×Nat)):Bool :=
  coverOk 0 (expandDepth (mkWinMap e (listGetD xb ix (0,1)) (listGetD xb (ix + 1) (0,1))
    (listGetD yb iy (0,1)) (listGetD yb (iy + 1) (0,1)) (listGetD xi ix []) (listGetD yi iy []))
    d [initBranch (listGetD xb ix (0,1)) (listGetD xb (ix + 1) (0,1))
      (listGetD yb iy (0,1)) (listGetD yb (iy + 1) (0,1))]).length ivs
abbrev SlRec:=Bool×Nat×Nat×Nat×List (Nat×Nat×Nat×List (List Nat)×Option (Nat×List (Nat×Nat)))
def certCovOk (nx ny:Nat)
    (inls:List (Bool×Nat×Nat×Nat×List (List Nat)))
    (sls:List SlRec) (nes:List (Nat×Nat)):Bool :=
  (List.range nx).all fun ix => (List.range ny).all fun iy =>
    ((inls.any fun p => p.1 == false && p.2.1 == ix && p.2.2.1 == iy) ||
     (sls.any fun p => p.1 == false && p.2.1 == ix && p.2.2.1 == iy)) &&
    ((inls.any fun p => p.1 == true && p.2.1 == ix && p.2.2.1 == iy) ||
     (sls.any fun p => p.1 == true && p.2.1 == ix && p.2.2.1 == iy) ||
     (nes.any fun p => p.1 == ix && p.2 == iy))
lemma certGrid_sound {xb yb:List QRat} {xi:List (List Info4)} {yi:List (List Info3)}
    {inls:List (Bool×Nat×Nat×Nat×List (List Nat))}
    {sls:List SlRec} {nes:List (Nat×Nat)}
    {xlo xhi ylo yhi:QRat} {e:Bool} {x y:ℚ}
    (hxl:0 < xlo.1∧0 < xlo.2) (hxh:0 < xhi.1∧0 < xhi.2)
    (hyl:0 < ylo.1∧0 < ylo.2) (hyh:0 < yhi.1∧0 < yhi.2)
    (hxlo:qVal xlo < x) (hxhi:x ≤ qVal xhi) (hylo:qVal ylo < y) (hyhi:y ≤ qVal yhi)
    (hxo:xIntsSliceOk xb xi xlo xhi=true) (hyo:yIntsSliceOk yb yi ylo yhi=true)
    (hcov:certCovOk xi.length yi.length inls sls nes=true)
    (hnes:nes.all (fun p => neOk xi yi p.1 p.2)=true)
    (hinl:inls.all (fun (ee,ix,iy,nb,bs) => inlRun xb yb xi yi ee ix iy nb bs)=true)
    (hcv:sls.all (fun (ee,ix,iy,d,ps) => cvOk xb yb xi yi ee ix iy d (ps.map fun (st,ln,_,_,_) => (st,ln)))=true)
    (hsl:sls.all (fun (ee,ix,iy,d,ps) => ps.all fun (st,ln,nb,bs,nx) => slRun xb yb xi yi ee ix iy d st ln nb bs nx)=true):¬ solP e x y:=by
  simp only [xIntsSliceOk,yIntsSliceOk,Bool.and_eq_true,beq_iff_eq] at hxo hyo
  rcases checkChain_pos_cover hxl hxh hxo.1.1 hxlo hxhi with ⟨ix,hix_lt,hixlp,hixrp,hixlo,hixhi⟩
  rcases checkChain_pos_cover hyl hyh hyo.1.1 hylo hyhi with ⟨iy,hiy_lt,hiylp,hiyrp,hiylo,hiyhi⟩
  have hix_i:ix < xi.length:=by omega
  have hiy_i:iy < yi.length:=by omega
  have hc4':xIntOk (listGetD xb ix (0,1)) (listGetD xb (ix + 1) (0,1)) (listGetD xi ix [])=true :=
    List.all_eq_true.mp hxo.2 ix (List.mem_range.mpr hix_i)
  have hc3':yIntOk (listGetD yb iy (0,1)) (listGetD yb (iy + 1) (0,1)) (listGetD yi iy [])=true :=
    List.all_eq_true.mp hyo.2 iy (List.mem_range.mpr hiy_i)
  have hxl':0 < (listGetD xb ix (0,1)).1∧0 < (listGetD xb ix (0,1)).2:=by rwa [listGetD_eq_getElem xb ix (0,1) (by omega)]
  have hxr':0 < (listGetD xb (ix + 1) (0,1)).1∧0 < (listGetD xb (ix + 1) (0,1)).2:=by rwa [listGetD_eq_getElem xb (ix + 1) (0,1) hix_lt]
  have hyl':0 < (listGetD yb iy (0,1)).1∧0 < (listGetD yb iy (0,1)).2:=by rwa [listGetD_eq_getElem yb iy (0,1) (by omega)]
  have hyr':0 < (listGetD yb (iy + 1) (0,1)).1∧0 < (listGetD yb (iy + 1) (0,1)).2:=by rwa [listGetD_eq_getElem yb (iy + 1) (0,1) hiy_lt]
  have hxlo':qVal (listGetD xb ix (0,1)) < x:=by rwa [listGetD_eq_getElem xb ix (0,1) (by omega)]
  have hxhi':x ≤ qVal (listGetD xb (ix + 1) (0,1)):=by rwa [listGetD_eq_getElem xb (ix + 1) (0,1) hix_lt]
  have hylo':qVal (listGetD yb iy (0,1)) < y:=by rwa [listGetD_eq_getElem yb iy (0,1) (by omega)]
  have hyhi':y ≤ qVal (listGetD yb (iy + 1) (0,1)):=by rwa [listGetD_eq_getElem yb (iy + 1) (0,1) hiy_lt]
  have hcell:=List.all_eq_true.mp (List.all_eq_true.mp hcov ix (List.mem_range.mpr hix_i)) iy (List.mem_range.mpr hiy_i)
  simp only [Bool.and_eq_true,Bool.or_eq_true] at hcell
  have hfalse_any:∀ (hf:(inls.any fun p => p.1 == false && p.2.1 == ix && p.2.2.1 == iy)=true ∨
      (sls.any fun p => p.1 == false && p.2.1 == ix && p.2.2.1 == iy)=true),
      ∀ {e':Bool},(e'=false∨neOk xi yi ix iy=true) → ¬ solP e' x y:=by
    intro hf e' he'
    rcases hf with hi | hs
    · rcases List.any_eq_true.mp hi with ⟨⟨ee,px,py,nb,bs⟩,hm,hcond⟩
      simp only [Bool.and_eq_true,beq_iff_eq] at hcond
      rcases hcond with ⟨⟨rfl,rfl⟩,rfl⟩
      rcases he' with rfl | hne
      · exact inl_sound_e hxl' hxr' hyl' hyr' hxlo' hxhi' hylo' hyhi' hc4' hc3' (List.all_eq_true.mp hinl _ hm)
      · exact inl_noEps_e hxl' hxr' hyl' hyr' hxlo' hxhi' hylo' hyhi' hc4' hc3' hne (List.all_eq_true.mp hinl _ hm)
    · rcases List.any_eq_true.mp hs with ⟨⟨ee,px,py,d,ps⟩,hm,hcond⟩
      simp only [Bool.and_eq_true,beq_iff_eq] at hcond
      rcases hcond with ⟨⟨rfl,rfl⟩,rfl⟩
      have hc:=List.all_eq_true.mp hcv _ hm; dsimp only [cvOk] at hc
      have hs':=List.all_eq_true.mp hsl _ hm; dsimp only [slRun] at hs'
      rcases he' with rfl | hne
      · exact allSlices_sound d ps hxl' hxr' hyl' hyr' hxlo' hxhi' hylo' hyhi' hc4' hc3' hc hs'
      · exact allSlices_noEps d ps hxl' hxr' hyl' hyr' hxlo' hxhi' hylo' hyhi' hc4' hc3' hne hc hs'
  cases e
  · exact hfalse_any hcell.1 (Or.inl rfl)
  · rcases hcell.2 with (ht | hs) | hne
    · rcases List.any_eq_true.mp ht with ⟨⟨ee,px,py,nb,bs⟩,hm,hcond⟩
      simp only [Bool.and_eq_true,beq_iff_eq] at hcond
      rcases hcond with ⟨⟨rfl,rfl⟩,rfl⟩
      exact inl_sound_e hxl' hxr' hyl' hyr' hxlo' hxhi' hylo' hyhi' hc4' hc3' (List.all_eq_true.mp hinl _ hm)
    · rcases List.any_eq_true.mp hs with ⟨⟨ee,px,py,d,ps⟩,hm,hcond⟩
      simp only [Bool.and_eq_true,beq_iff_eq] at hcond
      rcases hcond with ⟨⟨rfl,rfl⟩,rfl⟩
      have hc:=List.all_eq_true.mp hcv _ hm; dsimp only [cvOk] at hc
      have hs':=List.all_eq_true.mp hsl _ hm; dsimp only [slRun] at hs'
      exact allSlices_sound d ps hxl' hxr' hyl' hyr' hxlo' hxhi' hylo' hyhi' hc4' hc3' hc hs'
    · rcases List.any_eq_true.mp hne with ⟨⟨px,py⟩,hm,hcond⟩
      simp only [Bool.and_eq_true,beq_iff_eq] at hcond
      rcases hcond with ⟨rfl,rfl⟩
      exact hfalse_any hcell.1 (Or.inr (List.all_eq_true.mp hnes _ hm))
def leafXB:List QRat:=[(4,5),(512,625)]
def leafYB:List QRat:=[(19683,33614),(729,1225),(3,5),(2187,3500)]
def leafXI:List (List Info4):=([[0xba,0x198,0x3a8,0x87,0x187,0x187,0x375,0x76,0x76,0x176,0x154,0x154,0x65,0x65,0x165,0x43,0x43,0x143,0x353,0x54,0x54]].map (List.map dI4))
def leafYI:List (List Info3):=([[0xba,0x3a8,0xa9,0x186,0x87,0x97,0x65,0x65,0x375,0x76,0x43,0x353,0x54,0x54,0x64,0x31,0x131,0x32,0x42,0x142,0x43],[0xba,0x3a8,0xa9,0x186,0x87,0x97,0x65,0x65,0x375,0x76,0x43,0x353,0x153,0x54,0x64,0x31,0x131,0x32,0x32,0x142,0x43],[0xba,0x3a8,0x1a8,0x186,0x87,0x87,0x65,0x65,0x375,0x76,0x43,0x353,0x153,0x54,0x64,0x31,0x131,0x32,0x32,0x142,0x43]].map (List.map dI3))
lemma hx_ok:xIntsSliceOk leafXB leafXI (4,5) (512,625)=true:=by decide +kernel
lemma hy_ok:yIntsSliceOk leafYB leafYI (19683,33614) (2187,3500)=true:=by decide +kernel
abbrev iOk:=inlRun leafXB leafYB leafXI leafYI
abbrev sOk:=slRun leafXB leafYB leafXI leafYI
abbrev cOk:=cvOk leafXB leafYB leafXI leafYI
def b0:=[[0x1019c22964c0188d82404012296019f01019c22964c0188d824229621050106019f016802010504020bb2019e01019c0bb25b2dc83904010bb280019e0bb2805b2dc8803908800205d901050105d9019e05d95b16e439040204010506022296019d0b019c22966c04a2e01004010880019d08806c4880210900040105080208,0x4010508020880019d08806c208044488021090005010880019d08806c20804e4880210900050106019f016806440642040106019f0168182503012296019f01019c22964c0188d82404012296019f01019c22964c0188d824229621050106019f0168020105040206019f016806440642040106019f0168182503012296019f,0x3012296019f01019c22964c0188d82404012296019f01019c22964c0188d824229621050106019f016802010504020bb2019e01019c0bb25b2dc83904010bb280019e0bb2805b2dc8803908800205d901050105d9019e05d95b16e439040204010506022296019d0b019c22966c04a2e01004010880019d08806c4880210900,0x6c488021090004010508020880019d08806c208044488021090005010880019d08806c20804e4880210900050106019f016806440642040106019f0168182503012296019f01019c22964c0188d82404012296019f01019c22964c0188d824229621050106019f0168020105040206019f016806440642040106019f01681825,0x19f0168182503012296019f01019c22964c0188d82404012296019f01019c22964c0188d824229621050106019f016802010504020bb2019e01019c0bb25b2dc83904010bb280019e0bb2805b2dc8803908800205d901050105d9019e05d95b16e439040204010506022296019d0b019c22966c04a2e01004010880019d0880,0x880019d08806c488021090004010508020880019d08806c208044488021090005010880019d08806c20804e4880210900050106019f016806440642040106019f0168182503012296019f01019c22964c0188d82404012296019f01019c22964c0188d824229621050106019f0168020105040206019f016806440642040106,0x440642040106019f0168182503012296019f01019c22964c0188d82404012296019f01019c22964c0188d824229621050106019f016802010504020bb2019e01019c0bb25b2dc83904010bb280019e0bb2805b2dc8803908800205d901050105d9019e05d95b16e439040204010506022296019d0b019c22966c04a2e0100401,0x4a2e0100401088001a008806f488021090004010508020880019d08806c208044488021090005010880019d08806c20804e4880210900050106019f016806440642040106019f0168182503012296019f01019c22964c0188d82404012296019f01019c22964c0188d824229621050106019f0168020105040206019f016806,0x601a2016b0647064504010601a2016b18250301229601a201019f22965001cd841e0401229601a201019f22965022962101cd841e05010601a2016b02010504020bb201a101019f0bb25e2dc83c04010bb28001a10bb2805e2dc8803c08800205d901050105d901a105d95e16e43c04020401050602229601a00b019f22966f,0xb019f22966f04a2e0100401088001a008806f48802109000401050802088001a008806f20804748802109000501088001a008806f208051488021090005010601a2016b0647064504010601a2016b18250301229601a201019f22965001cd841e0401229601a201019f22965022962101cd841e05010601a2016b0201050402,0x6b02010504020601a2016b0647064504010601a2016b18250301229601a201019f22965001cd841e0401229601a201019f22965022962101cd841e05010601a2016b02010504020bb201a101019f0bb25e2dc83c04010bb28001a10bb2805e2dc8803c08800205d901050105d901a105d95e16e43c04020401050602229601a0,0x602229601a00b019f22966f04a2e0100401088001a008806f48802109000401050802088001a008806f20804748802109000501088001a008806f208051488021090005010601a2016b0647064504010601a2016b18250301229601a201019f22965001cd841e0401229601a201019f22965022962101cd841e05010601a201,0x5010601a2016b02010504020601a2016b0647064504010601a2016b18250301229601a201019f22965001cd841e0401229601a201019f22965022962101cd841e05010601a2016b02010504020bb201a101019f0bb25e2dc83c04010bb28001a10bb2805e2dc8803c08800205d901050105d901a105d95e16e43c0402040105,0x3c04020401050602229601a00b019f22966f04a2e0100401088001a008806f48802109000401050802088001a008806f20804748802109000501088001a008806f208051488021090005010601a2016b0647064504010601a2016b18250301229601a201019f22965001cd841e0401229601a201019f22965022962101cd841e,0x962101cd841e05010601a2016b02010504020601a2016b0647064504010601a2016b18250301229601a201019f22965001cd841e0401229601a201019f22965022962101cd841e05010601a2016b02010504020bb201a101019f0bb25e2dc83c04010bb28001a10bb2805e2dc8803c08800205d901050105d901a105d95e16e4,0x88001a008806f20804748802109000501088001a008806f208051488021090005010601a2016b0647064504010601a2016b18250301229601a201019f22965001cd841e0401229601a201019f22965022]]
def b1:=[[0x1019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e016702010504020bb2019d01019b0bb25a2dc83804010bb280019d0bb2805a2dc8803808800205d901050105d9019d05d95a16e438040204010506022296019c0b019b22966b04a2e01004010880019c08806b4880200900040105080208,0x4010508020880019c08806b208043488020090005010880019c08806b20804d4880200900050106019e016706430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e0167020105040206019e016706430641040106019e0167182403012296019e,0x3012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e016702010504020bb2019d01019b0bb25a2dc83804010bb280019d0bb2805a2dc8803808800205d901050105d9019d05d95a16e438040204010506022296019c0b019b22966b04a2e01004010880019c08806b4880200900,0x6b488020090004010508020880019c08806b208043488020090005010880019c08806b20804d4880200900050106019e016706430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e0167020105040206019e016706430641040106019e01671824,0x19e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e016702010504020bb2019d01019b0bb25a2dc83804010bb280019d0bb2805a2dc8803808800205d901050105d9019d05d95a16e438040204010506022296019c0b019b22966b04a2e01004010880019c0880,0x880019c08806b488020090004010508020880019c08806b208043488020090005010880019c08806b20804d4880200900050106019e016706430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e0167020105040206019e016706430641040106,0x430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e016702010504020bb2019d01019b0bb25a2dc83804010bb280019d0bb2805a2dc8803808800205d901050105d9019d05d95a16e438040204010506022296019c0b019b22966b04a2e0100401,0x4a2e01004010880019f08806e488020090004010508020880019c08806b208043488020090005010880019c08806b20804d4880200900050106019e016706430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e0167020105040206019e016706,0x601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a1016a02010504020bb201a001019e0bb25d2dc83b04010bb28001a00bb2805d2dc8803b08800205d901050105d901a005d95d16e43b040204010506022296019f0b019e22966e,0xb019e22966e04a2e01004010880019f08806e488020090004010508020880019f08806e208046488020090005010880019f08806e208050488020090005010601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a1016a0201050402,0x6a02010504020601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a1016a02010504020bb201a001019e0bb25d2dc83b04010bb28001a00bb2805d2dc8803b08800205d901050105d901a005d95d16e43b040204010506022296019f,0x6022296019f0b019e22966e04a2e01004010880019f08806e488020090004010508020880019f08806e208046488020090005010880019f08806e208050488020090005010601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a101,0x5010601a1016a02010504020601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a1016a02010504020bb201a001019e0bb25d2dc83b04010bb28001a00bb2805d2dc8803b08800205d901050105d901a005d95d16e43b0402040105,0x3b040204010506022296019f0b019e22966e04a2e01004010880019f08806e488020090004010508020880019f08806e208046488020090005010880019f08806e208050488020090005010601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d,0x962001cd841d05010601a1016a02010504020601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a1016a02010504020bb201a001019e0bb25d2dc83b04010bb28001a00bb2805d2dc8803b08800205d901050105d901a005d95d16e4,0x880019f08806e208046488020090005010880019f08806e208050488020090005010601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22]]
def b2:=[[0x1019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e016702010504020bb2019d01019b0bb25a2dc83804010bb280019d0bb2805a2dc8803808800205d901050105d9019d05d95a16e438040204010506022296019c0b019b22966b04a2e01504010880019c08806b4880200900040105080208,0x4010508020880019c08806b208043488020090005010880019c08806b20804d4880200900050106019e016706430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e0167020105040206019e016706430641040106019e0167182403012296019e,0x3012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e016702010504020bb2019d01019b0bb25a2dc83804010bb280019d0bb2805a2dc8803808800205d901050105d9019d05d95a16e438040204010506022296019c0b019b22966b04a2e01504010880019c08806b4880200900,0x6b488020090004010508020880019c08806b208043488020090005010880019c08806b20804d4880200900050106019e016706430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e0167020105040206019e016706430641040106019e01671824,0x19e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e016702010504020bb2019d01019b0bb25a2dc83804010bb280019d0bb2805a2dc8803808800205d901050105d9019d05d95a16e438040204010506022296019c0b019b22966b04a2e01504010880019c0880,0x880019c08806b488020090004010508020880019c08806b208043488020090005010880019c08806b20804d4880200900050106019e016706430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e0167020105040206019e016706430641040106,0x430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e016702010504020bb2019d01019b0bb25a2dc83804010bb280019d0bb2805a2dc8803808800205d901050105d9019d05d95a16e438040204010506022296019c0b019b22966b04a2e0150401,0x4a2e01504010880019f08806e488020090004010508020880019c08806b208043488020090005010880019c08806b20804d4880200900050106019e016706430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e0167020105040206019e016706,0x601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a1016a02010504020bb201a001019e0bb25d2dc83b04010bb28001a00bb2805d2dc8803b08800205d901050105d901a005d95d16e43b040204010506022296019f0b019e22966e,0xb019e22966e04a2e01504010880019f08806e488020090004010508020880019f08806e208046488020090005010880019f08806e208050488020090005010601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a1016a0201050402,0x6a02010504020601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a1016a02010504020bb201a001019e0bb25d2dc83b04010bb28001a00bb2805d2dc8803b08800205d901050105d901a005d95d16e43b040204010506022296019f,0x6022296019f0b019e22966e04a2e01504010880019f08806e488020090004010508020880019f08806e208046488020090005010880019f08806e208050488020090005010601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a101,0x5010601a1016a02010504020601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a1016a02010504020bb201a001019e0bb25d2dc83b04010bb28001a00bb2805d2dc8803b08800205d901050105d901a005d95d16e43b0402040105,0x3b040204010506022296019f0b019e22966e04a2e01504010880019f08806e488020090004010508020880019f08806e208046488020090005010880019f08806e208050488020090005010601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d,0x962001cd841d05010601a1016a02010504020601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22962001cd841d05010601a1016a02010504020bb201a001019e0bb25d2dc83b04010bb28001a00bb2805d2dc8803b08800205d901050105d901a005d95d16e4,0x880019f08806e208046488020090005010880019f08806e208050488020090005010601a1016a0646064404010601a1016a18240301229601a101019e22964f01cd841d0401229601a101019e22964f22]]
def b3:=[[0x9d01019a22964a0188d82204012296019d01019a22964a0188d82222961f050106019d016602010504020bb2019c01019a0bb2592dc83704010bb280019c0bb280592dc8803708800205d901050105d9019c05d95916e437040204010506020bb2019b05019a0bb26a2dc81f04010880019b08806a48801f0900040105080208,0x4010508020880019b08806a20804248801f090005010880019b08806a20804c48801f0900050106019d016606420640040106019d0166182303012296019d01019a22964a0188d82204012296019d01019a22964a0188d82222961f050106019d0166020105040206019d016606420640040106019d016618230301229601,0x182303012296019d01019a22964a0188d82204012296019d01019a22964a0188d82222961f050106019d016602010504020bb2019c01019a0bb2592dc83704010bb280019c0bb280592dc8803708800205d901050105d9019c05d95916e437040204010506020bb2019b05019a0bb26a2dc81f04010880019b08806a48801f09,0x8806a48801f090004010508020880019b08806a20804248801f090005010880019b08806a20804c48801f0900050106019d016606420640040106019d0166182303012296019d01019a22964a0188d82204012296019d01019a22964a0188d82222961f050106019d0166020105040206019d016606420640040106019d0166,0x40106019d0166182303012296019d01019a22964a0188d82204012296019d01019a22964a0188d82222961f050106019d016602010504020bb2019c01019a0bb2592dc83704010bb280019c0bb280592dc8803708800205d901050105d9019c05d95916e437040204010506020bb2019b05019a0bb26a2dc81f04010880019b,0x1f04010880019b08806a48801f090004010508020880019b08806a20804248801f090005010880019b08806a20804c48801f0900050106019d016606420640040106019d0166182303012296019d01019a22964a0188d82204012296019d01019a22964a0188d82222961f050106019d0166020105040206019d016606420640,0x9d016606420640040106019d0166182303012296019d01019a22964a0188d82204012296019d01019a22964a0188d82222961f050106019d016602010504020bb2019c01019a0bb2592dc83704010bb280019c0bb280592dc8803708800205d901050105d9019c05d95916e437040204010506020bb2019b05019a0bb26a2dc8,0x19d0bb26d2dc81f04010880019e08806d48801f090004010508020880019b08806a20804248801f090005010880019b08806a20804c48801f0900050106019d016606420640040106019d0166182303012296019d01019a22964a0188d82204012296019d01019a22964a0188d82222961f050106019d016602010504020601,0x2010504020601a001690645064304010601a0016918230301229601a001019d22964e01cd841c0401229601a001019d22964e22961f01cd841c05010601a0016902010504020bb2019f01019d0bb25c2dc83a04010bb280019f0bb2805c2dc8803a08800205d901050105d9019f05d95c16e43a040204010506020bb2019e05,0x6020bb2019e05019d0bb26d2dc81f04010880019e08806d48801f090004010508020880019e08806d20804548801f090005010880019e08806d20804f48801f090005010601a001690645064304010601a0016918230301229601a001019d22964e01cd841c0401229601a001019d22964e22961f01cd841c05010601a00169,0x5010601a0016902010504020601a001690645064304010601a0016918230301229601a001019d22964e01cd841c0401229601a001019d22964e22961f01cd841c05010601a0016902010504020bb2019f01019d0bb25c2dc83a04010bb280019f0bb2805c2dc8803a08800205d901050105d9019f05d95c16e43a0402040105,0xe43a040204010506020bb2019e05019d0bb26d2dc81f04010880019e08806d48801f090004010508020880019e08806d20804548801f090005010880019e08806d20804f48801f090005010601a001690645064304010601a0016918230301229601a001019d22964e01cd841c0401229601a001019d22964e22961f01cd841c,0x22961f01cd841c05010601a0016902010504020601a001690645064304010601a0016918230301229601a001019d22964e01cd841c0401229601a001019d22964e22961f01cd841c05010601a0016902010504020bb2019f01019d0bb25c2dc83a04010bb280019f0bb2805c2dc8803a08800205d901050105d9019f05d95c16,0xd9019f05d95c16e43a040204010506020bb2019e05019d0bb26d2dc81f04010880019e08806d48801f090004010508020880019e08806d20804548801f090005010880019e08806d20804f48801f090005010601a001690645064304010601a0016918230301229601a001019d22964e01cd841c0401229601a001019d22964e,0xa001019d22964e22961f01cd841c05010601a0016902010504020601a001690645064304010601a0016918230301229601a001019d22964e01cd841c0401229601a001019d22964e22961f01cd841c05010601a0016902010504020bb2019f01019d0bb25c2dc83a04010bb280019f0bb2805c2dc8803a08800205d901050105,0x880019e08806d20804548801f090005010880019e08806d20804f48801f090005010601a001690645064304010601a0016918230301229601a001019d22964e01cd841c0401229601]]
def b4:=[[0xb280019f0bb2805a2dc8803808800205d901050105d9019f05d95a16e4380402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010408020507022296019c0b019b22966b04a2e00f04010880019c08806b4880200900040105080204,0x9601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020c01a003019d026703620c4105010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020bb2019f01019b0bb25a2dc83804010b,0x1cd84801d08800205d901070120019e207b01c06206804108802024801d010007010408022296019d07019b2296620188d84106b4901d0501118b019d02019b118b6244ac4144ac20039a881d060105d9019e05d97b22966222965c0188d84106b4901d200207010c01a003019d026703620c4105010601a001671824030122,0x64104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020bb2019f01019b0bb25a2dc83804010bb280019f0bb2805a2dc8803808800205d901050105d9019f05d95a16e4380402040105060201b6a0019e01b6a07b08c5c06222968041,0x4d4880200900050101c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020601a001670643,0xd95a16e4380402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010408020507022296019c0b019b22966b04a2e00f04010880019c08806b488020090004010508020880019c08806b208043488020090005010880019c08806b2080,0x188d82322962005010601a0016702010504020c01a003019d026703620c4105010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020bb2019f01019b0bb25a2dc83804010bb280019f0bb2805a2dc8803808800205d901050105d9019f05,0x802024801d010007010408022296019d07019b2296620188d84106b4901d0501118b019d02019b118b6244ac4144ac20039a881d060105d9019e05d97b22966222965c0188d84106b4901d200207010c01a003019d026703620c4105010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b,0xd8230401229601a001019b22964b0188d82322962005010601a0016702010504020bb2019f01019b0bb25a2dc83804010bb280019f0bb2805a2dc8803808800205d901050105d9019f05d95a16e4380402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108,0x801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020601a001670643064104010601a0016718240301229601a001019b22964b0188,0x2296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010408020507022296019c0b019b22966b04a2e00f04010880019c08806b488020090004010508020880019c08806b208043488020090005010880019c08806b20804d4880200900050101c0019d01c06206804106803b08802024,0x26703620c4105010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020bb2019f01019b0bb25a2dc83804010bb280019f0bb2805a2dc8803808800205d901050105d9019f05d95a16e4380402040105060201b6a0019e01b6a07b08c5c062,0x4106b4901d0501118b019d02019b118b6244ac4144ac20039a881d060105d9019e05d97b22966222965c0188d84106b4901d200207010c01a003019d026703620c4105010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020c01a003019d,0xa0016702010504020bb2019f01019b0bb25a2dc83804010bb280019f0bb2805a2dc8803808800205d901050105d9019f05d95a16e4380402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010408022296019d07019b2296620188d8,0x901d200207010601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601,0x6804108802024801d010007010408020507022296019c0b019b22966b04a2e00f04010880019c08806b488020090004010508020880019c08806b208043488020090005010880019c08806b20804d4880200900050101c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4,0x964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020bb2019f01019b0bb25a2dc83804010bb280019f0bb2805a2dc8803808800205d901050105d9019f05d95a16e4380402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c062,0x881d060105d9019e05d97b22966222965c0188d84106b4901d200207010c01a003019d026703620c4105010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020c01a003019d026703620c4105010601a0016718240301229601a001019b22,0x80019f0bb2805a2dc8803808800205d901050105d9019f05d95a16e4380402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010408022296019d07019b2296620188d84106b4901d0501118b019d02019b118b6244ac4144ac20039a,0x1229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0016702010504020bb2019f01019b0bb25a2dc83804010bb2,0x880019c08806b208043488020090005010880019c08806b20804d4880200900050101c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a00167182403]]
def b5:=[[0xb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408020507022296019b0b019a22966a04a2e00f04010880019b08806a48801f0900040105080204,0x96019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020c019f03019c026603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010b,0x1cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c060105d9019d05d97a22966122965b0188d84006b4901c200207010c019f03019c026603610c40050106019f01661823030122,0x640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c06122968040,0x4c48801f0900050101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166020105040206019f01660642,0xd95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408020507022296019b0b019a22966a04a2e00f04010880019b08806a48801f090004010508020880019b08806a20804248801f090005010880019b08806a2080,0x188d82222961f050106019f016602010504020c019f03019c026603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05,0x801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c060105d9019d05d97a22966122965b0188d84006b4901c200207010c019f03019c026603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a,0xd82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008,0x801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166020105040206019f016606420640040106019f0166182303012296019f01019a22964a0188,0x2296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408020507022296019b0b019a22966a04a2e00f04010880019b08806a48801f090004010508020880019b08806a20804248801f090005010880019b08806a20804c48801f0900050101c0019c01c06106804006803a08801f24,0x26603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c061,0x4006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c060105d9019d05d97a22966122965b0188d84006b4901c200207010c019f03019c026603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020c019f03019c,0x9f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d8,0x901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166020105040206019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f05010601,0x6804008801f24801c010007010408020507022296019b0b019a22966a04a2e00f04010880019b08806a48801f090004010508020880019b08806a20804248801f090005010880019b08806a20804c48801f0900050101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4,0x964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c061,0x881c060105d9019d05d97a22966122965b0188d84006b4901c200207010c019f03019c026603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020c019f03019c026603610c40050106019f0166182303012296019f01019a22,0x80019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a,0x12296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166020105040206019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb2,0x880019b08806a20804248801f090005010880019b08806a20804c48801f0900050101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303]]
def b6:=[[0xb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408020507022296019b0b019a22966a04a2e01404010880019b08806a48801f0900040105080204,0x96019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020c019f03019c026603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010b,0x1cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c060105d9019d05d97a22966122965b0188d84006b4901c200207010c019f03019c026603610c40050106019f01661823030122,0x640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c06122968040,0x4c48801f0900050101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166020105040206019f01660642,0xd95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408020507022296019b0b019a22966a04a2e01404010880019b08806a48801f090004010508020880019b08806a20804248801f090005010880019b08806a2080,0x188d82222961f050106019f016602010504020c019f03019c026603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05,0x801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c060105d9019d05d97a22966122965b0188d84006b4901c200207010c019f03019c026603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a,0xd82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008,0x801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166020105040206019f016606420640040106019f0166182303012296019f01019a22964a0188,0x2296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408020507022296019b0b019a22966a04a2e01404010880019b08806a48801f090004010508020880019b08806a20804248801f090005010880019b08806a20804c48801f0900050101c0019c01c06106804006803a08801f24,0x26603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c061,0x4006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c060105d9019d05d97a22966122965b0188d84006b4901c200207010c019f03019c026603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020c019f03019c,0x9f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d8,0x901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166020105040206019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f05010601,0x6804008801f24801c010007010408020507022296019b0b019a22966a04a2e01404010880019b08806a48801f090004010508020880019b08806a20804248801f090005010880019b08806a20804c48801f0900050101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4,0x964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb280019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c061,0x881c060105d9019d05d97a22966122965b0188d84006b4901c200207010c019f03019c026603610c40050106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020c019f03019c026603610c40050106019f0166182303012296019f01019a22,0x80019e0bb280592dc8803708800205d901050105d9019e05d95916e4370402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a,0x12296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166020105040206019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f016602010504020bb2019e01019a0bb2592dc83704010bb2,0x880019b08806a20804248801f090005010880019b08806a20804c48801f0900050101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303]]
def b7:=[[0xbb280019d0bb280582dc8803608800205d901050105d9019d05d95816e4360402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d901070120019c207901c06006803f08801e24801b010007010408020507020bb2019a0501990bb2692dc81e04010880019a08806948801e0900040105080204,0x2296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e016502010504020c019e03019b026503600c3f050106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e016502010504020bb2019d0101990bb2582dc8360401,0x3f01cd84801b08800205d901070120019c207901c06006803f08801e24801b010007010408022296019b0701992296600188d83f06b4901b0501118b019b020199118b6044ac3f44ac1e039a881b060105d9019c05d97922966022965a0188d83f06b4901b200207010c019e03019b026503600c3f050106019e016518220301,0x41063f040106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e016502010504020bb2019d0101990bb2582dc83604010bb280019d0bb280582dc8803608800205d901050105d9019d05d95816e4360402040105060201b6a0019c01b6a07908c5c060229680,0x804b48801e0900050101c0019b01c06006803f06803908801e24801b0100070105d9019c05d97922966022965a0188d83f06b4901b2002070106019e01650641063f040106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e0165020105040206019e016506,0x9d05d95816e4360402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d901070120019c207901c06006803f08801e24801b010007010408020507020bb2019a0501990bb2692dc81e04010880019a08806948801e090004010508020880019a08806920804148801e090005010880019a08806920,0x96490188d82122961e050106019e016502010504020c019e03019b026503600c3f050106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e016502010504020bb2019d0101990bb2582dc83604010bb280019d0bb280582dc8803608800205d901050105d901,0x3f08801e24801b010007010408022296019b0701992296600188d83f06b4901b0501118b019b020199118b6044ac3f44ac1e039a881b060105d9019c05d97922966022965a0188d83f06b4901b200207010c019e03019b026503600c3f050106019e0165182203012296019e0101992296490188d82104012296019e01019922,0x188d82104012296019e0101992296490188d82122961e050106019e016502010504020bb2019d0101990bb2582dc83604010bb280019d0bb280582dc8803608800205d901050105d9019d05d95816e4360402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d901070120019c207901c0600680,0x1e24801b0100070105d9019c05d97922966022965a0188d83f06b4901b2002070106019e01650641063f040106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e0165020105040206019e01650641063f040106019e0165182203012296019e010199229649,0xc5c0602296803f01cd84801b08800205d901070120019c207901c06006803f08801e24801b010007010408020507020bb2019a0501990bb2692dc81e04010880019a08806948801e090004010508020880019a08806920804148801e090005010880019a08806920804b48801e0900050101c0019b01c06006803f0680390880,0x3019b026503600c3f050106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e016502010504020bb2019d0101990bb2582dc83604010bb280019d0bb280582dc8803608800205d901050105d9019d05d95816e4360402040105060201b6a0019c01b6a07908,0x188d83f06b4901b0501118b019b020199118b6044ac3f44ac1e039a881b060105d9019c05d97922966022965a0188d83f06b4901b200207010c019e03019b026503600c3f050106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e016502010504020c019e,0x106019e016502010504020bb2019d0101990bb2582dc83604010bb280019d0bb280582dc8803608800205d901050105d9019d05d95816e4360402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d901070120019c207901c06006803f08801e24801b010007010408022296019b070199229660,0x3f06b4901b2002070106019e01650641063f040106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e0165020105040206019e01650641063f040106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e05,0x7901c06006803f08801e24801b010007010408020507020bb2019a0501990bb2692dc81e04010880019a08806948801e090004010508020880019a08806920804148801e090005010880019a08806920804b48801e0900050101c0019b01c06006803f06803908801e24801b0100070105d9019c05d97922966022965a0188d8,0x101992296490188d82104012296019e0101992296490188d82122961e050106019e016502010504020bb2019d0101990bb2582dc83604010bb280019d0bb280582dc8803608800205d901050105d9019d05d95816e4360402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d901070120019c20,0xac1e039a881b060105d9019c05d97922966022965a0188d83f06b4901b200207010c019e03019b026503600c3f050106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e016502010504020c019e03019b026503600c3f050106019e0165182203012296019e,0x4010bb280019d0bb280582dc8803608800205d901050105d9019d05d95816e4360402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d901070120019c207901c06006803f08801e24801b010007010408022296019b0701992296600188d83f06b4901b0501118b019b020199118b6044ac3f44,0x65182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e0165020105040206019e01650641063f040106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e016502010504020bb2019d0101990bb2582dc836,0x880019a08806920804148801e090005010880019a08806920804b48801e0900050101c0019b01c06006803f06803908801e24801b0100070105d9019c05d97922966022965a0188d83f06b4901b2002070106019e01650641063f040106019e01]]
def b8:=[[0x10bb2019e01019c0bb25c44ac3104010bb280019e0bb2805c44ac803108800205d901050105d9019e05d95c229631040204010506022296019d0b019c22966c04a2e01004010880019d08806c4880210900040105080206018a0403030003130006018404030300031300060185040303000313000601850403030003130022,0x210900040105080206018a040303000313000880019d08806c2080444880210900050151019d516c02c44e0102040106019f016806440642040106019f0168182503012296019f01019c22964c0188d82404012296019f01019c22964c0188d824229621050106019f0168020105040205d9019e05d95c16e43c229631040205,0xd82404012296019f01019c22964c0188d824229621050106019f0168020105040205d9019e05d95c16e43c229631040205010bb2019e01019c0bb25c44ac3104010bb280019e0bb2805c44ac803108800205d901050105d9019e05d95c229631040204010506022296019d0b019c22966c04a2e01004010880019d08806c4880,0x9e05d95c229631040204010506022296019d0b019c22966c04a2e01004010880019d08806c4880210900040105080206018a04030300031300060184040303000313000880019d08806c2080444880210900050151019d516c02c44e0102040106019f016806440642040106019f0168182503012296019f01019c22964c0188,0x2c44e0102040106019f016806440642040106019f0168182503012296019f01019c22964c0188d82404012296019f01019c22964c0188d824229621050106019f0168020105040205d9019e05d95c16e43c229631040205010bb2019e01019c0bb25c44ac3104010bb280019e0bb2805c44ac803108800205d901050105d901,0x16e43c229631040205010bb2019e01019c0bb25c44ac3104010bb280019e0bb2805c44ac803108800205d901050105d9019e05d95c229631040204010506022296019d0b019c22966c04a2e01004010880019d08806c4880210900040105080206018a040303000313000880019d08806c2080444880210900050151019d516c,0x900040105080206018d04030300031300060187040303000313000880019d08806c2080444880210900050151019d516c02c44e0102040106019f016806440642040106019f0168182503012296019f01019c22964c0188d82404012296019f01019c22964c0188d824229621050106019f0168020105040205d9019e05d95c,0x240401229601a201019f22964f0188d82422962105010601a2016b020105040205d901a105d95f16e43f229634040205010bb201a101019f0bb25f44ac3404010bb28001a10bb2805f44ac803408800205d901050105d901a105d95f22963404020401050602229601a00b019f22966f04a2e0100401088001a008806f488021,0x205d901050105d901a105d95f22963404020401050602229601a00b019f22966f04a2e0100401088001a008806f4880210900040105080206018d04030300031300088001a008806f208047488021090005015101a0516f02c451010204010601a2016b0647064504010601a2016b18250301229601a201019f22964f0188d8,0x90005015101a0516f02c451010204010601a2016b0647064504010601a2016b18250301229601a201019f22964f0188d8240401229601a201019f22964f0188d82422962105010601a2016b020105040205d901a105d95f16e43f229634040205010bb201a101019f0bb25f44ac3404010bb28001a10bb2805f44ac80340880,0xe43f229634040205010bb201a101019f0bb25f44ac3404010bb28001a10bb2805f44ac803408800205d901050105d901a105d95f22963404020401050602229601a00b019f22966f04a2e0100401088001a008806f4880210900040105080206018d0403030003130006018704030300031300088001a008806f208047488021,0x8001a008806f4880210900040105080206018d04030300031300088001a008806f208047488021090005015101a0516f02c451010204010601a2016b0647064504010601a2016b18250301229601a201019f22964f0188d8240401229601a201019f22964f0188d82422962105010601a2016b020105040205d901a105d95f16,0x1019f22964f0188d8240401229601a201019f22964f0188d82422962105010601a2016b020105040205d901a105d95f16e43f229634040205010bb201a101019f0bb25f44ac3404010bb28001a10bb2805f44ac803408800205d901050105d901a105d95f22963404020401050602229601a00b019f22966f04a2e010040108,0x30003130006018704030300031300060185040303000313000601850403030003130006018504030300031300060185040303000313000601840403030003130006018404030300031300088001a008806f208047488021090005015101a0516f02c451010204010601a2016b0647064504010601a2016b18250301229601a2,0x60188040303000313000601880403030003130006018804030300031300060188040303000313000601870403]]
def b9:=[[0x2024801d010007010408022296019d07019b2296620188d84106b4901d0501118b019d02019b118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d100205010507022296019c0b019b22966b04a2e01004010880019c08806b4880200900040105080206018904030300031300060183040303000313003c,0x40205d9019f05d95b16e43b22963101cd8413040206010bb2019f01019b0bb25b44ac3004010bb280019f0bb2805b44ac8031039a88801308800205d901060105d9019f05d95b22963101cd84130402050105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c0620680410880,0x200900050151019c516b02c44d0102040101c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964c22962001cd841d05010601a00167020105,0x24801d010007010408022296019d07019b2296620188d84106b4901d0501118b019d02019b118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d100205010507022296019c0b019b22966b04a2e01004010880019c08806b48802009000401050802060189040303000313000880019c08806b2080434880,0x205d9019f05d95b16e43b22963101cd8413040206010bb2019f01019b0bb25b44ac3004010bb280019f0bb2805b44ac8031039a88801308800205d901060105d9019f05d95b22963101cd84130402050105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c062068041088020,0x900050151019c516b02c44d0102040101c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964c22962001cd841d05010601a0016702010504,0x96019d07019b2296620188d84106b4901d0501118b019d02019b118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d100205010507022296019c0b019b22966b04a2e01004010880019c08806b4880200900040105080206018904030300031300060183040303000313000880019c08806b208043488020,0x22963101cd8413040206010bb2019f01019b0bb25b44ac3004010bb280019f0bb2805b44ac8031039a88801308800205d901060105d9019f05d95b22963101cd84130402050105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d0100070104080222,0x4d0102040101c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964c22962001cd841d05010601a00167020105040205d9019f05d95b16e43b,0x19d07019b2296620188d84106b4901d0501118b019d02019b118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d100205010507022296019c0b019b22966b04a2e01004010880019c08806b48802009000401050802060189040303000313000880019c08806b2080434880200900050151019c516b02c4,0x963101cd8413040206010bb2019f01019b0bb25b44ac3004010bb280019f0bb2805b44ac8031039a88801308800205d901060105d9019f05d95b22963101cd84130402050105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010408022296,0x102040101c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964c22962001cd841d05010601a00167020105040205d9019f05d95b16e43b22,0x4206b4901d0501118b019e02019c118b6344ac4244ac20039a881d0601118b019e118b6344ac42039a881d100205010507022296019d0b019c22966c04a2e01004010880019d08806c4880200900040105080206018a04030300031300060184040303000313000880019c08806b2080434880200900050151019c516b02c44d,0x680644064204010601a0016818240301229601a001019c22964c0188d8230401229601a001019c22964c0188d82322962005010601a00168020105040201b6a0019f01b6a07c08c5c0632296804201cd84801d08800205d901070120019f207c01c06306804208802024801d010007010408022296019e07019c2296630188d8,0x507022296019d0b019c22966c04a2e01004010880019d08806c4880200900040105080206018a040303000313000880019d08806c2080444880200900050151019d516c02c44e01020401118b019e118b63118b5d118b5b44ac42039a881d1002070105d9019f05d97c22966322965d0188d84206b4901d200207010601a001,0x962005010601a00168020105040201b6a0019f01b6a07c08c5c0632296804201cd84801d08800205d901070120019f207c01c06306804208802024801d010007010408022296019e07019c2296630188d84206b4901d0501118b019e02019c118b6344ac4244ac20039a881d0601118b019e118b6344ac42039a881d10020501,0x80019d08806c2080444880200900050151019d516c02c44e01020401118b019e118b63118b5d118b5b44ac42039a881d1002070105d9019f05d97c22966322965d0188d84206b4901d200207010601a001680644064204010601a0016818240301229601a001019c22964c0188d8230401229601a001019c22964c0188d82322,0x2024801d010007010408022296019e07019c2296630188d84206b4901d0501118b019e02019c118b6344ac4244ac20039a881d0601118b019e118b6344ac42039a881d100205010507022296019d0b019c22966c04a2e01004010880019d08806c4880200900040105080206018a040303000313000601840403030003130008,0xd97c22966322965d0188d84206b4901d200207010601a001680644064204010601a0016818240301229601a001019c22964c0188d8230401229601a001019c22964c0188d82322962005010601a00168020105040201b6a0019f01b6a07c08c5c0632296804201cd84801d08800205d901070120019f207c01c0630680420880,0x39a881d0601118b019e118b6344ac42039a881d100205010507022296019d0b019c22966c04a2e01004010880019d08806c4880200900040105080206018a040303000313000880019d08806c2080444880200900050151019d516c02c44e01020401118b019e118b63118b5d118b5b44ac42039a881d1002070105d9019f05,0x22964c0188d8230401229601a001019c22964c0188d82322962005010601a00168020105040201b6a0019f01b6a07c08c5c0632296804201cd84801d08800205d901070120019f207c01c06306804208802024801d010007010408022296019e07019c2296630188d84206b4901d0501118b019e02019c118b6344ac4244ac20,0x5080206018a04030300031300060184040303000313000880019d08806c2080444880200900050151019d516c02c44e01020401118b019e118b63118b5d118b5b44ac42039a881d1002070105d9019f05d97c22966322965d0188d84206b4901d200207010601a001680644064204010601a0016818240301229601a001019c,0x313000880019d08806c2080444880200900050151019d516c02c44e0102040106019e016806440642040106019e0168182403012296019e01019c22964c0188d82304012296019e01019c22964c0188d823229620050106019e016802010504022296019d0b019c22966c04a2e01004010880019d08806c48802009000401,0x806c2080444880200900050151019d516c02c44e0102040106019e016806440642040106019e0168182403012296019e01019c22964c0188d82304012296019e01019c22964c0188d823229620050106019e016802010504022296019d0b019c22966c04a2e01004010880019d08806c4880200900040105080206018a040303,0x4e0102040106019e016806440642040106019e0168182403012296019e01019c22964c0188d82304012296019e01019c22964c0188d823229620050106019e016802010504022296019d0b019c22966c04a2e01004010880019d08806c4880200900040105080206018a04030300031300060184040303000313000880019d08,0x6806440642040106019e0168182403012296019e01019c22964c0188d82304012296019e01019c22964c0188d823229620050106019e016802010504022296019d0b019c22966c04a2e01004010880019d08806c4880200900040105080206018a040303000313000880019d08806c2080444880200900050151019d516c02c4,0x8b01a002019e118b6544ac4444ac20039a881d0601118b01a0118b6544ac44039a881d100205010507022296019f0b019e22966e04a2e01004010880019f08806e4880200900040105080206018c04030300031300060186040303000313000880019d08806c2080444880200900050151019d516c02c44e0102040106019e01,0x5e44ac3304010bb28001a20bb2805e44ac8034039a88801308800205d901060105d901a205d95e22963401cd84130402050105060201b6a001a101b6a07e08c5c0652296804401cd84801d08800205d90107012001a1207e01c06506804408802024801d01000701040802229601a007019e2296650188d84406b4901d050111,0x803e08802024801d0100070105d901a105d97e22966522965f0188d84406b4901d200207010601a3016a0646064404010601a3016a18240301229601a301019e22964e0188d8230401229601a301019e22964e0188d82322962005010601a3016a020105040205d901a205d95e16e43e229633040205010bb201a201019e0bb2,0x501118b01a002019e118b6544ac4444ac20039a881d0601118b01a0118b6544ac44039a881d100205010507022296019f0b019e22966e04a2e01004010880019f08806e4880200900040105080206018c040303000313000880019f08806e2080464880200900050151019f516e02c4500102040101c001a001c06506804406,0x9e0bb25e44ac3304010bb28001a20bb2805e44ac8034039a88801308800205d901060105d901a205d95e22963401cd84130402050105060201b6a001a101b6a07e08c5c0652296804401cd84801d08800205d90107012001a1207e01c06506804408802024801d01000701040802229601a007019e2296650188d84406b4901d,0x804406803e08802024801d0100070105d901a105d97e22966522965f0188d84406b4901d200207010601a3016a0646064404010601a3016a18240301229601a301019e22964e0188d8230401229601a301019e22964e0188d82322962005010601a3016a020105040205d901a205d95e16e43e229633040205010bb201a20101,0x19e118b6544ac4444ac20039a881d0601118b01a0118b6544ac44039a881d100205010507022296019f0b019e22966e04a2e01004010880019f08806e4880200900040105080206018c04030300031300060186040303000313000880019f08806e2080464880200900050151019f516e02c4500102040101c001a001c06506,0x4010bb28001a20bb2805e44ac8034039a88801308800205d901060105d901a205d95e22963401cd84130402050105060201b6a001a101b6a07e08c5c0652296804401cd84801d08800205d90107012001a1207e01c06506804408802024801d01000701040802229601a007019e2296650188d84406b4901d0501118b01a002,0x2024801d0100070105d901a105d97e22966522965f0188d84406b4901d200207010601a3016a0646064404010601a3016a18240301229601a301019e22964e0188d8230401229601a301019e22964e0188d82322962005010601a3016a020105040205d901a205d95e16e43e229633040205010bb201a201019e0bb25e44ac33,0x1a002019e118b6544ac4444ac20039a881d0601118b01a0118b6544ac44039a881d100205010507022296019f0b019e22966e04a2e01004010880019f08806e4880200900040105080206018c040303000313000880019f08806e2080464880200900050151019f516e02c4500102040101c001a001c06506804406803e0880,0x44ac3304010bb28001a20bb2805e44ac8034039a88801308800205d901060105d901a205d95e22963401cd84130402050105060201b6a001a101b6a07e08c5c0652296804401cd84801d08800205d90107012001a1207e01c06506804408802024801d01000701040802229601a007019e2296650188d84406b4901d0501118b,0x3e08802024801d0100070105d901a105d97e22966522965f0188d84406b4901d200207010601a3016a0646064404010601a3016a18240301229601a301019e22964e0188d8230401229601a301019e22964e0188d82322962005010601a3016a020105040205d901a205d95e16e43e229633040205010bb201a201019e0bb25e,0xcd841d0401229601a101019f22965022962001cd841d05010601a1016b0201050402229601a00b019f22966f04a2e0100401088001a008806f4880200900040105080206018d04030300031300060187040303000313000880019f08806e2080464880200900050151019f516e02c4500102040101c001a001c0650680440680,0x1019f22965022962001cd841d05010601a1016b0201050402229601a00b019f22966f04a2e0100401088001a008806f4880200900040105080206018d04030300031300088001a008806f208047488020090005015101a0516f02c451010204010601a1016b0647064504010601a1016b18240301229601a101019f22965001,0x6b0201050402229601a00b019f22966f04a2e0100401088001a008806f4880200900040105080206018d0403030003130006018704030300031300088001a008806f208047488020090005015101a0516f02c451010204010601a1016b0647064504010601a1016b18240301229601a101019f22965001cd841d0401229601a1,0xa00b019f22966f04a2e0100401088001a008806f4880200900040105080206018d04030300031300088001a008806f208047488020090005015101a0516f02c451010204010601a1016b0647064504010601a1016b18240301229601a101019f22965001cd841d0401229601a101019f22965022962001cd841d05010601a101,0x6f4880200900040105080206018d0403030003130006018704030300031300088001a008806f208047488020090005015101a0516f02c451010204010601a1016b0647064504010601a1016b18240301229601a101019f22965001cd841d0401229601a101019f22965022962001cd841d05010601a1016b0201050402229601,0x80206018d04030300031300088001a008806f208047488020090005015101a0516f02c451010204010601a1016b0647064504010601a1016b18240301229601a101019f22965001cd841d0401229601a101019f22965022962001cd841d05010601a1016b0201050402229601a00b019f22966f04a2e0100401088001a00880,0x31300088001a008806f208047488020090005015101a0516f02c451010204010601a1016b0647064504010601a1016b18240301229601a101019f22965001cd841d0401229601a101019f22965022962001cd841d05010601a1016b0201050402229601a00b019f22966f04a2e0100401088001a008806f4880200900040105,0x15101a0516f02c451010204010601a1016b0647064504010601a1016b18240301229601a101019f22965001cd841d0401229601a101019f22965022962001cd841d05010601a1016b0201050402229601a00b019f22966f04a2e0100401088001a008806f4880200900040105080206018d0403030003130006018704030300,0x10204010601a1016b0647064504010601a1016b18240301229601a101019f22965001cd841d0401229601a101019f22965022962001cd841d05010601a1016b0201050402229601a00b019f22966f04a2e0100401088001a008806f4880200900040105080206018d04030300031300088001a008806f208047488020090005,0x88001a008806f208047488020090005015101a0516f02c451]]
def b10:=[[0x9d0bb2805b44ac803008800205d901050105d9019d05d95b229630040204010506022296019c0b019b22966b04a2e01504010880019c08806b4880200900040105080206018904030300031300060183040303000313000601870403030003130006018704030300031300060184040303000313000601840403030003130024,0x19c08806b2080434880200900050151019c516b02c44d0102040106019e016706430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e0167020105040205d9019d05d95b16e43b229630040205010bb2019d01019b0bb25b44ac3004010bb28001,0x20050106019e0167020105040205d9019d05d95b16e43b229630040205010bb2019d01019b0bb25b44ac3004010bb280019d0bb2805b44ac803008800205d901050105d9019d05d95b229630040204010506022296019c0b019b22966b04a2e01504010880019c08806b48802009000401050802060189040303000313000880,0x9b22966b04a2e01504010880019c08806b4880200900040105080206018904030300031300060183040303000313000880019c08806b2080434880200900050151019c516b02c44d0102040106019e016706430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d8232296,0x9e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e0167020105040205d9019d05d95b16e43b229630040205010bb2019d01019b0bb25b44ac3004010bb280019d0bb2805b44ac803008800205d901050105d9019d05d95b229630040204010506022296019c0b01,0x44ac3004010bb280019d0bb2805b44ac803008800205d901050105d9019d05d95b229630040204010506022296019c0b019b22966b04a2e01504010880019c08806b48802009000401050802060189040303000313000880019c08806b2080434880200900050151019c516b02c44d0102040106019e01670643064104010601,0x40303000313000880019c08806b2080434880200900050151019c516b02c44d0102040106019e016706430641040106019e0167182403012296019e01019b22964b0188d82304012296019e01019b22964b0188d823229620050106019e0167020105040205d9019d05d95b16e43b229630040205010bb2019d01019b0bb25b,0x5010601a1016a020105040205d901a005d95e16e43e229633040205010bb201a001019e0bb25e44ac3304010bb28001a00bb2805e44ac803308800205d901050105d901a005d95e229633040204010506022296019f0b019e22966e04a2e01504010880019f08806e4880200900040105080206018c04030300031300060186,0x506022296019f0b019e22966e04a2e01504010880019f08806e4880200900040105080206018c040303000313000880019f08806e2080464880200900050151019f516e02c450010204010601a1016a0646064404010601a1016a18240301229601a101019e22964e0188d8230401229601a101019e22964e0188d823229620,0x6a0646064404010601a1016a18240301229601a101019e22964e0188d8230401229601a101019e22964e0188d82322962005010601a1016a020105040205d901a005d95e16e43e229633040205010bb201a001019e0bb25e44ac3304010bb28001a00bb2805e44ac803308800205d901050105d901a005d95e22963304020401,0xac3304010bb28001a00bb2805e44ac803308800205d901050105d901a005d95e229633040204010506022296019f0b019e22966e04a2e01504010880019f08806e4880200900040105080206018c04030300031300060186040303000313000880019f08806e2080464880200900050151019f516e02c450010204010601a101,0x303000313000880019f08806e2080464880200900050151019f516e02c450010204010601a1016a0646064404010601a1016a18240301229601a101019e22964e0188d8230401229601a101019e22964e0188d82322962005010601a1016a020105040205d901a005d95e16e43e229633040205010bb201a001019e0bb25e44,0x964e0188d82322962005010601a1016a020105040205d901a005d95e16e43e229633040205010bb201a001019e0bb25e44ac3304010bb28001a00bb2805e44ac803308800205d901050105d901a005d95e229633040204010506022296019f0b019e22966e04a2e01504010880019f08806e4880200900040105080206018c04,0x30003130006018404030300031300060184040303000313000601840403030003130006018304030300031300060183040303000313000880019f08806e2080464880200900050151019f516e02c450010204010601a1016a0646064404010601a1016a18240301229601a101019e22964e0188d8230401229601a101019e22,0x601870403030003130006018704030300031300060187040303000313000601870403030003130006018604030300031300060186040303000313000601840403]]
def b11:=[[0x801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507020bb2019b05019a0bb26a2dc81f04010880019b08806a48801f0900040105080206018804030300031300060182040303000313003c,0x2222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008,0x13000880019b08806a20804248801f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d8,0x120019d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507020bb2019b05019a0bb26a2dc81f04010880019b08806a48801f090004010508020601880403030003,0x2296019f01019a22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d90107,0x300031300060182040303000313000880019b08806a20804248801f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d8220401,0xd901070120019d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507020bb2019b05019a0bb26a2dc81f04010880019b08806a48801f090004010508020601880403,0x2204012296019f01019a22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205,0x1f09000401050802060188040303000313000880019b08806a20804248801f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d8,0x2296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507020bb2019b05019a0bb26a2dc81f04010880019b08806a4880,0x2296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c061,0x6b48801f0900040105080206018904030300031300060183040303000313000880019b08806a20804248801f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f016618230301,0xc5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010408022296019d07019b2296620188d84106b4901c0501118b019d02019b118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c100205010507020bb2019c05019b0bb26b2dc81f04010880019c0880,0x1020401118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019b22964b0188d82204012296019f01019b22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08,0x19d07019b2296620188d84106b4901c0501118b019d02019b118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c100205010507020bb2019c05019b0bb26b2dc81f04010880019c08806b48801f09000401050802060189040303000313000880019c08806b20804348801f0900050151019c516b02c44d,0xb4901c2002070106019f016706430641040106019f0167182303012296019f01019b22964b0188d82204012296019f01019b22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010408022296,0x5010507020bb2019c05019b0bb26b2dc81f04010880019c08806b48801f0900040105080206018904030300031300060183040303000313000880019c08806b20804348801f0900050151019c516b02c44d01020401118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106,0x2222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010408022296019d07019b2296620188d84106b4901c0501118b019d02019b118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c1002,0x880019c08806b20804348801f0900050151019c516b02c44d01020401118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019b22964b0188d82204012296019f01019b22964b0188d8,0x20019e207b01c06206804108801f24801c010007010408022296019d07019b2296620188d84106b4901c0501118b019d02019b118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c100205010507020bb2019c05019b0bb26b2dc81f04010880019c08806b48801f09000401050802060189040303000313,0x39a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019b22964b0188d82204012296019f01019b22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d9010701,0x4012296019d01019b22964b0188d82222961f050106019d016702010504020bb2019c05019b0bb26b2dc81f04010880019c08806b48801f0900040105080206018904030300031300060183040303000313000880019c08806b20804348801f0900050151019c516b02c44d01020401118b019d118b62118b5c118b5a44ac41,0x9b22964b0188d82222961f050106019d016702010504020bb2019c05019b0bb26b2dc81f04010880019c08806b48801f09000401050802060189040303000313000880019c08806b20804348801f0900050151019c516b02c44d0102040106019d016706430641040106019d0167182303012296019d01019b22964b0188d822,0x2010504020bb2019c05019b0bb26b2dc81f04010880019c08806b48801f0900040105080206018904030300031300060183040303000313000880019c08806b20804348801f0900050151019c516b02c44d0102040106019d016706430641040106019d0167182303012296019d01019b22964b0188d82204012296019d0101,0x9c05019b0bb26b2dc81f04010880019c08806b48801f09000401050802060189040303000313000880019c08806b20804348801f0900050151019c516b02c44d0102040106019d016706430641040106019d0167182303012296019d01019b22964b0188d82204012296019d01019b22964b0188d82222961f050106019d0167,0x6d48801f0900040105080206018b04030300031300060185040303000313000880019c08806b20804348801f0900050151019c516b02c44d0102040106019d016706430641040106019d0167182303012296019d01019b22964b0188d82204012296019d01019b22964b0188d82222961f050106019d016702010504020bb201,0x964e01cd841c0401229601a001019d22964e22961f01cd841c05010601a00169020105040205d9019f05d95d16e43d229632040205010bb2019f01019d0bb25d44ac3204010bb280019f0bb2805d44ac803208800205d901050105d9019f05d95d229632040204010506020bb2019e05019d0bb26d2dc81f04010880019e0880,0x44ac803208800205d901050105d9019f05d95d229632040204010506020bb2019e05019d0bb26d2dc81f04010880019e08806d48801f0900040105080206018b040303000313000880019e08806d20804548801f0900050151019e516d02c44f010204010601a001690645064304010601a0016918230301229601a001019d22,0x20804548801f0900050151019e516d02c44f010204010601a001690645064304010601a0016918230301229601a001019d22964e01cd841c0401229601a001019d22964e22961f01cd841c05010601a00169020105040205d9019f05d95d16e43d229632040205010bb2019f01019d0bb25d44ac3204010bb280019f0bb2805d,0xd9019f05d95d16e43d229632040205010bb2019f01019d0bb25d44ac3204010bb280019f0bb2805d44ac803208800205d901050105d9019f05d95d229632040204010506020bb2019e05019d0bb26d2dc81f04010880019e08806d48801f0900040105080206018b04030300031300060185040303000313000880019e08806d,0x6d2dc81f04010880019e08806d48801f0900040105080206018b040303000313000880019e08806d20804548801f0900050151019e516d02c44f010204010601a001690645064304010601a0016918230301229601a001019d22964e01cd841c0401229601a001019d22964e22961f01cd841c05010601a00169020105040205,0x18230301229601a001019d22964e01cd841c0401229601a001019d22964e22961f01cd841c05010601a00169020105040205d9019f05d95d16e43d229632040205010bb2019f01019d0bb25d44ac3204010bb280019f0bb2805d44ac803208800205d901050105d9019f05d95d229632040204010506020bb2019e05019d0bb2,0x401229601a001019e22964f22961f01cd841c05010601a0016a02010504020bb2019f05019e0bb26e2dc81f04010880019f08806e48801f0900040105080206018c04030300031300060186040303000313000880019e08806d20804548801f0900050151019e516d02c44f010204010601a001690645064304010601a00169,0x9e22964f22961f01cd841c05010601a0016a02010504020bb2019f05019e0bb26e2dc81f04010880019f08806e48801f0900040105080206018c040303000313000880019f08806e20804648801f0900050151019f516e02c450010204010601a0016a0646064404010601a0016a18230301229601a001019e22964f01cd841c,0x2010504020bb2019f05019e0bb26e2dc81f04010880019f08806e48801f0900040105080206018c04030300031300060186040303000313000880019f08806e20804648801f0900050151019f516e02c450010204010601a0016a0646064404010601a0016a18230301229601a001019e22964f01cd841c0401229601a00101,0x9f05019e0bb26e2dc81f04010880019f08806e48801f0900040105080206018c040303000313000880019f08806e20804648801f0900050151019f516e02c450010204010601a0016a0646064404010601a0016a18230301229601a001019e22964f01cd841c0401229601a001019e22964f22961f01cd841c05010601a0016a,0x6e48801f0900040105080206018c04030300031300060186040303000313000880019f08806e20804648801f0900050151019f516e02c450010204010601a0016a0646064404010601a0016a18230301229601a001019e22964f01cd841c0401229601a001019e22964f22961f01cd841c05010601a0016a02010504020bb201,0x5080206018c040303000313000880019f08806e20804648801f0900050151019f516e02c450010204010601a0016a0646064404010601a0016a18230301229601a001019e22964f01cd841c0401229601a001019e22964f22961f01cd841c05010601a0016a02010504020bb2019f05019e0bb26e2dc81f04010880019f0880,0x3000313000880019f08806e20804648801f0900050151019f516e02c450010204010601a0016a0646064404010601a0016a18230301229601a001019e22964f01cd841c0401229601a001019e22964f22961f01cd841c05010601a0016a02010504020bb2019f05019e0bb26e2dc81f04010880019f08806e48801f09000401,0x900050151019f516e02c450010204010601a0016a0646064404010601a0016a18230301229601a001019e22964f01cd841c0401229601a001019e22964f22961f01cd841c05010601a0016a02010504020bb2019f05019e0bb26e2dc81f04010880019f08806e48801f0900040105080206018c040303000313000601860403,0x6e02c450010204010601a0016a0646064404010601a0016a18230301229601a001019e22964f01cd841c0401229601a001019e22964f22961f01cd841c05010601a0016a02010504020bb2019f05019e0bb26e2dc81f04010880019f08806e48801f0900040105080206018c040303000313000880019f08806e20804648801f,0x880019f08806e20804648801f0900050151019f51]]
def b12:=[[0x620188d84106b4901d0501118b019d02019b118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d100205010507022296019c0b019b22966b04a2e00f04010880019c08806b488020090004010508020601890403030003130006018304030300031300060184040303000313000601840403030003130012,0xd95b16e43b229630040205010bb2019f01019b0bb25b44ac3004010bb280019f0bb2805b44ac803008800205d901050105d9019f05d95b2296300402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010408022296019d07019b2296,0x9c516b02c44d0102040101c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a00167020105040205d9019f05,0x408022296019d07019b2296620188d84106b4901d0501118b019d02019b118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d100205010507022296019c0b019b22966b04a2e00f04010880019c08806b48802009000401050802060189040303000313000880019c08806b208043488020090005015101,0x167020105040205d9019f05d95b16e43b229630040205010bb2019f01019b0bb25b44ac3004010bb280019f0bb2805b44ac803008800205d901050105d9019f05d95b2296300402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d01000701,0x2080434880200900050151019c516b02c44d0102040101c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d82322962005010601a0,0x7010408022296019d07019b2296620188d84106b4901d0501118b019d02019b118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d100205010507022296019c0b019b22966b04a2e00f04010880019c08806b4880200900040105080206018904030300031300060183040303000313000880019c08806b,0x1a00167020105040205d9019f05d95b16e43b229630040205010bb2019f01019b0bb25b44ac3004010bb280019f0bb2805b44ac803008800205d901050105d9019f05d95b2296300402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d0100,0x806b2080434880200900050151019c516b02c44d0102040101c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22964b0188d823229620050106,0x6206804108802024801d010007010408022296019d07019b2296620188d84106b4901d0501118b019d02019b118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d100205010507022296019c0b019b22966b04a2e00f04010880019c08806b48802009000401050802060189040303000313000880019c08,0x964b0188d82322962005010601a00167020105040205d9019f05d95b16e43b229630040205010bb2019f01019b0bb25b44ac3004010bb280019f0bb2805b44ac803008800205d901050105d9019f05d95b2296300402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c0,0x40303000313000880019c08806b2080434880200900050151019c516b02c44d0102040101c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019b22964b0188d8230401229601a001019b22,0x601840403030003130006018404030300031300060184040303000313000601840403030003130006018304030300031300060183]]
def b13:=[[0x1f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507022296019b0b019a22966a04a2e00f04010880019b08806a48801f0900040105080206018804030300031300060182040303000313001e,0x66020105040205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac8030039a88801208800205d901060105d9019e05d95a22963001cd84120402050105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c0610680400880,0x804248801f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f01,0x4008801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507022296019b0b019a22966a04a2e00f04010880019b08806a48801f09000401050802060188040303000313000880019b08806a20,0x19f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac8030039a88801208800205d901060105d9019e05d95a22963001cd84120402050105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c0610680,0x806a20804248801f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106,0x10007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507022296019b0b019a22966a04a2e00f04010880019b08806a48801f0900040105080206018804030300031300060182040303000313000880019b08,0x40205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac8030039a88801208800205d901060105d9019e05d95a22963001cd84120402050105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c,0x1f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166020105,0x24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507022296019b0b019a22966a04a2e00f04010880019b08806a48801f09000401050802060188040303000313000880019b08806a2080424880,0x20105040205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac8030039a88801208800205d901060105d9019e05d95a22963001cd84120402050105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f,0x4248801f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166,0x408022296019d07019b2296620188d84106b4901c0501118b019d02019b118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c100205010507022296019c0b019b22966b04a2e00f04010880019c08806b48801f0900040105080206018904030300031300060183040303000313000880019b08806a2080,0x188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019b22964b0188d82204012296019f01019b22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c01000701,0x19d118b6244ac41039a881c100205010507022296019c0b019b22966b04a2e00f04010880019c08806b48801f09000401050802060189040303000313000880019c08806b20804348801f0900050151019c516b02c44d01020401118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c,0x12296019f01019b22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010408022296019d07019b2296620188d84106b4901c0501118b019d02019b118b6244ac4144ac1f039a881c0601118b,0x300031300060183040303000313000880019c08806b20804348801f0900050151019c516b02c44d01020401118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019b22964b0188d82204,0x1070120019e207b01c06206804108801f24801c010007010408022296019d07019b2296620188d84106b4901c0501118b019d02019b118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c100205010507022296019c0b019b22966b04a2e00f04010880019c08806b48801f090004010508020601890403,0x44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019b22964b0188d82204012296019f01019b22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d9,0x118b019d02019b118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c100205010507022296019c0b019b22966b04a2e00f04010880019c08806b48801f09000401050802060189040303000313000880019c08806b20804348801f0900050151019c516b02c44d01020401118b019d118b62118b5c118b5a,0x6019f0167182303012296019f01019b22964b0188d82204012296019f01019b22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010408022296019d07019b2296620188d84106b4901c0501,0x4010880019c08806b48801f0900040105080206018904030300031300060183040303000313000880019c08806b20804348801f0900050151019c516b02c44d01020401118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f0167064306410401,0x19e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010408022296019d07019b2296620188d84106b4901c0501118b019d02019b118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c100205010507022296019c0b019b22966b04a2e00f,0x19c516b02c44d01020401118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019b22964b0188d82204012296019f01019b22964b0188d82222961f050106019f0167020105040201b6a0,0x10408022296019d07019b2296620188d84106b4901c0501118b019d02019b118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c100205010507022296019c0b019b22966b04a2e00f04010880019c08806b48801f09000401050802060189040303000313000880019c08806b20804348801f0900050151,0x5c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019b22964b0188d82204012296019f01019b22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007,0x9a881c100205010507022296019c0b019b22966b04a2e00f04010880019c08806b48801f0900040105080206018904030300031300060183040303000313000880019c08806b20804348801f0900050151019c516b02c44d01020401118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b2296622296,0x964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010408022296019d07019b2296620188d84106b4901c0501118b019d02019b118b6244ac4144ac1f039a881c0601118b019d118b6244ac4103,0x303000313000880019c08806b20804348801f0900050151019c516b02c44d01020401118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019b22964b0188d82204012296019f01019b22,0xd901070120019e207b01c06206804108801f24801c010007010408022296019d07019b2296620188d84106b4901c0501118b019d02019b118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c100205010507022296019c0b019b22966b04a2e00f04010880019c08806b48801f0900040105080206018904,0x5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019b22964b0188d82204012296019f01019b22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205,0x880019c08806b20804348801f0900050151019c516b02c44d01020401118b019d118b62118b5c118b]]
def b14:=[[0x60183040303000313000601830403030003130002]]
def b15:=[[0x1f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507022296019b0b019a22966a04a2e01404010880019b08806a48801f09000401050802060188040303000313000601820403030003130010,0x22961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c0610680400880,0x880019b08806a20804248801f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296019f01019a22964a0188d822,0x19d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507022296019b0b019a22966a04a2e01404010880019b08806a48801f09000401050802060188040303000313,0x19f01019a22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120,0x31300060182040303000313000880019b08806a20804248801f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d82204012296,0x120019d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507022296019b0b019a22966a04a2e01404010880019b08806a48801f0900040105080206018804030300,0x2296019f01019a22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d90107,0x401050802060188040303000313000880019b08806a20804248801f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019a22964a0188d8220401,0x1cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010408022296019c07019a2296610188d84006b4901c0501118b019c02019a118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205010507022296019b0b019a22966a04a2e01404010880019b08806a48801f0900,0x1019a22964a0188d82204012296019f01019a22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019a0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c06122968040,0x403030003130006018204030300031300060182040303000313000880019b08806a20804248801f0900050151019b516a02c44c0102040101c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f,0x60183040303000313000601830403030003130006018304030300031300060183]]
def b16:=[[0x801e24801b010007010408022296019b0701992296600188d83f06b4901b0501118b019b020199118b6044ac3f44ac1e039a881b0601118b019b118b6044ac3f039a881b100205010507020bb2019a0501990bb2692dc81e04010880019a08806948801e0900040105080206018704030300031300060181040303000313001e,0x2122961e050106019e0165020105040205d9019d05d95916e43922962e040205010bb2019d0101990bb25944ac2e04010bb280019d0bb2805944ac802e08800205d901050105d9019d05d95922962e0402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d901070120019c207901c06006803f08,0x13000880019a08806920804148801e0900050151019a516902c44b0102040101c0019b01c06006803f06803908801e24801b0100070105d9019c05d97922966022965a0188d83f06b4901b2002070106019e01650641063f040106019e0165182203012296019e0101992296490188d82104012296019e0101992296490188d8,0x120019c207901c06006803f08801e24801b010007010408022296019b0701992296600188d83f06b4901b0501118b019b020199118b6044ac3f44ac1e039a881b0601118b019b118b6044ac3f039a881b100205010507020bb2019a0501990bb2692dc81e04010880019a08806948801e090004010508020601870403030003,0x2296019e0101992296490188d82122961e050106019e0165020105040205d9019d05d95916e43922962e040205010bb2019d0101990bb25944ac2e04010bb280019d0bb2805944ac802e08800205d901050105d9019d05d95922962e0402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d90107,0x300031300060181040303000313000880019a08806920804148801e0900050151019a516902c44b0102040101c0019b01c06006803f06803908801e24801b0100070105d9019c05d97922966022965a0188d83f06b4901b2002070106019e01650641063f040106019e0165182203012296019e0101992296490188d8210401,0xd901070120019c207901c06006803f08801e24801b010007010408022296019b0701992296600188d83f06b4901b0501118b019b020199118b6044ac3f44ac1e039a881b0601118b019b118b6044ac3f039a881b100205010507020bb2019a0501990bb2692dc81e04010880019a08806948801e090004010508020601870403,0x2104012296019e0101992296490188d82122961e050106019e0165020105040205d9019d05d95916e43922962e040205010bb2019d0101990bb25944ac2e04010bb280019d0bb2805944ac802e08800205d901050105d9019d05d95922962e0402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205,0x1e09000401050802060187040303000313000880019a08806920804148801e0900050151019a516902c44b0102040101c0019b01c06006803f06803908801e24801b0100070105d9019c05d97922966022965a0188d83f06b4901b2002070106019e01650641063f040106019e0165182203012296019e0101992296490188d8,0x2296803f01cd84801b08800205d901070120019c207901c06006803f08801e24801b010007010408022296019b0701992296600188d83f06b4901b0501118b019b020199118b6044ac3f44ac1e039a881b0601118b019b118b6044ac3f039a881b100205010507020bb2019a0501990bb2692dc81e04010880019a0880694880,0x2296019e0101992296490188d82104012296019e0101992296490188d82122961e050106019e0165020105040205d9019d05d95916e43922962e040205010bb2019d0101990bb25944ac2e04010bb280019d0bb2805944ac802e08800205d901050105d9019d05d95922962e0402040105060201b6a0019c01b6a07908c5c060,0x6a48801e0900040105080206018804030300031300060182040303000313000880019a08806920804148801e0900050151019a516902c44b0102040101c0019b01c06006803f06803908801e24801b0100070105d9019c05d97922966022965a0188d83f06b4901b2002070106019e01650641063f040106019e016518220301,0xc5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010408022296019c07019a2296610188d84006b4901b0501118b019c02019a118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b100205010507020bb2019b05019a0bb26a2dc81e04010880019b0880,0x1020401118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e0166182203012296019e01019a22964a0188d82104012296019e01019a22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08,0x19c07019a2296610188d84006b4901b0501118b019c02019a118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b100205010507020bb2019b05019a0bb26a2dc81e04010880019b08806a48801e09000401050802060188040303000313000880019b08806a20804248801e0900050151019b516a02c44c,0xb4901b2002070106019e016606420640040106019e0166182203012296019e01019a22964a0188d82104012296019e01019a22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010408022296,0x5010507020bb2019b05019a0bb26a2dc81e04010880019b08806a48801e0900040105080206018804030300031300060182040303000313000880019b08806a20804248801e0900050151019b516a02c44c01020401118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006,0x2122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010408022296019c07019a2296610188d84006b4901b0501118b019c02019a118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b1002,0x880019b08806a20804248801e0900050151019b516a02c44c01020401118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e0166182203012296019e01019a22964a0188d82104012296019e01019a22964a0188d8,0x20019d207a01c06106804008801e24801b010007010408022296019c07019a2296610188d84006b4901b0501118b019c02019a118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b100205010507020bb2019b05019a0bb26a2dc81e04010880019b08806a48801e09000401050802060188040303000313,0x39a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e0166182203012296019e01019a22964a0188d82104012296019e01019a22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d9010701,0x4044ac1e039a881b0601118b019c118b6144ac40039a881b100205010507020bb2019b05019a0bb26a2dc81e04010880019b08806a48801e0900040105080206018804030300031300060182040303000313000880019b08806a20804248801e0900050151019b516a02c44c01020401118b019c118b61118b5b118b5944ac40,0x9e01019a22964a0188d82104012296019e01019a22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010408022296019c07019a2296610188d84006b4901b0501118b019c02019a118b6144ac,0x880019b08806a48801e09000401050802060188040303000313000880019b08806a20804248801e0900050151019b516a02c44c01020401118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e016618220301229601,0x9d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010408022296019c07019a2296610188d84006b4901b0501118b019c02019a118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b100205010507020bb2019b05019a0bb26a2dc81e0401,0x9b516a02c44c01020401118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e0166182203012296019e01019a22964a0188d82104012296019e01019a22964a0188d82122961e050106019e0166020105040201b6a001,0x9a2296610188d84006b4901b0501118b019c02019a118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b100205010507020bb2019b05019a0bb26a2dc81e04010880019b08806a48801e0900040105080206018804030300031300060182040303000313000880019b08806a20804248801e090005015101,0x2070106019e016606420640040106019e0166182203012296019e01019a22964a0188d82104012296019e01019a22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010408022296019c0701,0x39a881b100205010507020bb2019b05019a0bb26a2dc81e04010880019b08806a48801e09000401050802060188040303000313000880019b08806a20804248801e0900050151019b516a02c44c01020401118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b20,0x22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010408022296019c07019a2296610188d84006b4901b0501118b019c02019a118b6144ac4044ac1e039a881b0601118b019c118b6144ac40,0x880019b08806a20804248801e0900050151019b516a02c44c01020401118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e0166182203012296019e01019a22964a0188d82104012296019e01019a]]
def b17:=[[0x1019001018802140001019001018802140001019001018802140001019001018802140001018d01018502140001018d01018502140001018d01018502140001018d01018502140008]]
def b18:=[[0x907c04a2e063118b804266c2801e070101f3019f10018a01f37c0bb2632dc8420291b01e080007010409022296019e07019d2296630188d84206b4901e0501118b019e02019d118b6344ac4244ac21039a881e060105d9019e08018a05d96316e4420188d81e0400060105070201018c01018402140001018c01018402140028,0x9d22964c0188d8240401229601a101019d22964c0188d82422962105010601a10168020105040201f301a002018a01f35c07cc3c0bb231010006010bb201a001019d0bb25c44ac31040105d98001a00d019d05d9018a05d9805c22968031050101f301a002018a01f35c0bb231010005010506025b90019f0d019d05d9018a5b,0xbb2805c44ac803108800205d901050105d9019e05d95c2296310402040105060201019201018a02140001019201018a02140005d9019e08018a05d96316e44216e43c0188d81e0400070101f3019f10018a01f37c0bb2630bb25d2dc8420291b01e080008010601a101680644064204010601a1016818250301229601a10101,0x60105d9019e08018a05d96316e4420188d81e0400060105070206019f016806440642040106019f0168182503012296019f01019d22964c0188d82404012296019f01019d22964c0188d824229621050106019f0168020105040205d9019e05d95c16e43c229631040205010bb2019e01019d0bb25c44ac3104010bb280019e,0xd9018a05d9805c22968031050101f301a002018a01f35c0bb231010005010506025b90019f0d019d05d9018a5b907c04a2e063118b804266c2801e070101f3019f10018a01f37c0bb2632dc8420291b01e080007010409022296019e07019d2296630188d84206b4901e0501118b019e02019d118b6344ac4244ac21039a881e,0xf37c0bb2630bb25d2dc8420291b01e080008010601a101680644064204010601a1016818250301229601a101019d22964c0188d8240401229601a101019d22964c0188d82422962105010601a10168020105040201f301a002018a01f35c07cc3c0bb231010006010bb201a001019d0bb25c44ac31040105d98001a00d019d05,0x9f0168020105040205d9019e05d95c16e43c229631040205010bb2019e01019d0bb25c44ac3104010bb280019e0bb2805c44ac803108800205d901050105d9019e05d95c2296310402040105060201019201018a02140001019201018a02140005d9019e08018a05d96316e44216e43c0188d81e0400070101f3019f10018a01,0x4206b4901e0501118b019e02019d118b6344ac4244ac21039a881e060105d9019e08018a05d96316e4420188d81e0400060105070201018c01018402140001018c01018402140006019f016806440642040106019f0168182503012296019f01019d22964c0188d82404012296019f01019d22964c0188d82422962105010601,0x6010bb201a001019d0bb25c44ac31040105d98001a00d019d05d9018a05d9805c22968031050101f301a002018a01f35c0bb231010005010506025b90019f0d019d05d9018a5b907c04a2e063118b804266c2801e070101f3019f10018a01f37c0bb2632dc8420291b01e080007010409022296019e07019d2296630188d8,0x18a05d96316e44216e43c0188d81e0400070101f3019f10018a01f37c0bb2630bb25d2dc8420291b01e080008010601a101680644064204010601a1016818250301229601a101019d22964c0188d8240401229601a101019d22964c0188d82422962105010601a10168020105040201f301a002018a01f35c07cc3c0bb23101,0x188d82404012296019f01019d22964c0188d824229621050106019f0168020105040205d9019e05d95c16e43c229631040205010bb2019e01019d0bb25c44ac3104010bb280019e0bb2805c44ac803108800205d901050105d9019e05d95c2296310402040105060201019201018a02140001019201018a02140005d9019e08,0xc2801e070101f3019f10018a01f37c0bb2632dc8420291b01e080007010409022296019e07019d2296630188d84206b4901e0501118b019e02019d118b6344ac4244ac21039a881e060105d9019e08018a05d96316e4420188d81e0400060105070206019f016806440642040106019f0168182503012296019f01019d22964c,0x9601a101019d22964c0188d82422962105010601a10168020105040201f301a002018a01f35c07cc3c0bb231010006010bb201a001019d0bb25c44ac31040105d98001a00d019d05d9018a05d9805c22968031050101f301a002018a01f35c0bb231010005010506025b90019f0d019d05d9018a5b907c04a2e063118b804266,0x5d901050105d9019e05d95c2296310402040105060201019201018a02140001019201018a02140005d9019e08018a05d96316e44216e43c0188d81e0400070101f3019f10018a01f37c0bb2630bb25d2dc8420291b01e080008010601a101680644064204010601a1016818250301229601a101019d22964c0188d824040122,0x1018702140001018f01018702140006019f016806440642040106019f0168182503012296019f01019d22964c0188d82404012296019f01019d22964c0188d824229621050106019f0168020105040205d9019e05d95c16e43c229631040205010bb2019e01019d0bb25c44ac3104010bb280019e0bb2805c44ac8031088002,0x250301229601a20101a022964f0188d8240401229601a20101a022964f0188d82422962105010601a2016b020105040201f301a102018d01f35f07cc3f0bb234010006010bb201a10101a00bb25f44ac34040105d98001a10d01a005d9018d05d9805f22968034050101f301a102018d01f35f0bb2340100050105060201018f,0xa022964f0188d82422962105010601a2016b020105040205d901a105d95f16e43f229634040205010bb201a10101a00bb25f44ac3404010bb28001a10bb2805f44ac803408800205d901050105d901a105d95f2296340402040105060201019501018d02140001019501018d0214000601a2016b0647064504010601a2016b18,0x1a2016b020105040201f301a102018d01f35f07cc3f0bb234010006010bb201a10101a00bb25f44ac34040105d98001a10d01a005d9018d05d9805f22968034050101f301a102018d01f35f0bb234010005010506020601a2016b0647064504010601a2016b18250301229601a20101a022964f0188d8240401229601a20101,0x10bb201a10101a00bb25f44ac3404010bb28001a10bb2805f44ac803408800205d901050105d901a105d95f2296340402040105060201019501018d02140001019501018d0214000601a2016b0647064504010601a2016b18250301229601a20101a022964f0188d8240401229601a20101a022964f0188d824229621050106,0xd9805f22968034050101f301a102018d01f35f0bb2340100050105060201018f01018702140001018f0101870214000601a2016b0647064504010601a2016b18250301229601a20101a022964f0188d8240401229601a20101a022964f0188d82422962105010601a2016b020105040205d901a105d95f16e43f229634040205,0x1018d02140001019501018d0214000601a2016b0647064504010601a2016b18250301229601a20101a022964f0188d8240401229601a20101a022964f0188d82422962105010601a2016b020105040201f301a102018d01f35f07cc3f0bb234010006010bb201a10101a00bb25f44ac34040105d98001a10d01a005d9018d05,0x10601a2016b18250301229601a20101a022964f0188d8240401229601a20101a022964f0188d82422962105010601a2016b020105040205d901a105d95f16e43f229634040205010bb201a10101a00bb25f44ac3404010bb28001a10bb2805f44ac803408800205d901050105d901a105d95f22963404020401050602010195,0x101a022964f0188d8240401229601a20101a022964f0188d82422962105010601a2016b020105040201f301a102018d01f35f07cc3f0bb234010006010bb201a10101a00bb25f44ac34040105d98001a10d01a005d9018d05d9805f22968034050101f301a102018d01f35f0bb234010005010506020601a2016b0647064504,0x2422962105010601a2016b020105040205d901a105d95f16e43f229634040205010bb201a10101a00bb25f44ac3404010bb28001a10bb2805f44ac803408800205d901050105d901a105d95f2296340402040105060201019501018d02140001019501018d0214000601a2016b0647064504010601a2016b18250301229601a2,0x601a2016b0647064504010601a2016b18250301229601a20101a022964f0188d8240401229601a20101a022964f0188d8]]
def b19:=[[0x1018f01018702140001018f01018702140001018d01018502140001018d01018502140001018d01018502140001018d01018502140001018d01018502140001018d01018502140001018d01018502140001018d01018502140001018c01018402140001018c01018402140001018c01018402140001018c01018402140018,0x1019001018802140001019001018802140001019001018802140001019001018802140001019001018802140001019001018802140001019001018802140001019001018802140001018f01018702140001018f0101870214]]
def b20:=[[0x907b04a2e062118b804166c2801d070101f3019e10018901f37b0bb2622dc8410291b01d080007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d060105d9019d08018905d96216e4410188d81d0400060105070201018b01018302140001018b01018302140078,0x4b0188d8230401229601a001019c22964c22962001cd841d05010601a00167020105040201f3019f02018901f35b07cc3b0bb230010006010bb2019f01019c0bb25b44ac30040105d980019f0d019c05d9018905d9805b22968030050101f3019f02018901f35b0bb23144ac13010006010506025b90019e0d019c05d901895b,0x44ac20039a881d0601118b019d118b6244ac41039a881d1002050105070201019101018902140001019101018902140005d9019d08018905d96216e44116e43b0188d81d0400070101f3019e10018901f37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a0016718240301229601a001019c2296,0xb2805b44ac8031039a88801308800205d901060105d9019f05d95b22963101cd84130402050105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac41,0x5d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019c22964b0188d8230401229601a001019c22964c22962001cd841d05010601a00167020105040205d9019f05d95b16e43b22963101cd8413040206010bb2019f01019c0bb25b44ac3004010bb280019f0b,0x804166c2801d070101f3019e10018901f37b0bb2622dc8410291b01d080007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d060105d9019d08018905d96216e4410188d81d0400060105070201c0019d01c06206804106803b08802024801d0100070105d9019e,0x9601a001019c22964c22962001cd841d05010601a00167020105040201f3019f02018901f35b07cc3b0bb230010006010bb2019f01019c0bb25b44ac30040105d980019f0d019c05d9018905d9805b22968030050101f3019f02018901f35b0bb23144ac13010006010506025b90019e0d019c05d901895b907b04a2e062118b,0x1118b019d118b6244ac41039a881d1002050105070201019101018902140001019101018902140005d9019d08018905d96216e44116e43b0188d81d0400070101f3019e10018901f37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a0016718240301229601a001019c22964b0188d823040122,0x9a88801308800205d901060105d9019f05d95b22963101cd84130402050105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d06,0x5c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019c22964b0188d8230401229601a001019c22964c22962001cd841d05010601a00167020105040205d9019f05d95b16e43b22963101cd8413040206010bb2019f01019c0bb25b44ac3004010bb280019f0bb2805b44ac803103,0xb01d080007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d060105d9019d08018905d96216e4410188d81d0400060105070201018b01018302140001018b01018302140001c0019d01c06206804106803b08802024801d0100070105d9019e05d97b2296622296,0x40201f3019f02018901f35b07cc3b0bb230010006010bb2019f01019c0bb25b44ac30040105d980019f0d019c05d9018905d9805b22968030050101f3019f02018901f35b0bb23144ac13010006010506025b90019e0d019c05d901895b907b04a2e062118b804166c2801d070101f3019e10018901f37b0bb2622dc8410291,0x18902140001019101018902140005d9019d08018905d96216e44116e43b0188d81d0400070101f3019e10018901f37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a0016718240301229601a001019c22964b0188d8230401229601a001019c22964c22962001cd841d05010601a00167020105,0x402050105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d1002050105070201019101,0xa0016718240301229601a001019c22964b0188d8230401229601a001019c22964c22962001cd841d05010601a00167020105040205d9019f05d95b16e43b22963101cd8413040206010bb2019f01019c0bb25b44ac3004010bb280019f0bb2805b44ac8031039a88801308800205d901060105d9019f05d95b22963101cd8413,0x22296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d060105d9019d08018905d96216e4410188d81d0400060105070201c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601,0x8901f35b07cc3b0bb230010006010bb2019f01019c0bb25b44ac30040105d980019f0d019c05d9018905d9805b22968030050101f3019f02018901f35b0bb23144ac13010006010506025b90019e0d019c05d901895b907b04a2e062118b804166c2801d070101f3019e10018901f37b0bb2622dc8410291b01d080007010409,0x1018902140005d9019d08018905d96216e44116e43b0188d81d0400070101f3019e10018901f37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a0016718240301229601a001019c22964b0188d8230401229601a001019c22964c22962001cd841d05010601a00167020105040201f3019f0201,0xb6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d10020501050702010191010189021400010191,0x9601a001019c22964b0188d8230401229601a001019c22964c22962001cd841d05010601a00167020105040205d9019f05d95b16e43b22963101cd8413040206010bb2019f01019c0bb25b44ac3004010bb280019f0bb2805b44ac8031039a88801308800205d901060105d9019f05d95b22963101cd84130402050105060201,0x19d118b6344ac4244ac20039a881d060105d9019e08018a05d96316e4420188d81d0400060105070201018c01018402140001018c01018402140001c0019d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a001671824030122,0x240301229601a001019d22964c0188d8230401229601a001019d22964c0188d82322962005010601a0016802010504025b90019f0d019d05d9018a5b907c04a2e063118b804266c2801d070101f3019f10018a01f37c0bb2632dc8420291b01d080007010409022296019e07019d2296630188d84206b4901d0501118b019e02,0x2019d118b6344ac4244ac20039a881d0601118b019e118b6344ac42039a881d1002050105070201019201018a02140001019201018a02140005d9019e08018a05d96305d95d05d95b16e4420188d81d0400080101f3019f10018a01f37c0bb2630bb25d2dc8420291b01d080008010601a001680644064204010601a0016818,0x6818240301229601a001019d22964c0188d8230401229601a001019d22964c0188d82322962005010601a00168020105040201b6a0019f01b6a07c08c5c0632296804201cd84801d08800205d901070120019f207c01c06306804208802024801d010007010409022296019e07019d2296630188d84206b4901d0501118b019e,0x19e07019d2296630188d84206b4901d0501118b019e02019d118b6344ac4244ac20039a881d060105d9019e08018a05d96316e4420188d81d04000601050702118b019e118b63118b5d118b5b44ac42039a881d1002070105d9019f05d97c22966322965d0188d84206b4901d200207010601a001680644064204010601a001,0xb01d080008010601a001680644064204010601a0016818240301229601a001019d22964c0188d8230401229601a001019d22964c0188d82322962005010601a0016802010504025b90019f0d019d05d9018a5b907c04a2e063118b804266c2801d070101f3019f10018a01f37c0bb2632dc8420291b01d080007010409022296,0x96019e07019d2296630188d84206b4901d0501118b019e02019d118b6344ac4244ac20039a881d0601118b019e118b6344ac42039a881d1002050105070201019201018a02140001019201018a02140005d9019e08018a05d96305d95d05d95b16e4420188d81d0400080101f3019f10018a01f37c0bb2630bb25d2dc8420291,0x6b4901d200207010601a001680644064204010601a0016818240301229601a001019d22964c0188d8230401229601a001019d22964c0188d82322962005010601a00168020105040201b6a0019f01b6a07c08c5c0632296804201cd84801d08800205d901070120019f207c01c06306804208802024801d0100070104090222,0x409022296019e07019d2296630188d84206b4901d0501118b019e02019d118b6344ac4244ac20039a881d060105d9019e08018a05d96316e4420188d81d0400060105070201018c01018402140001018c010184021400118b019e118b63118b5d118b5b44ac42039a881d1002070105d9019f05d97c22966322965d0188d842,0x2dc8420291b01d080008010601a001680644064204010601a0016818240301229601a001019d22964c0188d8230401229601a001019d22964c0188d82322962005010601a0016802010504025b90019f0d019d05d9018a5b907c04a2e063118b804266c2801d070101f3019f10018a01f37c0bb2632dc8420291b01d08000701,0x10409022296019e07019d2296630188d84206b4901d0501118b019e02019d118b6344ac4244ac20039a881d0601118b019e118b6344ac42039a881d1002050105070201019201018a02140001019201018a02140005d9019e08018a05d96305d95d05d95b16e4420188d81d0400080101f3019f10018a01f37c0bb2630bb25d,0x5d0188d84206b4901d200207010601a001680644064204010601a0016818240301229601a001019d22964c0188d8230401229601a001019d22964c0188d82322962005010601a00168020105040201b6a0019f01b6a07c08c5c0632296804201cd84801d08800205d901070120019f207c01c06306804208802024801d010007,0xf3019f10018a01f37c0bb2632dc8420291b01d080007010409022296019e07019d2296630188d84206b4901d0501118b019e02019d118b6344ac4244ac20039a881d060105d9019e08018a05d96316e4420188d81d04000601050702118b019e118b63118b5d118b5b44ac42039a881d1002070105d9019f05d97c2296632296,0x88d81d0400080101f3019f10018a01f37c0bb2630bb25d2dc8420291b01d080008010601a001680644064204010601a0016818240301229601a001019d22964c0188d8230401229601a001019d22964c0188d82322962005010601a0016802010504025b90019f0d019d05d9018a5b907c04a2e063118b804266c2801d070101,0x1070120019f207c01c06306804208802024801d010007010409022296019e07019d2296630188d84206b4901d0501118b019e02019d118b6344ac4244ac20039a881d0601118b019e118b6344ac42039a881d1002050105070201019201018a02140001019201018a02140005d9019e08018a05d96305d95d05d95b16e44201,0x44ac42039a881d1002070105d9019f05d97c22966322965d0188d84206b4901d200207010601a001680644064204010601a0016818240301229601a001019d22964c0188d8230401229601a001019d22964c0188d82322962005010601a00168020105040201b6a0019f01b6a07c08c5c0632296804201cd84801d08800205d9,0x9620050106019e0168020105040201019201018a02140001019201018a02140006019e016806440642040106019e0168182403012296019e01019d22964c0188d82304012296019e01019d22964c0188d823229620050106019e0168020105040201018c01018402140001018c010184021400118b019e118b63118b5d118b5b,0x2140001019201018a02140006019e016806440642040106019e0168182403012296019e01019d22964c0188d82304012296019e01019d22964c0188d823229620050106019e0168020105040206019e016806440642040106019e0168182403012296019e01019d22964c0188d82304012296019e01019d22964c0188d82322,0x9d22964c0188d82304012296019e01019d22964c0188d823229620050106019e0168020105040201018c01018402140001018c01018402140006019e016806440642040106019e0168182403012296019e01019d22964c0188d82304012296019e01019d22964c0188d823229620050106019e0168020105040201019201018a,0x188d823229620050106019e0168020105040206019e016806440642040106019e0168182403012296019e01019d22964c0188d82304012296019e01019d22964c0188d823229620050106019e0168020105040201019201018a02140001019201018a02140006019e016806440642040106019e0168182403012296019e0101,0x19e016806440642040106019e0168182403012296019e01019d22964c0188d82304012296019e01019d22964c0188d823229620050106019e0168020105040201019201018a02140001019201018a02140006019e016806440642040106019e0168182403012296019e01019d22964c0188d82304012296019e01019d22964c,0x907e04a2e065118b804466c2801d070101f301a110018c01f37e0bb2652dc8440291b01d08000701040902229601a007019f2296650188d84406b4901d0501118b01a002019f118b6544ac4444ac20039a881d060105d901a008018c05d96516e4440188d81d0400060105070201018e01018602140001018e01018602140006,0x4e0188d8230401229601a301019f22964e0188d82322962005010601a3016a020105040201f301a202018c01f35e07cc3e0bb233010006010bb201a201019f0bb25e44ac33040105d98001a20d019f05d9018c05d9805e22968033050101f301a202018c01f35e0bb23444ac13010006010506025b9001a10d019f05d9018c5b,0x44ac20039a881d0601118b01a0118b6544ac44039a881d1002050105070201019401018c02140001019401018c02140005d901a008018c05d96516e44416e43e0188d81d0400070101f301a110018c01f37e0bb2650bb25f2dc8440291b01d080008010601a3016a0646064404010601a3016a18240301229601a301019f2296,0xb2805e44ac8034039a88801308800205d901060105d901a205d95e22963401cd84130402050105060201b6a001a101b6a07e08c5c0652296804401cd84801d08800205d90107012001a1207e01c06506804408802024801d01000701040902229601a007019f2296650188d84406b4901d0501118b01a002019f118b6544ac44,0x5d901a105d97e22966522965f0188d84406b4901d200207010601a3016a0646064404010601a3016a18240301229601a301019f22964e0188d8230401229601a301019f22964e0188d82322962005010601a3016a020105040205d901a205d95e16e43e229633040205010bb201a201019f0bb25e44ac3304010bb28001a20b,0xe065118b804466c2801d070101f301a110018c01f37e0bb2652dc8440291b01d08000701040902229601a007019f2296650188d84406b4901d0501118b01a002019f118b6544ac4444ac20039a881d060105d901a008018c05d96516e4440188d81d0400060105070201c001a001c06506804406803e08802024801d01000701,0x230401229601a301019f22964e0188d82322962005010601a3016a020105040201f301a202018c01f35e07cc3e0bb233010006010bb201a201019f0bb25e44ac33040105d98001a20d019f05d9018c05d9805e22968033050101f301a202018c01f35e0bb23444ac13010006010506025b9001a10d019f05d9018c5b907e04a2,0x9a881d0601118b01a0118b6544ac44039a881d1002050105070201019401018c02140001019401018c02140005d901a008018c05d96516e44416e43e0188d81d0400070101f301a110018c01f37e0bb2650bb25f2dc8440291b01d080008010601a3016a0646064404010601a3016a18240301229601a301019f22964e0188d8,0xac8034039a88801308800205d901060105d901a205d95e22963401cd84130402050105060201b6a001a101b6a07e08c5c0652296804401cd84801d08800205d90107012001a1207e01c06506804408802024801d01000701040902229601a007019f2296650188d84406b4901d0501118b01a002019f118b6544ac4444ac2003,0x5d97e22966522965f0188d84406b4901d200207010601a3016a0646064404010601a3016a18240301229601a301019f22964e0188d8230401229601a301019f22964e0188d82322962005010601a3016a020105040205d901a205d95e16e43e229633040205010bb201a201019f0bb25e44ac3304010bb28001a20bb2805e44,0xbb2652dc8440291b01d08000701040902229601a007019f2296650188d84406b4901d0501118b01a002019f118b6544ac4444ac20039a881d060105d901a008018c05d96516e4440188d81d0400060105070201018e01018602140001018e01018602140001c001a001c06506804406803e08802024801d0100070105d901a1,0x601a3016a020105040201f301a202018c01f35e07cc3e0bb233010006010bb201a201019f0bb25e44ac33040105d98001a20d019f05d9018c05d9805e22968033050101f301a202018c01f35e0bb23444ac13010006010506025b9001a10d019f05d9018c5b907e04a2e065118b804466c2801d070101f301a110018c01f37e,0x105070201019401018c02140001019401018c02140005d901a008018c05d96516e44416e43e0188d81d0400070101f301a110018c01f37e0bb2650bb25f2dc8440291b01d080008010601a3016a0646064404010601a3016a18240301229601a301019f22964e0188d8230401229601a301019f22964e0188d8232296200501,0x5e22963401cd84130402050105060201b6a001a101b6a07e08c5c0652296804401cd84801d08800205d90107012001a1207e01c06506804408802024801d01000701040902229601a007019f2296650188d84406b4901d0501118b01a002019f118b6544ac4444ac20039a881d0601118b01a0118b6544ac44039a881d100205,0x1a3016a0646064404010601a3016a18240301229601a301019f22964e0188d8230401229601a301019f22964e0188d82322962005010601a3016a020105040205d901a205d95e16e43e229633040205010bb201a201019f0bb25e44ac3304010bb28001a20bb2805e44ac8034039a88801308800205d901060105d901a205d9,0xc8440291b01d08000701040902229601a007019f2296650188d84406b4901d0501118b01a002019f118b6544ac4444ac20039a881d060105d901a008018c05d96516e4440188d81d0400060105070201c001a001c06506804406803e08802024801d0100070105d901a105d97e22966522965f0188d84406b4901d2002070106,0x6a020105040201f301a202018c01f35e07cc3e0bb233010006010bb201a201019f0bb25e44ac33040105d98001a20d019f05d9018c05d9805e22968033050101f301a202018c01f35e0bb23444ac13010006010506025b9001a10d019f05d9018c5b907e04a2e065118b804466c2801d070101f301a110018c01f37e0bb2652d,0x1019401018c02140001019401018c02140005d901a008018c05d96516e44416e43e0188d81d0400070101f301a110018c01f37e0bb2650bb25f2dc8440291b01d080008010601a3016a0646064404010601a3016a18240301229601a301019f22964e0188d8230401229601a301019f22964e0188d82322962005010601a301,0x1cd84130402050105060201b6a001a101b6a07e08c5c0652296804401cd84801d08800205d90107012001a1207e01c06506804408802024801d01000701040902229601a007019f2296650188d84406b4901d0501118b01a002019f118b6544ac4444ac20039a881d0601118b01a0118b6544ac44039a881d10020501050702,0x646064404010601a3016a18240301229601a301019f22964e0188d8230401229601a301019f22964e0188d82322962005010601a3016a020105040205d901a205d95e16e43e229633040205010bb201a201019f0bb25e44ac3304010bb28001a20bb2805e44ac8034039a88801308800205d901060105d901a205d95e229634,0x4504010601a1016b18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b020105040201018f01018702140001018f01018702140001c001a001c06506804406803e08802024801d0100070105d901a105d97e22966522965f0188d84406b4901d200207010601a3016a,0x965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b02010504020601a1016b0647064504010601a1016b18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b020105040201019501018d02140001019501018d0214000601a1016b064706,0x18f01018702140001018f0101870214000601a1016b0647064504010601a1016b18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b020105040201019501018d02140001019501018d0214000601a1016b0647064504010601a1016b18240301229601a10101a022,0x9601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b020105040201019501018d02140001019501018d0214000601a1016b0647064504010601a1016b18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b020105040201,0x1a022965022962001cd841d05010601a1016b020105040201019501018d02140001019501018d0214000601a1016b0647064504010601a1016b18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b02010504020601a1016b0647064504010601a1016b1824030122,0x8d0214000601a1016b0647064504010601a1016b18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b020105040201018f01018702140001018f0101870214000601a1016b0647064504010601a1016b18240301229601a10101a022965001cd841d0401229601a101,0x18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b02010504020601a1016b0647064504010601a1016b18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b020105040201019501018d0214000101950101,0x10601a1016b020105040201018f01018702140001018f0101870214000601a1016b0647064504010601a1016b18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b020105040201019501018d02140001019501018d0214000601a1016b0647064504010601a1016b,0x4010601a1016b18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b020105040201019501018d02140001019501018d0214000601a1016b0647064504010601a1016b18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05,0x5001cd841d0401229601a10101a022965022962001cd841d05010601a1016b020105040201019501018d02140001019501018d0214000601a1016b0647064504010601a1016b18240301229601a10101a022965001cd841d0401229601a10101a022965022962001cd841d05010601a1016b02010504020601a1016b06470645,0x601a1016b0647064504010601a1016b18240301229601a10101a02296]]
def b21:=[[0x1018f01018702140001018f01018702140001018f01018702140001018f01018702140001018c01018402140001018c01018402140001018c01018402140001018c01018402140008]]
def b22:=[[0x907b04a2e062118b804166c2801d070101f3019e10018901f37b0bb2622dc8410291b01d080007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d060105d9019d08018905d96216e4410188d81d0400060105070201018b01018302140001018b01018302140028,0x9c22964b0188d8230401229601a001019c22964b0188d82322962005010601a00167020105040201f3019f02018901f35b07cc3b0bb230010006010bb2019f01019c0bb25b44ac30040105d980019f0d019c05d9018905d9805b22968030050101f3019f02018901f35b0bb230010005010506025b90019e0d019c05d901895b,0xbb2805b44ac803008800205d901050105d9019d05d95b2296300402040105060201019101018902140001019101018902140005d9019d08018905d96216e44116e43b0188d81d0400070101f3019e10018901f37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a0016718240301229601a00101,0x60105d9019d08018905d96216e4410188d81d0400060105070206019e016706430641040106019e0167182403012296019e01019c22964b0188d82304012296019e01019c22964b0188d823229620050106019e0167020105040205d9019d05d95b16e43b229630040205010bb2019d01019c0bb25b44ac3004010bb280019d,0xd9018905d9805b22968030050101f3019f02018901f35b0bb230010005010506025b90019e0d019c05d901895b907b04a2e062118b804166c2801d070101f3019e10018901f37b0bb2622dc8410291b01d080007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d,0xf37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a0016718240301229601a001019c22964b0188d8230401229601a001019c22964b0188d82322962005010601a00167020105040201f3019f02018901f35b07cc3b0bb230010006010bb2019f01019c0bb25b44ac30040105d980019f0d019c05,0x9e0167020105040205d9019d05d95b16e43b229630040205010bb2019d01019c0bb25b44ac3004010bb280019d0bb2805b44ac803008800205d901050105d9019d05d95b2296300402040105060201019101018902140001019101018902140005d9019d08018905d96216e44116e43b0188d81d0400070101f3019e10018901,0x4106b4901d0501118b019d02019c118b6244ac4144ac20039a881d060105d9019d08018905d96216e4410188d81d0400060105070201018b01018302140001018b01018302140006019e016706430641040106019e0167182403012296019e01019c22964b0188d82304012296019e01019c22964b0188d82322962005010601,0x6010bb2019f01019c0bb25b44ac30040105d980019f0d019c05d9018905d9805b22968030050101f3019f02018901f35b0bb230010005010506025b90019e0d019c05d901895b907b04a2e062118b804166c2801d070101f3019e10018901f37b0bb2622dc8410291b01d080007010409022296019d07019c2296620188d8,0x18905d96216e44116e43b0188d81d0400070101f3019e10018901f37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a0016718240301229601a001019c22964b0188d8230401229601a001019c22964b0188d82322962005010601a00167020105040201f3019f02018901f35b07cc3b0bb23001,0x188d82304012296019e01019c22964b0188d823229620050106019e0167020105040205d9019d05d95b16e43b229630040205010bb2019d01019c0bb25b44ac3004010bb280019d0bb2805b44ac803008800205d901050105d9019d05d95b2296300402040105060201019101018902140001019101018902140005d9019d08,0xc2801d070101f3019e10018901f37b0bb2622dc8410291b01d080007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d060105d9019d08018905d96216e4410188d81d0400060105070206019e016706430641040106019e0167182403012296019e01019c22964b,0x9601a001019c22964b0188d82322962005010601a00167020105040201f3019f02018901f35b07cc3b0bb230010006010bb2019f01019c0bb25b44ac30040105d980019f0d019c05d9018905d9805b22968030050101f3019f02018901f35b0bb230010005010506025b90019e0d019c05d901895b907b04a2e062118b804166,0x5d901050105d9019d05d95b2296300402040105060201019101018902140001019101018902140005d9019d08018905d96216e44116e43b0188d81d0400070101f3019e10018901f37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a0016718240301229601a001019c22964b0188d823040122,0x1018602140001018e01018602140006019e016706430641040106019e0167182403012296019e01019c22964b0188d82304012296019e01019c22964b0188d823229620050106019e0167020105040205d9019d05d95b16e43b229630040205010bb2019d01019c0bb25b44ac3004010bb280019d0bb2805b44ac8030088002,0x240301229601a101019f22964e0188d8230401229601a101019f22964e0188d82322962005010601a1016a020105040201f301a002018c01f35e07cc3e0bb233010006010bb201a001019f0bb25e44ac33040105d98001a00d019f05d9018c05d9805e22968033050101f301a002018c01f35e0bb2330100050105060201018e,0x9f22964e0188d82322962005010601a1016a020105040205d901a005d95e16e43e229633040205010bb201a001019f0bb25e44ac3304010bb28001a00bb2805e44ac803308800205d901050105d901a005d95e2296330402040105060201019401018c02140001019401018c0214000601a1016a0646064404010601a1016a18,0x1a1016a020105040201f301a002018c01f35e07cc3e0bb233010006010bb201a001019f0bb25e44ac33040105d98001a00d019f05d9018c05d9805e22968033050101f301a002018c01f35e0bb233010005010506020601a1016a0646064404010601a1016a18240301229601a101019f22964e0188d8230401229601a10101,0x10bb201a001019f0bb25e44ac3304010bb28001a00bb2805e44ac803308800205d901050105d901a005d95e2296330402040105060201019401018c02140001019401018c0214000601a1016a0646064404010601a1016a18240301229601a101019f22964e0188d8230401229601a101019f22964e0188d823229620050106,0xd9805e22968033050101f301a002018c01f35e0bb2330100050105060201018e01018602140001018e0101860214000601a1016a0646064404010601a1016a18240301229601a101019f22964e0188d8230401229601a101019f22964e0188d82322962005010601a1016a020105040205d901a005d95e16e43e229633040205,0x1018c02140001019401018c0214000601a1016a0646064404010601a1016a18240301229601a101019f22964e0188d8230401229601a101019f22964e0188d82322962005010601a1016a020105040201f301a002018c01f35e07cc3e0bb233010006010bb201a001019f0bb25e44ac33040105d98001a00d019f05d9018c05,0x10601a1016a18240301229601a101019f22964e0188d8230401229601a101019f22964e0188d82322962005010601a1016a020105040205d901a005d95e16e43e229633040205010bb201a001019f0bb25e44ac3304010bb28001a00bb2805e44ac803308800205d901050105d901a005d95e22963304020401050602010194,0x1019f22964e0188d8230401229601a101019f22964e0188d82322962005010601a1016a020105040201f301a002018c01f35e07cc3e0bb233010006010bb201a001019f0bb25e44ac33040105d98001a00d019f05d9018c05d9805e22968033050101f301a002018c01f35e0bb233010005010506020601a1016a0646064404,0x2322962005010601a1016a020105040205d901a005d95e16e43e229633040205010bb201a001019f0bb25e44ac3304010bb28001a00bb2805e44ac803308800205d901050105d901a005d95e2296330402040105060201019401018c02140001019401018c0214000601a1016a0646064404010601a1016a18240301229601a1,0x601a1016a0646064404010601a1016a18240301229601a101019f22964e0188d8230401229601a101019f22964e0188d8]]
def b23:=[[0x1018e01018602140001018e01018602140001018c01018402140001018c01018402140001018c01018402140001018c01018402140001018c01018402140001018c01018402140001018c01018402140001018c01018402140001018b01018302140001018b01018302140001018b01018302140001018b01018302140018,0x1018f01018702140001018f01018702140001018f01018702140001018f01018702140001018f01018702140001018f01018702140001018f01018702140001018f01018702140001018e01018602140001018e0101860214]]
def b24:=[[0x907a04a2e061118b804066c2801c070101f3019d10018801f37a0bb2612dc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201018a01018202140001018a01018202140078,0x9b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb22f010005010506025b90019d0d019b05d901885b,0x44ac4044ac1f039a881c0601118b019c118b6144ac40039a881c1002050105070201019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f0166182303012296019f0101,0x5a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b61,0x803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019b0bb2,0xd019b05d901885b907a04a2e061118b804066c2801c070101f3019d10018801f37a0bb2612dc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201c0019c01c06106804006,0x3012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb22f010005010506025b90019d,0x19c02019b118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c1002050105070201019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f01661823,0xb2019e01019b0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b,0x9c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010b,0x4a2e061118b804066c2801c070101f3019d10018801f37a0bb2612dc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201018a01018202140001018a01018202140001c001,0x964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb22f010005010506025b90019d0d019b05d901885b907a,0x4044ac1f039a881c0601118b019c118b6144ac40039a881c1002050105070201019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f0166182303012296019f01019b22,0xac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac,0x8801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019b0bb25a44,0x9b05d901885b907a04a2e061118b804066c2801c070101f3019d10018801f37a0bb2612dc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201c0019c01c06106804006803a,0x2296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb22f010005010506025b90019d0d01,0x2019b118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c1002050105070201019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f016618230301,0x9e01019b0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b019c,0xc06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb201,0xe062118b804166c2801c070101f3019e10018901f37b0bb2622dc8410291b01c080007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c060105d9019d08018905d96216e4410188d81c0400060105070201018b01018302140001018b01018302140001c0019c01,0x5d96205d95c05d95a16e4410188d81c0400080101f3019e10018901f37b0bb2620bb25c2dc8410291b01c0800080106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f016702010504025b90019e0d019c05d901895b907b04a2,0x96804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c1002050105070201019101018902140001019101018902140005d9019d080189,0x118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c06222,0x16702010504025b90019e0d019c05d901895b907b04a2e062118b804166c2801c070101f3019e10018901f37b0bb2622dc8410291b01c080007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c060105d9019d08018905d96216e4410188d81c04000601050702,0x9101018902140001019101018902140005d9019d08018905d96205d95c05d95a16e4410188d81c0400080101f3019e10018901f37b0bb2620bb25c2dc8410291b01c0800080106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f,0x19f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c100205010507020101,0x60105070201018b01018302140001018b010183021400118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106,0x50106019f016702010504025b90019e0d019c05d901895b907b04a2e062118b804166c2801c070101f3019e10018901f37b0bb2622dc8410291b01c080007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c060105d9019d08018905d96216e4410188d81c0400,0x5070201019101018902140001019101018902140005d9019d08018905d96205d95c05d95a16e4410188d81c0400080101f3019e10018901f37b0bb2620bb25c2dc8410291b01c0800080106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f,0x961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c10020501,0x881c060105d9019d08018905d96216e4410188d81c04000601050702118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222,0x188d82204012296019f01019c22964b0188d82222961f050106019f016702010504025b90019e0d019c05d901895b907b04a2e062118b804166c2801c070101f3019e10018901f37b0bb2622dc8410291b01c080007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a,0x9a881c0601118b019d118b6244ac41039a881c1002050105070201019101018902140001019101018902140005d9019d08018905d96205d95c05d95a16e4410188d81c0400080101f3019e10018901f37b0bb2620bb25c2dc8410291b01c0800080106019f016706430641040106019f0167182303012296019f01019c22964b,0x964b0188d82204012296019f01019c22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f03,0xd82204012296019d01019c22964b0188d82222961f050106019d0167020105040201018b01018302140001018b010183021400118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019c22,0x1f050106019d0167020105040206019d016706430641040106019d0167182303012296019d01019c22964b0188d82204012296019d01019c22964b0188d82222961f050106019d0167020105040201019101018902140001019101018902140006019d016706430641040106019d0167182303012296019d01019c22964b0188,0x641040106019d0167182303012296019d01019c22964b0188d82204012296019d01019c22964b0188d82222961f050106019d0167020105040201019101018902140001019101018902140006019d016706430641040106019d0167182303012296019d01019c22964b0188d82204012296019d01019c22964b0188d8222296,0x4b0188d82222961f050106019d0167020105040201019101018902140001019101018902140006019d016706430641040106019d0167182303012296019d01019c22964b0188d82204012296019d01019c22964b0188d82222961f050106019d0167020105040201018b01018302140001018b01018302140006019d01670643,0x1019101018902140001019101018902140006019d016706430641040106019d0167182303012296019d01019c22964b0188d82204012296019d01019c22964b0188d82222961f050106019d0167020105040206019d016706430641040106019d0167182303012296019d01019c22964b0188d82204012296019d01019c2296,0x32040105d980019f0d019e05d9018b05d9805d22968032050101f3019f02018b01f35d0bb2320100050105060201018d01018502140001018d01018502140006019d016706430641040106019d0167182303012296019d01019c22964b0188d82204012296019d01019c22964b0188d82222961f050106019d01670201050402,0x5d95d2296320402040105060201019301018b02140001019301018b0214000601a001690645064304010601a0016918230301229601a001019e22964e01cd841c0401229601a001019e22964e22961f01cd841c05010601a00169020105040201f3019f02018b01f35d07cc3d0bb232010006010bb2019f01019e0bb25d44ac,0x5010506020601a001690645064304010601a0016918230301229601a001019e22964e01cd841c0401229601a001019e22964e22961f01cd841c05010601a00169020105040205d9019f05d95d16e43d229632040205010bb2019f01019e0bb25d44ac3204010bb280019f0bb2805d44ac803208800205d901050105d9019f,0x4304010601a0016918230301229601a001019e22964e01cd841c0401229601a001019e22964e22961f01cd841c05010601a00169020105040201f3019f02018b01f35d07cc3d0bb232010006010bb2019f01019e0bb25d44ac32040105d980019f0d019e05d9018b05d9805d22968032050101f3019f02018b01f35d0bb23201,0x1c0401229601a001019e22964e22961f01cd841c05010601a00169020105040205d9019f05d95d16e43d229632040205010bb2019f01019e0bb25d44ac3204010bb280019f0bb2805d44ac803208800205d901050105d9019f05d95d2296320402040105060201019301018b02140001019301018b0214000601a00169064506,0x1f3019f02018b01f35d07cc3d0bb232010006010bb2019f01019e0bb25d44ac32040105d980019f0d019e05d9018b05d9805d22968032050101f3019f02018b01f35d0bb2320100050105060201018d01018502140001018d0101850214000601a001690645064304010601a0016918230301229601a001019e22964e01cd84,0xb25d44ac3204010bb280019f0bb2805d44ac803208800205d901050105d9019f05d95d2296320402040105060201019301018b02140001019301018b0214000601a001690645064304010601a0016918230301229601a001019e22964e01cd841c0401229601a001019e22964e22961f01cd841c05010601a001690201050402,0x9f0d019e05d9018b05d9805d22968032050101f3019f02018b01f35d0bb232010005010506020601a001690645064304010601a0016918230301229601a001019e22964e01cd841c0401229601a001019e22964e22961f01cd841c05010601a00169020105040205d9019f05d95d16e43d229632040205010bb2019f01019e0b,0x2040105060201019301018b02140001019301018b0214000601a001690645064304010601a0016918230301229601a001019e22964e01cd841c0401229601a001019e22964e22961f01cd841c05010601a00169020105040201f3019f02018b01f35d07cc3d0bb232010006010bb2019f01019e0bb25d44ac32040105d98001,0x1a001690645064304010601a0016918230301229601a001019e22964e01cd841c0401229601a001019e22964e22961f01cd841c05010601a00169020105040205d9019f05d95d16e43d229632040205010bb2019f01019e0bb25d44ac3204010bb280019f0bb2805d44ac803208800205d901050105d9019f05d95d22963204,0xa001019f22964f22961f01cd841c05010601a0016a020105040201019401018c02140001019401018c0214000601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a020105040201018e01018602140001018e01018602140006,0x6a020105040201019401018c02140001019401018c0214000601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a02010504020601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601,0x16a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a020105040201018e01018602140001018e0101860214000601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a001,0x401229601a001019f22964f22961f01cd841c05010601a0016a02010504020601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a020105040201019401018c02140001019401018c0214000601a0016a0646064404010601a0,0x140001018e0101860214000601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a020105040201019401018c02140001019401018c0214000601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c,0x22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a020105040201019401018c02140001019401018c0214000601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a020105040201018e01018602,0x961f01cd841c05010601a0016a020105040201019401018c02140001019401018c0214000601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a02010504020601a0016a0646064404010601a0016a18230301229601a001019f,0xa0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a020105040201018e01018602140001018e0101860214000601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22,0x1a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a02010504020601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a020105040201019401018c02140001019401018c0214000601,0x601a0016a0646064404010601a0016a18230301229601a001019f22964f01cd841c0401229601a001019f22964f22961f01cd841c05010601a0016a020105040201019401018c02140001019401018c0214000601a0016a0646064404010601a0016a182303012296]]
def b25:=[[0x1018c01018402140001018c01018402140001018c01018402140001018c01018402140004]]
def b26:=[[0x907b04a2e062118b804166c2801d070101f3019e10018901f37b0bb2622dc8410291b01d080007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d060105d9019d08018905d96216e4410188d81d0400060105070201018b01018302140001018b01018302140014,0x9c22964b0188d8230401229601a001019c22964b0188d82322962005010601a00167020105040201f3019f02018901f35b07cc3b0bb230010006010bb2019f01019c0bb25b44ac30040105d980019f0d019c05d9018905d9805b22968030050101f3019f02018901f35b0bb230010005010506025b90019e0d019c05d901895b,0x44ac4144ac20039a881d0601118b019d118b6244ac41039a881d1002050105070201019101018902140001019101018902140005d9019d08018905d96216e44116e43b0188d81d0400070101f3019e10018901f37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a0016718240301229601a00101,0x5b44ac3004010bb280019f0bb2805b44ac803008800205d901050105d9019f05d95b2296300402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b62,0x803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019c22964b0188d8230401229601a001019c22964b0188d82322962005010601a00167020105040205d9019f05d95b16e43b229630040205010bb2019f01019c0bb2,0xd019c05d901895b907b04a2e062118b804166c2801d070101f3019e10018901f37b0bb2622dc8410291b01d080007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d060105d9019d08018905d96216e4410188d81d0400060105070201c0019d01c06206804106,0x301229601a001019c22964b0188d8230401229601a001019c22964b0188d82322962005010601a00167020105040201f3019f02018901f35b07cc3b0bb230010006010bb2019f01019c0bb25b44ac30040105d980019f0d019c05d9018905d9805b22968030050101f3019f02018901f35b0bb230010005010506025b90019e,0x19d02019c118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d1002050105070201019101018902140001019101018902140005d9019d08018905d96216e44116e43b0188d81d0400070101f3019e10018901f37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a001671824,0xb2019f01019c0bb25b44ac3004010bb280019f0bb2805b44ac803008800205d901050105d9019f05d95b2296300402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010409022296019d07019c2296620188d84106b4901d0501118b,0x9d01c06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019c22964b0188d8230401229601a001019c22964b0188d82322962005010601a00167020105040205d9019f05d95b16e43b229630040205010b,0x4a2e062118b804166c2801d070101f3019e10018901f37b0bb2622dc8410291b01d080007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d060105d9019d08018905d96216e4410188d81d0400060105070201018b01018302140001018b01018302140001c001,0x964b0188d8230401229601a001019c22964b0188d82322962005010601a00167020105040201f3019f02018901f35b07cc3b0bb230010006010bb2019f01019c0bb25b44ac30040105d980019f0d019c05d9018905d9805b22968030050101f3019f02018901f35b0bb230010005010506025b90019e0d019c05d901895b907b,0x4144ac20039a881d0601118b019d118b6244ac41039a881d1002050105070201019101018902140001019101018902140005d9019d08018905d96216e44116e43b0188d81d0400070101f3019e10018901f37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a0016718240301229601a001019c22,0xac3004010bb280019f0bb2805b44ac803008800205d901050105d9019f05d95b2296300402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac,0x8802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019c22964b0188d8230401229601a001019c22964b0188d82322962005010601a00167020105040205d9019f05d95b16e43b229630040205010bb2019f01019c0bb25b44,0x9c05d901895b907b04a2e062118b804166c2801d070101f3019e10018901f37b0bb2622dc8410291b01d080007010409022296019d07019c2296620188d84106b4901d0501118b019d02019c118b6244ac4144ac20039a881d060105d9019d08018905d96216e4410188d81d0400060105070201c0019d01c06206804106803b,0x229601a001019c22964b0188d8230401229601a001019c22964b0188d82322962005010601a00167020105040201f3019f02018901f35b07cc3b0bb230010006010bb2019f01019c0bb25b44ac30040105d980019f0d019c05d9018905d9805b22968030050101f3019f02018901f35b0bb230010005010506025b90019e0d01,0x2019c118b6244ac4144ac20039a881d0601118b019d118b6244ac41039a881d1002050105070201019101018902140001019101018902140005d9019d08018905d96216e44116e43b0188d81d0400070101f3019e10018901f37b0bb2620bb25c2dc8410291b01d080008010601a001670643064104010601a0016718240301,0x9f01019c0bb25b44ac3004010bb280019f0bb2805b44ac803008800205d901050105d9019f05d95b2296300402040105060201b6a0019e01b6a07b08c5c0622296804101cd84801d08800205d901070120019e207b01c06206804108802024801d010007010409022296019d07019c2296620188d84106b4901d0501118b019d,0xc06206804106803b08802024801d0100070105d9019e05d97b22966222965c0188d84106b4901d200207010601a001670643064104010601a0016718240301229601a001019c22964b0188d8230401229601a001019c22964b0188d82322962005010601a00167020105040205d9019f05d95b16e43b229630040205010bb201,0x1c0019d01]]
def b27:=[[0x1018c01018402140001018c01018402140001018c01018402140001018c01018402140001018c01018402140001018c01018402140001018c01018402140001018c01018402140001018b01018302140001018b01018302140001018b01018302140001018b0101830214000c]]
def b28:=[[0x907a04a2e061118b804066c2801c070101f3019d10018801f37a0bb2612dc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201018a01018202140001018a0101820214003c,0x4a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb23044ac12010006010506025b90019d0d019b05d901885b,0x44ac1f039a881c0601118b019c118b6144ac40039a881c1002050105070201019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f0166182303012296019f01019b2296,0xb2805a44ac8030039a88801208800205d901060105d9019e05d95a22963001cd84120402050105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac40,0x5d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019b0bb25a44ac2f04010bb280019e0b,0xe061118b804066c2801c070101f3019d10018801f37a0bb2612dc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201c0019c01c06106804006803a08801f24801c01000701,0x2204012296019f01019b22964a0188d82222961f050106019f0166020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb23044ac12010006010506025b90019d0d019b05d901885b907a04a2,0x9a881c0601118b019c118b6144ac40039a881c1002050105070201019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f0166182303012296019f01019b22964a0188d8,0xac8030039a88801208800205d901060105d9019e05d95a22963001cd84120402050105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f03,0x5d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019b0bb25a44ac2f04010bb280019e0bb2805a44,0xbb2612dc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201018a01018202140001018a01018202140001c0019c01c06106804006803a08801f24801c0100070105d9019d,0x6019f0166020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb23044ac12010006010506025b90019d0d019b05d901885b907a04a2e061118b804066c2801c070101f3019d10018801f37a,0x105070201019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f0501,0x5a22963001cd84120402050105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c100205,0x19f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019b0bb25a44ac2f04010bb280019e0bb2805a44ac8030039a88801208800205d901060105d9019e05d9,0xc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106,0x66020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb23044ac12010006010506025b90019d0d019b05d901885b907a04a2e061118b804066c2801c070101f3019d10018801f37a0bb2612d,0x1019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f01,0x1cd84120402050105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c10020501050702,0x6420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019b0bb25a44ac2f04010bb280019e0bb2805a44ac8030039a88801208800205d901060105d9019e05d95a229630,0x620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c060105d9019d08018905d96216e4410188d81c0400060105070201018b01018302140001018b01018302140001c0019c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f0166,0x19f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f016702010504025b90019e0d019c05d901895b907b04a2e062118b804166c2801c070101f3019e10018901f37b0bb2622dc8410291b01c080007010409022296019d07019c2296,0x96620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c1002050105070201019101018902140001019101018902140005d9019d08018905d96205d95c05d95a16e4410188d81c0400080101f3019e10018901f37b0bb2620bb25c2dc8410291b01c0800080106,0x106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010409022296019d07019c22,0x2dc8410291b01c080007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c060105d9019d08018905d96216e4410188d81c04000601050702118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c200207,0x18901f37b0bb2620bb25c2dc8410291b01c0800080106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f016702010504025b90019e0d019c05d901895b907b04a2e062118b804166c2801c070101f3019e10018901f37b0bb262,0x804108801f24801c010007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c1002050105070201019101018902140001019101018902140005d9019d08018905d96205d95c05d95a16e4410188d81c0400080101f3019e10,0xd9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206,0xf37b0bb2622dc8410291b01c080007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c060105d9019d08018905d96216e4410188d81c0400060105070201018b01018302140001018b010183021400118b019d118b62118b5c118b5a44ac41039a881c1002070105,0x1f3019e10018901f37b0bb2620bb25c2dc8410291b01c0800080106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f016702010504025b90019e0d019c05d901895b907b04a2e062118b804166c2801c070101f3019e10018901,0x7b01c06206804108801f24801c010007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c1002050105070201019101018902140001019101018902140005d9019d08018905d96205d95c05d95a16e4410188d81c04000801,0x1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e20,0x7b04a2e062118b804166c2801c070101f3019e10018901f37b0bb2622dc8410291b01c080007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c060105d9019d08018905d96216e4410188d81c04000601050702118b019d118b62118b5c118b5a44ac41039a881c,0x8018905d96205d95c05d95a16e4410188d81c0400080101f3019e10018901f37b0bb2620bb25c2dc8410291b01c0800080106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f016702010504025b90019e0d019c05d901895b90,0xc0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c1002050105070201019101018902140001019101018902140005d9019d,0x21400118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5,0xd901895b907b04a2e062118b804166c2801c070101f3019e10018901f37b0bb2622dc8410291b01c080007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c060105d9019d08018905d96216e4410188d81c0400060105070201018b01018302140001018b010183,0x5d9019d08018905d96205d95c05d95a16e4410188d81c0400080101f3019e10018901f37b0bb2620bb25c2dc8410291b01c0800080106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f016702010504025b90019e0d019c05,0xb6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c100205010507020101910101890214000101910101890214,0x1c04000601050702118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f0167020105040201b6a0019e01,0x22961f050106019f016702010504025b90019e0d019c05d901895b907b04a2e062118b804166c2801c070101f3019e10018901f37b0bb2622dc8410291b01c080007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c060105d9019d08018905d96216e4410188d8,0x2050105070201019101018902140001019101018902140005d9019d08018905d96205d95c05d95a16e4410188d81c0400080101f3019e10018901f37b0bb2620bb25c2dc8410291b01c0800080106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188d822,0xd82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c10,0xe4410188d81c0400060105070201018b01018302140001018b010183021400118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c22964b0188,0x4b0188d82222961f050106019f016702010504025b90019e0d019c05d901895b907b04a2e062118b804166c2801c070101f3019e10018901f37b0bb2622dc8410291b01c080007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c060105d9019d08018905d96216,0x39a881c1002050105070201019101018902140001019101018902140005d9019d08018905d96205d95c05d95a16e4410188d81c0400080101f3019e10018901f37b0bb2620bb25c2dc8410291b01c0800080106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c2296,0x22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b6244ac4144ac1f039a881c0601118b019d118b6244ac41,0x44ac4144ac1f039a881c060105d9019d08018905d96216e4410188d81c04000601050702118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f0167182303012296019f01019c22964b0188d82204012296019f01019c,0x19f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f016702010504025b90019e0d019c05d901895b907b04a2e062118b804166c2801c070101f3019e10018901f37b0bb2622dc8410291b01c080007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b62,0x6244ac4144ac1f039a881c0601118b019d118b6244ac41039a881c1002050105070201019101018902140001019101018902140005d9019d08018905d96205d95c05d95a16e4410188d81c0400080101f3019e10018901f37b0bb2620bb25c2dc8410291b01c0800080106019f016706430641040106019f0167182303012296,0x2296019f01019c22964b0188d82204012296019f01019c22964b0188d82222961f050106019f0167020105040201b6a0019e01b6a07b08c5c0622296804101cd84801c08800205d901070120019e207b01c06206804108801f24801c010007010409022296019d07019c2296620188d84106b4901c0501118b019d02019c118b,0x118b019d118b62118b5c118b5a44ac41039a881c1002070105d9019e05d97b22966222965c0188d84106b4901c2002070106019f016706430641040106019f016718230301]]
def b29:=[[0x1018b01018302140001018b01018302140001018b01018302140001018b01018302140004]]
def b30:=[[0x907a04a2e061118b804066c2801c070101f3019d10018801f37a0bb2612dc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201018a01018202140001018a01018202140014,0x9b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb22f010005010506025b90019d0d019b05d901885b,0x44ac4044ac1f039a881c0601118b019c118b6144ac40039a881c1002050105070201019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f0166182303012296019f0101,0x5a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b61,0x803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019b0bb2,0xd019b05d901885b907a04a2e061118b804066c2801c070101f3019d10018801f37a0bb2612dc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201c0019c01c06106804006,0x3012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb22f010005010506025b90019d,0x19c02019b118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c1002050105070201019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f01661823,0xb2019e01019b0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b,0x9c01c06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010b,0x4a2e061118b804066c2801c070101f3019d10018801f37a0bb2612dc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201018a01018202140001018a01018202140001c001,0x964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb22f010005010506025b90019d0d019b05d901885b907a,0x4044ac1f039a881c0601118b019c118b6144ac40039a881c1002050105070201019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f0166182303012296019f01019b22,0xac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac,0x8801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb2019e01019b0bb25a44,0x9b05d901885b907a04a2e061118b804066c2801c070101f3019d10018801f37a0bb2612dc8400291b01c080007010409022296019c07019b2296610188d84006b4901c0501118b019c02019b118b6144ac4044ac1f039a881c060105d9019c08018805d96116e4400188d81c0400060105070201c0019c01c06106804006803a,0x2296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040201f3019e02018801f35a07cc3a0bb22f010006010bb2019e01019b0bb25a44ac2f040105d980019e0d019b05d9018805d9805a2296802f050101f3019e02018801f35a0bb22f010005010506025b90019d0d01,0x2019b118b6144ac4044ac1f039a881c0601118b019c118b6144ac40039a881c1002050105070201019001018802140001019001018802140005d9019c08018805d96116e44016e43a0188d81c0400070101f3019d10018801f37a0bb2610bb25b2dc8400291b01c0800080106019f016606420640040106019f016618230301,0x9e01019b0bb25a44ac2f04010bb280019e0bb2805a44ac802f08800205d901050105d9019e05d95a22962f0402040105060201b6a0019d01b6a07a08c5c0612296804001cd84801c08800205d901070120019d207a01c06106804008801f24801c010007010409022296019c07019b2296610188d84006b4901c0501118b019c,0xc06106804006803a08801f24801c0100070105d9019d05d97a22966122965b0188d84006b4901c2002070106019f016606420640040106019f0166182303012296019f01019b22964a0188d82204012296019f01019b22964a0188d82222961f050106019f0166020105040205d9019e05d95a16e43a22962f040205010bb201,0x1c0019c01]]
def b31:=[[0x1018b01018302140001018b01018302140001018b01018302140001018b01018302140001018b01018302140001018b01018302140001018b01018302140001018b01018302140001018a01018202140001018a01018202140001018a01018202140001018a0101820214000c]]
def b32:=[[0x9c0d019a05d901875b907904a2e060118b803f66c2801b070101f3019c10018701f3790bb2602dc83f0291b01b080007010409022296019b07019a2296600188d83f06b4901b0501118b019b02019a118b6044ac3f44ac1e039a881b060105d9019b08018705d96016e43f0188d81b040006010507020101890101810214003a,0x2203012296019e01019a2296490188d82104012296019e01019a2296490188d82122961e050106019e0165020105040201f3019d02018701f35907cc390bb22e010006010bb2019d01019a0bb25944ac2e040105d980019d0d019a05d9018705d980592296802e050101f3019d02018701f3590bb22e010005010506025b9001,0x8b019b02019a118b6044ac3f44ac1e039a881b0601118b019b118b6044ac3f039a881b1002050105070201018f01018702140001018f01018702140005d9019b08018705d96016e43f16e4390188d81b0400070101f3019c10018701f3790bb2600bb25a2dc83f0291b01b0800080106019e01650641063f040106019e016518,0xbb2019d01019a0bb25944ac2e04010bb280019d0bb2805944ac802e08800205d901050105d9019d05d95922962e0402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d901070120019c207901c06006803f08801e24801b010007010409022296019b07019a2296600188d83f06b4901b050111,0x19b01c06006803f06803908801e24801b0100070105d9019c05d97922966022965a0188d83f06b4901b2002070106019e01650641063f040106019e0165182203012296019e01019a2296490188d82104012296019e01019a2296490188d82122961e050106019e0165020105040205d9019d05d95916e43922962e04020501,0x5010506025b90019c0d019a05d901875b907904a2e060118b803f66c2801b070101f3019c10018701f3790bb2602dc83f0291b01b080007010409022296019b07019a2296600188d83f06b4901b0501118b019b02019a118b6044ac3f44ac1e039a881b060105d9019b08018705d96016e43f0188d81b0400060105070201c0,0x40106019e0165182203012296019e01019a2296490188d82104012296019e01019a2296490188d82122961e050106019e0165020105040201f3019d02018701f35907cc390bb22e010006010bb2019d01019a0bb25944ac2e040105d980019d0d019a05d9018705d980592296802e050101f3019d02018701f3590bb22e0100,0x3f06b4901b0501118b019b02019a118b6044ac3f44ac1e039a881b0601118b019b118b6044ac3f039a881b1002050105070201018f01018702140001018f01018702140005d9019b08018705d96016e43f16e4390188d81b0400070101f3019c10018701f3790bb2600bb25a2dc83f0291b01b0800080106019e01650641063f,0x3922962e040205010bb2019d01019a0bb25944ac2e04010bb280019d0bb2805944ac802e08800205d901050105d9019d05d95922962e0402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d901070120019c207901c06006803f08801e24801b010007010409022296019b07019a2296600188d8,0x1018102140001c0019b01c06006803f06803908801e24801b0100070105d9019c05d97922966022965a0188d83f06b4901b2002070106019e01650641063f040106019e0165182203012296019e01019a2296490188d82104012296019e01019a2296490188d82122961e050106019e0165020105040205d9019d05d95916e4,0x10506025b90019c0d019a05d901875b907904a2e060118b803f66c2801b070101f3019c10018701f3790bb2602dc83f0291b01b080007010409022296019b07019a2296600188d83f06b4901b0501118b019b02019a118b6044ac3f44ac1e039a881b060105d9019b08018705d96016e43f0188d81b04000601050702010189,0x106019e0165182203012296019e01019a2296490188d82104012296019e01019a2296490188d82122961e050106019e0165020105040201f3019d02018701f35907cc390bb22e010006010bb2019d01019a0bb25944ac2e040105d980019d0d019a05d9018705d980592296802e050101f3019d02018701f3590bb22e010005,0x6b4901b0501118b019b02019a118b6044ac3f44ac1e039a881b0601118b019b118b6044ac3f039a881b1002050105070201018f01018702140001018f01018702140005d9019b08018705d96016e43f16e4390188d81b0400070101f3019c10018701f3790bb2600bb25a2dc83f0291b01b0800080106019e01650641063f04,0x22962e040205010bb2019d01019a0bb25944ac2e04010bb280019d0bb2805944ac802e08800205d901050105d9019d05d95922962e0402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d901070120019c207901c06006803f08801e24801b010007010409022296019b07019a2296600188d83f,0x60105070201c0019b01c06006803f06803908801e24801b0100070105d9019c05d97922966022965a0188d83f06b4901b2002070106019e01650641063f040106019e0165182203012296019e01019a2296490188d82104012296019e01019a2296490188d82122961e050106019e0165020105040205d9019d05d95916e439,0xf3590bb22e010005010506025b90019c0d019a05d901875b907904a2e060118b803f66c2801b070101f3019c10018701f3790bb2602dc83f0291b01b080007010409022296019b07019a2296600188d83f06b4901b0501118b019b02019a118b6044ac3f44ac1e039a881b060105d9019b08018705d96016e43f0188d81b0400,0x9e01650641063f040106019e0165182203012296019e01019a2296490188d82104012296019e01019a2296490188d82122961e050106019e0165020105040201f3019d02018701f35907cc390bb22e010006010bb2019d01019a0bb25944ac2e040105d980019d0d019a05d9018705d980592296802e050101f3019d02018701,0x9a2296600188d83f06b4901b0501118b019b02019a118b6044ac3f44ac1e039a881b0601118b019b118b6044ac3f039a881b1002050105070201018f01018702140001018f01018702140005d9019b08018705d96016e43f16e4390188d81b0400070101f3019c10018701f3790bb2600bb25a2dc83f0291b01b080008010601,0x19d05d95916e43922962e040205010bb2019d01019a0bb25944ac2e04010bb280019d0bb2805944ac802e08800205d901050105d9019d05d95922962e0402040105060201b6a0019c01b6a07908c5c0602296803f01cd84801b08800205d901070120019c207901c06006803f08801e24801b010007010409022296019b0701,0x8202140001018a01018202140001c0019b01c06006803f06803908801e24801b0100070105d9019c05d97922966022965a0188d83f06b4901b2002070106019e01650641063f040106019e0165182203012296019e01019a2296490188d82104012296019e01019a2296490188d82122961e050106019e0165020105040205d9,0x4025b90019d0d019b05d901885b907a04a2e061118b804066c2801b070101f3019d10018801f37a0bb2612dc8400291b01b080007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b060105d9019c08018805d96116e4400188d81b0400060105070201018a0101,0x140001019001018802140005d9019c08018805d96105d95b05d95916e4400188d81b0400080101f3019d10018801f37a0bb2610bb25b2dc8400291b01b0800080106019e016606420640040106019e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e0166020105,0x105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b1002050105070201019001018802,0x8805d96116e4400188d81b04000601050702118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e016602,0x1019b22964a0188d82122961e050106019e016602010504025b90019d0d019b05d901885b907a04a2e061118b804066c2801b070101f3019d10018801f37a0bb2612dc8400291b01b080007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b060105d9019c0801,0x8b6144ac40039a881b1002050105070201019001018802140001019001018802140005d9019c08018805d96105d95b05d95916e4400188d81b0400080101f3019d10018801f37a0bb2610bb25b2dc8400291b01b0800080106019e016606420640040106019e0166182203012296019e01019b22964a0188d82104012296019e,0x19e01019b22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b0601118b019c11,0xd9019c08018805d96116e4400188d81b0400060105070201018a01018202140001018a010182021400118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e0166182203012296019e01019b22964a0188d82104012296,0x12296019e01019b22964a0188d82122961e050106019e016602010504025b90019d0d019b05d901885b907a04a2e061118b804066c2801b070101f3019d10018801f37a0bb2612dc8400291b01b080007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b060105,0x118b019c118b6144ac40039a881b1002050105070201019001018802140001019001018802140005d9019c08018805d96105d95b05d95916e4400188d81b0400080101f3019d10018801f37a0bb2610bb25b2dc8400291b01b0800080106019e016606420640040106019e0166182203012296019e01019b22964a0188d82104,0x2104012296019e01019b22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b0601,0x118b019c02019b118b6144ac4044ac1e039a881b060105d9019c08018805d96116e4400188d81b04000601050702118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e0166182203012296019e01019b22964a0188d8,0x19e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e016602010504025b90019d0d019b05d901885b907a04a2e061118b804066c2801b070101f3019d10018801f37a0bb2612dc8400291b01b080007010409022296019c07019b2296610188d84006b4901b0501,0x1118b019c02019b118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b1002050105070201019001018802140001019001018802140005d9019c08018805d96105d95b05d95916e4400188d81b0400080101f3019d10018801f37a0bb2610bb25b2dc8400291b01b0800080106019e016606420640040106,0x106019e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010409022296019c07019b2296610188d84006b4901b05,0xb4901b0501118b019c02019b118b6144ac4044ac1e039a881b060105d9019c08018805d96116e4400188d81b0400060105070201018a01018202140001018a010182021400118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e01660642064004,0x640040106019e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e016602010504025b90019d0d019b05d901885b907a04a2e061118b804066c2801b070101f3019d10018801f37a0bb2612dc8400291b01b080007010409022296019c07019b2296610188d84006,0x4006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b10020501050702010190010188021400010190010188020105d9019c08018805d96105d95b05d95916e4400188d81b0400080101f3019d10018801f37a0bb2610bb25b2dc8400291b01b0800080106019e01660642,0x6606420640040106019e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010409022296019c07019b2296610188d8,0xb01b080007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b060105d9019c08018805d96116e4400188d81b04000601050702118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e01,0xbb2610bb25b2dc8400291b01b0800080106019e016606420640040106019e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e016602010504025b90019d0d019b05d901885b907a04a2e061118b804066c2801b070101f3019d10018801f37a0bb2612dc8400291,0x1e24801b010007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b10020501050702010190010188021400010190010188020105d9019c08018805d96105d95b05d95916e4400188d81b0400080101f3019d10018801f37a,0xd97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c0610680400880,0x612dc8400291b01b080007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b060105d9019c08018805d96116e4400188d81b0400060105070201018a01018202140001018a010182021400118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05,0x10018801f37a0bb2610bb25b2dc8400291b01b0800080106019e016606420640040106019e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e016602010504025b90019d0d019b05d901885b907a04a2e061118b804066c2801b070101f3019d10018801f37a0bb2,0x6106804008801e24801b010007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b10020501050702010190010188021400010190010188020105d9019c08018805d96105d95b05d95916e4400188d81b0400080101f3019d,0x105d9019d05d97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c0612296804001cd84801b08800205d901070120019d207a01c0,0xe061118b804066c2801b070101f3019d10018801f37a0bb2612dc8400291b01b080007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b060105d9019c08018805d96116e4400188d81b04000601050702118b019c118b61118b5b118b5944ac40039a881b100207,0x5d96105d95b05d95916e4400188d81b0400080101f3019d10018801f37a0bb2610bb25b2dc8400291b01b0800080106019e016606420640040106019e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e016602010504025b90019d0d019b05d901885b907a04a2,0x2296804001cd84801b08800205d901070120019d207a01c06106804008801e24801b010007010409022296019c07019b2296610188d84006b4901b0501118b019c02019b118b6144ac4044ac1e039a881b0601118b019c118b6144ac40039a881b10020501050702010190010188021400010190010188020105d9019c080188,0x118b019c118b61118b5b118b5944ac40039a881b1002070105d9019d05d97a22966122965b0188d84006b4901b2002070106019e016606420640040106019e0166182203012296019e01019b22964a0188d82104012296019e01019b22964a0188d82122961e050106019e0166020105040201b6a0019d01b6a07a08c5c061]]
lemma s0_0:sOk false 0 0 6 0 3 2001 b0 (none)=true:=by decide +kernel
lemma s0_1:sOk false 0 0 6 3 2 2001 b1 (none)=true:=by decide +kernel
lemma s0_2:sOk false 0 0 6 5 2 2001 b2 (none)=true:=by decide +kernel
lemma s0_3:sOk false 0 0 6 7 2 1993 b3 (none)=true:=by decide +kernel
lemma s0_4:sOk false 0 0 6 9 2 2661 b4 (none)=true:=by decide +kernel
lemma s0_5:sOk false 0 0 6 11 2 2661 b5 (none)=true:=by decide +kernel
lemma s0_6:sOk false 0 0 6 13 2 2661 b6 (none)=true:=by decide +kernel
lemma s0_7:sOk false 0 0 6 15 1 2657 b7 (none)=true:=by decide +kernel
lemma v0:cOk false 0 0 6 [(0,3),(3,2),(5,2),(7,2),(9,2),(11,2),(13,2),(15,1)]=true:=by decide +kernel
lemma s1_0:sOk false 0 1 6 0 3 1837 b8 (some (19,[(0,3),(3,4),(131,6)]))=true:=by decide +kernel
lemma s1_1:sOk false 0 1 6 3 1 6041 b9 (some (19,[(0,3),(3,4),(132,6)]))=true:=by decide +kernel
lemma s1_2:sOk false 0 1 6 4 3 1857 b10 (some (19,[(0,3),(3,4),(130,6)]))=true:=by decide +kernel
lemma s1_3:sOk false 0 1 6 7 1 5269 b11 (some (19,[(0,3),(3,4),(132,6)]))=true:=by decide +kernel
lemma s1_4:sOk false 0 1 6 8 3 1589 b12 (some (19,[(0,3),(3,4),(130,6)]))=true:=by decide +kernel
lemma s1_5:sOk false 0 1 6 11 1 4009 b13 (some (19,[(0,3),(3,4),(131,6)]))=true:=by decide +kernel
lemma s1_6:sOk false 0 1 6 12 1 21 b14 (some (19,[(0,3),(3,4),(130,6)]))=true:=by decide +kernel
lemma s1_7:sOk false 0 1 6 13 2 1569 b15 (some (19,[(0,3),(3,4),(129,6)]))=true:=by decide +kernel
lemma s1_8:sOk false 0 1 6 15 1 3961 b16 (none)=true:=by decide +kernel
lemma v1:cOk false 0 1 6 [(0,3),(3,1),(4,3),(7,1),(8,3),(11,1),(12,1),(13,2),(15,1)]=true:=by decide +kernel
lemma s2_0:sOk false 0 2 6 0 1 73 b17 (some (20,[(132,1),(140,1)]))=true:=by decide +kernel
lemma s2_1:sOk false 0 2 6 1 1 3121 b18 (some (20,[(132,1),(140,1)]))=true:=by decide +kernel
lemma s2_2:sOk false 0 2 6 2 1 217 b19 (some (20,[(131,1),(139,1)]))=true:=by decide +kernel
lemma s2_3:sOk false 0 2 6 3 1 9117 b20 (some (20,[(132,1),(140,1)]))=true:=by decide +kernel
lemma s2_4:sOk false 0 2 6 4 1 73 b21 (some (20,[(131,1),(139,1)]))=true:=by decide +kernel
lemma s2_5:sOk false 0 2 6 5 1 3121 b22 (some (20,[(131,1),(139,1)]))=true:=by decide +kernel
lemma s2_6:sOk false 0 2 6 6 1 217 b23 (some (20,[(130,1),(138,1)]))=true:=by decide +kernel
lemma s2_7:sOk false 0 2 6 7 1 7657 b24 (some (20,[(132,1),(140,1)]))=true:=by decide +kernel
lemma s2_8:sOk false 0 2 6 8 1 37 b25 (some (20,[(131,1),(139,1)]))=true:=by decide +kernel
lemma s2_9:sOk false 0 2 6 9 1 2565 b26 (some (20,[(131,1),(139,1)]))=true:=by decide +kernel
lemma s2_10:sOk false 0 2 6 10 1 109 b27 (some (20,[(130,1),(138,1)]))=true:=by decide +kernel
lemma s2_11:sOk false 0 2 6 11 1 6597 b28 (some (20,[(131,1),(139,1)]))=true:=by decide +kernel
lemma s2_12:sOk false 0 2 6 12 1 37 b29 (some (20,[(130,1),(138,1)]))=true:=by decide +kernel
lemma s2_13:sOk false 0 2 6 13 1 2565 b30 (some (20,[(130,1),(138,1)]))=true:=by decide +kernel
lemma s2_14:sOk false 0 2 6 14 1 109 b31 (some (20,[(129,1),(137,1)]))=true:=by decide +kernel
lemma s2_15:sOk false 0 2 6 15 1 6527 b32 (none)=true:=by decide +kernel
lemma v2:cOk false 0 2 6 [(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,1)]=true:=by decide +kernel
def nes:List (Nat×Nat):=[(0,0),(0,1),(0,2)]
def inls:List (Bool×Nat×Nat×Nat×List (List Nat)):=[]
lemma ne_ok:nes.all (fun p => neOk leafXI leafYI p.1 p.2)=true:=by decide +kernel
lemma inl_ok:inls.all (fun (ee,ix,iy,nb,bs) => inlRun leafXB leafYB leafXI leafYI ee ix iy nb bs)=true:=rfl
def sls:List SlRec:=[(false,0,0,6,[(0,3,2001,b0,none),(3,2,2001,b1,none),(5,2,2001,b2,none),(7,2,1993,b3,none),(9,2,2661,b4,none),(11,2,2661,b5,none),(13,2,2661,b6,none),(15,1,2657,b7,none)]),(false,0,1,6,[(0,3,1837,b8,some (19,[(0,3),(3,4),(131,6)])),(3,1,6041,b9,some (19,[(0,3),(3,4),(132,6)])),(4,3,1857,b10,some (19,[(0,3),(3,4),(130,6)])),(7,1,5269,b11,some (19,[(0,3),(3,4),(132,6)])),(8,3,1589,b12,some (19,[(0,3),(3,4),(130,6)])),(11,1,4009,b13,some (19,[(0,3),(3,4),(131,6)])),(12,1,21,b14,some (19,[(0,3),(3,4),(130,6)])),(13,2,1569,b15,some (19,[(0,3),(3,4),(129,6)])),(15,1,3961,b16,none)]),(false,0,2,6,[(0,1,73,b17,some (20,[(132,1),(140,1)])),(1,1,3121,b18,some (20,[(132,1),(140,1)])),(2,1,217,b19,some (20,[(131,1),(139,1)])),(3,1,9117,b20,some (20,[(132,1),(140,1)])),(4,1,73,b21,some (20,[(131,1),(139,1)])),(5,1,3121,b22,some (20,[(131,1),(139,1)])),(6,1,217,b23,some (20,[(130,1),(138,1)])),(7,1,7657,b24,some (20,[(132,1),(140,1)])),(8,1,37,b25,some (20,[(131,1),(139,1)])),(9,1,2565,b26,some (20,[(131,1),(139,1)])),(10,1,109,b27,some (20,[(130,1),(138,1)])),(11,1,6597,b28,some (20,[(131,1),(139,1)])),(12,1,37,b29,some (20,[(130,1),(138,1)])),(13,1,2565,b30,some (20,[(130,1),(138,1)])),(14,1,109,b31,some (20,[(129,1),(137,1)])),(15,1,6527,b32,none)])]
lemma cv_ok:sls.all (fun (ee,ix,iy,d,ps) => cvOk leafXB leafYB leafXI leafYI ee ix iy d (ps.map fun (st,ln,_,_,_) => (st,ln)))=true:=by simp only [sls,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]; exact ⟨v0,v1,v2⟩
lemma sl_ok:sls.all (fun (ee,ix,iy,d,ps) => ps.all fun (st,ln,nb,bs,nx) => slRun leafXB leafYB leafXI leafYI ee ix iy d st ln nb bs nx)=true:=by
  simp only [sls,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨⟨s0_0,s0_1,s0_2,s0_3,s0_4,s0_5,s0_6,s0_7⟩,?_⟩
  refine ⟨⟨s1_0,s1_1,s1_2,s1_3,s1_4,s1_5,s1_6,s1_7,s1_8⟩,?_⟩
  exact ⟨s2_0,s2_1,s2_2,s2_3,s2_4,s2_5,s2_6,s2_7,s2_8,s2_9,s2_10,s2_11,s2_12,s2_13,s2_14,s2_15⟩
lemma cov_ok:certCovOk 1 3 inls sls nes=true:=by decide +kernel
end Erdos1062Closure
theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro e x y hxlo hxhi hylo hyhi hsol
  exact Erdos1062Closure.certGrid_sound (e := e) (x := x) (y := y) (by decide) (by decide) (by decide) (by decide)
    (by rwa [(by norm_num [Erdos1062Closure.qVal] : Erdos1062Closure.qVal (4, 5) = 4 / 5)]) (by rwa [(by norm_num [Erdos1062Closure.qVal] : Erdos1062Closure.qVal (512, 625) = 512 / 625)]) (by rwa [(by norm_num [Erdos1062Closure.qVal] : Erdos1062Closure.qVal (19683, 33614) = 19683 / 33614)]) (by rwa [(by norm_num [Erdos1062Closure.qVal] : Erdos1062Closure.qVal (2187, 3500) = 2187 / 3500)])
    Erdos1062Closure.hx_ok Erdos1062Closure.hy_ok Erdos1062Closure.cov_ok Erdos1062Closure.ne_ok Erdos1062Closure.inl_ok Erdos1062Closure.cv_ok Erdos1062Closure.sl_ok hsol
