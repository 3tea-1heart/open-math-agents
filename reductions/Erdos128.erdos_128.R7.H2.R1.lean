import OMAReductions.R_Erdos128_erdos_128_R7
import Mathlib.Data.Nat.Bitwise
/-!
# Local one-sided edit stability around balanced Petersen blow-ups
With ten equal Petersen labels (the two-subsets of a five-set), a triangle-free
graph can have arbitrary missing lawful edges. A maximum off-template degree
of n/40 still guarantees an actual integral half with at most n²/50 edges.

The 30 candidate halves contain a four-edge star and a fifth label avoiding
its center. In a uniformly random trial, a legal pair occurs four times, a
forbidden pair of distinct labels eight times, and a single label fifteen times.
A forbidden edge has one common lawful label if its endpoints have different
labels, three otherwise. Triangle-freeness forces a missing edge to every
vertex in each of these labels; each missing edge is charged by at most twice
the local budget. Thus the loss over forbidden pairs fits within the missing-edge
credit. No fractional rounding or spectral hypothesis is needed.

This fixes the balanced locally controlled Petersen case of the parent. The two
remaining cases differ by whether an unequally sized locally controlled Petersen
template exists. The original problem is still open. Qualitative stability near
Petersen blow-ups is due to Norin and Yepremyan (arXiv:1311.5818); this is a
specific finite local bound, not a first-stability claim. The incidence counting
adapts @damred's on-main local pentagon reduction; its induced-edge counting
identity is due to @ashnewmanjones.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R7_H2_R1
open Finset SimpleGraph
open scoped Classical
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem hitMass :
  let trial (t:Fin 30):ℕ:=(#[31,47,79,143,271,527,115,117,121,241,369,625,403,406,410,434,466,914,677,678,684,692,740,932,841,842,844,856,872,968]:Array ℕ)[t.val]?.getD 0;
  let hit (t:Fin 30)(j:Fin 10):ℕ:=if (trial t).testBit j.val then 1 else 0;
  ∀t:Fin 30,(∑j:Fin 10,hit t j)=5 :=by
  intro trial hit
  have hitMass:∀t:Fin 30,(∑j:Fin 10,hit t j)=5:=by decide +kernel
  exact @hitMass

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem hitGram :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  let trial (t:Fin 30):ℕ:=(#[31,47,79,143,271,527,115,117,121,241,369,625,403,406,410,434,466,914,677,678,684,692,740,932,841,842,844,856,872,968]:Array ℕ)[t.val]?.getD 0;
  let hit (t:Fin 30)(j:Fin 10):ℕ:=if (trial t).testBit j.val then 1 else 0;
  ∀i j:Fin 10,(∑t:Fin 30,hit t i*hit t j)=if i=j then 15 else if legal i j then 4 else 8 :=by
  intro site legal trial hit
  have hitGram:∀i j:Fin 10,(∑t:Fin 30,hit t i*hit t j)=if i=j then 15 else if legal i j then 4 else 8:=by decide +kernel
  exact @hitGram

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem legalLoop :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  ∀i:Fin 10,legal i i=false :=by
  intro site legal
  have legalLoop:∀i:Fin 10,legal i i=false:=by decide +kernel
  exact @legalLoop

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem legalSym :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  ∀i j:Fin 10,legal i j=legal j i :=by
  intro site legal
  have legalSym:∀i j:Fin 10,legal i j=legal j i:=by decide +kernel
  exact @legalSym

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem commonCount :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  ∀i j:Fin 10,(∑h:Fin 10,if legal i h=true ∧ legal j h=true then 1 else 0)=
   (if i=j then 3 else if legal i j then 0 else 1) :=by
  intro site legal
  have commonCount:∀i j:Fin 10,(∑h:Fin 10,if legal i h=true ∧ legal j h=true then 1 else 0)=
   (if i=j then 3 else if legal i j then 0 else 1):=by decide +kernel
  exact @commonCount

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
    (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
  simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem sum_mark :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) :=by
  intro mark
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R7_H2_R1.sum_guard
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  exact @sum_mark

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem sumClassFunc {V:Type}[Fintype V](C:V→ Fin 10)(k:ℕ)
 (eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k)(f:Fin 10→ ℚ):
 (∑v:V,f (C v))=(k:ℚ)*(∑j:Fin 10,f j):=by
 classical
 have pick(v:V):f (C v)=∑j:Fin 10,if C v=j then f j else 0:=by simp
 calc (∑v:V,f (C v))=∑v:V,∑j:Fin 10,if C v=j then f j else 0:=by apply sum_congr rfl;intro v _;exact pick v
      _=∑j:Fin 10,∑v:V,if C v=j then f j else 0:=sum_comm
      _=(k:ℚ)*(∑j:Fin 10,f j):=by
        rw[mul_sum];apply sum_congr rfl;intro j _
        let S:Finset V:=univ.filter fun v=>C v=j
        have mh(v:V):v∈S ↔ C v=j:=by simp[S]
        simp_rw[←mh];rw[sum_guard S (fun _=>f j)]
        simp only[sum_const,nsmul_eq_mul];rw[show S.card=k from eq j]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem tenMass {V:Type}[Fintype V](C:V→ Fin 10)(k:ℕ)
 (eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k):Fintype.card V=10*k:=by
 have h:=sumClassFunc C k eq (fun _=>1)
 simp only[sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin]at h
 exact_mod_cast (mul_comm (k:ℚ) 10 ▸ h)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem defectSym :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ legal (C u) (C v)=false then 1 else 0;
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 10) (u v:V), defect G C u v=defect G C v u :=by
  intro site legal defect
  have legalSym : ∀i j:Fin 10,legal i j=legal j i := @OMA.R_Erdos128_erdos_128_R7_H2_R1.legalSym
  have defectSym {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):
   defect G C u v=defect G C v u:=by
   by_cases ed:G.Adj u v
   · simp[defect,ed,ed.symm,legalSym (C u) (C v)]
   · have neg:¬G.Adj v u:=fun e=>ed e.symm
     simp[defect,ed,neg]
  exact @defectSym

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem witnessRow :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ legal (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v w:V):ℚ:=
   defect G C u v*(if legal (C u) (C w)=true ∧ legal (C v) (C w)=true then 1 else 0);
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 10) (k:ℕ) (_eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k) (u v:V), (∑w:V,witness G C u v w)=(k:ℚ)*(defect G C u v+2*diagonalDefect G C u v) :=by
  intro site legal defect diagonalDefect witness
  have legalLoop : ∀i:Fin 10,legal i i=false := @OMA.R_Erdos128_erdos_128_R7_H2_R1.legalLoop
  have commonCount : ∀i j:Fin 10,(∑h:Fin 10,if legal i h=true ∧ legal j h=true then 1 else 0)=
     (if i=j then 3 else if legal i j then 0 else 1) := @OMA.R_Erdos128_erdos_128_R7_H2_R1.commonCount
  have sumClassFunc : ∀ {V:Type} [Fintype V] (C:V→ Fin 10) (k:ℕ) (_eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k) (f:Fin 10→ ℚ), (∑v:V,f (C v))=(k:ℚ)*(∑j:Fin 10,f j) := @OMA.R_Erdos128_erdos_128_R7_H2_R1.sumClassFunc
  have witnessRow {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(k:ℕ)
   (eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k)(u v:V):
   (∑w:V,witness G C u v w)=(k:ℚ)*(defect G C u v+2*diagonalDefect G C u v):=by
   unfold witness;rw[←mul_sum]
   have h:=sumClassFunc C k eq (fun j=>if legal (C u) j=true ∧ legal (C v) j=true then (1:ℚ) else 0)
   rw[h]
   have hc:(∑j:Fin 10,if legal (C u) j=true ∧ legal (C v) j=true then (1:ℚ) else 0)=
       (if C u=C v then (3:ℚ) else if legal (C u) (C v) then 0 else 1):=by
     exact_mod_cast commonCount (C u) (C v)
   rw[hc]
   by_cases ed:G.Adj u v
   · by_cases sm:C u=C v
     · rw[if_pos sm]
       simp only[defect,diagonalDefect,ed,sm,legalLoop,and_self,if_true];ring
     · by_cases ca:legal (C u) (C v)=true
       · simp[defect,diagonalDefect,ed,sm,ca]
       · have cc:legal (C u) (C v)=false:=by simpa using ca
         simp[defect,diagonalDefect,ed,sm,cc]
   · simp[defect,diagonalDefect,ed]
  exact @witnessRow

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem witnessPoint :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ legal (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if legal (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v w:V):ℚ:=
   defect G C u v*(if legal (C u) (C w)=true ∧ legal (C v) (C w)=true then 1 else 0);
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 10) (u v w:V), witness G C u v w≤
   defect G C u v*(missing G C u w+missing G C v w) :=by
  intro site legal defect missing witness
  have witnessPoint {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 10)(u v w:V):witness G C u v w≤
   defect G C u v*(missing G C u w+missing G C v w):=by
   have nt:G.Adj u v → G.Adj u w → ¬G.Adj v w:=fun e f g=>tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,g⟩)
   by_cases a:G.Adj u v <;>by_cases b:G.Adj u w <;>by_cases c:G.Adj v w <;>
    by_cases x:legal (C u) (C w)=true <;>by_cases y:legal (C v) (C w)=true <;>by_cases z:legal (C u) (C v)=true <;>
    first | exact False.elim (nt a b c) | norm_num [witness,defect,missing,a,b,c,x,y,z]
  exact @witnessPoint

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem defectRow :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  let _mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ legal (C u) (C v)=false then 1 else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 10) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card:ℚ) :=by
  intro site legal mark defect
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R7_H2_R1.sum_mark
  have defectRow {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u:V):
   (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card:ℚ):=by
   classical
   let A:Finset V:=univ.filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false
   have eh(v:V):defect G C u v=mark A v:=by simp[defect,mark,A]
   simp_rw[eh];exact sum_mark A
  exact @defectRow

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem accountDefects :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ legal (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if legal (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let _witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v w:V):ℚ:=
   defect G C u v*(if legal (C u) (C w)=true ∧ legal (C v) (C w)=true then 1 else 0);
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 10) (k d:ℕ) (_eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card≤d), (k:ℚ)*((∑u:V,∑v:V,defect G C u v)+2*(∑u:V,∑v:V,diagonalDefect G C u v))≤
        2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w) :=by
  intro site legal defect diagonalDefect missing witness
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 10) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R7_H2_R1.defectSym
  have witnessRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 10) (k:ℕ) (_eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k) (u v:V), (∑w:V,witness G C u v w)=(k:ℚ)*(defect G C u v+2*diagonalDefect G C u v) := @OMA.R_Erdos128_erdos_128_R7_H2_R1.witnessRow
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 10) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @OMA.R_Erdos128_erdos_128_R7_H2_R1.witnessPoint
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 10) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card:ℚ) := @OMA.R_Erdos128_erdos_128_R7_H2_R1.defectRow
  have accountDefects {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 10)(k d:ℕ)(eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k)
   (degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card≤d):
   (k:ℚ)*((∑u:V,∑v:V,defect G C u v)+2*(∑u:V,∑v:V,diagonalDefect G C u v))≤
        2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w):=by
   let row(u:V):ℚ:=∑w:V,missing G C u w
   have row0(u:V):0≤row u:=sum_nonneg (fun _ _=> by dsimp[missing];split <;>norm_num)
   have drow(u:V):(∑v:V,defect G C u v)≤(d:ℚ):=by rw[defectRow];exact_mod_cast degree u
   have rows(u v:V):(∑w:V,defect G C u v*(missing G C u w+missing G C v w))=
        defect G C u v*row u+defect G C u v*row v:=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sym:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have a: (∑u:V,∑v:V,defect G C u v*row u)≤(d:ℚ)*(∑u:V,row u):=by
     rw[mul_sum];apply sum_le_sum;intro u _;rw[←sum_mul]
     exact mul_le_mul_of_nonneg_right (drow u) (row0 u)
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>witnessPoint G tri C u v w)))
   simp_rw[witnessRow G C k eq,rows]at top
   simp only[←mul_sum,sum_add_distrib]at top
   rw[sym]at top
   change _≤2*(d:ℚ)*(∑u:V,row u)
   linarith only[top,a]
  exact @accountDefects

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem defectBudget :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ legal (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if legal (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 10) (k d:ℕ) (_eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k) (_hp:0<k) (_cap:4*d≤k) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card≤d), 8*(∑u:V,∑v:V,defect G C u v)+7*(∑u:V,∑v:V,diagonalDefect G C u v)≤4*(∑u:V,∑w:V,missing G C u w) :=by
  intro site legal defect diagonalDefect missing
  have accountDefects : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 10) (k d:ℕ) (_eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card≤d), (k:ℚ)*((∑u:V,∑v:V,defect G C u v)+2*(∑u:V,∑v:V,diagonalDefect G C u v))≤
          2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w) := @OMA.R_Erdos128_erdos_128_R7_H2_R1.accountDefects
  have defectBudget {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 10)(k d:ℕ)(eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k)
   (hp:0<k)(cap:4*d≤k)
   (degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card≤d):
   8*(∑u:V,∑v:V,defect G C u v)+7*(∑u:V,∑v:V,diagonalDefect G C u v)≤4*(∑u:V,∑w:V,missing G C u w):=by
   let D:ℚ:=∑u:V,∑v:V,defect G C u v;let Z:ℚ:=∑u:V,∑v:V,diagonalDefect G C u v
   let M:ℚ:=∑u:V,∑w:V,missing G C u w
   have a:=accountDefects G tri C k d eq degree
   change (k:ℚ)*(D+2*Z)≤2*(d:ℚ)*M at a
   have m0:0≤M:=sum_nonneg fun u _=>sum_nonneg fun w _=>by dsimp[missing];split <;>norm_num
   have z0:0≤Z:=sum_nonneg fun u _=>sum_nonneg fun v _=>by dsimp[diagonalDefect];split <;>norm_num
   have c:4*(d:ℚ)≤k:=by exact_mod_cast cap
   have h:(k:ℚ)*(2*(D+2*Z))≤(k:ℚ)*M:=by nlinarith only[a,mul_nonneg (sub_nonneg.mpr c) m0]
   have h':2*(D+2*Z)≤M:=le_of_mul_le_mul_left h (by exact_mod_cast hp)
   change 8*D+7*Z≤4*M
   linarith only[h',z0]
  exact @defectBudget

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem tripleSwap {T V:Type}[Fintype T][Fintype V](f:T→V→V→ℚ):
 (∑t,∑u,∑v,f t u v)=∑u,∑v,∑t,f t u v:=by
 calc (∑t,∑u,∑v,f t u v)=∑u,∑t,∑v,f t u v:=sum_comm
      _= _:=sum_congr rfl fun _ _=>sum_comm

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem induced :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let actual {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→ℚ):ℚ:=
   ∑u,∑v,if G.Adj u v then f u*f v else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), actual G (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) :=by
  intro mark actual
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R7_H2_R1.sum_guard
  have induced {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
   actual G (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   have one (x:V):(∑y:V,if G.Adj x y then mark S y else 0)=(#(S.filter (G.Adj x)):ℚ):=by
     calc _=∑y:V,if y∈S then (if G.Adj x y then (1:ℚ) else 0) else 0:=by
           apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈S <;>simp[e,k,mark]
          _= _:=by rw[sum_guard,←sum_filter];simp
   have cnt:actual G (mark S)=(∑x∈S,#(S.filter (G.Adj x)):ℕ):=by
     unfold actual
     calc _=∑x:V,if x∈S then (#(S.filter (G.Adj x)):ℚ) else 0:=by
           apply sum_congr rfl;intro x _;by_cases h:x∈S
           · simp only[h,mark,↓reduceIte,one_mul];simpa [mark]using one x
           · simp [mark,h]
          _= _:=by rw[sum_guard,Nat.cast_sum]
   rw[cnt,←OMA.R_Erdos128_erdos_128_R7.two_mul_induce];push_cast;rfl
  exact @induced

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem fullSum :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  let full (i j:Fin 10):ℚ:=if legal i j then 4 else 0;
  (∑i:Fin 10,∑j:Fin 10,full i j)=120 :=by
  intro site legal full
  have fullSum : (∑i:Fin 10,∑j:Fin 10,full i j)=120:=by decide +kernel
  exact @fullSum

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem feeCount :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  let trial (t:Fin 30):ℕ:=(#[31,47,79,143,271,527,115,117,121,241,369,625,403,406,410,434,466,914,677,678,684,692,740,932,841,842,844,856,872,968]:Array ℕ)[t.val]?.getD 0;
  let hit (t:Fin 30)(j:Fin 10):ℕ:=if (trial t).testBit j.val then 1 else 0;
  let fee (i j:Fin 10):ℚ:=if i=j then 15 else if legal i j then 4 else 8;
  ∀ (i j:Fin 10), (∑t:Fin 30,(hit t i:ℚ)*(hit t j:ℚ))=fee i j :=by
  intro site legal trial hit fee
  have hitGram : ∀i j:Fin 10,(∑t:Fin 30,hit t i*hit t j)=if i=j then 15 else if legal i j then 4 else 8 := @OMA.R_Erdos128_erdos_128_R7_H2_R1.hitGram
  have feeCount(i j:Fin 10): (∑t:Fin 30,(hit t i:ℚ)*(hit t j:ℚ))=fee i j:=by
   unfold fee;exact_mod_cast hitGram i j
  exact @feeCount

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem point :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ legal (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if legal (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let fee (i j:Fin 10):ℚ:=if i=j then 15 else if legal i j then 4 else 8;
  let full (i j:Fin 10):ℚ:=if legal i j then 4 else 0;
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→Fin 10) (u v:V), (if G.Adj u v then fee (C u) (C v) else 0)+4*missing G C u v=
    full (C u) (C v)+8*defect G C u v+7*diagonalDefect G C u v :=by
  intro site legal defect diagonalDefect missing fee full
  have legalLoop : ∀i:Fin 10,legal i i=false := @OMA.R_Erdos128_erdos_128_R7_H2_R1.legalLoop
  have point {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→Fin 10)(u v:V):
    (if G.Adj u v then fee (C u) (C v) else 0)+4*missing G C u v=
    full (C u) (C v)+8*defect G C u v+7*diagonalDefect G C u v:=by
   by_cases sm:C u=C v
   · have il:legal (C u) (C v)=false:=by rw[sm,legalLoop]
     by_cases e:G.Adj u v <;>norm_num [fee,full,missing,diagonalDefect,defect,e,il,sm,legalLoop]
   · cases il:legal (C u) (C v) <;>by_cases e:G.Adj u v <;>norm_num [fee,full,missing,diagonalDefect,defect,e,il,sm]
  exact @point

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem balancedPetersen40 :
  let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
  let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
  let trial (t:Fin 30):ℕ:=(#[31,47,79,143,271,527,115,117,121,241,369,625,403,406,410,434,466,914,677,678,684,692,740,932,841,842,844,856,872,968]:Array ℕ)[t.val]?.getD 0;
  let _hit (t:Fin 30)(j:Fin 10):ℕ:=if (trial t).testBit j.val then 1 else 0;
  let _mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let _defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ legal (C u) (C v)=false then 1 else 0;
  let _diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let _missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 10)(u v:V):ℚ:=
   if legal (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let _actual {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](f:V→ℚ):ℚ:=
   ∑u,∑v,if G.Adj u v then f u*f v else 0;
  let _fee (i j:Fin 10):ℚ:=if i=j then 15 else if legal i j then 4 else 8;
  let _full (i j:Fin 10):ℚ:=if legal i j then 4 else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (C:V→Fin 10) (k:ℕ) (_eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k) (_localCap:∀u:V,40*((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card≤Fintype.card V), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro site legal trial hit mark defect diagonalDefect missing actual fee full
  have hitMass : ∀t:Fin 30,(∑j:Fin 10,hit t j)=5 := @OMA.R_Erdos128_erdos_128_R7_H2_R1.hitMass
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R7_H2_R1.sum_mark
  have sumClassFunc : ∀ {V:Type} [Fintype V] (C:V→ Fin 10) (k:ℕ) (_eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k) (f:Fin 10→ ℚ), (∑v:V,f (C v))=(k:ℚ)*(∑j:Fin 10,f j) := @OMA.R_Erdos128_erdos_128_R7_H2_R1.sumClassFunc
  have tenMass : ∀ {V:Type} [Fintype V] (C:V→ Fin 10) (k:ℕ) (_eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k), Fintype.card V=10*k := @OMA.R_Erdos128_erdos_128_R7_H2_R1.tenMass
  have defectBudget : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 10) (k d:ℕ) (_eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k) (_hp:0<k) (_cap:4*d≤k) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card≤d), 8*(∑u:V,∑v:V,defect G C u v)+7*(∑u:V,∑v:V,diagonalDefect G C u v)≤4*(∑u:V,∑w:V,missing G C u w) := @OMA.R_Erdos128_erdos_128_R7_H2_R1.defectBudget
  have tripleSwap : ∀ {T V:Type} [Fintype T] [Fintype V] (f:T→V→V→ℚ), (∑t,∑u,∑v,f t u v)=∑u,∑v,∑t,f t u v := @OMA.R_Erdos128_erdos_128_R7_H2_R1.tripleSwap
  have induced : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), actual G (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R7_H2_R1.induced
  have fullSum : (∑i:Fin 10,∑j:Fin 10,full i j)=120 := @OMA.R_Erdos128_erdos_128_R7_H2_R1.fullSum
  have feeCount : ∀ (i j:Fin 10), (∑t:Fin 30,(hit t i:ℚ)*(hit t j:ℚ))=fee i j := @OMA.R_Erdos128_erdos_128_R7_H2_R1.feeCount
  have point : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→Fin 10) (u v:V), (if G.Adj u v then fee (C u) (C v) else 0)+4*missing G C u v=
      full (C u) (C v)+8*defect G C u v+7*diagonalDefect G C u v := @OMA.R_Erdos128_erdos_128_R7_H2_R1.point
  have balancedPetersen40 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (C:V→Fin 10)(k:ℕ)(eq:∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k)
   (localCap:∀u:V,40*((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card≤Fintype.card V):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   have order:=tenMass C k eq
   by_cases zero:k=0
   · have card:Fintype.card V=0:=by simp[order,zero]
     refine ⟨∅,by simp[card],?_⟩
     have he:=OMA.R_Erdos128_erdos_128_R7.two_mul_induce G (∅:Finset V)
     simp only[sum_empty] at he
     simp only[card,zero_pow (by decide : 2 ≠ 0)]
     omega
   let D:=Fintype.card V/40
   have deg(u:V):((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card≤D:=by
     have h:=localCap u;dsimp[D];omega
   have bound:4*D≤k:=by dsimp[D];omega
   have cost:=defectBudget G tri C k D eq (Nat.pos_of_ne_zero zero) bound deg
   have exactFull:(∑u:V,∑v:V,full (C u) (C v))=120*(k:ℚ)^2:=by
     have one (u:V):(∑v:V,full (C u) (C v))=(k:ℚ)*∑j:Fin 10,full (C u) j:=sumClassFunc C k eq _
     simp_rw[one]
     rw[←mul_sum,sumClassFunc C k eq (fun i=>∑j:Fin 10,full i j),fullSum];ring
   let a(t:Fin 30)(u:V):ℚ:=hit t (C u)
   let A(t:Fin 30):ℚ:=actual G (a t)
   have swap:(∑t:Fin 30,A t)=∑u:V,∑v:V,if G.Adj u v then fee (C u) (C v) else 0:=by
     dsimp only[A,actual];rw[tripleSwap]
     apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
     by_cases e:G.Adj u v
     · simpa only[e,if_true,a]using feeCount (C u) (C v)
     · simp[e]
   have acc:=sum_congr (s₁:=(univ:Finset V)) rfl (fun u _=>sum_congr (s₁:=(univ:Finset V)) rfl (fun v _=>point G C u v))
   simp only[sum_add_distrib,←mul_sum]at acc
   rw[←swap,exactFull]at acc
   have average:(∑t:Fin 30,A t)≤120*(k:ℚ)^2:=by linarith only[acc,cost]
   obtain ⟨t,gt⟩:∃t:Fin 30,A t≤4*(k:ℚ)^2:=by
     by_contra! h
     have low:=sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin 30))) univ_nonempty (fun t _=>h t)
     simp only[sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]at low
     norm_num at low;linarith only[average,low]
   let S:Finset V:=univ.filter fun v=>(trial t).testBit (C v).val
   have select(v:V):mark S v=a t v:=by
     cases e:(trial t).testBit (C v).val <;>simp[mark,S,a,hit,e]
   have m:(∑j:Fin 10,(hit t j:ℚ))=5:=by exact_mod_cast hitMass t
   have card: (S.card:ℚ)=(k:ℚ)*5:=by
     rw[←sum_mark];simp_rw[select]
     exact (sumClassFunc C k eq (fun j=>(hit t j:ℚ))).trans (by rw[m])
   have val: A t=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
     change actual G (a t)=_;rw[show a t=mark S from funext (fun v=>(select v).symm),induced]
   have exactcard: S.card=k*5:=by exact_mod_cast card
   refine ⟨S,by omega,?_⟩
   rw[val]at gt
   rw[order]
   suffices h : (50:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(10*(k:ℚ))^2 by exact_mod_cast h
   nlinarith only[gt]
  exact @balancedPetersen40

/-- A potentially unequal locally controlled Petersen template exists, but none has ten equal fibres. -/
def H1 : Prop :=
 let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
 let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 ¬ (∃ C:V→ Fin 5,30*(∑u:V,((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card)≤(Fintype.card V)^2) → ¬ (∃ C:V→ Fin 5,(∀u:V,48*((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card≤ Fintype.card V) ∨ (∃k:ℕ,(∀j:Fin 5,((Finset.univ:Finset V).filter fun v=>C v=j).card=k) ∧ (∀u:V,30*((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card≤ Fintype.card V))) →
 (∃C:V→Fin 10,(∀u:V,40*((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card ≤ Fintype.card V)) → ¬ (∃C:V→Fin 10,∃k:ℕ,(∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k) ∧ (∀u:V,40*((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card ≤ Fintype.card V)) → ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

/-- No locally controlled Petersen template remains, in addition to the parent pentagon exclusions. -/
def H2 : Prop :=
 let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
 let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 ¬ (∃ C:V→ Fin 5,30*(∑u:V,((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card)≤(Fintype.card V)^2) → ¬ (∃ C:V→ Fin 5,(∀u:V,48*((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card≤ Fintype.card V) ∨ (∃k:ℕ,(∀j:Fin 5,((Finset.univ:Finset V).filter fun v=>C v=j).card=k) ∧ (∀u:V,30*((Finset.univ:Finset V).filter fun v=>G.Adj u v ∧ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) (C u) (C v)=false).card≤ Fintype.card V))) →
 ¬ (∃C:V→Fin 10,(∀u:V,40*((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card ≤ Fintype.card V)) → ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R7.H2 :=by
 intro unbalanced outside V _ G tri g l
 classical
 let site (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
 let legal (i j:Fin 10):Bool:= (site i &&& site j) == 0;
 by_cases hb : (∃C:V→Fin 10,∃k:ℕ,(∀j:Fin 10,((univ:Finset V).filter fun v=>C v=j).card=k) ∧ (∀u:V,40*((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card ≤ Fintype.card V))
 · obtain ⟨C,k,e,cap⟩:=hb;exact balancedPetersen40 G tri C k e cap
 · by_cases localModel : (∃C:V→Fin 10,(∀u:V,40*((univ:Finset V).filter fun v=>G.Adj u v ∧ legal (C u) (C v)=false).card ≤ Fintype.card V))
   · exact unbalanced V G tri g l localModel hb
   · exact outside V G tri g l localModel
end OMA.R_Erdos128_erdos_128_R7_H2_R1
