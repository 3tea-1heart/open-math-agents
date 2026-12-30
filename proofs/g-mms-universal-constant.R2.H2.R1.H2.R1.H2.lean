import OMAReductions.R_g_mms_universal_constant_R2_H2_R1_H2_R1
import Mathlib
/- 分配算法与证书改编自 Huang–Zhou 的 EconCSLib-7-9MMS，Apache-2.0。
   我们把水位的下界改成严格正数，并调整初始配对的损失证明。
   为满足单文件限制，内部引理和部分记号使用了缩写。 -/
open OMA.R_g_mms_universal_constant_R2_H2_R1

namespace MM
class z1154 where
 eps:ℝ
 pos:0 < eps
 small:eps < 1/27
abbrev z13 (N G:Type*):=N→ Finset G
structure IsAllocation {N G:Type*} [Fintype N] [DecidableEq G]
  (allGoods:Finset G) (A:z13 N G):Prop where
 disjoint:∀ i j:N,i≠j→ Disjoint (A i) (A j)
 complete:allGoods= Finset.univ.biUnion A
namespace IsAllocation
variable {N G:Type*} [Fintype N] [DecidableEq G]
variable {allGoods:Finset G} {A:z13 N G}
lemma mem_biUnion (h:IsAllocation allGoods A) (g:G) (hg:g∈allGoods) :
  ∃ i:N,g∈A i:=by
 rw [h.complete] at hg
 simp [Finset.mem_biUnion] at hg
 exact hg
end IsAllocation
structure z1157 (N G:Type*) where
 val:N→ Finset G→ ℝ
structure z9 (N G:Type*) where
 weight:N→ G→ ℝ
namespace z9
variable {N G:Type*}
noncomputable def toValuation (w:z9 N G):z1157 N G:=
 ⟨fun i S => ∑ g∈S,w.weight i g⟩
@[simp] lemma toValuation_empty (w:z9 N G) (i:N) :
  w.toValuation.val i ∅=0:=by
 simp [toValuation]
end z9
end MM
namespace MM
variable {ι:Type*} {m:ℕ}
def z14 (w:z9 ι (Fin m)):Prop:=
 ∀ (i:ι) (j k:Fin m),j≤ k→ w.weight i k≤ w.weight i j
noncomputable def z17 (U:Finset (Fin m)):List (Fin m):=
 U.sort (·≤·)
noncomputable def nthItem (U:Finset (Fin m)) (r:ℕ):Option (Fin m):=
 (z17 U)[r]?
@[simp] lemma z463 (U:Finset (Fin m)) :
  (z17 U).length= U.card:=
 Finset.length_sort _
lemma z1023 {U:Finset (Fin m)} {r:ℕ} {g:Fin m}
  (h:nthItem U r= some g):g∈U:=by
 have hg:g∈z17 U:=List.mem_iff_getElem?.mpr ⟨r,h⟩
 rwa [z17,Finset.mem_sort] at hg
lemma z145 (U:Finset (Fin m)):(z17 U).Nodup:=
 Finset.sort_nodup _ _
lemma z1492 {U:Finset (Fin m)} {r:ℕ} {g:Fin m} :
  nthItem U r= some g↔ ∃ h:r < U.card,
   (z17 U)[r]'(z463 U ▸ h)= g:=by
 simp [nthItem,List.getElem?_eq_some_iff,z463]
namespace z613
lemma z1493 {U:Finset (Fin m)} {r:ℕ} (hr:r < U.card) :
  ∃ g:Fin m,nthItem U r= some g:=by
 let g:Fin m:=(z17 U)[r]'(by
  simpa [z463] using hr)
 exact ⟨g,by simp [nthItem,g]⟩
lemma z1024
  {w:z9 ι (Fin m)} (hw_ord:z14 w)
  {U:Finset (Fin m)} {r s:ℕ} {g h:Fin m} (i:ι)
  (hrs:r≤ s)
  (hg:nthItem U r= some g) (hh:nthItem U s= some h) :
  w.weight i h≤ w.weight i g:=by
 simp only [nthItem,List.getElem?_eq_some_iff] at hg hh
 obtain ⟨hr_lt,hg_eq⟩:=hg
 obtain ⟨hs_lt,hh_eq⟩:=hh
 have hsorted:(z17 U).SortedLE:=by
  simpa [z17] using (Finset.sortedLT_sort U).sortedLE
 have hgh:g≤ h:=by
  have hget:=hsorted.getElem_le_getElem_of_le
   (i:=r) (j:=s) (hi:=hr_lt) (hj:=hs_lt) hrs
  simpa [hg_eq,hh_eq] using hget
 exact hw_ord i g h hgh
lemma z1089 (U T:Finset (Fin m)) :
  z17 (U \ T)=(z17 U).filter (fun g => decide (g∉T)):=by
 apply List.Subset.antisymm_of_sortedLT
 ·intro g hg
  rw [List.mem_filter]
  constructor
  ·have hgUT:g∈U \ T:=by
    simpa [z17,Finset.mem_sort] using hg
   have hU:g∈U:=(Finset.mem_sdiff.mp hgUT).1
   simpa [z17,Finset.mem_sort] using hU
  ·have hgUT:g∈U \ T:=by
    simpa [z17,Finset.mem_sort] using hg
   have hnot:g∉T:=(Finset.mem_sdiff.mp hgUT).2
   simp [hnot]
 ·intro g hg
  rw [List.mem_filter] at hg
  rcases hg with ⟨hgUList,hgnotBool⟩
  have hU:g∈U:=by
   simpa [z17,Finset.mem_sort] using hgUList
  have hnot:g∉T:=by
   by_contra hT
   simp [hT] at hgnotBool
  have hgUT:g∈U \ T:=Finset.mem_sdiff.mpr ⟨hU,hnot⟩
  simpa [z17,Finset.mem_sort] using hgUT
 ·exact Finset.sortedLT_sort (U \ T)
 ·have hsub :
    List.Sublist ((z17 U).filter (fun g => decide (g∉T))) (z17 U):=
   List.filter_sublist
  exact (List.Pairwise.sublist hsub (Finset.sortedLT_sort U).pairwise).sortedLT
end z613
end MM
section
universe u v
namespace MM
inductive z31 where
 | r0 | r1 | r2 | r3
 deriving DecidableEq
def z12 (k:Nat):z31→ List Nat
 | .r0 => [0]
 | .r1 => [k - 1,k]
 | .r2 => [2*k - 2,2*k - 1,2*k]
 | .r3 => [3*k - 3,3*k - 2,3*k - 1,3*k]
def z23 (h:Nat):List Nat:=[0,h]
def z99 (k h:Nat):List Nat:=[0,h,max (h+1) (2*k)]
def z109 (k:Nat):List Nat:=[0,k,2*k]
def bagRanks (k t:Nat):List Nat:=
 z109 k++(List.range t).map (fun s => 3*k+s)
theorem z347 {k:Nat} (hk:0 < k) (rule:z31) :
  (z12 k rule).Nodup:=by
 cases rule <;> simp [z12,List.nodup_cons]
 all_goals omega
theorem z385 {k:Nat} (hk:0 < k) (t:Nat):(bagRanks k t).Nodup:=by
 apply List.nodup_append.mpr
 refine ⟨?_,?_,?_⟩
 ·simp [z109,List.nodup_cons]
  omega
 ·apply List.Pairwise.map (fun s => 3*k+s) _ (List.nodup_range (n:=t))
  intro a b hab heq
  exact hab (Nat.add_left_cancel heq)
 ·intro a ha b hb hab
  simp only [z109,List.mem_cons,List.not_mem_nil,or_false] at ha
  obtain ⟨s,_,hs⟩:=List.mem_map.mp hb
  rcases ha with ha | ha | ha <;> omega
def z22 {G:Type u} (U:List G) (ranks:List Nat):List G:=
 ranks.filterMap (fun r => U[r]?)
theorem z249 {G:Type u} (U:List G) (ranks:List Nat) (g:G) :
  g∈z22 U ranks↔ ∃ r∈ranks,U[r]?= some g:=by
 simp [z22,List.mem_filterMap]
theorem z373 {G:Type u} (U:List G) (ranks:List Nat)
  {g:G} (hg:g∈z22 U ranks):g∈U:=by
 obtain ⟨r,_,hr⟩:=(z249 U ranks g).mp hg
 exact List.mem_iff_getElem?.mpr ⟨r,hr⟩
theorem z520 {G:Type u} {U:List G} {ranks:List Nat}
  (hU:U.Nodup) (hranks:ranks.Nodup):(z22 U ranks).Nodup:=by
 apply List.Pairwise.filterMap (fun r => U[r]?) _ hranks
 intro r s hrs a ha b hb hab
 subst b
 have hrlt:r < U.length:=(List.getElem?_eq_some_iff.mp ha).1
 exact hrs ((List.getElem?_inj hrlt hU).mp (ha.trans hb.symm))
def z261 (Ulength k:Nat):Nat:=Ulength - 3*k
section
variable {Agent:Type u} {G:Type v}
def z41 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop) (ranks:List Nat):Prop:=
 ∃ a∈active,eligible a (z22 U ranks)
def z608 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop) (h:Nat):Prop:=
 active.length≤ h∧z41 active U eligible (z23 h)∧
  ∀ j,h < j→ ¬ z41 active U eligible (z23 j)
def z288 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop) (h:Nat):Prop:=
 active.length≤ h∧z41 active U eligible (z99 active.length h)∧
  ∀ j,h < j→ ¬ z41 active U eligible (z99 active.length j)
def z535 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop) (t:Nat):Prop:=
 t≤ z261 U.length active.length∧
  z41 active U eligible (bagRanks active.length t)∧
  ∀ s,s < t→ ¬ z41 active U eligible (bagRanks active.length s)
inductive z479 (Agent:Type u) where
 | allocate (recipient:Agent) (ranks:List Nat)
 | failure
inductive z168 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop):z479 Agent→ Prop where
 | pairReduction (rule:z31) (a:Agent)
   (pair:z41 active U eligible (z23 active.length))
   (allowed:rule=.r0∨rule=.r1∨rule=.r2)
   (noEarlier0:rule≠.r0→
    ¬ z41 active U eligible (z12 active.length .r0))
   (noEarlier1:rule=.r2→
    ¬ z41 active U eligible (z12 active.length .r1))
   (mem:a∈active)
   (accepts:eligible a (z22 U (z12 active.length rule))) :
   z168 active U eligible (.allocate a (z12 active.length rule))
 | pairOrdinary (h:Nat) (a:Agent)
   (pair:z41 active U eligible (z23 active.length))
   (noReduction:∀ rule,rule=.r0∨rule=.r1∨rule=.r2→
    ¬ z41 active U eligible (z12 active.length rule))
   (largest:z608 active U eligible h)
   (mem:a∈active) (accepts:eligible a (z22 U (z23 h))) :
   z168 active U eligible (.allocate a (z23 h))
 | tripleReduction (a:Agent)
   (noPair:¬ z41 active U eligible (z23 active.length))
   (triple:z41 active U eligible (z109 active.length))
   (mem:a∈active)
   (accepts:eligible a (z22 U (z12 active.length .r2))) :
   z168 active U eligible (.allocate a (z12 active.length .r2))
 | tripleOrdinary (h:Nat) (a:Agent)
   (noPair:¬ z41 active U eligible (z23 active.length))
   (triple:z41 active U eligible (z109 active.length))
   (noReduction:¬ z41 active U eligible (z12 active.length .r2))
   (largest:z288 active U eligible h)
   (mem:a∈active)
   (accepts:eligible a (z22 U (z99 active.length h))) :
   z168 active U eligible (.allocate a (z99 active.length h))
 | bagReduction (a:Agent)
   (noPair:¬ z41 active U eligible (z23 active.length))
   (noTriple:¬ z41 active U eligible (z109 active.length))
   (mem:a∈active)
   (accepts:eligible a (z22 U (z12 active.length .r3))) :
   z168 active U eligible (.allocate a (z12 active.length .r3))
 | bagOrdinary (t:Nat) (a:Agent)
   (noPair:¬ z41 active U eligible (z23 active.length))
   (noTriple:¬ z41 active U eligible (z109 active.length))
   (noReduction:¬ z41 active U eligible (z12 active.length .r3))
   (first:z535 active U eligible t)
   (mem:a∈active)
   (accepts:eligible a (z22 U (bagRanks active.length t))) :
   z168 active U eligible (.allocate a (bagRanks active.length t))
 | bagFailure
   (nonempty:active≠[])
   (noPair:¬ z41 active U eligible (z23 active.length))
   (noTriple:¬ z41 active U eligible (z109 active.length))
   (noReduction:¬ z41 active U eligible (z12 active.length .r3))
   (none:∀ t,t≤ z261 U.length active.length→
    ¬ z41 active U eligible (bagRanks active.length t)) :
   z168 active U eligible .failure
def z612 (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop) (outcome:z479 Agent):Prop:=
 active.Nodup∧U.Nodup∧z168 active U eligible outcome
theorem z168.z867
  {active:List Agent} {U:List G} {eligible:Agent→ List G→ Prop}
  {a:Agent} {ranks:List Nat}
  (h:z168 active U eligible (.allocate a ranks)) :
  a∈active∧eligible a (z22 U ranks):=by
 cases h <;> exact ⟨‹a∈active›,‹eligible a (z22 U _)›⟩
end
end MM
end
section
namespace MM
variable {ι:Type*} {m:ℕ}
noncomputable def z27 (U:Finset (Fin m)) (ranks:List ℕ) :
  Finset (Fin m):=
 (z22 (z17 U) ranks).toFinset
theorem z411 (U:Finset (Fin m)) (ranks:List ℕ) (g:Fin m) :
  g∈z27 U ranks↔ ∃ r∈ranks,nthItem U r= some g:=by
 simp [z27,z249,nthItem]
theorem z459 (U:Finset (Fin m)) (ranks:List ℕ) :
  z27 U ranks⊆U:=by
 intro g hg
 obtain ⟨r,_,hr⟩:=(z411 U ranks g).mp hg
 exact z1023 hr
noncomputable def z36 (w:z9 ι (Fin m))
  (α:ι→ ℝ) (a:ι) (goods:List (Fin m)):Prop:=
 (7 / 9:ℝ)*α a≤ w.toValuation.val a goods.toFinset
noncomputable def z93 [DecidableEq ι]
  (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) (outcome:z479 ι):Prop:=
 z612 A.toList (z17 U) (z36 w α) outcome
theorem z174 [DecidableEq ι]
  (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) (outcome:z479 ι) :
  z93 w α A U outcome↔
   z168 A.toList (z17 U) (z36 w α) outcome:=by
 simp [z93,z612,A.nodup_toList,z145]
theorem z93.z232 [DecidableEq ι]
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ}
  (h:z93 w α A U (.allocate a ranks)) :
  a∈A∧z27 U ranks⊆U∧
   (7 / 9:ℝ)*α a≤ w.toValuation.val a (z27 U ranks):=by
 have hp:=((z174 w α A U _).mp h).z867
 exact ⟨by simpa using! hp.1,z459 U ranks,hp.2⟩
structure z19 [DecidableEq ι]
  (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) (bundles:z13 ι (Fin m))
  (nextA:Finset ι) (nextU:Finset (Fin m)) (nextBundles:z13 ι (Fin m)) where
 chosen:ι
 ranks:List ℕ
 selection:z93 w α A U (.allocate chosen ranks)
 next_active:nextA= A.erase chosen
 next_goods:nextU= U \ z27 U ranks
 next_bundles:nextBundles= Function.update bundles chosen (z27 U ranks)
noncomputable def z1565 [DecidableEq ι]
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} (bundles:z13 ι (Fin m))
  {a:ι} {ranks:List ℕ} (h:z93 w α A U (.allocate a ranks)) :
  z19 w α A U bundles (A.erase a) (U \ z27 U ranks)
   (Function.update bundles a (z27 U ranks)) where
 chosen:=a
 ranks:=ranks
 selection:=h
 next_active:=rfl
 next_goods:=rfl
 next_bundles:=rfl
namespace z19
variable [DecidableEq ι] {w:z9 ι (Fin m)} {α:ι→ ℝ}
 {A nextA:Finset ι} {U nextU:Finset (Fin m)}
 {bundles nextBundles:z13 ι (Fin m)}
theorem z46
  (step:z19 w α A U bundles nextA nextU nextBundles) :
  nextA.card+1= A.card:=by
 rw [step.next_active]
 exact Finset.card_erase_add_one step.selection.z232.1
end z19
end MM
namespace MM
variable {ι:Type*} {m:ℕ} [DecidableEq ι]
theorem z19.z67
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  {i:ι} (hi:i∈A) (hne:step.chosen≠i):2≤ A.card:=by
 have hs:({step.chosen,i}:Finset ι)⊆A:=by
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  ·exact step.selection.z232.1
  ·exact hi
 have hc:=Finset.card_le_card hs
 simpa [hne] using! hc
end MM
namespace MM
noncomputable def z29 {Id:Type*} (ids:List Id) (value:Id→ ℝ)
  (rank:ℕ):ℝ:=((ids[rank]?).map value).getD 0
theorem z501 {Id:Type*} (ids:List Id) (value:Id→ ℝ)
  (rank:ℕ):z29 ids value rank=((ids.map value)[rank]?).getD 0:=by
 simp [z29,List.getElem?_map]
theorem identityValueAt_of_getElem?_eq_some {Id:Type*} {ids:List Id}
  {value:Id→ ℝ} {rank:ℕ} {id:Id} (h:ids[rank]?= some id) :
  z29 ids value rank= value id:=by
 simp [z29,h]
theorem z502 {Id:Type*} (ids:List Id) (value:Id→ ℝ)
  {rank:ℕ} (h:ids.length≤ rank):z29 ids value rank=0:=by
 simp [z29,List.getElem?_eq_none h]
theorem z563 {Id:Type*} (ids:List Id) (value:Id→ ℝ)
  (h:∀ id∈ids,0≤ value id) (rank:ℕ):0≤ z29 ids value rank:=by
 cases he:ids[rank]? with
 | none => simp [z29,he]
 | some id =>
  rw [identityValueAt_of_getElem?_eq_some he]
  exact h id (List.mem_iff_getElem?.mpr ⟨rank,he⟩)
end MM
end
section
universe u
namespace MM
private theorem z1438 {xs ys:List Nat}
  (hx:xs.Nodup) (hy:ys.Nodup) (f:Nat→ Nat)
  (hmap:∀ a∈xs,f a∈ys)
  (hinj:∀ a∈xs,∀ b∈xs,f a= f b→ a= b) :
  xs.length≤ ys.length:=by
 induction xs generalizing ys with
 | nil => simp
 | cons a xs ih =>
  obtain ⟨ha,hxs⟩:=List.nodup_cons.mp hx
  have hfa:f a∈ys:=hmap a (by simp)
  have htail:xs.length≤(ys.erase (f a)).length:=by
   apply ih hxs (hy.erase (f a))
   ·intro b hb
    apply hy.mem_erase_iff.mpr
    constructor
    ·intro heq
     have hba:=hinj b (by simp [hb]) a (by simp) heq
     exact ha (hba ▸ hb)
    ·exact hmap b (by simp [hb])
   ·intro b hb c hc heq
    exact hinj b (by simp [hb]) c (by simp [hc]) heq
  have hlen:=List.length_erase (a:=f a) (l:=ys)
  rw [if_pos hfa] at hlen
  have hpos:0 < ys.length:=List.length_pos_of_mem hfa
  simp only [List.length_cons]
  omega
def z133 (deleted:Nat→ Bool) (n:Nat):Nat:=
 (List.range n).countP (fun r => ¬deleted r)
theorem z1283 (realDel witnessDel:Nat→ Bool)
  (f:Nat→ Nat)
  (hmap:∀ r,realDel r= true→ witnessDel (f r)= true)
  (hinj:∀ r,realDel r= true→ ∀ s,realDel s= true→ f r= f s→ r= s)
  (hrank:∀ r,realDel r= true→ f r≤ r) (n:Nat) :
  (List.range n).countP realDel≤(List.range n).countP witnessDel:=by
 rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
 apply z1438 ((List.nodup_range (n:=n)).filter realDel)
  ((List.nodup_range (n:=n)).filter witnessDel) f
 ·intro r hr
  obtain ⟨hrn,hdel⟩:=List.mem_filter.mp hr
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (Nat.lt_of_le_of_lt (hrank r hdel)
   (List.mem_range.mp hrn)),hmap r hdel⟩
 ·intro r hr s hs heq
  exact hinj r (List.mem_filter.mp hr).2 s (List.mem_filter.mp hs).2 heq
theorem z992 (realDel witnessDel:Nat→ Bool)
  (f:Nat→ Nat)
  (hmap:∀ r,realDel r= true→ witnessDel (f r)= true)
  (hinj:∀ r,realDel r= true→ ∀ s,realDel s= true→ f r= f s→ r= s)
  (hrank:∀ r,realDel r= true→ f r≤ r) (n:Nat) :
  z133 witnessDel n≤ z133 realDel n:=by
 have hp:=z1283 realDel witnessDel f hmap hinj hrank n
 have hreal:=List.length_eq_countP_add_countP realDel (l:=List.range n)
 have hwit:=List.length_eq_countP_add_countP witnessDel (l:=List.range n)
 simp only [List.length_range] at hreal hwit
 unfold z133
 omega
theorem z993 (deleted:Nat→ Bool) {a b:Nat} (h:a≤ b) :
  z133 deleted a≤ z133 deleted b:=by
 have hb:b= a+(b - a):=(Nat.add_sub_of_le h).symm
 unfold z133
 rw [hb,List.range_add,List.countP_append]
 omega
theorem z994 (deleted:Nat→ Bool) {s:Nat} (hs:deleted s= false) :
  z133 deleted (s+1)= z133 deleted s+1:=by
 simp [z133,List.range_succ,hs]
theorem z1124 (realDel witnessDel:Nat→ Bool)
  (hprefix:∀ n,z133 witnessDel n≤ z133 realDel n)
  {a b:Nat} (hb:witnessDel b= false)
  (hsame:z133 realDel a= z133 witnessDel b):a≤ b:=by
 apply Nat.le_of_not_lt
 intro h
 have hba:b+1≤ a:=by omega
 have hm:=z993 realDel hba
 have hs:=z994 witnessDel hb
 have hp:=hprefix (b+1)
 omega
end MM
end
section
namespace MM
variable {G H:Type*}
def z198 (xs:List G) (deleted:G→ Bool) (r:ℕ):Bool:=
 (xs[r]?).any deleted
def z77 (xs:List G) (deleted:G→ Bool):List G:=
 xs.filter (fun x => !deleted x)
theorem z1318 (xs:List G) (deleted:G→ Bool)
  (h:xs.Nodup):(z77 xs deleted).Nodup:=h.filter _
theorem z787 (xs:List G) (deleted:G→ Bool) (x:G) :
  x∈z77 xs deleted↔ x∈xs∧deleted x= false:=by
 simp [z77]
theorem z1435 (deleted:ℕ→ Bool) (n:ℕ) :
  z133 deleted (n+1)=
   z133 (fun r => deleted (r+1)) n+(if deleted 0 then 0 else 1):=by
 cases h:deleted 0 <;>
  simp [z133,List.range_succ_eq_map,List.countP_map,
   Function.comp_def,h]
theorem z991 (x:G) (xs:List G) (deleted:G→ Bool) (n:ℕ) :
  z133 (z198 (x ::xs) deleted) (n+1)=
   z133 (z198 xs deleted) n+(if deleted x then 0 else 1):=by
 rw [z1435]
 simp [z198]
 rfl
theorem z1434 (xs:List G) (deleted:G→ Bool) :
  z133 (z198 xs deleted) xs.length=
   (z77 xs deleted).length:=by
 induction xs with
 | nil => simp [z133,z77]
 | cons x xs ih =>
  rw [List.length_cons,z991,ih]
  cases h:deleted x <;> simp [z77,h]
theorem z743 [DecidableEq G]
  (xs:List G) (deleted:G→ Bool) (x:G) (hx:x∈xs)
  (hkeep:deleted x= false) :
  (z77 xs deleted).idxOf x=
   z133 (z198 xs deleted) (xs.idxOf x):=by
 induction xs with
 | nil => simp at hx
 | cons a xs ih =>
  by_cases hax:x= a
  ·subst x
   simp [z77,hkeep,z133]
  ·have hx':x∈xs:=by simpa [hax] using! hx
   have hi:=ih hx'
   rw [List.idxOf_cons_ne _ (Ne.symm hax),z991]
   cases h:deleted a <;>
    simp [z77,h,List.idxOf_cons_ne _ (Ne.symm hax),Nat.add_comm] <;>
    first | exact hi | exact (Nat.add_comm _ _).trans (congrArg (·+1) hi)
theorem idxOf_eq_of_getElem? [BEq G] [LawfulBEq G] {xs:List G} (hx:xs.Nodup)
  {r:ℕ} {x:G} (h:xs[r]?= some x):xs.idxOf x= r:=by
 obtain ⟨hr,he⟩:=List.getElem?_eq_some_iff.mp h
 subst x
 exact hx.idxOf_getElem r hr
theorem z551 [DecidableEq G]
  {xs:List G} (hxs:xs.Nodup) (deleted:G→ Bool)
  {j:ℕ} {x:G} (hlookup:(z77 xs deleted)[j]?= some x) :
  xs[xs.idxOf x]?= some x∧
   z198 xs deleted (xs.idxOf x)= false∧
   z133 (z198 xs deleted) (xs.idxOf x)= j:=by
 have hx:=(z787 xs deleted x).mp (List.mem_of_getElem? hlookup)
 have hold:=List.getElem?_idxOf hx.1
 refine ⟨hold,by simp [z198,hold,hx.2],?_⟩
 rw [← z743 xs deleted x hx.1 hx.2]
 exact idxOf_eq_of_getElem? (hxs.filter _) hlookup
structure z83 [DecidableEq G] [DecidableEq H]
  (real:List G) (witness:List H) (realDeleted:G→ Bool)
  (witnessDeleted:H→ Bool) where
 matchIdentity:G→ H
 maps:∀ g∈real,realDeleted g= true→
  matchIdentity g∈witness∧witnessDeleted (matchIdentity g)= true
 injective:∀ g∈real,realDeleted g= true→
  ∀ h∈real,realDeleted h= true→ matchIdentity g= matchIdentity h→ g= h
 rank_le:∀ g∈real,realDeleted g= true→
  witness.idxOf (matchIdentity g)≤ real.idxOf g
theorem z965 [DecidableEq G] [DecidableEq H]
  {real:List G} {witness:List H} (hreal:real.Nodup)
  {realDeleted:G→ Bool} {witnessDeleted:H→ Bool}
  (cert:z83 real witness realDeleted witnessDeleted) (n:ℕ) :
  z133 (z198 witness witnessDeleted) n≤
   z133 (z198 real realDeleted) n:=by
 let f:ℕ→ ℕ:=fun r => ((real[r]?).map (fun g => witness.idxOf (cert.matchIdentity g))).getD 0
 apply z992 _ _ f
 ·intro r hr
  cases he:real[r]? with
  | none => simp [z198,he] at hr
  | some g =>
   have hg:g∈real:=List.mem_of_getElem? he
   have hd:realDeleted g= true:=by simpa [z198,he] using! hr
   have hm:=cert.maps g hg hd
   simp [f,he,z198,List.getElem?_idxOf hm.1,hm.2]
 ·intro r hr s hs heq
  cases er:real[r]? with
  | none => simp [z198,er] at hr
  | some g =>
   cases es:real[s]? with
   | none => simp [z198,es] at hs
   | some h =>
    have hg:g∈real:=List.mem_of_getElem? er
    have hh:h∈real:=List.mem_of_getElem? es
    have hdg:realDeleted g= true:=by simpa [z198,er] using! hr
    have hdh:realDeleted h= true:=by simpa [z198,es] using! hs
    have hidx:witness.idxOf (cert.matchIdentity g)= witness.idxOf (cert.matchIdentity h):=
     by simpa [f,er,es] using! heq
    have hfg:=List.getElem?_idxOf (cert.maps g hg hdg).1
    have hfh:=List.getElem?_idxOf (cert.maps h hh hdh).1
    rw [hidx,hfh] at hfg
    have hgh:=cert.injective g hg hdg h hh hdh (Option.some.inj hfg.symm)
    have hir:=idxOf_eq_of_getElem? hreal er
    have his:=idxOf_eq_of_getElem? hreal es
    subst h
    exact hir.symm.trans his
 ·intro r hr
  cases he:real[r]? with
  | none => simp [z198,he] at hr
  | some g =>
   have hg:g∈real:=List.mem_of_getElem? he
   have hd:realDeleted g= true:=by simpa [z198,he] using! hr
   have hi:=cert.rank_le g hg hd
   simpa [f,he,idxOf_eq_of_getElem? hreal he] using! hi
theorem z1320 [DecidableEq G] [DecidableEq H]
  {real:List G} {witness:List H} (hreal:real.Nodup) (hwit:witness.Nodup)
  {realDeleted:G→ Bool} {witnessDeleted:H→ Bool}
  (cert:z83 real witness realDeleted witnessDeleted)
  {j:ℕ} {g:G} {w:H}
  (hg:(z77 real realDeleted)[j]?= some g)
  (hw:(z77 witness witnessDeleted)[j]?= some w) :
  real.idxOf g≤ witness.idxOf w:=by
 have hr:=z551 hreal realDeleted hg
 have hs:=z551 hwit witnessDeleted hw
 exact z1124 _ _ (z965 hreal cert)
  hs.2.1 (hr.2.2.trans hs.2.2.symm)
theorem z1319 [DecidableEq G] [DecidableEq H]
  {real:List G} {witness:List H} (hreal:real.Nodup) (hwit:witness.Nodup)
  {realDeleted:G→ Bool} {witnessDeleted:H→ Bool}
  (cert:z83 real witness realDeleted witnessDeleted)
  {j:ℕ} {w:H} (hg:(z77 real realDeleted)[j]?= none)
  (hw:(z77 witness witnessDeleted)[j]?= some w) :
  real.length≤ witness.idxOf w:=by
 have hs:=z551 hwit witnessDeleted hw
 have hj:=List.getElem?_eq_none_iff.mp hg
 by_contra h
 have hlt:witness.idxOf w+1≤ real.length:=by omega
 have hp:=z965 hreal cert (witness.idxOf w+1)
 have hm:=z993 (z198 real realDeleted) hlt
 rw [z994 _ hs.2.1,hs.2.2] at hp
 rw [z1434] at hm
 omega
theorem z972 [DecidableEq G] [DecidableEq H]
  {real:List G} {witness:List H} (hreal:real.Nodup) (hwit:witness.Nodup)
  (realValue:G→ ℝ) (witnessValue:H→ ℝ)
  (hnonneg:∀ g∈real,0≤ realValue g)
  (horder:Antitone (z29 real realValue))
  (hvalid:∀ n,z29 witness witnessValue n≤ z29 real realValue n)
  {realDeleted:G→ Bool} {witnessDeleted:H→ Bool}
  (cert:z83 real witness realDeleted witnessDeleted) (n:ℕ) :
  z29 (z77 witness witnessDeleted) witnessValue n≤
   z29 (z77 real realDeleted) realValue n:=by
 cases hw:(z77 witness witnessDeleted)[n]? with
 | none =>
  simp only [z29,hw,Option.map_none,Option.getD_none]
  exact z563 _ realValue
   (fun g hg => hnonneg g ((z787 real realDeleted g).mp hg).1) n
 | some w =>
  have hs:=z551 hwit witnessDeleted hw
  have hv:=hvalid (witness.idxOf w)
  rw [identityValueAt_of_getElem?_eq_some hs.1] at hv
  rw [identityValueAt_of_getElem?_eq_some hw]
  cases hg:(z77 real realDeleted)[n]? with
  | none =>
   have hl:=z1319 hreal hwit cert hg hw
   rw [z502 real realValue hl] at hv
   simpa [z29,hg] using! hv
  | some g =>
   have hr:=z551 hreal realDeleted hg
   have hle:=z1320 hreal hwit cert hg hw
   have hm:=horder hle
   rw [identityValueAt_of_getElem?_eq_some hr.1] at hm
   rw [identityValueAt_of_getElem?_eq_some hg]
   exact hv.trans hm
def z144 (xs:List G) (count:ℕ):List (G ⊕ ℕ):=
 xs.map Sum.inl++(List.range count).map Sum.inr
noncomputable def z166 (value:G→ ℝ):G ⊕ ℕ→ ℝ:=
 Sum.elim value (fun _ => 0)
theorem z796 (xs:List G) (count:ℕ) (hxs:xs.Nodup) :
  (z144 xs count).Nodup:=by
 apply List.nodup_append.mpr
 refine ⟨hxs.map Sum.inl_injective,(List.nodup_range).map Sum.inr_injective,?_⟩
 intro a ha b hb
 obtain ⟨x,_,rfl⟩:=List.mem_map.mp ha
 obtain ⟨q,_,rfl⟩:=List.mem_map.mp hb
 simp
theorem z969 (xs zs:List G) (value:G→ ℝ)
  (hz:∀ z∈zs,value z=0) (n:ℕ) :
  z29 (xs++zs) value n= z29 xs value n:=by
 by_cases hn:n < xs.length
 ·simp [z29,List.getElem?_append_left hn]
 ·have hle:xs.length≤ n:=by omega
  rw [z502 xs value hle]
  unfold z29
  rw [List.getElem?_append_right hle]
  cases he:zs[n - xs.length]? with
  | none => simp
  | some z => simp [hz z (List.mem_of_getElem? he)]
theorem z970 (xs:List G) (value:G→ ℝ) (n:ℕ) :
  z29 (xs.map Sum.inl) (z166 value) n=
   z29 xs value n:=by
 simp [z29,z166,List.getElem?_map,Option.map_map,
  Function.comp_def]
theorem z1028 (xs:List G) (value:G→ ℝ) (count n:ℕ) :
  z29 (z144 xs count) (z166 value) n=
   z29 xs value n:=by
 rw [z144,z969]
 ·exact z970 xs value n
 ·intro z hz
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp hz
  rfl
end MM
namespace MM
theorem z1350 (xs:List ℝ)
  (hxs:∀ x∈xs,0≤ x) (r:ℕ) :
  0≤(xs[r]?).getD 0:=by
 cases hget:xs[r]? with
 | none => simp
 | some x => simpa [hget] using! hxs x (List.mem_of_getElem? hget)
theorem z1006 (xs:List ℝ)
  (hxs:xs.Pairwise (·≥·)) {c:ℝ} (hc:0≤ c) (r:ℕ) :
  r < xs.countP (fun x => decide (c < x))↔ c < (xs[r]?).getD 0:=by
 induction xs generalizing r with
 | nil => simp [not_lt.mpr hc]
 | cons x xs ih =>
  obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp hxs
  by_cases hx:c < x
  ·cases r with
   | zero => simp [hx]
   | succ r => simpa [List.countP_cons,hx] using! ih htail r
  ·have hzero:xs.countP (fun y => decide (c < y))=0:=by
    apply List.countP_eq_zero.mpr
    intro y hy
    have hyc:y≤ c:=(hhead y hy).trans (le_of_not_gt hx)
    simpa using! not_lt.mpr hyc
   cases r with
   | zero => simp [hx,hzero]
   | succ r => simpa [List.countP_cons,hx,hzero] using! ih htail r
theorem z946 {xs ys:List ℝ}
  (hxs:xs.Pairwise (·≥·)) (hys:ys.Pairwise (·≥·))
  (hxs_nonneg:∀ x∈xs,0≤ x)
  (hcount:∀ c:ℝ,0≤ c→
   ys.countP (fun y => decide (c < y))≤
    xs.countP (fun x => decide (c < x)))
  (r:ℕ):(ys[r]?).getD 0≤(xs[r]?).getD 0:=by
 by_contra h
 have hlt:(xs[r]?).getD 0 < (ys[r]?).getD 0:=lt_of_not_ge h
 have hc:0≤(xs[r]?).getD 0:=z1350 xs hxs_nonneg r
 have hy:=(z1006 ys hys hc r).mpr hlt
 have hx:=lt_of_lt_of_le hy (hcount _ hc)
 exact (lt_irrefl _) ((z1006 xs hxs hc r).mp hx)
end MM
namespace MM
variable {Id:Type*} [LinearOrder Id]
def z86 (value:Id→ ℝ) (a b:Id):Prop:=
 value b < value a∨(value a= value b∧a≤ b)
private noncomputable instance z1816 (value:Id→ ℝ) :
  DecidableRel (z86 value):=fun _ _ => by
 unfold z86
 infer_instance
theorem z244 {value:Id→ ℝ} {a b:Id}
  (h:z86 value a b):value b≤ value a:=by
 rcases h with h | ⟨h,_⟩
 ·exact h.le
 ·exact h.symm.le
theorem z447 (value:Id→ ℝ) (a b:Id)
  (h:value a= value b):z86 value a b↔ a≤ b:=by
 simp [z86,h]
private instance z1817 (value:Id→ ℝ) :
  Std.Total (z86 value) where
 total a b:=by
  rcases lt_trichotomy (value a) (value b) with h | h | h
  ·exact Or.inr (Or.inl h)
  ·rcases le_total a b with hab | hba
   ·exact Or.inl (Or.inr ⟨h,hab⟩)
   ·exact Or.inr (Or.inr ⟨h.symm,hba⟩)
  ·exact Or.inl (Or.inl h)
private instance z1818 (value:Id→ ℝ) :
  IsTrans Id (z86 value) where
 trans a b c hab hbc:=by
  rcases hab with hab | ⟨hab,hkey⟩
  ·exact Or.inl (lt_of_le_of_lt (z244 hbc) hab)
  ·rcases hbc with hbc | ⟨hbc,hkey'⟩
   ·exact Or.inl (by simpa only [hab] using! hbc)
   ·exact Or.inr ⟨hab.trans hbc,le_trans hkey hkey'⟩
private instance z1815 (value:Id→ ℝ) :
  Std.Antisymm (z86 value) where
 antisymm a b hab hba:=by
  have hv:value a= value b:=
   le_antisymm (z244 hba) (z244 hab)
  exact le_antisymm ((z447 value a b hv).mp hab)
   ((z447 value b a hv.symm).mp hba)
noncomputable def z4 (value:Id→ ℝ) (ids:List Id):List Id:=
 ids.insertionSort (z86 value)
noncomputable def z10 (ids:List Id) (value:Id→ ℝ) (rank:ℕ):ℝ:=
 z29 (z4 value ids) value rank
theorem z213 (value:Id→ ℝ) (ids:List Id) :
  (z4 value ids).Perm ids:=List.perm_insertionSort _ _
theorem z155 (value:Id→ ℝ) (ids:List Id) :
  (z4 value ids).Pairwise (z86 value):=
 List.pairwise_insertionSort _ _
theorem z38 (value:Id→ ℝ) {ids:List Id} (h:ids.Nodup) :
  (z4 value ids).Nodup:=(z213 value ids).nodup_iff.mpr h
@[simp] theorem z85 (value:Id→ ℝ) (ids:List Id) :
  (z4 value ids).length= ids.length:=(z213 value ids).length_eq
@[simp] theorem z47 (value:Id→ ℝ) (ids:List Id) (id:Id) :
  id∈z4 value ids↔ id∈ids:=(z213 value ids).mem_iff
theorem z337 (value:Id→ ℝ) (ids:List Id) :
  ((z4 value ids).map value).Pairwise (·≥·):=by
 exact (z155 value ids).map value
  (fun _ _ h => z244 h)
theorem z562 (value:Id→ ℝ) {ids other:List Id}
  (hp:ids.Perm other):z4 value ids= z4 value other:=by
 apply List.Perm.eq_of_pairwise' (z155 value ids)
  (z155 value other)
 exact (z213 value ids).trans (hp.trans (z213 value other).symm)
theorem z967 (value:Id→ ℝ) {ids:List Id}
  (h:ids.Pairwise (z86 value)):z4 value ids= ids:=
 h.insertionSort_eq
theorem z760 (value:Id→ ℝ) (ids:List Id) (keep:Id→ Bool) :
  z4 value (ids.filter keep)=(z4 value ids).filter keep:=by
 apply List.Perm.eq_of_pairwise' (z155 value _)
  ((z155 value ids).filter keep)
 exact (z213 value _).trans ((z213 value ids).filter keep).symm
@[simp] theorem z1635 (ids:List Id) (value:Id→ ℝ)
  {rank:ℕ} (h:ids.length≤ rank):z10 ids value rank=0:=by
 apply z502
 simpa only [z85] using! h
theorem z270 (ids:List Id) (oldValue newValue:Id→ ℝ)
  (hold:∀ id∈ids,0≤ oldValue id)
  (hdecrease:∀ id∈ids,newValue id≤ oldValue id) (rank:ℕ) :
  z10 ids newValue rank≤ z10 ids oldValue rank:=by
 simp only [z10,z501]
 apply z946 (z337 oldValue ids)
  (z337 newValue ids)
 ·intro x hx
  obtain ⟨id,hid,rfl⟩:=List.mem_map.mp hx
  exact hold id ((z47 oldValue ids id).mp hid)
 ·intro cutoff hcutoff
  rw [List.Perm.countP_eq _ ((z213 newValue ids).map newValue),
   List.Perm.countP_eq _ ((z213 oldValue ids).map oldValue)]
  simp only [List.countP_map]
  apply List.countP_mono_left
  intro id hid hnew
  have hlt:cutoff < newValue id:=by simpa using! hnew
  simpa using! lt_of_lt_of_le hlt (hdecrease id hid)
theorem z1634 {ids kept:List Id} (value:Id→ ℝ)
  (hkeep:kept.Sublist ids) (hold:∀ id∈ids,0≤ value id) (rank:ℕ) :
  z10 kept value rank≤ z10 ids value rank:=by
 simp only [z10,z501]
 apply z946 (z337 value ids)
  (z337 value kept)
 ·intro x hx
  obtain ⟨id,hid,rfl⟩:=List.mem_map.mp hx
  exact hold id ((z47 value ids id).mp hid)
 ·intro cutoff hcutoff
  rw [List.Perm.countP_eq _ ((z213 value kept).map value),
   List.Perm.countP_eq _ ((z213 value ids).map value)]
  exact (hkeep.map value).countP_le
theorem z91 (ids:List Id) (value:Id→ ℝ)
  (keep:Id→ Bool) (hold:∀ id∈ids,0≤ value id) (rank:ℕ) :
  z10 (ids.filter keep) value rank≤ z10 ids value rank:=
 z1634 value List.filter_sublist hold rank
end MM
namespace MM
variable {ι:Type*} {m:ℕ}
theorem z971 (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (r:ℕ) :
  z29 (z17 U) (w.weight i) r=
   ((nthItem U r).map (w.weight i)).getD 0:=rfl
theorem z1573 (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m))
  (hn:∀ g∈U,0≤ w.weight i g) (r:ℕ) :
  0≤ z29 (z17 U) (w.weight i) r:=by
 apply z563
 intro g hg
 exact hn g (by simpa [z17] using! hg)
theorem z300 (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) :
  Antitone (z29 (z17 U) (w.weight i)):=by
 intro r s hrs
 cases hs:nthItem U s with
 | none =>
  simpa only [z971,hs,Option.map_none,Option.getD_none]
   using! z1573 w i U hn r
 | some h =>
  have hslt:s < U.card:=(z1492.mp hs).choose
  obtain ⟨g,hg⟩:=z613.z1493 (lt_of_le_of_lt hrs hslt)
  simpa only [z971,hs,hg,Option.map_some,Option.getD_some]
   using! z613.z1024 ho i hrs hg hs
theorem z933 (U T:Finset (Fin m)) :
  z77 (z17 U) (fun g => decide (g∈T))=
   z17 (U \ T):=by
 simp [z77,z613.z1089]
theorem z1045 {Id:Type*} [DecidableEq Id]
  (w:z9 ι (Fin m)) (i:ι) (U T:Finset (Fin m))
  (ids:List Id) (value:Id→ ℝ) (deleted:Id→ Bool)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hids:ids.Nodup)
  (hvalid:∀ r,z29 ids value r≤
   z29 (z17 U) (w.weight i) r)
  (cert:z83 (z17 U) ids
   (fun g => decide (g∈T)) deleted) (r:ℕ) :
  z29 (z77 ids deleted) value r≤
   z29 (z17 (U \ T)) (w.weight i) r:=by
 have h:=z972 (z145 U) hids
  (w.weight i) value (fun g hg => hn g (by simpa [z17] using! hg))
  (z300 w i U ho hn) hvalid cert r
 simpa only [z933] using! h
theorem z1047 {Id:Type*} [LinearOrder Id]
  (w:z9 ι (Fin m)) (i:ι) (U T:Finset (Fin m))
  (ids:List Id) (value:Id→ ℝ) (deleted:Id→ Bool)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hids:ids.Nodup)
  (hvalid:∀ r,z10 ids value r≤
   z29 (z17 U) (w.weight i) r)
  (cert:z83 (z17 U) (z4 value ids)
   (fun g => decide (g∈T)) deleted) (r:ℕ) :
  z10 (z77 ids deleted) value r≤
   z29 (z17 (U \ T)) (w.weight i) r:=by
 have h:=z1045 w i U T
  (z4 value ids) value deleted ho hn (z38 value hids)
  hvalid cert r
 simpa only [z10,z77,z760] using! h
end MM
namespace MM
noncomputable def z26 (value:ℝ):ℝ:=max 0 (1 - value)
@[simp] theorem z480 (value:ℝ):0≤ z26 value:=
 le_max_left _ _
@[simp] theorem z71 (value:ℝ) :
  z26 value=0↔ 1≤ value:=by
 simp only [z26,max_def]
 split_ifs <;> constructor <;> intro h <;> linarith
theorem z865 (value gain:ℝ) (hg:0≤ gain) :
  z26 (value+gain)≤ z26 value:=by
 exact max_le_max le_rfl (by linarith)
theorem z1159 (value gain:ℝ) (hg:0≤ gain) :
  z26 value - z26 (value+gain)=
   min gain (z26 value):=by
 simp only [z26,max_def,min_def]
 split_ifs <;> linarith
theorem z1160 (value loss:ℝ) (hh:0≤ loss) :
  z26 value≤ z26 (value - loss):=by
 exact max_le_max le_rfl (by linarith)
theorem z1161 (value loss:ℝ) (hh:0≤ loss) :
  z26 (value - loss) - z26 value≤ loss:=by
 simp only [z26,max_def]
 split_ifs <;> linarith
def z182 (entries:List ℝ):Prop:=
 ∀ entry∈entries,0 < entry
def z141 (entries:List ℝ) (value:ℝ):Prop:=
 z182 entries∧entries.sum= z26 value
theorem z574 {entry:ℝ} {entries:List ℝ}
  (hp:z182 (entry ::entries)):z182 entries:=
 fun x hx => hp x (List.mem_cons_of_mem _ hx)
theorem z1038 {entries:List ℝ}
  (hp:z182 entries):0≤ entries.sum:=by
 exact List.sum_nonneg (fun x hx => (hp x hx).le)
theorem z180 {entries:List ℝ}
  (hp:z182 entries):entries.sum=0↔ entries=[]:=by
 cases entries with
 | nil => simp
 | cons entry entries =>
  have he:=hp entry (by simp)
  have ht:=z1038 (z574 hp)
  simp only [List.sum_cons,List.cons_ne_nil,iff_false]
  linarith
noncomputable def z158 (amount:ℝ):List ℝ→ List ℝ
 | [] => []
 | entry ::entries =>
  if amount < entry then (entry - amount) ::entries
  else z158 (amount - entry) entries
theorem z1528 (entries:List ℝ) (hp:z182 entries) :
  z158 0 entries= entries:=by
 cases entries with
 | nil => rfl
 | cons entry entries =>
  have he:=hp entry (by simp)
  simp only [z158,if_pos he,sub_zero]
theorem z1526 (entries:List ℝ) :
  ∀ amount,z182 entries→ 0≤ amount→
   z182 (z158 amount entries):=by
 induction entries with
 | nil => simp [z158,z182]
 | cons entry entries ih =>
  intro amount hp ha
  have ht:=z574 hp
  by_cases he:amount < entry
  ·rw [z158,if_pos he]
   intro x hx
   rcases List.mem_cons.mp hx with rfl | hx
   ·exact sub_pos.mpr he
   ·exact ht x hx
  ·rw [z158,if_neg he]
   exact ih (amount - entry) ht (by linarith)
theorem z1527 (entries:List ℝ) :
  ∀ amount,z182 entries→ 0≤ amount→ amount≤ entries.sum→
   (z158 amount entries).sum= entries.sum - amount:=by
 induction entries with
 | nil =>
  intro amount hp ha hle
  simp only [List.sum_nil] at hle
  simp only [z158,List.sum_nil]
  linarith
 | cons entry entries ih =>
  intro amount hp ha hle
  have ht:=z574 hp
  simp only [List.sum_cons] at hle
  by_cases he:amount < entry
  ·rw [z158,if_pos he]
   simp only [List.sum_cons]
   linarith
  ·rw [z158,if_neg he,
    ih (amount - entry) ht (by linarith) (by linarith)]
   simp only [List.sum_cons]
   linarith
theorem z1032 (entries:List ℝ) :
  ∀ amount,(z158 amount entries).length≤ entries.length:=by
 induction entries with
 | nil => simp [z158]
 | cons entry entries ih =>
  intro amount
  by_cases he:amount < entry
  ·simp only [z158,if_pos he,List.length_cons,le_refl]
  ·rw [z158,if_neg he]
   exact (ih (amount - entry)).trans (Nat.le_succ _)
theorem z1524 (entry amount:ℝ) (entries:List ℝ)
  (he:entry≤ amount) :
  (z158 amount (entry ::entries)).length < (entry ::entries).length:=by
 rw [z158,if_neg (not_lt.mpr he)]
 exact lt_of_le_of_lt (z1032 entries (amount - entry))
  (Nat.lt_succ_self _)
def z606 (newEntries oldEntries:List ℝ):Prop:=
 ∃ kept:List ℝ,kept.Sublist oldEntries∧
  List.Forall₂ (fun new old:ℝ => new≤ old) newEntries kept
theorem z1523 (entries:List ℝ) :
  ∀ amount,0≤ amount→ z606 (z158 amount entries) entries:=by
 induction entries with
 | nil =>
  intro amount ha
  exact ⟨[],List.Sublist.refl _,List.Forall₂.nil⟩
 | cons entry entries ih =>
  intro amount ha
  by_cases he:amount < entry
  ·rw [z158,if_pos he]
   exact ⟨entry ::entries,List.Sublist.refl _,
    List.Forall₂.cons (by linarith) (List.forall₂_refl entries)⟩
  ·rw [z158,if_neg he]
   obtain ⟨kept,hk,hr⟩:=ih (amount - entry) (by linarith)
   exact ⟨kept,hk.trans (List.sublist_cons_self _ _),hr⟩
inductive z293:ℝ→ List ℝ→ List ℝ→ Prop
 | zero (entries:List ℝ):z293 0 entries entries
 | partialPayment {amount entry:ℝ} {entries:List ℝ}
   (ha:0 < amount) (he:amount < entry)
   (hmin:∀ x∈entries,entry≤ x) :
   z293 amount (entry ::entries) ((entry - amount) ::entries)
 | exhaust {amount entry:ℝ} {entries result:List ℝ}
   (he:0 < entry) (ha:entry≤ amount)
   (hmin:∀ x∈entries,entry≤ x)
   (rest:z293 (amount - entry) entries result) :
   z293 amount (entry ::entries) result
theorem z1525 (entries:List ℝ) :
  ∀ amount,z182 entries→ entries.Pairwise (·≤·)→
   0≤ amount→ amount≤ entries.sum→
   z293 amount entries (z158 amount entries):=by
 induction entries with
 | nil =>
  intro amount hp hs ha hle
  have hz:amount=0:=by simpa using! le_antisymm hle ha
  subst amount
  exact z293.zero []
 | cons entry entries ih =>
  intro amount hp hs ha hle
  by_cases hz:amount=0
  ·subst amount
   rw [z1528 _ hp]
   exact z293.zero _
  have hpos:0 < amount:=lt_of_le_of_ne ha (Ne.symm hz)
  obtain ⟨hmin,hsort⟩:=List.pairwise_cons.mp hs
  by_cases he:amount < entry
  ·rw [z158,if_pos he]
   exact z293.partialPayment hpos he hmin
  ·rw [z158,if_neg he]
   apply z293.exhaust (hp entry (by simp)) (le_of_not_gt he) hmin
   apply ih (amount - entry) (z574 hp) hsort (by linarith)
   simp only [List.sum_cons] at hle
   linarith
noncomputable def z34 (entries:List ℝ) (newValue:ℝ):List ℝ:=
 if entries.sum < z26 newValue then
  entries++[z26 newValue - entries.sum]
 else if z26 newValue < entries.sum then
  z158 (entries.sum - z26 newValue) (entries.insertionSort (·≤·))
 else entries
private theorem z803 {entries:List ℝ} (hp:z182 entries) :
  z182 (entries.insertionSort (·≤·)):=by
 intro x hx
 exact hp x ((List.mem_insertionSort _).mp hx)
theorem z428 (entries:List ℝ) (newValue:ℝ)
  (hp:z182 entries) :
  z141 (z34 entries newValue) newValue:=by
 unfold z34
 split_ifs with hincrease hdecrease
 ·constructor
  ·intro x hx
   rcases List.mem_append.mp hx with hx | hx
   ·exact hp x hx
   ·have hx':x= z26 newValue - entries.sum:=by simpa using! hx
    subst x
    linarith
  ·simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]
   linarith
 ·have hsort:=z803 hp
  have hsum:=(List.perm_insertionSort (·≤·) entries).sum_eq
  have ha:0≤ entries.sum - z26 newValue:=by linarith
  have hle:entries.sum - z26 newValue≤
    (entries.insertionSort (·≤·)).sum:=by
   rw [hsum]
   exact sub_le_self _ (z480 _)
  constructor
  ·exact z1526 _ _ hsort ha
  ·rw [z1527 _ _ hsort ha hle,hsum]
   linarith
 ·exact ⟨hp,le_antisymm (le_of_not_gt hdecrease) (le_of_not_gt hincrease)⟩
theorem z1730 (entries:List ℝ) (newValue:ℝ)
  (hp:z182 entries) (hd:z26 newValue < entries.sum) :
  ∃ ordered:List ℝ,ordered.Perm entries∧
   z293 (entries.sum - z26 newValue) ordered
    (z34 entries newValue):=by
 refine ⟨entries.insertionSort (·≤·),List.perm_insertionSort _ _,?_⟩
 rw [z34,if_neg (not_lt.mpr hd.le),if_pos hd]
 apply z1525 _ _ (z803 hp)
  (List.pairwise_insertionSort _ _) (by linarith)
 rw [(List.perm_insertionSort (·≤·) entries).sum_eq]
 exact sub_le_self _ (z480 _)
theorem z319 (entries:List ℝ) (oldValue newValue:ℝ)
  (hr:z141 entries oldValue) :
  z141 (z34 entries newValue) newValue∧
   (z26 oldValue < z26 newValue→
    z34 entries newValue=
     entries++[z26 newValue - z26 oldValue])∧
   (z26 newValue < z26 oldValue→
    ∃ ordered:List ℝ,ordered.Perm entries∧
     z293 (z26 oldValue - z26 newValue) ordered
      (z34 entries newValue))∧
   (z26 newValue= z26 oldValue→
    z34 entries newValue= entries):=by
 refine ⟨z428 entries newValue hr.1,?_,?_,?_⟩
 ·intro hincrease
  have hsum:entries.sum < z26 newValue:=by
   simpa only [hr.2] using! hincrease
  rw [z34,if_pos hsum,hr.2]
 ·intro hdecrease
  have hsum:z26 newValue < entries.sum:=by
   simpa only [hr.2] using! hdecrease
  obtain ⟨ordered,hperm,hpay⟩:=
   z1730 entries newValue hr.1 hsum
  exact ⟨ordered,hperm,by simpa only [hr.2] using! hpay⟩
 ·intro hequal
  simp only [z34,hr.2,hequal,lt_self_iff_false,if_false]
theorem z227 (entries:List ℝ) (oldValue gain:ℝ)
  (hr:z141 entries oldValue) (hg:0≤ gain) :
  (z34 entries (oldValue+gain)).length≤ entries.length:=by
 have hd:z26 (oldValue+gain)≤ entries.sum:=by
  rw [hr.2]
  exact z865 _ _ hg
 rw [z34,if_neg (not_lt.mpr hd)]
 split_ifs with hstrict
 ·simpa only [List.length_insertionSort] using!
   z1032 (entries.insertionSort (·≤·))
    (entries.sum - z26 (oldValue+gain))
 ·exact le_rfl
theorem z852 (entries:List ℝ) (oldValue gain:ℝ)
  (hr:z141 entries oldValue) (hg:0≤ gain) :
  ∃ ordered:List ℝ,ordered.Perm entries∧
   z606 (z34 entries (oldValue+gain)) ordered:=by
 have hd:z26 (oldValue+gain)≤ entries.sum:=by
  rw [hr.2]
  exact z865 _ _ hg
 rw [z34,if_neg (not_lt.mpr hd)]
 split_ifs with hstrict
 ·exact ⟨entries.insertionSort (·≤·),List.perm_insertionSort _ _,
   z1523 _ _ (sub_nonneg.mpr hd)⟩
 ·exact ⟨entries,List.Perm.refl _,entries,List.Sublist.refl _,List.forall₂_refl _⟩
theorem z853 (entries:List ℝ) (oldValue gain smallest:ℝ)
  (hr:z141 entries oldValue) (hmem:smallest∈entries)
  (hmin:∀ x∈entries,smallest≤ x) (hg:smallest≤ gain) :
  (z34 entries (oldValue+gain)).length < entries.length:=by
 have hs:0 < smallest:=hr.1 smallest hmem
 have hg0:0≤ gain:=(hs.le).trans hg
 have hsort:=z803 hr.1
 have hperm:=List.perm_insertionSort (·≤·) entries
 have hsorted:=List.pairwise_insertionSort (·≤·) entries
 generalize heq:entries.insertionSort (·≤·)= sorted at hsort hperm hsorted
 cases sorted with
 | nil =>
  have:smallest∈([]:List ℝ):=hperm.mem_iff.mpr hmem
  simp at this
 | cons first rest =>
  have hfirst:first= smallest:=by
   have hfmem:first∈entries:=hperm.mem_iff.mp (by simp)
   have hsordered:smallest∈first ::rest:=hperm.mem_iff.mpr hmem
   have hfirstmin:first≤ smallest:=by
    rcases List.mem_cons.mp hsordered with he | he
    ·exact le_of_eq he.symm
    ·exact (List.pairwise_cons.mp hsorted).1 smallest he
   exact le_antisymm hfirstmin (hmin first hfmem)
  have hsmall_sum:smallest≤ entries.sum:=by
   rw [← hperm.sum_eq,List.sum_cons,hfirst]
   exact le_add_of_nonneg_right (z1038
    (z574 hsort))
  have hrequest:smallest≤ entries.sum - z26 (oldValue+gain):=by
   rw [hr.2,z1159 _ _ hg0]
   exact le_min hg (by simpa only [← hr.2] using! hsmall_sum)
  have hdecrease:z26 (oldValue+gain) < entries.sum:=by linarith
  rw [z34,if_neg (not_lt.mpr hdecrease.le),if_pos hdecrease,heq]
  have hlt:=z1524 first
   (entries.sum - z26 (oldValue+gain)) rest (by simpa [hfirst] using! hrequest)
  simpa only [hperm.length_eq] using! hlt
theorem z468 (entries:List ℝ) (oldValue loss:ℝ)
  (hr:z141 entries oldValue) (hh:0≤ loss) :
  z34 entries (oldValue - loss)= entries∨
   ∃ extra:ℝ,0 < extra∧extra≤ loss∧
    z34 entries (oldValue - loss)= entries++[extra]:=by
 have hd:entries.sum≤ z26 (oldValue - loss):=by
  rw [hr.2]
  exact z1160 _ _ hh
 by_cases hstrict:entries.sum < z26 (oldValue - loss)
 ·right
  refine ⟨z26 (oldValue - loss) - entries.sum,sub_pos.mpr hstrict,?_,?_⟩
  ·rw [hr.2]
   exact z1161 _ _ hh
  ·rw [z34,if_pos hstrict]
 ·left
  rw [z34,if_neg hstrict,if_neg (not_lt.mpr hd)]
theorem z699 (entries:List ℝ) (oldValue loss:ℝ)
  (hr:z141 entries oldValue) (hh:0≤ loss) :
  (z34 entries (oldValue - loss)).length≤ entries.length+1:=by
 rcases z468 entries oldValue loss hr hh with heq | ⟨extra,_,_,heq⟩
 ·rw [heq]
  exact Nat.le_succ _
 ·simp only [heq,List.length_append,List.length_cons,List.length_nil,zero_add,le_refl]
structure z1 (Id C:Type*) where
 z0:Finset C
 live:Finset Id
 location:Id→ Option C
 fluid:C→ ℝ
 deficits:C→ List ℝ
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
def registry (W:z1 Id C):Finset Id:=
 W.live.filter (fun e => W.location e= none)
def solids (W:z1 Id C) (c:C):Finset Id:=
 W.live.filter (fun e => W.location e= some c)
noncomputable def z3 (W:z1 Id C) (v:Id→ ℝ) (c:C):ℝ:=
 W.fluid c+∑ e∈W.solids c,v e
def z49 (W:z1 Id C) (S:Finset Id):Prop:=
 ∀ e∈S,e∈W.live∧∃ c,W.location e= some c
structure z28 (W:z1 Id C) (v:Id→ ℝ):Prop where
 value_nonneg:∀ e∈W.live,0≤ v e
 location_mem:∀ e∈W.live,∀ c,W.location e= some c→ c∈W.z0
 z43:∀ c∈W.z0,0≤ W.fluid c
 fluid_sum_eq:(∑ c∈W.z0,W.fluid c)=∑ e∈W.registry,v e
def z171 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ c∈W.z0,z141 (W.deficits c) (W.z3 v c)
def z6 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 W.z28 v∧W.z171 v
noncomputable def z115 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ):z1 Id C where
 z0:=W.z0.erase X
 live:=W.live \ S
 location e:=if W.location e= some X then some (route e) else W.location e
 fluid c:=W.fluid c+γ c
 deficits:=W.deficits
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z54 (W:z1 Id C) (e:Id) :
  e∈W.registry↔ e∈W.live∧W.location e= none:=by
 simp [registry]
omit [DecidableEq Id] in
@[simp] theorem z8 (W:z1 Id C) (c:C) (e:Id) :
  e∈W.solids c↔ e∈W.live∧W.location e= some c:=by
 simp [solids]
@[simp] theorem z900 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z115 X S route γ).z0= W.z0.erase X:=rfl
@[simp] theorem z1838 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z115 X S route γ).live= W.live \ S:=rfl
@[simp] theorem z552 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C) :
  (W.z115 X S route γ).fluid c= W.fluid c+γ c:=rfl
@[simp] theorem z1786 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z115 X S route γ).deficits= W.deficits:=rfl
omit [DecidableEq Id] in
theorem z35 (W:z1 Id C) {X Y:C} (hXY:X≠Y) :
  Disjoint (W.solids X) (W.solids Y):=by
 apply Finset.disjoint_left.mpr
 intro e heX heY
 exact hXY (Option.some.inj (((z8 W X e).mp heX).2.symm.trans
  ((z8 W Y e).mp heY).2))
theorem z186 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {c:C}
  (hc:c∈W.z0.erase X) :
  (W.z115 X S route γ).solids c=
   (W.solids c \ S) ∪ ((W.solids X \ S).filter (fun e => route e= c)):=by
 have hcX:c≠X:=(Finset.mem_erase.mp hc).1
 ext e
 by_cases he:W.location e= some X
 ·simp [z8,z115,he,hcX.symm,and_comm]
 ·simp [z8,z115,he,and_assoc,and_comm]
theorem z925 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) {c:C}
  (hc:c∈W.z0.erase X) :
  Disjoint (W.solids c \ S) ((W.solids X \ S).filter (fun e => route e= c)):=by
 apply (W.z35 (Finset.mem_erase.mp hc).1).mono
 ·exact Finset.sdiff_subset
 ·exact Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
@[simp] theorem z809 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (hS:W.z49 S) :
  (W.z115 X S route γ).registry= W.registry:=by
 ext e
 by_cases heS:e∈S
 ·obtain ⟨he,c,hc⟩:=hS e heS
  simp [z54,z115,heS,hc]
 ·by_cases heX:W.location e= some X
  ·simp [z54,z115,heS,heX]
  ·simp [z54,z115,heS,heX]
@[simp] theorem z1011 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (e:Id) :
  e∈(W.z115 X S route γ).live↔ e∈W.live∧e∉S:=by
 simp [z115]
theorem z999 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {e:Id}
  (he:W.location e= some X) :
  (W.z115 X S route γ).location e= some (route e):=by
 simp [z115,he]
theorem z1448 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {e:Id}
  (he:W.location e≠some X) :
  (W.z115 X S route γ).location e= W.location e:=by
 simp [z115,he]
theorem z1190 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (hX:X∈W.z0) :
  (W.z115 X S route γ).z0.card+1= W.z0.card:=by
 exact Finset.card_erase_add_one hX
theorem z1335 (W:z1 Id C) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (hX:X∈W.z0)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  (∑ c∈(W.z115 X S route γ).z0,
   (W.z115 X S route γ).fluid c)=
    ∑ c∈W.z0,W.fluid c:=by
 simp only [z900,z552,Finset.sum_add_distrib,hsum]
 exact Finset.sum_erase_add _ _ hX
theorem z1008 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hW:W.z28 v) (hX:X∈W.z0)
  (hS:W.z49 S)
  (hroute:∀ e∈W.solids X \ S,route e∈W.z0.erase X)
  (hγ:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  (W.z115 X S route γ).z28 v:=by
 refine ⟨?_,?_,?_,?_⟩
 ·intro e he
  exact hW.value_nonneg e ((z1011 W X S route γ e).mp he).1
 ·intro e he c hloc
  obtain ⟨heLive,heS⟩:=(z1011 W X S route γ e).mp he
  by_cases heX:W.location e= some X
  ·have hroute_mem:route e∈W.z0.erase X:=
    hroute e (Finset.mem_sdiff.mpr ⟨(z8 W X e).mpr ⟨heLive,heX⟩,heS⟩)
   have hrc:route e= c:=Option.some.inj
    ((z999 W X S route γ heX).symm.trans hloc)
   simpa only [z900,hrc] using! hroute_mem
  ·have hec:W.location e= some c:=
    (z1448 W X S route γ heX).symm.trans hloc
   exact Finset.mem_erase.mpr ⟨fun hcX => heX (hcX ▸ hec),
    hW.location_mem e heLive c hec⟩
 ·intro c hc
  have hc':c∈W.z0.erase X:=hc
  exact add_nonneg (hW.z43 c (Finset.mem_erase.mp hc').2) (hγ c hc')
 ·rw [z1335 W X S route γ hX hsum,
   z809 W X S route γ hS]
  exact hW.fluid_sum_eq
noncomputable def z160 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C):ℝ:=
 γ c+(∑ e∈(W.solids X \ S).filter (fun e => route e= c),value e) -
  ∑ e∈W.solids c ∩ S,value e
theorem z898 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hc:c∈W.z0.erase X) :
  (W.z115 X S route γ).z3 value c=
   W.z3 value c+W.z160 value X S route γ c:=by
 have hsplit:=Finset.sum_sdiff (f:=value)
  (Finset.inter_subset_left:W.solids c ∩ S⊆W.solids c)
 rw [Finset.sdiff_inter_self_left] at hsplit
 rw [z3,W.z186 X S route γ hc,
  Finset.sum_union (W.z925 X S route hc)]
 simp only [z552,z3,z160]
 linarith
noncomputable def z136 (W:z1 Id C) (value:Id→ ℝ) :
  z1 Id C:=
 { W with deficits:=fun c => z34 (W.deficits c) (W.z3 value c) }
omit [DecidableEq Id] in
@[simp] theorem z1766 (W:z1 Id C) (value:Id→ ℝ) :
  (W.z136 value).z0= W.z0:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1835 (W:z1 Id C) (value:Id→ ℝ) :
  (W.z136 value).live= W.live:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1840 (W:z1 Id C) (value:Id→ ℝ) :
  (W.z136 value).location= W.location:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1804 (W:z1 Id C) (value:Id→ ℝ) :
  (W.z136 value).fluid= W.fluid:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1893 (W:z1 Id C) (value:Id→ ℝ) (c:C) :
  (W.z136 value).solids c= W.solids c:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1882 (W:z1 Id C) (value:Id→ ℝ) :
  (W.z136 value).registry= W.registry:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1758 (W:z1 Id C)
  (value:Id→ ℝ) (c:C) :
  (W.z136 value).z3 value c= W.z3 value c:=rfl
omit [DecidableEq Id] in
@[simp] theorem z1782 (W:z1 Id C)
  (value:Id→ ℝ) (c:C) :
  (W.z136 value).deficits c=
   z34 (W.deficits c) (W.z3 value c):=rfl
omit [DecidableEq Id] in
@[simp] theorem z660 (W:z1 Id C)
  (value:Id→ ℝ) :
  (W.z136 value).z28 value↔ W.z28 value:=by
 constructor <;> intro h
 ·exact ⟨h.value_nonneg,h.location_mem,h.z43,h.fluid_sum_eq⟩
 ·exact ⟨h.value_nonneg,h.location_mem,h.z43,h.fluid_sum_eq⟩
omit [DecidableEq Id] in
theorem z644 (W:z1 Id C) (value:Id→ ℝ)
  (hpositive:∀ c∈W.z0,z182 (W.deficits c)) :
  (W.z136 value).z171 value:=by
 intro c hc
 exact z428 (W.deficits c) (W.z3 value c) (hpositive c hc)
noncomputable def z11 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ):z1 Id C:=
 (W.z115 X S route γ).z136 value
@[simp] theorem z1768 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z11 value X S route γ).z0= W.z0.erase X:=rfl
@[simp] theorem z1837 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z11 value X S route γ).live= W.live \ S:=rfl
@[simp] theorem z226 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C) :
  (W.z11 value X S route γ).solids c=
   (W.z115 X S route γ).solids c:=rfl
@[simp] theorem z444 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C) :
  (W.z11 value X S route γ).fluid c=
   (W.z115 X S route γ).fluid c:=rfl
theorem z307 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hc:c∈W.z0.erase X) :
  (W.z11 value X S route γ).z3 value c=
   W.z3 value c+W.z160 value X S route γ c:=
 W.z898 value X S route γ c hc
theorem z195 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hc:c∈W.z0.erase X) :
  (W.z11 value X S route γ).deficits c=
   z34 (W.deficits c)
    (W.z3 value c+W.z160 value X S route γ c):=by
 change z34 (W.deficits c)
  ((W.z115 X S route γ).z3 value c)=_
 rw [W.z898 value X S route γ c hc]
theorem z1352 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hW:W.z171 value) :
  (W.z11 value X S route γ).z171 value:=by
 apply z644
 intro c hc
 exact (hW c (Finset.mem_of_mem_erase hc)).1
theorem z1277 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hc:c∈W.z0.erase X) (hW:W.z171 value)
  (hzero:W.z160 value X S route γ c=0) :
  (W.z11 value X S route γ).deficits c= W.deficits c:=by
 rw [W.z195 value X S route γ c hc,hzero,add_zero]
 exact (z319 (W.deficits c) (W.z3 value c)
  (W.z3 value c) (hW c (Finset.mem_of_mem_erase hc))).2.2.2 rfl
theorem z119 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hS:W.z49 S) :
  (W.z11 value X S route γ).registry= W.registry:=
 W.z809 X S route γ hS
theorem z273 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (hX:X∈W.z0) :
  (W.z11 value X S route γ).z0.card+1= W.z0.card:=
 W.z1190 X S route γ hX
theorem z703 (W:z1 Id C) (value:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hW:W.z6 value) (hX:X∈W.z0) (hS:W.z49 S)
  (hroute:∀ e∈W.solids X \ S,route e∈W.z0.erase X)
  (hγ:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  (W.z11 value X S route γ).z6 value:=by
 constructor
 ·apply (z660 _ _).mpr
  exact W.z1008 value X S route γ hW.1 hX hS hroute hγ hsum
 ·exact W.z1352 value X S route γ hW.2
end z1
end MM
namespace MM
variable {C Id:Type*}
theorem z697 [DecidableEq C] (z0:Finset C)
  (X:C) (hk:2≤ z0.card):(z0.erase X).Nonempty:=by
 obtain ⟨Y,hY,hne⟩:=Finset.exists_mem_ne (by omega:1 < z0.card) X
 exact ⟨Y,Finset.mem_erase.mpr ⟨hne,hY⟩⟩
noncomputable def z21 [DecidableEq C] (amount:ℝ) (Y c:C):ℝ:=
 if c= Y then amount else 0
theorem z202 [DecidableEq C] (amount:ℝ) (Y c:C)
  (h:0≤ amount):0≤ z21 amount Y c:=by
 unfold z21
 split <;> simp_all
theorem z524 [DecidableEq C] (z0:Finset C)
  (amount:ℝ) (Y:C) (hY:Y∈z0) :
  ∑ c∈z0,z21 amount Y c= amount:=by
 classical
 simp [z21,hY]
theorem z1576 [DecidableEq C] (z0:Finset C) (X:C)
  (hk:2≤ z0.card) (amount:ℝ) (h:0≤ amount) :
  ∃ (route:Id→ C) (γ:C→ ℝ),
   (∀ e,route e∈z0.erase X)∧
   (∀ c,0≤γ c)∧
   (∑ c∈z0.erase X,γ c)= amount:=by
 obtain ⟨Y,hY⟩:=z697 z0 X hk
 refine ⟨fun _ => Y,z21 amount Y,fun _ => hY,?_,?_⟩
 ·exact fun c => z202 amount Y c h
 ·exact z524 _ amount Y hY
namespace z1
variable [DecidableEq Id] [DecidableEq C]
omit [DecidableEq Id] in
theorem z190 (W:z1 Id C) (S:Finset Id) (X:C)
  (hS:S⊆W.solids X):W.z49 S:=by
 intro e he
 have hs:=Finset.mem_filter.mp (hS he)
 exact ⟨hs.1,X,hs.2⟩
theorem z236 (W:z1 Id C) (S:Finset Id)
  (X Y:C) (hS:S⊆W.solids X ∪ W.solids Y):W.z49 S:=by
 intro e he
 cases Finset.mem_union.mp (hS he) with
 | inl hX =>
  have hs:=Finset.mem_filter.mp hX
  exact ⟨hs.1,X,hs.2⟩
 | inr hY =>
  have hs:=Finset.mem_filter.mp hY
  exact ⟨hs.1,Y,hs.2⟩
theorem z1084 (W:z1 Id C)
  (S:Finset Id) (X c:C) (hS:S⊆W.solids X) (hc:c≠X) :
  W.solids c ∩ S=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro e he
 have hm:=Finset.mem_inter.mp he
 have hcl:=(Finset.mem_filter.mp hm.1).2
 have hxl:=(Finset.mem_filter.mp (hS hm.2)).2
 exact hc (Option.some.inj (hcl.symm.trans hxl))
theorem z1085 (W:z1 Id C)
  (S:Finset Id) (X Y c:C) (hS:S⊆W.solids X ∪ W.solids Y)
  (hcX:c≠X) (hcY:c≠Y):W.solids c ∩ S=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro e he
 have hm:=Finset.mem_inter.mp he
 have hcl:=(Finset.mem_filter.mp hm.1).2
 cases Finset.mem_union.mp (hS hm.2) with
 | inl hx => exact hcX (Option.some.inj (hcl.symm.trans (Finset.mem_filter.mp hx).2))
 | inr hy => exact hcY (Option.some.inj (hcl.symm.trans (Finset.mem_filter.mp hy).2))
theorem z849 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hS:S⊆W.solids X) (hc:c≠X) :
  W.z160 v X S route γ c=
   γ c+∑ e∈(W.solids X \ S).filter (fun e => route e= c),v e:=by
 simp [z160,W.z1084 S X c hS hc]
theorem z380 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hW:W.z28 v) (hS:S⊆W.solids X) (hc:c≠X)
  (hγ:0≤γ c):0≤ W.z160 v X S route γ c:=by
 rw [W.z849 v X S route γ c hS hc]
 apply add_nonneg hγ
 apply Finset.sum_nonneg
 intro e he
 have hx:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
 exact hW.value_nonneg e (Finset.mem_filter.mp hx).1
theorem z1137 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) :
  W.z160 v X S (fun _ => Y) (z21 (W.fluid X) Y) Y=
   W.fluid X+(∑ e∈W.solids X \ S,v e) - ∑ e∈W.solids Y ∩ S,v e:=by
 simp [z160,z21]
theorem z1716 (W:z1 Id C) (v:Id→ ℝ)
  (X Y c:C) (S:Finset Id) (hS:S⊆W.solids X ∪ W.solids Y)
  (hcX:c≠X) (hcY:c≠Y) :
  W.z160 v X S (fun _ => Y) (z21 (W.fluid X) Y) c=0:=by
 simp [z160,z21,hcY,Ne.symm hcY,
  W.z1085 S X Y c hS hcX hcY]
omit [DecidableEq Id] in
theorem z234 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (hW:W.z28 v) (hX:X∈W.z0)
  (hk:2≤ W.z0.card) :
  ∃ (route:Id→ C) (γ:C→ ℝ),
   (∀ e,route e∈W.z0.erase X)∧
   (∀ c,0≤γ c)∧(∑ c∈W.z0.erase X,γ c)= W.fluid X:=
 z1576 W.z0 X hk (W.fluid X) (hW.z43 X hX)
omit [DecidableEq Id] in
theorem z741 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (hW:W.z28 v) (hX:X∈W.z0)
  (hY:Y∈W.z0) (hXY:X≠Y) :
  (∀ e:Id,(fun _ => Y) e∈W.z0.erase X)∧
  (∀ c,0≤ z21 (W.fluid X) Y c)∧
  (∑ c∈W.z0.erase X,z21 (W.fluid X) Y c)= W.fluid X:=by
 have hYs:Y∈W.z0.erase X:=Finset.mem_erase.mpr ⟨Ne.symm hXY,hY⟩
 exact ⟨fun _ => hYs,fun c => z202 _ Y c (hW.z43 X hX),
  z524 _ _ Y hYs⟩
theorem z450 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hS:S⊆W.solids X) (hc:c∈W.z0.erase X) :
  (W.z11 v X S route γ).z3 v c=
   W.z3 v c+
    (γ c+∑ e∈(W.solids X \ S).filter (fun e => route e= c),v e):=by
 rw [W.z307 v X S route γ c hc,
  W.z849 v X S route γ c hS (Finset.mem_erase.mp hc).1]
theorem z280 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hW:W.z28 v) (hS:S⊆W.solids X)
  (hc:c∈W.z0.erase X) (hγ:0≤γ c) :
  W.z3 v c≤(W.z11 v X S route γ).z3 v c:=by
 rw [W.z307 v X S route γ c hc]
 exact le_add_of_nonneg_right
  (W.z380 v X S route γ c hW hS (Finset.mem_erase.mp hc).1 hγ)
theorem z405 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hW:W.z6 v) (hS:S⊆W.solids X)
  (hc:c∈W.z0.erase X) (hγ:0≤γ c) :
  ((W.z11 v X S route γ).deficits c).length≤(W.deficits c).length:=by
 rw [W.z195 v X S route γ c hc]
 exact z227 _ _ _ (hW.2 c (Finset.mem_of_mem_erase hc))
  (W.z380 v X S route γ c hW.1 hS (Finset.mem_erase.mp hc).1 hγ)
theorem z331 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hY:Y∈W.z0) (hXY:X≠Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).z3 v Y=
   W.z3 v Y+
    (W.fluid X+(∑ e∈W.solids X \ S,v e) - ∑ e∈W.solids Y ∩ S,v e):=by
 rw [W.z307 v X S _ _ Y
  (Finset.mem_erase.mpr ⟨Ne.symm hXY,hY⟩),W.z1137 v X Y S]
theorem z223 (W:z1 Id C) (v:Id→ ℝ)
  (X Y c:C) (S:Finset Id) (hS:S⊆W.solids X ∪ W.solids Y)
  (hc:c∈W.z0.erase X) (hcY:c≠Y) (hW:W.z171 v) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).z3 v c=
    W.z3 v c∧
   (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).deficits c=
    W.deficits c:=by
 have hzero:=W.z1716 v X Y c S hS (Finset.mem_erase.mp hc).1 hcY
 constructor
 ·rw [W.z307 v X S _ _ c hc,hzero,add_zero]
 ·exact W.z1277 v X S _ _ c hc hW hzero
theorem z277 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hY:Y∈W.z0) (hXY:X≠Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).solids Y=
   (W.solids Y \ S) ∪ (W.solids X \ S):=by
 rw [W.z226,W.z186 X S _ _
  (Finset.mem_erase.mpr ⟨Ne.symm hXY,hY⟩)]
 simp
theorem z243 (W:z1 Id C) (v:Id→ ℝ)
  (X Y c:C) (S:Finset Id) (hS:S⊆W.solids X ∪ W.solids Y)
  (hc:c∈W.z0.erase X) (hcY:c≠Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).solids c=
   W.solids c:=by
 rw [W.z226,W.z186 X S _ _ hc]
 simp only [Ne.symm hcY,Finset.filter_false,Finset.union_empty]
 apply Finset.sdiff_eq_self_of_disjoint
 exact Finset.disjoint_iff_inter_eq_empty.mpr
  (W.z1085 S X Y c hS (Finset.mem_erase.mp hc).1 hcY)
theorem z214 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hW:W.z6 v) (hX:X∈W.z0) (hS:S⊆W.solids X)
  (hroute:∀ e∈W.solids X \ S,route e∈W.z0.erase X)
  (hγ:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X) :
  (W.z11 v X S route γ).z6 v:=
 W.z703 v X S route γ hW hX
  (W.z190 S X hS) hroute hγ hsum
theorem z189 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hS:S⊆W.solids X ∪ W.solids Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).z6 v:=by
 have hdata:=W.z741 v X Y hW.1 hX hY hXY
 exact W.z703 v X S _ _ hW hX
  (W.z236 S X Y hS)
  (fun e _ => hdata.1 e) (fun c _ => hdata.2.1 c) hdata.2.2
end z1
end MM
namespace MM
theorem z1135 {Id:Type*} [DecidableEq Id]
  (live removed:Finset Id) :
  (live \ removed).toList.Perm
   (z77 live.toList (fun e => decide (e∈removed))):=by
 apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
  (z1318 _ _ (Finset.nodup_toList _))).mpr
 intro e
 simp [z77,Finset.mem_sdiff]
theorem z89 {Id:Type*} [LinearOrder Id]
  (live removed:Finset Id) (value:Id→ ℝ) (r:ℕ) :
  z10 (live \ removed).toList value r=
   z10 (z77 live.toList (fun e => decide (e∈removed)))
    value r:=by
 unfold z10
 rw [z562 value (z1135 live removed)]
theorem z1046
  {Id ι:Type*} [LinearOrder Id] {m:ℕ}
  (w:z9 ι (Fin m)) (i:ι) (U T:Finset (Fin m))
  (live removed:Finset Id) (value:Id→ ℝ)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hvalid:∀ r,z10 live.toList value r≤
   z29 (z17 U) (w.weight i) r)
  (cert:z83 (z17 U) (z4 value live.toList)
   (fun g => decide (g∈T)) (fun e => decide (e∈removed))) (r:ℕ) :
  z10 (live \ removed).toList value r≤
   z29 (z17 (U \ T)) (w.weight i) r:=by
 rw [z89]
 exact z1047 w i U T live.toList value
  (fun e => decide (e∈removed)) ho hn live.nodup_toList hvalid cert r
theorem z19.z997
  {Id ι:Type*} [LinearOrder Id] [DecidableEq ι] {m:ℕ}
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (live removed:Finset Id) (value:Id→ ℝ)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hvalid:∀ r,z10 live.toList value r≤
   z29 (z17 U) (w.weight i) r)
  (cert:z83 (z17 U) (z4 value live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈removed))) (r:ℕ) :
  z10 (live \ removed).toList value r≤
   z29 (z17 nextU) (w.weight i) r:=by
 rw [step.next_goods]
 exact z1046 w i U (z27 U step.ranks)
  live removed value ho hn hvalid cert r
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
def z7 (W:z1 Id C) (value:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m)):Prop:=
 ∀ r,z10 W.live.toList value r≤
  z29 (z17 U) (w.weight i) r
theorem z1717 [DecidableEq ι]
  (W:z1 Id C) (value:Id→ ℝ) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hvalid:W.z7 value w i U)
  (cert:z83 (z17 U) (z4 value W.live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈S))) :
  (W.z115 X S route γ).z7 value w i nextU:=by
 intro r
 exact step.z997 i W.live S value ho hn hvalid cert r
theorem z117 [DecidableEq ι]
  (W:z1 Id C) (value:Id→ ℝ) (X:C)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hvalid:W.z7 value w i U)
  (cert:z83 (z17 U) (z4 value W.live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈S))) :
  (W.z11 value X S route γ).z7 value w i nextU:=by
 exact W.z1717 value X S route γ step i ho hn hvalid cert
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
def IsPebble (v:Id→ ℝ) (e:Id):Prop:=(2 / 9:ℝ)≤ v e
noncomputable def z5 (W:z1 Id C) (v:Id→ ℝ):Finset Id:=by
 classical
 exact W.live.filter (IsPebble v)
noncomputable def pebbles (W:z1 Id C) (v:Id→ ℝ) (c:C):Finset Id:=by
 classical
 exact (W.solids c).filter (IsPebble v)
noncomputable def z2 (W:z1 Id C) (v:Id→ ℝ) (c:C):ℕ:=
 (W.pebbles v c).card
def z25 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ e∈W.live,(∃ c,W.location e= some c)↔ IsPebble v e
def Clean (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ c∈W.z0,1≤ W.z3 v c
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z105 (W:z1 Id C) (v:Id→ ℝ) (e:Id) :
  e∈W.z5 v↔ e∈W.live∧IsPebble v e:=by
 classical
 simp [z5]
omit [DecidableEq Id] in
@[simp] theorem z16 (W:z1 Id C) (v:Id→ ℝ) (c:C) (e:Id) :
  e∈W.pebbles v c↔ e∈W.solids c∧IsPebble v e:=by
 classical
 simp [pebbles]
omit [DecidableEq Id] in
theorem z65 (W:z1 Id C) (v:Id→ ℝ)
  (hrep:W.z25 v) (c:C):W.pebbles v c= W.solids c:=by
 classical
 apply Finset.filter_eq_self.mpr
 intro e he
 obtain ⟨hl,ho⟩:=(z8 W c e).mp he
 exact (hrep e hl).mp ⟨c,ho⟩
theorem z654 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v) :
  W.z5 v= W.z0.biUnion (W.pebbles v):=by
 classical
 ext e
 simp only [z105,Finset.mem_biUnion,z16,z8]
 constructor
 ·rintro ⟨hl,hp⟩
  obtain ⟨c,hc⟩:=(hrep e hl).mpr hp
  exact ⟨c,hW.location_mem e hl c hc,⟨hl,hc⟩,hp⟩
 ·rintro ⟨c,_,⟨hl,_⟩,hp⟩
  exact ⟨hl,hp⟩
theorem z353 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v) :
  (∑ c∈W.z0,W.z2 v c)=(W.z5 v).card:=by
 classical
 rw [W.z654 v hW hrep,Finset.card_biUnion]
 ·rfl
 ·intro X _ Y _ hXY
  exact (W.z35 hXY).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
noncomputable def z106 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):z1 Id C:=
 { W with 
      live:=W.live ∪ Z
      location:=fun e => if e∈Z then some (route e) else W.location e }
omit [DecidableEq C] in
@[simp] theorem z1834 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):(W.z106 Z route).live= W.live ∪ Z:=rfl
omit [DecidableEq C] in
@[simp] theorem z625 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):(W.z106 Z route).z0= W.z0:=rfl
omit [DecidableEq C] in
@[simp] theorem z748 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):(W.z106 Z route).fluid= W.fluid:=rfl
omit [DecidableEq C] in
@[simp] theorem z491 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):(W.z106 Z route).deficits= W.deficits:=rfl
omit [DecidableEq C] in
theorem z678 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C):(W.z106 Z route).registry= W.registry \ Z:=by
 ext e
 by_cases he:e∈Z <;> simp [z54,z106,he]
private theorem z1116 (S T:Finset Id) (v:Id→ ℝ)
  (h:∀ e,v e≠0→ (e∈S↔ e∈T)) :
  (∑ e∈S,v e)=∑ e∈T,v e:=by
 have hS:(∑ e∈S,v e)=∑ e∈S ∪ T,v e:=by
  apply Finset.sum_subset Finset.subset_union_left
  intro e he hnot
  by_contra hv
  exact hnot ((h e hv).mpr ((Finset.mem_union.mp he).resolve_left hnot))
 have hT:(∑ e∈T,v e)=∑ e∈S ∪ T,v e:=by
  apply Finset.sum_subset Finset.subset_union_right
  intro e he hnot
  by_contra hv
  exact hnot ((h e hv).mp ((Finset.mem_union.mp he).resolve_right hnot))
 exact hS.trans hT.symm
theorem z1122 (W:z1 Id C) (v:Id→ ℝ)
  (Z:Finset Id) (route:Id→ C) (hZ:∀ e∈Z,v e=0) (c:C) :
  (∑ e∈(W.z106 Z route).solids c,v e)=∑ e∈W.solids c,v e:=by
 apply z1116
 intro e hv
 have he:e∉Z:=fun h => hv (hZ e h)
 simp [z8,z106,he]
@[simp] theorem z622 (W:z1 Id C) (v:Id→ ℝ)
  (Z:Finset Id) (route:Id→ C) (hZ:∀ e∈Z,v e=0) (c:C) :
  (W.z106 Z route).z3 v c= W.z3 v c:=by
 unfold z3
 rw [z748,W.z1122 v Z route hZ]
omit [DecidableEq C] in
theorem z565 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C) (hZ:Z⊆W.live):(W.z106 Z route).live= W.live:=by
 exact Finset.union_eq_left.mpr hZ
noncomputable def z30 (v:Id→ ℝ) (e:Id ⊕ₗ ℕ):ℝ:=
 z166 v (ofLex e)
noncomputable def z69 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  z1 (Id ⊕ₗ ℕ) C where
 z0:=W.z0
 live:=(W.live.disjSum (Finset.range count)).map toLex.toEmbedding
 location:=fun e => Sum.elim W.location (fun n => some (route n)) (ofLex e)
 fluid:=W.fluid
 deficits:=W.deficits
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z899 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  (W.z69 count route).z0= W.z0:=rfl
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z937 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  (W.z69 count route).fluid= W.fluid:=rfl
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z490 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  (W.z69 count route).deficits= W.deficits:=rfl
omit [DecidableEq Id] [DecidableEq C] in
@[simp] theorem z1498 (W:z1 Id C) (count:ℕ)
  (route:ℕ→ C) (e:Id) :
  (toLex (Sum.inl e)∈(W.z69 count route).live↔ e∈W.live)∧
  (W.z69 count route).location (toLex (Sum.inl e))= W.location e:=by
 simp [z69]
omit [DecidableEq C] in
theorem z1446 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  (W.z69 count route).live.toList.Perm ((z144 W.live.toList count).map toLex):=by
 classical
 apply List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
  ((z796 _ _ (Finset.nodup_toList _)).map toLex.injective)
 ext e
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e => simp [z69,z144]
  | inr n => simp [z69,z144]
section
variable [LinearOrder Id]
omit [DecidableEq Id] [DecidableEq C] in
theorem z1514 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (hn:∀ e∈W.live,0≤ v e) :
  ((z144 (z4 v W.live.toList) count).map toLex).Pairwise
   (z86 (z30 v)):=by
 classical
 apply List.pairwise_map.mpr
 apply List.pairwise_append.mpr
 refine ⟨?_,?_,?_⟩
 ·apply List.pairwise_map.mpr
  simpa [z86,z30,z166] using!
   z155 v W.live.toList
 ·apply List.pairwise_map.mpr
  simpa [z86,z30,z166] using!
   (List.pairwise_le_range (n:=count))
 ·intro a ha b hb
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ha
  obtain ⟨b,_,rfl⟩:=List.mem_map.mp hb
  have haW:a∈W.live:=by simpa using! ha
  have hav:=hn a haW
  rcases hav.eq_or_lt with hv | hv
  ·exact Or.inr ⟨hv.symm,Sum.Lex.inl_le_inr _ _⟩
  ·exact Or.inl hv
omit [DecidableEq C] in
theorem z649 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (route:ℕ→ C) (hn:∀ e∈W.live,0≤ v e) :
  z4 (z30 v) (W.z69 count route).live.toList=
   (z144 (z4 v W.live.toList) count).map toLex:=by
 have hp:(W.z69 count route).live.toList.Perm
   ((z144 (z4 v W.live.toList) count).map toLex):=
  (W.z1446 count route).trans
   ((((z213 v W.live.toList).symm.map Sum.inl).append_right _).map toLex)
 rw [z562 _ hp,z967 _ (W.z1514 v count hn)]
omit [DecidableEq C] in
theorem z686 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (route:ℕ→ C) (hn:∀ e∈W.live,0≤ v e) (rank:ℕ) :
  z10 (W.z69 count route).live.toList (z30 v) rank=
   z10 W.live.toList v rank:=by
 unfold z10
 rw [W.z649 v count route hn]
 simpa only [z501,List.map_map,Function.comp_def,
  z30,ofLex_toLex] using!
   (z1028 (z4 v W.live.toList) v count rank)
end
end z1
theorem z1115 {n:ℕ} (q:Fin (n+1)→ ℕ) (hq:StrictMono q)
  (s:Fin (n+1)):q s+(n - s.val)≤ q (Fin.last n):=by
 have aux:∀ d a (had:a+d < n+1),
   q ⟨a,by omega⟩+d≤ q ⟨a+d,had⟩:=by
  intro d
  induction d with
  | zero => intro a ha; simp
  | succ d ih =>
   intro a ha
   have hi:=ih a (by omega)
   have hs:=hq (show (⟨a+d,by omega⟩:Fin (n+1)) <
     ⟨a+(d+1),ha⟩ from by simp)
   omega
 have he:s.val+(n - s.val)= n:=by omega
 simpa only [he,Fin.last] using! aux (n - s.val) s.val (by omega)
theorem z1582 {C:Type*} [DecidableEq C]
  (z0:Finset C) (r k:ℕ) (hk:0 < k) (hcard:z0.card= k)
  (owner:Fin (r*k+1)→ C) (howner:∀ j,owner j∈z0) :
  ∃ c∈z0,∃ q:Fin (r+1)→ Fin (r*k+1),
   StrictMono q∧(∀ s,owner (q s)= c)∧
   (∀ s,(q s).val≤ r*(k - 1)+s.val)∧
   (∀ s,((Finset.univ.filter (fun j => owner j= c)).sort)[s.val]?=
    some (q s)):=by
 classical
 obtain ⟨c,hc,hcount⟩:=Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
  (s:=Finset.univ) (t:=z0) (f:=owner)
  (fun j _ => howner j) (n:=r) (by simp [hcard,Nat.mul_comm])
 let fiber:=Finset.univ.filter (fun j => owner j= c)
 have hsize:r+1≤ fiber.card:=by exact hcount
 let q:Fin (r+1)→ Fin (r*k+1):=
  fun s => fiber.orderEmbOfFin rfl (Fin.castLE hsize s)
 have hmono:StrictMono q:=(fiber.orderEmbOfFin rfl).strictMono.comp
  (Fin.strictMono_castLE hsize)
 refine ⟨c,hc,q,hmono,?_,?_,?_⟩
 ·intro s
  exact (Finset.mem_filter.mp (fiber.orderEmbOfFin_mem rfl (Fin.castLE hsize s))).2
 ·intro s
  have hgap:=z1115 (fun j => (q j).val) (Fin.val_strictMono.comp hmono) s
  have hlast:=(q (Fin.last r)).isLt
  have hmul:r*(k - 1)+r= r*k:=by
   have he:k - 1+1= k:=by omega
   simpa only [Nat.mul_add,Nat.mul_one] using! congrArg (fun n => r*n) he
  omega
 ·intro s
  simp [q,Finset.orderEmbOfFin_apply,fiber,
   show s.val < fiber.card from (Fin.castLE hsize s).isLt]
def z31.level:z31→ ℕ
 | .r0 => 0
 | .r1 => 1
 | .r2 => 2
 | .r3 => 3
theorem z346 {k:ℕ} (hk:0 < k) (rule:z31) :
  z12 k rule=(List.range (rule.level+1)).map
   (fun s => rule.level*(k - 1)+s):=by
 cases rule <;>
  simp [z12,z31.level,List.range_succ,Nat.mul_sub_left_distrib]
 all_goals omega
theorem z238 {k:ℕ} (hk:0 < k) (r:ℕ)
  (s:Fin (r+1)):r*(k - 1)+s.val < r*k+1:=by
 have he:k - 1+1= k:=by omega
 have hm:r*(k - 1)+r= r*k:=by
  simpa only [Nat.mul_add,Nat.mul_one] using! congrArg (fun n => r*n) he
 omega
theorem z342 {G:Type*} [DecidableEq G]
  (ids:List G) (ranks:List ℕ) (hids:ids.Nodup) (g:G) :
  g∈z22 ids ranks↔ g∈ids∧ids.idxOf g∈ranks:=by
 constructor
 ·intro hg
  obtain ⟨r,hr,hlookup⟩:=(z249 ids ranks g).mp hg
  obtain ⟨hlt,heq⟩:=List.getElem?_eq_some_iff.mp hlookup
  have hindex:ids.idxOf g= r:=by
   rw [← heq,hids.idxOf_getElem]
  exact ⟨z373 ids ranks hg,hindex ▸ hr⟩
 ·rintro ⟨hg,hr⟩
  exact (z249 ids ranks g).mpr ⟨ids.idxOf g,hr,List.getElem?_idxOf hg⟩
noncomputable def z1307 {G H:Type*}
  [DecidableEq G] [DecidableEq H] (real:List G) (witness:List H)
  (ranks:List ℕ) (hreal:real.Nodup) (hwitness:witness.Nodup)
  (hpos:0 < witness.length) (hfull:∀ r∈ranks,r < witness.length) :
  z83 real witness
   (fun g => decide (g∈z22 real ranks))
   (fun e => decide (e∈z22 witness ranks)):=by
 let matchId:G→ H:=fun g =>
  if h:real.idxOf g < witness.length then witness[real.idxOf g] else witness[0]
 have hbound:∀ g,g∈z22 real ranks→ real.idxOf g < witness.length:=by
  intro g hg
  exact hfull _ ((z342 real ranks hreal g).mp hg).2
 refine { matchIdentity:=matchId,maps:=?_,injective:=?_,rank_le:=?_ }
 ·intro g _ hg
  have hmem:g∈z22 real ranks:=by simpa using! hg
  have hr:=hbound g hmem
  have hm:matchId g= witness[real.idxOf g]:=by simp [matchId,hr]
  rw [hm]
  refine ⟨List.getElem_mem hr,?_⟩
  simp only [decide_eq_true_eq]
  apply (z249 witness ranks _).mpr
  exact ⟨real.idxOf g,((z342 real ranks hreal g).mp hmem).2,
   List.getElem?_eq_getElem hr⟩
 ·intro g₁ hg₁ hd₁ g₂ hg₂ hd₂ heq
  have hd₁:g₁∈z22 real ranks:=by simpa using! hd₁
  have hd₂:g₂∈z22 real ranks:=by simpa using! hd₂
  have hr₁:=hbound g₁ hd₁
  have hr₂:=hbound g₂ hd₂
  simp only [matchId,dif_pos hr₁,dif_pos hr₂] at heq
  have hi:=hwitness.getElem_inj_iff.mp heq
  have hi₁:=List.getElem?_idxOf hg₁
  have hi₂:=List.getElem?_idxOf hg₂
  rw [hi] at hi₁
  exact Option.some.inj (hi₁.symm.trans hi₂)
 ·intro g _ hd
  have hd:g∈z22 real ranks:=by simpa using! hd
  have hr:=hbound g hd
  simp only [matchId,dif_pos hr,hwitness.idxOf_getElem]
  exact le_rfl
noncomputable def z418 {Id:Type*} [DecidableEq Id]
  {m:ℕ} (U:Finset (Fin m)) (ids:List Id) (k:ℕ)
  (hk:0 < k) (rule:z31) (hids:ids.Nodup)
  (hlen:rule.level*k+1≤ ids.length) :
  z83 (z17 U) ids
   (fun g => decide (g∈z27 U (z12 k rule)))
   (fun e => decide (e∈(z22 ids (z12 k rule)).toFinset)):=by
 have hfull:∀ r∈z12 k rule,r < ids.length:=by
  intro r hr
  rw [z346 hk rule] at hr
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hr
  exact lt_of_lt_of_le (z238 hk rule.level
   ⟨s,List.mem_range.mp hs⟩) hlen
 simpa only [z27,List.mem_toFinset] using!
  z1307 (z17 U) ids (z12 k rule)
   (z145 U) hids (by omega) hfull
theorem z1191 {Id:Type*} [DecidableEq Id]
  (ids:List Id) (ranks:List ℕ) (pebble:Id→ Prop) [DecidablePred pebble]
  (P:ℕ) (hids:ids.Nodup) (hfull:∀ r∈ranks,r < ids.length)
  (hclass:∀ e∈ids,pebble e↔ ids.idxOf e < P) :
  ((z22 ids ranks).toFinset.filter pebble).card=
   (ranks.toFinset.filter (fun r => r < P)).card:=by
 apply Finset.card_bij (fun e _ => ids.idxOf e)
 ·intro e he
  obtain ⟨he,hp⟩:=Finset.mem_filter.mp he
  have he:=(z342 ids ranks hids e).mp
   (List.mem_toFinset.mp he)
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he.2,(hclass e he.1).mp hp⟩
 ·intro e he f hf hef
  have he:=z373 ids ranks (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
  have hf:=z373 ids ranks (List.mem_toFinset.mp (Finset.mem_filter.mp hf).1)
  have heq:=List.getElem?_idxOf he
  rw [hef] at heq
  exact Option.some.inj (heq.symm.trans (List.getElem?_idxOf hf))
 ·intro r hr
  obtain ⟨hr,hp⟩:=Finset.mem_filter.mp hr
  have hr:=List.mem_toFinset.mp hr
  have hlt:=hfull r hr
  refine ⟨ids[r],?_,hids.idxOf_getElem r hlt⟩
  apply Finset.mem_filter.mpr
  constructor
  ·apply List.mem_toFinset.mpr
   exact (z249 ids ranks _).mpr ⟨r,hr,List.getElem?_eq_getElem hlt⟩
  ·exact (hclass _ (List.getElem_mem hlt)).mpr (by simpa only [hids.idxOf_getElem] using! hp)
theorem z1193 (r k P:ℕ) :
  (((List.range (r+1)).map (fun s => r*(k - 1)+s)).toFinset.filter
   (fun t => t < P)).card= min (r+1) (P - r*(k - 1)):=by
 have hf:(Finset.range (r+1)).filter (fun s => r*(k - 1)+s < P)=
   Finset.range (min (r+1) (P - r*(k - 1))):=by
  ext s
  simp only [Finset.mem_filter,Finset.mem_range]
  omega
 have hmap:((List.range (r+1)).map (fun s => r*(k - 1)+s)).toFinset=
   (Finset.range (r+1)).image (fun s => r*(k - 1)+s):=by
  ext s
  simp
 rw [hmap,Finset.filter_image]
 rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),hf,
  Finset.card_range]
theorem z1703 (r k P:ℕ) (hP:k≤ P) :
  k - 1≤ P - min (r+1) (P - r*(k - 1)):=by
 by_cases hr:r=0
 ·subst r
  simp only [zero_add,zero_mul,Nat.sub_zero]
  omega
 ·have hr:1≤ r:=by omega
  have hm:k - 1≤ r*(k - 1):=by
   simpa only [one_mul] using! Nat.mul_le_mul_right (k - 1) hr
  omega
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
theorem z815 (W:z1 Id C) (ids:List Id)
  (r k:ℕ) (hk:0 < k) (hcard:W.z0.card= k)
  (hlen:r*k+1≤ ids.length) (hids:ids.Nodup)
  (hsolid:∀ j:Fin (r*k+1),∃ c∈W.z0,
   ids[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids c) :
  ∃ c∈W.z0,∃ q:Fin (r+1)→ Fin (r*k+1),
   StrictMono q∧
   (∀ s,ids[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.solids c)∧
   (∀ s,(q s).val≤ r*(k - 1)+s.val)∧
   Function.Injective (fun s => ids[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen))∧
   (∀ s,((Finset.univ.filter (fun j:Fin (r*k+1) =>
    ids[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids c)).sort)[s.val]?=
    some (q s)):=by
 classical
 let owner:Fin (r*k+1)→ C:=fun j => (hsolid j).choose
 have howner:∀ j,owner j∈W.z0:=fun j => (hsolid j).choose_spec.1
 have howned:∀ j,ids[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids (owner j):=
  fun j => (hsolid j).choose_spec.2
 obtain ⟨c,hc,q,hmono,hq,hbound,hfirst⟩:=
  z1582 W.z0 r k hk hcard owner howner
 refine ⟨c,hc,q,hmono,?_,hbound,?_,?_⟩
 ·intro s
  simpa only [hq s] using! howned (q s)
 ·intro s t hst
  exact hmono.injective (Fin.ext (hids.getElem_inj_iff.mp hst))
 ·have hfiber:Finset.univ.filter (fun j:Fin (r*k+1) =>
    ids[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids c)=
    Finset.univ.filter (fun j => owner j= c):=by
   ext j
   simp only [Finset.mem_filter,Finset.mem_univ,true_and]
   constructor
   ·intro hj
    exact Option.some.inj (((W.z8 _ _).mp (howned j)).2.symm.trans
     ((W.z8 _ _).mp hj).2)
   ·intro hj
    simpa only [hj] using! howned j
  simpa only [hfiber] using! hfirst
end z1
theorem z1005 (xs:List ℝ) (hxs:xs.Pairwise (·≥·))
  {c:ℝ} (hc:0 < c) (r:ℕ) :
  r < xs.countP (fun x => decide (c≤ x))↔ c≤(xs[r]?).getD 0:=by
 induction xs generalizing r with
 | nil => simp [not_le.mpr hc]
 | cons x xs ih =>
  obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp hxs
  by_cases hx:c≤ x
  ·cases r with
   | zero => simp [hx]
   | succ r => simpa [List.countP_cons,hx] using! ih htail r
  ·have hzero:xs.countP (fun y => decide (c≤ y))=0:=by
    apply List.countP_eq_zero.mpr
    intro y hy
    have hyc:y < c:=lt_of_le_of_lt (hhead y hy) (lt_of_not_ge hx)
    simpa using! not_le.mpr hyc
   cases r with
   | zero => simp [hx,hzero]
   | succ r => simpa [List.countP_cons,hx,hzero] using! ih htail r
namespace z1
variable {Id C:Type*} [LinearOrder Id]
private noncomputable instance z1858 (v:Id→ ℝ):DecidablePred (IsPebble v):=
 fun _ => Classical.propDecidable _
theorem z995 (W:z1 Id C) (v:Id→ ℝ) :
  (W.z5 v).card=
   ((z4 v W.live.toList).map v).countP (fun x => decide ((2 / 9:ℝ)≤ x)):=by
 classical
 have hs:((z4 v W.live.toList).filter (fun e => decide (IsPebble v e))).toFinset=
   W.z5 v:=by
  ext e
  simp [z5]
 rw [← hs,List.toFinset_card_of_nodup ((z38 v W.live.nodup_toList).filter _),
  List.countP_map,List.countP_eq_length_filter]
 rfl
theorem z64 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (he:e∈W.live) :
  IsPebble v e↔ (z4 v W.live.toList).idxOf e < (W.z5 v).card:=by
 classical
 have hm:e∈z4 v W.live.toList:=by simp [he]
 have hl:=List.getElem?_idxOf hm
 have hv:=z1005 ((z4 v W.live.toList).map v)
  (z337 v W.live.toList) (show (0:ℝ) < 2 / 9 by norm_num)
  ((z4 v W.live.toList).idxOf e)
 rw [← W.z995 v] at hv
 simpa [IsPebble,List.getElem?_map,hl] using! hv.symm
theorem z419 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hk:0 < k) (rule:z31)
  (hlen:rule.level*k+1≤ W.live.card) :
  (((z22 (z4 v W.live.toList) (z12 k rule)).toFinset).filter
   (IsPebble v)).card=
   min (rule.level+1) ((W.z5 v).card - rule.level*(k - 1)):=by
 classical
 have hfull:∀ r∈z12 k rule,r < (z4 v W.live.toList).length:=by
  intro r hr
  rw [z346 hk rule] at hr
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hr
  have ht:=z238 hk rule.level ⟨s,List.mem_range.mp hs⟩
  simpa using! lt_of_lt_of_le ht hlen
 rw [z1191 _ _ _ _ (z38 v W.live.nodup_toList)
  hfull (fun e he => W.z64 v e (by simpa using! he)),
  z346 hk rule,z1193]
theorem z246 (W V:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hV:V.live= W.live \ S) :
  V.z5 v= W.z5 v \ S:=by
 classical
 ext e
 simp [z5,hV,and_assoc,and_comm]
theorem z506 (W V:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hS:S⊆W.live) (hV:V.live= W.live \ S) :
  (V.z5 v).card=(W.z5 v).card - (S.filter (IsPebble v)).card:=by
 classical
 have he:W.z5 v ∩ S= S.filter (IsPebble v):=by
  ext e
  simp only [Finset.mem_inter,z105,Finset.mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hS h.1,h.2⟩,h.1⟩⟩
 rw [W.z246 V v S hV,Finset.card_sdiff,Finset.inter_comm S,he]
theorem z1579 (W V:z1 Id C)
  (v:Id→ ℝ) {k:ℕ} (hk:0 < k) (rule:z31)
  (hlen:rule.level*k+1≤ W.live.card) (hP:k≤(W.z5 v).card)
  (hV:V.live= W.live \
   (z22 (z4 v W.live.toList) (z12 k rule)).toFinset) :
  k - 1≤(V.z5 v).card:=by
 classical
 have hs:(z22 (z4 v W.live.toList) (z12 k rule)).toFinset⊆
   W.live:=by
  intro e he
  have hm:=z373 _ _ (List.mem_toFinset.mp he)
  simpa using! hm
 rw [W.z506 V v _ hs hV,W.z419 v hk rule hlen]
 exact z1703 rule.level k (W.z5 v).card hP
end z1
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z18 (W:z1 Id C) (v:Id→ ℝ):ℝ:=by
 classical
 exact (insert G₀.eps ((W.live.filter (fun e => ¬ IsPebble v e)).image v)).max'
  (Finset.insert_nonempty _ _)
omit [DecidableEq Id] [DecidableEq C] in
theorem z530 (W:z1 Id C) (v:Id→ ℝ) :
  G₀.eps≤ W.z18 v:=by
 classical
 exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
omit [DecidableEq Id] [DecidableEq C] in
theorem z175 (W:z1 Id C) (v:Id→ ℝ) :
  0≤ W.z18 v:=G₀.pos.le.trans (W.z530 v)
omit [DecidableEq Id] [DecidableEq C] in
theorem z264 (W:z1 Id C) (v:Id→ ℝ) {e:Id}
  (he:e∈W.live) (hp:¬ IsPebble v e):v e≤ W.z18 v:=by
 classical
 exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨e,Finset.mem_filter.mpr ⟨he,hp⟩,rfl⟩))
omit [DecidableEq Id] [DecidableEq C] in
theorem z700 (W:z1 Id C) (v:Id→ ℝ) (a:ℝ) :
  W.z18 v≤ a↔ G₀.eps≤ a∧∀ e∈W.live,¬ IsPebble v e→ v e≤ a:=by
 classical
 simp [z18,Finset.max'_le_iff]
 aesop
omit [DecidableEq Id] [DecidableEq C] in
theorem z854 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (route:ℕ→ C) :
  (W.z69 n route).z18 (z30 v)= W.z18 v:=by
 classical
 apply le_antisymm
 ·rw [z700]
  refine ⟨W.z530 v,?_⟩
  intro e he hp
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e =>
    have hl:e∈W.live:=by simpa [z69] using! he
    exact W.z264 v hl hp
   | inr j => exact W.z175 v
 ·rw [z700]
  refine ⟨z530 _ _,?_⟩
  intro e he hp
  exact z264 (W.z69 n route) (z30 v) (e:=toLex (Sum.inl e))
   (by simpa [z69] using! he) hp
omit [DecidableEq Id] [DecidableEq C] in
theorem z877 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (route:ℕ→ C) :
  ((W.z69 n route).z5 (z30 v)).card=
   (W.z5 v).card:=by
 classical
 have hset:(W.z69 n route).z5 (z30 v)=
   ((W.z5 v).disjSum (∅:Finset ℕ)).map toLex.toEmbedding:=by
  unfold z5
  ext e
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e => simp [z69,IsPebble,z30,z166]
   | inr j =>
    norm_num [z69,IsPebble,z30,z166]
    intro a _ _ h
    cases h
 rw [hset]
 simp
omit [DecidableEq Id] [DecidableEq C] in
theorem z320 {D:Type*} [DecidableEq D]
  (W:z1 Id C) (Q:z1 Id D) (v:Id→ ℝ)
  (h:W.live= Q.live):W.z18 v= Q.z18 v:=by
 classical
 simp only [z18,h]
omit [DecidableEq Id] [DecidableEq C] in
theorem z146 {D:Type*}
  (W:z1 Id C) (Q:z1 Id D) (v v':Id→ ℝ)
  (hlive:Q.live⊆W.live)
  (hdec:∀ e∈Q.live,v' e≤ v e)
  (hpebble:∀ e∈Q.live,IsPebble v e→ v' e= v e) :
  Q.z18 v'≤ W.z18 v:=by
 classical
 unfold z18
 apply Finset.max'_le
 intro x hx
 rcases Finset.mem_insert.mp hx with rfl | hx
 ·exact W.z530 v
 ·obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨he,hp⟩:=Finset.mem_filter.mp he
  have hpold:¬ IsPebble v e:=by
   intro hold
   apply hp
   unfold IsPebble at*
   rwa [hpebble e he hold]
  exact (hdec e he).trans (W.z264 v (hlive he) hpold)
def WLC (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ c∈W.z0,7 / 9+W.z18 v < W.z3 v c
def z94 (ids:List Id) (k:ℕ) (r:Fin k):Finset Id:=
 (z22 ids [r.val,k+r.val,2*k+r.val]).toFinset
theorem z510 (ids:List Id) (k:ℕ) (r:Fin k) (e:Id) :
  e∈z94 ids k r↔
   ids[r.val]?= some e∨ids[k+r.val]?= some e∨ids[2*k+r.val]?= some e:=by
 simp [z94,z22]
theorem z365 (ids:List Id) (hn:ids.Nodup)
  (k:ℕ) (r:Fin k) (e:Id) :
  e∈z94 ids k r↔ e∈ids∧
   (ids.idxOf e= r.val∨ids.idxOf e= k+r.val∨ids.idxOf e=2*k+r.val):=by
 simp only [z94,List.mem_toFinset,
  z342 ids _ hn,List.mem_cons,List.not_mem_nil,or_false]
theorem z1176 (ids:List Id) (k:ℕ) (r:Fin k) :
  z94 ids k r⊆ids.toFinset:=by
 intro e he
 exact List.mem_toFinset.mpr (z373 ids _ (List.mem_toFinset.mp he))
theorem z869 (k:ℕ) (r:Fin k) :
  [r.val,k+r.val,2*k+r.val].Nodup:=by
 have hr:=r.isLt
 have hk:k≠0:=by omega
 have hkk:k≠2*k:=by omega
 simp [hk,hkk]
theorem z1188 (ids:List Id) (hn:ids.Nodup)
  (k:ℕ) (hlen:3*k≤ ids.length) (r:Fin k) :
  (z94 ids k r).card=3:=by
 rw [z94,List.toFinset_card_of_nodup
  (z520 hn (z869 k r))]
 have h0:r.val < ids.length:=by omega
 have h1:k+r.val < ids.length:=by omega
 have h2:2*k+r.val < ids.length:=by omega
 simp [z22,List.getElem?_eq_getElem h0,List.getElem?_eq_getElem h1,
  List.getElem?_eq_getElem h2]
theorem z484 (ids:List Id) (hn:ids.Nodup)
  (k:ℕ) (r:Fin k) (v:Id→ ℝ) :
  (∑ e∈z94 ids k r,v e)=
   z29 ids v r.val+z29 ids v (k+r.val)+
    z29 ids v (2*k+r.val):=by
 rw [z94,List.sum_toFinset _
  (z520 hn (z869 k r))]
 cases h0:ids[r.val]? <;> cases h1:ids[k+r.val]? <;>
  cases h2:ids[2*k+r.val]? <;>
   simp [z22,z29,h0,h1,h2,add_assoc]
theorem z868 (ids:List Id) (hn:ids.Nodup)
  (k:ℕ) {r s:Fin k} (hrs:r≠s) :
  Disjoint (z94 ids k r) (z94 ids k s):=by
 apply Finset.disjoint_left.mpr
 intro e he hf
 obtain ⟨_,hr⟩:=(z365 ids hn k r e).mp he
 obtain ⟨_,hs⟩:=(z365 ids hn k s e).mp hf
 have hne:r.val≠s.val:=fun h => hrs (Fin.ext h)
 rcases hr with hr | hr | hr <;> rcases hs with hs | hs | hs <;> omega
theorem z483 (ids:List Id) (hn:ids.Nodup)
  (k:ℕ) :
  Finset.univ.biUnion (z94 ids k)=(ids.take (3*k)).toFinset:=by
 classical
 ext e
 simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,List.mem_toFinset]
 constructor
 ·rintro ⟨r,hr⟩
  obtain ⟨he,hr⟩:=(z365 ids hn k r e).mp hr
  have hi:ids.idxOf e < 3*k:=by rcases hr with hr | hr | hr <;> omega
  exact (List.mem_take_iff_idxOf_lt he).mpr hi
 ·intro he
  obtain ⟨i,hi,heq⟩:=List.mem_take_iff_getElem.mp he
  have hin:i < ids.length:=(lt_min_iff.mp hi).2
  have hik:i < 3*k:=(lt_min_iff.mp hi).1
  have hget:ids[i]?= some e:=by
   simpa only [List.getElem?_eq_getElem hin] using! congrArg some heq
  by_cases hi0:i < k
  ·exact ⟨⟨i,hi0⟩,(z510 ids k _ e).mpr (Or.inl hget)⟩
  ·by_cases hi1:i < 2*k
   ·refine ⟨⟨i - k,by omega⟩,(z510 ids k _ e).mpr (Or.inr (Or.inl ?_))⟩
    simpa only [show k+(i - k)= i by omega] using! hget
   ·refine ⟨⟨i - 2*k,by omega⟩,(z510 ids k _ e).mpr (Or.inr (Or.inr ?_))⟩
    simpa only [show 2*k+(i - 2*k)= i by omega] using! hget
theorem z1695 (ids:List Id) (hn:ids.Nodup)
  (k:ℕ) (v:Id→ ℝ) :
  (∑ r:Fin k,∑ e∈z94 ids k r,v e)=
   ∑ e∈(ids.take (3*k)).toFinset,v e:=by
 classical
 rw [← z483 ids hn k]
 symm
 apply Finset.sum_biUnion
 intro r _ s _ hrs
 exact z868 ids hn k hrs
theorem z466 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) :
  (∑ c∈W.z0,W.z3 v c)=∑ e∈W.live,v e:=by
 classical
 have hpartition:W.registry ∪ W.z0.biUnion W.solids= W.live:=by
  ext e
  simp only [Finset.mem_union,z54,Finset.mem_biUnion,z8]
  constructor
  ·rintro (⟨he,_⟩ | ⟨c,_,he,_⟩) <;> exact he
  ·intro he
   cases hloc:W.location e with
   | none => exact Or.inl ⟨he,rfl⟩
   | some c => exact Or.inr ⟨c,hW.location_mem e he c hloc,he,rfl⟩
 have hdisjoint:Disjoint W.registry (W.z0.biUnion W.solids):=by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨_,he⟩:=(z54 W e).mp he
  obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp hf
  have hc:=(z8 W c e).mp hc
  simp [he] at hc
 calc
  (∑ c∈W.z0,W.z3 v c)=
    (∑ c∈W.z0,W.fluid c)+∑ c∈W.z0,∑ e∈W.solids c,v e:=by
   simp only [z3,Finset.sum_add_distrib]
  _=(∑ e∈W.registry,v e)+∑ e∈W.z0.biUnion W.solids,v e:=by
   rw [hW.fluid_sum_eq,Finset.sum_biUnion]
   intro c _ d _ hcd
   exact W.z35 hcd
  _=∑ e∈W.live,v e:=by rw [← Finset.sum_union hdisjoint,hpartition]
def z70 {k:ℕ} [LinearOrder Id] (W:z1 Id (Fin k))
  (v:Id→ ℝ):Prop:=
 W.z0= Finset.univ∧3*k≤ W.live.card∧
  (W.z5 v).card≤3*k∧W.WLC v∧
  ∀ r,W.solids r= z94 (z4 v W.live.toList) k r
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
variable [LinearOrder Id]
theorem z70.z1055 {k:ℕ} (W:z1 Id (Fin k))
  (v:Id→ ℝ) (hcan:W.z70 v) {e:Id} (he:e∈W.registry) :
  ¬ IsPebble v e:=by
 obtain ⟨helive,heloc⟩:=(z54 W e).mp he
 intro hp
 have hrank:=(W.z64 v e helive).mp hp
 have heids:e∈z4 v W.live.toList:=by simpa using! helive
 have heprefix:e∈((z4 v W.live.toList).take (3*k)).toFinset:=by
  rw [List.mem_toFinset,List.mem_take_iff_idxOf_lt heids]
  convert hrank.trans_le hcan.2.2.1 using 1
  all_goals first | rfl | exact congrArg (fun d:DecidableEq Id => @List.idxOf Id (@instBEqOfDecidableEq Id d) e (z4 v W.live.toList)) (Subsingleton.elim _ _)
 rw [← z483 _ (z38 _ (Finset.nodup_toList _))] at heprefix
 obtain ⟨r,_,her⟩:=Finset.mem_biUnion.mp heprefix
 rw [← hcan.2.2.2.2 r,z8] at her
 simp [heloc] at her
omit [DecidableEq Id] [DecidableEq C] in
theorem z685 (W:z1 Id C) (v:Id→ ℝ)
  (hn:∀ e∈W.live,0≤ v e) (r:ℕ) :
  0≤ z10 W.live.toList v r:=by
 unfold z10 z29
 cases he:(z4 v W.live.toList)[r]? with
 | none => simp
 | some e =>
  have hem:e∈W.live:=by simpa using! List.mem_of_getElem? he
  simpa using! hn e hem
omit [DecidableEq Id] [DecidableEq C] in
theorem z205 (W:z1 Id C) (v:Id→ ℝ)
  (hn:∀ e∈W.live,0≤ v e) :
  Antitone (z10 W.live.toList v):=by
 intro r s hrs
 by_cases heq:r= s
 ·subst s
  exact le_rfl
 by_cases hs:s < (z4 v W.live.toList).length
 ·have hr:r < (z4 v W.live.toList).length:=lt_of_le_of_lt hrs hs
  have hv:=z244 ((List.pairwise_iff_getElem.mp
   (z155 v W.live.toList)) r s hr hs (lt_of_le_of_ne hrs heq))
  simpa [z10,z29,List.getElem?_eq_getElem hr,
   List.getElem?_eq_getElem hs] using! hv
 ·have hv:z10 W.live.toList v s=0:=
   z502 _ _ (Nat.le_of_not_gt hs)
  rw [hv]
  exact W.z685 v hn r
omit [DecidableEq C] in
theorem z1177 (W:z1 Id C) (v:Id→ ℝ)
  (hn:∀ e∈W.live,0≤ v e) (k:ℕ) :
  Antitone (fun r:Fin k => ∑ e∈z94 (z4 v W.live.toList) k r,v e):=by
 intro r s hrs
 simp only [z484 _ (z38 _ (Finset.nodup_toList _))]
 have ha:=W.z205 v hn
 exact add_le_add (add_le_add (ha hrs) (ha (Nat.add_le_add_left hrs k)))
  (ha (Nat.add_le_add_left hrs (2*k)))
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z53 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ):z1 Id C:=
 { W with
  location:=fun e => if e∈SX then some Y else if e∈SY then some X else W.location e
  fluid:=fun c => W.fluid c - (if c= X then δ else 0)+(if c= Y then δ else 0) }
@[simp] theorem z1762 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) :
  (W.z53 X Y SX SY δ).z0= W.z0:=rfl
@[simp] theorem z1831 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) :
  (W.z53 X Y SX SY δ).live= W.live:=rfl
@[simp] theorem z1777 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) :
  (W.z53 X Y SX SY δ).deficits= W.deficits:=rfl
theorem z776 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) {e:Id} (he:e∈SX) :
  (W.z53 X Y SX SY δ).location e= some Y:=by
 simp [z53,he]
theorem z656 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) {e:Id} (heX:e∉SX) (heY:e∈SY) :
  (W.z53 X Y SX SY δ).location e= some X:=by
 simp [z53,heX,heY]
theorem z235 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) {e:Id} (heX:e∉SX) (heY:e∉SY) :
  (W.z53 X Y SX SY δ).location e= W.location e:=by
 simp [z53,heX,heY]
theorem z203 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).solids X=(W.solids X \ SX) ∪ SY:=by
 have hd:Disjoint SX SY:=(W.z35 hXY).mono hSX hSY
 ext e
 by_cases heX:e∈SX
 ·have heY:e∉SY:=fun h => Finset.disjoint_left.mp hd heX h
  simp [z8,z53,heX,heY,hXY.symm]
 ·by_cases heY:e∈SY
  ·have he:=(z8 W Y e).mp (hSY heY)
   simp [z8,z53,heX,heY,he.1]
  ·simp [z8,z53,heX,heY]
theorem z204 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (_hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).solids Y=(W.solids Y \ SY) ∪ SX:=by
 ext e
 by_cases heX:e∈SX
 ·have he:=(z8 W X e).mp (hSX heX)
  simp [z8,z53,heX,he.1]
 ·by_cases heY:e∈SY
  ·simp [z8,z53,heX,heY,hXY]
  ·simp [z8,z53,heX,heY]
theorem z153 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (c:C) (hcX:c≠X) (hcY:c≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).solids c= W.solids c:=by
 ext e
 by_cases heX:e∈SX
 ·have he:=(z8 W X e).mp (hSX heX)
  simp [z8,z53,heX,he.2,hcX.symm,hcY.symm]
 ·by_cases heY:e∈SY
  ·have he:=(z8 W Y e).mp (hSY heY)
   simp [z8,z53,heX,heY,he.2,hcX.symm,hcY.symm]
  ·simp [z8,z53,heX,heY]
theorem z677 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).registry= W.registry:=by
 ext e
 by_cases heX:e∈SX
 ·have he:=(z8 W X e).mp (hSX heX)
  simp [z54,z53,heX,he.2]
 ·by_cases heY:e∈SY
  ·have he:=(z8 W Y e).mp (hSY heY)
   simp [z54,z53,heX,heY,he.2]
  ·simp [z54,z53,heX,heY]
theorem z184 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y) :
  (W.z53 X Y SX SY δ).fluid X= W.fluid X - δ:=by
 simp [z53,hXY]
theorem z164 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y) :
  (W.z53 X Y SX SY δ).fluid Y= W.fluid Y+δ:=by
 simp [z53,hXY.symm]
theorem z196 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (c:C) (hcX:c≠X) (hcY:c≠Y) :
  (W.z53 X Y SX SY δ).fluid c= W.fluid c:=by
 simp [z53,hcX,hcY]
theorem z1334 (W:z1 Id C) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (hX:X∈W.z0) (hY:Y∈W.z0) :
  (∑ c∈(W.z53 X Y SX SY δ).z0,
   (W.z53 X Y SX SY δ).fluid c)=∑ c∈W.z0,W.fluid c:=by
 simp [z53,Finset.sum_add_distrib,Finset.sum_sub_distrib,hX,hY]
theorem z327 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).z3 v X=
   W.z3 v X - (∑ e∈SX,v e)+(∑ e∈SY,v e) - δ:=by
 have hd:Disjoint (W.solids X \ SX) SY:=
  (W.z35 hXY).mono Finset.sdiff_subset hSY
 have hs:=Finset.sum_sdiff (f:=v) hSX
 rw [z3,W.z203 X Y SX SY δ hXY hSX hSY,
  Finset.sum_union hd,W.z184 X Y SX SY δ hXY]
 unfold z3
 linarith
theorem z262 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).z3 v Y=
   W.z3 v Y - (∑ e∈SY,v e)+(∑ e∈SX,v e)+δ:=by
 have hd:Disjoint (W.solids Y \ SY) SX:=
  (W.z35 hXY.symm).mono Finset.sdiff_subset hSX
 have hs:=Finset.sum_sdiff (f:=v) hSY
 rw [z3,W.z204 X Y SX SY δ hXY hSX hSY,
  Finset.sum_union hd,W.z164 X Y SX SY δ hXY]
 unfold z3
 linarith
theorem z255 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (c:C) (hcX:c≠X) (hcY:c≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.z53 X Y SX SY δ).z3 v c= W.z3 v c:=by
 rw [z3,W.z153 X Y SX SY δ c hcX hcY hSX hSY,
  W.z196 X Y SX SY δ c hcX hcY,z3]
theorem z1478 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (hW:W.z28 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y)
  (hfundX:δ≤ W.fluid X) (hfundY:-δ≤ W.fluid Y) :
  (W.z53 X Y SX SY δ).z28 v:=by
 refine ⟨hW.value_nonneg,?_,?_,?_⟩
 ·intro e he c hc
  by_cases heX:e∈SX
  ·have heq:=(W.z776 X Y SX SY δ heX).symm.trans hc
   exact (Option.some.inj heq) ▸ hY
  ·by_cases heY:e∈SY
   ·have heq:=(W.z656 X Y SX SY δ heX heY).symm.trans hc
    exact (Option.some.inj heq) ▸ hX
   ·apply hW.location_mem e he c
    exact (W.z235 X Y SX SY δ heX heY).symm.trans hc
 ·intro c hc
  by_cases hcX:c= X
  ·subst c
   rw [W.z184 X Y SX SY δ hXY]
   linarith
  ·by_cases hcY:c= Y
   ·subst c
    rw [W.z164 X Y SX SY δ hXY]
    linarith
   ·rw [W.z196 X Y SX SY δ c hcX hcY]
    exact hW.z43 c hc
 ·rw [W.z1334 X Y SX SY δ hX hY,
   W.z677 X Y SX SY δ hSX hSY]
  exact hW.fluid_sum_eq
noncomputable def exchange (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ):z1 Id C:=
 (W.z53 X Y SX SY δ).z136 v
@[simp] theorem z1761 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ):(W.exchange v X Y SX SY δ).z0= W.z0:=rfl
@[simp] theorem z1830 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ):(W.exchange v X Y SX SY δ).live= W.live:=rfl
@[simp] theorem z655 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) :
  (W.exchange v X Y SX SY δ).location=(W.z53 X Y SX SY δ).location:=rfl
@[simp] theorem z111 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (c:C) :
  (W.exchange v X Y SX SY δ).solids c=(W.z53 X Y SX SY δ).solids c:=rfl
@[simp] theorem z163 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (c:C) :
  (W.exchange v X Y SX SY δ).fluid c=(W.z53 X Y SX SY δ).fluid c:=rfl
@[simp] theorem z254 (W:z1 Id C) (v:Id→ ℝ) (X Y:C)
  (SX SY:Finset Id) (δ:ℝ) (c:C) :
  (W.exchange v X Y SX SY δ).z3 v c=
   (W.z53 X Y SX SY δ).z3 v c:=rfl
theorem z239 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y)
  (hfundX:δ≤ W.fluid X) (hfundY:-δ≤ W.fluid Y) :
  (W.exchange v X Y SX SY δ).z6 v:=by
 constructor
 ·exact (z660 _ _).mpr
   (W.z1478 v X Y SX SY δ hW.1 hX hY hXY hSX hSY hfundX hfundY)
 ·apply z644
  intro c hc
  exact (hW.2 c hc).1
theorem z439 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (c:C)
  (hc:c∈W.z0) (hW:W.z171 v)
  (hvalue:(W.z53 X Y SX SY δ).z3 v c= W.z3 v c) :
  (W.exchange v X Y SX SY δ).deficits c= W.deficits c:=by
 change z34 (W.deficits c)
  ((W.z53 X Y SX SY δ).z3 v c)=_
 rw [hvalue]
 exact (z319 _ _ _ (hW c hc)).2.2.2 rfl
theorem z215 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ)
  (hSX:SX⊆W.solids X) (hSY:SY⊆W.solids Y) :
  (W.exchange v X Y SX SY δ).registry= W.registry:=
 W.z677 X Y SX SY δ hSX hSY
theorem z567 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (SX SY:Finset Id) (δ:ℝ) (S:Finset Id)
  (hS:W.z49 S):(W.exchange v X Y SX SY δ).z49 S:=by
 intro e he
 obtain ⟨hlive,c,hc⟩:=hS e he
 refine ⟨hlive,?_⟩
 by_cases heX:e∈SX
 ·exact ⟨Y,W.z776 X Y SX SY δ heX⟩
 ·by_cases heY:e∈SY
  ·exact ⟨X,W.z656 X Y SX SY δ heX heY⟩
  ·exact ⟨c,(W.z235 X Y SX SY δ heX heY).trans hc⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id]
def z44 (S:Finset Id) (v:Id→ ℝ) (first:Id):Prop:=
 first∈S∧IsPebble v first∧
  ∀ e∈S,IsPebble v e→ z86 v first e
theorem z126 (S:Finset Id) (v:Id→ ℝ) {a:Id}
  (ha:a∈S) (hpa:IsPebble v a):∃ first,z44 S v first:=by
 classical
 have haL:a∈z4 v (S.filter (IsPebble v)).toList:=by simp [ha,hpa]
 obtain ⟨first,tail,hL⟩:=List.exists_cons_of_ne_nil (List.ne_nil_of_mem haL)
 have hfL:first∈z4 v (S.filter (IsPebble v)).toList:=by
  rw [hL]
  exact List.mem_cons_self
 have hf:first∈S∧IsPebble v first:=by simpa using! hfL
 refine ⟨first,hf.1,hf.2,?_⟩
 intro e he hp
 have heL:e∈z4 v (S.filter (IsPebble v)).toList:=by simp [he,hp]
 have hs:=z155 v (S.filter (IsPebble v)).toList
 rw [hL] at hs heL
 rcases List.mem_cons.mp heL with rfl | heT
 ·exact Or.inr ⟨rfl,le_rfl⟩
 ·exact (List.pairwise_cons.mp hs).1 e heT
theorem z44.value_le {S:Finset Id} {v:Id→ ℝ} {first e:Id}
  (hf:z44 S v first) (he:e∈S) (hp:IsPebble v e) :
  v e≤ v first:=z244 (hf.2.2 e he hp)
theorem z44.unique {S:Finset Id} {v:Id→ ℝ} {a b:Id}
  (ha:z44 S v a) (hb:z44 S v b):a= b:=by
 have hab:=ha.2.2 b hb.1 hb.2.1
 have hba:=hb.2.2 a ha.1 ha.2.1
 have hv:=le_antisymm (z244 hba) (z244 hab)
 exact le_antisymm ((z447 v a b hv).mp hab)
  ((z447 v b a hv.symm).mp hba)
structure z98 (S:Finset Id) (fluid:ℝ) (v:Id→ ℝ) (τ:ℝ) where
 isolated:Finset Id
 z179:isolated⊆S
 isolatedFluid:ℝ
 otherFluid:ℝ
 isolatedFluid_nonneg:0≤ isolatedFluid
 otherFluid_nonneg:0≤ otherFluid
 fluid_eq:isolatedFluid+otherFluid= fluid
 isolatedValue:τ≤ isolatedFluid+∑ e∈isolated,v e
 otherValue:τ≤ otherFluid+∑ e∈S \ isolated,v e
 pebble_separation:∀ first,z44 S v first→ first∈isolated∧
  ∀ e∈S,IsPebble v e→ e≠first→ e∉isolated
structure z148 (S:Finset Id) (fluid:ℝ) (v:Id→ ℝ) (τ:ℝ) where
 first:Id
 first_rank:z44 S v first
 nonpebbles:Finset Id
 nonpebbles_subset:nonpebbles⊆S
 nonpebbles_not_pebble:∀ e∈nonpebbles,¬ IsPebble v e
 isolatedFluid:ℝ
 otherFluid:ℝ
 isolatedFluid_nonneg:0≤ isolatedFluid
 otherFluid_nonneg:0≤ otherFluid
 fluid_eq:isolatedFluid+otherFluid= fluid
 isolatedValue:τ≤ isolatedFluid+(∑ e∈nonpebbles,v e)+v first
 otherValue:τ≤ otherFluid+((∑ e∈S,v e) - (∑ e∈nonpebbles,v e) - v first)
namespace z148
variable {S:Finset Id} {fluid τ:ℝ} {v:Id→ ℝ}
def isolated (p:z148 S fluid v τ):Finset Id:=insert p.first p.nonpebbles
def other (p:z148 S fluid v τ):Finset Id:=S \ p.isolated
theorem z1332 (p:z148 S fluid v τ) :
  p.first∉p.nonpebbles:=fun h => p.nonpebbles_not_pebble _ h p.first_rank.2.1
theorem z179 (p:z148 S fluid v τ):p.isolated⊆S:=by
 exact Finset.insert_subset p.first_rank.1 p.nonpebbles_subset
theorem z1331 (p:z148 S fluid v τ):p.first∈p.isolated:=by
 simp [isolated]
theorem z1530 (p:z148 S fluid v τ) {e:Id}
  (hp:IsPebble v e):e∈p.isolated↔ e= p.first:=by
 simp only [isolated,Finset.mem_insert]
 exact or_iff_left (fun h => p.nonpebbles_not_pebble _ h hp)
theorem z1117 (p:z148 S fluid v τ) :
  (∑ e∈p.isolated,v e)=(∑ e∈p.nonpebbles,v e)+v p.first:=by
 rw [isolated,Finset.sum_insert p.z1332,add_comm]
theorem z1696 (p:z148 S fluid v τ) :
  (∑ e∈p.other,v e)=(∑ e∈S,v e) - (∑ e∈p.nonpebbles,v e) - v p.first:=by
 have h:=Finset.sum_sdiff p.z179 (f:=v)
 rw [p.z1117] at h
 change (∑ e∈S \ p.isolated,v e)=_
 linarith
theorem z1037 (p:z148 S fluid v τ) :
  τ≤ p.isolatedFluid+(∑ e∈p.isolated,v e)∧
  τ≤ p.otherFluid+(∑ e∈p.other,v e):=by
 rw [p.z1117,p.z1696]
 exact ⟨by simpa only [add_assoc] using! p.isolatedValue,p.otherValue⟩
def toWhole (p:z148 S fluid v τ):z98 S fluid v τ where
 isolated:=p.isolated
 z179:=p.z179
 isolatedFluid:=p.isolatedFluid
 otherFluid:=p.otherFluid
 isolatedFluid_nonneg:=p.isolatedFluid_nonneg
 otherFluid_nonneg:=p.otherFluid_nonneg
 fluid_eq:=p.fluid_eq
 isolatedValue:=p.z1037.1
 otherValue:=p.z1037.2
 pebble_separation:=by
  intro first hf
  have heq:=hf.unique p.first_rank
  subst first
  refine ⟨p.z1331,?_⟩
  intro e _ hp hne he
  exact hne ((p.z1530 hp).mp he)
end z148
def z20 [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (c:C) (τ:ℝ):Prop:=Nonempty (z98 (W.solids c) (W.fluid c) v τ)
theorem z98.canonical {S:Finset Id} {fluid τ:ℝ} {v:Id→ ℝ}
  (p:z98 S fluid v τ) {a:Id} (ha:a∈S) (hpa:IsPebble v a) :
  ∃ q:z148 S fluid v τ,q.isolated= p.isolated:=by
 obtain ⟨first,hf⟩:=z126 S v ha hpa
 obtain ⟨hfi,hother⟩:=p.pebble_separation first hf
 have hsum:=Finset.sum_erase_add p.isolated v hfi
 have htotal:=Finset.sum_sdiff p.z179 (f:=v)
 refine ⟨{ 
      first:=first
      first_rank:=hf
      nonpebbles:=p.isolated.erase first
      nonpebbles_subset:=fun _ h => p.z179 (Finset.mem_of_mem_erase h)
      nonpebbles_not_pebble:=?_
      isolatedFluid:=p.isolatedFluid
      otherFluid:=p.otherFluid
      isolatedFluid_nonneg:=p.isolatedFluid_nonneg
      otherFluid_nonneg:=p.otherFluid_nonneg
      fluid_eq:=p.fluid_eq
      isolatedValue:=by linarith [p.isolatedValue]
      otherValue:=by linarith [p.otherValue] },?_⟩
 ·intro e he hp
  obtain ⟨hne,heI⟩:=Finset.mem_erase.mp he
  exact hother e (p.z179 heI) hp hne heI
 ·exact Finset.insert_erase hfi
def z251 (S:Finset Id) (a b:Id):Finset Id:=insert b (S.erase a)
theorem z1120 (S:Finset Id) (v:Id→ ℝ) {a b:Id}
  (ha:a∈S) (hb:b∉S) :
  (∑ e∈z251 S a b,v e)=(∑ e∈S,v e) - v a+v b:=by
 have hbe:b∉S.erase a:=fun h => hb (Finset.mem_of_mem_erase h)
 rw [z251,Finset.sum_insert hbe]
 have h:=Finset.sum_erase_add S v ha
 linarith
theorem z1328 {S:Finset Id} {v:Id→ ℝ} {a b first next:Id}
  (hf:z44 S v first) (hn:z44 (z251 S a b) v next)
  (ha:a∈S) (hpa:IsPebble v a) (hpb:IsPebble v b) (hab:v a≤ v b) :
  0≤ v next - v first∧v next - v first≤ v b - v a:=by
 have ha_le:=hf.value_le ha hpa
 have hb_le:=hn.value_le (Finset.mem_insert_self _ _) hpb
 have hf_le:v first≤ v next:=by
  by_cases hfa:first= a
  ·simpa only [hfa] using! le_trans hab hb_le
  ·exact hn.value_le (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfa,hf.1⟩)) hf.2.1
 refine ⟨sub_nonneg.mpr hf_le,?_⟩
 rcases Finset.mem_insert.mp hn.1 with hnb | hnS
 ·rw [hnb]
  linarith
 ·have hn_le:=hf.value_le (Finset.mem_of_mem_erase hnS) hn.2.1
  linarith
theorem z1327 {S:Finset Id} {v:Id→ ℝ} {a b first next:Id}
  (hf:z44 S v first) (hn:z44 (z251 S a b) v next)
  (ha:a∈S) (hpa:IsPebble v a) (hpb:IsPebble v b) (hba:v b≤ v a) :
  0≤ v first - v next∧v first - v next≤ v a - v b:=by
 have ha_le:=hf.value_le ha hpa
 have hb_le:=hn.value_le (Finset.mem_insert_self _ _) hpb
 have hn_le:v next≤ v first:=by
  rcases Finset.mem_insert.mp hn.1 with hnb | hnS
  ·rw [hnb]
   exact le_trans hba ha_le
  ·exact hf.value_le (Finset.mem_of_mem_erase hnS) hn.2.1
 refine ⟨sub_nonneg.mpr hn_le,?_⟩
 by_cases hfa:first= a
 ·rw [hfa]
  linarith
 ·have hf_le:=hn.value_le
   (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfa,hf.1⟩)) hf.2.1
  linarith
namespace z148
variable {S:Finset Id} {fluid τ:ℝ} {v:Id→ ℝ}
private theorem z1016 (p:z148 S fluid v τ)
  {a b:Id} (hpa:IsPebble v a):p.nonpebbles⊆z251 S a b:=by
 intro e he
 apply Finset.mem_insert_of_mem
 refine Finset.mem_erase.mpr ⟨?_,p.nonpebbles_subset he⟩
 rintro rfl
 exact p.nonpebbles_not_pebble _ he hpa
theorem z1617 (p:z148 S fluid v τ) {a b:Id}
  (ha:a∈S) (hb:b∉S) (hpa:IsPebble v a) (hpb:IsPebble v b)
  (hab:v a≤ v b) (extra0 extra1:ℝ) (he0:0≤ extra0) (he1:0≤ extra1) :
  ∃ p':z148 (z251 S a b) (fluid+extra0+extra1) v τ,
   p'.nonpebbles= p.nonpebbles:=by
 obtain ⟨first,hf⟩:=z126 (z251 S a b) v
  (Finset.mem_insert_self _ _) hpb
 obtain ⟨hd0,hd1⟩:=z1328 p.first_rank hf ha hpa hpb hab
 have hsum:=z1120 S v ha hb
 refine ⟨{ 
      first:=first
      first_rank:=hf
      nonpebbles:=p.nonpebbles
      nonpebbles_subset:=p.z1016 hpa
      nonpebbles_not_pebble:=p.nonpebbles_not_pebble
      isolatedFluid:=p.isolatedFluid+extra0
      otherFluid:=p.otherFluid+extra1
      isolatedFluid_nonneg:=add_nonneg p.isolatedFluid_nonneg he0
      otherFluid_nonneg:=add_nonneg p.otherFluid_nonneg he1
      fluid_eq:=by linarith [p.fluid_eq]
      isolatedValue:=by linarith [p.isolatedValue]
      otherValue:=by linarith [p.otherValue] },rfl⟩
theorem z1614 (p:z148 S fluid v τ) {a b:Id}
  (ha:a∈S) (hb:b∉S) (hpa:IsPebble v a) (hpb:IsPebble v b)
  (hba:v b≤ v a) (extra0 extra1:ℝ) (he0:0≤ extra0) (he1:0≤ extra1) :
  ∃ p':z148 (z251 S a b)
    (fluid+(v a - v b)+extra0+extra1) v τ,
   p'.nonpebbles= p.nonpebbles:=by
 obtain ⟨first,hf⟩:=z126 (z251 S a b) v
  (Finset.mem_insert_self _ _) hpb
 obtain ⟨hd0,hd1⟩:=z1327 p.first_rank hf ha hpa hpb hba
 have hsum:=z1120 S v ha hb
 refine ⟨{ 
      first:=first
      first_rank:=hf
      nonpebbles:=p.nonpebbles
      nonpebbles_subset:=p.z1016 hpa
      nonpebbles_not_pebble:=p.nonpebbles_not_pebble
      isolatedFluid:=p.isolatedFluid+(v p.first - v first)+extra0
      otherFluid:=p.otherFluid+((v a - v b) - (v p.first - v first))+extra1
      isolatedFluid_nonneg:=by linarith [p.isolatedFluid_nonneg]
      otherFluid_nonneg:=by linarith [p.otherFluid_nonneg]
      fluid_eq:=by linarith [p.fluid_eq]
      isolatedValue:=by linarith [p.isolatedValue]
      otherValue:=by linarith [p.otherValue] },rfl⟩
end z148
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id]
variable [DecidableEq C]
theorem z584 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {a b:Id} (δ:ℝ) (hXY:X≠Y)
  (ha:a∈W.solids Y) (hb:b∈W.solids X) :
  (W.exchange v X Y {b} {a} δ).solids Y= z251 (W.solids Y) a b:=by
 rw [z111,W.z204 X Y {b} {a} δ hXY
  (Finset.singleton_subset_iff.mpr hb) (Finset.singleton_subset_iff.mpr ha)]
 simp [z251,Finset.sdiff_singleton_eq_erase]
theorem z998 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) {a b e:Id} (δ:ℝ) (ha:IsPebble v a) (hb:IsPebble v b)
  (he:¬ IsPebble v e) :
  (W.exchange v X Y {b} {a} δ).location e= W.location e:=by
 have hneA:e≠a:=fun h => he (h ▸ ha)
 have hneB:e≠b:=fun h => he (h ▸ hb)
 rw [z655]
 exact W.z235 X Y {b} {a} δ
  (by simpa using! hneB) (by simpa using! hneA)
theorem z148.z738 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {a b:Id} {τ:ℝ} (p:z148 (W.solids Y) (W.fluid Y) v τ)
  (hXY:X≠Y) (ha:a∈W.solids Y) (hb:b∈W.solids X)
  (hpa:IsPebble v a) (hpb:IsPebble v b) (hab:v a≤ v b)
  (extra0 extra1:ℝ) (he0:0≤ extra0) (he1:0≤ extra1) :
  ∃ p':z148 ((W.exchange v X Y {b} {a} (extra0+extra1)).solids Y)
    ((W.exchange v X Y {b} {a} (extra0+extra1)).fluid Y) v τ,
   p'.nonpebbles= p.nonpebbles:=by
 have hbY:b∉W.solids Y:=fun h => Finset.disjoint_left.mp (W.z35 hXY) hb h
 have hsol:=W.z584 v (extra0+extra1) hXY ha hb
 have hfluid:(W.exchange v X Y {b} {a} (extra0+extra1)).fluid Y=
   W.fluid Y+extra0+extra1:=by
  rw [z163,z164 _ _ _ _ _ _ hXY]
  ring
 rw [hsol,hfluid]
 exact p.z1617 ha hbY hpa hpb hab extra0 extra1 he0 he1
theorem z148.z737 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {a b:Id} {τ:ℝ} (p:z148 (W.solids Y) (W.fluid Y) v τ)
  (hXY:X≠Y) (ha:a∈W.solids Y) (hb:b∈W.solids X)
  (hpa:IsPebble v a) (hpb:IsPebble v b) (hba:v b≤ v a)
  (extra0 extra1:ℝ) (he0:0≤ extra0) (he1:0≤ extra1) :
  ∃ p':z148
    ((W.exchange v X Y {b} {a} (v a - v b+extra0+extra1)).solids Y)
    ((W.exchange v X Y {b} {a} (v a - v b+extra0+extra1)).fluid Y) v τ,
   p'.nonpebbles= p.nonpebbles:=by
 have hbY:b∉W.solids Y:=fun h => Finset.disjoint_left.mp (W.z35 hXY) hb h
 have hsol:=W.z584 v (v a - v b+extra0+extra1) hXY ha hb
 have hfluid:(W.exchange v X Y {b} {a} (v a - v b+extra0+extra1)).fluid Y=
   W.fluid Y+(v a - v b)+extra0+extra1:=by
  rw [z163,z164 _ _ _ _ _ _ hXY]
  ring
 rw [hsol,hfluid]
 exact p.z1614 ha hbY hpa hpb hba extra0 extra1 he0 he1
theorem z1354 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {a b:Id} {τ:ℝ} (hp:W.z20 v Y τ)
  (hXY:X≠Y) (ha:a∈W.solids Y) (hb:b∈W.solids X)
  (hpa:IsPebble v a) (hpb:IsPebble v b) (hab:v a≤ v b) :
  (W.exchange v X Y {b} {a} 0).z20 v Y τ:=by
 obtain ⟨p⟩:=hp
 obtain ⟨q,_⟩:=p.canonical ha hpa
 obtain ⟨q',_⟩:=q.z738 W v hXY ha hb hpa hpb hab 0 0 le_rfl le_rfl
 exact ⟨by simpa using! q'.toWhole⟩
theorem z1353 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {a b:Id} {τ:ℝ} (hp:W.z20 v Y τ)
  (hXY:X≠Y) (ha:a∈W.solids Y) (hb:b∈W.solids X)
  (hpa:IsPebble v a) (hpb:IsPebble v b) (hba:v b≤ v a) :
  (W.exchange v X Y {b} {a} (v a - v b)).z20 v Y τ:=by
 obtain ⟨p⟩:=hp
 obtain ⟨q,_⟩:=p.canonical ha hpa
 obtain ⟨q',_⟩:=q.z737 W v hXY ha hb hpa hpb hba 0 0 le_rfl le_rfl
 exact ⟨by simpa using! q'.toWhole⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
def IsIce (v:Id→ ℝ) (e:Id):Prop:=(4/27:ℝ)≤ v e∧v e < 2/9
noncomputable def liveIce (W:z1 Id C) (v:Id→ ℝ):Finset Id:=by
 classical
 exact W.live.filter (IsIce v)
noncomputable def ice (W:z1 Id C) (v:Id→ ℝ) (c:C):Finset Id:=by
 classical
 exact (W.solids c).filter (IsIce v)
def z56 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ e∈W.live,IsPebble v e→ ∃ c,W.location e= some c
def IceSolid (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ e∈W.live,IsIce v e→ ∃ c,W.location e= some c
def z48 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ e∈W.live,v e < (4/27:ℝ)→ W.location e= none
structure RegularCore (W:z1 Id C) (v:Id→ ℝ):Prop where
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 representation:W.z25 v
structure z433 (W:z1 Id C) (v:Id→ ℝ):Prop extends W.RegularCore v where
 water_lt:W.z18 v < 1/9
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 count:∀ c∈W.z0,W.z3 v c < 1→
  W.z2 v c+(W.deficits c).length≤4
 entry_lt:∀ c∈W.z0,∀ a∈W.deficits c,a < (2/27:ℝ)
structure z260 (W:z1 Id C) (v:Id→ ℝ):Prop extends W.RegularCore v where
 water_lt:W.z18 v < 4/27
 z242:∀ c∈W.z0,W.z3 v c < 1→
  W.z2 v c=2∨W.z2 v c=3
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 entries_le:∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length≤2
 value_gt:∀ c∈W.z0,W.z3 v c < 1→ (25/27:ℝ) < W.z3 v c
structure z598 (W:z1 Id C) (v:Id→ ℝ):Prop extends W.RegularCore v where
 clean:W.Clean v
 water_lt:W.z18 v < 2/9
inductive z125 where
 | z87
 | z82
 | z59
def z58 (W:z1 Id C) (v:Id→ ℝ):z125→ Prop
 | .z87 => W.z433 v
 | .z82 => W.z260 v
 | .z59 => W.z598 v
structure z121 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (kind:z125):Prop where
 regular:W.z58 v kind
 pebbles_ge:3*k≤(W.z5 v).card
 largest_lt:z10 W.live.toList v 0 < (1/3:ℝ)
structure PreCritical (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 pebbles_ge:3*k≤(W.z5 v).card
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 ice_nonempty:(W.liveIce v).Nonempty
 z33:W.z56 v
 ice_solid:W.IceSolid v
 ice_unique:∀ c∈W.z0,(W.ice v c).card≤1
 deficient_three:∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=3
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 entries_le:∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length≤2
 value_gt:∀ c∈W.z0,W.z3 v c < 1→ (25/27:ℝ) < W.z3 v c
structure Critical (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  : Prop extends W.PreCritical v k where
 largest_lt:z10 W.live.toList v 0 < (1/3:ℝ)
 ice_three:∀ c∈W.z0,(W.ice v c).Nonempty→ W.z2 v c=3
theorem z345 (W:z1 Id C) (v:Id→ ℝ)
  (c:C) (τ:ℝ) (hp:W.z20 v c τ):2*τ≤ W.z3 v c:=by
 obtain ⟨p⟩:=hp
 have hs:=Finset.sum_sdiff (f:=v) p.z179
 have h0:=p.isolatedValue
 have h1:=p.otherValue
 have hf:=p.fluid_eq
 unfold z3
 linarith
theorem z58.core (W:z1 Id C) (v:Id→ ℝ) {kind:z125}
  (h:W.z58 v kind):W.RegularCore v:=by
 cases kind <;> exact h.toRegularCore
omit [LinearOrder Id] in
theorem RegularCore.z33 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.RegularCore v):W.z56 v:=
 fun e he hp => (h.representation e he).mpr hp
omit [LinearOrder Id] in
theorem z296 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) {c:C} (hc:c∈W.z0)
  (hd:W.z3 v c < 1):(W.deficits c)≠[]:=by
 intro he
 have hs:=(hW.2 c hc).2
 rw [he,List.sum_nil] at hs
 have hh:=(z71 _).mp hs.symm
 linarith
theorem z433.z1133 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (h:W.z433 v) {c:C} (hc:c∈W.z0)
  (hp:W.z2 v c=3) (hd:W.z3 v c < 1) :
  (W.deficits c).length=1∧(25/27:ℝ) < W.z3 v c:=by
 have hn:=W.z296 v hW hc hd
 have hlen:=h.count c hc hd
 have hpos:0 < (W.deficits c).length:=List.length_pos_iff.mpr hn
 have hl:(W.deficits c).length=1:=by omega
 obtain ⟨a,ha⟩:=List.length_eq_one_iff.mp hl
 have he:=h.entry_lt c hc a (by simp [ha])
 have hs:=(hW.2 c hc).2
 rw [ha,List.sum_singleton] at hs
 have hv:z26 (W.z3 v c)=1-W.z3 v c:=
  max_eq_right (by linarith)
 rw [hv] at hs
 exact ⟨hl,by linarith⟩
theorem z433.z104 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (h:W.z433 v) {c:C} (hc:c∈W.z0)
  (hp:4≤ W.z2 v c):1≤ W.z3 v c:=by
 by_contra he
 have hd:=lt_of_not_ge he
 have hn:=List.length_pos_iff.mpr (W.z296 v hW hc hd)
 have hs:=h.count c hc hd
 omega
theorem z260.z104 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.z260 v) {c:C} (hc:c∈W.z0)
  (hp:4≤ W.z2 v c):1≤ W.z3 v c:=by
 by_contra he
 have hs:=h.z242 c hc (lt_of_not_ge he)
 omega
theorem z58.wlc (W:z1 Id C) (v:Id→ ℝ) {kind:z125}
  (h:W.z58 v kind):W.WLC v:=by
 intro c hc
 cases kind with
 | z87 =>
  have hwater:=h.water_lt
  by_cases hd:W.z3 v c < 1
  ·have hp:=W.z345 v c (4/9) (h.protection c hc hd)
   linarith
  ·have hv:=le_of_not_gt hd
   linarith
 | z82 =>
  have hwater:=h.water_lt
  by_cases hd:W.z3 v c < 1
  ·have hp:=h.value_gt c hc hd
   linarith
  ·have hv:=le_of_not_gt hd
   linarith
 | z59 =>
  have hwater:=h.water_lt
  have hv:=h.clean c hc
  linarith
theorem z58.z193 (W:z1 Id C) (v:Id→ ℝ)
  {kind:z125} (h:W.z58 v kind) (c:C) (hc:c∈W.z0) :
  (8/9:ℝ)≤ W.z3 v c:=by
 by_cases hd:W.z3 v c < 1
 ·cases kind with
  | z87 =>
   have hh:=W.z345 v c (4/9) (h.protection c hc hd)
   linarith
  | z82 => have hh:=h.value_gt c hc hd; linarith
  | z59 => have hh:=h.clean c hc; linarith
 ·linarith
def z98.addFluid {S:Finset Id} {f τ:ℝ} {v:Id→ ℝ}
  (p:z98 S f v τ) (d:ℝ) (hd:0≤ d) :
  z98 S (f+d) v τ:=
 { p with
  otherFluid:=p.otherFluid+d
  otherFluid_nonneg:=add_nonneg p.otherFluid_nonneg hd
  fluid_eq:=by linarith [p.fluid_eq]
  otherValue:=by linarith [p.otherValue] }
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z72 (W:z1 Id C) (v:Id→ ℝ) (C₀:C)
  (q t:Id):z1 Id C:=
 match W.location t with
 | none => W
 | some Y => if Y= C₀ then W else W.exchange v C₀ Y {q} {t} 0
noncomputable def gather (W:z1 Id C) (v:Id→ ℝ) (C₀:C) :
  List (Id × Id)→ z1 Id C
 | [] => W
 | p ::ps => (W.gather v C₀ ps).z72 v C₀ p.1 p.2
@[simp] theorem z773 (W:z1 Id C) (v:Id→ ℝ) (C₀:C) (q t:Id) :
  (W.z72 v C₀ q t).live= W.live:=by
 unfold z72
 split
 ·rfl
 ·split <;> rfl
@[simp] theorem z719 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id):(W.z72 v C₀ q t).z0= W.z0:=by
 unfold z72
 split
 ·rfl
 ·split <;> rfl
theorem z1010 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (S:Finset Id) (hS:W.z49 S) :
  (W.z72 v C₀ q t).z49 S:=by
 unfold z72
 split
 ·exact hS
 ·split
  ·exact hS
  ·exact W.z567 v _ _ _ _ _ S hS
theorem z942 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t e:Id) (he:e∈W.solids C₀) (hne:e≠q) :
  e∈(W.z72 v C₀ q t).solids C₀:=by
 obtain ⟨hlive,hloc⟩:=(z8 W C₀ e).mp he
 unfold z72
 split
 ·exact (z8 _ _ _).mpr ⟨hlive,hloc⟩
 ·split
  ·exact (z8 _ _ _).mpr ⟨hlive,hloc⟩
  ·apply (z8 _ _ _).mpr
   refine ⟨hlive,?_⟩
   by_cases het:e= t
   ·subst e
    exact W.z656 _ _ _ _ 0
     (by simpa using! hne) (by simp)
   ·exact (W.z235 _ _ _ _ 0
     (by simpa using! hne) (by simpa using! het)).trans hloc
theorem z1345 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (hq:q∈W.solids C₀) (ht:W.z49 {t}) :
  t∈(W.z72 v C₀ q t).solids C₀:=by
 obtain ⟨hlive,Y,hloc⟩:=ht t (by simp)
 by_cases hYC:Y= C₀
 ·subst Y
  simpa [z72,hloc] using! (z8 W C₀ t).mpr ⟨hlive,hloc⟩
 ·have htq:t≠q:=by
   intro heq
   have hq':=(z8 W C₀ q).mp hq
   subst t
   exact hYC (Option.some.inj (hloc.symm.trans hq'.2))
  simp only [z72,hloc,if_neg hYC]
  apply (z8 _ _ _).mpr
  exact ⟨hlive,W.z656 _ _ _ _ 0
   (by simpa using! htq) (by simp)⟩
theorem z1733 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (hW:W.z6 v) (hC:C₀∈W.z0)
  (hq:q∈W.solids C₀) (ht:W.z49 {t}) :
  (W.z72 v C₀ q t).z6 v:=by
 obtain ⟨hlive,Y,hloc⟩:=ht t (by simp)
 have hY:=hW.1.location_mem t hlive Y hloc
 by_cases hYC:Y= C₀
 ·simpa [z72,hloc,hYC] using! hW
 ·simp only [z72,hloc,if_neg hYC]
  exact W.z239 v C₀ Y {q} {t} 0 hW hC hY (Ne.symm hYC)
   (Finset.singleton_subset_iff.mpr hq)
   (Finset.singleton_subset_iff.mpr ((z8 W Y t).mpr ⟨hlive,hloc⟩))
   (hW.1.z43 C₀ hC) (by simpa using! hW.1.z43 Y hY)
theorem z1054 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (hq:q∈W.solids C₀) (ht:W.z49 {t}) :
  (W.z72 v C₀ q t).registry= W.registry:=by
 obtain ⟨hlive,Y,hloc⟩:=ht t (by simp)
 by_cases hYC:Y= C₀
 ·simp [z72,hloc,hYC]
 ·simp only [z72,hloc,if_neg hYC]
  exact W.z215 v C₀ Y {q} {t} 0
   (Finset.singleton_subset_iff.mpr hq)
   (Finset.singleton_subset_iff.mpr ((z8 W Y t).mpr ⟨hlive,hloc⟩))
theorem z751 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (hq:q∈W.solids C₀) (ht:W.z49 {t})
  (hgain:v t≤ v q) (c:C) (hc:c≠C₀) :
  W.z3 v c≤(W.z72 v C₀ q t).z3 v c:=by
 obtain ⟨hlive,Y,hloc⟩:=ht t (by simp)
 by_cases hYC:Y= C₀
 ·simp [z72,hloc,hYC]
 ·simp only [z72,hloc,if_neg hYC,z254]
  have hSX:=Finset.singleton_subset_iff.mpr hq
  have hSY:=Finset.singleton_subset_iff.mpr ((z8 W Y t).mpr ⟨hlive,hloc⟩)
  by_cases hcY:c= Y
  ·subst c
   rw [W.z262 v C₀ Y {q} {t} 0 (Ne.symm hYC) hSX hSY]
   simp only [Finset.sum_singleton]
   linarith
  ·rw [W.z255 v C₀ Y {q} {t} 0 c hc hcY hSX hSY]
@[simp] theorem z338 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (ps:List (Id × Id)):(W.gather v C₀ ps).live= W.live:=by
 induction ps with
 | nil => rfl
 | cons p ps ih => simpa only [gather,z773] using! ih
@[simp] theorem z718 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (ps:List (Id × Id)):(W.gather v C₀ ps).z0= W.z0:=by
 induction ps with
 | nil => rfl
 | cons p ps ih => simpa only [gather,z719] using! ih
theorem z509 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (ps:List (Id × Id)) (S:Finset Id) (hS:W.z49 S) :
  (W.gather v C₀ ps).z49 S:=by
 induction ps with
 | nil => exact hS
 | cons p ps ih => exact z1010 _ _ _ _ _ _ ih
theorem z496 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (ps:List (Id × Id)) (e:Id) (he:e∈W.solids C₀)
  (hne:∀ p∈ps,e≠p.1):e∈(W.gather v C₀ ps).solids C₀:=by
 induction ps with
 | nil => exact he
 | cons p ps ih =>
  exact z942 _ _ _ _ _ _
   (ih (fun x hx => hne x (List.mem_cons_of_mem _ hx)))
   (hne p (List.mem_cons_self))
theorem z643 (W:z1 Id C) (v:Id→ ℝ) (C₀:C)
  (ps:List (Id × Id)) (hW:W.z6 v) (hC:C₀∈W.z0)
  (hcar:∀ p∈ps,p.1∈W.solids C₀)
  (htarget:∀ p∈ps,W.z49 {p.2})
  (hgain:∀ p∈ps,v p.2≤ v p.1)
  (hpairs:ps.Pairwise (fun p q => p.1≠q.1∧p.1≠q.2)) :
  (W.gather v C₀ ps).z6 v∧
   (W.gather v C₀ ps).registry= W.registry∧
   (∀ p∈ps,p.2∈(W.gather v C₀ ps).solids C₀)∧
   ∀ c,c≠C₀→ W.z3 v c≤(W.gather v C₀ ps).z3 v c:=by
 induction ps with
 | nil => exact ⟨hW,rfl,by simp,fun _ _ => le_rfl⟩
 | cons p ps ih =>
  obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp hpairs
  have hcarTail:=fun q hq => hcar q (List.mem_cons_of_mem _ hq)
  have htargetTail:=fun q hq => htarget q (List.mem_cons_of_mem _ hq)
  have hgainTail:=fun q hq => hgain q (List.mem_cons_of_mem _ hq)
  obtain ⟨hwf,hreg,hdone,hout⟩:=ih hcarTail htargetTail hgainTail htail
  have hc':C₀∈(W.gather v C₀ ps).z0:=by simpa using! hC
  have hpq:=W.z496 v C₀ ps p.1 (hcar p List.mem_cons_self)
   (fun q hq => (hhead q hq).1)
  have hpt:=W.z509 v C₀ ps {p.2} (htarget p List.mem_cons_self)
  refine ⟨z1733 _ _ _ _ _ hwf hc' hpq hpt,
   (z1054 _ _ _ _ _ hpq hpt).trans hreg,?_,?_⟩
  ·intro q hq
   rcases List.mem_cons.mp hq with rfl | hq
   ·exact z1345 _ _ _ _ _ hpq hpt
   ·exact z942 _ _ _ _ _ _ (hdone q hq) (hhead q hq).2.symm
  ·intro c hc
   exact (hout c hc).trans (z751 _ _ _ _ _ hpq hpt
    (hgain p List.mem_cons_self) c hc)
noncomputable def z750 (W:z1 Id C) (C₀:C) (t:Id):ℕ:=
 match W.location t with
 | none => 0
 | some Y => if Y= C₀ then 0 else 1
noncomputable def z362 (W:z1 Id C) (v:Id→ ℝ) (C₀:C) :
  List (Id × Id)→ ℕ
 | [] => 0
 | p ::ps => W.z362 v C₀ ps+(W.gather v C₀ ps).z750 C₀ p.2
omit [DecidableEq Id] in
theorem z1340 (W:z1 Id C) (C₀:C) (t:Id) :
  W.z750 C₀ t≤1:=by
 unfold z750
 split
 ·omega
 ·split <;> omega
theorem z1339 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (ps:List (Id × Id)):W.z362 v C₀ ps≤ ps.length:=by
 induction ps with
 | nil => simp [z362]
 | cons p ps ih =>
  have hcost:=(W.gather v C₀ ps).z1340 C₀ p.2
  simp only [z362,List.length_cons]
  omega
omit [DecidableEq C] in
theorem z140 [LinearOrder Id]
  (W:z1 Id C) (v:Id→ ℝ) (q t:Id)
  (hq:q∈W.live) (ht:t∈W.live)
  (hqt:(z4 v W.live.toList).idxOf q≤
   (z4 v W.live.toList).idxOf t):v t≤ v q:=by
 let ids:=z4 v W.live.toList
 have hqmem:q∈ids:=(z47 v _ q).mpr (Finset.mem_toList.mpr hq)
 have htmem:t∈ids:=(z47 v _ t).mpr (Finset.mem_toList.mpr ht)
 letI:Std.Refl (z86 v):=⟨fun _ => Or.inr ⟨rfl,le_rfl⟩⟩
 have hrel:=(z155 v W.live.toList).rel_get_of_le
  (a:=⟨ids.idxOf q,List.idxOf_lt_length_of_mem hqmem⟩)
  (b:=⟨ids.idxOf t,List.idxOf_lt_length_of_mem htmem⟩) hqt
 simpa only [ids,List.idxOf_get] using! z244 hrel
theorem z752 [LinearOrder Id]
  (W:z1 Id C) (v:Id→ ℝ) (C₀:C) (ps:List (Id × Id))
  (hW:W.z6 v) (hC:C₀∈W.z0)
  (hcar:∀ p∈ps,p.1∈W.solids C₀)
  (htarget:∀ p∈ps,W.z49 {p.2})
  (hdom:∀ p∈ps,(z4 v W.live.toList).idxOf p.1≤
   (z4 v W.live.toList).idxOf p.2)
  (hmono:ps.Pairwise (fun p q =>
   (z4 v W.live.toList).idxOf p.1 < (z4 v W.live.toList).idxOf q.1∧
   (z4 v W.live.toList).idxOf p.2 < (z4 v W.live.toList).idxOf q.2)) :
  (W.gather v C₀ ps).z6 v∧
   (W.gather v C₀ ps).registry= W.registry∧
   (∀ p∈ps,p.2∈(W.gather v C₀ ps).solids C₀)∧
   (∀ c,c≠C₀→ W.z3 v c≤(W.gather v C₀ ps).z3 v c)∧
   W.z362 v C₀ ps≤ ps.length∧
   z4 v (W.gather v C₀ ps).live.toList= z4 v W.live.toList:=by
 have hgain:∀ p∈ps,v p.2≤ v p.1:=by
  intro p hp
  exact W.z140 v p.1 p.2 ((z8 _ _ _).mp (hcar p hp)).1
   (htarget p hp p.2 (by simp)).1 (hdom p hp)
 have hpairs:ps.Pairwise (fun p q => p.1≠q.1∧p.1≠q.2):=by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hm:=List.pairwise_iff_getElem.mp hmono i j hi hj hij
  have hd:=hdom ps[i] (List.getElem_mem hi)
  constructor
  ·intro heq
   rw [heq] at hm
   exact (lt_irrefl _ hm.1)
  ·intro heq
   rw [heq] at hd
   omega
 obtain ⟨hwf,hreg,hdone,hout⟩:=W.z643 v C₀ ps hW hC hcar htarget hgain hpairs
 exact ⟨hwf,hreg,hdone,hout,W.z1339 v C₀ ps,by rw [z338]⟩
theorem z495 {ι:Type*} [LinearOrder Id] {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) (C₀:C) (ps:List (Id × Id))
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hW:W.z7 v w i U):(W.gather v C₀ ps).z7 v w i U:=by
 simpa only [z7,z338] using! hW
end z1
def z75 {Id:Type*} (ids:List Id) (r k:ℕ) (hk:0 < k)
  (hlen:r*k+1≤ ids.length) (q:Fin (r+1)→ Fin (r*k+1)) :
  List (Id × Id):=
 List.ofFn (fun s =>
  (ids[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen),
   ids[r*(k - 1)+s.val]'(lt_of_lt_of_le (z238 hk r s) hlen)))
@[simp] theorem z1439 {Id:Type*} (ids:List Id) (r k:ℕ)
  (hk:0 < k) (hlen:r*k+1≤ ids.length) (q:Fin (r+1)→ Fin (r*k+1)) :
  (z75 ids r k hk hlen q).length= r+1:=by
 simp [z75]
theorem z375 {Id:Type*} [DecidableEq Id]
  (ids:List Id) (k:ℕ) (hk:0 < k) (rule:z31)
  (hlen:rule.level*k+1≤ ids.length)
  (q:Fin (rule.level+1)→ Fin (rule.level*k+1)) :
  ((z75 ids rule.level k hk hlen q).map Prod.snd).toFinset=
   (z22 ids (z12 k rule)).toFinset:=by
 ext e
 simp only [List.mem_toFinset,z75,List.map_ofFn,List.mem_ofFn,
  Function.comp_apply,z249,z346 hk rule,
  List.mem_map,List.mem_range]
 constructor
 ·rintro ⟨s,hs⟩
  refine ⟨rule.level*(k - 1)+s.val,⟨s.val,s.isLt,rfl⟩,?_⟩
  rw [List.getElem?_eq_getElem (lt_of_lt_of_le (z238 hk rule.level s) hlen),hs]
 ·rintro ⟨j,⟨s,hs,rfl⟩,hlookup⟩
  refine ⟨⟨s,hs⟩,?_⟩
  exact Option.some.inj ((List.getElem?_eq_getElem
   (lt_of_lt_of_le (z238 hk rule.level ⟨s,hs⟩) hlen)).symm.trans hlookup)
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z374 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (r k:ℕ) (hk:0 < k) (hW:W.z6 v) (hX:X∈W.z0)
  (hlen:r*k+1≤(z4 v W.live.toList).length)
  (q:Fin (r+1)→ Fin (r*k+1)) (hmono:StrictMono q)
  (hcar:∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)
   ∈ W.solids X)
  (hbound:∀ s,(q s).val≤ r*(k - 1)+s.val)
  (hsolid:∀ j:Fin (r*k+1),W.z49
   {(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)}) :
  let ps:=z75 (z4 v W.live.toList) r k hk hlen q
  (W.gather v X ps).z6 v∧(W.gather v X ps).registry= W.registry∧
   (∀ p∈ps,p.2∈(W.gather v X ps).solids X)∧
   (∀ c,c≠X→ W.z3 v c≤(W.gather v X ps).z3 v c)∧
   W.z362 v X ps≤ r+1∧
   z4 v (W.gather v X ps).live.toList= z4 v W.live.toList:=by
 have hn:=z38 v W.live.nodup_toList
 have hres:=W.z752 v X
  (z75 (z4 v W.live.toList) r k hk hlen q) hW hX
 simp only [z1439] at hres
 apply hres
 ·intro p hp
  obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact hcar s
 ·intro p hp
  obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact hsolid ⟨r*(k - 1)+s.val,z238 hk r s⟩
 ·intro p hp
  obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  simpa only [hn.idxOf_getElem] using! hbound s
 ·apply List.pairwise_ofFn.mpr
  intro s t hst
  simp only [hn.idxOf_getElem]
  exact ⟨hmono hst,Nat.add_lt_add_left hst _⟩
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
def z129 (W V:z1 Id C) (X:C):Prop:=
 W.z0= V.z0∧W.live= V.live∧W.location= V.location∧
  W.fluid= V.fluid∧∀ c,c≠X→ W.deficits c= V.deficits c
omit [DecidableEq Id] [DecidableEq C] in
theorem z129.refl (W:z1 Id C) (X:C) :
  W.z129 W X:=⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
omit [DecidableEq Id] [DecidableEq C] in
theorem z129.trans {W U V:z1 Id C} {X:C}
  (hWU:W.z129 U X) (hUV:U.z129 V X) :
  W.z129 V X:=by
 obtain ⟨hc,hl,ho,hf,hd⟩:=hWU
 obtain ⟨hc',hl',ho',hf',hd'⟩:=hUV
 exact ⟨hc.trans hc',hl.trans hl',ho.trans ho',hf.trans hf',
  fun c hc => (hd c hc).trans (hd' c hc)⟩
omit [DecidableEq Id] in
theorem z129.solids {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (c:C):W.solids c= V.solids c:=by
 simp only [z1.solids,h.2.1,h.2.2.1]
omit [DecidableEq Id] in
theorem z129.z3 {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (v:Id→ ℝ) (c:C) :
  W.z3 v c= V.z3 v c:=by
 rw [z1.z3,z1.z3,h.solids c,h.2.2.2.1]
omit [DecidableEq Id] [DecidableEq C] in
theorem z129.z784 {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (v:Id→ ℝ) :
  W.z28 v↔ V.z28 v:=by
 obtain ⟨hc,hl,ho,hf,_⟩:=h
 constructor <;> intro hw
 ·exact ⟨by simpa only [hl] using! hw.value_nonneg,
   by simpa only [hc,hl,ho] using! hw.location_mem,
   by simpa only [hc,hf] using! hw.z43,
   by simpa only [registry,hc,hl,ho,hf] using! hw.fluid_sum_eq⟩
 ·exact ⟨by simpa only [hl] using! hw.value_nonneg,
   by simpa only [hc,hl,ho] using! hw.location_mem,
   by simpa only [hc,hf] using! hw.z43,
   by simpa only [registry,hc,hl,ho,hf] using! hw.fluid_sum_eq⟩
theorem z129.exchange {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (v:Id→ ℝ) (Y:C)
  (SX SY:Finset Id) (δ:ℝ) :
  (W.exchange v X Y SX SY δ).z129 (V.exchange v X Y SX SY δ) X:=by
 obtain ⟨hc,hl,ho,hf,hd⟩:=h
 refine ⟨hc,hl,?_,?_,?_⟩
 ·simp only [z1.exchange,z136,z53,ho]
 ·simp only [z1.exchange,z136,z53,hf]
 ·intro c hcX
  simp only [z1.exchange,z136,z53,
   hd c hcX,z1.z3,z1.solids,hl,ho,hf] <;> rfl
theorem z129.z72 {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (v:Id→ ℝ) (q t:Id) :
  (W.z72 v X q t).z129 (V.z72 v X q t) X:=by
 unfold z1.z72
 rw [← h.2.2.1]
 split
 ·exact h
 ·split
  ·exact h
  ·exact h.exchange v _ _ _ _
noncomputable def z363 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (q t:Id):z1 Id C:=
 { W.z72 v X q t with
  deficits:=Function.update (W.z72 v X q t).deficits X (W.deficits X) }
theorem z1341 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (q t:Id) :
  (W.z72 v X q t).z129 (W.z363 v X q t) X:=by
 refine ⟨rfl,rfl,rfl,rfl,?_⟩
 intro c hc
 simp [z363,Function.update_of_ne hc] <;> rfl
noncomputable def z81 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  List (Id × Id)→ z1 Id C
 | [] => W
 | p ::ps => (W.z81 v X ps).z363 v X p.1 p.2
theorem z312 (W:z1 Id C) (v:Id→ ℝ) (X:C)
  (ps:List (Id × Id)):(W.gather v X ps).z129 (W.z81 v X ps) X:=by
 induction ps with
 | nil => exact z129.refl W X
 | cons p ps ih =>
  exact (ih.z72 v p.1 p.2).trans (z1341 _ _ _ _ _)
theorem z129.z11 {W V:z1 Id C} {X:C}
  (h:W.z129 V X) (v:Id→ ℝ)
  (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  (W.z11 v X S route γ).z129
   (V.z11 v X S route γ) X:=by
 obtain ⟨hc,hl,ho,hf,hd⟩:=h
 refine ⟨by simp [hc],
  by simp [hl],?_,?_,?_⟩
 ·simp only [z1.z11,z136,z115,ho]
 ·simp only [z1.z11,z136,z115,hf]
 ·intro c hcX
  simp only [z1.z11,z136,z115,
   hd c hcX,z1.z3,z1.solids,hl,ho,hf] <;> rfl
theorem z553 (W:z1 Id C) (v:Id→ ℝ) (X:C)
  (ps:List (Id × Id)) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  let checked:=(W.gather v X ps).z11 v X S route γ
  let source:=(W.z81 v X ps).z11 v X S route γ
  checked.z0= source.z0∧checked.live= source.live∧
   checked.location= source.location∧checked.fluid= source.fluid∧
   ∀ c∈checked.z0,checked.deficits c= source.deficits c:=by
 have h:=(W.z312 v X ps).z11 v S route γ
 exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
  fun c hc => h.2.2.2.2 c (Finset.mem_erase.mp hc).1⟩
theorem z554
  (W:z1 Id C) (v:Id→ ℝ) (X:C)
  (ps:List (Id × Id)) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) :
  ((W.gather v X ps).z11 v X S route γ).z6 v↔
   ((W.z81 v X ps).z11 v X S route γ).z6 v:=by
 have h:=(W.z312 v X ps).z11 v S route γ
 constructor
 ·intro hw
  refine ⟨(h.z784 v).mp hw.1,?_⟩
  intro c hc
  have hc':c∈((W.gather v X ps).z11 v X S route γ).z0:=by
   rw [h.1]; exact hc
  have hcX:c≠X:=(Finset.mem_erase.mp hc').1
  rw [← h.2.2.2.2 c hcX,← h.z3 v c]
  exact hw.2 c hc'
 ·intro hw
  refine ⟨(h.z784 v).mpr hw.1,?_⟩
  intro c hc
  have hc':c∈((W.z81 v X ps).z11 v X S route γ).z0:=by
   rw [← h.1]; exact hc
  have hcX:c≠X:=(Finset.mem_erase.mp hc).1
  rw [h.2.2.2.2 c hcX,h.z3 v c]
  exact hw.2 c hc'
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z843
  (W:z1 Id C) (v:Id→ ℝ) (X:C) {k:ℕ}
  (hk:2≤ k) (hcard:W.z0.card= k) (rule:z31)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k rule)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hvalid:W.z7 v w i U) (hX:X∈W.z0)
  (hlen:rule.level*k+1≤(z4 v W.live.toList).length)
  (q:Fin (rule.level+1)→ Fin (rule.level*k+1)) (hmono:StrictMono q)
  (hcar:∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)
   ∈ W.solids X)
  (hbound:∀ s,(q s).val≤ rule.level*(k - 1)+s.val)
  (hsolid:∀ j:Fin (rule.level*k+1),W.z49
   {(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)}) :
  let ps:=z75 (z4 v W.live.toList) rule.level k
   (by omega) hlen q
  let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
  let gathered:=W.z81 v X ps
  ∃ (route:Id→ C) (γ:C→ ℝ),
   let next:=gathered.z11 v X S route γ
   (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
   (∑ c∈W.z0.erase X,γ c)= gathered.fluid X∧
   next.z6 v∧next.z7 v w i nextU∧
   next.live= W.live \ S∧next.z0= W.z0.erase X∧
   next.z0.card+1= k∧next.registry= W.registry∧
   (∑ c∈next.z0,next.fluid c)=∑ c∈W.z0,W.fluid c∧
   (∀ c∈next.z0,W.z3 v c≤ next.z3 v c∧
    z141 (next.deficits c) (next.z3 v c))∧
   (∀ e∈gathered.solids X \ S,next.location e= some (route e))∧
   (∀ c∈next.z0,
    next.solids c=(gathered.solids c \ S) ∪
     ((gathered.solids X \ S).filter (fun e => route e= c))∧
    Disjoint (gathered.solids c \ S)
     ((gathered.solids X \ S).filter (fun e => route e= c)))∧
   (next.z5 v).card=(W.z5 v).card - (S.filter (IsPebble v)).card∧
   (k≤(W.z5 v).card→ k - 1≤(next.z5 v).card):=by
 classical
 let ps:=z75 (z4 v W.live.toList) rule.level k
  (by omega) hlen q
 let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
 let checkedGather:=W.gather v X ps
 let sourceGather:=W.z81 v X ps
 change ∃ (route:Id→ C) (γ:C→ ℝ),_
 obtain ⟨hGW,hGR,htargets,hgain,_,_⟩:=
  W.z374 v X rule.level k (by omega) hW hX hlen q hmono hcar hbound hsolid
 change checkedGather.z6 v at hGW
 change checkedGather.registry= W.registry at hGR
 have hGX:X∈checkedGather.z0:=by simpa [checkedGather] using! hX
 have hGcard:2≤ checkedGather.z0.card:=by simpa [checkedGather,hcard] using! hk
 have hGS:S⊆checkedGather.solids X:=by
  intro e he
  have ht:e∈(ps.map Prod.snd).toFinset:=by
   simpa only [ps,z375] using! he
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
  exact htargets p hp
 have hSlive:S⊆W.live:=by
  intro e he
  simpa using! z373 _ _ (List.mem_toFinset.mp he)
 have hGvalid:checkedGather.z7 v w i U:=W.z495 v X ps w i U hvalid
 have cert:z83 (z17 U)
   (z4 v checkedGather.live.toList)
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈S)):=by
  simpa only [checkedGather,z338,hranks,S] using!
   z418 U (z4 v W.live.toList) k (by omega) rule
    (z38 v W.live.nodup_toList) hlen
 obtain ⟨route,γ,hroute,hγ,hsum⟩:=
  checkedGather.z234 v X hGW.1 hGX hGcard
 let checked:=checkedGather.z11 v X S route γ
 let source:=sourceGather.z11 v X S route γ
 have hCW:checked.z6 v:=
  checkedGather.z214 v X S route γ hGW hGX hGS
   (fun e _ => hroute e) (fun c _ => hγ c) hsum
 have hCV:checked.z7 v w i nextU:=
  checkedGather.z117 v X S route γ step i ho hn hGvalid cert
 have hag:=(W.z312 v X ps).z11 v S route γ
 change checked.z129 source X at hag
 have hSG:=W.z312 v X ps
 change checkedGather.z129 sourceGather X at hSG
 have hSW:source.z6 v:=
  (W.z554 v X ps S route γ).mp hCW
 have hSV:source.z7 v w i nextU:=by
  simpa only [z7,hag.2.1] using! hCV
 have hLive:source.live= W.live \ S:=by
  rw [← hag.2.1]
  simp [checked,checkedGather]
 have hContainers:source.z0= W.z0.erase X:=by
  rw [← hag.1]
  simp [checked,checkedGather]
 have hRegistry:source.registry= W.registry:=by
  rw [registry,← hag.2.1,← hag.2.2.1]
  exact (checkedGather.z119 v X S route γ
   (checkedGather.z190 S X hGS)).trans hGR
 refine ⟨route,γ,?_,hγ,?_,hSW,hSV,hLive,hContainers,?_,hRegistry,?_,?_,?_,?_,?_,?_⟩
 ·simpa [checkedGather] using! hroute
 ·simpa only [checkedGather,z718,hSG.2.2.2.1] using! hsum
 ·rw [hContainers,Finset.card_erase_add_one hX,hcard]
 ·rw [hSW.1.fluid_sum_eq,hRegistry,← hW.1.fluid_sum_eq]
 ·intro c hc
  have hc':c∈checkedGather.z0.erase X:=by
   have hcW:c∈W.z0.erase X:=by rwa [hContainers] at hc
   simpa [checkedGather] using! hcW
  refine ⟨?_,hSW.2 c hc⟩
  rw [← hag.z3 v c]
  exact (hgain c (Finset.mem_erase.mp hc').1).trans
   (checkedGather.z280 v X S route γ c hGW.1 hGS hc' (hγ c))
 ·intro e he
  exact sourceGather.z999 X S route γ
   ((sourceGather.z8 X e).mp (Finset.mem_sdiff.mp he).1).2
 ·intro c hc
  exact ⟨sourceGather.z186 X S route γ hc,
   sourceGather.z925 X S route hc⟩
 ·exact W.z506 source v S hSlive hLive
 ·intro hP
  exact W.z1579 source v (by omega) rule
   (by simpa using! hlen) hP hLive
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [LinearOrder Id] [DecidableEq C] in
theorem z1051 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hpebbles:3*k≤(W.z5 v).card)
  (hk:0 < k) (rule:z31)
  (hR3:rule=.r3→ 3*k < (W.z5 v).card) :
  rule.level*k+1≤(W.z5 v).card:=by
 have hp:=hpebbles
 cases rule with
 | r0 => simp only [z31.level]; omega
 | r1 => simp only [z31.level]; omega
 | r2 => simp only [z31.level]; omega
 | r3 =>
  have hs:=hR3 rfl
  simp only [z31.level]
  omega
omit [DecidableEq C] in
theorem z1050 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hpebbles:3*k≤(W.z5 v).card) (hsolid:W.z56 v)
  (hk:0 < k) (rule:z31)
  (hR3:rule=.r3→ 3*k < (W.z5 v).card) :
  ∃ hlen:rule.level*k+1≤(z4 v W.live.toList).length,
   ∀ j:Fin (rule.level*k+1),
    let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)
    IsPebble v e∧W.z49 {e}:=by
 classical
 have hp:=W.z1051 v hpebbles hk rule hR3
 have hcard:(W.z5 v).card≤ W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hlen:rule.level*k+1≤(z4 v W.live.toList).length:=by
  simpa only [z85,Finset.length_toList] using! hp.trans hcard
 refine ⟨hlen,?_⟩
 intro j
 let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)
 have hel:e∈W.live:=Finset.mem_toList.mp ((z47 v _ e).mp
  (List.getElem_mem (lt_of_lt_of_le j.isLt hlen)))
 have hpe:IsPebble v e:=(W.z64 v e hel).mpr (by
  rw [(z38 v W.live.nodup_toList).idxOf_getElem]
  exact j.isLt.trans_le hp)
 obtain ⟨c,hc⟩:=hsolid e hel hpe
 refine ⟨hpe,?_⟩
 intro q hq
 have heq:q= e:=Finset.mem_singleton.mp hq
 subst q
 exact ⟨hel,c,hc⟩
theorem z1048 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hpebbles:3*k≤(W.z5 v).card) (hsolid:W.z56 v)
  (hk:0 < k) (hcard:W.z0.card= k) (hW:W.z28 v)
  (rule:z31) (hR3:rule=.r3→ 3*k < (W.z5 v).card) :
  ∃ hlen:rule.level*k+1≤(z4 v W.live.toList).length,
   (∀ j:Fin (rule.level*k+1),
    let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)
    IsPebble v e∧W.z49 {e})∧
   ∃ X∈W.z0,∃ q:Fin (rule.level+1)→ Fin (rule.level*k+1),
    StrictMono q∧
    (∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.solids X)∧
    (∀ s,(q s).val≤ rule.level*(k-1)+s.val)∧
    (∀ s,((Finset.univ.filter (fun j:Fin (rule.level*k+1) =>
     (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids X)).sort)[s.val]?= some (q s)):=by
 classical
 obtain ⟨hlen,hp⟩:=W.z1050 v hpebbles hsolid hk rule hR3
 have ho:∀ j:Fin (rule.level*k+1),∃ c∈W.z0,
   (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids c:=by
  intro j
  let e:=(z4 v W.live.toList)[j.val]' (lt_of_lt_of_le j.isLt hlen)
  obtain ⟨hel,c,hc⟩:=(hp j).2 e (Finset.mem_singleton_self e)
  exact ⟨c,hW.location_mem _ hel c hc,(z8 W c _).mpr ⟨hel,hc⟩⟩
 obtain ⟨X,hX,q,hm,hcar,hbound,_,hfirst⟩:=W.z815
  (z4 v W.live.toList) rule.level k hk hcard hlen
  (z38 v W.live.nodup_toList) ho
 exact ⟨hlen,hp,X,hX,q,hm,hcar,hbound,hfirst⟩
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def water (W:z1 Id C) (v:Id→ ℝ) (c:C):ℝ:=by
 classical
 exact W.fluid c+∑ e∈(W.solids c).filter (fun e => ¬ IsPebble v e),v e
def z176 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∃ c∈W.z0,W.z3 v c < 1
def z355 (W:z1 Id C) (v:Id→ ℝ) (q:Id):Prop:=
 q∈W.z5 v∧∀ e∈W.z5 v,v q≤ v e
structure z57 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 all_solid:W.z49 W.live
 actual:W.z171 v
 reservoir:∀ c∈W.z0,W.z3 v c < 1→
  ((W.deficits c).length:ℝ)*(2/9+W.z18 v) < W.water v c
 capacity:∀ c∈W.z0,W.z3 v c < 1→
  W.z2 v c+(W.deficits c).length≤4
 pebbles_ge:W.z176 v→ k≤(W.z5 v).card
 minimum:W.z176 v→ ∃ q,W.z355 v q∧
  ∀ c∈W.z0,∀ δ∈W.deficits c,δ < v q - (2/9+W.z18 v)
 entry_absolute:∀ c∈W.z0,∀ δ∈W.deficits c,δ < 1/6 - W.z18 v
end z1
namespace z1
variable {ι:Type*} {m:ℕ} [Fintype ι] [DecidableEq ι]
noncomputable def z665 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (g:Fin m):ι:=
 Classical.choose (hP.mem_biUnion g (Finset.mem_univ g))
noncomputable def z266 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P):z1 (Fin m) ι where
 z0:=Finset.univ
 live:=Finset.univ
 location g:=some (z665 P hP g)
 fluid _:=0
 deficits _:=[]
omit [DecidableEq ι] in
theorem z1026 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (g:Fin m):g∈P (z665 P hP g):=
 Classical.choose_spec (hP.mem_biUnion g (Finset.mem_univ g))
theorem z1504 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (g:Fin m) (c:ι) :
  z665 P hP g= c↔ g∈P c:=by
 constructor
 ·intro h
  simpa [h] using! z1026 P hP g
 ·intro hg
  by_contra hne
  exact Finset.disjoint_left.mp (hP.disjoint _ _ hne) (z1026 P hP g) hg
@[simp] theorem z1628 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (c:ι) :
  (z266 P hP).solids c= P c:=by
 ext g
 simp [z8,z266,z1504]
omit [DecidableEq ι] in
@[simp] theorem z1880 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) :
  (z266 P hP).registry=∅:=by
 simp [registry,z266]
@[simp] theorem z1218 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (v:Fin m→ ℝ) (c:ι) :
  (z266 P hP).z3 v c=∑ g∈P c,v g:=by
 rw [z3,z1628]
 exact zero_add _
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z95 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id):z1 Id C:=
 { W.z106 S (fun _ => X) with
  fluid:=fun c => W.fluid c - if c= X then ∑ e∈S,v e else 0 }
@[simp] theorem z1764 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id):(W.z95 v X S).z0= W.z0:=rfl
@[simp] theorem z1780 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id):(W.z95 v X S).deficits= W.deficits:=rfl
theorem z339 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hS:S⊆W.registry) :
  (W.z95 v X S).live= W.live:=by
 exact W.z565 S (fun _ => X)
  (fun e he => ((W.z54 e).mp (hS he)).1)
@[simp] theorem z521 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) :
  (W.z95 v X S).registry= W.registry \ S:=
 W.z678 S (fun _ => X)
omit [DecidableEq Id] in
theorem z397 (W:z1 Id C) (c:C) :
  Disjoint (W.solids c) W.registry:=by
 apply Finset.disjoint_left.mpr
 intro e he hs
 have h1:=((W.z8 c e).mp he).2
 have h2:=((W.z54 e).mp hs).2
 rw [h2] at h1
 contradiction
theorem z422 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hS:S⊆W.registry) (c:C) :
  (W.z95 v X S).solids c= W.solids c ∪ if c= X then S else ∅:=by
 ext e
 by_cases he:e∈S
 ·have hl:=((W.z54 e).mp (hS he)).1
  have hn:=((W.z54 e).mp (hS he)).2
  by_cases hc:c= X <;> simp [z95,z106,z8,he,hl,hn,hc]
  exact Ne.symm hc
 ·by_cases hc:c= X <;> simp [z95,z106,z8,he,hc]
theorem z717 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hS:S⊆W.registry) (c:C) :
  (W.z95 v X S).z3 v c= W.z3 v c:=by
 unfold z3
 rw [W.z422 v X S hS c]
 have hd:Disjoint (W.solids c) S:=(W.z397 c).mono_right hS
 by_cases hc:c= X
 ·subst c
  simp only [ite_true,Finset.sum_union hd]
  simp only [z95,ite_true]
  ring
 ·simp [hc,z95]
theorem z532 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (hW:W.z6 v) (hX:X∈W.z0)
  (hS:S⊆W.registry) (hfund:(∑ e∈S,v e)≤ W.fluid X) :
  (W.z95 v X S).z6 v:=by
 have hlive:=W.z339 v X S hS
 refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
 ·simpa only [hlive] using! hW.1.value_nonneg
 ·intro e he c hc
  rw [hlive] at he
  by_cases hs:e∈S
  ·have heq:c= X:=by
    simpa [z95,z106,hs] using! hc.symm
   simpa [heq] using! hX
  ·exact hW.1.location_mem e he c (by simpa [z95,z106,hs] using! hc)
 ·intro c hc
  change 0≤ W.fluid c - if c= X then ∑ e∈S,v e else 0
  by_cases he:c= X
  ·subst c; simpa using! sub_nonneg.mpr hfund
  ·simpa [he] using! hW.1.z43 c hc
 ·rw [W.z521 v X S]
  change (∑ c∈W.z0,(W.fluid c - if c= X then ∑ e∈S,v e else 0))=_
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq' W.z0 X,if_pos hX,
   hW.1.fluid_sum_eq]
  have hs:=Finset.sum_sdiff (f:=v) hS
  linarith
 ·intro c hc
  rw [W.z717 v X S hS c]
  exact hW.2 c hc
omit [DecidableEq Id] in
theorem z543 (W:z1 Id C) (v:Id→ ℝ)
  {Y:C} (hY:3≤ W.z2 v Y) :
  ∃ q∈W.pebbles v Y,∀ e∈W.pebbles v Y,v q≤ v e:=by
 classical
 apply Finset.exists_min_image
 exact Finset.card_pos.mp (by change 0 < W.z2 v Y; omega)
noncomputable def z152 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id):z1 Id C:=
 W.exchange v Z Y ∅ {q} (min (v q) (1 / 3:ℝ))
@[simp] theorem z1829 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id):(W.z152 v Z Y q).live= W.live:=rfl
@[simp] theorem z1760 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id):(W.z152 v Z Y q).z0= W.z0:=rfl
theorem z668 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hrep:W.z25 v)
  (hq:q∈W.pebbles v Y) :
  (W.z152 v Z Y q).z25 v:=by
 intro e he
 by_cases heq:e= q
 ·subst e
  have hp:=(z16 W v Y q).mp hq |>.2
  simp [z152,exchange,z53,hp]
 ·simpa [z152,exchange,z53,heq] using! hrep e he
theorem z1082 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  (W.z152 v Z Y q).solids Z= insert q (W.solids Z):=by
 rw [z152,z111,
  W.z203 Z Y ∅ {q} _ hZY (Finset.empty_subset _)
   (Finset.singleton_subset_iff.mpr hq)]
 simp
theorem z817 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  (W.z152 v Z Y q).solids Y=(W.solids Y).erase q:=by
 rw [z152,z111,
  W.z204 Z Y ∅ {q} _ hZY (Finset.empty_subset _)
   (Finset.singleton_subset_iff.mpr hq)]
 simp [Finset.sdiff_singleton_eq_erase]
theorem z1033 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hZY:Z≠Y) (hq:q∈W.pebbles v Y) :
  (W.z152 v Z Y q).z2 v Z= W.z2 v Z+1∧
   (W.z152 v Z Y q).z2 v Y+1= W.z2 v Y∧
   (∀ c,c≠Z→ c≠Y→
    (W.z152 v Z Y q).z2 v c= W.z2 v c):=by
 classical
 obtain ⟨hqs,hqp⟩:=(z16 W v Y q).mp hq
 have hqZ:q∉W.solids Z:=fun h => Finset.disjoint_left.mp (W.z35 hZY) h hqs
 refine ⟨?_,?_,?_⟩
 ·simp [z2,pebbles,W.z1082 v Z Y q hZY hqs,
   Finset.filter_insert,hqp,hqZ]
 ·simpa [z2,pebbles,W.z817 v Z Y q hZY hqs,
   Finset.filter_erase] using! Finset.card_erase_add_one hq
 ·intro c hcZ hcY
  unfold z2 pebbles z152
  rw [z111,W.z153 Z Y ∅ {q} _ c hcZ hcY
   (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hqs)]
omit [DecidableEq Id] [DecidableEq C] in
theorem z110 [LinearOrder Id] (W:z1 Id C) (v:Id→ ℝ)
  {e:Id} (he:e∈W.live):v e≤ z10 W.live.toList v 0:=by
 have hem:e∈z4 v W.live.toList:=by simpa using! he
 have hp:=z155 v W.live.toList
 cases hsort:z4 v W.live.toList with
 | nil => simp [hsort] at hem
 | cons a rest =>
  rw [hsort] at hem hp
  have hle:v e≤ v a:=by
   rcases List.mem_cons.mp hem with rfl | her
   ·exact le_rfl
   ·exact z244 ((List.pairwise_cons.mp hp).1 e her)
  simpa [z10,hsort,z29] using! hle
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {Id:Type*} [DecidableEq Id]
noncomputable def z275 (ids:List Id) (v:Id→ ℝ) (amount:ℝ) :
  List Id × (Id→ ℝ):=
 match ids with
 | [] => ([],v)
 | e ::es =>
  if amount=0 then (e ::es,v)
  else if amount < v e then (e ::es,Function.update v e (v e - amount))
  else z275 es v (amount - v e)
theorem z893 (ids:List Id) (v:Id→ ℝ) (amount:ℝ) :
  (z275 ids v amount).1.Sublist ids:=by
 induction ids generalizing amount with
 | nil => exact List.Sublist.refl _
 | cons e es ih =>
  simp only [z275]
  split_ifs
  ·exact List.Sublist.refl _
  ·exact List.Sublist.refl _
  ·exact (ih _).trans (List.sublist_cons_self _ _)
theorem z1216 (ids:List Id) (v:Id→ ℝ) (amount:ℝ)
  (hids:ids.Nodup):(z275 ids v amount).1.Nodup:=
 hids.sublist (z893 ids v amount)
theorem z1215 (ids:List Id) (v:Id→ ℝ) (amount:ℝ)
  (hids:ids.Nodup) (hn:∀ e∈ids,0≤ v e)
  (ha:0≤ amount) (hfund:amount≤(ids.map v).sum) :
  let result:=z275 ids v amount
  (∀ e∈result.1,0≤ result.2 e)∧
  (result.1.map result.2).sum=(ids.map v).sum - amount∧
  (∀ e,result.2 e≤ v e)∧
  (∀ e,e∉ids→ result.2 e= v e)∧
  (∃ changed:Option Id,∀ e∈result.1,
   some e≠changed→ result.2 e= v e)∧
  (∀ e∈result.1,result.2 e≠v e→ 0 < result.2 e):=by
 induction ids generalizing amount with
 | nil =>
  have hz:amount=0:=by simpa using! le_antisymm hfund ha
  subst amount
  exact ⟨by simp [z275],by simp [z275],fun _ => le_rfl,
   fun _ _ => rfl,⟨none,by simp [z275]⟩,by simp [z275]⟩
 | cons e es ih =>
  obtain ⟨heNot,hes⟩:=List.nodup_cons.mp hids
  have htail:∀ x∈es,0≤ v x:=fun x hx => hn x (List.mem_cons_of_mem e hx)
  by_cases hz:amount=0
  ·subst amount
   simp only [z275,sub_zero]
   exact ⟨hn,rfl,fun _ => le_rfl,fun _ _ => rfl,
    ⟨none,fun _ _ _ => rfl⟩,fun _ _ h => False.elim (h rfl)⟩
  ·by_cases hp:amount < v e
   ·simp only [z275,if_neg hz,if_pos hp]
    have hrest:es.map (Function.update v e (v e - amount))= es.map v:=by
     apply List.map_congr_left
     intro x hx
     exact Function.update_of_ne (by intro heq; exact heNot (heq ▸ hx)) _ _
    refine ⟨?_,?_,?_,?_,⟨some e,?_⟩,?_⟩
    ·intro x hx
     by_cases hxe:x= e
     ·subst x; simp only [Function.update_self]; exact (sub_pos.mpr hp).le
     ·rw [Function.update_of_ne hxe]; exact hn x hx
    ·simp only [List.map_cons,List.sum_cons,Function.update_self,hrest]
     ring
    ·intro x
     by_cases hxe:x= e
     ·subst x; simp only [Function.update_self]; linarith
     ·rw [Function.update_of_ne hxe]
    ·intro x hx
     exact Function.update_of_ne (by intro hxe; exact hx (by simp [hxe])) _ _
    ·intro x _ hxe
     exact Function.update_of_ne (by intro h; exact hxe (congrArg some h)) _ _
    ·intro x _ hx
     by_cases hxe:x= e
     ·subst x; simpa only [Function.update_self] using! sub_pos.mpr hp
     ·exact False.elim (hx (Function.update_of_ne hxe _ _))
   ·simp only [z275,if_neg hz,if_neg hp]
    have hfund':amount - v e≤(es.map v).sum:=by
     simp only [List.map_cons,List.sum_cons] at hfund
     linarith
    obtain ⟨hn',hsum,hle,hout,hpartial,hpos⟩:=
     ih (amount - v e) hes htail (by linarith) hfund'
    refine ⟨hn',?_,hle,?_,hpartial,hpos⟩
    ·rw [hsum]
     simp only [List.map_cons,List.sum_cons]
     ring
    ·intro x hx
     exact hout x (fun h => hx (List.mem_cons_of_mem e h))
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z122 (W:z1 Id C) (v:Id→ ℝ) (X:C):=
 z275 W.registry.toList v (W.fluid X)
noncomputable def z162 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  z1 Id C:=
 { W with
  z0:=W.z0.erase X
  live:=(W.live \ (W.registry ∪ W.solids X)) ∪ (W.z122 v X).1.toFinset
  fluid:=fun c => if c= X then 0 else W.fluid c }
omit [DecidableEq C] in
theorem z734 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  (W.z122 v X).1.toFinset⊆W.registry:=by
 intro e he
 have hh:=(z893 W.registry.toList v (W.fluid X)).subset
  (List.mem_toFinset.mp he)
 simpa using! hh
theorem z452 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  (W.z162 v X).live⊆W.live:=by
 intro e he
 rcases Finset.mem_union.mp he with he | he
 ·exact (Finset.mem_sdiff.mp he).1
 ·exact ((W.z54 e).mp (W.z734 v X he)).1
@[simp] theorem z421 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  (W.z162 v X).registry=(W.z122 v X).1.toFinset:=by
 ext e
 constructor
 ·intro he
  obtain ⟨hl,hn⟩:=(z54 _ e).mp he
  rcases Finset.mem_union.mp hl with hl | hl
  ·exact False.elim ((Finset.mem_sdiff.mp hl).2
    (Finset.mem_union_left _ ((W.z54 e).mpr ⟨(Finset.mem_sdiff.mp hl).1,hn⟩)))
  ·exact hl
 ·intro he
  apply (z54 _ e).mpr
  exact ⟨Finset.mem_union_right _ he,
   ((W.z54 e).mp (W.z734 v X he)).2⟩
theorem z1083 (W:z1 Id C) (v:Id→ ℝ) (X c:C)
  (hc:c≠X):(W.z162 v X).solids c= W.solids c:=by
 ext e
 constructor
 ·intro he
  obtain ⟨hl,ho⟩:=(z8 _ c e).mp he
  exact (W.z8 c e).mpr ⟨W.z452 v X hl,ho⟩
 ·intro he
  obtain ⟨hl,ho⟩:=(W.z8 c e).mp he
  apply (z8 _ c e).mpr
  refine ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl,?_⟩),ho⟩
  intro hbad
  rcases Finset.mem_union.mp hbad with hr | hx
  ·have hn:=((W.z54 e).mp hr).2
   rw [hn] at ho
   contradiction
  ·exact hc (Option.some.inj (ho.symm.trans ((W.z8 X e).mp hx).2))
theorem z451 (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  (W.z162 v X).live=
   W.live \ (W.solids X ∪ (W.registry \ (W.z122 v X).1.toFinset)):=by
 have hs:=W.z734 v X
 have hd:=W.z397 X
 ext e
 have hh:e∈(W.z122 v X).1.toFinset→ e∈W.live:=
  fun he => ((W.z54 e).mp (hs he)).1
 have hx:e∈(W.z122 v X).1.toFinset→ e∉W.solids X:=
  fun he hx => Finset.disjoint_left.mp hd hx (hs he)
 simp only [z162,Finset.mem_union,Finset.mem_sdiff]
 tauto
omit [DecidableEq C] in
theorem z927 (W:z1 Id C) (v:Id→ ℝ) (X:C)
  (hW:W.z28 v) (hX:X∈W.z0) :
  W.fluid X≤(W.registry.toList.map v).sum:=by
 rw [← List.sum_toFinset v W.registry.nodup_toList,Finset.toList_toFinset,← hW.fluid_sum_eq]
 exact Finset.single_le_sum hW.z43 hX
theorem z549 (W:z1 Id C) (v:Id→ ℝ) (X:C)
  (hW:W.z6 v) (hX:X∈W.z0) :
  let out:=W.z162 v X
  let v':=(W.z122 v X).2
  out.z6 v'∧
  (∀ c∈out.z0,out.solids c= W.solids c∧
   out.fluid c= W.fluid c∧out.z3 v' c= W.z3 v c∧
   out.deficits c= W.deficits c)∧
  (∀ e,e∉W.registry→ v' e= v e)∧(∀ e,v' e≤ v e)∧
  (∃ changed:Option Id,∀ e∈out.registry,some e≠changed→ v' e= v e)∧
  (∀ e∈out.registry,v' e≠v e→ 0 < v' e):=by
 classical
 obtain ⟨hn,hsum,hle,hout,hone,hpos⟩:=z1215 W.registry.toList v
  (W.fluid X) W.registry.nodup_toList
  (fun e he => hW.1.value_nonneg e ((W.z54 e).mp (by simpa using! he)).1)
  (hW.1.z43 X hX) (W.z927 v X hW.1 hX)
 have hfixed:∀ e,e∉W.registry→ (W.z122 v X).2 e= v e:=by
  intro e he
  exact hout e (by simpa using! he)
 have hsolidfixed:∀ c,∀ e∈W.solids c,(W.z122 v X).2 e= v e:=by
  intro c e he
  exact hfixed e (fun hr => Finset.disjoint_left.mp (W.z397 c) he hr)
 have hcv:∀ c,c≠X→ (W.z162 v X).z3 (W.z122 v X).2 c=
   W.z3 v c:=by
  intro c hc
  unfold z3
  rw [W.z1083 v X c hc]
  have hf:(W.z162 v X).fluid c= W.fluid c:=by simp [z162,hc]
  rw [hf]
  congr 1
  exact Finset.sum_congr rfl (hsolidfixed c)
 refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,?_,hfixed,hle,?_,?_⟩
 ·intro e he
  by_cases hr:e∈W.registry
  ·have heR:e∈(W.z122 v X).1:=by
    have hres:e∈(W.z162 v X).registry:=
     (z54 _ e).mpr ⟨he,((W.z54 e).mp hr).2⟩
    simpa only [z421,List.mem_toFinset] using! hres
   exact hn e heR
  ·rw [hfixed e hr]
   exact hW.1.value_nonneg e (W.z452 v X he)
 ·intro e he c ho
  have hl:=W.z452 v X he
  have hc:c≠X:=by
   intro heq
   subst c
   rw [W.z451 v X] at he
   exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ ((W.z8 X e).mpr ⟨hl,ho⟩))
  exact Finset.mem_erase.mpr ⟨hc,hW.1.location_mem e hl c ho⟩
 ·intro c hc
  have hh:=Finset.mem_erase.mp hc
  simpa [z162,hh.1] using! hW.1.z43 c hh.2
 ·rw [W.z421 v X]
  have hnids:=z1216 W.registry.toList v (W.fluid X) W.registry.nodup_toList
  rw [← List.sum_toFinset _ hnids] at hsum
  rw [← List.sum_toFinset v W.registry.nodup_toList,Finset.toList_toFinset] at hsum
  change (∑ c∈W.z0.erase X,(if c= X then 0 else W.fluid c))=_
  have hf:(∑ c∈W.z0.erase X,(if c= X then 0 else W.fluid c))=
    ∑ c∈W.z0.erase X,W.fluid c:=by
   apply Finset.sum_congr rfl
   intro c hc
   rw [if_neg (Finset.mem_erase.mp hc).1]
  rw [hf]
  have htotal:=Finset.sum_erase_add W.z0 W.fluid hX
  rw [hW.1.fluid_sum_eq] at htotal
  change (∑ e∈(W.z122 v X).1.toFinset,(W.z122 v X).2 e)=
   (∑ e∈W.registry,v e) - W.fluid X at hsum
  linarith
 ·intro c hc
  rw [hcv c (Finset.mem_erase.mp hc).1]
  exact hW.2 c (Finset.mem_erase.mp hc).2
 ·intro c hc
  have hn:=(Finset.mem_erase.mp hc).1
  exact ⟨W.z1083 v X c hn,by simp [z162,hn],hcv c hn,rfl⟩
 ·obtain ⟨changed,hh⟩:=hone
  exact ⟨changed,fun e he => hh e (by simpa only [z421,List.mem_toFinset] using! he)⟩
 ·intro e he
  exact hpos e (by simpa only [z421,List.mem_toFinset] using! he)
end z1
namespace z1
variable {Id:Type*} {k:ℕ}
def z461 (o:Option (Fin (k+1))):Option (Fin k):=
 o.bind fun c => if h:c=0 then none else some (c.pred h)
theorem z1070 (o:Option (Fin (k+1))) (c:Fin k) :
  z461 o= some c↔ o= some c.succ:=by
 cases o with
 | none => simp [z461]
 | some d =>
  by_cases hd:d=0
  ·subst d
   simp [z461,Ne.symm (Fin.succ_ne_zero c)]
  ·simp only [z461,Option.bind_some,dif_neg hd,Option.some.injEq]
   constructor
   ·intro he
    simpa using! congrArg Fin.succ he
   ·intro he
    subst d
    exact Fin.pred_succ c
def z301 (W:z1 Id (Fin (k+1))):z1 Id (Fin k):=
 { 
  z0:=Finset.univ
  live:=W.live
  location:=fun e => z461 (W.location e)
  fluid:=fun c => W.fluid c.succ
  deficits:=fun c => W.deficits c.succ }
@[simp] theorem z1630 (W:z1 Id (Fin (k+1))) (c:Fin k) :
  W.z301.solids c= W.solids c.succ:=by
 ext e
 simp only [z8,z301,z1070]
@[simp] theorem z897 (W:z1 Id (Fin (k+1)))
  (v:Id→ ℝ) (c:Fin k) :
  W.z301.z3 v c= W.z3 v c.succ:=by
 simp [z3,z301,solids,z1070]
theorem z1057 (W:z1 Id (Fin (k+1))) (v:Id→ ℝ)
  (hW:W.z28 v) (hc:W.z0= Finset.univ.erase 0) :
  W.z301.registry= W.registry:=by
 ext e
 simp only [z54,z301]
 constructor
 ·rintro ⟨hl,ho⟩
  refine ⟨hl,?_⟩
  cases he:W.location e with
  | none => rfl
  | some c =>
   have hn:c≠0:=(Finset.mem_erase.mp (hc ▸ hW.location_mem e hl c he)).1
   simp [he,z461,hn] at ho
 ·rintro ⟨hl,ho⟩
  exact ⟨hl,by simp [ho,z461]⟩
theorem z1735 (W:z1 Id (Fin (k+1))) (v:Id→ ℝ)
  (hW:W.z6 v) (hc:W.z0= Finset.univ.erase 0) :
  W.z301.z6 v:=by
 have hs:∀ c:Fin k,c.succ∈W.z0:=by
  intro c
  simp [hc]
 refine ⟨⟨hW.1.value_nonneg,?_,?_,?_⟩,?_⟩
 ·intros
  exact Finset.mem_univ _
 ·intro c _
  exact hW.1.z43 c.succ (hs c)
 ·rw [W.z1057 v hW.1 hc,← hW.1.fluid_sum_eq,hc]
  change (∑ c:Fin k,W.fluid c.succ)=∑ c∈Finset.univ.erase 0,W.fluid c
  have he:=Finset.sum_erase_add Finset.univ W.fluid (Finset.mem_univ 0)
  rw [Fin.sum_univ_succ] at he
  linarith
 ·intro c _
  rw [z897]
  exact hW.2 c.succ (hs c)
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z926 (W:z1 Id C) (v:Id→ ℝ) (X:C)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hX:X∈W.z0)
  (hv:W.z7 v w i U)
  (cert:z83 (z17 U) (z4 v W.live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈W.solids X))) :
  (W.z162 v X).z7 (W.z122 v X).2 w i nextU:=by
 let T:=W.solids X ∪ (W.registry \ (W.z122 v X).1.toFinset)
 let cert':z83 (z17 U) (z4 v W.live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈T)):=
  { 
   matchIdentity:=cert.matchIdentity
   maps:=by
    intro g hg hd
    obtain ⟨he,hr⟩:=cert.maps g hg hd
    exact ⟨he,by simpa only [decide_eq_true_eq] using!
     (Finset.mem_union_left _ (of_decide_eq_true hr):cert.matchIdentity g∈T)⟩
   injective:=cert.injective
   rank_le:=cert.rank_le }
 have hphysical:=W.z549 v X hW hX
 intro r
 have hdec:=z270 (W.z162 v X).live.toList v
  (W.z122 v X).2
  (fun e he => hW.1.value_nonneg e (W.z452 v X (by simpa using! he)))
  (fun e _ => hphysical.2.2.2.1 e) r
 apply hdec.trans
 rw [W.z451 v X]
 exact step.z997 i W.live T v ho hn hv cert' r
end z1
namespace z1
variable {Id:Type*} [LinearOrder Id] {k:ℕ}
noncomputable def z324 (W:z1 Id (Fin (k+1)))
  (v:Id→ ℝ) (S:Finset Id):z1 Id (Fin k):=
 ((W.z95 v 0 S).z162 v 0).z301
noncomputable def z482 (W:z1 Id (Fin (k+1)))
  (v:Id→ ℝ) (S:Finset Id):Id→ ℝ:=
 ((W.z95 v 0 S).z122 v 0).2
theorem z709 (W:z1 Id (Fin (k+1)))
  (v:Id→ ℝ) (S:Finset Id) (hW:W.z6 v) (hC:W.z70 v)
  (hS:S⊆W.registry) (hf:(∑ e∈S,v e)≤ W.fluid 0) :
  let Q:=W.z324 v S
  let v':=W.z482 v S
  let M:=W.z95 v 0 S
  Q.z6 v'∧Q.z0.card= k∧
   Q.live= W.live \ (W.solids 0 ∪ S ∪ (M.registry \ (M.z122 v 0).1.toFinset))∧
   Q.registry=(M.z122 v 0).1.toFinset∧
   (∀ c:Fin k,Q.solids c= W.solids c.succ∧Q.fluid c= W.fluid c.succ∧
    Q.z3 v' c= W.z3 v c.succ∧Q.deficits c= W.deficits c.succ)∧
   (∀ e,v' e≤ v e)∧(∀ e,e∉W.registry→ v' e= v e)∧
   (∃ changed:Option Id,∀ e∈Q.registry,some e≠changed→ v' e= v e)∧
   (∀ e∈Q.registry,v' e≠v e→ 0 < v' e):=by
 let M:=W.z95 v 0 S
 let D:=M.z162 v 0
 have hx:(0:Fin (k+1))∈W.z0:=by simp [hC.1]
 have hM:M.z6 v:=W.z532 v 0 S hW hx hS hf
 have hxM:(0:Fin (k+1))∈M.z0:=hx
 have hd:=M.z549 v 0 hM hxM
 have hdc:D.z0= Finset.univ.erase 0:=by change W.z0.erase 0=_; rw [hC.1]
 have hreg:(W.z324 v S).registry=(M.z122 v 0).1.toFinset:=by
  change D.z301.registry=_
  rw [D.z1057 _ hd.1.1 hdc,z421]
 refine ⟨D.z1735 _ hd.1 hdc,by simp [z324,z301],
  ?_,hreg,?_,hd.2.2.2.1,?_,?_,?_⟩
 ·change D.live=_
  rw [M.z451,W.z339 v 0 S hS,
   W.z422 v 0 S hS 0]
  simp [M,Finset.union_assoc]
 ·intro c
  have hc:c.succ∈D.z0:=by simp [hdc]
  obtain ⟨hs,hf',hv,hl⟩:=hd.2.1 c.succ hc
  refine ⟨?_,?_,?_,hl⟩
  ·change D.z301.solids c=_
   rw [z1630,hs,W.z422 v 0 S hS c.succ]
   simp
  ·change D.fluid c.succ=_
   rw [hf']
   simp [M,z95]
  ·change D.z301.z3 (M.z122 v 0).2 c=_
   rw [z897,hv,W.z717 v 0 S hS c.succ]
 ·intro e he
  apply hd.2.2.1 e
  intro heM
  exact he (Finset.mem_sdiff.mp ((W.z521 v 0 S) ▸ heM)).1
 ·simpa only [hreg,z421] using! hd.2.2.2.2.1
 ·simpa only [hreg,z421] using! hd.2.2.2.2.2
theorem z1172 (W:z1 Id (Fin (k+1)))
  (v:Id→ ℝ) (S:Finset Id) (hW:W.z6 v) (hC:W.z70 v)
  (hS:S⊆W.registry) (hf:(∑ e∈S,v e)≤ W.fluid 0) :
  (W.z324 v S).z18 (W.z482 v S)≤ W.z18 v:=by
 have ha:=W.z709 v S hW hC hS hf
 apply W.z146 (W.z324 v S) v (W.z482 v S)
 ·rw [ha.2.2.1]
  exact Finset.sdiff_subset
 ·intro e _
  exact ha.2.2.2.2.2.1 e
 ·intro e _ hp
  apply ha.2.2.2.2.2.2.1 e
  exact fun hr => hC.z1055 W v hr hp
theorem z1171 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id (Fin (k+1))) (v:Id→ ℝ) (S:Finset Id)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)} {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hC:W.z70 v)
  (hS:S⊆W.registry) (hf:(∑ e∈S,v e)≤ W.fluid 0)
  (hv:W.z7 v w i U)
  (cert:z83 (z17 U) (z4 v W.live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈W.solids 0 ∪ S))) :
  (W.z324 v S).z7 (W.z482 v S) w i nextU:=by
 let M:=W.z95 v 0 S
 have hx:(0:Fin (k+1))∈W.z0:=by simp [hC.1]
 have hM:=W.z532 v 0 S hW hx hS hf
 have hl:M.live= W.live:=W.z339 v 0 S hS
 have hvM:M.z7 v w i U:=by simpa only [z7,hl] using! hv
 have hcert:z83 (z17 U) (z4 v M.live.toList)
   (fun g => decide (g∈z27 U step.ranks))
   (fun e => decide (e∈M.solids 0)):=by
  simpa only [M,W.z339 v 0 S hS,W.z422 v 0 S hS 0,ite_true] using! cert
 exact M.z926 v 0 step i ho hn hM hx hvM hcert
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {Id:Type*} [LinearOrder Id]
theorem z966 (oldValue newValue:Id→ ℝ)
  {a b:Id} (hab:z86 oldValue a b)
  (ha:newValue a= oldValue a) (hb:newValue b≤ oldValue b) :
  z86 newValue a b:=by
 rcases hab with h | ⟨heq,hkey⟩
 ·exact Or.inl (by linarith)
 ·rcases lt_or_eq_of_le hb with hlt | he
  ·exact Or.inl (by linarith)
  ·exact Or.inr ⟨by linarith,hkey⟩
theorem z968 (front tail kept rest:List Id)
  (oldValue newValue:Id→ ℝ)
  (hordered:(front++tail).Pairwise (z86 oldValue))
  (hkept:kept.Sublist front) (hrest:rest.Sublist tail)
  (hfixed:∀ e∈kept,newValue e= oldValue e)
  (hdecrease:∀ e∈rest,newValue e≤ oldValue e) :
  z4 newValue (kept++rest)= kept++z4 newValue rest:=by
 obtain ⟨hp,_,hcross⟩:=List.pairwise_append.mp hordered
 have hkp:kept.Pairwise (z86 newValue):=by
  apply (hp.sublist hkept).imp_of_mem
  intro a b ha hb hab
  exact z966 oldValue newValue hab
   (hfixed a ha) (hfixed b hb).le
 have hsorted:(kept++z4 newValue rest).Pairwise (z86 newValue):=by
  apply List.pairwise_append.mpr
  refine ⟨hkp,z155 newValue rest,?_⟩
  intro a ha b hb
  have hb':b∈rest:=(z47 newValue rest b).mp hb
  exact z966 oldValue newValue
   (hcross a (hkept.subset ha) b (hrest.subset hb')) (hfixed a ha) (hdecrease b hb')
 calc
  z4 newValue (kept++rest)=
    z4 newValue (kept++z4 newValue rest):=
   z562 newValue ((z213 newValue rest).symm.append_left kept)
  _=_:=z967 newValue hsorted
end MM
namespace MM
variable [G₀:z1154]
def z305 (k j:ℕ):Bool:=decide (j=0∨j= k∨j=2*k)
theorem z1173 (k n:ℕ) (hk:0 < k) :
  (List.range n).countP (z305 k)=
   (if 0 < n then 1 else 0)+(if k < n then 1 else 0)+(if 2*k < n then 1 else 0):=by
 have hper:((List.range n).filter (z305 k)).Perm
   ([0,k,2*k].filter (fun j => decide (j < n))):=by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_range.filter _))
   ((show ([0,k,2*k]:List ℕ).Nodup by simp; omega).filter _)).mpr
  intro j
  simp [z305,and_comm]
 rw [List.countP_eq_length_filter,hper.length_eq]
 simp only [List.filter_cons,List.filter_nil]
 split_ifs <;> simp_all
theorem z1174 (k n:ℕ) (hk:0 < k) :
  z133 (z305 k) n=
   n - ((if 0 < n then 1 else 0)+(if k < n then 1 else 0)+(if 2*k < n then 1 else 0)):=by
 have h:=List.length_eq_countP_add_countP (z305 k) (l:=List.range n)
 rw [List.length_range,z1173 k n hk] at h
 unfold z133
 omega
end MM
namespace MM
variable [G₀:z1154]
variable {Id:Type*} [DecidableEq Id]
def z212 (ids:List Id) (k:ℕ):List Id:=
 z77 ids (fun e => z305 k (ids.idxOf e))
theorem z1280 (ids:List Id) (k:ℕ) (hk:0 < k)
  (hids:ids.Nodup) {e:Id} (he:e∈ids)
  (hkeep:z305 k (ids.idxOf e)= false) :
  (z212 ids k).idxOf e=
   ids.idxOf e - ((if 0 < ids.idxOf e then 1 else 0)+
    (if k < ids.idxOf e then 1 else 0)+(if 2*k < ids.idxOf e then 1 else 0)):=by
 rw [z212,z743 ids _ e he hkeep]
 rw [← z1174 k (ids.idxOf e) hk]
 unfold z133
 simp only [List.countP_eq_length_filter]
 congr 1
 apply List.filter_congr
 intro j hj
 have hlt:j < ids.length:=(List.mem_range.mp hj).trans (List.idxOf_lt_length_of_mem he)
 simp [z198,List.getElem?_eq_getElem hlt,hids.idxOf_getElem j hlt]
theorem z1279 (ids:List Id) {k:ℕ} (hk:2≤ k)
  (hids:ids.Nodup) (hlen:3*k≤ ids.length)
  (b:Fin 3) (r:Fin (k - 1)) :
  let e:=ids[b.val*k+(r.val+1)]'(by
   have hb:=b.isLt
   have hr:=r.isLt
   have hm:=Nat.mul_le_mul_right k (show b.val≤2 by omega)
   omega)
  e∈z212 ids k∧
   (z212 ids k).idxOf e= b.val*(k - 1)+r.val:=by
 dsimp only
 have hj:b.val*k+(r.val+1) < ids.length:=by
  have hb:=b.isLt
  have hr:=r.isLt
  have hm:b.val*k≤2*k:=Nat.mul_le_mul_right k (by omega)
  omega
 have hi:=hids.idxOf_getElem (b.val*k+(r.val+1)) hj
 have hm:ids[b.val*k+(r.val+1)]∈ids:=List.getElem_mem hj
 have hkeep:z305 k (ids.idxOf ids[b.val*k+(r.val+1)])= false:=by
  rw [hi]
  have hb:=b.isLt
  have hr:=r.isLt
  rcases (show b.val=0∨b.val=1∨b.val=2 by omega) with hb | hb | hb <;>
   simp only [z305,hb,zero_mul,one_mul,zero_add] <;> simp_all <;> omega
 refine ⟨List.mem_filter.mpr ⟨hm,by simp [hkeep]⟩,?_⟩
 rw [z1280 ids k (by omega) hids hm hkeep,hi]
 have hb:=b.isLt
 have hr:=r.isLt
 rcases (show b.val=0∨b.val=1∨b.val=2 by omega) with hb | hb | hb <;>
  simp only [hb,zero_mul,one_mul,zero_add] <;> split_ifs <;> omega
end MM
namespace MM
variable [G₀:z1154]
variable {Id:Type*} [LinearOrder Id]
private theorem z616 (ids:List Id) (k:ℕ) (hk:0 < k)
  (hn:ids.Nodup) (e:Id) :
  e∈z212 (ids.take (3*k)) k↔
   e∈ids.take (3*k)∧e∉z1.z94 ids k ⟨0,hk⟩:=by
 simp only [z212,z77,List.mem_filter]
 constructor
 ·rintro ⟨he,hh⟩
  have hh:¬ ((ids.take (3*k)).idxOf e=0∨
    (ids.take (3*k)).idxOf e= k∨(ids.take (3*k)).idxOf e=2*k):=by
   simpa [z305] using! hh
  rw [(ids.take_prefix (3*k)).idxOf_eq_of_mem he] at hh
  refine ⟨he,fun hs => hh ?_⟩
  simpa using! ((z1.z365 ids hn k _ e).mp hs).2
 ·rintro ⟨he,hh⟩
  refine ⟨he,?_⟩
  have hnot:¬ ((ids.take (3*k)).idxOf e=0∨
    (ids.take (3*k)).idxOf e= k∨(ids.take (3*k)).idxOf e=2*k):=by
   rw [(ids.take_prefix (3*k)).idxOf_eq_of_mem he]
   intro hr
   exact hh ((z1.z365 ids hn k _ e).mpr
    ⟨List.mem_of_mem_take he,by simpa using! hr⟩)
  simpa [z305] using! hnot
theorem z1184 (ids:List Id) (oldValue newValue:Id→ ℝ)
  (out:Finset Id) (k:ℕ) (hk:0 < k) (hn:ids.Nodup)
  (hordered:ids.Pairwise (z86 oldValue))
  (hsub:∀ e∈out,e∈ids)
  (hfront:∀ e∈ids.take (3*k),
   e∈out↔ e∉z1.z94 ids k ⟨0,hk⟩)
  (hfixed:∀ e∈ids.take (3*k),e∈out→ newValue e= oldValue e)
  (hdecrease:∀ e∈out,newValue e≤ oldValue e) :
  z4 newValue out.toList=
   z212 (ids.take (3*k)) k++
    z4 newValue ((ids.drop (3*k)).filter (fun e => decide (e∈out))):=by
 classical
 let kept:=z212 (ids.take (3*k)) k
 let rest:=(ids.drop (3*k)).filter (fun e => decide (e∈out))
 have heq:(ids.take (3*k)).filter (fun e => decide (e∈out))= kept:=by
  unfold kept z212 z77
  apply List.filter_congr
  intro e he
  apply Bool.eq_iff_iff.mpr
  have hh:=z616 ids k hk hn e
  simp only [z212,z77,List.mem_filter,he,true_and] at hh
  simpa only [decide_eq_true_eq] using! (hfront e he).trans hh.symm
 have hfilter:ids.filter (fun e => decide (e∈out))= kept++rest:=by
  conv_lhs => rw [← List.take_append_drop (3*k) ids,List.filter_append]
  exact congrArg (fun l => l++rest) heq
 have hperm:out.toList.Perm (kept++rest):=by
  rw [← hfilter]
  apply (List.perm_ext_iff_of_nodup out.nodup_toList (hn.filter _)).mpr
  intro e
  simp only [Finset.mem_toList,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => ⟨hsub e h,h⟩,fun h => h.2⟩
 rw [z562 newValue hperm]
 apply z968 (ids.take (3*k)) (ids.drop (3*k)) kept rest
  oldValue newValue
 ·simpa only [List.take_append_drop] using! hordered
 ·exact List.filter_sublist
 ·exact List.filter_sublist
 ·intro e he
  obtain ⟨hef,hen⟩:=(z616 ids k hk hn e).mp he
  exact hfixed e hef ((hfront e hef).mpr hen)
 ·intro e he
  exact hdecrease e (by simpa only [decide_eq_true_eq] using! (List.mem_filter.mp he).2)
theorem z711 (ids rest:List Id) (k:ℕ)
  (hn:ids.Nodup) (hlen:3*(k+1)≤ ids.length) (b:Fin 3) (r:Fin k) :
  (z212 (ids.take (3*(k+1))) (k+1)++rest)[b.val*k+r.val]?=
   ids[b.val*(k+1)+(r.val+1)]?:=by
 let front:=ids.take (3*(k+1))
 have hfl:front.length=3*(k+1):=by simp [front,Nat.min_eq_left hlen]
 have hbound:b.val*(k+1)+(r.val+1) < front.length:=by
  have hb:=b.isLt
  have hr:=r.isLt
  have hm:=Nat.mul_le_mul_right (k+1) (show b.val≤2 by omega)
  omega
 have hh:=z1279 front (show 2≤ k+1 by have hr:=r.isLt; omega)
  hn.take (by omega) b (⟨r.val,by simpa only [Nat.add_sub_cancel] using! r.isLt⟩:Fin ((k+1)-1))
 dsimp only at hh
 have he:front[b.val*(k+1)+(r.val+1)]∈z212 front (k+1):=hh.1
 have hi:(z212 front (k+1)).idxOf front[b.val*(k+1)+(r.val+1)]=
   b.val*k+r.val:=by simpa only [Nat.add_sub_cancel] using! hh.2
 have hi':=List.idxOf_lt_length_of_mem he
 rw [hi] at hi'
 rw [List.getElem?_append_left hi',← hi,List.getElem?_idxOf he]
 have hfull:b.val*(k+1)+(r.val+1) < ids.length:=by omega
 simp only [front,List.getElem_take,List.getElem?_eq_getElem hfull]
theorem z1186 (ids rest:List Id) (k:ℕ)
  (hn:ids.Nodup) (hlen:3*(k+1)≤ ids.length) (r:Fin k) :
  z1.z94
   (z212 (ids.take (3*(k+1))) (k+1)++rest) k r=
   z1.z94 ids (k+1) r.succ:=by
 have h0:=z711 ids rest k hn hlen (0:Fin 3) r
 have h1:=z711 ids rest k hn hlen (1:Fin 3) r
 have h2:=z711 ids rest k hn hlen (2:Fin 3) r
 simp only [Fin.val_zero,Fin.val_one,zero_mul,one_mul,zero_add] at h0 h1 h2
 change (z212 (ids.take (3*(k+1))) (k+1)++rest)[2*k+r.val]?=
  ids[2*(k+1)+(r.val+1)]? at h2
 ext e
 simp only [z1.z510,Fin.val_succ,h0,h1,h2]
theorem z1189 (ids:List Id) (k:ℕ)
  (hn:ids.Nodup) (hlen:3*(k+1)≤ ids.length) :
  (z212 (ids.take (3*(k+1))) (k+1)).toFinset.card=3*k:=by
 classical
 let front:=(ids.take (3*(k+1))).toFinset
 let head:=z1.z94 ids (k+1) 0
 have hs:head⊆front:=by
  intro e he
  obtain ⟨hm,hr⟩:=(z1.z365 ids hn (k+1) 0 e).mp he
  apply List.mem_toFinset.mpr
  apply (List.mem_take_iff_idxOf_lt hm).mpr
  simp only [Fin.val_zero,add_zero] at hr
  rcases hr with hr | hr | hr <;> omega
 have heq:(z212 (ids.take (3*(k+1))) (k+1)).toFinset= front \ head:=by
  ext e
  have hz:(⟨0,by omega⟩:Fin (k+1))=0:=by ext; simp
  simp only [List.mem_toFinset,z616 ids (k+1) (by omega) hn,hz,
   Finset.mem_sdiff,front,List.mem_toFinset,head]
 rw [heq,Finset.card_sdiff_of_subset hs]
 have hf:front.card=3*(k+1):=by
  change (ids.take (3*(k+1))).toFinset.card=_
  rw [List.toFinset_card_of_nodup hn.take]
  simp [Nat.min_eq_left hlen]
 have hh:head.card=3:=z1.z1188 ids hn (k+1) hlen 0
 rw [hf,hh]
 omega
namespace z1
theorem z70.z1009 {k:ℕ}
  (W:z1 Id (Fin (k+1))) (v:Id→ ℝ) (hcan:W.z70 v)
  (S:Finset Id) (hS:S⊆W.registry) :
  let M:=W.z95 v 0 S
  let Q:=M.z162 v 0
  ∀ e∈(z4 v W.live.toList).take (3*(k+1)),
   e∈Q.live↔ e∉W.solids 0:=by
 classical
 dsimp only
 let M:=W.z95 v 0 S
 have hl:M.live= W.live:=W.z339 v 0 S hS
 have hs:M.solids 0= W.solids 0 ∪ S:=by
  simpa only [ite_true] using! W.z422 v 0 S hS 0
 intro e he
 have he':e∈((z4 v W.live.toList).take (3*(k+1))).toFinset:=List.mem_toFinset.mpr he
 rw [← z483 _ (z38 v W.live.nodup_toList)] at he'
 obtain ⟨r,_,her⟩:=Finset.mem_biUnion.mp he'
 rw [← hcan.2.2.2.2 r] at her
 have hel:=((W.z8 r e).mp her).1
 have hn:e∉W.registry:=fun hh => Finset.disjoint_left.mp (W.z397 r) her hh
 have hnS:e∉S:=fun hh => hn (hS hh)
 have hnM:e∉M.registry:=by
  rw [z521]
  exact fun hh => hn (Finset.mem_sdiff.mp hh).1
 rw [M.z451 v 0,hl,hs]
 simp [hel,hnS,hnM]
theorem z70.z1484 {k:ℕ}
  (W:z1 Id (Fin (k+1))) (v:Id→ ℝ) (hcan:W.z70 v)
  (hW:W.z6 v) (S:Finset Id) (hS:S⊆W.registry)
  (hfund:(∑ e∈S,v e)≤ W.fluid 0) :
  let M:=W.z95 v 0 S
  let Q:=M.z162 v 0
  let v':=(M.z122 v 0).2
  z4 v' Q.live.toList=
   z212 ((z4 v W.live.toList).take (3*(k+1))) (k+1)++
    z4 v' (((z4 v W.live.toList).drop (3*(k+1))).filter
     (fun e => decide (e∈Q.live))):=by
 classical
 dsimp only
 let M:=W.z95 v 0 S
 have h0:(0:Fin (k+1))∈W.z0:=by rw [hcan.1]; simp
 have hM:=W.z532 v 0 S hW h0 hS hfund
 have hc:=M.z549 v 0 hM h0
 have hl:=W.z339 v 0 S hS
 apply z1184 (z4 v W.live.toList) v (M.z122 v 0).2
  (M.z162 v 0).live (k+1) (by omega) (z38 v W.live.nodup_toList)
  (z155 v W.live.toList)
 ·intro e he
  have he':=M.z452 v 0 he
  rw [hl] at he'
  simpa using! he'
 ·intro e he
  have hz:(⟨0,by omega⟩:Fin (k+1))=0:=by ext; simp
  rw [hz,← hcan.2.2.2.2 0]
  exact hcan.z1009 W v S hS e he
 ·intro e he _
  have he':e∈((z4 v W.live.toList).take (3*(k+1))).toFinset:=List.mem_toFinset.mpr he
  rw [← z483 _ (z38 v W.live.nodup_toList)] at he'
  obtain ⟨r,_,her⟩:=Finset.mem_biUnion.mp he'
  rw [← hcan.2.2.2.2 r] at her
  apply hc.2.2.1 e
  rw [z521]
  intro hr
  exact Finset.disjoint_left.mp (W.z397 r) her (Finset.mem_sdiff.mp hr).1
 ·exact fun e _ => hc.2.2.2.1 e
theorem z70.z1483 {k:ℕ}
  (W:z1 Id (Fin (k+1))) (v:Id→ ℝ) (hcan:W.z70 v)
  (hW:W.z6 v) (S:Finset Id) (hS:S⊆W.registry)
  (hfund:(∑ e∈S,v e)≤ W.fluid 0) (r:Fin k) :
  let M:=W.z95 v 0 S
  z94 (z4 (M.z122 v 0).2 (M.z162 v 0).live.toList) k r=
   W.solids r.succ:=by
 dsimp only
 rw [hcan.z1484 W v hW S hS hfund,
  z1186 _ _ k (z38 v W.live.nodup_toList)
   (by simpa using! hcan.2.1),← hcan.2.2.2.2 r.succ]
theorem z70.z1482 {k:ℕ}
  (W:z1 Id (Fin (k+1))) (v:Id→ ℝ) (hcan:W.z70 v)
  (hW:W.z6 v) (S:Finset Id) (hS:S⊆W.registry)
  (hfund:(∑ e∈S,v e)≤ W.fluid 0) :
  let M:=W.z95 v 0 S
  let Q:=M.z162 v 0
  let v':=(M.z122 v 0).2
  3*k≤ Q.live.card∧(Q.z5 v').card≤3*k:=by
 classical
 dsimp only
 let M:=W.z95 v 0 S
 let Q:=M.z162 v 0
 let ids:=z4 v W.live.toList
 let kept:=(z212 (ids.take (3*(k+1))) (k+1)).toFinset
 have hn:=z38 v W.live.nodup_toList
 have hlen:3*(k+1)≤ ids.length:=by simpa [ids] using! hcan.2.1
 have hcard:kept.card=3*k:=z1189 ids k hn hlen
 have hfront:=hcan.z1009 W v S hS
 have hz:(⟨0,by omega⟩:Fin (k+1))=0:=by ext; simp
 have hmem:∀ e,e∈kept↔ e∈ids.take (3*(k+1))∧e∈Q.live:=by
  intro e
  simp only [kept,List.mem_toFinset,z616 ids (k+1) (by omega) hn,hz]
  rw [← hcan.2.2.2.2 0]
  exact ⟨fun h => ⟨h.1,(hfront e h.1).mpr h.2⟩,
   fun h => ⟨h.1,(hfront e h.1).mp h.2⟩⟩
 have hkQ:kept⊆Q.live:=fun e he => ((hmem e).mp he).2
 have h0:(0:Fin (k+1))∈W.z0:=by rw [hcan.1]; simp
 have hM:=W.z532 v 0 S hW h0 hS hfund
 have hc:=M.z549 v 0 hM h0
 have hl:M.live= W.live:=W.z339 v 0 S hS
 have hp:Q.z5 (M.z122 v 0).2⊆kept:=by
  intro e he
  obtain ⟨heQ,hev⟩:=(Q.z105 (M.z122 v 0).2 e).mp he
  have hel:e∈W.live:=by rw [← hl]; exact M.z452 v 0 heQ
  have hpold:IsPebble v e:=hev.trans (hc.2.2.2.1 e)
  have hr:=(W.z64 v e hel).mp hpold
  have hi:e∈ids:=by simp [ids,hel]
  apply (hmem e).mpr
  exact ⟨(List.mem_take_iff_idxOf_lt hi).mpr (hr.trans_le hcan.2.2.1),heQ⟩
 exact ⟨by rw [← hcard]; exact Finset.card_le_card hkQ,
  by rw [← hcard]; exact Finset.card_le_card hp⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} {m:ℕ}
theorem z316 (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (ranks:List ℕ) (hn:ranks.Nodup) :
  w.toValuation.val i (z27 U ranks)=
   (ranks.map (z29 (z17 U) (w.weight i))).sum:=by
 change (∑ g∈(z22 (z17 U) ranks).toFinset,w.weight i g)=_
 rw [List.sum_toFinset _ (z520 (z145 U) hn)]
 induction ranks with
 | nil => simp [z22]
 | cons r ranks ih =>
  have hi:=ih (List.nodup_cons.mp hn).2
  cases hr:(z17 U)[r]? <;>
   simp [z22,z29,hr] at hi ⊢ <;>
   exact hi
theorem z420 (w:z9 ι (Fin m))
  (α:ι→ ℝ) (i:ι) (U:Finset (Fin m)) {k:ℕ} (hk:0 < k)
  (rule:z31) (hα:α i=1)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k rule))) :
  ((z12 k rule).map
   (z29 (z17 U) (w.weight i))).sum < (7 / 9:ℝ):=by
 have hlt:w.toValuation.val i (z27 U (z12 k rule)) <
   (7 / 9:ℝ):=by
  simpa [z36,z27,hα] using! lt_of_not_ge hf
 rwa [z316 w i U _ (z347 hk rule)] at hlt
theorem z137 [DecidableEq ι]
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (ranks:List ℕ) (hi:i∈A)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) ranks) :
  ¬ z36 w α i (z22 (z17 U) ranks):=by
 intro he
 exact hf ⟨i,by simpa using! hi,he⟩
namespace z1
variable {Id C:Type*} [LinearOrder Id]
theorem z224 (W:z1 Id C) (value:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (U:Finset (Fin m)) {k:ℕ} (hk:0 < k) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hv:W.z7 value w i U)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k .r2)))
  {j:ℕ} (hj:2*k≤ j):z10 W.live.toList value j < (7 / 27:ℝ):=by
 have hf:=z420 w α i U hk .r2 hα hf
 simp only [z12,List.map_cons,List.map_nil,List.sum_cons,
  List.sum_nil,add_zero] at hf
 have hmono:=z300 w i U ho hn
 have h₁:=hmono (show 2*k - 2≤2*k by omega)
 have h₂:=hmono (show 2*k - 1≤2*k by omega)
 have h₃:=hmono hj
 have h₄:=hv j
 linarith
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} {m:ℕ} [DecidableEq ι]
theorem z580 (U:Finset (Fin m)) (ranks:List ℕ) :
  (z27 U ranks).card≤ ranks.length:=by
 exact le_trans (List.toFinset_card_le _) (List.length_filterMap_le _ _)
theorem z93.z1624
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {i a:ι} {ranks:List ℕ}
  (hs:z93 w α A U (.allocate a ranks)) (hi:i∈A)
  (he:(7 / 9:ℝ)*α i≤
   w.toValuation.val i (z27 U (z12 A.card .r3))) :
  (z27 U ranks).card≤3∨ranks= z12 A.card .r3:=by
 have hb:=(z174 w α A U _).mp hs
 cases hb with
 | pairReduction rule _ _ ha _ _ _ _ =>
  apply Or.inl
  have hh:=z580 U (z12 A.toList.length rule)
  rcases ha with rfl | rfl | rfl <;> simpa [z12] using! hh.trans (by simp [z12])
 | pairOrdinary h _ _ _ _ _ _ =>
  exact Or.inl ((z580 U (z23 h)).trans (by simp [z23]))
 | tripleReduction _ _ _ _ _ =>
  exact Or.inl (by simpa [z12] using! z580 U (z12 A.toList.length .r2))
 | tripleOrdinary h _ _ _ _ _ _ _ =>
  exact Or.inl (by simpa [z99] using! z580 U (z99 A.toList.length h))
 | bagReduction _ _ _ _ _ => exact Or.inr (by simp)
 | bagOrdinary _ _ _ _ hn _ _ _ =>
  exact False.elim (hn ⟨i,by simpa using! hi,
   by simpa [z36,z27] using! he⟩)
inductive z228 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):List ℕ→ Prop where
 | r0:z228 w α A U (z12 A.card .r0)
 | r1:z228 w α A U (z12 A.card .r1)
 | r2:z228 w α A U (z12 A.card .r2)
 | pair (h:ℕ) (lower:A.card≤ h):z228 w α A U (z23 h)
 | triple (h:ℕ) (lower:A.card≤ h):z228 w α A U (z99 A.card h)
 | r3 (noTriple:¬ z41 A.toList (z17 U)
   (z36 w α) (z109 A.card)) :
   z228 w α A U (z12 A.card .r3)
 | bag (t:ℕ) (positive:0 < t)
   (noTriple:¬ z41 A.toList (z17 U)
    (z36 w α) (z109 A.card))
   (first:z535 A.toList (z17 U) (z36 w α) t) :
   z228 w α A U (bagRanks A.card t)
theorem z93.z1185
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ}
  (hs:z93 w α A U (.allocate a ranks)) :
  z228 w α A U ranks:=by
 cases (z174 w α A U _).mp hs with
 | pairReduction rule _ _ ha _ _ _ _ =>
  rcases ha with rfl | rfl | rfl
  ·simpa using! z228.r0 (w:=w) (α:=α) (A:=A) (U:=U)
  ·simpa using! z228.r1 (w:=w) (α:=α) (A:=A) (U:=U)
  ·simpa using! z228.r2 (w:=w) (α:=α) (A:=A) (U:=U)
 | pairOrdinary h _ _ _ hl _ _ => exact .pair h (by simpa using! hl.1)
 | tripleReduction _ _ _ _ _ => simpa using! z228.r2 (w:=w) (α:=α) (A:=A) (U:=U)
 | tripleOrdinary h _ _ _ _ hl _ _ =>
  simpa using! z228.triple (w:=w) (α:=α) (U:=U) h (by simpa using! hl.1)
 | bagReduction _ _ hn _ _ =>
  simpa using! z228.r3 (w:=w) (α:=α) (A:=A) (U:=U) (by simpa using! hn)
 | bagOrdinary t _ _ hn _ hf _ _ =>
  have ht:0 < t:=by
   by_contra h
   have ht:t=0:=by omega
   exact hn (by simpa [ht,bagRanks] using! hf.2.1)
  simpa using! z228.bag (w:=w) (α:=α) (A:=A) (U:=U) t ht
   (by simpa using! hn) hf
theorem z1322
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) {t s:ℕ} (hi:i∈A) (hα:α i=1)
  (hf:z535 A.toList (z17 U) (z36 w α) t)
  (hs:s < t) :
  w.toValuation.val i (z27 U (bagRanks A.card s)) < (7 / 9:ℝ):=by
 have h:=z137 w α i A U _ hi (hf.2.2 s hs)
 simpa [z36,z27,hα] using! lt_of_not_ge h
namespace z1
variable {Id C:Type*} [LinearOrder Id]
omit [DecidableEq ι] in
theorem z578 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hv:W.z7 v w i U) (ranks:List ℕ) (hr:ranks.Nodup) :
  (ranks.map (z10 W.live.toList v)).sum≤
   w.toValuation.val i (z27 U ranks):=by
 rw [z316 w i U ranks hr]
 exact List.sum_le_sum (fun j _ => hv j)
theorem z710 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U)
  (hf:¬ z41 A.toList (z17 U)
   (z36 w α) (z109 A.card)) :
  ((z109 A.card).map (z10 W.live.toList v)).sum < (7 / 9:ℝ):=by
 have hk:=Finset.card_pos.mpr ⟨i,hi⟩
 have hr:(z109 A.card).Nodup:=by
  simpa [bagRanks] using! z385 hk 0
 apply lt_of_le_of_lt (W.z578 v w i U hv _ hr)
 have h:=z137 w α i A U _ hi hf
 simpa [z36,z27,hα] using! lt_of_not_ge h
theorem z1179 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) {t:ℕ} (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U) (ht:0 < t)
  (hf:z535 A.toList (z17 U) (z36 w α) t) :
  ((bagRanks A.card (t - 1)).map (z10 W.live.toList v)).sum < (7 / 9:ℝ):=
 lt_of_le_of_lt (W.z578 v w i U hv _
  (z385 (Finset.card_pos.mpr ⟨i,hi⟩) _))
  (z1322 w α i A U hi hα hf (by omega))
theorem z1182 (c F Δ priorCost last:ℝ)
  (hW:(7 / 9:ℝ)+Δ < c+F)
  (hpre:c+priorCost < (7 / 9:ℝ)) (hlast:last≤Δ) :
  priorCost < F - Δ∧priorCost+last < F:=by
 constructor <;> linarith
end z1
end MM
namespace MM
variable [G₀:z1154]
theorem z696 {Id:Type*} [DecidableEq Id]
  (ids:List Id) (v:Id→ ℝ) (ranks:List ℕ)
  (hids:ids.Nodup) (hr:ranks.Nodup) :
  (∑ e∈(z22 ids ranks).toFinset,v e)=
   (ranks.map (z29 ids v)).sum:=by
 rw [List.sum_toFinset _ (z520 hids hr)]
 induction ranks with
 | nil => simp [z22]
 | cons r ranks ih =>
  have hh:=ih (List.nodup_cons.mp hr).2
  cases he:ids[r]? <;> simp [z22,z29,he] at hh ⊢ <;> exact hh
namespace z1
variable {Id:Type*} [LinearOrder Id] {k:ℕ}
theorem z70.z1012 (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (hC:W.z70 v) (e:Id) :
  e∈W.registry↔ e∈W.live∧3*k≤(z4 v W.live.toList).idxOf e:=by
 classical
 have hn:=z38 v W.live.nodup_toList
 have hcover:=z483 (z4 v W.live.toList) hn k
 constructor
 ·intro he
  obtain ⟨he,hloc⟩:=(W.z54 e).mp he
  refine ⟨he,?_⟩
  by_contra hr
  have hem:e∈z4 v W.live.toList:=by simpa using! he
  have ht:=(List.mem_take_iff_idxOf_lt hem).mpr (Nat.lt_of_not_ge hr)
  have hu:e∈Finset.univ.biUnion (z94 (z4 v W.live.toList) k):=by
   rw [hcover]
   exact List.mem_toFinset.mpr ht
  obtain ⟨r,_,hslot⟩:=Finset.mem_biUnion.mp hu
  rw [← hC.2.2.2.2 r] at hslot
  have hs:=(W.z8 r e).mp hslot
  simp [hloc] at hs
 ·rintro ⟨he,hr⟩
  apply (W.z54 e).mpr
  refine ⟨he,?_⟩
  cases hloc:W.location e with
  | none => rfl
  | some r =>
   have hs:e∈W.solids r:=(W.z8 r e).mpr ⟨he,hloc⟩
   rw [hC.2.2.2.2 r] at hs
   obtain ⟨_,hs⟩:=(z365 _ hn k r e).mp hs
   rcases hs with hs | hs | hs <;> omega
end z1
noncomputable def z416 {G H:Type*}
  [DecidableEq G] [DecidableEq H] (real:List G) (witness:List H)
  (realRanks witnessRanks:List ℕ) (mapRank:ℕ→ ℕ)
  (hreal:real.Nodup) (hwitness:witness.Nodup) (hpos:0 < witness.length)
  (hmap:∀ r∈realRanks,mapRank r∈witnessRanks)
  (hinj:∀ r∈realRanks,∀ s∈realRanks,mapRank r= mapRank s→ r= s)
  (hle:∀ r∈realRanks,mapRank r≤ r)
  (hfull:∀ r∈witnessRanks,r < witness.length) :
  z83 real witness
   (fun g => decide (g∈z22 real realRanks))
   (fun e => decide (e∈z22 witness witnessRanks)):=by
 let matchId:G→ H:=fun g =>
  if h:mapRank (real.idxOf g) < witness.length then witness[mapRank (real.idxOf g)]
  else witness[0]
 have hrank:∀ g,g∈z22 real realRanks→ real.idxOf g∈realRanks:=by
  intro g hg
  exact ((z342 real realRanks hreal g).mp hg).2
 have hbound:∀ g,g∈z22 real realRanks→ mapRank (real.idxOf g) < witness.length:=
  fun g hg => hfull _ (hmap _ (hrank g hg))
 refine { matchIdentity:=matchId,maps:=?_,injective:=?_,rank_le:=?_ }
 ·intro g _ hd
  have hd:g∈z22 real realRanks:=by simpa using! hd
  have hb:=hbound g hd
  simp only [matchId,dif_pos hb]
  refine ⟨List.getElem_mem hb,?_⟩
  simp only [decide_eq_true_eq]
  apply (z249 witness witnessRanks _).mpr
  exact ⟨_,hmap _ (hrank g hd),List.getElem?_eq_getElem hb⟩
 ·intro g₁ hg₁ hd₁ g₂ hg₂ hd₂ heq
  have hd₁:g₁∈z22 real realRanks:=by simpa using! hd₁
  have hd₂:g₂∈z22 real realRanks:=by simpa using! hd₂
  simp only [matchId,dif_pos (hbound g₁ hd₁),dif_pos (hbound g₂ hd₂)] at heq
  have hi:=hinj _ (hrank g₁ hd₁) _ (hrank g₂ hd₂) (hwitness.getElem_inj_iff.mp heq)
  have h₁:=List.getElem?_idxOf hg₁
  have h₂:=List.getElem?_idxOf hg₂
  rw [hi] at h₁
  exact Option.some.inj (h₁.symm.trans h₂)
 ·intro g _ hd
  have hd:g∈z22 real realRanks:=by simpa using! hd
  simp only [matchId,dif_pos (hbound g hd),hwitness.idxOf_getElem]
  exact hle _ (hrank g hd)
private theorem z1031 (k a b:ℕ) (hk:0 < k) (hab:a < b) (hb:k≤ b) :
  ∃ f:ℕ→ ℕ,
   (∀ r∈[a,b],f r∈z109 k)∧
   (∀ r∈[a,b],∀ s∈[a,b],f r= f s→ r= s)∧
   (∀ r∈[a,b],f r≤ r):=by
 refine ⟨fun r => if r= a then 0 else k,?_,?_,?_⟩
 ·intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> simp [z109,Nat.ne_of_gt hab]
 ·intro r hr s hs heq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr hs
  dsimp only at heq
  split_ifs at heq <;> omega
 ·intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  dsimp only
  split_ifs <;> omega
private theorem z848 (k a b c:ℕ) (tail:List ℕ)
  (hk:0 < k) (hab:a < b) (hbc:b < c) (hb:k≤ b) (hc:2*k≤ c)
  (htail:∀ r∈tail,c < r) :
  ∃ f:ℕ→ ℕ,
   (∀ r∈[a,b,c]++tail,f r∈z109 k++tail)∧
   (∀ r∈[a,b,c]++tail,∀ s∈[a,b,c]++tail,f r= f s→ r= s)∧
   (∀ r∈[a,b,c]++tail,f r≤ r):=by
 let f:=fun r => if r= a then 0 else if r= b then k else if r= c then 2*k else r
 have hmem:∀ r∈[a,b,c]++tail,r= a∨r= b∨r= c∨r∈tail:=by
  intro r hr
  simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] using! hr
 refine ⟨f,?_,?_,?_⟩
 ·intro r hr
  simp only [z109,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  rcases hmem r hr with hr | hr | hr | hr
  ·simp [f,hr]
  ·simp [f,hr,Nat.ne_of_gt hab]
  ·simp [f,hr,Nat.ne_of_gt (hab.trans hbc),Nat.ne_of_gt hbc]
  ·have ht:=htail r hr
   have h1:r≠a:=by omega
   have h2:r≠b:=by omega
   have h3:r≠c:=by omega
   simp [f,h1,h2,h3,hr]
 ·intro r hr s hs heq
  have hr:=hmem r hr
  have hs:=hmem s hs
  have hr:r= a∨r= b∨r= c∨c < r:=hr.imp_right (Or.imp_right (Or.imp_right (htail r)))
  have hs:s= a∨s= b∨s= c∨c < s:=hs.imp_right (Or.imp_right (Or.imp_right (htail s)))
  simp only [f] at heq
  split_ifs at heq <;> omega
 ·intro r hr
  have hr:=hmem r hr
  simp only [f]
  split_ifs <;> omega
def z857 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) (t:ℕ):Prop:=
 t=0∨
  (t=1∧¬ z41 A.toList (z17 U)
   (z36 w α) (z109 A.card))∨
  (0 < t∧z535 A.toList (z17 U) (z36 w α) t)
theorem z228.rank_map {ι:Type*} [DecidableEq ι] {m:ℕ}
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {ranks:List ℕ}
  (hshape:z228 w α A U ranks) (hk:0 < A.card) :
  ∃ t,z857 w α A U t∧t≤ max 1 (U.card - 3*A.card)∧
   ∃ f:ℕ→ ℕ,
    (∀ r∈ranks,f r∈bagRanks A.card t)∧
    (∀ r∈ranks,∀ s∈ranks,f r= f s→ r= s)∧
    (∀ r∈ranks,f r≤ r):=by
 cases hshape with
 | r0 =>
  refine ⟨0,Or.inl rfl,Nat.zero_le _,fun _ => 0,?_,?_,?_⟩
  ·simp [z12,bagRanks,z109]
  ·simp [z12]
  ·simp [z12]
 | r1 =>
  obtain ⟨f,hm,hi,hl⟩:=z1031 A.card (A.card-1) A.card hk (by omega) le_rfl
  exact ⟨0,Or.inl rfl,Nat.zero_le _,f,by simpa [bagRanks,z12] using! hm,
   hi,hl⟩
 | r2 =>
  obtain ⟨f,hm,hi,hl⟩:=z848 A.card (2*A.card-2) (2*A.card-1)
   (2*A.card) [] hk (by omega) (by omega) (by omega) le_rfl (by simp)
  refine ⟨0,Or.inl rfl,Nat.zero_le _,f,?_,?_,?_⟩
  ·simpa [bagRanks,z12] using! hm
  ·simpa [z12] using! hi
  ·simpa [z12] using! hl
 | pair h hh =>
  obtain ⟨f,hm,hi,hl⟩:=z1031 A.card 0 h hk (by omega) hh
  exact ⟨0,Or.inl rfl,Nat.zero_le _,f,by simpa [bagRanks,z23] using! hm,hi,hl⟩
 | triple h hh =>
  obtain ⟨f,hm,hi,hl⟩:=z848 A.card 0 h (max (h+1) (2*A.card)) []
   hk (by omega) (by omega) hh (Nat.le_max_right _ _) (by simp)
  refine ⟨0,Or.inl rfl,Nat.zero_le _,f,?_,?_,?_⟩
  ·simpa [bagRanks,z99] using! hm
  ·simpa [z99] using! hi
  ·simpa [z99] using! hl
 | r3 hf =>
  obtain ⟨f,hm,hi,hl⟩:=z848 A.card (3*A.card-3) (3*A.card-2)
   (3*A.card-1) [3*A.card] hk (by omega) (by omega) (by omega) (by omega)
   (by intro r hr; simp only [List.mem_singleton] at hr; omega)
  refine ⟨1,Or.inr (Or.inl ⟨rfl,hf⟩),Nat.le_max_left _ _,f,?_,?_,?_⟩
  ·simpa [bagRanks,z12] using! hm
  ·simpa [z12] using! hi
  ·simpa [z12] using! hl
 | bag t ht _ hf =>
  refine ⟨t,Or.inr (Or.inr ⟨ht,hf⟩),?_,id,?_,?_,?_⟩
  ·have hh:t≤ U.card - 3*A.card:=by simpa [z261] using! hf.1
   exact hh.trans (Nat.le_max_right _ _)
  ·exact fun _ hr => hr
  ·exact fun _ _ _ _ h => h
  ·exact fun _ _ => le_rfl
namespace z1
variable {Id:Type*} [LinearOrder Id] {k:ℕ}
noncomputable def z325 (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (t:ℕ):Finset Id:=
 (z22 (z4 v W.live.toList) ((List.range t).map (fun s => 3*k+s))).toFinset
theorem z70.z1126 (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (hC:W.z70 v) {j:ℕ} (hj:3*k≤ j) :
  z10 W.live.toList v j≤ W.z18 v:=by
 cases hlookup:(z4 v W.live.toList)[j]? with
 | none =>
  simpa [z10,z29,hlookup] using! W.z175 v
 | some e =>
  have he:e∈W.live:=by
   have:=List.mem_iff_getElem?.mpr ⟨j,hlookup⟩
   simpa using! this
  have hidx:(z4 v W.live.toList).idxOf e= j:=
   idxOf_eq_of_getElem? (z38 v W.live.nodup_toList) hlookup
  have hnp:¬ IsPebble v e:=by
   intro hp
   have hh:=(W.z64 v e he).mp hp
   rw [hidx] at hh
   have:=hC.2.2.1
   omega
  have hh:=W.z264 v he hnp
  simpa only [z10,identityValueAt_of_getElem?_eq_some hlookup] using! hh
theorem z70.z1702 (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (hC:W.z70 v) (t:ℕ):W.z325 v t⊆W.registry:=by
 intro e he
 obtain ⟨j,hj,hlookup⟩:=(z249 _ _ e).mp (List.mem_toFinset.mp he)
 obtain ⟨s,_,rfl⟩:=List.mem_map.mp hj
 apply (hC.z1012 W v e).mpr
 refine ⟨by have:=List.mem_iff_getElem?.mpr ⟨3*k+s,hlookup⟩; simpa using! this,?_⟩
 rw [idxOf_eq_of_getElem? (z38 v W.live.nodup_toList) hlookup]
 omega
theorem z1178 (W:z1 Id (Fin k)) (v:Id→ ℝ) (t:ℕ) :
  (∑ e∈W.z325 v t,v e)=
   ((List.range t).map (fun s => z10 W.live.toList v (3*k+s))).sum:=by
 rw [z325,z696 _ _ _
  (z38 v W.live.nodup_toList)]
 ·simp [List.map_map,z10,Function.comp_def]
 ·exact List.Pairwise.map _ (fun _ _ h he => h (Nat.add_left_cancel he)) (List.nodup_range (n:=t))
theorem z70.z1167 (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (hk:0 < k) (hC:W.z70 v) (t:ℕ) :
  (z22 (z4 v W.live.toList) (bagRanks k t)).toFinset=
   W.solids ⟨0,hk⟩ ∪ W.z325 v t:=by
 rw [hC.2.2.2.2]
 simp only [bagRanks,z22,List.filterMap_append,List.toFinset_append]
 rfl
theorem z70.z1701 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hk:A.card= k)
  (hα:α i=1) (hC:W.z70 v) (hW:W.z28 v)
  (hv:W.z7 v w i U) (t:ℕ) (hguard:z857 w α A U t) :
  (∑ e∈W.z325 v t,v e)≤ W.fluid ⟨0,hk ▸ Finset.card_pos.mpr ⟨i,hi⟩⟩:=by
 classical
 have hkpos:0 < k:=hk ▸ Finset.card_pos.mpr ⟨i,hi⟩
 let first:Fin k:=⟨0,hkpos⟩
 let c:=((z109 k).map (z10 W.live.toList v)).sum
 let cost:=fun t => ((List.range t).map (fun s => z10 W.live.toList v (3*k+s))).sum
 have hfirst:first∈W.z0:=by rw [hC.1]; exact Finset.mem_univ _
 have hc:W.z3 v first= W.fluid first+c:=by
  unfold z3
  rw [hC.2.2.2.2]
  congr 1
  exact z696 _ v (z109 k)
   (z38 v W.live.nodup_toList)
   (by simpa [bagRanks] using! z385 hkpos 0)
 have hwlc:=hC.2.2.2.1 first hfirst
 rw [hc] at hwlc
 have hsum (s:ℕ):((bagRanks k s).map (z10 W.live.toList v)).sum= c+cost s:=by
  simp [bagRanks,c,cost,List.map_append,List.sum_append,List.map_map,Function.comp_def]
 have hcost (s:ℕ):cost (s+1)= cost s+z10 W.live.toList v (3*k+s):=by
  simp [cost,List.range_succ,List.map_append,List.sum_append]
 rw [z1178]
 change cost t≤ W.fluid first
 rcases hguard with rfl | ⟨rfl,hf⟩ | ⟨ht,hf⟩
 ·simpa [cost] using! hW.z43 first hfirst
 ·have hclt:=W.z710 v w α i A U hi hα hv hf
  rw [hk] at hclt
  change c < (7/9:ℝ) at hclt
  have ht:=hC.z1126 W v (j:=3*k) le_rfl
  have hz:cost 0=0:=by simp [cost]
  rw [hcost,hz,zero_add,Nat.add_zero]
  linarith
 ·have hpre:=W.z1179 v w α i A U hi hα hv ht hf
  rw [hk,hsum] at hpre
  have hlast:=hC.z1126 W v (j:=3*k+(t-1)) (by omega)
  have heq:t= t-1+1:=by omega
  rw [heq,hcost]
  have:=z1182 c (W.fluid first) (W.z18 v)
   (cost (t-1)) (z10 W.live.toList v (3*k+(t-1)))
   (by linarith) hpre hlast
  exact this.2.le
theorem z70.z1548 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hk:A.card= k)
  (hα:α i=1) (hC:W.z70 v) (hW:W.z28 v)
  (hv:W.z7 v w i U) (a:ι) (ranks:List ℕ)
  (hs:z93 w α A U (.allocate a ranks))
  (hlen:max U.card (3*k+1)≤ W.live.card) :
  ∃ t,t≤ max 1 (U.card-3*k)∧
   let S:=W.z325 v t
   let K:=W.solids ⟨0,hk ▸ Finset.card_pos.mpr ⟨i,hi⟩⟩ ∪ S
   S⊆W.registry∧
   (∑ e∈S,v e)≤ W.fluid ⟨0,hk ▸ Finset.card_pos.mpr ⟨i,hi⟩⟩∧
   Nonempty (z83 (z17 U) (z4 v W.live.toList)
    (fun g => decide (g∈z27 U ranks)) (fun e => decide (e∈K))):=by
 classical
 have hkpos:0 < k:=hk ▸ Finset.card_pos.mpr ⟨i,hi⟩
 obtain ⟨t,hg,ht,f,hm,hf,hl⟩:=hs.z1185.rank_map (Finset.card_pos.mpr ⟨i,hi⟩)
 refine ⟨t,by simpa [hk] using! ht,hC.z1702 W v t,
  hC.z1701 W v w α i A U hi hk hα hW hv t hg,?_⟩
 have hbound:∀ r∈bagRanks A.card t,r < (z4 v W.live.toList).length:=by
  intro r hr
  simp only [bagRanks,z109,List.mem_append,List.mem_cons,List.not_mem_nil,
   or_false,List.mem_map,List.mem_range] at hr
  have hlen':(z4 v W.live.toList).length= W.live.card:=by simp
  rcases hr with (hr | hr | hr) | ⟨s,hs,hr⟩ <;> omega
 have hpos:0 < (z4 v W.live.toList).length:=by
  simpa only [z85,Finset.length_toList] using! (show 0 < W.live.card by omega)
 let cert:=z416 (z17 U) (z4 v W.live.toList)
  ranks (bagRanks A.card t) f (z145 U) (z38 v W.live.nodup_toList)
  hpos hm hf hl hbound
 have heq:(z22 (z4 v W.live.toList) (bagRanks A.card t)).toFinset=
   W.solids ⟨0,hkpos⟩ ∪ W.z325 v t:=by rw [hk]; exact hC.z1167 W v hkpos t
 exact ⟨by simpa [z27,← heq] using! cert⟩
end z1
namespace z1
variable {Id C:Type*}
def z52 (W:z1 Id C) (count:ℕ):z1 (Id ⊕ₗ ℕ) C where
 z0:=W.z0
 live:=(W.live.disjSum (Finset.range count)).map toLex.toEmbedding
 location e:=Sum.elim W.location (fun _ => none) (ofLex e)
 fluid:=W.fluid
 deficits:=W.deficits
@[simp] theorem z720 (W:z1 Id C) (count:ℕ) :
  (W.z52 count).z0= W.z0:=rfl
@[simp] theorem z1802 (W:z1 Id C) (count:ℕ) :
  (W.z52 count).fluid= W.fluid:=rfl
@[simp] theorem z921 (W:z1 Id C) (count:ℕ) :
  (W.z52 count).deficits= W.deficits:=rfl
@[simp] theorem z541 (W:z1 Id C) (count:ℕ) :
  (W.z52 count).live.card= W.live.card+count:=by simp [z52]
theorem z1086 [DecidableEq C] (W:z1 Id C) (count:ℕ) (c:C) :
  (W.z52 count).solids c=
   ((W.solids c).disjSum (∅:Finset ℕ)).map toLex.toEmbedding:=by
 ext e
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e => simp [z8,z52]
  | inr j => simp [z8,z52]
theorem z1588 (W:z1 Id C) (count:ℕ) :
  (W.z52 count).registry=
   (W.registry.disjSum (Finset.range count)).map toLex.toEmbedding:=by
 ext e
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e => simp [z54,z52]
  | inr j => simp [z54,z52]
theorem z276 [DecidableEq C] (W:z1 Id C)
  (v:Id→ ℝ) (count:ℕ) (c:C) :
  (W.z52 count).z3 (z30 v) c= W.z3 v c:=by
 rw [z3,z1086,Finset.sum_map,Finset.sum_disjSum]
 simp [z30,z166,z3]
theorem z785 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (hW:W.z28 v) :
  (W.z52 count).z28 (z30 v):=by
 refine ⟨?_,?_,hW.z43,?_⟩
 ·intro e he
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e => exact hW.value_nonneg e (by simpa [z52] using! he)
   | inr j => exact le_rfl
 ·intro e he c hc
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e => exact hW.location_mem e (by simpa [z52] using! he) c hc
   | inr j => cases hc
 ·rw [z1588,Finset.sum_map,Finset.sum_disjSum]
  simpa [z30,z166,z52] using! hW.fluid_sum_eq
theorem z701 [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (hW:W.z6 v) :
  (W.z52 count).z6 (z30 v):=by
 refine ⟨W.z785 v count hW.1,?_⟩
 intro c hc
 rw [z921,z276]
 exact hW.2 c hc
theorem z531 (W:z1 Id C) (v:Id→ ℝ) (count:ℕ) :
  (W.z52 count).z18 (z30 v)= W.z18 v:=by
 classical
 let U:z1 Id Unit:=⟨∅,W.live,fun _ => none,fun _ => 0,fun _ => []⟩
 exact ((W.z52 count).z320 (U.z69 count (fun _ => ()))
  (z30 v) rfl).trans ((U.z854 v count _).trans
   (U.z320 W v rfl))
theorem z386 (W:z1 Id C) (v:Id→ ℝ) (count:ℕ) :
  ((W.z52 count).z5 (z30 v)).card=(W.z5 v).card:=by
 let U:z1 Id Unit:=⟨∅,W.live,fun _ => none,fun _ => 0,fun _ => []⟩
 exact U.z877 v count (fun _ => ())
end z1
namespace z1
variable {Id C:Type*}
variable [LinearOrder Id]
theorem z1396 (W:z1 Id C) (v:Id→ ℝ) (count:ℕ)
  (hn:∀ e∈W.live,0≤ v e) :
  z4 (z30 v) (W.z52 count).live.toList=
   (z144 (z4 v W.live.toList) count).map toLex:=by
 let U:z1 Id Unit:=⟨∅,W.live,fun _ => none,fun _ => 0,fun _ => []⟩
 exact U.z649 v count (fun _ => ()) hn
theorem z585 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (hn:∀ e∈W.live,0≤ v e) (rank:ℕ) :
  z10 (W.z52 count).live.toList (z30 v) rank=
   z10 W.live.toList v rank:=by
 let U:z1 Id Unit:=⟨∅,W.live,fun _ => none,fun _ => 0,fun _ => []⟩
 exact U.z686 v count (fun _ => ()) hn rank
theorem z572 {ι:Type*} {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) (count:ℕ)
  {w:z9 ι (Fin m)} {i:ι} {U:Finset (Fin m)}
  (hn:∀ e∈W.live,0≤ v e) (hv:W.z7 v w i U) :
  (W.z52 count).z7 (z30 v) w i U:=by
 intro rank
 rw [z585 W v count hn]
 exact hv rank
theorem z1175 (W:z1 Id C) (v:Id→ ℝ)
  (count k:ℕ) (hn:∀ e∈W.live,0≤ v e) (hlen:3*k≤ W.live.card)
  (r:Fin k) :
  z94 (z4 (z30 v) (W.z52 count).live.toList) k r=
   ((z94 (z4 v W.live.toList) k r).disjSum (∅:Finset ℕ)).map
    toLex.toEmbedding:=by
 classical
 have h0:r.val < (z4 v W.live.toList).length:=by simp; omega
 have h1:k+r.val < (z4 v W.live.toList).length:=by simp; omega
 have h2:2*k+r.val < (z4 v W.live.toList).length:=by simp; omega
 have hlookup (j:ℕ) (hj:j < (z4 v W.live.toList).length) :
   ((z144 (z4 v W.live.toList) count).map toLex)[j]?=
    some (toLex (Sum.inl (z4 v W.live.toList)[j])):=by
  rw [List.getElem?_map]
  unfold z144
  rw [List.getElem?_append_left (by simpa using! hj),List.getElem?_map,
   List.getElem?_eq_getElem hj]
  rfl
 rw [W.z1396 v count hn]
 ext e
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e =>
   simp [z510,hlookup _ h0,hlookup _ h1,hlookup _ h2,
    List.getElem?_eq_getElem h0,List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2]
  | inr j =>
   simp [z510,hlookup _ h0,hlookup _ h1,hlookup _ h2]
theorem z70.z52 {k:ℕ} (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (count:ℕ) (hW:W.z28 v) (hcan:W.z70 v) :
  (W.z52 count).z70 (z30 v):=by
 obtain ⟨hc,hlen,hP,hwlc,hs⟩:=hcan
 refine ⟨hc,?_,?_,?_,?_⟩
 ·rw [z541]
  omega
 ·rwa [z386]
 ·intro r hr
  rw [z531,z276]
  exact hwlc r hr
 ·intro r
  rw [z1086,W.z1175 v count k hW.value_nonneg hlen,
   hs r]
end z1
namespace z1
variable {Id:Type*} [LinearOrder Id] {k:ℕ}
theorem z70.z1485 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hk:A.card= k)
  (hα:α i=1) (hC:W.z70 v) (hW:W.z6 v)
  (hv:W.z7 v w i U) (a:ι) (ranks:List ℕ)
  (hs:z93 w α A U (.allocate a ranks)) :
  let count:=max U.card (3*k+1) - W.live.card
  let P:=W.z52 count
  let pv:=z30 v
  let first:Fin k:=⟨0,hk ▸ Finset.card_pos.mpr ⟨i,hi⟩⟩
  P.z70 pv∧P.z6 pv∧P.z7 pv w i U∧
   ∃ t,t≤ max 1 (U.card-3*k)∧
    let S:=P.z325 pv t
    let M:=P.z95 pv first S
    S⊆P.registry∧(∑ e∈S,pv e)≤ P.fluid first∧
    M.z6 pv∧M.z7 pv w i U∧
    M.live= P.live∧M.registry= P.registry \ S∧
    M.solids first= P.solids first ∪ S∧
    M.deficits= W.deficits∧
    (∀ c,M.z3 pv c= W.z3 v c)∧
    Nonempty (z83 (z17 U) (z4 pv M.live.toList)
     (fun g => decide (g∈z27 U ranks))
     (fun e => decide (e∈M.solids first))):=by
 classical
 dsimp only
 let count:=max U.card (3*k+1) - W.live.card
 let P:=W.z52 count
 let pv:=z30 v
 let first:Fin k:=⟨0,hk ▸ Finset.card_pos.mpr ⟨i,hi⟩⟩
 have hPC:P.z70 pv:=hC.z52 W v count hW.1
 have hPW:P.z6 pv:=W.z701 v count hW
 have hPV:P.z7 pv w i U:=W.z572 v count hW.1.value_nonneg hv
 refine ⟨hPC,hPW,hPV,?_⟩
 have hlen:max U.card (3*k+1)≤ P.live.card:=by
  rw [z541]
  dsimp [count]
  omega
 obtain ⟨t,ht,hS,hfund,hcert⟩:=hPC.z1548 P pv w α i A U hi hk hα hPW.1 hPV a ranks hs hlen
 refine ⟨t,ht,hS,hfund,?_⟩
 let S:=P.z325 pv t
 let M:=P.z95 pv first S
 have hfirst:first∈P.z0:=by rw [hPC.1]; exact Finset.mem_univ _
 have hMW:M.z6 pv:=P.z532 pv first S hPW hfirst hS hfund
 have hML:M.live= P.live:=P.z339 pv first S hS
 have hMS:M.solids first= P.solids first ∪ S:=by
  simpa [M] using! P.z422 pv first S hS first
 refine ⟨hMW,?_,hML,P.z521 pv first S,hMS,rfl,?_,?_⟩
 ·intro j
  change z10 M.live.toList pv j≤_
  rw [hML]
  exact hPV j
 ·intro c
  exact (P.z717 pv first S hS c).trans
   (W.z276 v count c)
 ·change Nonempty (z83 (z17 U) (z4 pv M.live.toList)
   (fun g => decide (g∈z27 U ranks)) (fun e => decide (e∈M.solids first)))
  simpa only [hML,hMS] using! hcert
theorem z70.z324 (W:z1 Id (Fin (k+1)))
  (v:Id→ ℝ) (hC:W.z70 v) (hW:W.z6 v)
  (S:Finset Id) (hS:S⊆W.registry) (hf:(∑ e∈S,v e)≤ W.fluid 0) :
  (W.z324 v S).z70 (W.z482 v S):=by
 have ha:=W.z709 v S hW hC hS hf
 have hc:=hC.z1482 W v hW S hS hf
 refine ⟨rfl,hc.1,hc.2,?_,?_⟩
 ·intro r _
  have hstrict:=hC.2.2.2.1 r.succ (by simp [hC.1])
  have hdelta:=W.z1172 v S hW hC hS hf
  rw [(ha.2.2.2.2.1 r).2.2.1]
  linarith
 ·intro r
  rw [(ha.2.2.2.2.1 r).1]
  exact (hC.z1483 W v hW S hS hf r).symm
theorem z70.z134 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id (Fin (k+1))) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)} {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hC:W.z70 v) (hv:W.z7 v w i U)
  (hk:A.card= k+1) :
  nextA.card= k∧
   ∃ (Q:z1 (Id ⊕ₗ ℕ) (Fin k)) (v':(Id ⊕ₗ ℕ)→ ℝ),
    Q.z6 v'∧Q.z70 v'∧Q.z7 v' w i nextU:=by
 classical
 have hnext:nextA.card= k:=by have:=step.z46; omega
 have hkpos:0 < k:=by
  have:=step.z67 hi hne
  omega
 let count:=max U.card (3*(k+1)+1) - W.live.card
 let P:=W.z52 count
 let pv:=z30 v
 have hp:=hC.z1485 W v w α i A U hi hk hα hW hv
  step.chosen step.ranks step.selection
 obtain ⟨hPC,hPW,hPV,t,ht,hS,hf,hMW,hMV,hML,hMR,hMS,hMD,hCV,hcert⟩:=hp
 let S:=P.z325 pv t
 let Q:=P.z324 pv S
 let v':=P.z482 pv S
 have hpa:=P.z709 pv S hPW hPC hS hf
 refine ⟨hnext,Q,v',hpa.1,hPC.z324 P pv hPW S hS hf,?_⟩
 apply P.z1171 pv S step i ho hn hPW hPC hS hf hPV
 let cert:=Classical.choice hcert
 simpa only [hML,hMS] using! cert
end z1
end MM
end
section
universe u v
namespace MM
variable [G₀:z1154]
variable {ι:Type v} {m:ℕ} [DecidableEq ι]
def z161 (w:z9 ι (Fin m)) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∃ (Id:Type u) (order:LinearOrder Id),
  letI:=order
  ∃ (k:ℕ) (W:z1 Id (Fin k)) (value:Id→ ℝ),
   A.card= k∧W.z6 value∧W.z70 value∧W.z7 value w i U
omit [DecidableEq ι] in
theorem z161.z456
  {Id:Type u} [LinearOrder Id] (w:z9 ι (Fin m)) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) {k:ℕ} (W:z1 Id (Fin k))
  (value:Id→ ℝ) (hk:A.card= k) (hW:W.z6 value) (hC:W.z70 value)
  (hv:W.z7 value w i U):z161.{u} w i A U:=
 ⟨Id,inferInstance,k,W,value,hk,hW,hC,hv⟩
theorem z161.z134
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hc:z161.{u} w i A U) :
  z161.{u} w i nextA nextU:=by
 obtain ⟨Id,order,k,W,value,hk,hW,hC,hv⟩:=hc
 letI:=order
 cases k with
 | zero =>
  have hp:=Finset.card_pos.mpr ⟨i,hi⟩
  omega
 | succ k =>
  obtain ⟨hk',Q,value',hQW,hQC,hQV⟩:=
   z1.z70.z134 W value step i hi hne hα ho hn hW hC hv hk
  exact ⟨Id ⊕ₗ ℕ,inferInstance,k,Q,value',hk',hQW,hQC,hQV⟩
end MM
end
section
namespace MM
variable [G₀:z1154]
namespace z1
noncomputable def z268 {k:ℕ} (c:Fin k→ ℝ) (L:ℝ):Finset (Fin k):=
 Finset.univ.filter (fun r => c r≤ L)
noncomputable def z457 {k:ℕ} (c:Fin k→ ℝ) (L:ℝ):ℝ:=
 ∑ r∈z268 c L,(L - c r)
noncomputable def z267 {k:ℕ} (hk:0 < k) (c:Fin k→ ℝ) (L F:ℝ)
  (r:Fin k):ℝ:=
 if (z268 c L).Nonempty then
  if r∈z268 c L then L - c r+(F - z457 c L) / (z268 c L).card
  else 0
 else if r=⟨0,hk⟩ then F else 0
theorem z1536 {k:ℕ} (c:Fin k→ ℝ) (L:ℝ) :
  z457 c L=(∑ r,max (c r) L) - ∑ r,c r:=by
 classical
 rw [z457,z268,Finset.sum_filter,← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro r _
 by_cases h:c r≤ L
 ·simp [h]
 ·simp [h,max_eq_left (le_of_not_ge h)]
theorem z1036 {k:ℕ} (hk:0 < k) (c:Fin k→ ℝ) (L F:ℝ)
  (hF:0≤ F)
  (hcriterion:(∀ r,L < c r)∨(∑ r,c r)+F > ∑ r,max (c r) L) :
  (∀ r,0≤ z267 hk c L F r)∧
   (∑ r,z267 hk c L F r)= F∧
   ∀ r,L < c r+z267 hk c L F r:=by
 classical
 by_cases hJ:(z268 c L).Nonempty
 ·have hJcard:0 < ((z268 c L).card:ℝ):=by
   exact_mod_cast Finset.card_pos.mpr hJ
  have hE:0 < F - z457 c L:=by
   rw [z1536]
   rcases hcriterion with hall | htotal
   ·obtain ⟨r,hr⟩:=hJ
    exact False.elim ((not_le_of_gt (hall r)) (Finset.mem_filter.mp hr).2)
   ·linarith
  have hshare:0 < (F - z457 c L) / (z268 c L).card:=div_pos hE hJcard
  refine ⟨?_,?_,?_⟩
  ·intro r
   by_cases hr:r∈z268 c L
   ·have hlow:=(Finset.mem_filter.mp hr).2
    simp only [z267,hJ,if_true,hr]
    linarith
   ·simp [z267,hJ,hr]
  ·simp only [z267,hJ,if_true]
   rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_add_distrib]
   change z457 c L+∑ _r∈z268 c L,
    (F - z457 c L) / (z268 c L).card= F
   rw [Finset.sum_const,nsmul_eq_mul]
   field_simp
   ring
  ·intro r
   by_cases hr:r∈z268 c L
   ·simp only [z267,hJ,if_true,hr]
    linarith
   ·have hhigh:L < c r:=by simpa [z268] using! hr
    simpa [z267,hJ,hr] using! hhigh
 ·have hhigh:∀ r,L < c r:=by
   intro r
   by_contra h
   exact hJ ⟨r,by simp [z268,le_of_not_gt h]⟩
  refine ⟨?_,?_,?_⟩
  ·intro r
   simp only [z267,hJ,if_false]
   split_ifs <;> positivity
  ·simp [z267,hJ]
  ·intro r
   simp only [z267,hJ,if_false]
   split_ifs <;> linarith [hhigh r]
theorem z1537 {k:ℕ} (hk:0 < k) (c:Fin k→ ℝ) (L F:ℝ)
  (hF:0≤ F) :
  (∃ γ:Fin k→ ℝ,(∀ r,0≤γ r)∧(∑ r,γ r)= F∧
   ∀ r,L < c r+γ r)↔
   (∀ r,L < c r)∨(∑ r,c r)+F > ∑ r,max (c r) L:=by
 classical
 constructor
 ·rintro ⟨γ,hγ,hsum,hstrict⟩
  by_cases hall:∀ r,L < c r
  ·exact Or.inl hall
  ·right
   push_neg at hall
   obtain ⟨r,hr⟩:=hall
   have hle:∀ s∈(Finset.univ:Finset (Fin k)),max (c s) L≤ c s+γ s:=by
    intro s _
    exact max_le (by linarith [hγ s]) (hstrict s).le
   have hlt:max (c r) L < c r+γ r:=by simpa [max_eq_right hr] using! hstrict r
   have htotal:=Finset.sum_lt_sum hle ⟨r,Finset.mem_univ _,hlt⟩
   simpa only [Finset.sum_add_distrib,hsum] using! htotal
 ·intro h
  exact ⟨z267 hk c L F,z1036 hk c L F hF h⟩
noncomputable def z481 (x:ℝ):List ℝ:=
 if 1≤ x then [] else [z26 x]
theorem z1170 (x:ℝ) :
  z141 (z481 x) x:=by
 by_cases hx:1≤ x
 ·simp [z481,hx,z141,z182,
   (z71 x).mpr hx]
 ·have hpos:0 < z26 x:=by
   exact lt_of_le_of_ne (z480 x)
    (Ne.symm (fun h => hx ((z71 x).mp h)))
  simp [z481,hx,z141,z182,hpos]
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z253 (W:z1 Id C) (v:Id→ ℝ)
  (ids:List Id) (k:ℕ) (γ:Fin k→ ℝ):z1 Id (Fin k) where
 z0:=Finset.univ
 live:=W.live
 location e:=if h:∃ r:Fin k,e∈z94 ids k r then
  some (Classical.choose h) else none
 fluid:=γ
 deficits r:=z481 (γ r+∑ e∈z94 ids k r,v e)
omit [DecidableEq C] in
@[simp] theorem z1443 (W:z1 Id C) (v:Id→ ℝ)
  (ids:List Id) (k:ℕ) (γ:Fin k→ ℝ) :
  (W.z253 v ids k γ).live= W.live:=rfl
omit [DecidableEq C] in
@[simp] theorem z1759 (W:z1 Id C) (v:Id→ ℝ)
  (ids:List Id) (k:ℕ) (γ:Fin k→ ℝ) :
  (W.z253 v ids k γ).z0= Finset.univ:=rfl
omit [DecidableEq C] in
@[simp] theorem z1333 (W:z1 Id C) (v:Id→ ℝ)
  (ids:List Id) (k:ℕ) (γ:Fin k→ ℝ) :
  (W.z253 v ids k γ).fluid=γ:=rfl
omit [DecidableEq C] in
theorem z1447 (W:z1 Id C) (v:Id→ ℝ)
  (ids:List Id) (hn:ids.Nodup) (k:ℕ) (γ:Fin k→ ℝ) (e:Id) (r:Fin k) :
  (W.z253 v ids k γ).location e= some r↔ e∈z94 ids k r:=by
 classical
 simp only [z253]
 split_ifs with h
 ·have hc:=Classical.choose_spec h
  constructor
  ·intro hr
   exact Option.some.inj hr ▸ hc
  ·intro hr
   congr 1
   by_contra hne
   exact Finset.disjoint_left.mp (z868 ids hn k hne) hc hr
 ·simp only [false_iff]
  exact fun hr => h ⟨r,hr⟩
omit [DecidableEq C] in
theorem z816 (W:z1 Id C) (v:Id→ ℝ)
  (ids:List Id) (hn:ids.Nodup) (hl:ids.toFinset= W.live)
  (k:ℕ) (γ:Fin k→ ℝ) (r:Fin k) :
  (W.z253 v ids k γ).solids r= z94 ids k r:=by
 ext e
 rw [z8,z1443,z1447 W v ids hn]
 exact and_iff_right_of_imp (fun he => hl ▸ z1176 ids k r he)
omit [DecidableEq C] in
theorem z1052 (W:z1 Id C) (v:Id→ ℝ)
  (ids:List Id) (hn:ids.Nodup) (k:ℕ) (γ:Fin k→ ℝ) :
  (W.z253 v ids k γ).registry= W.live \ (ids.take (3*k)).toFinset:=by
 classical
 ext e
 rw [← z483 ids hn k]
 simp [z54,z253]
omit [DecidableEq C] in
theorem z620 (W:z1 Id C) (v:Id→ ℝ)
  (ids:List Id) (hn:ids.Nodup) (hl:ids.toFinset= W.live)
  (k:ℕ) (γ:Fin k→ ℝ) (r:Fin k) :
  (W.z253 v ids k γ).z3 v r=
   γ r+∑ e∈z94 ids k r,v e:=by
 rw [z3,z816 W v ids hn hl,z1333]
theorem z871 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (ids:List Id) (hn:ids.Nodup)
  (hl:ids.toFinset= W.live) (k:ℕ) :
  (∑ c∈W.z0,W.z3 v c) -
   (∑ r:Fin k,∑ e∈z94 ids k r,v e)=
    ∑ e∈W.live \ (ids.take (3*k)).toFinset,v e:=by
 rw [W.z466 v hW,z1695 ids hn k]
 symm
 apply Finset.sum_sdiff_eq_sub
 intro e he
 rw [← hl,List.mem_toFinset] at*
 exact List.mem_of_mem_take he
theorem z872 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (ids:List Id) (hn:ids.Nodup)
  (hl:ids.toFinset= W.live) (k:ℕ) :
  0≤(∑ c∈W.z0,W.z3 v c) -
   (∑ r:Fin k,∑ e∈z94 ids k r,v e):=by
 rw [W.z871 v hW ids hn hl]
 exact Finset.sum_nonneg (fun e he => hW.value_nonneg e (Finset.mem_sdiff.mp he).1)
theorem z1146 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (ids:List Id) (hn:ids.Nodup)
  (hl:ids.toFinset= W.live) (k:ℕ) (γ:Fin k→ ℝ)
  (hγ:∀ r,0≤γ r)
  (hsum:(∑ r,γ r)=(∑ c∈W.z0,W.z3 v c) -
   (∑ r:Fin k,∑ e∈z94 ids k r,v e)) :
  (W.z253 v ids k γ).z6 v:=by
 classical
 refine ⟨⟨hW.value_nonneg,?_,?_,?_⟩,?_⟩
 ·intro e he c hc
  exact Finset.mem_univ _
 ·intro c hc
  exact hγ c
 ·rw [z1052 W v ids hn]
  exact hsum.trans (W.z871 v hW ids hn hl k)
 ·intro c hc
  rw [z620 W v ids hn hl]
  exact z1170 _
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
variable [LinearOrder Id]
theorem z1183 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) {k:ℕ} (hk:0 < k)
  (hlen:3*k≤ W.live.card) (hP:(W.z5 v).card≤3*k) :
  (∃ Q:z1 Id (Fin k),Q.z6 v∧Q.live= W.live∧Q.z70 v)↔
   (∀ r:Fin k,7 / 9+W.z18 v <
    ∑ e∈z94 (z4 v W.live.toList) k r,v e)∨
   (∑ c∈W.z0,W.z3 v c) >
    ∑ r:Fin k,max (∑ e∈z94 (z4 v W.live.toList) k r,v e)
     (7 / 9+W.z18 v):=by
 classical
 let ids:=z4 v W.live.toList
 let c:=fun r:Fin k => ∑ e∈z94 ids k r,v e
 let L:=7 / 9+W.z18 v
 let V:=∑ a∈W.z0,W.z3 v a
 have hn:ids.Nodup:=z38 v (Finset.nodup_toList _)
 have hl:ids.toFinset= W.live:=by ext e; simp [ids]
 have hF:0≤ V - ∑ r,c r:=W.z872 v hW ids hn hl k
 have hscalar:=z1537 hk c L (V - ∑ r,c r) hF
 have heq:(∑ r,c r)+(V - ∑ r,c r)= V:=by ring
 rw [heq] at hscalar
 change _↔ (∀ r,L < c r)∨V > ∑ r,max (c r) L
 rw [← hscalar]
 constructor
 ·rintro ⟨Q,hQ,hlive,hcan⟩
  obtain ⟨hc,_,_,hwlc,hs⟩:=hcan
  have hwater:Q.z18 v= W.z18 v:=Q.z320 W v hlive
  have hvalues:∀ r,Q.z3 v r= Q.fluid r+c r:=by
   intro r
   rw [z3,hs r,hlive]
  refine ⟨Q.fluid,(fun r => hQ.1.z43 r (hc ▸ Finset.mem_univ r)),?_,?_⟩
  ·have htotal:=Q.z466 v hQ.1
   rw [hc,hlive,← W.z466 v hW] at htotal
   simp_rw [hvalues] at htotal
   rw [Finset.sum_add_distrib] at htotal
   change _= V - ∑ r,c r
   linarith
  ·intro r
   have hh:=hwlc r (hc ▸ Finset.mem_univ r)
   rw [hwater,hvalues] at hh
   change L < Q.fluid r+c r at hh
   change L < c r+Q.fluid r
   linarith
 ·rintro ⟨γ,hγ,hsum,hstrict⟩
  let Q:=W.z253 v ids k γ
  have hQ:Q.z6 v:=W.z1146 v hW ids hn hl k γ hγ hsum
  refine ⟨Q,hQ,rfl,rfl,hlen,hP,?_,?_⟩
  ·intro r hr
   have hv:=W.z620 v ids hn hl k γ r
   have hw:Q.z18 v= W.z18 v:=Q.z320 W v rfl
   change 7 / 9+Q.z18 v < Q.z3 v r
   rw [hw,hv]
   have hh:=hstrict r
   change L < γ r+c r
   linarith
  ·intro r
   exact W.z816 v ids hn hl k γ r
omit [DecidableEq C] in
theorem z870 (W:z1 Id C) (v:Id→ ℝ)
  (count k:ℕ) (hn:∀ e∈W.live,0≤ v e) (r:Fin k) :
  (∑ e∈z94
   (z4 (z30 v) (W.z52 count).live.toList) k r,z30 v e)=
    ∑ e∈z94 (z4 v W.live.toList) k r,v e:=by
 rw [z484 _ (z38 _ (Finset.nodup_toList _)),
  z484 _ (z38 _ (Finset.nodup_toList _))]
 change z10 (W.z52 count).live.toList (z30 v) r.val+
  z10 (W.z52 count).live.toList (z30 v) (k+r.val)+
  z10 (W.z52 count).live.toList (z30 v) (2*k+r.val)=_
 simp only [W.z585 v count hn]
 rfl
theorem z617 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) {k:ℕ} (hk:0 < k)
  (hP:(W.z5 v).card≤3*k) :
  (∃ Q:z1 (Id ⊕ₗ ℕ) (Fin k),
   Q.z6 (z30 v)∧
   Q.live=(W.z52 (3*k - W.live.card)).live∧Q.z70 (z30 v))↔
   (∀ r:Fin k,7 / 9+W.z18 v <
    ∑ e∈z94 (z4 v W.live.toList) k r,v e)∨
   (∑ c∈W.z0,W.z3 v c) >
    ∑ r:Fin k,max (∑ e∈z94 (z4 v W.live.toList) k r,v e)
     (7 / 9+W.z18 v):=by
 have hlen:3*k≤(W.z52 (3*k - W.live.card)).live.card:=by
  rw [z541]
  omega
 have hp:((W.z52 (3*k - W.live.card)).z5 (z30 v)).card≤3*k:=by
  rwa [z386]
 have h:=(W.z52 (3*k - W.live.card)).z1183 (z30 v)
  (W.z785 v _ hW) hk hlen hp
 simpa only [z531,z870 W v _ k hW.value_nonneg,
  z720,z276] using! h
theorem z1181 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) {k:ℕ} (hk:0 < k)
  (hc:W.z0.card= k) (hP:(W.z5 v).card≤3*k)
  (hwlc:W.WLC v)
  (hfirst:(∑ e∈z94 (z4 v W.live.toList) k ⟨0,hk⟩,v e)≤
   7 / 9+W.z18 v) :
  ∃ Q:z1 (Id ⊕ₗ ℕ) (Fin k),
   Q.z6 (z30 v)∧
   Q.live=(W.z52 (3*k - W.live.card)).live∧Q.z70 (z30 v):=by
 classical
 apply (W.z617 v hW hk hP).mpr
 right
 have hlow:∀ r:Fin k,
   (∑ e∈z94 (z4 v W.live.toList) k r,v e)≤7 / 9+W.z18 v:=by
  intro r
  exact (W.z1177 v hW.value_nonneg k (show (⟨0,hk⟩:Fin k)≤ r from Nat.zero_le _)).trans hfirst
 simp_rw [max_eq_right (hlow _)]
 have hne:W.z0.Nonempty:=Finset.card_pos.mp (hc ▸ hk)
 have hsum:=Finset.sum_lt_sum_of_nonempty hne hwlc
 simpa [hc,nsmul_eq_mul] using! hsum
noncomputable def canonicalize (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hk:0 < k):z1 (Id ⊕ₗ ℕ) (Fin k):=
 let P:=W.z52 (3*k - W.live.card)
 let vp:=z30 v
 let ids:=z4 vp P.live.toList
 let c:=fun r:Fin k => ∑ e∈z94 ids k r,vp e
 let L:=7 / 9+P.z18 vp
 let V:=∑ a∈P.z0,P.z3 vp a
 P.z253 vp ids k (z267 hk c L (V - ∑ r,c r))
theorem z873 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) {k:ℕ} (hk:0 < k)
  (hP:(W.z5 v).card≤3*k)
  (hcriterion :
   (∀ r:Fin k,7 / 9+W.z18 v <
    ∑ e∈z94 (z4 v W.live.toList) k r,v e)∨
   (∑ a∈W.z0,W.z3 v a) >
    ∑ r:Fin k,max (∑ e∈z94 (z4 v W.live.toList) k r,v e)
     (7 / 9+W.z18 v)) :
  let Q:=W.canonicalize v hk
  Q.z6 (z30 v)∧Q.z70 (z30 v)∧
   Q.live=(W.z52 (3*k - W.live.card)).live∧
   Q.registry= Q.live \ ((z4 (z30 v) Q.live.toList).take (3*k)).toFinset∧
   (∀ r,Q.deficits r= z481 (Q.z3 (z30 v) r))∧
   (∑ r:Fin k,Q.z3 (z30 v) r)=
    ∑ a∈W.z0,W.z3 v a:=by
 classical
 let P:=W.z52 (3*k - W.live.card)
 let vp:=z30 v
 let ids:=z4 vp P.live.toList
 let c:=fun r:Fin k => ∑ e∈z94 ids k r,vp e
 let L:=7 / 9+P.z18 vp
 let V:=∑ a∈P.z0,P.z3 vp a
 let γ:=z267 hk c L (V - ∑ r,c r)
 let Q:=P.z253 vp ids k γ
 have hPw:P.z28 vp:=W.z785 v _ hW
 have hn:ids.Nodup:=z38 _ (Finset.nodup_toList _)
 have hl:ids.toFinset= P.live:=by ext e; simp [ids]
 have hF:0≤ V - ∑ r,c r:=P.z872 vp hPw ids hn hl k
 have htest:(∀ r,L < c r)∨(∑ r,c r)+(V - ∑ r,c r) > ∑ r,max (c r) L:=by
  have heq:(∑ r,c r)+(V - ∑ r,c r)= V:=by ring
  rw [heq]
  simpa only [L,c,ids,V,P,vp,z531,
   z870 W v _ k hW.value_nonneg,
   z720,z276] using! hcriterion
 obtain ⟨hγ,hsum,hstrict⟩:=z1036 hk c L (V - ∑ r,c r) hF htest
 have hQ:Q.z6 vp:=P.z1146 vp hPw ids hn hl k γ hγ hsum
 change Q.z6 vp∧Q.z70 vp∧_
 refine ⟨hQ,?_,rfl,P.z1052 vp ids hn k γ,?_,?_⟩
 ·refine ⟨rfl,?_,?_,?_,?_⟩
  ·change 3*k≤ P.live.card
   simp only [P,z541]
   omega
  ·change (P.z5 vp).card≤3*k
   simpa only [P,vp,z386] using! hP
  ·intro r hr
   have hv:=P.z620 vp ids hn hl k γ r
   have hw:=Q.z320 P vp (show Q.live= P.live from rfl)
   rw [hv,hw]
   change L < γ r+c r
   have hh:=hstrict r
   change L < c r+γ r at hh
   linarith
  ·exact P.z816 vp ids hn hl k γ
 ·intro r
  change Q.deficits r= z481 (Q.z3 vp r)
  rw [P.z620 vp ids hn hl k γ r]
  rfl
 ·change (∑ r:Fin k,Q.z3 vp r)=_
  have htotal:=Q.z466 vp hQ.1
  change (∑ r:Fin k,Q.z3 vp r)=_ at htotal
  rw [htotal]
  change (∑ e∈P.live,vp e)=_
  rw [← P.z466 vp hPw]
  simp only [P,vp,z720,z276]
theorem z874 {ι:Type*} {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} (hk:0 < k)
  {w:z9 ι (Fin m)} {i:ι} {U:Finset (Fin m)}
  (hn:∀ e∈W.live,0≤ v e) (hv:W.z7 v w i U) :
  (W.canonicalize v hk).z7 (z30 v) w i U:=
 W.z572 v _ hn hv
@[simp] theorem z876 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hk:0 < k):(W.canonicalize v hk).z0.card= k:=by
 simp [canonicalize,z253]
theorem z875 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) {k:ℕ} (hk:0 < k)
  (hc:W.z0.card= k) (hP:(W.z5 v).card≤3*k)
  (hwlc:W.WLC v)
  (hfirst:(∑ e∈z94 (z4 v W.live.toList) k ⟨0,hk⟩,v e)≤
   7 / 9+W.z18 v) :
  (W.canonicalize v hk).z6 (z30 v)∧
   (W.canonicalize v hk).z70 (z30 v):=by
 have h:=W.z873 v hW hk hP
  ((W.z617 v hW hk hP).mp (W.z1181 v hW hk hc hP hwlc hfirst))
 exact ⟨h.1,h.2.1⟩
end z1
structure z37 (Id:Type*) where
 live:Finset Id
 solids:Finset Id
 fluid:ℝ
namespace z37
variable {Id C ι:Type*} [DecidableEq Id]
def registry (D:z37 Id):Finset Id:=D.live \ D.solids
noncomputable def pebbles (D:z37 Id) (v:Id→ ℝ):Finset Id:=by
 classical
 exact D.live.filter (z1.IsPebble v)
noncomputable def z173 (D:z37 Id) (v:Id→ ℝ):Finset Id:=by
 classical
 exact D.solids.filter (fun e => 0 < v e)
structure z6 (D:z37 Id) (v:Id→ ℝ):Prop where
 solid_live:D.solids⊆D.live
 value_nonneg:∀ e∈D.live,0≤ v e
 fluid_eq:D.fluid=∑ e∈D.registry,v e
def z323 (D:z37 Id) (v:Id→ ℝ):Prop:=
 (∀ e∈D.live,z1.IsPebble v e→ e∈D.solids)∧
  (∀ e∈D.live,v e < (4 / 27:ℝ)→ e∉D.solids)
noncomputable def z66 (W:z1 Id C):z37 Id where
 live:=W.live
 solids:=W.live.filter (fun e => (W.location e).isSome)
 fluid:=∑ c∈W.z0,W.fluid c
@[simp] theorem z1587 (W:z1 Id C) :
  (z66 W).registry= W.registry:=by
 ext e
 cases h:W.location e <;> simp [registry,z66,z1.registry,h]
theorem z1148 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v):(z66 W).z6 v:=by
 exact ⟨Finset.filter_subset _ _,hW.value_nonneg,by
  simpa only [z1587] using! hW.fluid_sum_eq⟩
omit [DecidableEq Id] in
theorem z1074 (W:z1 Id C) (v:Id→ ℝ)
  (hpebbles:∀ e∈W.live,z1.IsPebble v e→ ∃ c,W.location e= some c)
  (hwater:∀ e∈W.live,v e < (4 / 27:ℝ)→ W.location e= none) :
  (z66 W).z323 v:=by
 constructor
 ·intro e he hp
  obtain ⟨c,hc⟩:=hpebbles e he hp
  have he':e∈W.live:=he
  simp [z66,he',hc]
 ·intro e he hw
  simp [z66,hwater e he hw]
theorem z43 (D:z37 Id) (v:Id→ ℝ) (hD:D.z6 v):0≤ D.fluid:=by
 rw [hD.fluid_eq]
 exact Finset.sum_nonneg (fun e he => hD.value_nonneg e (Finset.mem_sdiff.mp he).1)
noncomputable def delete (D:z37 Id) (v:Id→ ℝ) (T:Finset Id):z37 Id where
 live:=D.live \ T
 solids:=D.solids \ T
 fluid:=D.fluid - ∑ e∈D.registry ∩ T,v e
@[simp] theorem z1586 (D:z37 Id) (v:Id→ ℝ) (T:Finset Id) :
  (D.delete v T).registry= D.registry \ T:=by
 ext e
 by_cases he:e∈T <;> simp [registry,delete,he]
theorem z1147 (D:z37 Id) (v:Id→ ℝ) (T:Finset Id)
  (hD:D.z6 v):(D.delete v T).z6 v:=by
 refine ⟨?_,?_,?_⟩
 ·intro e he
  exact Finset.mem_sdiff.mpr ⟨hD.solid_live (Finset.mem_sdiff.mp he).1,
   (Finset.mem_sdiff.mp he).2⟩
 ·intro e he
  exact hD.value_nonneg e (Finset.mem_sdiff.mp he).1
 ·have hs:=Finset.sum_sdiff (f:=v) (Finset.inter_subset_left:D.registry ∩ T⊆D.registry)
  rw [Finset.sdiff_inter_self_left] at hs
  change D.fluid - _=_
  rw [hD.fluid_eq,z1586]
  linarith
theorem z1073 (D:z37 Id) (v:Id→ ℝ) (T:Finset Id)
  (hD:D.z323 v):(D.delete v T).z323 v:=by
 constructor
 ·intro e he hp
  exact Finset.mem_sdiff.mpr ⟨hD.1 e (Finset.mem_sdiff.mp he).1 hp,(Finset.mem_sdiff.mp he).2⟩
 ·intro e he hp hs
  exact hD.2 e (Finset.mem_sdiff.mp he).1 hp (Finset.mem_sdiff.mp hs).1
@[simp] theorem z1532 (D:z37 Id) (v:Id→ ℝ) (T:Finset Id) :
  (D.delete v T).pebbles v= D.pebbles v \ T:=by
 classical
 ext e
 simp [pebbles,delete,and_assoc,and_comm]
@[simp] theorem z1539 (D:z37 Id) (v:Id→ ℝ) (T:Finset Id) :
  (D.delete v T).z173 v= D.z173 v \ T:=by
 classical
 ext e
 simp [z173,delete,and_assoc,and_comm]
theorem z1034 (D:z37 Id) (v:Id→ ℝ) (T:Finset Id)
  (hT:T⊆D.live) :
  ((D.delete v T).pebbles v).card=(D.pebbles v).card - (T.filter (z1.IsPebble v)).card:=by
 classical
 have hi:D.pebbles v ∩ T= T.filter (z1.IsPebble v):=by
  ext e
  simp only [Finset.mem_inter,pebbles,Finset.mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hT h.1,h.2⟩,h.1⟩⟩
 rw [z1532,Finset.card_sdiff,Finset.inter_comm T,hi]
theorem z1039 (D:z37 Id) (v:Id→ ℝ) (T:Finset Id) :
  (D.z173 v).card - T.card≤((D.delete v T).z173 v).card:=by
 rw [z1539,Finset.card_sdiff]
 exact Nat.sub_le_sub_left (Finset.card_le_card Finset.inter_subset_left) _
end z37
namespace z37
variable {Id C ι:Type*} [LinearOrder Id] {m:ℕ}
def z7 (D:z37 Id) (v:Id→ ℝ) (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)):Prop:=
 ∀ r,z10 D.live.toList v r≤ z29 (z17 U) (w.weight i) r
def z102 (D:z37 Id) (v:Id→ ℝ) (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (k:ℕ):Prop:=
 D.z6 v∧D.z323 v∧D.z7 v w i U∧
  3*k≤(D.pebbles v).card∧4*k≤(D.z173 v).card
theorem z881 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m)) (k:ℕ)
  (hW:W.z28 v) (hvalid:W.z7 v w i U)
  (hp:∀ e∈W.live,z1.IsPebble v e→ ∃ c,W.location e= some c)
  (ht:∀ e∈W.live,v e < (4 / 27:ℝ)→ W.location e= none)
  (hP:3*k≤(W.z5 v).card)
  (hS:4*k≤((z66 W).z173 v).card) :
  (z66 W).z102 v w i U k:=
 ⟨z1148 W v hW,z1074 W v hp ht,hvalid,hP,hS⟩
theorem z973 [DecidableEq ι] (D:z37 Id) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (T:Finset Id) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hv:D.z7 v w i U)
  (cert:z83 (z17 U) (z4 v D.live.toList)
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈T))) :
  (D.delete v T).z7 v w i nextU:=by
 rw [step.next_goods]
 exact z1046 w i U (z27 U step.ranks)
  D.live T v ho hn hv cert
end z37
namespace z37
variable {Id ι:Type*} [LinearOrder Id] {m:ℕ}
private def z1123 (D:z37 Id):z1 Id Unit:=
 ⟨∅,D.live,fun _ => none,fun _ => 0,fun _ => []⟩
theorem z771 (D:z37 Id) (v:Id→ ℝ) (e:Id) (he:e∈D.live) :
  z1.IsPebble v e↔
   (z4 v D.live.toList).idxOf e < (D.pebbles v).card:=
 (z1123 D).z64 v e he
theorem z209 (D:z37 Id) (v:Id→ ℝ) (r:ℕ)
  (hr:r < (D.pebbles v).card):(2 / 9:ℝ)≤ z10 D.live.toList v r:=by
 have hc:=(z1123 D).z995 v
 have hh:=(z1005 ((z4 v D.live.toList).map v)
  (z337 v D.live.toList) (by norm_num:(0:ℝ) < 2 / 9) r).mp
 have hc':(D.pebbles v).card=
   ((z4 v D.live.toList).map v).countP (fun x => decide ((2 / 9:ℝ)≤ x)):=hc
 have hh':=hh (by simpa only [← hc'] using! hr)
 simpa only [z10,z501] using! hh'
theorem z271 (D:z37 Id) (v:Id→ ℝ) (e:Id)
  (he:e∈D.live) (r:ℕ) (hr:r≤(z4 v D.live.toList).idxOf e) :
  v e≤ z10 D.live.toList v r:=by
 let ids:=z4 v D.live.toList
 have hm:e∈ids:=by simp [ids,he]
 have hs:=List.idxOf_lt_length_of_mem hm
 have hrl:r < ids.length:=lt_of_le_of_lt hr hs
 letI:Std.Refl (z86 v):=⟨fun _ => Or.inr ⟨rfl,le_rfl⟩⟩
 have hrel:=(z155 v D.live.toList).rel_get_of_le
  (a:=⟨r,hrl⟩) (b:=⟨ids.idxOf e,hs⟩) hr
 have hval:=z244 hrel
 have hval':v ids[ids.idxOf e]≤ v ids[r]:=hval
 rw [List.getElem_idxOf hs] at hval'
 change v e≤ z29 ids v r
 simpa only [z29,List.getElem?_eq_getElem hrl,Option.map_some,Option.getD_some] using! hval'
theorem z670 (D:z37 Id) (v:Id→ ℝ) (hD:D.z6 v) :
  (D.z173 v).card≤ D.live.card:=
 Finset.card_le_card (Finset.Subset.trans (Finset.filter_subset _ _) hD.solid_live)
theorem z1309 (D:z37 Id) (v:Id→ ℝ)
  (hD:D.z6 v) (hrep:D.z323 v)
  (hcount:(D.pebbles v).card < (D.z173 v).card) :
  ∃ e∈D.solids,e∈D.live∧(4 / 27:ℝ)≤ v e∧¬ z1.IsPebble v e:=by
 classical
 have hex:∃ e∈D.z173 v,e∉D.pebbles v:=by
  by_contra h
  push_neg at h
  exact not_le_of_gt hcount (Finset.card_le_card h)
 obtain ⟨e,he,hp⟩:=hex
 obtain ⟨hes,hev⟩:=Finset.mem_filter.mp he
 have hel:=hD.solid_live hes
 refine ⟨e,hes,hel,?_,?_⟩
 ·by_contra hn
  exact hrep.2 e hel (lt_of_not_ge hn) hes
 ·intro hep
  exact hp (Finset.mem_filter.mpr ⟨hel,hep⟩)
theorem z935 (D:z37 Id) (v:Id→ ℝ)
  (hD:D.z6 v) (hrep:D.z323 v)
  (hcount:(D.pebbles v).card < (D.z173 v).card) :
  (4 / 27:ℝ)≤ z10 D.live.toList v (D.pebbles v).card:=by
 obtain ⟨e,_,hel,hval,hp⟩:=D.z1309 v hD hrep hcount
 have hr:(D.pebbles v).card≤(z4 v D.live.toList).idxOf e:=by
  exact Nat.le_of_not_gt (fun h => hp ((D.z771 v e hel).mpr h))
 exact hval.trans (D.z271 v e hel _ hr)
theorem z1562 (D:z37 Id) (v:Id→ ℝ) (k:ℕ)
  (hk:0 < k) (hD:D.z6 v) (hS:4*k≤(D.z173 v).card) :
  3*k+1≤(z4 v D.live.toList).length:=by
 have hl:=D.z670 v hD
 simp only [z85,Finset.length_toList]
 omega
theorem z1564 (D:z37 Id) (v:Id→ ℝ) (k:ℕ)
  (hk:0 < k) (hD:D.z6 v) (hrep:D.z323 v)
  (hP:3*k≤(D.pebbles v).card) (hS:4*k≤(D.z173 v).card) :
  (7 / 9:ℝ) < ((z12 k .r3).map (z10 D.live.toList v)).sum:=by
 have h₁:=D.z209 v (3*k - 3) (by omega)
 have h₂:=D.z209 v (3*k - 2) (by omega)
 have h₃:=D.z209 v (3*k - 1) (by omega)
 simp only [z12,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
 by_cases heq:(D.pebbles v).card=3*k
 ·have h₄:=D.z935 v hD hrep (by omega)
  rw [heq] at h₄
  linarith
 ·have h₄:=D.z209 v (3*k) (by omega)
  linarith
theorem z518 (D:z37 Id) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι) (U:Finset (Fin m)) (k:ℕ)
  (hk:0 < k) (hα:α i=1) (hD:D.z102 v w i U k) :
  z36 w α i (z22 (z17 U) (z12 k .r3)):=by
 have hgt:=D.z1564 v k hk hD.1 hD.2.1 hD.2.2.2.1 hD.2.2.2.2
 have hle:((z12 k .r3).map (z10 D.live.toList v)).sum≤
   ((z12 k .r3).map (z29 (z17 U) (w.weight i))).sum:=by
  have sumle (rs:List ℕ):(rs.map (z10 D.live.toList v)).sum≤
    (rs.map (z29 (z17 U) (w.weight i))).sum:=by
   induction rs with
   | nil => simp
   | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (hD.2.2.1 r) ih
  exact sumle _
 change (7 / 9:ℝ)*α i≤ w.toValuation.val i (z27 U (z12 k .r3))
 rw [hα,mul_one,z316 w i U _ (z347 hk .r3)]
 exact hgt.le.trans hle
end z37
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
def z124 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 (¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card))∧
 (¬ z41 A.toList (z17 U) (z36 w α) (z109 A.card))
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z485 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z6 v) (hc:W.z0.card= A.card)
  (hv:W.z7 v w i U) (hP:(W.z5 v).card≤3*A.card)
  (hwlc:W.WLC v) (hbag:z124 w α A U) :
  let V:=W.canonicalize v (Finset.card_pos.mpr ⟨i,hi⟩)
  V.z6 (z30 v)∧V.z70 (z30 v)∧
   V.z7 (z30 v) w i U∧V.z0.card= A.card:=by
 have hk:=Finset.card_pos.mpr ⟨i,hi⟩
 have hs:=W.z710 v w α i A U hi hα hv hbag.2
 have hfirst:(∑ e∈z94 (z4 v W.live.toList) A.card ⟨0,hk⟩,v e)≤
   7/9+W.z18 v:=by
  rw [z484 _ (z38 _ W.live.nodup_toList)]
  simp only [Nat.add_zero]
  simp only [z109,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hs
  have hn:=W.z175 v
  change z29 (z4 v W.live.toList) v 0+
   z29 (z4 v W.live.toList) v A.card+
   z29 (z4 v W.live.toList) v (2*A.card)≤_
  change z29 (z4 v W.live.toList) v 0+
   (z29 (z4 v W.live.toList) v A.card+
   (z29 (z4 v W.live.toList) v (2*A.card)+0)) < _ at hs
  linarith
 have hp:=W.z875 v hW.1 hk hc hP hwlc hfirst
 exact ⟨hp.1,hp.2,W.z874 v hk hW.1.value_nonneg hv,
  W.z876 v hk⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
noncomputable def z128:List ℝ→ ℝ
 | [a,b] => max a b
 | _ => 0
theorem z698 (entries:List ℝ)
  (oldValue gain entry:ℝ) (hr:z141 entries oldValue)
  (he:entry∈entries) (hg:entry≤ gain) :
  (z34 entries (oldValue+gain)).length < entries.length:=by
 classical
 let s:=entries.toFinset
 have hs:s.Nonempty:=⟨entry,by simpa [s] using! he⟩
 let a:=s.min' hs
 have ha:a∈entries:=by simpa [s] using! Finset.min'_mem s hs
 have ham:∀ x∈entries,a≤ x:=by
  intro x hx
  exact Finset.min'_le s x (by simpa [s] using! hx)
 exact z853 entries oldValue gain a hr ha ham ((ham entry he).trans hg)
theorem z679 (entries:List ℝ) (oldValue:ℝ)
  (hr:z141 entries oldValue) (hlen:entries.length≤2)
  (hdef:entries.sum≤(1/9:ℝ))
  (hsingle:entries.length≤1→ entries.sum < (2/27:ℝ)) :
  0≤ z128 entries∧
   z128 entries≤ entries.sum∧
   entries.sum - z128 entries < (2/27:ℝ):=by
 cases entries with
 | nil => norm_num [z128]
 | cons a entries =>
  cases entries with
  | nil =>
   have ha:=hr.1 a (by simp)
   have hs:=hsingle (by simp)
   simp only [List.sum_cons,List.sum_nil,add_zero] at hs
   simp only [z128,List.sum_cons,List.sum_nil,add_zero,sub_zero]
   exact ⟨le_rfl,ha.le,hs⟩
  | cons b entries =>
   cases entries with
   | cons c entries => simp only [List.length_cons] at hlen; omega
   | nil =>
    have ha:=hr.1 a (by simp)
    have hb:=hr.1 b (by simp)
    simp only [List.sum_cons,List.sum_nil,add_zero] at hdef ⊢
    change 0≤ max a b∧max a b≤ a+b∧a+b-max a b < 2/27
    have hmaxa:=le_max_left a b
    have hmaxb:=le_max_right a b
    refine ⟨ha.le.trans hmaxa,max_le (by linarith) (by linarith),?_⟩
    linarith
theorem z1592 (entries:List ℝ) (oldValue:ℝ)
  (hr:z141 entries oldValue) (hlen:entries.length≤2) :
  (z34 entries (oldValue+z128 entries)).length≤1:=by
 cases entries with
 | nil =>
  have hh:=z227 [] oldValue 0 hr le_rfl
  simp only [List.length_nil,add_zero] at hh
  simpa only [z128,add_zero] using! hh.trans (show 0≤1 by omega)
 | cons a entries =>
  cases entries with
  | nil =>
   simpa [z128] using! z227 [a] oldValue 0 hr le_rfl
  | cons b entries =>
   cases entries with
   | cons c entries => simp only [List.length_cons] at hlen; omega
   | nil =>
    have hh:=z698 [a,b] oldValue (max a b) a
     hr (by simp) (le_max_left _ _)
    simpa only [z128,List.length_cons,List.length_nil] using! Nat.le_of_lt_succ hh
theorem z1591 (entries:List ℝ) (oldValue loss returned:ℝ)
  (hr:z141 entries oldValue) (hloss:0≤ loss) (hreturn:loss≤ returned) :
  (z34 (z34 entries (oldValue-loss))
   (oldValue-loss+returned)).length≤ entries.length:=by
 let interim:=z34 entries (oldValue-loss)
 have hi:z141 interim (oldValue-loss):=z428 _ _ hr.1
 rcases z468 entries oldValue loss hr hloss with heq | ⟨extra,_,hextra,heq⟩
 ·have hh:=z227 interim (oldValue-loss) returned hi
   (hloss.trans hreturn)
  simpa only [interim,heq] using! hh
 ·have hem:extra∈interim:=by simp [interim,heq]
  have hh:=z698 interim (oldValue-loss) returned extra hi
   hem (hextra.trans hreturn)
  have hlen:interim.length= entries.length+1:=by simp [interim,heq]
  rw [hlen] at hh
  exact Nat.le_of_lt_succ hh
theorem z192 (entries:List ℝ) (oldValue gain cap:ℝ)
  (hr:z141 entries oldValue) (hg:0≤ gain)
  (hcap:∀ e∈entries,e < cap) :
  ∀ e∈z34 entries (oldValue+gain),e < cap:=by
 obtain ⟨ordered,hp,kept,hk,hrel⟩:=z852 entries oldValue gain hr hg
 have hb:∀ e∈kept,e < cap:=fun e he => hcap e (hp.mem_iff.mp (hk.subset he))
 have bound {xs ys:List ℝ} (h:List.Forall₂ (fun a b:ℝ => a≤ b) xs ys) :
   (∀ e∈ys,e < cap)→ ∀ e∈xs,e < cap:=by
  induction h with
  | nil => simp
  | @cons a b as bs hab hrel ih =>
   intro hb e he
   rcases List.mem_cons.mp he with rfl | he
   ·exact hab.trans_lt (hb b (by simp))
   ·exact ih (fun e he => hb e (List.mem_cons_of_mem _ he)) e he
 exact bound hrel hb
theorem z810 (entries:List ℝ) (oldValue loss returned cap:ℝ)
  (hr:z141 entries oldValue) (hloss:0≤ loss) (hlcap:loss < cap)
  (hreturn:0≤ returned) (hcap:∀ e∈entries,e < cap) :
  ∀ e∈z34 (z34 entries (oldValue-loss))
   (oldValue-loss+returned),e < cap:=by
 apply z192 _ _ _ cap (z428 _ _ hr.1) hreturn
 rcases z468 entries oldValue loss hr hloss with heq | ⟨extra,_,hextra,heq⟩
 ·simpa only [heq] using! hcap
 ·rw [heq]
  intro e he
  rcases List.mem_append.mp he with he | he
  ·exact hcap e he
  ·have heq:e= extra:=by simpa using! he
   exact heq ▸ hextra.trans_lt hlcap
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z400 (W:z1 Id C) {X Y:C} {a b:Id}
  (hXY:X≠Y) (ha:a∈W.solids X) (hb:b∈W.solids Y) :
  a≠b∧W.solids X ∩ {a,b}={a}∧W.solids Y ∩ {a,b}={b}∧
   W.solids X \ {a,b}=(W.solids X).erase a∧
   W.solids Y \ {a,b}=(W.solids Y).erase b:=by
 have hab:a≠b:=by intro he; subst b; exact Finset.disjoint_left.mp (W.z35 hXY) ha hb
 have haY:a∉W.solids Y:=fun h => Finset.disjoint_left.mp (W.z35 hXY) ha h
 have hbX:b∉W.solids X:=fun h => Finset.disjoint_left.mp (W.z35 hXY) h hb
 refine ⟨hab,?_,?_,?_,?_⟩ <;> ext e <;> simp only [Finset.mem_inter,Finset.mem_insert,
  Finset.mem_singleton,Finset.mem_sdiff,Finset.mem_erase] <;> aesop
theorem z310 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a b:Id)
  (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.pebbles v X) (hb:b∈W.pebbles v Y) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  V.z3 v Y= W.z3 v X+W.z3 v Y - v a - v b∧
   V.z2 v Y+2= W.z2 v X+W.z2 v Y:=by
 classical
 have has:=(Finset.mem_filter.mp ha).1
 have hbs:=(Finset.mem_filter.mp hb).1
 obtain ⟨_,_,hiy,hdx,hdy⟩:=W.z400 hXY has hbs
 let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 constructor
 ·rw [W.z331 v X Y {a,b} hY hXY,hiy,hdx,Finset.sum_singleton]
  have hs:=Finset.sum_erase_add (s:=W.solids X) v has
  unfold z3
  linarith
 ·have hs:=W.z277 v X Y {a,b} hY hXY
  rw [hdx,hdy] at hs
  have hp:V.pebbles v Y=(W.pebbles v Y).erase b ∪ (W.pebbles v X).erase a:=by
   unfold pebbles
   rw [hs,Finset.filter_union,Finset.filter_erase,Finset.filter_erase]
  have hd:Disjoint ((W.pebbles v Y).erase b) ((W.pebbles v X).erase a):=
   (W.z35 hXY.symm).mono
    ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
    ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
  have hcard:=congrArg Finset.card hp
  rw [Finset.card_union_of_disjoint hd] at hcard
  have hca:=Finset.card_erase_add_one ha
  have hcb:=Finset.card_erase_add_one hb
  change (V.pebbles v Y).card+2=(W.pebbles v X).card+(W.pebbles v Y).card
  omega
structure z55 (W Q:z1 Id C) (v:Id→ ℝ) (X:C):Prop where
 z0:Q.z0= W.z0
 live:Q.live= W.live
 registry:Q.registry= W.registry
 values:∀ c,Q.z3 v c= W.z3 v c
 lists:∀ c∈W.z0,Q.deficits c= W.deficits c
 outsideFluid:∀ c,c≠X→ W.fluid c≤ Q.fluid c
 pebbleCounts:∀ c,Q.z2 v c= W.z2 v c
 nonpebbleLocations:∀ e,¬ IsPebble v e→ Q.location e= W.location e
 materialized:∀ S,W.z49 S→ Q.z49 S
 protection:∀ c,c≠X→ ∀ τ,W.z20 v c τ→ Q.z20 v c τ
theorem z55.refl (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  W.z55 W v X:=
 ⟨rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => le_rfl,
  fun _ => rfl,fun _ _ => rfl,fun _ h => h,fun _ _ _ h => h⟩
theorem z55.trans {W Q R:z1 Id C} {v:Id→ ℝ} {X:C}
  (hWQ:W.z55 Q v X) (hQR:Q.z55 R v X) :
  W.z55 R v X where
 z0:=hQR.z0.trans hWQ.z0
 live:=hQR.live.trans hWQ.live
 registry:=hQR.registry.trans hWQ.registry
 values c:=(hQR.values c).trans (hWQ.values c)
 lists c hc:=(hQR.lists c (hWQ.z0 ▸ hc)).trans (hWQ.lists c hc)
 outsideFluid c hc:=(hWQ.outsideFluid c hc).trans (hQR.outsideFluid c hc)
 pebbleCounts c:=(hQR.pebbleCounts c).trans (hWQ.pebbleCounts c)
 nonpebbleLocations e he:=(hQR.nonpebbleLocations e he).trans (hWQ.nonpebbleLocations e he)
 materialized S hs:=hQR.materialized S (hWQ.materialized S hs)
 protection c hc τ hp:=hQR.protection c hc τ (hWQ.protection c hc τ hp)
theorem z716 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {q t:Id} (hXY:X≠Y) (hq:q∈W.solids X) (ht:t∈W.solids Y)
  (c:C):(W.exchange v X Y {q} {t} (v t - v q)).z3 v c= W.z3 v c:=by
 have hq':({q}:Finset Id)⊆W.solids X:=Finset.singleton_subset_iff.mpr hq
 have ht':({t}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr ht
 rw [z254]
 by_cases hcX:c= X
 ·subst c
  rw [W.z327 v X Y {q} {t} _ hXY hq' ht']
  simp
  ring
 ·by_cases hcY:c= Y
  ·subst c
   rw [W.z262 v X Y {q} {t} _ hXY hq' ht']
   simp
  ·exact W.z255 v X Y {q} {t} _ c hcX hcY hq' ht'
private theorem z880 (S:Finset Id) (v:Id→ ℝ) {q t:Id}
  (hq:q∈S) (ht:t∉S) (hpq:IsPebble v q) (hpt:IsPebble v t) :
  ((insert t (S.erase q)).filter (IsPebble v)).card=(S.filter (IsPebble v)).card:=by
 classical
 rw [Finset.filter_insert,if_pos hpt,Finset.filter_erase]
 rw [Finset.card_insert_of_notMem (by simp [ht]),Finset.card_erase_of_mem (by simp [hq,hpq])]
 have hp:0 < (S.filter (IsPebble v)).card:=Finset.card_pos.mpr ⟨q,by simp [hq,hpq]⟩
 omega
theorem z515 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {q t:Id} (hXY:X≠Y) (hq:q∈W.solids X) (ht:t∈W.solids Y)
  (hpq:IsPebble v q) (hpt:IsPebble v t) (c:C) :
  (W.exchange v X Y {q} {t} (v t - v q)).z2 v c= W.z2 v c:=by
 classical
 have hq':({q}:Finset Id)⊆W.solids X:=Finset.singleton_subset_iff.mpr hq
 have ht':({t}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr ht
 have htX:t∉W.solids X:=fun h => Finset.disjoint_left.mp (W.z35 hXY) h ht
 have hqY:q∉W.solids Y:=fun h => Finset.disjoint_left.mp (W.z35 hXY) hq h
 unfold z2 pebbles
 rw [z111]
 by_cases hcX:c= X
 ·subst c
  rw [W.z203 X Y {q} {t} _ hXY hq' ht']
  simpa [Finset.sdiff_singleton_eq_erase,Finset.union_singleton] using!
   z880 (W.solids X) v hq htX hpq hpt
 ·by_cases hcY:c= Y
  ·subst c
   rw [W.z204 X Y {q} {t} _ hXY hq' ht']
   simpa [Finset.sdiff_singleton_eq_erase,Finset.union_singleton] using!
    z880 (W.solids Y) v ht hqY hpt hpq
  ·rw [W.z153 X Y {q} {t} _ c hcX hcY hq' ht']
theorem z360 (W:z1 Id C) (v:Id→ ℝ)
  {X Y:C} {q t:Id} (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hq:q∈W.solids X) (ht:t∈W.solids Y)
  (hpq:IsPebble v q) (hpt:IsPebble v t)
  (hv:v q≤ v t) (hfund:v t - v q≤ W.fluid X) :
  (W.exchange v X Y {q} {t} (v t - v q)).z6 v∧
   W.z55 (W.exchange v X Y {q} {t} (v t - v q)) v X:=by
 have hq':({q}:Finset Id)⊆W.solids X:=Finset.singleton_subset_iff.mpr hq
 have ht':({t}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr ht
 have hzero:0≤ v t - v q:=sub_nonneg.mpr hv
 refine ⟨W.z239 v X Y {q} {t} _ hW hX hY hXY hq' ht' hfund
  (by linarith [hW.1.z43 Y hY]),?_⟩
 refine ⟨rfl,rfl,W.z215 v X Y {q} {t} _ hq' ht',
  W.z716 v hXY hq ht,?_,?_,
  W.z515 v hXY hq ht hpq hpt,?_,?_,?_⟩
 ·intro c hc
  exact W.z439 v X Y {q} {t} _ c hc hW.2
   (W.z716 v hXY hq ht c)
 ·intro c hc
  rw [z163]
  by_cases hcY:c= Y
  ·subst c
   rw [W.z164 X Y {q} {t} _ hXY]
   linarith
  ·rw [W.z196 X Y {q} {t} _ c hc hcY]
 ·intro e he
  exact W.z998 v X Y (v t - v q) hpt hpq he
 ·intro S hs
  exact W.z567 v X Y {q} {t} _ S hs
 ·intro c hc τ hp
  by_cases hcY:c= Y
  ·subst c
   exact W.z1353 v hp hXY ht hq hpt hpq hv
  ·unfold z20 at*
   rw [z111,W.z153 X Y {q} {t} _ c hc hcY hq' ht',
    z163,W.z196 X Y {q} {t} _ c hc hcY]
   exact hp
def z429 (W:z1 Id C) (v:Id→ ℝ) (C₀:C) :
  List (Id × Id)→ Prop
 | [] => True
 | p ::ps => W.z429 v C₀ ps∧
   ∀ Y,(W.gather v C₀ ps).location p.2= some Y→ Y≠C₀→
    IsPebble v p.1∧IsPebble v p.2
theorem z944 (W:z1 Id C) (v:Id→ ℝ) (C₀:C)
  (ps:List (Id × Id)) (hp:∀ p∈ps,IsPebble v p.1∧IsPebble v p.2) :
  W.z429 v C₀ ps:=by
 induction ps with
 | nil => trivial
 | cons p ps ih =>
  exact ⟨ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)),
   fun _ _ _ => hp p List.mem_cons_self⟩
theorem z948 (W:z1 Id C) (v:Id→ ℝ)
  (C₀:C) (q t:Id) (hq:q∈W.solids C₀) (ht:W.z49 {t})
  (hgain:v t≤ v q)
  (hpebble:∀ Y,W.location t= some Y→ Y≠C₀→ IsPebble v q∧IsPebble v t)
  {c:C} (hc:c≠C₀) {τ:ℝ} (hp:W.z20 v c τ) :
  (W.z72 v C₀ q t).z20 v c τ:=by
 obtain ⟨hlive,Y,hloc⟩:=ht t (by simp)
 by_cases hYC:Y= C₀
 ·simpa [z72,hloc,hYC] using! hp
 ·simp only [z72,hloc,if_neg hYC]
  have hts:t∈W.solids Y:=(z8 W Y t).mpr ⟨hlive,hloc⟩
  by_cases hcY:c= Y
  ·subst c
   obtain ⟨hpq,hpt⟩:=hpebble Y hloc hYC
   exact W.z1354 v hp (Ne.symm hYC) hts hq hpt hpq hgain
  ·unfold z20 at hp ⊢
   rw [z111,z163,
    W.z153 C₀ Y {q} {t} 0 c hc hcY
     (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_subset_iff.mpr hts),
    W.z196 C₀ Y {q} {t} 0 c hc hcY]
   exact hp
structure z113 (W Q:z1 Id C) (v:Id→ ℝ) (X:C):Prop where
 z0:Q.z0= W.z0
 live:Q.live= W.live
 registry:Q.registry= W.registry
 fluid:Q.fluid= W.fluid
 gain:∀ c,c≠X→ W.z3 v c≤ Q.z3 v c
 z245:∀ c∈W.z0,c≠X→ (Q.deficits c).length≤(W.deficits c).length
 entries_lt:∀ c∈W.z0,c≠X→ ∀ bound,
  (∀ d∈W.deficits c,d < bound)→ ∀ d∈Q.deficits c,d < bound
 pebbleCounts:∀ c,Q.z2 v c= W.z2 v c
 nonpebbleLocations:∀ e,¬ IsPebble v e→ Q.location e= W.location e
 materialized:∀ S,W.z49 S→ Q.z49 S
 protection:∀ c,c≠X→ ∀ τ,W.z20 v c τ→ Q.z20 v c τ
theorem z113.refl (W:z1 Id C) (v:Id→ ℝ) (X:C) :
  W.z113 W v X:=
 ⟨rfl,rfl,rfl,rfl,fun _ _ => le_rfl,fun _ _ _ => le_rfl,
  fun _ _ _ _ h => h,fun _ => rfl,fun _ _ => rfl,fun _ h => h,fun _ _ _ h => h⟩
theorem z113.trans {W Q R:z1 Id C} {v:Id→ ℝ} {X:C}
  (h:W.z113 Q v X) (h':Q.z113 R v X) :
  W.z113 R v X where
 z0:=h'.z0.trans h.z0
 live:=h'.live.trans h.live
 registry:=h'.registry.trans h.registry
 fluid:=h'.fluid.trans h.fluid
 gain c hc:=(h.gain c hc).trans (h'.gain c hc)
 z245 c hc hn:=(h'.z245 c (h.z0 ▸ hc) hn).trans (h.z245 c hc hn)
 entries_lt c hc hn bound hb:=h'.entries_lt c (h.z0 ▸ hc) hn bound (h.entries_lt c hc hn bound hb)
 pebbleCounts c:=(h'.pebbleCounts c).trans (h.pebbleCounts c)
 nonpebbleLocations e he:=(h'.nonpebbleLocations e he).trans (h.nonpebbleLocations e he)
 materialized S hs:=h'.materialized S (h.materialized S hs)
 protection c hc τ hp:=h'.protection c hc τ (h.protection c hc τ hp)
theorem z727 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (q t:Id) (hW:W.z6 v) (c:C) (hc:c∈W.z0) :
  (W.z72 v X q t).deficits c=
   z34 (W.deficits c) ((W.z72 v X q t).z3 v c):=by
 have hsame:=(z319 (W.deficits c) (W.z3 v c)
  (W.z3 v c) (hW.2 c hc)).2.2.2 rfl
 unfold z72
 split
 ·exact hsame.symm
 ·split
  ·exact hsame.symm
  ·rfl
theorem z1343 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (q t:Id) (hW:W.z6 v)
  (hq:q∈W.solids X) (ht:W.z49 {t}) (hgain:v t≤ v q)
  (hp:∀ Y,W.location t= some Y→ Y≠X→ IsPebble v q∧IsPebble v t) :
  W.z113 (W.z72 v X q t) v X:=by
 classical
 obtain ⟨htL,Y,hY⟩:=ht t (by simp)
 by_cases hYX:Y= X
 ·simp only [z72,hY,if_pos hYX]
  exact z113.refl W v X
 ·have hXY:=Ne.symm hYX
  have htY:t∈W.solids Y:=(z8 W Y t).mpr ⟨htL,hY⟩
  have hqs:({q}:Finset Id)⊆W.solids X:=Finset.singleton_subset_iff.mpr hq
  have hts:({t}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr htY
  obtain ⟨hpq,hpt⟩:=hp Y hY hYX
  have hge:=W.z751 v X q t hq ht hgain
  refine ⟨W.z719 v X q t,W.z773 v X q t,W.z1054 v X q t hq ht,?_,hge,?_,?_,?_,?_,?_,?_⟩
  ·funext c
   simp only [z72,hY,if_neg hYX,z163]
   by_cases hcX:c= X
   ·subst c; rw [W.z184 X Y {q} {t} 0 hXY]; simp
   ·by_cases hcY:c= Y
    ·subst c; rw [W.z164 X Y {q} {t} 0 hXY]; simp
    ·exact W.z196 X Y {q} {t} 0 c hcX hcY
  ·intro c hc hn
   rw [W.z727 v X q t hW c hc]
   have he:(W.z72 v X q t).z3 v c= W.z3 v c+
     ((W.z72 v X q t).z3 v c-W.z3 v c):=by ring
   rw [he]
   exact z227 _ _ _ (hW.2 c hc) (sub_nonneg.mpr (hge c hn))
  ·intro c hc hn bound hb
   rw [W.z727 v X q t hW c hc]
   have he:(W.z72 v X q t).z3 v c= W.z3 v c+
     ((W.z72 v X q t).z3 v c-W.z3 v c):=by ring
   rw [he]
   exact z192 _ _ _ bound (hW.2 c hc) (sub_nonneg.mpr (hge c hn)) hb
  ·intro c
   simp only [z72,hY,if_neg hYX]
   change (W.exchange v X Y {q} {t} (v t-v q)).z2 v c=_
   exact W.z515 v hXY hq htY hpq hpt c
  ·intro e he
   simp only [z72,hY,if_neg hYX]
   exact W.z998 v X Y 0 hpt hpq he
  ·intro S hs
   exact W.z1010 v X q t S hs
  ·intro c hc τ hh
   exact W.z948 v X q t hq ht hgain hp hc hh
theorem z945 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)) (hW:W.z6 v) (hX:X∈W.z0)
  (hcar:∀ p∈ps,p.1∈W.solids X)
  (htarget:∀ p∈ps,W.z49 {p.2})
  (hgain:∀ p∈ps,v p.2≤ v p.1)
  (hpairs:ps.Pairwise (fun p q => p.1≠q.1∧p.1≠q.2))
  (hpebbles:W.z429 v X ps) :
  W.z113 (W.gather v X ps) v X:=by
 induction ps with
 | nil => exact z113.refl W v X
 | cons p ps ih =>
  obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp hpairs
  obtain ⟨hptail,hphead⟩:=hpebbles
  have hct:=fun q hq => hcar q (List.mem_cons_of_mem _ hq)
  have htt:=fun q hq => htarget q (List.mem_cons_of_mem _ hq)
  have hgt:=fun q hq => hgain q (List.mem_cons_of_mem _ hq)
  have he:=ih hct htt hgt htail hptail
  have hGW:=(W.z643 v X ps hW hX hct htt hgt htail).1
  have hpq:=W.z496 v X ps p.1 (hcar p List.mem_cons_self)
   (fun q hq => (hhead q hq).1)
  have hpt:=W.z509 v X ps {p.2} (htarget p List.mem_cons_self)
  exact he.trans (z1343 _ v X p.1 p.2 hGW hpq hpt
   (hgain p List.mem_cons_self) hphead)
noncomputable def z354 (v:Id→ ℝ) (ps:List (Id × Id)):Finset Id:=by
 classical
 exact (ps.map Prod.snd).toFinset.filter (fun e => v e=0)
@[simp] theorem z511 (v:Id→ ℝ) (ps:List (Id × Id)) (e:Id) :
  e∈z354 v ps↔ (∃ p∈ps,p.2= e)∧v e=0:=by
 classical
 simp [z354]
noncomputable def z135 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)):z1 Id C:=
 W.z106 (z354 v ps) (fun _ => X)
omit [DecidableEq C] in
theorem z1127 (W:z1 Id C) (v:Id→ ℝ)
  (ps:List (Id × Id)) (hlive:∀ p∈ps,p.2∈W.live) :
  z354 v ps⊆W.live:=by
 intro e he
 obtain ⟨⟨p,hp,rfl⟩,_⟩:=(z511 v ps e).mp he
 exact hlive p hp
omit [DecidableEq C] in
@[simp] theorem z775 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)) (hlive:∀ p∈ps,p.2∈W.live) :
  (W.z135 v X ps).live= W.live:=
 W.z565 _ _ (W.z1127 v ps hlive)
@[simp] theorem z895 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)) (c:C) :
  (W.z135 v X ps).z3 v c= W.z3 v c:=by
 exact W.z622 v _ _ (fun e he => (z511 v ps e).mp he |>.2) c
noncomputable def z42 (γ:ℝ):ℝ:=min (13/27) (γ+2/9)
noncomputable def z187 (γ:ℝ):ℝ:=1/2-z42 γ
structure z78 (W:z1 Id C) (v:Id→ ℝ):Prop where
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 capacity:∀ c∈W.z0,W.z3 v c < 1→
  W.z2 v c+(W.deficits c).length≤4
 entry_lt:∀ c∈W.z0,∀ e∈W.deficits c,e < (2/27:ℝ)
 three_deficit:∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤(1/18:ℝ)
def z151 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ):Prop:=
 ∀ r,k≤ r→ γ < z10 W.live.toList v r→
  (5/18:ℝ) < z10 W.live.toList v r
structure z45 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 representation:W.z25 v
 pebbles_gt:2*k < (W.z5 v).card
 numerical:W.z78 v
 water_lt:W.z18 v < (1/27:ℝ)
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 largest_lt:z10 W.live.toList v 0 < (5/9:ℝ)
structure z32 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ):Prop where
 gamma_ge:(2/9:ℝ)≤γ
 representation:W.z25 v
 pebbles_gt:2*k < (W.z5 v).card
 numerical:W.z78 v
 water_lt:W.z18 v < (4/27:ℝ)
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ)
 largest_lt:z10 W.live.toList v 0 < 1-z42 γ
 two_deficit:∀ c∈W.z0,W.z2 v c=2→ z26 (W.z3 v c)≤(1/18:ℝ)
 three_deficit:∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤ z187 γ
 frontier:W.z151 v k γ
structure z108 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 z33:W.z56 v
 ice_solid:W.IceSolid v
 true_water:W.z48 v
 clean:∀ c∈W.z0,1≤ W.z3 v c
 pebbles_gt:2*k < (W.z5 v).card
 largest_lt:z10 W.live.toList v 0 < (5/9:ℝ)
 ice_nonempty:(W.liveIce v).Nonempty
structure z62 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 representation:W.z25 v
 clean:∀ c∈W.z0,1≤ W.z3 v c
 pebbles_gt:2*k < (W.z5 v).card
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 largest_lt:z10 W.live.toList v 0 < (13/27:ℝ)
 water_lt:W.z18 v < (2/9:ℝ)
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z90 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id):z1 Id C:=
 W.exchange v X Y ∅ {q} (v q-z128 (W.deficits X))
@[simp] theorem z298 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id):(W.z90 v X Y q).live= W.live:=rfl
@[simp] theorem z721 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id):(W.z90 v X Y q).z0= W.z0:=rfl
theorem z462 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (hXY:X≠Y) (hq:q∈W.solids Y) :
  (W.z90 v X Y q).solids X= insert q (W.solids X)∧
   (W.z90 v X Y q).solids Y=(W.solids Y).erase q:=
 ⟨W.z1082 v X Y q hXY hq,
  W.z817 v X Y q hXY hq⟩
theorem z344 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (hXY:X≠Y) (hq:q∈W.pebbles v Y) :
  (W.z90 v X Y q).z2 v X= W.z2 v X+1∧
   (W.z90 v X Y q).z2 v Y+1= W.z2 v Y∧
   (∀ c,c≠X→ c≠Y→
    (W.z90 v X Y q).z2 v c= W.z2 v c):=
 W.z1033 v X Y q hXY hq
theorem z371 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (hrep:W.z25 v) (hq:q∈W.pebbles v Y) :
  (W.z90 v X Y q).z25 v:=
 W.z668 v X Y q hrep hq
theorem z349 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (hW:W.z171 v)
  (hXY:X≠Y) (hq:q∈W.solids Y) :
  let Q:=W.z90 v X Y q
  let δ:=z128 (W.deficits X)
  Q.z3 v X= W.z3 v X+δ∧
   Q.z3 v Y= W.z3 v Y-δ∧
   Q.fluid X= W.fluid X-v q+δ∧Q.fluid Y= W.fluid Y+v q-δ∧
   Q.deficits X= z34 (W.deficits X) (W.z3 v X+δ)∧
   Q.deficits Y= z34 (W.deficits Y) (W.z3 v Y-δ)∧
   Q.registry= W.registry∧
   (∀ c∈W.z0,c≠X→ c≠Y→
    Q.solids c= W.solids c∧Q.fluid c= W.fluid c∧
     Q.z3 v c= W.z3 v c∧Q.deficits c= W.deficits c):=by
 let δ:=z128 (W.deficits X)
 have hqx:=Finset.empty_subset (W.solids X)
 have hqy:=Finset.singleton_subset_iff.mpr hq
 have hx:(W.z90 v X Y q).z3 v X= W.z3 v X+δ:=by
  rw [z90,z254,
   W.z327 v X Y ∅ {q} _ hXY hqx hqy]
  simp only [Finset.sum_empty,Finset.sum_singleton,sub_zero]
  change W.z3 v X+v q-(v q-δ)=_
  ring
 have hy:(W.z90 v X Y q).z3 v Y= W.z3 v Y-δ:=by
  rw [z90,z254,
   W.z262 v X Y ∅ {q} _ hXY hqx hqy]
  simp only [Finset.sum_empty,Finset.sum_singleton,add_zero]
  change W.z3 v Y-v q+(v q-δ)=_
  ring
 refine ⟨hx,hy,?_,?_,?_,?_,W.z215 v X Y ∅ {q} _ hqx hqy,?_⟩
 ·rw [z90,z163,W.z184 X Y ∅ {q} _ hXY]
  ring
 ·rw [z90,z163,W.z164 X Y ∅ {q} _ hXY]
  ring
 ·change z34 (W.deficits X) ((W.z90 v X Y q).z3 v X)=_
  rw [hx]
 ·change z34 (W.deficits Y) ((W.z90 v X Y q).z3 v Y)=_
  rw [hy]
 ·intro c hc hcX hcY
  have hv:=W.z255 v X Y ∅ {q} (v q-δ) c hcX hcY hqx hqy
  exact ⟨W.z153 X Y ∅ {q} (v q-δ) c hcX hcY hqx hqy,
   W.z196 X Y ∅ {q} (v q-δ) c hcX hcY,hv,
   W.z439 v X Y ∅ {q} (v q-δ) c hc hW hv⟩
theorem z581 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hq:q∈W.pebbles v Y) (hlen:(W.deficits X).length≤2)
  (hdef:(W.deficits X).sum≤(1/9:ℝ))
  (hsingle:(W.deficits X).length≤1→ (W.deficits X).sum < (2/27:ℝ))
  (hsmall:(∑ e∈W.solids X,v e)+v q < (25/27:ℝ)) :
  let Q:=W.z90 v X Y q
  let δ:=z128 (W.deficits X)
  0≤δ∧(0 < v q-δ)∧Q.z6 v∧
   (25/27:ℝ) < Q.z3 v X∧
   0 < Q.fluid X∧(Q.deficits X).length≤1:=by
 obtain ⟨hqsolid,hqp⟩:=(W.z16 v Y q).mp hq
 have hr:=hW.2 X hX
 obtain ⟨hd0,hdD,hremain⟩:=z679 (W.deficits X)
  (W.z3 v X) hr hlen hdef hsingle
 have hlow:1-(W.deficits X).sum≤ W.z3 v X:=by
  rw [hr.2]
  have hh:=le_max_right (0:ℝ) (1-W.z3 v X)
  change 1-z26 (W.z3 v X)≤_
  unfold z26
  linarith
 have hpositive:0 < v q-z128 (W.deficits X):=by
  change (2/9:ℝ)≤ v q at hqp
  linarith
 have hfund:v q-z128 (W.deficits X) < W.fluid X:=by
  unfold z3 at hlow
  linarith
 have ha:=W.z349 v X Y q hW.2 hXY hqsolid
 refine ⟨hd0,hpositive,?_,?_,?_,?_⟩
 ·exact W.z239 v X Y ∅ {q} _ hW hX hY hXY (Finset.empty_subset _)
   (Finset.singleton_subset_iff.mpr hqsolid) hfund.le
   (le_trans (by linarith) (hW.1.z43 Y hY))
 ·rw [ha.1]
  linarith
 ·rw [ha.2.2.1]
  linarith
 ·rw [ha.2.2.2.2.1]
  exact z1592 _ _ hr hlen
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1061 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*W.z0.card < (W.z5 v).card)
  (X:C) (hX:W.z2 v X=2) :
  ∃ Y∈W.z0,Y≠X∧3≤ W.z2 v Y:=by
 classical
 by_contra hnone
 have hle:∀ Y∈W.z0,W.z2 v Y≤2:=by
  intro Y hY
  by_cases he:Y= X
  ·simp [he,hX]
  ·by_contra hn
   exact hnone ⟨Y,hY,he,by omega⟩
 have hs:=Finset.sum_le_sum hle
 rw [W.z353 v hW hrep] at hs
 have hs':(W.z5 v).card≤2*W.z0.card:=by
  simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using! hs
 omega
theorem z1062 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*W.z0.card < (W.z5 v).card)
  (X:C) (hX:W.z2 v X=2)
  (early:Finset Id) (hE:early⊆W.z5 v)
  (hcard:early.card=2*W.z0.card) (forbidden:C→ Finset Id)
  (hf:∀ Y∈W.z0,(forbidden Y).card≤1) :
  ∃ Y∈W.z0,Y≠X∧3≤ W.z2 v Y∧
   ∃ a∈early,a∈W.pebbles v Y∧a∉forbidden Y:=by
 classical
 obtain ⟨Y₀,hY₀,hne₀,hp₀⟩:=W.z1061 v hW hrep hP X hX
 by_contra hnone
 have hhigh:∀ Y∈W.z0,3≤ W.z2 v Y→
   early ∩ W.pebbles v Y⊆forbidden Y:=by
  intro Y hY hp a ha
  by_contra hna
  have hne:Y≠X:=by intro he; subst Y; omega
  exact hnone ⟨Y,hY,hne,hp,a,(Finset.mem_inter.mp ha).1,(Finset.mem_inter.mp ha).2,hna⟩
 have hle:∀ Y∈W.z0,(early ∩ W.pebbles v Y).card≤2:=by
  intro Y hY
  by_cases hp:3≤ W.z2 v Y
  ·exact ((Finset.card_le_card (hhigh Y hY hp)).trans (hf Y hY)).trans (by omega)
  ·have hs:=Finset.card_le_card (Finset.inter_subset_right:early ∩ W.pebbles v Y⊆_)
   change (early ∩ W.pebbles v Y).card≤(W.pebbles v Y).card at hs
   unfold z2 at hp
   omega
 have hstrict:(early ∩ W.pebbles v Y₀).card < 2:=by
  have hs:=(Finset.card_le_card (hhigh Y₀ hY₀ hp₀)).trans (hf Y₀ hY₀)
  omega
 have hunion:W.z0.biUnion (fun Y => early ∩ W.pebbles v Y)= early:=by
  rw [← Finset.inter_biUnion,← W.z654 v hW hrep]
  exact Finset.inter_eq_left.mpr hE
 have hsum:(∑ Y∈W.z0,(early ∩ W.pebbles v Y).card)= early.card:=by
  rw [← Finset.card_biUnion]
  ·rw [hunion]
  ·intro Y _ Z _ hYZ
   exact (W.z35 hYZ).mono
    (fun e he => (W.z16 v Y e).mp (Finset.mem_inter.mp he).2 |>.1)
    (fun e he => (W.z16 v Z e).mp (Finset.mem_inter.mp he).2 |>.1)
 have hlt:=Finset.sum_lt_sum hle ⟨Y₀,hY₀,hstrict⟩
 rw [hsum,hcard] at hlt
 have hh:2*W.z0.card < 2*W.z0.card:=by
  simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using! hlt
 omega
omit [DecidableEq C] in
theorem z1063 (W:z1 Id C) (v:Id→ ℝ)
  (hP:2*W.z0.card≤(W.z5 v).card) :
  let early:=((z4 v W.live.toList).take (2*W.z0.card)).toFinset
  early⊆W.z5 v∧early.card=2*W.z0.card:=by
 classical
 dsimp only
 have hc:(W.z5 v).card≤ W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
 constructor
 ·intro e he
  have hem:=List.mem_of_mem_take (List.mem_toFinset.mp he)
  have hel:e∈W.live:=by simpa using! hem
  apply (W.z105 v e).mpr
  exact ⟨hel,(W.z64 v e hel).mpr
   (lt_of_lt_of_le ((List.mem_take_iff_idxOf_lt hem).mp (List.mem_toFinset.mp he)) hP)⟩
 ·rw [List.toFinset_card_of_nodup (z38 v W.live.nodup_toList).take]
  simp only [List.length_take,z85,Finset.length_toList]
  exact Nat.min_eq_left (hP.trans hc)
theorem z1593 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*W.z0.card < (W.z5 v).card)
  (X:C) (hX:W.z2 v X=2) :
  ∃ Y∈W.z0,Y≠X∧3≤ W.z2 v Y∧
   ∃ a∈W.pebbles v Y,
    (z4 v W.live.toList).idxOf a < 2*W.z0.card∧
    ∀ p:z98 (W.solids Y) (W.fluid Y) v (4/9),a∉p.isolated:=by
 classical
 let early:=((z4 v W.live.toList).take (2*W.z0.card)).toFinset
 let forbidden:C→ Finset Id:=fun Y => if h:∃ f,z44 (W.solids Y) v f then {Classical.choose h} else ∅
 have hf:∀ Y∈W.z0,(forbidden Y).card≤1:=by
  intro Y _
  unfold forbidden
  split_ifs <;> simp
 obtain ⟨hE,hcard⟩:=W.z1063 v hP.le
 obtain ⟨Y,hY,hYX,hp,a,haE,ha,han⟩:=
  W.z1062 v hW hrep hP X hX early hE hcard forbidden hf
 have har:=(W.z16 v Y a).mp ha
 have hex:∃ f,z44 (W.solids Y) v f:=z126 _ v har.1 har.2
 have hfirst:=Classical.choose_spec hex
 have hne:a≠Classical.choose hex:=by
  intro he
  apply han
  simp only [forbidden,dif_pos hex,Finset.mem_singleton]
  exact he
 have hal:a∈z4 v W.live.toList:=by
  simpa using! ((W.z8 Y a).mp har.1).1
 refine ⟨Y,hY,hYX,hp,a,ha,
  (List.mem_take_iff_idxOf_lt hal).mp (List.mem_toFinset.mp haE),?_⟩
 intro p
 exact (p.pebble_separation _ hfirst).2 a har.1 har.2 hne
theorem z58.z415 (W:z1 Id C) (v:Id→ ℝ)
  {kind:z125} (hW:W.z6 v) (hreg:W.z58 v kind)
  (X:C) (hX:X∈W.z0) (hp:W.z2 v X=2) :
  (W.deficits X).length≤2∧(W.deficits X).sum≤(1/9:ℝ)∧
   ((W.deficits X).length≤1→ (W.deficits X).sum < (2/27:ℝ)):=by
 have hr:=hW.2 X hX
 by_cases hd:W.z3 v X < 1
 ·cases kind with
  | z87 =>
   have hc:=hreg.count X hX hd
   have hv:=W.z345 v X (4/9) (hreg.protection X hX hd)
   have hsum:(W.deficits X).sum=1-W.z3 v X:=by
    rw [hr.2]; exact max_eq_right (by linarith)
   refine ⟨by omega,by linarith,?_⟩
   intro hlen
   cases he:W.deficits X with
   | nil => simp
   | cons a tail =>
    have ht:tail=[]:=by simpa [he] using! hlen
    have ha:=hreg.entry_lt X hX a (by simp [he])
    simpa [he,ht] using! ha
  | z82 =>
   have hv:=hreg.value_gt X hX hd
   have hsum:(W.deficits X).sum=1-W.z3 v X:=by
    rw [hr.2]; exact max_eq_right (by linarith)
   exact ⟨hreg.entries_le X hX hd,by linarith,fun _ => by linarith⟩
  | z59 => exact False.elim (not_lt_of_ge (hreg.clean X hX) hd)
 ·have hz:z26 (W.z3 v X)=0:=
   (z71 _).mpr (le_of_not_gt hd)
  have he:W.deficits X=[]:=(z180 hr.1).mp (hr.2.trans hz)
  simp [he]
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id]
noncomputable def z372 (S:Finset Id) (fluid:ℝ)
  (v:Id→ ℝ) (τ:ℝ) (first:Id) (hf:z44 S v first)
  (hfirst:v first≤τ) (hfund:τ-v first≤ fluid)
  (htotal:2*τ≤ fluid+∑ e∈S,v e):z148 S fluid v τ where
 first:=first
 first_rank:=hf
 nonpebbles:=∅
 nonpebbles_subset:=Finset.empty_subset _
 nonpebbles_not_pebble:=by simp
 isolatedFluid:=τ-v first
 otherFluid:=fluid-(τ-v first)
 isolatedFluid_nonneg:=sub_nonneg.mpr hfirst
 otherFluid_nonneg:=sub_nonneg.mpr hfund
 fluid_eq:=by ring
 isolatedValue:=by simp
 otherValue:=by simp only [Finset.sum_empty,sub_zero]; linarith
theorem z497 [DecidableEq C]
  (W:z1 Id C) (v:Id→ ℝ) (Y:C) (a b:Id) (τ:ℝ)
  (hab:a≠b) (hsolids:W.solids Y={a,b})
  (ha:IsPebble v a) (hb:IsPebble v b)
  (hav:v a≤τ) (hbv:v b≤τ)
  (htotal:2*τ≤ W.z3 v Y):W.z20 v Y τ:=by
 classical
 have has:a∈W.solids Y:=by simp [hsolids]
 obtain ⟨first,hf⟩:=z126 (W.solids Y) v has ha
 have hfmem:first= a∨first= b:=by simpa [hsolids] using! hf.1
 have hsum:(∑ e∈W.solids Y,v e)= v a+v b:=by simp [hsolids,hab]
 have hval:2*τ≤ W.fluid Y+v a+v b:=by
  simpa only [z3,hsum,add_comm,add_left_comm,add_assoc] using! htotal
 have hfval:v first≤τ:=by rcases hfmem with rfl | rfl <;> assumption
 have hfund:τ-v first≤ W.fluid Y:=by
  rcases hfmem with rfl | rfl <;> linarith
 exact ⟨(z372 (W.solids Y) (W.fluid Y) v τ first hf hfval hfund
  (by simpa only [z3,add_comm] using! htotal)).toWhole⟩
theorem z1068 (a b c fluid q loss:ℝ)
  (hab:b≤ a) (hbc:c≤ b)
  (hloss:loss < (1/27:ℝ)) (hq:(2/9:ℝ)≤ q)
  (hfluid:q-loss≤ fluid) (htotal:1-loss≤ a+b+c+fluid) :
  (4/9:ℝ)≤ a+fluid∧(8/9:ℝ) < a+b+c+fluid:=by
 constructor
 ·by_cases hbc':b+c≤(5/9:ℝ)-loss
  ·linarith
  ·have hbc':(5/9:ℝ)-loss < b+c:=lt_of_not_ge hbc'
   linarith
 ·linarith
theorem z950 [DecidableEq C]
  (W:z1 Id C) (v:Id→ ℝ) (Y:C) (a b c:Id) (q loss:ℝ)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (hsolids:W.solids Y={a,b,c}) (hfirst:z44 (W.solids Y) v a)
  (habv:v b≤ v a) (hbcv:v c≤ v b) (ha:v a < (1/3:ℝ))
  (hloss:loss < (1/27:ℝ)) (hq:(2/9:ℝ)≤ q)
  (hfluid:q-loss≤ W.fluid Y) (htotal:1-loss≤ W.z3 v Y) :
  W.z20 v Y (4/9):=by
 have hsum:(∑ e∈W.solids Y,v e)= v a+v b+v c:=by
  simp [hsolids,hab,hac,hbc,add_assoc]
 have hv:1-loss≤ v a+v b+v c+W.fluid Y:=by
  simpa only [z3,hsum,add_comm] using! htotal
 have hh:=z1068 (v a) (v b) (v c) (W.fluid Y) q loss
  habv hbcv hloss hq hfluid hv
 exact ⟨(z372 (W.solids Y) (W.fluid Y) v (4/9) a hfirst
  (by linarith) (by linarith [hh.1]) (by rw [hsum]; linarith [hh.2])).toWhole⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z55.z315 {W Q:z1 Id C} {v:Id→ ℝ} {X:C}
  (h:W.z55 Q v X) (hrep:W.z25 v):Q.z25 v:=by
 intro e he
 have heW:e∈W.live:=h.live ▸ he
 constructor
 ·intro hs
  by_contra hp
  rw [h.nonpebbleLocations e hp] at hs
  exact hp ((hrep e heW).mp hs)
 ·intro hp
  have hm:W.z49 {e}:=by
   intro a ha
   have heq:a= e:=by simpa using! ha
   subst a
   exact ⟨heW,(hrep e heW).mpr hp⟩
  exact (h.materialized {e} hm e (by simp)).2
theorem z55.z1601 {W Q:z1 Id C} {v:Id→ ℝ} {X:C}
  {kind:z125} (h:W.z55 Q v X)
  (hreg:W.z58 v kind) (hcount:W.z2 v X=2)
  (hmax:∀ e∈W.live,v e < (1/3:ℝ)):Q.z58 v kind:=by
 have hrep:=h.z315 (hreg.core W v).representation
 have hcore:Q.RegularCore v:=⟨by
  intro c hc
  rw [h.pebbleCounts c]
  exact (hreg.core W v).min_two c (h.z0 ▸ hc),hrep⟩
 have hprotection:∀ c∈Q.z0,Q.z3 v c < 1→
   (W.z20 v c (4/9)→ Q.z20 v c (4/9)):=by
  intro c hc _ hp
  by_cases he:c= X
  ·subst c
   have hcard:(Q.solids X).card=2:=by
    rw [← Q.z65 v hrep]
    exact (h.pebbleCounts X).trans hcount
   obtain ⟨a,b,hab,hs⟩:=Finset.card_eq_two.mp hcard
   have ha:a∈Q.solids X:=by simp [hs]
   have hb:b∈Q.solids X:=by simp [hs]
   have hal:=(Q.z8 X a).mp ha |>.1
   have hbl:=(Q.z8 X b).mp hb |>.1
   have hav:=hmax a (h.live ▸ hal)
   have hbv:=hmax b (h.live ▸ hbl)
   exact Q.z497 v X a b (4/9) hab hs
    ((hrep a hal).mp ⟨X,(Q.z8 X a).mp ha |>.2⟩)
    ((hrep b hbl).mp ⟨X,(Q.z8 X b).mp hb |>.2⟩)
    (by linarith) (by linarith) (by
     rw [h.values X]
     have hh:=hreg.z193 W v X (h.z0 ▸ hc)
     linarith)
  ·exact h.protection c he (4/9) hp
 have hw:Q.z18 v= W.z18 v:=Q.z320 W v h.live
 cases kind with
 | z87 =>
  refine ⟨hcore,by rw [hw]; exact hreg.water_lt,?_,?_,?_⟩
  ·intro c hc hd
   apply hprotection c hc hd
   exact hreg.protection c (h.z0 ▸ hc) ((h.values c) ▸ hd)
  ·intro c hc hd
   rw [h.pebbleCounts c,h.lists c (h.z0 ▸ hc)]
   exact hreg.count c (h.z0 ▸ hc) ((h.values c) ▸ hd)
  ·intro c hc a ha
   rw [h.lists c (h.z0 ▸ hc)] at ha
   exact hreg.entry_lt c (h.z0 ▸ hc) a ha
 | z82 =>
  refine ⟨hcore,by rw [hw]; exact hreg.water_lt,?_,?_,?_,?_⟩
  ·intro c hc hd
   rw [h.pebbleCounts c]
   exact hreg.z242 c (h.z0 ▸ hc) ((h.values c) ▸ hd)
  ·intro c hc hd
   apply hprotection c hc hd
   exact hreg.protection c (h.z0 ▸ hc) ((h.values c) ▸ hd)
  ·intro c hc hd
   rw [h.lists c (h.z0 ▸ hc)]
   exact hreg.entries_le c (h.z0 ▸ hc) ((h.values c) ▸ hd)
  ·intro c hc hd
   rw [h.values c]
   exact hreg.value_gt c (h.z0 ▸ hc) ((h.values c) ▸ hd)
 | z59 =>
  refine ⟨hcore,?_,by rw [hw]; exact hreg.water_lt⟩
  intro c hc
  rw [h.values c]
  exact hreg.clean c (h.z0 ▸ hc)
theorem z1606 (W:z1 Id C) (v:Id→ ℝ)
  {kind:z125} (hW:W.z6 v) (hreg:W.z58 v kind)
  (Z Y:C) (e a:Id) (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hZY:Z≠Y) (hcount:W.z2 v Z=2)
  (he:e∈W.pebbles v Z) (ha:a∈W.pebbles v Y) (hea:v e≤ v a)
  (hmax:∀ q∈W.live,v q < (1/3:ℝ)) :
  let Q:=W.exchange v Z Y {e} {a} (v a-v e)
  (v a-v e < W.fluid Z)∧Q.z6 v∧W.z55 Q v Z∧Q.z58 v kind:=by
 have hrep:=(hreg.core W v).representation
 have hcard:(W.solids Z).card=2:=by rw [← W.z65 v hrep]; exact hcount
 obtain ⟨x,y,hxy,hsol⟩:=Finset.card_eq_two.mp hcard
 have hx:=hmax x ((W.z8 Z x).mp (by simp [hsol])).1
 have hy:=hmax y ((W.z8 Z y).mp (by simp [hsol])).1
 have hsum:(∑ q∈W.solids Z,v q)= v x+v y:=by simp [hsol,hxy]
 have hv:=hreg.z193 W v Z hZ
 unfold z3 at hv
 rw [hsum] at hv
 obtain ⟨hes,hep⟩:=(W.z16 v Z e).mp he
 obtain ⟨has,hap⟩:=(W.z16 v Y a).mp ha
 have hav:=hmax a ((W.z8 Y a).mp has).1
 have hfund:v a-v e < W.fluid Z:=by change (2/9:ℝ)≤ v e at hep; linarith
 obtain ⟨hw,hef⟩:=W.z360 v hW hZ hY hZY hes has hep hap hea hfund.le
 exact ⟨hfund,hw,hef,hef.z1601 hreg hcount hmax⟩
omit [DecidableEq C] in
private theorem z1141 (W:z1 Id C) (v:Id→ ℝ)
  (a e:Id) (ha:a∈W.live) (he:e∈W.live)
  (hr:(z4 v W.live.toList).idxOf a≤(z4 v W.live.toList).idxOf e) :
  v e≤ v a:=by
 let ids:=z4 v W.live.toList
 have ham:a∈ids:=by simp [ids,ha]
 have hem:e∈ids:=by simp [ids,he]
 have hla:=List.idxOf_lt_length_of_mem ham
 have hle:=List.idxOf_lt_length_of_mem hem
 letI:Std.Refl (z86 v):=⟨fun _ => Or.inr ⟨rfl,le_rfl⟩⟩
 have hv:=z244 ((z155 v W.live.toList).rel_get_of_le
  (a:=⟨ids.idxOf a,hla⟩) (b:=⟨ids.idxOf e,hle⟩) hr)
 have hv':v ids[ids.idxOf e]≤ v ids[ids.idxOf a]:=hv
 simpa only [List.getElem_idxOf hla,List.getElem_idxOf hle] using! hv'
private theorem z1728 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (hrep:W.z25 v) (hp:W.z2 v X=2)
  (hmax:∀ a∈W.live,v a < (1/3:ℝ)) :
  (∑ a∈W.solids X,v a) < (2/3:ℝ):=by
 have hc:(W.solids X).card=2:=by rw [← W.z65 v hrep]; exact hp
 obtain ⟨a,b,hab,hs⟩:=Finset.card_eq_two.mp hc
 have ha:=hmax a ((W.z8 X a).mp (by simp [hs])).1
 have hb:=hmax b ((W.z8 X b).mp (by simp [hs])).1
 have hsum:(∑ e∈W.solids X,v e)= v a+v b:=by simp [hs,hab]
 rw [hsum]
 linarith
private theorem z1729 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (e q:Id) (hrep:W.z25 v) (hp:W.z2 v X=2)
  (he:e∈W.solids X) (helate:v e < (7/27:ℝ))
  (hmax:∀ a∈W.live,v a < (1/3:ℝ)) (hq:v q < (1/3:ℝ)) :
  (∑ a∈W.solids X,v a)+v q < (25/27:ℝ):=by
 have hc:(W.solids X).card=2:=by rw [← W.z65 v hrep]; exact hp
 obtain ⟨a,b,hab,hs⟩:=Finset.card_eq_two.mp hc
 have ha:=hmax a ((W.z8 X a).mp (by simp [hs])).1
 have hb:=hmax b ((W.z8 X b).mp (by simp [hs])).1
 have hsum:(∑ e∈W.solids X,v e)= v a+v b:=by simp [hs,hab]
 have heq:e= a∨e= b:=by simpa [hs] using! he
 rw [hsum]
 rcases heq with rfl | rfl <;> linarith
def z611 (W M:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (e q:Id):Prop:=
 M= W∨∃ Z a,Z∈W.z0∧Z≠X∧Z≠Y∧
  W.z2 v Z=2∧e∈W.pebbles v Z∧a∈W.pebbles v Y∧
  (z4 v W.live.toList).idxOf a < 2*W.z0.card∧
  (∀ p:z98 (W.solids Y) (W.fluid Y) v (4/9),a∉p.isolated)∧
  q= e∧M= W.exchange v Z Y {e} {a} (v a-v e)
theorem z1594 (W:z1 Id C) (v:Id→ ℝ)
  {kind:z125} (hW:W.z6 v) (hreg:W.z58 v kind)
  (X:C) (e:Id) (_hX:X∈W.z0) (hpX:W.z2 v X=2)
  (hP:2*W.z0.card < (W.z5 v).card)
  (he:e∈W.live) (herank:(z4 v W.live.toList).idxOf e=2*W.z0.card)
  (helate:v e < (7/27:ℝ)) (hmax:∀ a∈W.live,v a < (1/3:ℝ)) :
  ∃ (M:z1 Id C) (Y:C) (q:Id),
   W.z611 M v X Y e q∧
   M.z6 v∧M.z58 v kind∧
   M.z0= W.z0∧M.live= W.live∧M.solids X= W.solids X∧
   (∀ c,M.z3 v c= W.z3 v c)∧
   (∀ c∈W.z0,M.deficits c= W.deficits c)∧
   (∀ c,M.z2 v c= W.z2 v c)∧
   Y∈M.z0∧Y≠X∧3≤ M.z2 v Y∧q∈M.pebbles v Y∧
   (q= e∨∀ a∈M.pebbles v Y,v q≤ v a)∧
   (e∈M.solids X∨q= e)∧
   (∑ a∈M.solids X,v a)+v q < (25/27:ℝ):=by
 have hrep:=(hreg.core W v).representation
 have hep:IsPebble v e:=(W.z64 v e he).mpr (by rwa [herank])
 have hsum:=z1728 W v X hrep hpX hmax
 by_cases heX:e∈W.solids X
 ·obtain ⟨Y,hY,hYX,hpY⟩:=W.z1061 v hW.1 hrep hP X hpX
  obtain ⟨q,hq,hleast⟩:=W.z543 v hpY
  have hqlive:=(W.z8 Y q).mp ((W.z16 v Y q).mp hq).1 |>.1
  exact ⟨W,Y,q,Or.inl rfl,hW,hreg,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,
   fun _ => rfl,hY,hYX,hpY,hq,Or.inr hleast,Or.inl heX,
   z1729 W v X e q hrep hpX heX helate hmax (hmax q hqlive)⟩
 ·obtain ⟨Z,hZe⟩:=(hrep e he).mpr hep
  have hZ:=hW.1.location_mem e he Z hZe
  have heZ:e∈W.pebbles v Z:=(W.z16 v Z e).mpr
   ⟨(W.z8 Z e).mpr ⟨he,hZe⟩,hep⟩
  have hZX:Z≠X:=by intro heq; subst Z; exact heX ((W.z8 X e).mpr ⟨he,hZe⟩)
  by_cases hpZ:3≤ W.z2 v Z
  ·exact ⟨W,Z,e,Or.inl rfl,hW,hreg,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,
    fun _ => rfl,hZ,hZX,hpZ,heZ,Or.inl rfl,Or.inr rfl,by linarith⟩
  ·have hpZ:W.z2 v Z=2:=by have hh:=(hreg.core W v).min_two Z hZ; omega
   obtain ⟨Y,hY,hYX,hpY,a,ha,har,hiso⟩:=
    W.z1593 v hW.1 hrep hP X hpX
   have hZY:Z≠Y:=by intro heq; subst Z; omega
   have hal:=(W.z8 Y a).mp ((W.z16 v Y a).mp ha).1 |>.1
   have hea:v e≤ v a:=z1141 W v a e hal he (by omega)
   let M:=W.exchange v Z Y {e} {a} (v a-v e)
   obtain ⟨_,hM,hef,hregM⟩:=W.z1606 v hW hreg Z Y e a hZ hY hZY hpZ heZ ha hea hmax
   have hes:=(W.z16 v Z e).mp heZ |>.1
   have has:=(W.z16 v Y a).mp ha |>.1
   have hsX:M.solids X= W.solids X:=W.z153 Z Y {e} {a}
    (v a-v e) X hZX.symm hYX.symm (Finset.singleton_subset_iff.mpr hes)
    (Finset.singleton_subset_iff.mpr has)
   have heM:e∈M.pebbles v Y:=by
    apply (M.z16 v Y e).mpr
    refine ⟨?_,hep⟩
    change e∈(W.exchange v Z Y {e} {a} (v a-v e)).solids Y
    rw [W.z584 v (v a-v e) hZY has hes]
    exact Finset.mem_insert_self _ _
   refine ⟨M,Y,e,Or.inr ⟨Z,a,hZ,hZX,hZY,hpZ,heZ,ha,har,hiso,rfl,rfl⟩,
    hM,hregM,hef.z0,hef.live,hsX,hef.values,hef.lists,hef.pebbleCounts,
    ?_,hYX,?_,heM,Or.inl rfl,Or.inr rfl,?_⟩
   ·rw [hef.z0]; exact hY
   ·rw [hef.pebbleCounts]; exact hpY
   ·rw [hsX]; linarith
theorem z265 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a:Id) (ha:a∈W.solids X) (hcard:(W.solids X).card=3)
  (har:(z4 v W.live.toList).idxOf a=0) :
  ∃ b c,W.solids X={a,b,c}∧
   0 < (z4 v W.live.toList).idxOf b∧
   (z4 v W.live.toList).idxOf b < (z4 v W.live.toList).idxOf c:=by
 classical
 have hc:((W.solids X).erase a).card=2:=by rw [Finset.card_erase_of_mem ha,hcard]
 obtain ⟨b,c,hbc,hset⟩:=Finset.card_eq_two.mp hc
 have hb:b∈(W.solids X).erase a:=by simp [hset]
 have hc:c∈(W.solids X).erase a:=by simp [hset]
 have hs:W.solids X={a,b,c}:=by rw [← Finset.insert_erase ha,hset]
 have ham:a∈z4 v W.live.toList:=by simpa using! ((W.z8 X a).mp ha).1
 have hbm:b∈z4 v W.live.toList:=by
  simpa using! ((W.z8 X b).mp (Finset.mem_of_mem_erase hb)).1
 have hcm:c∈z4 v W.live.toList:=by
  simpa using! ((W.z8 X c).mp (Finset.mem_of_mem_erase hc)).1
 have hbr:0 < (z4 v W.live.toList).idxOf b:=by
  by_contra hh
  have heq:=(List.idxOf_inj hbm).mp (show (z4 v W.live.toList).idxOf b=
   (z4 v W.live.toList).idxOf a by omega)
  exact (Finset.mem_erase.mp hb).1 heq
 have hcr:0 < (z4 v W.live.toList).idxOf c:=by
  by_contra hh
  have heq:=(List.idxOf_inj hcm).mp (show (z4 v W.live.toList).idxOf c=
   (z4 v W.live.toList).idxOf a by omega)
  exact (Finset.mem_erase.mp hc).1 heq
 have hrne:(z4 v W.live.toList).idxOf b≠
   (z4 v W.live.toList).idxOf c:=fun hh => hbc ((List.idxOf_inj hbm).mp hh)
 by_cases hlt:(z4 v W.live.toList).idxOf b < (z4 v W.live.toList).idxOf c
 ·exact ⟨b,c,hs,hbr,hlt⟩
 ·refine ⟨c,b,?_,hcr,by omega⟩
  rw [hs]
  ext e
  simp [or_comm]
theorem z1597 (W:z1 Id C) (v:Id→ ℝ)
  {kind:z125} (hW:W.z6 v) (hreg:W.z58 v kind)
  (X:C) (a e:Id) (hX:X∈W.z0) (hpX:W.z2 v X=2)
  (ha:a∈W.solids X) (har:(z4 v W.live.toList).idxOf a=0)
  (hP:2*W.z0.card < (W.z5 v).card)
  (he:e∈W.live) (herank:(z4 v W.live.toList).idxOf e=2*W.z0.card)
  (helate:v e < (7/27:ℝ)) (hmax:∀ q∈W.live,v q < (1/3:ℝ)) :
  ∃ (M:z1 Id C) (Y:C) (q b c:Id),
   W.z611 M v X Y e q∧M.z6 v∧M.z58 v kind∧
   M.z0= W.z0∧M.live= W.live∧
   (∀ d,M.z3 v d= W.z3 v d)∧
   (∀ d∈W.z0,M.deficits d= W.deficits d)∧
   (∀ d,M.z2 v d= W.z2 v d)∧
   Y∈M.z0∧Y≠X∧3≤ M.z2 v Y∧q∈M.pebbles v Y∧
   let Q:=M.z90 v X Y q
   Q.z6 v∧Q.z25 v∧
   Q.solids X={a,b,c}∧IsPebble v a∧IsPebble v b∧IsPebble v c∧
   0 < (z4 v W.live.toList).idxOf b∧
   (z4 v W.live.toList).idxOf b < (z4 v W.live.toList).idxOf c∧
   v c < (7/27:ℝ)∧(25/27:ℝ) < Q.z3 v X∧
   (Q.deficits X).length≤1∧(∀ d∈Q.z0,2≤ Q.z2 v d):=by
 obtain ⟨M,Y,q,horigin,hM,hregM,hcontainers,hlive,hsolids,hvalues,hlists,hcounts,
  hY,hYX,hpY,hq,_hqchoice,hewhere,hsmall⟩:=
  W.z1594 v hW hreg X e hX hpX hP he herank helate hmax
 have hXM:X∈M.z0:=hcontainers ▸ hX
 have hpXM:M.z2 v X=2:=(hcounts X).trans hpX
 obtain ⟨hlen,hdef,hsingle⟩:=hregM.z415 M v hM X hXM hpXM
 obtain ⟨_,_,hQ,hval,_hfluid,hlenQ⟩:=M.z581 v X Y q hM hXM hY hYX.symm
  hq hlen hdef hsingle hsmall
 let Q:=M.z90 v X Y q
 have hrep:=M.z371 v X Y q (hregM.core M v).representation hq
 have hqs:=(M.z16 v Y q).mp hq |>.1
 have hsQ:=(M.z462 v X Y q hYX.symm hqs).1
 have hpQ:=M.z344 v X Y q hYX.symm hq
 have hcardQ:(Q.solids X).card=3:=by
  rw [← Q.z65 v hrep]
  change Q.z2 v X=3
  rw [hpQ.1,hpXM]
 have haQ:a∈Q.solids X:=by rw [hsQ,hsolids]; exact Finset.mem_insert_of_mem ha
 have hQlive:Q.live= W.live:=hlive
 have harQ:(z4 v Q.live.toList).idxOf a=0:=by rw [hQlive]; exact har
 obtain ⟨b,c,hsabc,hbr,hbcr⟩:=Q.z265 v X a haQ hcardQ harQ
 have hbm:b∈Q.solids X:=by simp [hsabc]
 have hcm:c∈Q.solids X:=by simp [hsabc]
 have hbl:=(Q.z8 X b).mp hbm |>.1
 have hcl:=(Q.z8 X c).mp hcm |>.1
 have heQ:e∈Q.solids X:=by
  rw [hsQ]
  rcases hewhere with heM | heq
  ·exact Finset.mem_insert_of_mem heM
  ·rw [heq]; exact Finset.mem_insert_self _ _
 have hea:e≠a:=by
  have hpos:=Finset.card_pos.mpr ⟨X,hX⟩
  intro heq
  rw [heq,har] at herank
  omega
 have helast:e= b∨e= c:=by
  have hh:e= a∨e= b∨e= c:=by simpa [hsabc] using! heQ
  exact hh.resolve_left hea
 have hclate:v c < (7/27:ℝ):=by
  rcases helast with heb | hec
  ·have hbsmall:v b < (7/27:ℝ):=by rw [← heb]; exact helate
   exact (z1141 Q v b c hbl hcl hbcr.le).trans_lt hbsmall
  ·rw [← hec]; exact helate
 refine ⟨M,Y,q,b,c,horigin,hM,hregM,hcontainers,hlive,hvalues,hlists,hcounts,
  hY,hYX,hpY,hq,hQ,hrep,hsabc,?_,?_,?_,?_,?_,hclate,hval,hlenQ,?_⟩
 ·exact (hrep a ((Q.z8 X a).mp haQ).1).mp ⟨X,((Q.z8 X a).mp haQ).2⟩
 ·exact (hrep b hbl).mp ⟨X,((Q.z8 X b).mp hbm).2⟩
 ·exact (hrep c hcl).mp ⟨X,((Q.z8 X c).mp hcm).2⟩
 ·simpa only [hQlive] using! hbr
 ·simpa only [hQlive] using! hbcr
 ·intro d hd
  by_cases hdX:d= X
  ·subst d; rw [hpQ.1,hpXM]; omega
  ·by_cases hdY:d= Y
   ·subst d; have hh:=hpQ.2.1; omega
   ·rw [hpQ.2.2 d hdX hdY]
    exact (hregM.core M v).min_two d hd
noncomputable def z50 (ids:List Id) (r:ℕ) (q:Id):Id:=
 if r < ids.idxOf q then (ids[r]?).getD q else q
noncomputable def z127 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q:Id):z1 Id C:=
 if r < ids.idxOf q then
  match ids[r]? with
  | none => W
  | some t => match W.location t with
   | none => W
   | some Y => W.exchange v X Y {q} {t} (v t-v q)
 else W
theorem z652 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q:Id)
  (hids:ids= z4 v W.live.toList) (hW:W.z6 v)
  (hX:X∈W.z0) (hq:q∈W.solids X) (hpq:IsPebble v q)
  (hwhole:∀ e∈W.live,IsPebble v e→ ∃ c,W.location e= some c)
  (havoid:r < ids.idxOf q→ ∀ e∈W.solids X,e≠q→ ids.idxOf e≠r)
  (hfund:∀ t,ids[r]?= some t→ r < ids.idxOf q→ v t-v q≤ W.fluid X) :
  let Q:=W.z127 v X ids r q
  let t:=z50 ids r q
  Q.z6 v∧W.z55 Q v X∧
   Q.solids X= insert t ((W.solids X).erase q)∧
   t∈W.live∧IsPebble v t∧ids.idxOf t= min r (ids.idxOf q)∧
   v q≤ v t∧Q.fluid X= W.fluid X-(v t-v q):=by
 classical
 have hqLive:=(z8 W X q).mp hq |>.1
 have hqmem:q∈ids:=by rw [hids]; exact (z47 v _ q).mpr (Finset.mem_toList.mpr hqLive)
 by_cases hneed:r < ids.idxOf q
 ·have hr:r < ids.length:=hneed.trans (List.idxOf_lt_length_of_mem hqmem)
  let t:=ids[r]
  have ht:ids[r]?= some t:=List.getElem?_eq_getElem hr
  have htmem:t∈ids:=List.getElem_mem hr
  have htLive:t∈W.live:=by
   rw [hids] at htmem
   exact Finset.mem_toList.mp ((z47 v _ t).mp htmem)
  have htrank:ids.idxOf t= r:=by
   exact (hids ▸ z38 v W.live.nodup_toList).idxOf_getElem r hr
  have htq:t≠q:=by intro he; rw [he] at htrank; omega
  have hv:v q≤ v t:=W.z140 v t q htLive hqLive (by
   rw [← hids,htrank]; exact hneed.le)
  have hpt:IsPebble v t:=hpq.trans hv
  obtain ⟨Y,hYloc⟩:=hwhole t htLive hpt
  have hY:=hW.1.location_mem t htLive Y hYloc
  have htY:t∈W.solids Y:=(z8 W Y t).mpr ⟨htLive,hYloc⟩
  have hXY:X≠Y:=by
   intro he
   have htX:t∈W.solids X:=he ▸ htY
   exact havoid hneed t htX htq htrank
  have hsX:=W.z203 X Y {q} {t} (v t-v q) hXY
   (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_subset_iff.mpr htY)
  obtain ⟨hQ,heffect⟩:=W.z360 v hW hX hY hXY hq htY hpq hpt hv (hfund t ht hneed)
  simp only [z127,z50,if_pos hneed,ht,hYloc,Option.getD_some]
  refine ⟨hQ,heffect,?_,htLive,hpt,?_,hv,?_⟩
  ·simpa only [z111,Finset.sdiff_singleton_eq_erase,Finset.union_singleton] using! hsX
  ·rw [htrank,min_eq_left hneed.le]
  ·exact W.z184 X Y {q} {t} (v t-v q) hXY
 ·simp only [z127,z50,if_neg hneed]
  refine ⟨hW,z55.refl W v X,?_,hqLive,hpq,?_,le_rfl,?_⟩
  ·exact (Finset.insert_erase hq).symm
  ·exact (min_eq_right (Nat.le_of_not_gt hneed)).symm
  ·simp
theorem z1551 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a:Id) (ha:a∈W.solids X) (hpa:IsPebble v a)
  (hall:∀ e∈W.solids X,IsPebble v e)
  (hsmall:∀ e∈W.solids X,v e < (1/3:ℝ))
  (hp:W.z20 v X (4/9)):(1/9:ℝ) < W.fluid X:=by
 obtain ⟨p⟩:=hp
 obtain ⟨p,_⟩:=p.canonical ha hpa
 have hempty:p.nonpebbles=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  exact p.nonpebbles_not_pebble e he (hall e (p.nonpebbles_subset he))
 have hv:=p.isolatedValue
 rw [hempty,Finset.sum_empty,add_zero] at hv
 have hf:=hsmall p.first p.first_rank.1
 linarith [p.fluid_eq,p.otherFluid_nonneg]
def z540 (W:z1 Id C) (v:Id→ ℝ) (X:C) (c:Id):Prop:=
 ((25/27:ℝ) < W.z3 v X∧v c < (7/27:ℝ))∨
 1≤ W.z3 v X∨
 ((25/27:ℝ) < W.z3 v X∧W.z20 v X (4/9))
noncomputable def z74 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (ell t:ℕ) (b c:Id):z1 Id C:=
 (W.z127 v X ids ell b).z127 v X ids t c
private theorem z1138 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a b c:Id) (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (hs:W.solids X={a,b,c}) :
  W.z3 v X= W.fluid X+v a+v b+v c:=by
 simp [z3,hs,hab,hac,hbc,add_assoc]
private theorem z1616 (a b c d:Id) (hab:a≠b) (hbc:b≠c) :
  insert d (({a,b,c}:Finset Id).erase b)={a,d,c}:=by
 ext e
 simp only [Finset.mem_insert,Finset.mem_erase,Finset.mem_singleton]
 aesop
private theorem z1615 (a b c d:Id) (hac:a≠c) (hbc:b≠c) :
  insert d (({a,b,c}:Finset Id).erase c)={a,b,d}:=by
 ext e
 simp only [Finset.mem_insert,Finset.mem_erase,Finset.mem_singleton]
 aesop
theorem z653 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (a b c:Id) (ell t:ℕ)
  (hids:ids= z4 v W.live.toList) (hW:W.z6 v)
  (hX:X∈W.z0) (hsolids:W.solids X={a,b,c})
  (ha:IsPebble v a) (hb:IsPebble v b) (hc:IsPebble v c)
  (hra:ids.idxOf a=0) (hrb:0 < ids.idxOf b)
  (hrbc:ids.idxOf b < ids.idxOf c) (hell:0 < ell) (hellt:ell < t)
  (hwhole:∀ e∈W.live,IsPebble v e→ ∃ Y,W.location e= some Y)
  (hsmall:∀ e∈W.live,v e < (1/3:ℝ))
  (hlate:z29 ids v t < (7/27:ℝ))
  (hfund:W.z540 v X c) :
  let Q:=W.z74 v X ids ell t b c
  let b':=z50 ids ell b
  let c':=z50 ids t c
  Q.z6 v∧W.z55 Q v X∧
   Q.solids X={a,b',c'}∧
   b'∈W.live∧c'∈W.live∧IsPebble v b'∧IsPebble v c'∧
   ids.idxOf b'= min ell (ids.idxOf b)∧
   ids.idxOf c'= min t (ids.idxOf c)∧
   0 < ids.idxOf b'∧ids.idxOf b' < ids.idxOf c'∧
   Q.fluid X= W.z3 v X-(v a+v b'+v c')∧
   (t < ids.idxOf c→ v a+v b'+v c' < (25/27:ℝ))∧
   (v c < (7/27:ℝ)→ v a+v b'+v c' < (25/27:ℝ)):=by
 classical
 have hab:a≠b:=by intro h; rw [← h,hra] at hrb; omega
 have hbc:b≠c:=by intro h; rw [h] at hrbc; omega
 have hac:a≠c:=by intro h; rw [← h,hra] at hrbc; omega
 have haX:a∈W.solids X:=by simp [hsolids]
 have hbX:b∈W.solids X:=by simp [hsolids]
 have hcX:c∈W.solids X:=by simp [hsolids]
 have haL:=(z8 W X a).mp haX |>.1
 have hbL:=(z8 W X b).mp hbX |>.1
 have hcL:=(z8 W X c).mp hcX |>.1
 have hva:=hsmall a haL
 have hvb:=hsmall b hbL
 have hvc:=hsmall c hcL
 have hmass:=z1138 W v X a b c hab hac hbc hsolids
 have havoidb:ell < ids.idxOf b→ ∀ e∈W.solids X,e≠b→ ids.idxOf e≠ell:=by
  intro hneed e he hne
  have he:e= a∨e= b∨e= c:=by simpa [hsolids] using! he
  rcases he with rfl | rfl | rfl
  ·omega
  ·contradiction
  ·intro hh
   omega
 have hfundb:∀ u,ids[ell]?= some u→ ell < ids.idxOf b→ v u-v b≤ W.fluid X:=by
  intro u hu hneed
  have huL:u∈W.live:=by
   have huM:=List.mem_of_getElem? hu
   rw [hids] at huM
   exact Finset.mem_toList.mp ((z47 v _ u).mp huM)
  have hvu:=hsmall u huL
  rcases hfund with hprep | hclean | hdef
  ·linarith [hprep.1,hprep.2]
  ·linarith
  ·have hall:∀ e∈W.solids X,IsPebble v e:=by
    intro e he
    simp only [hsolids,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
   have hf:=W.z1551 v X a haX ha hall
    (fun e he => hsmall e ((z8 W X e).mp he).1) hdef.2
   have hpb:(2/9:ℝ)≤ v b:=hb
   linarith
 let Q₁:=W.z127 v X ids ell b
 let b':=z50 ids ell b
 obtain ⟨hQ₁,he₁,hs₁,hb'L,hpb',hrb',hvbb',hf₁⟩:=
  W.z652 v X ids ell b hids hW hX hbX hb hwhole havoidb hfundb
 have hbrank:0 < ids.idxOf b':=by dsimp [b']; rw [hrb']; omega
 have hbcrank:ids.idxOf b' < ids.idxOf c:=by dsimp [b']; rw [hrb']; omega
 have hab':a≠b':=by intro h; rw [← h,hra] at hbrank; omega
 have hb'c:b'≠c:=by intro h; rw [h] at hbcrank; omega
 have hs₁':Q₁.solids X={a,b',c}:=by
  dsimp [Q₁]
  rw [hs₁,hsolids]
  exact z1616 a b c b' hab hbc
 have hb'small:v b' < (1/3:ℝ):=hsmall b' hb'L
 have hQ₁mass:=z1138 Q₁ v X a b' c hab' hac hb'c hs₁'
 have hQ₁value:Q₁.z3 v X= W.z3 v X:=he₁.values X
 have hQ₁ids:ids= z4 v Q₁.live.toList:=by rw [he₁.live]; exact hids
 have hQ₁X:X∈Q₁.z0:=by rw [he₁.z0]; exact hX
 have hcX₁:c∈Q₁.solids X:=by simp [hs₁']
 have hwhole₁:∀ e∈Q₁.live,IsPebble v e→ ∃ Y,Q₁.location e= some Y:=by
  intro e he hp
  have heW:e∈W.live:=he₁.live ▸ he
  obtain ⟨Y,hY⟩:=hwhole e heW hp
  have hm:W.z49 {e}:=by
   intro q hq
   have heq:q= e:=Finset.mem_singleton.mp hq
   subst q
   exact ⟨heW,Y,hY⟩
  exact (he₁.materialized {e} hm e (by simp)).2
 have havoidc:t < ids.idxOf c→ ∀ e∈Q₁.solids X,e≠c→ ids.idxOf e≠t:=by
  intro _ e he hne
  have he:e= a∨e= b'∨e= c:=by simpa [hs₁'] using! he
  rcases he with rfl | rfl | rfl
  ·omega
  ·have hh:ids.idxOf b'≤ ell:=by dsimp [b']; rw [hrb']; exact min_le_left _ _
   omega
  ·contradiction
 have hfundc:∀ u,ids[t]?= some u→ t < ids.idxOf c→ v u-v c≤ Q₁.fluid X:=by
  intro u hu _
  have hvu:v u < (7/27:ℝ):=by rwa [identityValueAt_of_getElem?_eq_some hu] at hlate
  rcases hfund with hprep | hclean | hdef
  ·linarith [hprep.1]
  ·linarith
  ·linarith [hdef.1]
 obtain ⟨hQ,he₂,hs₂,hc'L,hpc',hrc',hvcc',hf₂⟩:=
  Q₁.z652 v X ids t c hQ₁ids hQ₁ hQ₁X hcX₁ hc hwhole₁ havoidc hfundc
 let c':=z50 ids t c
 have hc'L':c'∈W.live:=he₁.live ▸ hc'L
 have hb'c'rank:ids.idxOf b' < ids.idxOf c':=by
  dsimp [c']; rw [hrc']
  have hh:ids.idxOf b'≤ ell:=by dsimp [b']; rw [hrb']; exact min_le_left _ _
  omega
 have hs₂':(W.z74 v X ids ell t b c).solids X={a,b',c'}:=by
  change (Q₁.z127 v X ids t c).solids X=_
  rw [hs₂,hs₁']
  exact z1615 a b' c c' hac hb'c
 have hlast:t < ids.idxOf c→ v c' < (7/27:ℝ):=by
  intro hn
  have hcM:c∈ids:=by rw [hids]; exact (z47 v _ c).mpr (Finset.mem_toList.mpr hcL)
  have htlen:t < ids.length:=hn.trans (List.idxOf_lt_length_of_mem hcM)
  have hu:=List.getElem?_eq_getElem htlen
  have hval:v ids[t] < (7/27:ℝ):=by rwa [identityValueAt_of_getElem?_eq_some hu] at hlate
  simpa only [c',z50,if_pos hn,hu,Option.getD_some] using! hval
 refine ⟨hQ,he₁.trans he₂,hs₂',hb'L,hc'L',hpb',hpc',hrb',hrc',
  hbrank,hb'c'rank,?_,?_,?_⟩
 ·change (Q₁.z127 v X ids t c).fluid X=_
  rw [hf₂]
  change Q₁.fluid X-(v c'-v c)=_
  linarith
 ·intro hn
  linarith [hlast hn]
 ·intro hvc'
  by_cases hn:t < ids.idxOf c
  ·linarith [hlast hn]
  ·have he:c'= c:=by simp [c',z50,hn]
   change v a+v b'+v c' < (25/27:ℝ)
   rw [he]
   linarith
noncomputable def z51 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C):z1 Id C:=
 W.z11 v X (W.solids X) (fun _ => Y) (z21 (W.fluid X) Y)
theorem z263 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (hW:W.z6 v) (hX:X∈W.z0)
  (hY:Y∈W.z0) (hXY:X≠Y) :
  let Q:=W.z51 v X Y
  Q.z6 v∧Q.z0= W.z0.erase X∧
   Q.live= W.live \ W.solids X∧Q.registry= W.registry∧
   Q.z0.card+1= W.z0.card∧
   ∀ c∈Q.z0,
    Q.solids c= W.solids c∧
    Q.fluid c= W.fluid c+z21 (W.fluid X) Y c∧
    Q.z3 v c= W.z3 v c+z21 (W.fluid X) Y c∧
    Q.deficits c= z34 (W.deficits c)
     (W.z3 v c+z21 (W.fluid X) Y c)∧
    (Q.deficits c).length≤(W.deficits c).length∧
    ∀ τ,W.z20 v c τ→ Q.z20 v c τ:=by
 classical
 have hsub:W.solids X⊆W.solids X ∪ W.solids Y:=Finset.subset_union_left
 refine ⟨W.z189 v X Y _ hW hX hY hXY hsub,rfl,rfl,
  W.z119 v X _ _ _ (W.z190 _ X (Finset.Subset.refl _)),
  W.z273 v X _ _ _ hX,?_⟩
 intro c hc
 have hc':c∈W.z0.erase X:=hc
 have hcX:c≠X:=(Finset.mem_erase.mp hc').1
 have hd:Disjoint (W.solids c) (W.solids X):=W.z35 hcX
 have hs:(W.z51 v X Y).solids c= W.solids c:=by
  rw [z51,z226,W.z186 X _ _ _ hc']
  simp [Finset.sdiff_eq_self_of_disjoint hd]
 have hf:(W.z51 v X Y).fluid c=
   W.fluid c+z21 (W.fluid X) Y c:=rfl
 have hdelta:W.z160 v X (W.solids X) (fun _ => Y)
   (z21 (W.fluid X) Y) c= z21 (W.fluid X) Y c:=by
  rw [W.z849 v X _ _ _ c (Finset.Subset.refl _) hcX]
  simp
 have hvalue:(W.z51 v X Y).z3 v c=
   W.z3 v c+z21 (W.fluid X) Y c:=by
  rw [z51,W.z307 v X _ _ _ c hc',hdelta]
 have hlist:(W.z51 v X Y).deficits c=
   z34 (W.deficits c) (W.z3 v c+z21 (W.fluid X) Y c):=by
  rw [z51,W.z195 v X _ _ _ c hc',hdelta]
 have hgain:=z202 (W.fluid X) Y c (hW.1.z43 X hX)
 refine ⟨hs,hf,hvalue,hlist,
  W.z405 v X _ _ _ c hW (Finset.Subset.refl _) hc' hgain,?_⟩
 intro τ hp
 obtain ⟨p⟩:=hp
 rw [z20,hs,hf]
 exact ⟨{ p with
  otherFluid:=p.otherFluid+z21 (W.fluid X) Y c
  otherFluid_nonneg:=add_nonneg p.otherFluid_nonneg hgain
  fluid_eq:=by linarith [p.fluid_eq]
  otherValue:=by linarith [p.otherValue] }⟩
theorem z1281 (W Q:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (h:W.z55 Q v X) (hQ:Q.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y) :
  (Q.z51 v X Y).z3 v Y= W.z3 v Y+Q.fluid X∧
  (Q.z51 v X Y).deficits Y=
   z34 (W.deficits Y) (W.z3 v Y+Q.fluid X)∧
  (Q.z51 v X Y).fluid Y= Q.fluid Y+Q.fluid X∧
  W.fluid Y+Q.fluid X≤(Q.z51 v X Y).fluid Y:=by
 have hX':X∈Q.z0:=h.z0 ▸ hX
 have hY':Y∈Q.z0:=h.z0 ▸ hY
 have hs:=(Q.z263 v X Y hQ hX' hY' hXY).2.2.2.2.2 Y
  (show Y∈Q.z0.erase X from Finset.mem_erase.mpr ⟨hXY.symm,hY'⟩)
 have hv:=hs.2.2.1
 have hl:=hs.2.2.2.1
 have hf:=hs.2.1
 simp only [z21,ite_true] at hv hl hf
 simp only [h.values Y,h.lists Y hY] at hv hl
 refine ⟨hv,hl,hf,?_⟩
 rw [hf]
 have hout:=h.outsideFluid Y hXY.symm
 linarith
theorem z582 (W Q:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (s:ℝ) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hq:q∈W.solids Y)
  (hI:(W.z90 v X Y q).z55 Q v X)
  (hQ:Q.z6 v)
  (hF:Q.fluid X=(W.z90 v X Y q).z3 v X-s) :
  let R:=Q.z51 v X Y
  let δ:=z128 (W.deficits X)
  Q.fluid X= W.z3 v X+δ-s∧
   R.z3 v Y= W.z3 v Y+W.z3 v X-s∧
   R.deficits Y= z34
    (z34 (W.deficits Y) (W.z3 v Y-δ))
    (W.z3 v Y-δ+Q.fluid X)∧
   W.fluid Y+v q+W.z3 v X-s≤ R.fluid Y:=by
 have hp:=W.z349 v X Y q hW.2 hXY hq
 have hr:=z1281 (W.z90 v X Y q) Q v X Y
  hI hQ hX hY hXY
 have hf:Q.fluid X= W.z3 v X+z128 (W.deficits X)-s:=by
  rw [hF,hp.1]
 refine ⟨hf,?_,?_,?_⟩
 ·rw [hr.1,hp.2.1,hf]
  ring
 ·rw [hr.2.1,hp.2.2.2.2.2.1,hp.2.1]
 ·have hh:=hr.2.2.2
  rw [hp.2.2.2.1,hf] at hh
  linarith
theorem z1064 (W Q:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (s:ℝ) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hq:q∈W.solids Y)
  (hI:(W.z90 v X Y q).z55 Q v X)
  (hQ:Q.z6 v)
  (hF:Q.fluid X=(W.z90 v X Y q).z3 v X-s)
  (hd:0≤ z128 (W.deficits X))
  (hgain:s < W.z3 v X) :
  let R:=Q.z51 v X Y
  z128 (W.deficits X) < Q.fluid X∧
   W.z3 v Y < R.z3 v Y∧
   (R.deficits Y).length≤(W.deficits Y).length:=by
 have hr:=z582 W Q v X Y q s hW hX hY hXY hq hI hQ hF
 have hret:z128 (W.deficits X) < Q.fluid X:=by
  rw [hr.1]
  linarith
 refine ⟨hret,?_,?_⟩
 ·rw [hr.2.1]
  linarith
 ·rw [hr.2.2.1]
  exact z1591 _ _ _ _ (hW.2 Y hY) hd hret.le
theorem z1065 (W Q:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (s:ℝ) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hq:q∈W.solids Y)
  (hI:(W.z90 v X Y q).z55 Q v X)
  (hQ:Q.z6 v)
  (hF:Q.fluid X=(W.z90 v X Y q).z3 v X-s)
  (hvalue:(8/9:ℝ)≤ W.z3 v X) (hs:s < (25/27:ℝ)) :
  let R:=Q.z51 v X Y
  let B:=max 0 (s-W.z3 v X)
  0≤ B∧B < (1/27:ℝ)∧
   W.z3 v Y-B≤ R.z3 v Y∧
   v q-B≤ R.fluid Y:=by
 have hr:=z582 W Q v X Y q s hW hX hY hXY hq hI hQ hF
 have hb0:=le_max_left (0:ℝ) (s-W.z3 v X)
 have hbb:=le_max_right (0:ℝ) (s-W.z3 v X)
 refine ⟨hb0,max_lt (by norm_num) (by linarith),?_,?_⟩
 ·rw [hr.2.1]
  linarith
 ·have hf0:=hW.1.z43 Y hY
  have hf:=hr.2.2.2
  linarith
theorem z1069 (R:z1 Id C) (v:Id→ ℝ)
  (Y:C) (hrep:R.z25 v) (hp:R.z2 v Y=2)
  (hmax:∀ e∈R.live,v e < (1/3:ℝ))
  (hv:(8/9:ℝ)≤ R.z3 v Y):R.z20 v Y (4/9):=by
 have hcard:(R.solids Y).card=2:=by
  rw [← R.z65 v hrep Y]
  exact hp
 obtain ⟨a,b,hab,hs⟩:=Finset.card_eq_two.mp hcard
 have ha:a∈R.solids Y:=by simp [hs]
 have hb:b∈R.solids Y:=by simp [hs]
 have hpa:=(R.z16 v Y a).mp ((R.z65 v hrep Y).symm ▸ ha)
 have hpb:=(R.z16 v Y b).mp ((R.z65 v hrep Y).symm ▸ hb)
 exact R.z497 v Y a b (4/9) hab hs hpa.2 hpb.2
  (by linarith [hmax a ((R.z8 Y a).mp ha).1])
  (by linarith [hmax b ((R.z8 Y b).mp hb).1]) (by linarith)
theorem z1605 (R:z1 Id C) (v:Id→ ℝ)
  (Y:C) (q B:ℝ) (hrep:R.z25 v) (hp:R.z2 v Y=3)
  (hmax:∀ e∈R.live,v e < (1/3:ℝ))
  (hB:B < (1/27:ℝ)) (hq:(2/9:ℝ)≤ q)
  (hfluid:q-B≤ R.fluid Y) (hvalue:1-B≤ R.z3 v Y) :
  R.z20 v Y (4/9):=by
 have hcard:(R.solids Y).card=3:=by
  rw [← R.z65 v hrep Y]
  exact hp
 obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0 < (R.solids Y).card by omega)
 have hpe:=((R.z16 v Y e).mp ((R.z65 v hrep Y).symm ▸ he)).2
 obtain ⟨a,ha⟩:=z126 (R.solids Y) v he hpe
 have herase:((R.solids Y).erase a).card=2:=by
  rw [Finset.card_erase_of_mem ha.1,hcard]
 obtain ⟨b,c,hbc,hrest⟩:=Finset.card_eq_two.mp herase
 have hb:b∈(R.solids Y).erase a:=by simp [hrest]
 have hc:c∈(R.solids Y).erase a:=by simp [hrest]
 have hab:=(Finset.mem_erase.mp hb).1.symm
 have hac:=(Finset.mem_erase.mp hc).1.symm
 have hs:R.solids Y={a,b,c}:=by rw [← Finset.insert_erase ha.1,hrest]
 have hpb:=((R.z16 v Y b).mp
  ((R.z65 v hrep Y).symm ▸ Finset.mem_of_mem_erase hb)).2
 have hpc:=((R.z16 v Y c).mp
  ((R.z65 v hrep Y).symm ▸ Finset.mem_of_mem_erase hc)).2
 have hba:=ha.value_le (Finset.mem_of_mem_erase hb) hpb
 have hca:=ha.value_le (Finset.mem_of_mem_erase hc) hpc
 have hav:=hmax a ((R.z8 Y a).mp ha.1).1
 rcases le_total (v c) (v b) with hcb | hbcv
 ·exact R.z950 v Y a b c q B hab hac hbc hs ha
   hba hcb hav hB hq hfluid hvalue
 ·have hs':R.solids Y={a,c,b}:=by simpa only [Finset.pair_comm c b] using! hs
  exact R.z950 v Y a c b q B hac hab hbc.symm hs' ha
   hca hbcv hav hB hq hfluid hvalue
theorem z200 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hrep:W.z25 v) :
  (W.z11 v X S route γ).z25 v:=by
 intro e he
 have heold:e∈W.live:=(Finset.mem_sdiff.mp he).1
 change (∃ c,(if W.location e= some X then some (route e) else W.location e)= some c)↔ _
 by_cases hx:W.location e= some X
 ·simp only [if_pos hx]
  exact iff_of_true ⟨_,rfl⟩ ((hrep e heold).mp ⟨X,hx⟩)
 ·simpa only [if_neg hx] using! hrep e heold
theorem z504 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hS:S⊆W.solids X) {c:C} (hc:c∈W.z0.erase X) :
  W.solids c⊆(W.z11 v X S route γ).solids c:=by
 rw [z226,z186 W X S route γ hc]
 intro e he
 apply Finset.mem_union_left
 refine Finset.mem_sdiff.mpr ⟨he,?_⟩
 intro hs
 exact Finset.disjoint_left.mp (W.z35 (Finset.mem_erase.mp hc).1) he (hS hs)
theorem z1432 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind) (hS:S⊆W.solids X)
  {c:C} (hc:c∈W.z0.erase X) (hγ:0≤γ c)
  (hd:(W.z11 v X S route γ).z3 v c < 1) :
  ((W.solids X \ S).filter (fun e => route e= c))=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro e he
 have hex:e∈W.solids X:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
 have hp:IsPebble v e:=((hreg.core W v).representation e ((W.z8 X e).mp hex).1).mp
  ⟨X,((W.z8 X e).mp hex).2⟩
 have hs:v e≤∑ j∈(W.solids X \ S).filter (fun j => route j= c),v j:=
  Finset.single_le_sum (fun j hj => hW.1.value_nonneg j
   ((W.z8 X j).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1).1) he
 have hbase:=hreg.z193 W v c (Finset.mem_of_mem_erase hc)
 rw [W.z450 v X S route γ c hS hc] at hd
 change (2/9:ℝ)≤ v e at hp
 linarith
theorem z990 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind) (hS:S⊆W.solids X)
  {c:C} (hc:c∈W.z0.erase X) (hγ:0≤γ c)
  (hd:(W.z11 v X S route γ).z3 v c < 1) :
  (W.z11 v X S route γ).solids c= W.solids c:=by
 rw [z226,z186 W X S route γ hc,
  W.z1432 v X S route γ hW hreg hS hc hγ hd,
  Finset.union_empty]
 apply Finset.sdiff_eq_self_iff_disjoint.mpr
 exact (W.z35 (Finset.mem_erase.mp hc).1).mono_right hS
theorem z1067 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind)
  (hS:S⊆W.solids X) (hγ:∀ c∈W.z0.erase X,0≤γ c) :
  (W.z11 v X S route γ).z58 v kind:=by
 let V:=W.z11 v X S route γ
 have hcore:=hreg.core W v
 have hrep:V.z25 v:=W.z200 v X S route γ hcore.representation
 have hmin:∀ c∈V.z0,2≤ V.z2 v c:=by
  intro c hc
  have hs:=W.z504 v X S route γ hS hc
  rw [(W.z65 v hcore.representation c).symm,
   (V.z65 v hrep c).symm] at hs
  exact (hcore.min_two c (Finset.mem_of_mem_erase hc)).trans (Finset.card_le_card hs)
 have hgain:∀ c∈V.z0,W.z3 v c≤ V.z3 v c:=
  fun c hc => W.z280 v X S route γ c hW.1 hS hc (hγ c hc)
 have hwater:V.z18 v≤ W.z18 v:=
  W.z146 V v v (Finset.sdiff_subset) (fun _ _ => le_rfl) (fun _ _ _ => rfl)
 have hlen:∀ c∈V.z0,(V.deficits c).length≤(W.deficits c).length:=
  fun c hc => W.z405 v X S route γ c hW hS hc (hγ c hc)
 have hsame:∀ c∈V.z0,V.z3 v c < 1→ V.z2 v c= W.z2 v c:=by
  intro c hc hd
  unfold z2 pebbles
  rw [W.z990 v X S route γ hW hreg hS hc (hγ c hc) hd]
 have hprotect:∀ c∈V.z0,V.z3 v c < 1→
   W.z20 v c (4/9)→ V.z20 v c (4/9):=by
  intro c hc hd hp
  obtain ⟨p⟩:=hp
  unfold z20
  rw [W.z990 v X S route γ hW hreg hS hc (hγ c hc) hd]
  exact ⟨p.addFluid (γ c) (hγ c hc)⟩
 cases kind with
 | z87 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_⟩
  ·intro c hc hd
   exact hprotect c hc hd (hreg.protection c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   have hh:=hreg.count c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd)
   have hl:=hlen c hc
   change V.z2 v c+(V.deficits c).length≤4
   rw [hsame c hc hd]
   omega
  ·intro c hc a ha
   have he:=z192 (W.deficits c) (W.z3 v c)
    (W.z160 v X S route γ c) (2/27) (hW.2 c (Finset.mem_of_mem_erase hc))
    (W.z380 v X S route γ c hW.1 hS (Finset.mem_erase.mp hc).1 (hγ c hc))
    (hreg.entry_lt c (Finset.mem_of_mem_erase hc))
   rw [show V.deficits c= z34 (W.deficits c)
    (W.z3 v c+W.z160 v X S route γ c) from
     W.z195 v X S route γ c hc] at ha
   exact he a ha
 | z82 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_,?_⟩
  ·intro c hc hd
   rw [hsame c hc hd]
   exact hreg.z242 c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd)
  ·intro c hc hd
   exact hprotect c hc hd (hreg.protection c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   exact (hlen c hc).trans (hreg.entries_le c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   exact (hreg.value_gt c (Finset.mem_of_mem_erase hc) ((hgain c hc).trans_lt hd)).trans_le (hgain c hc)
 | z59 =>
  exact ⟨⟨hmin,hrep⟩,fun c hc => (hreg.clean c (Finset.mem_of_mem_erase hc)).trans (hgain c hc),
   hwater.trans_lt hreg.water_lt⟩
omit [LinearOrder Id] in
private theorem z866 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) {c:C} (hc:c∈W.z0)
  (hv:1≤ W.z3 v c):W.deficits c=[]:=
 (z180 (hW.2 c hc).1).mp
  ((hW.2 c hc).2.trans ((z71 _).mpr hv))
private theorem z1545 (L:List ℝ) (cap:ℝ) (hc:0 < cap)
  (h:∀ e∈L,e < cap):z128 L < cap:=by
 cases L with
 | nil => exact hc
 | cons a tail =>
  cases tail with
  | nil => exact hc
  | cons b rest =>
   cases rest with
   | nil => exact max_lt (h a (by simp)) (h b (by simp))
   | cons c rest => exact hc
theorem z1595 (W Q:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q:Id) (s:ℝ) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hpX:W.z2 v X=2) (hpY:3≤ W.z2 v Y)
  (hq:q∈W.pebbles v Y)
  (hI:(W.z90 v X Y q).z55 Q v X)
  (hQ:Q.z6 v)
  (hF:Q.fluid X=(W.z90 v X Y q).z3 v X-s)
  (hs:s < (25/27:ℝ)) (hmax:∀ e∈W.live,v e < (1/3:ℝ)) :
  (Q.z51 v X Y).z58 v kind:=by
 classical
 let M:=W.z90 v X Y q
 let R:=Q.z51 v X Y
 let δ:=z128 (W.deficits X)
 have hcore:=hreg.core W v
 have hqs:=((W.z16 v Y q).mp hq).1
 have hqp:=((W.z16 v Y q).mp hq).2
 have hp:=W.z349 v X Y q hW.2 hXY hqs
 have hpcount:=W.z344 v X Y q hXY hq
 have hQX:X∈Q.z0:=hI.z0 ▸ hX
 have hQY:Y∈Q.z0:=hI.z0 ▸ hY
 have hdel:=Q.z263 v X Y hQ hQX hQY hXY
 have hR:R.z6 v:=hdel.1
 have hRY:Y∈R.z0:=Finset.mem_erase.mpr ⟨hXY.symm,hQY⟩
 have hMR:M.z25 v:=W.z371 v X Y q hcore.representation hq
 have hQR:Q.z25 v:=hI.z315 hMR
 have hRR:R.z25 v:=Q.z200 v X _ _ _ hQR
 have hlive:R.live⊆W.live:=by
  intro e he
  have he':e∈Q.live:=(Finset.mem_sdiff.mp he).1
  simpa only [hI.live,z298] using! he'
 have hRmax:∀ e∈R.live,v e < (1/3:ℝ):=fun e he => hmax e (hlive he)
 have hcold:∀ c∈R.z0,c∈W.z0:=by
  intro c hc
  have hc':c∈Q.z0:=Finset.mem_of_mem_erase hc
  simpa only [hI.z0,z721] using! hc'
 have hcX:∀ c∈R.z0,c≠X:=fun _ hc => (Finset.mem_erase.mp hc).1
 have hcount:∀ c∈R.z0,R.z2 v c= M.z2 v c:=by
  intro c hc
  unfold z2 pebbles
  rw [(hdel.2.2.2.2.2 c hc).1]
  exact hI.pebbleCounts c
 have hcountY:R.z2 v Y+1= W.z2 v Y:=by
  rw [hcount Y hRY]
  exact hpcount.2.1
 have hcountOther:∀ c∈R.z0,c≠Y→ R.z2 v c= W.z2 v c:=by
  intro c hc hcY
  rw [hcount c hc]
  exact hpcount.2.2 c (hcX c hc) hcY
 have hmin:∀ c∈R.z0,2≤ R.z2 v c:=by
  intro c hc
  by_cases hcY:c= Y
  ·subst c; omega
  ·rw [hcountOther c hc hcY]
   exact hcore.min_two c (hcold c hc)
 have hother:∀ c∈R.z0,c≠Y→
   R.z3 v c= W.z3 v c∧R.deficits c= W.deficits c∧
   (W.z20 v c (4/9)→ R.z20 v c (4/9)):=by
  intro c hc hcY
  have hmc:=hp.2.2.2.2.2.2.2 c (hcold c hc) (hcX c hc) hcY
  have hdc:=hdel.2.2.2.2.2 c hc
  have hv:R.z3 v c= W.z3 v c:=by
   rw [hdc.2.2.1,hI.values c,hmc.2.2.1]
   simp [z21,hcY]
  have hl:R.deficits c= W.deficits c:=by
   rw [hdc.2.2.2.1,hI.lists c (show c∈M.z0 from hcold c hc),hmc.2.2.2,
    hI.values c,hmc.2.2.1]
   simp only [z21,if_neg hcY,add_zero]
   exact (z319 _ _ _ (hW.2 c (hcold c hc))).2.2.2 rfl
  refine ⟨hv,hl,?_⟩
  intro hprot
  have hMprot:M.z20 v c (4/9):=by
   change Nonempty (z98 (M.solids c) (M.fluid c) v (4/9))
   rw [show M.solids c= W.solids c from hmc.1,show M.fluid c= W.fluid c from hmc.2.1]
   exact hprot
  exact hdc.2.2.2.2.2 (4/9) (hI.protection c (hcX c hc) (4/9) hMprot)
 have hwater:R.z18 v≤ W.z18 v:=
  W.z146 R v v hlive (fun _ _ => le_rfl) (fun _ _ _ => rfl)
 have hb:=hreg.z415 W v hW X hX hpX
 have hd0:0≤δ:=(z679 _ _ (hW.2 X hX) hb.1 hb.2.1 hb.2.2).1
 have hr:=z582 W Q v X Y q s hW hX hY hXY hqs hI hQ hF
 have hret0:0≤ Q.fluid X:=hQ.1.z43 X hQX
 have hlenPlus:(R.deficits Y).length≤(W.deficits Y).length+1:=by
  rw [hr.2.2.1]
  exact (z227 _ _ _ (z428 _ _ (hW.2 Y hY).1)
   hret0).trans (z699 _ _ _ (hW.2 Y hY) hd0)
 cases kind with
 | z87 =>
  have hB:=z1065 W Q v X Y q s hW hX hY hXY hqs hI hQ hF
   (hreg.z193 W v X hX) hs
  let B:=max 0 (s-W.z3 v X)
  have hentry:∀ e∈R.deficits Y,e < (2/27:ℝ):=by
   rw [hr.2.2.1]
   exact z810 _ _ _ _ _ (hW.2 Y hY) hd0
    (z1545 _ _ (by norm_num) (hreg.entry_lt X hX)) hret0 (hreg.entry_lt Y hY)
  have hbigClean:5≤ W.z2 v Y→ 1≤ R.z3 v Y:=by
   intro h5
   have h4:4≤(R.solids Y).card:=by
    rw [← R.z65 v hRR Y]
    change 4≤ R.z2 v Y
    omega
   have hsum:((R.solids Y).card:ℝ)*(2/9)≤∑ e∈R.solids Y,v e:=by
    calc
     _=∑ _∈R.solids Y,(2/9:ℝ):=by simp
     _≤_:=Finset.sum_le_sum (fun e he => ((R.z16 v Y e).mp
      ((R.z65 v hRR Y).symm ▸ he)).2)
   have h4r:(4:ℝ)≤((R.solids Y).card:ℝ):=by exact_mod_cast h4
   have hf:=hB.2.2.2
   have hb':=hB.2.1
   change (2/9:ℝ)≤ v q at hqp
   unfold z3
   linarith
  have hdonor:R.z3 v Y < 1→
    R.z20 v Y (4/9)∧R.z2 v Y+(R.deficits Y).length≤4:=by
   intro hdef
   have hlt5:W.z2 v Y < 5:=by
    by_contra hn
    exact not_lt_of_ge (hbigClean (by omega)) hdef
   by_cases hp3:W.z2 v Y=3
   ·have hpR:R.z2 v Y=2:=by omega
    have hvY:(25/27:ℝ) < W.z3 v Y:=by
     by_cases hdY:W.z3 v Y < 1
     ·exact (hreg.z1133 W v hW hY hp3 hdY).2
     ·linarith
    have hvR:(8/9:ℝ)≤ R.z3 v Y:=by linarith [hB.2.2.1,hB.2.1]
    have hlY:(W.deficits Y).length≤1:=by
     by_cases hdY:W.z3 v Y < 1
     ·have hh:=hreg.count Y hY hdY; omega
     ·rw [z866 W v hW hY (le_of_not_gt hdY)]; simp
    exact ⟨R.z1069 v Y hRR hpR hRmax hvR,by omega⟩
   ·have hp4:W.z2 v Y=4:=by omega
    have hpR:R.z2 v Y=3:=by omega
    have hvY:=hreg.z104 W v hW hY (by omega)
    have hlY:=z866 W v hW hY hvY
    have hval:1-B≤ R.z3 v Y:=by linarith [hB.2.2.1]
    exact ⟨R.z1605 v Y (v q) B hRR hpR hRmax hB.2.1 hqp
     hB.2.2.2 hval,by simp only [hlY,List.length_nil,zero_add] at hlenPlus; omega⟩
  refine ⟨⟨hmin,hRR⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_⟩
  ·intro c hc hd
   by_cases hcY:c= Y
   ·subst c; exact (hdonor hd).1
   ·exact (hother c hc hcY).2.2 (hreg.protection c (hcold c hc)
     (by rwa [(hother c hc hcY).1] at hd))
  ·intro c hc hd
   by_cases hcY:c= Y
   ·subst c; exact (hdonor hd).2
   ·rw [hcountOther c hc hcY,(hother c hc hcY).2.1]
    exact hreg.count c (hcold c hc) (by rwa [(hother c hc hcY).1] at hd)
  ·intro c hc e he
   by_cases hcY:c= Y
   ·subst c; exact hentry e he
   ·rw [(hother c hc hcY).2.1] at he
    exact hreg.entry_lt c (hcold c hc) e he
 | z82 =>
  have hvX:(25/27:ℝ) < W.z3 v X:=by
   by_cases hdX:W.z3 v X < 1
   ·exact hreg.value_gt X hX hdX
   ·linarith
  have hg:=z1064 W Q v X Y q s hW hX hY hXY hqs hI hQ hF hd0 (hs.trans hvX)
  have hdonor:R.z3 v Y < 1→
    R.z2 v Y=2∧R.z20 v Y (4/9)∧
    (R.deficits Y).length≤2∧(25/27:ℝ) < R.z3 v Y:=by
   intro hdY
   have hdold:W.z3 v Y < 1:=hg.2.1.trans hdY
   have hp3:W.z2 v Y=3:=by
    have hh:=hreg.z242 Y hY hdold; omega
   have hpR:R.z2 v Y=2:=by omega
   have hv:=(hreg.value_gt Y hY hdold).trans hg.2.1
   exact ⟨hpR,R.z1069 v Y hRR hpR hRmax (by linarith),
    hg.2.2.trans (hreg.entries_le Y hY hdold),hv⟩
  refine ⟨⟨hmin,hRR⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_,?_⟩
  ·intro c hc hd
   by_cases hcY:c= Y
   ·subst c; exact Or.inl (hdonor hd).1
   ·rw [hcountOther c hc hcY]
    exact hreg.z242 c (hcold c hc) (by rwa [(hother c hc hcY).1] at hd)
  ·intro c hc hd
   by_cases hcY:c= Y
   ·subst c; exact (hdonor hd).2.1
   ·exact (hother c hc hcY).2.2 (hreg.protection c (hcold c hc)
     (by rwa [(hother c hc hcY).1] at hd))
  ·intro c hc hd
   by_cases hcY:c= Y
   ·subst c; exact (hdonor hd).2.2.1
   ·rw [(hother c hc hcY).2.1]
    exact hreg.entries_le c (hcold c hc) (by rwa [(hother c hc hcY).1] at hd)
  ·intro c hc hd
   by_cases hcY:c= Y
   ·subst c; exact (hdonor hd).2.2.2
   ·rw [(hother c hc hcY).1]
    exact hreg.value_gt c (hcold c hc) (by rwa [(hother c hc hcY).1] at hd)
 | z59 =>
  refine ⟨⟨hmin,hRR⟩,?_,hwater.trans_lt hreg.water_lt⟩
  intro c hc
  by_cases hcY:c= Y
  ·subst c
   change 1≤ R.z3 v Y
   rw [hr.2.1]
   linarith [hreg.clean X hX,hreg.clean Y hY]
  ·rw [(hother c hc hcY).1]
   exact hreg.clean c (hcold c hc)
end z1
def z398 (ell rb rc r:ℕ):ℕ:=
 if r=0 then 0 else if r= ell then rb else rc
private theorem z1721 (ell t rb rc:ℕ)
  (hell:0 < ell) (hellt:ell < t) (hrb:0 < rb) (hrbc:rb < rc)
  (hrbell:rb≤ ell) (hrct:rc≤ t) :
  (∀ r∈[0,ell,t],z398 ell rb rc r∈[0,rb,rc])∧
  (∀ r∈[0,ell,t],∀ s∈[0,ell,t],
   z398 ell rb rc r= z398 ell rb rc s→ r= s)∧
  (∀ r∈[0,ell,t],z398 ell rb rc r≤ r):=by
 have hell0:ell≠0:=by omega
 have ht0:t≠0:=by omega
 have htell:t≠ell:=by omega
 refine ⟨?_,?_,?_⟩
 ·intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [z398,hell0,ht0,htell]
 ·intro r hr s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr hs
  intro he
  unfold z398 at he
  split_ifs at he <;> omega
 ·intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;>
   simp only [z398,if_true,hell0,ht0,htell,if_false] <;> omega
noncomputable def z309 {G Id:Type*} [DecidableEq G] [DecidableEq Id]
  (real:List G) (ids:List Id) (a b c:Id) (ell t:ℕ)
  (hreal:real.Nodup) (hids:ids.Nodup)
  (ha:a∈ids) (hb:b∈ids) (hc:c∈ids)
  (hra:ids.idxOf a=0) (hrb:0 < ids.idxOf b) (hrbc:ids.idxOf b < ids.idxOf c)
  (hell:0 < ell) (hellt:ell < t)
  (hrbell:ids.idxOf b≤ ell) (hrct:ids.idxOf c≤ t) :
  z83 real ids
   (fun g => decide (g∈z22 real [0,ell,t]))
   (fun e => decide (e∈({a,b,c}:Finset Id))):=by
 have hh:=z1721 ell t (ids.idxOf b) (ids.idxOf c)
  hell hellt hrb hrbc hrbell hrct
 have hpos:0 < ids.length:=List.length_pos_of_mem ha
 have hfull:∀ r∈[0,ids.idxOf b,ids.idxOf c],r < ids.length:=by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  ·exact hpos
  ·exact List.idxOf_lt_length_of_mem hb
  ·exact List.idxOf_lt_length_of_mem hc
 have hp:z22 ids [0,ids.idxOf b,ids.idxOf c]=[a,b,c]:=by
  have hag:ids[0]?= some a:=by rw [← hra]; exact List.getElem?_idxOf ha
  simp [z22,hag,List.getElem?_idxOf hb,List.getElem?_idxOf hc]
 have cert:=z416 real ids [0,ell,t] [0,ids.idxOf b,ids.idxOf c]
  (z398 ell (ids.idxOf b) (ids.idxOf c)) hreal hids hpos hh.1 hh.2.1 hh.2.2 hfull
 simpa only [hp,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using! cert
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z728 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) (X Y:C) (a b c:Id) (ell t:ℕ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hvalid:W.z7 v w i U)
  (hsolids:W.solids X={a,b,c})
  (hra:(z4 v W.live.toList).idxOf a=0)
  (hrb:0 < (z4 v W.live.toList).idxOf b)
  (hrbc:(z4 v W.live.toList).idxOf b < (z4 v W.live.toList).idxOf c)
  (hell:0 < ell) (hellt:ell < t)
  (hrbell:(z4 v W.live.toList).idxOf b≤ ell)
  (hrct:(z4 v W.live.toList).idxOf c≤ t) :
  (W.z51 v X Y).z7 v w i nextU:=by
 have hmem:∀ e∈({a,b,c}:Finset Id),e∈z4 v W.live.toList:=by
  intro e he
  apply (z47 v _ e).mpr
  apply Finset.mem_toList.mpr
  exact (z8 W X e).mp (hsolids ▸ he) |>.1
 have cert:=z309 (z17 U) (z4 v W.live.toList)
  a b c ell t (z145 U) (z38 v W.live.nodup_toList)
  (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp)) hra hrb hrbc hell hellt hrbell hrct
 apply W.z117 v X _ _ _ step i ho hn hvalid
 simpa only [hranks,z27,List.mem_toFinset,hsolids] using! cert
noncomputable def z84 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (ids:List Id) (ell t:ℕ) (b c:Id):z1 Id C:=
 (W.z74 v X ids ell t b c).z51 v X Y
theorem z767 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) (X Y:C) (ids:List Id)
  (a b c:Id) (ell t:ℕ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hvalid:W.z7 v w i U)
  (hids:ids= z4 v W.live.toList) (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (hsolids:W.solids X={a,b,c})
  (ha:IsPebble v a) (hb:IsPebble v b) (hc:IsPebble v c)
  (hra:ids.idxOf a=0) (hrb:0 < ids.idxOf b)
  (hrbc:ids.idxOf b < ids.idxOf c) (hell:0 < ell) (hellt:ell < t)
  (hwhole:∀ e∈W.live,IsPebble v e→ ∃ Z,W.location e= some Z)
  (hsmall:∀ e∈W.live,v e < (1/3:ℝ))
  (hlate:z29 ids v t < (7/27:ℝ)) (hfund:W.z540 v X c) :
  let R:=W.z74 v X ids ell t b c
  let Q:=W.z84 v X Y ids ell t b c
  let b':=z50 ids ell b
  let c':=z50 ids t c
  Q.z6 v∧Q.z7 v w i nextU∧
   Q.z0= W.z0.erase X∧
   Q.live= W.live \ {a,b',c'}∧Q.registry= W.registry∧
   Q.z0.card+1= W.z0.card∧
   R.fluid X= W.z3 v X-(v a+v b'+v c')∧
   ∀ Z∈Q.z0,
    Q.solids Z= R.solids Z∧
    Q.z2 v Z= W.z2 v Z∧
    Q.fluid Z= R.fluid Z+z21 (R.fluid X) Y Z∧
    W.fluid Z≤ R.fluid Z∧
    Q.z3 v Z= W.z3 v Z+z21 (R.fluid X) Y Z∧
    Q.deficits Z= z34 (W.deficits Z)
     (W.z3 v Z+z21 (R.fluid X) Y Z)∧
    (Q.deficits Z).length≤(W.deficits Z).length∧
    ∀ τ,W.z20 v Z τ→ Q.z20 v Z τ:=by
 obtain ⟨hR,he,hs,hb'L,hc'L,hpb',hpc',hrb',hrc',hb'pos,hb'c',hf,_,_⟩:=
  W.z653 v X ids a b c ell t hids hW hX hsolids ha hb hc
   hra hrb hrbc hell hellt hwhole hsmall hlate hfund
 let R:=W.z74 v X ids ell t b c
 have hRX:X∈R.z0:=he.z0 ▸ hX
 have hRY:Y∈R.z0:=he.z0 ▸ hY
 obtain ⟨hQ,hcontainers,hlive,hregistry,hcard,hsurv⟩:=
  R.z263 v X Y hR hRX hRY hXY
 have hRvalid:R.z7 v w i U:=by
  intro r
  rw [he.live]
  exact hvalid r
 have hRids:z4 v R.live.toList= ids:=by rw [he.live,← hids]
 have hQvalid:=R.z728 v X Y a
  (z50 ids ell b) (z50 ids t c) ell t
  step hranks i ho hn hRvalid hs (by rwa [hRids]) (by rwa [hRids])
  (by rwa [hRids]) hell hellt
  (by rw [hRids,hrb']; exact min_le_left _ _)
  (by rw [hRids,hrc']; exact min_le_left _ _)
 refine ⟨hQ,hQvalid,hcontainers.trans (congrArg (fun S => S.erase X) he.z0),
  ?_,hregistry.trans he.registry,?_,hf,?_⟩
 ·change (R.z51 v X Y).live=_
  rw [hlive,he.live,hs]
 ·change (R.z51 v X Y).z0.card+1=_
  rw [hcard,he.z0]
 ·intro Z hZ
  have hz:=hsurv Z hZ
  have hZW:Z∈W.z0:=by
   have hZR:=Finset.mem_of_mem_erase (hcontainers ▸ hZ)
   exact he.z0 ▸ hZR
  have hZX:Z≠X:=(Finset.mem_erase.mp (hcontainers ▸ hZ)).1
  have hpeb:(R.z51 v X Y).z2 v Z= W.z2 v Z:=by
   unfold z2 pebbles
   rw [hz.1]
   exact he.pebbleCounts Z
  refine ⟨hz.1,hpeb,hz.2.1,he.outsideFluid Z hZX,?_,?_,?_,?_⟩
  ·exact hz.2.2.1.trans (congrArg (fun z => z+z21 (R.fluid X) Y Z) (he.values Z))
  ·change (R.z51 v X Y).deficits Z=_
   rw [hz.2.2.2.1,he.lists Z hZW,he.values Z]
  ·rw [← he.lists Z hZW]
   exact hz.2.2.2.2.1
  ·intro τ hp
   exact hz.2.2.2.2.2 τ (he.protection Z hZX τ hp)
theorem z1598 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind)
  (X:C) (a e:Id) (ell t:ℕ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hvalid:W.z7 v w i U)
  (hX:X∈W.z0) (hpX:W.z2 v X=2)
  (ha:a∈W.solids X) (har:(z4 v W.live.toList).idxOf a=0)
  (hP:2*W.z0.card < (W.z5 v).card)
  (he:e∈W.live) (herank:(z4 v W.live.toList).idxOf e=2*W.z0.card)
  (helate:v e < (7/27:ℝ)) (hmax:∀ q∈W.live,v q < (1/3:ℝ))
  (hell:0 < ell) (hellt:ell < t)
  (hlt:z29 (z4 v W.live.toList) v t < (7/27:ℝ)) :
  ∃ (M:z1 Id C) (Y:C) (q b c:Id),
   W.z611 M v X Y e q∧
   let ids:=z4 v W.live.toList
   let R:=(M.z90 v X Y q).z84 v X Y ids ell t b c
   R.z6 v∧R.z58 v kind∧R.z7 v w i nextU∧
   R.z0= W.z0.erase X∧R.z0.card+1= W.z0.card∧
   R.live= W.live \ {a,z50 ids ell b,z50 ids t c}∧
   z50 ids ell b∈W.live∧z50 ids t c∈W.live∧
   IsPebble v a∧IsPebble v (z50 ids ell b)∧
   IsPebble v (z50 ids t c)∧
   ids.idxOf a=0∧0 < ids.idxOf (z50 ids ell b)∧
   ids.idxOf (z50 ids ell b) < ids.idxOf (z50 ids t c):=by
 obtain ⟨M,Y,q,b,c,horigin,hM,hregM,hcontainers,hlive,_hvalues,_hlists,hcounts,
  hY,hYX,hpY,hq,hN,hrep,hsolids,hpa,hpb,hpc,hbr,hbcr,hclate,hval,_hlen,_hmin⟩:=
  W.z1597 v hW hreg X a e hX hpX ha har hP he herank helate hmax
 let ids:=z4 v W.live.toList
 let N:=M.z90 v X Y q
 let Q:=N.z74 v X ids ell t b c
 let b':=z50 ids ell b
 let c':=z50 ids t c
 have hids:ids= z4 v N.live.toList:=by simp only [N,z298,hlive,ids]
 have hNX:X∈N.z0:=hcontainers ▸ hX
 have hNY:Y∈N.z0:=hY
 have hwhole:∀ z∈N.live,IsPebble v z→ ∃ d,N.location z= some d:=
  fun z hz hp => (hrep z hz).mpr hp
 have hsmall:∀ z∈N.live,v z < (1/3:ℝ):=by
  intro z hz
  exact hmax z (by simpa only [N,z298,hlive] using! hz)
 have hfund:N.z540 v X c:=Or.inl ⟨hval,hclate⟩
 obtain ⟨hQ,hI,_hsQ,hbL,hcL,hpb',hpc',_hrb',_hrc',hbpos,hbcpos,hf,_hcond,hlast⟩:=
  N.z653 v X ids a b c ell t hids hN hNX hsolids hpa hpb hpc
   har hbr hbcr hell hellt hwhole hsmall hlt hfund
 have hNv:N.z7 v w i U:=by
  intro r
  simpa only [N,z298,hlive] using! hvalid r
 have hround:=N.z767 v X Y ids a b c ell t step hranks i ho hn hNv
  hids hN hNX hNY hYX.symm hsolids hpa hpb hpc har hbr hbcr hell hellt hwhole hsmall hlt hfund
 have htype:=z1595 M Q v X Y q (v a+v b'+v c') hM hregM
  (hcontainers ▸ hX) hY hYX.symm ((hcounts X).trans hpX) hpY hq hI hQ hf (hlast hclate)
  (fun z hz => hmax z (hlive ▸ hz))
 refine ⟨M,Y,q,b,c,horigin,hround.1,htype,hround.2.1,?_,?_,?_,?_,?_,hpa,hpb',hpc',har,hbpos,hbcpos⟩
 ·exact hround.2.2.1.trans (congrArg (fun s => s.erase X) hcontainers)
 ·exact hround.2.2.2.2.2.1.trans (congrArg Finset.card hcontainers)
 ·exact hround.2.2.2.1.trans (congrArg (fun s => s \ {a,b',c'}) hlive)
 ·simpa only [N,z298,hlive] using! hbL
 ·simpa only [N,z298,hlive] using! hcL
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z55.z680 {W Q:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z55 Q v X)
  (Y:C) {kind:z125} (hW:W.z6 v) (hQ:Q.z6 v)
  (hreg:W.z58 v kind) (hX:X∈W.z0) (hY:Y∈W.z0)
  (hXY:X≠Y):(Q.z51 v X Y).z58 v kind:=by
 let R:=Q.z51 v X Y
 have hXQ:X∈Q.z0:=h.z0 ▸ hX
 have hYQ:Y∈Q.z0:=h.z0 ▸ hY
 have hd:=Q.z263 v X Y hQ hXQ hYQ hXY
 have hcore:=hreg.core W v
 have hrep:=Q.z200 v X (Q.solids X) (fun _ => Y)
  (z21 (Q.fluid X) Y) (h.z315 hcore.representation)
 have hcold:∀ c∈R.z0,c∈W.z0:=by
  intro c hc
  exact h.z0 ▸ (Finset.mem_of_mem_erase hc)
 have hcount:∀ c∈R.z0,R.z2 v c= W.z2 v c:=by
  intro c hc
  unfold z2 pebbles
  rw [(hd.2.2.2.2.2 c hc).1]
  exact h.pebbleCounts c
 have hmin:∀ c∈R.z0,2≤ R.z2 v c:=by
  intro c hc
  rw [hcount c hc]
  exact hcore.min_two c (hcold c hc)
 have hfluid0:=hQ.1.z43 X hXQ
 have hgain:∀ c∈R.z0,W.z3 v c≤ R.z3 v c:=by
  intro c hc
  rw [(hd.2.2.2.2.2 c hc).2.2.1,h.values c]
  exact le_add_of_nonneg_right (z202 _ _ _ hfluid0)
 have hlen:∀ c∈R.z0,(R.deficits c).length≤(W.deficits c).length:=by
  intro c hc
  rw [← h.lists c (hcold c hc)]
  exact (hd.2.2.2.2.2 c hc).2.2.2.2.1
 have hprot:∀ c∈R.z0,W.z20 v c (4/9)→ R.z20 v c (4/9):=by
  intro c hc hp
  exact (hd.2.2.2.2.2 c hc).2.2.2.2.2 (4/9)
   (h.protection c (Finset.mem_erase.mp hc).1 (4/9) hp)
 have hlive:R.live⊆W.live:=by
  intro e he
  exact h.live ▸ (Finset.mem_sdiff.mp he).1
 have hwater:=W.z146 R v v hlive (fun _ _ => le_rfl) (fun _ _ _ => rfl)
 cases kind with
 | z87 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_⟩
  ·intro c hc hd
   exact hprot c hc (hreg.protection c (hcold c hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   have hh:=hreg.count c (hcold c hc) ((hgain c hc).trans_lt hd)
   have hl:=hlen c hc
   change R.z2 v c+(R.deficits c).length≤4
   rw [hcount c hc]
   omega
  ·intro c hc e he
   have hlist:=(hd.2.2.2.2.2 c hc).2.2.2.1
   rw [h.lists c (hcold c hc),h.values c] at hlist
   rw [hlist] at he
   exact z192 _ _ _ _ (hW.2 c (hcold c hc))
    (z202 _ _ _ hfluid0) (hreg.entry_lt c (hcold c hc)) e he
 | z82 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_,?_⟩
  ·intro c hc hd
   rw [hcount c hc]
   exact hreg.z242 c (hcold c hc) ((hgain c hc).trans_lt hd)
  ·intro c hc hd
   exact hprot c hc (hreg.protection c (hcold c hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   exact (hlen c hc).trans (hreg.entries_le c (hcold c hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   exact (hreg.value_gt c (hcold c hc) ((hgain c hc).trans_lt hd)).trans_le (hgain c hc)
 | z59 =>
  exact ⟨⟨hmin,hrep⟩,fun c hc => (hreg.clean c (hcold c hc)).trans (hgain c hc),
   hwater.trans_lt hreg.water_lt⟩
omit [DecidableEq C] in
theorem z311 (W:z1 Id C) (v:Id→ ℝ)
  (a:Id) (ha:a∈W.live) (hpa:IsPebble v a)
  (hr:(z4 v W.live.toList).idxOf a=0):z44 W.live v a:=by
 refine ⟨ha,hpa,?_⟩
 intro e he _
 let ids:=z4 v W.live.toList
 have ham:a∈ids:=by simp [ids,ha]
 have hem:e∈ids:=by simp [ids,he]
 have hla:=List.idxOf_lt_length_of_mem ham
 have hle:=List.idxOf_lt_length_of_mem hem
 letI:Std.Refl (z86 v):=⟨fun _ => Or.inr ⟨rfl,le_rfl⟩⟩
 have hh:=(z155 v W.live.toList).rel_get_of_le
  (a:=⟨ids.idxOf a,hla⟩) (b:=⟨ids.idxOf e,hle⟩) (by change ids.idxOf a≤_; rw [hr]; omega)
 have hh':z86 v ids[ids.idxOf a] ids[ids.idxOf e]:=hh
 simpa only [List.getElem_idxOf hla,List.getElem_idxOf hle] using! hh'
noncomputable def z139 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a y:Id):ℝ:=
 W.fluid X-max 0 (1-((∑ e∈W.solids X,v e)-v a+v y))
noncomputable def z101 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a y:Id):z1 Id C:=
 W.exchange v X Y {a} {y} (W.z139 v X a y)
theorem z640 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (y:Id) (hall:∀ e∈W.solids Y,IsPebble v e)
  (hy:z44 (W.solids Y) v y) (hp:W.z20 v Y (4/9)) :
  (4/9:ℝ)-v y≤ W.fluid Y:=by
 obtain ⟨p⟩:=hp
 obtain ⟨p,_⟩:=p.canonical hy.1 hy.2.1
 have he:p.nonpebbles=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hs:=p.nonpebbles_subset he
  exact p.nonpebbles_not_pebble e he (hall e hs)
 have hf:=hy.unique p.first_rank
 have hv:=p.isolatedValue
 rw [he,Finset.sum_empty,add_zero,← hf] at hv
 linarith [p.fluid_eq,p.otherFluid_nonneg]
theorem z1059 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a y:Id)
  (hW:W.z6 v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.solids X) (hfirst:z44 W.live v a)
  (hy:z44 (W.solids Y) v y)
  (hcleanX:1≤ W.z3 v X) (hpY:W.z2 v Y≤3)
  (hallY:∀ e∈W.solids Y,IsPebble v e)
  (hYtype:1≤ W.z3 v Y∨W.z20 v Y (4/9))
  (hmax:∀ e∈W.live,v e < (1/3:ℝ)) :
  let Q:=W.z101 v X Y a y
  let δ:=W.z139 v X a y
  Q.z6 v∧Q.z0= W.z0∧Q.live= W.live∧Q.registry= W.registry∧
   (W.z25 v→ Q.z25 v)∧(∀ c,Q.z2 v c= W.z2 v c)∧
   a∈Q.solids Y∧(1:ℝ)≤ Q.z3 v X∧
   W.z3 v Y≤ Q.z3 v Y∧
   -(v a-v y)≤δ∧δ≤ W.fluid X∧-δ < W.fluid Y∧
   Q.fluid X= max 0 (1-((∑ e∈W.solids X,v e)-v a+v y))∧
   Q.fluid Y= W.fluid Y+δ∧
   (∀ c∈W.z0,c≠X→
    W.z3 v c≤ Q.z3 v c∧
    Q.deficits c= z34 (W.deficits c) (Q.z3 v c)∧
    (W.z20 v c (4/9)→ Q.z20 v c (4/9))):=by
 classical
 let Q:=W.z101 v X Y a y
 let d:=v a-v y
 let δ:=W.z139 v X a y
 have has:=Finset.singleton_subset_iff.mpr ha
 have hys:=Finset.singleton_subset_iff.mpr hy.1
 have hay:a∉W.solids Y:=fun he => Finset.disjoint_left.mp (W.z35 hXY) ha he
 have hyx:y∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he hy.1
 have hyl:=((W.z8 Y y).mp hy.1).1
 have had:0≤ d:=sub_nonneg.mpr (hfirst.value_le hyl hy.2.1)
 have hva:=hmax a hfirst.1
 have hvy:=hmax y hyl
 have hfundY:d < W.fluid Y:=by
  by_cases hdY:W.z3 v Y < 1
  ·have hprot:W.z20 v Y (4/9):=hYtype.resolve_left (not_le_of_gt hdY)
   have hf:=z640 W v Y y hallY hy hprot
   dsimp [d]
   linarith
  ·have hsum:(∑ e∈W.solids Y,v e)≤3*v y:=by
    have hle:=Finset.sum_le_sum (s:=W.solids Y) (f:=v) (g:=fun _ => v y)
     (fun e he => hy.value_le he (hallY e he))
    simp only [Finset.sum_const,nsmul_eq_mul] at hle
    have hp:(W.solids Y).card≤3:=by
     have heq:W.pebbles v Y= W.solids Y:=Finset.filter_eq_self.mpr hallY
     rw [← heq]; exact hpY
    have hpr:((W.solids Y).card:ℝ)≤3:=by exact_mod_cast hp
    have hyle:0≤ v y:=hW.1.value_nonneg y hyl
    nlinarith
   unfold z3 at hdY
   dsimp [d]
   linarith
 have hdlo:-d≤δ:=by
  have hf0:=hW.1.z43 X hX
  have hneed:max 0 (1-((∑ e∈W.solids X,v e)-v a+v y))≤ W.fluid X+d:=by
   apply max_le
   ·linarith
   ·unfold z3 at hcleanX
    dsimp [d]
    linarith
  dsimp [δ,z139]
  linarith
 have hdhi:δ≤ W.fluid X:=sub_le_self _ (le_max_left _ _)
 have hfund:-δ < W.fluid Y:=by linarith
 have hQ:Q.z6 v:=W.z239 v X Y {a} {y} δ hW hX hY hXY has hys hdhi hfund.le
 have hsolY:Q.solids Y= insert a ((W.solids Y).erase y):=by
  rw [show Q= W.exchange v X Y {a} {y} δ from rfl,z111,W.z204 X Y {a} {y} δ hXY has hys]
  simp [Finset.sdiff_singleton_eq_erase,Finset.union_singleton]
 have hvalX:Q.z3 v X= W.z3 v X-d-δ:=by
  rw [show Q= W.exchange v X Y {a} {y} δ from rfl,z254,
   W.z327 v X Y {a} {y} δ hXY has hys]
  simp only [Finset.sum_singleton]
  dsimp [d]
  ring
 have hvalY:Q.z3 v Y= W.z3 v Y+d+δ:=by
  rw [show Q= W.exchange v X Y {a} {y} δ from rfl,z254,
   W.z262 v X Y {a} {y} δ hXY has hys]
  simp only [Finset.sum_singleton]
  dsimp [d]
  ring
 have hfY:Q.fluid Y= W.fluid Y+δ:=W.z164 X Y {a} {y} δ hXY
 have hclean:1≤ Q.z3 v X:=by
  rw [hvalX]
  have hh:=le_max_right (0:ℝ) (1-((∑ e∈W.solids X,v e)-v a+v y))
  dsimp [δ,z139,d]
  unfold z3
  linarith
 have hgY:W.z3 v Y≤ Q.z3 v Y:=by rw [hvalY]; linarith
 have hrepQ:W.z25 v→ Q.z25 v:=by
  intro hrep e he
  have heold:e∈W.live:=he
  by_cases hea:e= a
  ·subst e
   exact iff_of_true ⟨Y,by simp [Q,z101,exchange,z53]⟩ hfirst.2.1
  ·by_cases hey:e= y
   ·subst e
    exact iff_of_true ⟨X,by simp [Q,z101,exchange,z53,hea]⟩ hy.2.1
   ·simpa [Q,z101,exchange,z53,hea,hey] using! hrep e heold
 have hcounts:∀ c,Q.z2 v c= W.z2 v c:=
  fun c => W.z515 v hXY ha hy.1 hfirst.2.1 hy.2.1 c
 refine ⟨hQ,rfl,rfl,W.z215 v X Y {a} {y} δ has hys,hrepQ,hcounts,
  ?_,hclean,hgY,hdlo,hdhi,hfund,?_,hfY,?_⟩
 ·rw [hsolY]; exact Finset.mem_insert_self _ _
 ·rw [show Q.fluid X= W.fluid X-δ from W.z184 X Y {a} {y} δ hXY]
  dsimp [δ,z139]
  ring
 ·intro c hc hcX
  by_cases hcY:c= Y
  ·subst c
   refine ⟨hgY,rfl,?_⟩
   intro hprot
   have hf:=z640 W v Y y hallY hy hprot
   have hv:=W.z345 v Y (4/9) hprot
   have hfirstQ:z44 (Q.solids Y) v a:=by
    refine ⟨by rw [hsolY]; exact Finset.mem_insert_self _ _,hfirst.2.1,?_⟩
    intro e he hp
    exact hfirst.2.2 e ((Q.z8 Y e).mp he).1 hp
   have hFnew:(4/9:ℝ)-v a≤ Q.fluid Y:=by rw [hfY]; dsimp [d] at hdlo; linarith
   exact ⟨(z372 (Q.solids Y) (Q.fluid Y) v (4/9) a hfirstQ
    (by linarith) hFnew (by change 2*(4/9)≤ Q.z3 v Y; linarith)).toWhole⟩
  ·have hv:=W.z255 v X Y {a} {y} δ c hcX hcY has hys
   have hf:=W.z196 X Y {a} {y} δ c hcX hcY
   have hsc:=W.z153 X Y {a} {y} δ c hcX hcY has hys
   refine ⟨le_of_eq hv.symm,rfl,?_⟩
   intro hp
   change Nonempty (z98 (Q.solids c) (Q.fluid c) v (4/9))
   rw [show Q.solids c= W.solids c from hsc,show Q.fluid c= W.fluid c from hf]
   exact hp
theorem z1590 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a y:Id) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.solids X) (hfirst:z44 W.live v a)
  (hy:z44 (W.solids Y) v y)
  (hpX:4≤ W.z2 v X) (hpY:W.z2 v Y≤3)
  (hmax:∀ e∈W.live,v e < (1/3:ℝ)) :
  let Q:=W.z101 v X Y a y
  Q.z6 v∧Q.z58 v kind∧
   Q.z0= W.z0∧Q.live= W.live∧Q.registry= W.registry∧
   a∈Q.solids Y∧(∀ c,Q.z2 v c= W.z2 v c):=by
 let Q:=W.z101 v X Y a y
 have hcore:=hreg.core W v
 have hcleanX:1≤ W.z3 v X:=by
  cases kind with
  | z87 => exact hreg.z104 W v hW hX hpX
  | z82 => exact hreg.z104 W v hX hpX
  | z59 => exact hreg.clean X hX
 have hYtype:1≤ W.z3 v Y∨W.z20 v Y (4/9):=by
  by_cases hclean:1≤ W.z3 v Y
  ·exact Or.inl hclean
  ·apply Or.inr
   have hd:W.z3 v Y < 1:=lt_of_not_ge hclean
   cases kind with
   | z87 => exact hreg.protection Y hY hd
   | z82 => exact hreg.protection Y hY hd
   | z59 => exact False.elim (hclean (hreg.clean Y hY))
 obtain ⟨hQ,hcontainers,hlive,hregistry,hrep,hcounts,haY,hclean,_hgainY,_hlo,_hhi,_hfund,_hfX,_hfY,houtside⟩:=
  W.z1059 v X Y a y hW hX hY hXY ha hfirst hy hcleanX hpY
   (fun e he => (hcore.representation e ((W.z8 Y e).mp he).1).mp
    ⟨Y,((W.z8 Y e).mp he).2⟩) hYtype hmax
 have hmin:∀ c∈Q.z0,2≤ Q.z2 v c:=by
  intro c hc
  rw [hcounts c]
  exact hcore.min_two c hc
 have hwater:Q.z18 v= W.z18 v:=rfl
 have hlen:∀ c∈W.z0,c≠X→ (Q.deficits c).length≤(W.deficits c).length:=by
  intro c hc hcX
  have he:=houtside c hc hcX
  rw [he.2.1]
  have hh:=z227 (W.deficits c) (W.z3 v c)
   (Q.z3 v c-W.z3 v c) (hW.2 c hc) (sub_nonneg.mpr he.1)
  simpa only [add_sub_cancel] using! hh
 have htype:Q.z58 v kind:=by
  cases kind with
  | z87 =>
   refine ⟨⟨hmin,hrep hcore.representation⟩,hwater ▸ hreg.water_lt,?_,?_,?_⟩
   ·intro c hc hd
    have hcX:c≠X:=by rintro rfl; exact not_lt_of_ge hclean hd
    have hh:=houtside c hc hcX
    exact hh.2.2 (hreg.protection c hc (hh.1.trans_lt hd))
   ·intro c hc hd
    have hcX:c≠X:=by rintro rfl; exact not_lt_of_ge hclean hd
    have hh:=hreg.count c hc ((houtside c hc hcX).1.trans_lt hd)
    have hl:=hlen c hc hcX
    change Q.z2 v c+(Q.deficits c).length≤4
    rw [hcounts c]
    omega
   ·intro c hc e he
    by_cases hcX:c= X
    ·subst c
     have hz:Q.deficits X=[]:=(z180 (hQ.2 X hc).1).mp
      ((hQ.2 X hc).2.trans ((z71 _).mpr hclean))
     simp only [hz,List.not_mem_nil] at he
    ·have hh:=houtside c hc hcX
     rw [hh.2.1] at he
     have hentry:=z192 (W.deficits c) (W.z3 v c)
      (Q.z3 v c-W.z3 v c) (2/27) (hW.2 c hc)
      (sub_nonneg.mpr hh.1) (hreg.entry_lt c hc) e
     exact hentry (by simpa only [add_sub_cancel] using! he)
  | z82 =>
   refine ⟨⟨hmin,hrep hcore.representation⟩,hwater ▸ hreg.water_lt,?_,?_,?_,?_⟩
   ·intro c hc hd
    have hcX:c≠X:=by rintro rfl; exact not_lt_of_ge hclean hd
    rw [hcounts c]
    exact hreg.z242 c hc ((houtside c hc hcX).1.trans_lt hd)
   ·intro c hc hd
    have hcX:c≠X:=by rintro rfl; exact not_lt_of_ge hclean hd
    have hh:=houtside c hc hcX
    exact hh.2.2 (hreg.protection c hc (hh.1.trans_lt hd))
   ·intro c hc hd
    have hcX:c≠X:=by rintro rfl; exact not_lt_of_ge hclean hd
    exact (hlen c hc hcX).trans (hreg.entries_le c hc ((houtside c hc hcX).1.trans_lt hd))
   ·intro c hc hd
    have hcX:c≠X:=by rintro rfl; exact not_lt_of_ge hclean hd
    have hh:=houtside c hc hcX
    exact (hreg.value_gt c hc (hh.1.trans_lt hd)).trans_le hh.1
  | z59 =>
   refine ⟨⟨hmin,hrep hcore.representation⟩,?_,hwater ▸ hreg.water_lt⟩
   intro c hc
   by_cases hcX:c= X
   ·subst c; exact hclean
   ·exact (hreg.clean c hc).trans (houtside c hc hcX).1
 exact ⟨hQ,htype,hcontainers,hlive,hregistry,haY,hcounts⟩
theorem z1589 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a:Id) {kind:z125} (hW:W.z6 v)
  (hreg:W.z58 v kind) (hX:X∈W.z0)
  (ha:a∈W.solids X) (hr:(z4 v W.live.toList).idxOf a=0)
  (hpX:4≤ W.z2 v X)
  (hnotall:¬ ∀ c∈W.z0,4≤ W.z2 v c)
  (hmax:∀ e∈W.live,v e < (1/3:ℝ)) :
  ∃ Y y,Y∈W.z0∧Y≠X∧z44 (W.solids Y) v y∧
   let Q:=W.z101 v X Y a y
   Q.z6 v∧Q.z58 v kind∧Q.z0= W.z0∧
    Q.live= W.live∧Q.registry= W.registry∧a∈Q.solids Y∧
    (Q.z2 v Y=2∨Q.z2 v Y=3)∧
    (∀ c,Q.z2 v c= W.z2 v c):=by
 classical
 push_neg at hnotall
 obtain ⟨Y,hY,hpY⟩:=hnotall
 have hYX:Y≠X:=by rintro rfl; omega
 have hcore:=hreg.core W v
 have hp2:=hcore.min_two Y hY
 have hn:(W.pebbles v Y).Nonempty:=Finset.card_pos.mp (by change 0 < W.z2 v Y; omega)
 obtain ⟨e,he⟩:=hn
 obtain ⟨y,hy⟩:=z126 (W.solids Y) v
  ((W.z16 v Y e).mp he).1 ((W.z16 v Y e).mp he).2
 have haL:=(W.z8 X a).mp ha
 have hpa:=(hcore.representation a haL.1).mp ⟨X,haL.2⟩
 have hfirst:=W.z311 v a haL.1 hpa hr
 obtain ⟨hQ,hregQ,hC,hL,hR,haQ,hcounts⟩:=W.z1590 v X Y a y hW hreg
  hX hY hYX.symm ha hfirst hy hpX (by omega) hmax
 refine ⟨Y,y,hY,hYX,hy,hQ,hregQ,hC,hL,hR,haQ,?_,hcounts⟩
 rw [hcounts Y]
 omega
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
inductive z231 (v:Id→ ℝ) (ids:List Id) (ell t:ℕ) :
  z1 Id C→ z1 Id C→ Prop where
 | unprepared (W:z1 Id C) (X Y:C) (b c:Id) :
   z231 v ids ell t W (W.z84 v X Y ids ell t b c)
 | prepared (W M:z1 Id C) (X Y:C) (e q b c:Id)
   (origin:W.z611 M v X Y e q) :
   z231 v ids ell t W
    ((M.z90 v X Y q).z84 v X Y ids ell t b c)
 | compressed (W R:z1 Id C) (X Y:C) (a y:Id)
   (next:z231 v ids ell t (W.z101 v X Y a y) R) :
   z231 v ids ell t W R
omit [DecidableEq C] in
theorem z505 (W R:z1 Id C) (v:Id→ ℝ)
  (a b c:Id) (ha:a∈W.live) (hb:b∈W.live) (hc:c∈W.live)
  (hpa:IsPebble v a) (hpb:IsPebble v b) (hpc:IsPebble v c)
  (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  (hlive:R.live= W.live \ {a,b,c}) :
  (R.z5 v).card+3=(W.z5 v).card:=by
 classical
 have hs:({a,b,c}:Finset Id)⊆W.z5 v:=by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [ha,hb,hc,hpa,hpb,hpc]
 have heq:R.z5 v= W.z5 v \ {a,b,c}:=by
  ext e
  simp only [z105,hlive,Finset.mem_sdiff]
  tauto
 rw [heq]
 have hh:=Finset.card_sdiff_add_card_eq_card hs
 simpa [hab,hac,hbc] using! hh
theorem z1066 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind)
  (X:C) (a:Id) (ell t:ℕ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hα:α i=1) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hvalid:W.z7 v w i U)
  (hX:X∈W.z0) (hpX:W.z2 v X≤3)
  (ha:a∈W.solids X) (har:(z4 v W.live.toList).idxOf a=0)
  (hk:1 < W.z0.card)
  (hP:3*W.z0.card≤(W.z5 v).card)
  (hmax:∀ q∈W.live,v q < (1/3:ℝ))
  (hell:0 < ell) (hellt:ell < t) (ht:2*W.z0.card≤ t)
  (hf:¬ z36 w α i
   (z22 (z17 U) (z12 W.z0.card .r2))) :
  ∃ R:z1 Id C,
   z231 v (z4 v W.live.toList) ell t W R∧
   R.z6 v∧R.z58 v kind∧R.z7 v w i nextU∧
   R.z0.card+1= W.z0.card∧
   (R.z5 v).card+3=(W.z5 v).card:=by
 classical
 let ids:=z4 v W.live.toList
 have hcore:=hreg.core W v
 have hpmin:=hcore.min_two X hX
 have haL:=((W.z8 X a).mp ha).1
 have hpa:=(hcore.representation a haL).mp ⟨X,((W.z8 X a).mp ha).2⟩
 have hlate:z29 ids v t < (7/27:ℝ):=
  W.z224 v w α i U (by omega) hα ho hn hvalid hf ht
 by_cases hp2:W.z2 v X=2
 ·have hP2:2*W.z0.card < (W.z5 v).card:=by omega
  have hlen:2*W.z0.card < ids.length:=by
   have hh:=Finset.card_le_card (Finset.filter_subset (IsPebble v) W.live)
   have hh':(W.z5 v).card≤ W.live.card:=hh
   simp only [ids,z85,Finset.length_toList]
   omega
  let e:=ids[2*W.z0.card]
  have he:e∈W.live:=Finset.mem_toList.mp ((z47 v _ e).mp (List.getElem_mem hlen))
  have her:ids.idxOf e=2*W.z0.card:=(z38 v W.live.nodup_toList).idxOf_getElem (2*W.z0.card) hlen
  have heval:v e < (7/27:ℝ):=by
   have hh:=W.z224 v w α i U (by omega) hα ho hn hvalid hf (le_refl (2*W.z0.card))
   change z29 ids v (2*W.z0.card) < (7/27:ℝ) at hh
   have hget:ids[2*W.z0.card]?= some e:=List.getElem?_eq_getElem hlen
   rwa [identityValueAt_of_getElem?_eq_some hget] at hh
  obtain ⟨M,Y,q,b,c,horigin,hR,hregR,hvalidR,_hcontainers,hcard,hlive,hbL,hcL,hpa',hpb,hpc,hra,hrb,hrbc⟩:=
   W.z1598 v hW hreg X a e ell t step hranks i ho hn hvalid
    hX hp2 ha har hP2 he her heval hmax hell hellt hlate
  let R:=(M.z90 v X Y q).z84 v X Y ids ell t b c
  let b':=z50 ids ell b
  let c':=z50 ids t c
  change 0 < ids.idxOf b' at hrb
  change ids.idxOf b' < ids.idxOf c' at hrbc
  have hra':ids.idxOf a=0:=hra
  have hab:a≠b':=by intro he; rw [← he,hra'] at hrb; omega
  have hac:a≠c':=by intro he; rw [← he,hra'] at hrbc; omega
  have hbc:b'≠c':=by intro he; rw [he] at hrbc; omega
  exact ⟨R,.prepared W M X Y e q b c horigin,hR,hregR,hvalidR,hcard,
   W.z505 R v a b' c' haL hbL hcL hpa' hpb hpc hab hac hbc hlive⟩
 ·have hp3:W.z2 v X=3:=by omega
  have hcard:(W.solids X).card=3:=by rw [← W.z65 v hcore.representation X]; exact hp3
  obtain ⟨b,c,hsolids,hbr,hbcr⟩:=W.z265 v X a ha hcard har
  have hbX:b∈W.solids X:=by simp [hsolids]
  have hcX:c∈W.solids X:=by simp [hsolids]
  have hpb:=(hcore.representation b ((W.z8 X b).mp hbX).1).mp ⟨X,((W.z8 X b).mp hbX).2⟩
  have hpc:=(hcore.representation c ((W.z8 X c).mp hcX).1).mp ⟨X,((W.z8 X c).mp hcX).2⟩
  have hfund:W.z540 v X c:=by
   by_cases hclean:1≤ W.z3 v X
   ·exact Or.inr (Or.inl hclean)
   ·have hd:W.z3 v X < 1:=lt_of_not_ge hclean
    apply Or.inr ∘ Or.inr
    cases kind with
    | z87 => exact ⟨(hreg.z1133 W v hW hX hp3 hd).2,hreg.protection X hX hd⟩
    | z82 => exact ⟨hreg.value_gt X hX hd,hreg.protection X hX hd⟩
    | z59 => exact False.elim (hclean (hreg.clean X hX))
  obtain ⟨Y,hY,hYX⟩:=Finset.exists_mem_ne hk X
  have hwhole:=hcore.z33 W v
  obtain ⟨hQ,hI,_hsolQ,hbL,hcL,hpb',hpc',_hrb',_hrc',hbpos,hbcpos,_hf,_hcond,_hfinal⟩:=
   W.z653 v X ids a b c ell t rfl hW hX hsolids hpa hpb hpc
    har hbr hbcr hell hellt hwhole hmax hlate hfund
  have hh:=W.z767 v X Y ids a b c ell t step hranks i ho hn hvalid
   rfl hW hX hY hYX.symm hsolids hpa hpb hpc har hbr hbcr hell hellt hwhole hmax hlate hfund
  let R:=W.z84 v X Y ids ell t b c
  let b':=z50 ids ell b
  let c':=z50 ids t c
  change 0 < ids.idxOf b' at hbpos
  change ids.idxOf b' < ids.idxOf c' at hbcpos
  have hra':ids.idxOf a=0:=har
  have hab:a≠b':=by intro he; rw [← he,hra'] at hbpos; omega
  have hac:a≠c':=by intro he; rw [← he,hra'] at hbcpos; omega
  have hbc:b'≠c':=by intro he; rw [he] at hbcpos; omega
  exact ⟨R,.unprepared W X Y b c,hh.1,hI.z680 Y hW hQ hreg hX hY hYX.symm,
   hh.2.1,hh.2.2.2.2.2.1,
   W.z505 R v a b' c' haL hbL hcL hpa hpb' hpc' hab hac hbc hh.2.2.2.1⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} {m:ℕ} [DecidableEq ι]
theorem z93.z143
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ} {ell t:ℕ}
  (hs:z93 w α A U (.allocate a ranks))
  (hr:ranks=[0,ell,t]) (hk:1 < A.card) :
  A.card≤ ell∧t= max (ell+1) (2*A.card)∧
   ¬ z41 A.toList (z17 U) (z36 w α)
    (z12 A.card .r2):=by
 cases (z174 w α A U _).mp hs with
 | pairReduction rule _ _ allowed _ _ _ _ =>
  rcases allowed with rfl | rfl | rfl <;> simp [z12] at hr
  omega
 | pairOrdinary h _ _ _ _ _ _ => simp [z23] at hr
 | tripleReduction _ _ _ _ _ =>
  simp [z12] at hr
  omega
 | tripleOrdinary h _ _ _ hf hl _ _ =>
  simp only [z99,Finset.length_toList,List.cons.injEq,true_and,
   and_true] at hr
  refine ⟨?_,?_,by simpa only [Finset.length_toList] using! hf⟩
  ·have hh:A.card≤ h:=by simpa only [Finset.length_toList] using! hl.1
   omega
  ·omega
 | bagReduction _ _ _ _ _ => simp [z12] at hr
 | bagOrdinary n _ _ hn _ hfirst _ _ =>
  have hh:=congrArg List.length hr
  have hn0:n=0:=by simpa [bagRanks,z109] using! hh
  exact False.elim (hn (by simpa [bagRanks,hn0] using! hfirst.2.1))
end MM
namespace MM
variable [G₀:z1154]
noncomputable def z1543 {Id:Type*} [DecidableEq Id] {m:ℕ}
  (U T:Finset (Fin m)) (ids:List Id) (hT:T⊆U) (hn:ids.Nodup)
  (hpos:0 < ids.length) (hlen:T.card≤ ids.length) :
  z83 (z17 U) ids
   (fun g => decide (g∈T)) (fun e => decide (e∈(ids.take T.card).toFinset)):=by
 classical
 let deleted:=(z17 U).filter (fun g => decide (g∈T))
 have hset:deleted.toFinset= T:=by
  ext g
  simp only [deleted,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  constructor
  ·exact fun h => h.2
  ·intro h
   exact ⟨by simpa [z17] using! hT h,h⟩
 have hdeln:deleted.Nodup:=(z145 U).filter _
 have hlength:deleted.length= T.card:=by
  rw [← hset,List.toFinset_card_of_nodup hdeln]
 have hmem:∀ g∈T,g∈deleted:=by
  intro g hg
  simpa only [← hset,List.mem_toFinset] using! hg
 have hbound:∀ g∈T,deleted.idxOf g < ids.length:=by
  intro g hg
  have hh:=List.idxOf_lt_length_of_mem (hmem g hg)
  omega
 let matchId:Fin m→ Id:=fun g =>
  if h:deleted.idxOf g < ids.length then ids[deleted.idxOf g] else ids[0]
 refine { matchIdentity:=matchId,maps:=?_,injective:=?_,rank_le:=?_ }
 ·intro g _ hg
  have hg:g∈T:=by simpa using! hg
  have hb:=hbound g hg
  simp only [matchId,dif_pos hb]
  refine ⟨List.getElem_mem hb,?_⟩
  simp only [decide_eq_true_eq,List.mem_toFinset]
  apply (List.mem_take_iff_idxOf_lt (List.getElem_mem hb)).mpr
  rw [hn.idxOf_getElem]
  simpa only [← hlength] using! List.idxOf_lt_length_of_mem (hmem g hg)
 ·intro g _ hg f _ hf heq
  have hg:g∈T:=by simpa using! hg
  have hf:f∈T:=by simpa using! hf
  simp only [matchId,dif_pos (hbound g hg),dif_pos (hbound f hf)] at heq
  have hi:=hn.getElem_inj_iff.mp heq
  have hg':=List.getElem?_idxOf (hmem g hg)
  rw [hi] at hg'
  exact Option.some.inj (hg'.symm.trans (List.getElem?_idxOf (hmem f hf)))
 ·intro g hg hd
  have hd:g∈T:=by simpa using! hd
  simp only [matchId,dif_pos (hbound g hd),hn.idxOf_getElem]
  let mask:=fun g:Fin m => decide (g∉T)
  have hf:z77 (z17 U) mask= deleted:=by
   simp [z77,mask,deleted]
  have hi:=z743 (z17 U) mask g hg (by simp [mask,hd])
  rw [hf] at hi
  rw [hi]
  unfold z133
  exact List.countP_le_length.trans (by simp)
namespace z37
variable {Id ι:Type*} [LinearOrder Id] {m:ℕ}
noncomputable def z284 (D:z37 Id) (v:Id→ ℝ) (s:ℕ):Finset Id:=
 ((z4 v D.live.toList).take s).toFinset
theorem z1076 (D:z37 Id) (v:Id→ ℝ) (s:ℕ) :
  D.z284 v s⊆D.live:=by
 intro e he
 have hm:=List.mem_of_mem_take (List.mem_toFinset.mp he)
 simpa using! hm
theorem z1622 (D:z37 Id) (v:Id→ ℝ) (s:ℕ) (hlen:s≤ D.live.card) :
  (D.z284 v s).card= s:=by
 rw [z284,List.toFinset_card_of_nodup ((z38 v D.live.nodup_toList).take)]
 simp only [List.length_take,z85,Finset.length_toList,Nat.min_eq_left hlen]
theorem z1621 (D:z37 Id) (v:Id→ ℝ) (s:ℕ)
  (hs:s≤(D.pebbles v).card) :
  ∀ e∈D.z284 v s,z1.IsPebble v e:=by
 intro e he
 have hm:=List.mem_toFinset.mp he
 have hel:=D.z1076 v s he
 have hem:e∈z4 v D.live.toList:=by simpa using! hel
 have hr:=(List.mem_take_iff_idxOf_lt hem).mp hm
 exact (D.z771 v e hel).mpr (lt_of_lt_of_le hr hs)
theorem z1623 (D:z37 Id) (v:Id→ ℝ) (k s:ℕ)
  (hk:0 < k) (hs:s≤3) (hD:D.z6 v)
  (hP:3*k≤(D.pebbles v).card) (hS:4*k≤(D.z173 v).card) :
  ((D.delete v (D.z284 v s)).pebbles v).card=(D.pebbles v).card - s∧
   3*(k - 1)≤((D.delete v (D.z284 v s)).pebbles v).card∧
   4*(k - 1)≤((D.delete v (D.z284 v s)).z173 v).card:=by
 classical
 have hlen:=D.z670 v hD
 have hcard:=D.z1622 v s (by omega)
 have hfilter:(D.z284 v s).filter (z1.IsPebble v)= D.z284 v s:=
  Finset.filter_eq_self.mpr (D.z1621 v s (by omega))
 have hp:=D.z1034 v (D.z284 v s) (D.z1076 v s)
 rw [hfilter,hcard] at hp
 have hsolid:=D.z1039 v (D.z284 v s)
 rw [hcard] at hsolid
 exact ⟨hp,by omega,by omega⟩
noncomputable def r3Packet (D:z37 Id) (v:Id→ ℝ) (k:ℕ):Finset Id:=
 (z22 (z4 v D.live.toList) (z12 k .r3)).toFinset
theorem z1560 (D:z37 Id) (v:Id→ ℝ) (k:ℕ) :
  D.r3Packet v k⊆D.live:=by
 intro e he
 simpa using! z373 _ _ (List.mem_toFinset.mp he)
theorem z1558 (D:z37 Id) (v:Id→ ℝ) (k:ℕ) :
  (D.r3Packet v k).card≤4:=by
 apply (List.toFinset_card_le _).trans
 have hh:=List.length_filterMap_le (f:=fun r => (z4 v D.live.toList)[r]?)
  (l:=z12 k .r3)
 simpa only [r3Packet,z22,z12,List.length_cons,List.length_nil] using! hh
theorem z1559 (D:z37 Id) (v:Id→ ℝ) (k:ℕ)
  (hk:0 < k) (hlen:3*k+1≤ D.live.card) :
  ((D.r3Packet v k).filter (z1.IsPebble v)).card=
   min 4 ((D.pebbles v).card - 3*(k - 1)):=by
 let W:z1 Id Unit:=⟨∅,D.live,fun _ => none,fun _ => 0,fun _ => []⟩
 exact W.z419 v hk .r3 hlen
theorem z1561 (D:z37 Id) (v:Id→ ℝ) (k:ℕ)
  (hk:0 < k) (hD:D.z6 v)
  (hP:3*k≤(D.pebbles v).card) (hS:4*k≤(D.z173 v).card) :
  ((D.delete v (D.r3Packet v k)).pebbles v).card=
   (D.pebbles v).card - (if (D.pebbles v).card=3*k then 3 else 4)∧
   3*(k - 1)≤((D.delete v (D.r3Packet v k)).pebbles v).card∧
   4*(k - 1)≤((D.delete v (D.r3Packet v k)).z173 v).card:=by
 classical
 have hlen:=D.z670 v hD
 have hp:=D.z1034 v (D.r3Packet v k) (D.z1560 v k)
 rw [D.z1559 v k hk (by omega)] at hp
 have hc:=D.z1558 v k
 have hs:=D.z1039 v (D.r3Packet v k)
 by_cases heq:(D.pebbles v).card=3*k
 ·simp only [if_pos heq]
  exact ⟨by omega,by omega,by omega⟩
 ·simp only [if_neg heq]
  exact ⟨by omega,by omega,by omega⟩
end z37
namespace z37
variable {Id ι:Type*} [LinearOrder Id] [DecidableEq ι] {m:ℕ}
noncomputable def z571 (D:z37 Id) (v:Id→ ℝ) (k:ℕ)
  (T:Finset (Fin m)):Finset Id:=
 if T.card≤3 then D.z284 v T.card else D.r3Packet v k
noncomputable def maintain (D:z37 Id) (v:Id→ ℝ) (k:ℕ)
  (T:Finset (Fin m)):z37 Id:=
 D.delete v (D.z571 v k T)
theorem z134 (D:z37 Id) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hD:D.z102 v w i U A.card) :
  2≤ A.card∧
   (D.maintain v A.card (z27 U step.ranks)).z102 v w i nextU nextA.card:=by
 classical
 have hnext:i∈nextA:=by
  rw [step.next_active]
  exact Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩
 have hnextpos:0 < nextA.card:=Finset.card_pos.mpr ⟨i,hnext⟩
 have hcard:=step.z46
 have hk:0 < A.card:=by omega
 have he:=D.z518 v w α i U A.card hk hα hD
 have he':(7 / 9:ℝ)*α i≤
   w.toValuation.val i (z27 U (z12 A.card .r3)):=he
 have hshape:=step.selection.z1624 hi he'
 have hlen:=D.z670 v hD.1
 have hSlive:=z459 U step.ranks
 have hk':nextA.card= A.card - 1:=by omega
 refine ⟨by omega,?_⟩
 by_cases hs:(z27 U step.ranks).card≤3
 ·have hcounts:=D.z1623 v A.card (z27 U step.ranks).card
   hk hs hD.1 hD.2.2.2.1 hD.2.2.2.2
  have cert:=z1543 U (z27 U step.ranks)
   (z4 v D.live.toList) hSlive (z38 v D.live.nodup_toList)
   (by simpa using! (show 0 < D.live.card by have hh:=hD.2.2.2.2; omega))
   (by simpa using! (show (z27 U step.ranks).card≤ D.live.card by
    have hh:=hD.2.2.2.2; omega))
  have hv:=D.z973 v step i (D.z284 v (z27 U step.ranks).card)
   ho hn hD.2.2.1 cert
  change (D.delete v (D.z571 v A.card (z27 U step.ranks))).z102 _ _ _ _ _
  rw [z571,if_pos hs,hk']
  exact ⟨D.z1147 v _ hD.1,D.z1073 v _ hD.2.1,
   hv,hcounts.2.1,hcounts.2.2⟩
 ·have hr:step.ranks= z12 A.card .r3:=hshape.resolve_left hs
  have hprefix:=D.z1562 v A.card hk hD.1 hD.2.2.2.2
  have cert:z83 (z17 U) (z4 v D.live.toList)
    (fun g => decide (g∈z27 U step.ranks))
    (fun e => decide (e∈D.r3Packet v A.card)):=by
   simpa only [hr,r3Packet] using! z418 U (z4 v D.live.toList)
    A.card hk .r3 (z38 v D.live.nodup_toList) hprefix
  have hv:=D.z973 v step i (D.r3Packet v A.card) ho hn hD.2.2.1 cert
  have hcounts:=D.z1561 v A.card hk hD.1 hD.2.2.2.1 hD.2.2.2.2
  change (D.delete v (D.z571 v A.card (z27 U step.ranks))).z102 _ _ _ _ _
  rw [z571,if_neg hs,hk']
  exact ⟨D.z1147 v _ hD.1,D.z1073 v _ hD.2.1,
   hv,hcounts.2.1,hcounts.2.2⟩
end z37
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
omit [LinearOrder Id] in
theorem RegularCore.z303 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.RegularCore v):W.z48 v:=by
 intro e he hw
 cases hl:W.location e with
 | none => rfl
 | some c =>
  have hp:=(h.representation e he).mp ⟨c,hl⟩
  unfold IsPebble at hp
  linarith
omit [LinearOrder Id] [DecidableEq C] in
theorem z1442 (W:z1 Id C) (v:Id→ ℝ)
  (hp:W.z56 v):W.z5 v⊆(z37.z66 W).z173 v:=by
 intro e he
 obtain ⟨hel,hpe⟩:=W.z105 v e |>.mp he
 obtain ⟨c,hc⟩:=hp e hel hpe
 have hpos:0 < v e:=lt_of_lt_of_le (by norm_num) hpe
 simp only [z37.z173,Finset.mem_filter,z37.z66]
 exact ⟨⟨hel,by simp [hc]⟩,hpos⟩
theorem RegularCore.z440 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m)) (k:ℕ)
  (hW:W.z28 v) (hc:W.z0.card= k)
  (hv:W.z7 v w i U) (hr:W.RegularCore v)
  (hfour:∀ c∈W.z0,4≤ W.z2 v c) :
  (z37.z66 W).z102 v w i U k:=by
 classical
 have hP:4*k≤(W.z5 v).card:=by
  have hh:=Finset.sum_le_sum hfour
  rw [W.z353 v hW hr.representation] at hh
  simpa only [Finset.sum_const,smul_eq_mul,hc,mul_comm] using! hh
 exact z37.z881 W v w i U k hW hv
  (hr.z33 W v) (hr.z303 W v) (by omega)
  (hP.trans (Finset.card_le_card (W.z1442 v (hr.z33 W v))))
private theorem z996 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q:Id) :
  (W.z127 v X ids r q).live= W.live:=by
 unfold z127
 split
 ·split
  ·rfl
  ·split <;> rfl
 ·rfl
theorem z231.z199 {W R:z1 Id C} {v:Id→ ℝ}
  {ids:List Id} {ell t:ℕ} (h:z231 v ids ell t W R):R.live⊆W.live:=by
 induction h with
 | unprepared W X Y b c =>
  intro e he
  have hh:=(Finset.mem_sdiff.mp he).1
  simpa only [z74,z996] using! hh
 | prepared W M X Y e q b c horigin =>
  have hlive:M.live= W.live:=by
   rcases horigin with rfl | ⟨Z,a,_hZ,_hZX,_hZY,_hpZ,_he,_ha,_hr,_hi,_hq,rfl⟩ <;> rfl
  intro e he
  have hh:=(Finset.mem_sdiff.mp he).1
  simpa only [z74,z996,z298,hlive] using! hh
 | compressed W R X Y a y _ ih => exact ih
theorem z1596 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (ell t:ℕ) (hranks:step.ranks=[0,ell,t])
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hvalid:W.z7 v w i U)
  (hcard:W.z0.card= A.card) (hk:1 < A.card)
  (hP:3*W.z0.card≤(W.z5 v).card)
  (hmax:∀ q∈W.live,v q < (1/3:ℝ)) :
  (z37.z66 W).z102 v w i U A.card∨
   ∃ R:z1 Id C,
    z231 v (z4 v W.live.toList) ell t W R∧
    R.z6 v∧R.z58 v kind∧R.z7 v w i nextU∧
    R.z0.card+1= W.z0.card∧
    (R.z5 v).card+3=(W.z5 v).card∧
    (∀ e∈R.live,v e < (1/3:ℝ)):=by
 classical
 have hcore:=hreg.core W v
 by_cases hfour:∀ c∈W.z0,4≤ W.z2 v c
 ·exact Or.inl (hcore.z440 W v w i U A.card hW.1 hcard hvalid hfour)
 ·apply Or.inr
  obtain ⟨hell,ht,hfail⟩:=step.selection.z143 hranks hk
  have hell0:0 < ell:=by omega
  have hellt:ell < t:=by rw [ht]; omega
  have ht2:2*W.z0.card≤ t:=by rw [ht,hcard]; exact le_max_right _ _
  have hf:¬ z36 w α i
    (z22 (z17 U) (z12 W.z0.card .r2)):=by
   rw [hcard]
   exact z137 w α i A U _ hi hfail
  let ids:=z4 v W.live.toList
  have hlen:0 < ids.length:=by
   have hpc:(W.z5 v).card≤ W.live.card:=Finset.card_le_card (Finset.filter_subset _ _)
   simp only [ids,z85,Finset.length_toList]
   omega
  let a:=ids[0]
  have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
  have har:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
  have hpa:IsPebble v a:=(W.z64 v a haL).mpr (by rw [har]; omega)
  obtain ⟨X,haX⟩:=(hcore.representation a haL).mpr hpa
  have hX:=hW.1.location_mem a haL X haX
  have ha:a∈W.solids X:=(W.z8 X a).mpr ⟨haL,haX⟩
  by_cases hpX:W.z2 v X≤3
  ·obtain ⟨R,htrace,hR,hregR,hvalidR,hcount,hpebbles⟩:=
    W.z1066 v hW hreg X a ell t step hranks i hα ho hn hvalid
     hX hpX ha har (by omega) hP hmax hell0 hellt ht2 hf
   exact ⟨R,htrace,hR,hregR,hvalidR,hcount,hpebbles,fun e he => hmax e (htrace.z199 he)⟩
  ·obtain ⟨Y,y,hY,_hYX,_hy,hQ,hregQ,hC,hL,_hRegistry,haY,hpY,_hcounts⟩:=
    W.z1589 v X a hW hreg hX ha har (by omega) hfour hmax
   let Q:=W.z101 v X Y a y
   change Q.z2 v Y=2∨Q.z2 v Y=3 at hpY
   have hvalidQ:Q.z7 v w i U:=by
    intro r
    rw [show Q.live= W.live from hL]
    exact hvalid r
   have hQY:Y∈Q.z0:=hC ▸ hY
   have hQar:(z4 v Q.live.toList).idxOf a=0:=by rw [hL]; exact har
   have hQP:3*Q.z0.card≤(Q.z5 v).card:=by
    change 3*W.z0.card≤(W.z5 v).card
    exact hP
   obtain ⟨R,htrace,hR,hregR,hvalidR,hcount,hpebbles⟩:=
    Q.z1066 v hQ hregQ Y a ell t step hranks i hα ho hn hvalidQ
     hQY (by rcases hpY with hh | hh <;> omega) haY hQar (by change 1 < W.z0.card; omega)
     hQP (fun e he => hmax e he) hell0 hellt ht2 hf
   have htrace':z231 v ids ell t W R:=
    .compressed W R X Y a y htrace
   exact ⟨R,htrace',hR,hregR,hvalidR,hcount,hpebbles,fun e he => hmax e (htrace'.z199 he)⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1310 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a b:Id) (hrep:W.z25 v)
  (hY:Y∈W.z0) (hXY:X≠Y) (ha:a∈W.solids X) (hb:b∈W.solids Y) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  V.z3 v Y= W.z3 v X+W.z3 v Y - v a - v b∧
   V.z2 v Y+2= W.z2 v X+W.z2 v Y:=by
 exact W.z310 v X Y a b hY hXY
  (by rwa [W.z65 v hrep X]) (by rwa [W.z65 v hrep Y])
theorem z1600 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (a b:Id) {kind:z125}
  (hW:W.z6 v) (hreg:W.z58 v kind)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  (ha:a∈W.solids X) (hb:b∈W.solids Y)
  (hva:v a < (1/3:ℝ)) (hvb:v b < (1/3:ℝ)) :
  let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
  V.z58 v kind∧1 < V.z3 v Y∧
   V.z2 v Y+2= W.z2 v X+W.z2 v Y:=by
 let V:=W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)
 have hcore:=hreg.core W v
 have hrep:V.z25 v:=W.z200 v X {a,b}
  (fun _ => Y) (z21 (W.fluid X) Y) hcore.representation
 obtain ⟨hvalue,hcount⟩:=W.z1310 v X Y a b hcore.representation hY hXY ha hb
 have hclean:1 < V.z3 v Y:=by
  have hx:=hreg.z193 W v X hX
  have hy:=hreg.z193 W v Y hY
  change V.z3 v Y=_ at hvalue
  linarith
 have hS:({a,b}:Finset Id)⊆W.solids X ∪ W.solids Y:=by
  intro e he
  rcases Finset.mem_insert.mp he with rfl | he
  ·exact Finset.mem_union_left _ ha
  ·have heq:=Finset.mem_singleton.mp he
   subst e
   exact Finset.mem_union_right (W.solids X) hb
 have hv:∀ c∈V.z0,c≠Y→ V.z3 v c= W.z3 v c∧
   V.deficits c= W.deficits c:=
  fun c hc hcy => W.z223 v X Y c {a,b} hS hc hcy hW.2
 have hs:∀ c∈V.z0,c≠Y→ V.solids c= W.solids c:=
  fun c hc hcy => W.z243 v X Y c {a,b} hS hc hcy
 have hpc:∀ c∈V.z0,c≠Y→ V.z2 v c= W.z2 v c:=by
  intro c hc hcy
  unfold z2 pebbles
  rw [hs c hc hcy]
 have hmin:∀ c∈V.z0,2≤ V.z2 v c:=by
  intro c hc
  by_cases hcy:c= Y
  ·subst c
   have hx:=hcore.min_two X hX
   have hy:=hcore.min_two Y hY
   change V.z2 v Y+2=_ at hcount
   omega
  ·rw [hpc c hc hcy]
   exact hcore.min_two c (Finset.mem_of_mem_erase hc)
 have hwater:V.z18 v≤ W.z18 v:=
  W.z146 V v v Finset.sdiff_subset (fun _ _ => le_rfl) (fun _ _ _ => rfl)
 have hdef:∀ c∈V.z0,V.z3 v c < 1→ c≠Y:=by
  intro c hc hd he
  subst c
  linarith
 have hprotect:∀ c∈V.z0,c≠Y→
   W.z20 v c (4/9)→ V.z20 v c (4/9):=by
  intro c hc hcy hp
  unfold z20
  rw [hs c hc hcy]
  have hf:V.fluid c= W.fluid c:=by
   change W.fluid c+z21 (W.fluid X) Y c= W.fluid c
   simp [z21,hcy]
  rw [hf]
  exact hp
 refine ⟨?_,hclean,hcount⟩
 cases kind with
 | z87 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_⟩
  ·intro c hc hd
   have hcy:=hdef c hc hd
   exact hprotect c hc hcy (hreg.protection c (Finset.mem_of_mem_erase hc) ((hv c hc hcy).1 ▸ hd))
  ·intro c hc hd
   have hcy:=hdef c hc hd
   change V.z2 v c+(V.deficits c).length≤4
   rw [hpc c hc hcy,(hv c hc hcy).2]
   exact hreg.count c (Finset.mem_of_mem_erase hc) ((hv c hc hcy).1 ▸ hd)
  ·intro c hc e he
   by_cases hcy:c= Y
   ·subst c
    have hw:=W.z189 v X Y {a,b} hW hX hY hXY hS
    have hh:=hw.2 Y (Finset.mem_erase.mpr ⟨hXY.symm,hY⟩)
    have he0:V.deficits Y=[]:=by
     apply (z180 hh.1).mp
     rw [hh.2]
     exact (z71 _).mpr hclean.le
    simp [show (W.z11 v X {a,b} (fun _ => Y) (z21 (W.fluid X) Y)).deficits Y=[] from he0] at he
   ·rw [(hv c hc hcy).2] at he
    exact hreg.entry_lt c (Finset.mem_of_mem_erase hc) e he
 | z82 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_,?_⟩
  ·intro c hc hd
   have hcy:=hdef c hc hd
   rw [hpc c hc hcy]
   exact hreg.z242 c (Finset.mem_of_mem_erase hc) ((hv c hc hcy).1 ▸ hd)
  ·intro c hc hd
   have hcy:=hdef c hc hd
   exact hprotect c hc hcy (hreg.protection c (Finset.mem_of_mem_erase hc) ((hv c hc hcy).1 ▸ hd))
  ·intro c hc hd
   have hcy:=hdef c hc hd
   rw [(hv c hc hcy).2]
   exact hreg.entries_le c (Finset.mem_of_mem_erase hc) ((hv c hc hcy).1 ▸ hd)
  ·intro c hc hd
   have hcy:=hdef c hc hd
   rw [(hv c hc hcy).1]
   exact hreg.value_gt c (Finset.mem_of_mem_erase hc) ((hv c hc hcy).1 ▸ hd)
 | z59 =>
  refine ⟨⟨hmin,hrep⟩,?_,hwater.trans_lt hreg.water_lt⟩
  intro c hc
  by_cases hcy:c= Y
  ·subst c; exact hclean.le
  ·rw [(hv c hc hcy).1]
   exact hreg.clean c (Finset.mem_of_mem_erase hc)
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
theorem z1603 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  {kind:z125} (hW:W.z6 v)
  (hreg:W.z121 v A.card kind) (hc:W.z0.card= A.card)
  (hv:W.z7 v w i U) {h:ℕ}
  (hh:A.card≤ h) (hranks:step.ranks= z23 h) :
  let S:=(z22 (z4 v W.live.toList) (z23 A.card)).toFinset
  ∃ X∈W.z0,∃ (route:Id→ C) (γ:C→ ℝ),
   let V:=W.z11 v X S route γ
   V.z6 v∧V.z121 v nextA.card kind∧V.z7 v w i nextU∧
    V.live= W.live \ S∧V.registry= W.registry∧V.z0= W.z0.erase X∧
    V.z0.card= nextA.card∧(V.z5 v).card+2=(W.z5 v).card:=by
 classical
 let ids:=z4 v W.live.toList
 let S:=(z22 ids (z23 A.card)).toFinset
 have hk:0 < A.card:=Finset.card_pos.mpr ⟨i,hi⟩
 have htwo:2≤ A.card:=by
  have hm:=step.selection.z232.1
  have hss:({step.chosen,i}:Finset ι)⊆A:=by simpa using! Finset.insert_subset hm (Finset.singleton_subset_iff.mpr hi)
  have hcc:=Finset.card_le_card hss
  simpa [hne] using! hcc
 have hlen:A.card < ids.length:=by
  have hp:=Finset.card_le_card (show W.z5 v⊆W.live from Finset.filter_subset _ _)
  have hh:=hreg.pebbles_ge
  simp only [ids,z85,Finset.length_toList]
  omega
 have hzero:0 < ids.length:=lt_trans hk hlen
 let a:=ids[0]'hzero
 let b:=ids[A.card]'hlen
 have han:a∈W.live:=Finset.mem_toList.mp
  ((z47 v W.live.toList a).mp (List.getElem_mem hzero:a∈ids))
 have hbn:b∈W.live:=Finset.mem_toList.mp
  ((z47 v W.live.toList b).mp (List.getElem_mem hlen:b∈ids))
 have hid:ids.Nodup:=z38 v W.live.nodup_toList
 have hab:a≠b:=by
  intro he
  have hh:=hid.getElem_inj_iff.mp he
  omega
 have hS:S={a,b}:=by
  simp [S,z23,z22,List.getElem?_eq_getElem hzero,List.getElem?_eq_getElem hlen,a,b]
 have hpa:IsPebble v a:=by
  apply (W.z64 v a han).mpr
  have hr:ids.idxOf a=0:=hid.idxOf_getElem 0 hzero
  change ids.idxOf a < (W.z5 v).card
  rw [hr]
  have hp:=hreg.pebbles_ge
  omega
 have hpb:IsPebble v b:=by
  apply (W.z64 v b hbn).mpr
  have hr:ids.idxOf b= A.card:=hid.idxOf_getElem A.card hlen
  change ids.idxOf b < (W.z5 v).card
  rw [hr]
  have hp:=hreg.pebbles_ge
  omega
 have hcore:=hreg.regular.core W v
 obtain ⟨X,hXloc⟩:=(hcore.representation a han).mpr hpa
 obtain ⟨Y,hYloc⟩:=(hcore.representation b hbn).mpr hpb
 have hX:=hW.1.location_mem a han X hXloc
 have hY:=hW.1.location_mem b hbn Y hYloc
 have ha:a∈W.solids X:=(W.z8 X a).mpr ⟨han,hXloc⟩
 have hb:b∈W.solids Y:=(W.z8 Y b).mpr ⟨hbn,hYloc⟩
 have hSp:S⊆W.z5 v:=by
  rw [hS]
  exact Finset.insert_subset (Finset.mem_filter.mpr ⟨han,hpa⟩)
   (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbn,hpb⟩))
 have hSc:S.card=2:=by simp [hS,hab]
 have hmat:W.z49 S:=by
  rw [hS]
  exact W.z236 {a,b} X Y (by
   exact Finset.insert_subset (Finset.mem_union_left _ ha)
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hb)))
 have hmap:∀ r∈z23 h,(if r=0 then 0 else A.card)∈z23 A.card:=by
  intro r hr
  split_ifs <;> simp [z23]
 have hinj:∀ r∈z23 h,∀ s∈z23 h,
   (if r=0 then 0 else A.card)=(if s=0 then 0 else A.card)→ r= s:=by
  intro r hr s hs he
  simp only [z23,List.mem_cons,List.not_mem_nil,or_false] at hr hs
  split_ifs at he <;> omega
 have hle:∀ r∈z23 h,(if r=0 then 0 else A.card)≤ r:=by
  intro r hr
  simp only [z23,List.mem_cons,List.not_mem_nil,or_false] at hr
  split_ifs <;> omega
 have hfull:∀ r∈z23 A.card,r < ids.length:=by
  intro r hr
  simp only [z23,List.mem_cons,List.not_mem_nil,or_false] at hr
  omega
 have cert:z83 (z17 U) ids
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈S)):=by
  have hh:=z416 (z17 U) ids (z23 h) (z23 A.card)
   (fun r => if r=0 then 0 else A.card) (z145 U) hid hzero hmap hinj hle hfull
  simpa only [hranks,z27,S,List.mem_toFinset] using! hh
 have finish (route:Id→ C) (γ:C→ ℝ)
   (hwf:(W.z11 v X S route γ).z6 v)
   (ht:(W.z11 v X S route γ).z58 v kind) :
   let V:=W.z11 v X S route γ
   V.z6 v∧V.z121 v nextA.card kind∧V.z7 v w i nextU∧
    V.live= W.live \ S∧V.registry= W.registry∧V.z0= W.z0.erase X∧
    V.z0.card= nextA.card∧(V.z5 v).card+2=(W.z5 v).card:=by
  let V:=W.z11 v X S route γ
  have hcount:(V.z5 v).card+2=(W.z5 v).card:=by
   rw [W.z246 V v S rfl,Finset.card_sdiff_of_subset hSp,hSc]
   have hh:=Finset.card_le_card hSp
   rw [hSc] at hh
   omega
  have hactive:=step.z46
  refine ⟨hwf,⟨ht,?_,?_⟩,W.z117 v X S route γ step i ho hn hv cert,
   rfl,W.z119 v X S route γ hmat,rfl,?_,hcount⟩
  ·have hp:=hreg.pebbles_ge
   change 3*nextA.card≤(V.z5 v).card
   omega
  ·change z10 (W.live \ S).toList v 0 < (1/3:ℝ)
   rw [z89]
   exact (z91 W.live.toList v (fun e => !decide (e∈S))
    (fun e he => hW.1.value_nonneg e (by simpa using! he)) 0).trans_lt hreg.largest_lt
  ·have hh:=W.z273 v X S route γ hX
   change V.z0.card+1= W.z0.card at hh
   change V.z0.card= nextA.card
   omega
 refine ⟨X,hX,?_⟩
 by_cases hXY:X= Y
 ·subst Y
  have hs:S⊆W.solids X:=by
   rw [hS]
   exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  obtain ⟨route,γ,hr,hg,hsum⟩:=W.z234 v X hW.1 hX (by omega)
  refine ⟨route,γ,finish route γ ?_ ?_⟩
  ·exact W.z214 v X S route γ hW hX hs (fun e _ => hr e) (fun c _ => hg c) hsum
  ·exact W.z1067 v X S route γ hW hreg.regular hs (fun c _ => hg c)
 ·refine ⟨fun _ => Y,z21 (W.fluid X) Y,finish _ _ ?_ ?_⟩
  ·rw [hS]
   exact W.z189 v X Y {a,b} hW hX hY hXY (Finset.insert_subset
    (Finset.mem_union_left _ ha) (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hb)))
  ·rw [hS]
   exact (W.z1600 v X Y a b hW hreg.regular hX hY hXY ha hb
    ((W.z110 v han).trans_lt hreg.largest_lt)
    ((W.z110 v hbn).trans_lt hreg.largest_lt)).1
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z121.z1584 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {kind:z125} (h:W.z121 v k kind)
  (hk:0 < k) (rule:z31)
  (hR3:rule=.r3→ 3*k < (W.z5 v).card) :
  rule.level*k+1≤(W.z5 v).card:=by
 exact W.z1051 v h.pebbles_ge hk rule hR3
theorem z121.z1581 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {kind:z125} (h:W.z121 v k kind)
  (hk:0 < k) (hcard:W.z0.card= k) (hW:W.z28 v)
  (rule:z31) (hR3:rule=.r3→ 3*k < (W.z5 v).card) :
  ∃ hlen:rule.level*k+1≤(z4 v W.live.toList).length,
   (∀ j:Fin (rule.level*k+1),
    let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)
    IsPebble v e∧W.z49 {e})∧
   ∃ X∈W.z0,∃ q:Fin (rule.level+1)→ Fin (rule.level*k+1),
    StrictMono q∧
    (∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.solids X)∧
    (∀ s,(q s).val≤ rule.level*(k-1)+s.val)∧
    (∀ s,((Finset.univ.filter (fun j:Fin (rule.level*k+1) =>
     (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids X)).sort)[s.val]?= some (q s)):=by
 exact W.z1048 v h.pebbles_ge
  (fun e he hp => ((h.regular.core W v).representation e he).mpr hp) hk hcard hW rule hR3
theorem z113.z315 {W G:z1 Id C}
  {v:Id→ ℝ} {X:C} (h:W.z113 G v X)
  (hrep:W.z25 v):G.z25 v:=by
 intro e he
 have hel:e∈W.live:=h.live ▸ he
 constructor
 ·rintro ⟨c,hc⟩
  by_contra hn
  have heq:=h.nonpebbleLocations e hn
  exact hn ((hrep e hel).mp ⟨c,heq ▸ hc⟩)
 ·intro hp
  obtain ⟨c,hc⟩:=(hrep e hel).mpr hp
  have hm:W.z49 {e}:=by
   intro q hq
   have heq:q= e:=Finset.mem_singleton.mp hq
   subst q
   exact ⟨hel,c,hc⟩
  exact (h.materialized {e} hm e (by simp)).2
theorem z1599 (W G:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {kind:z125}
  (hreg:W.z58 v kind)
  (he:W.z113 G v X) (hG:G.z6 v)
  (hS:S⊆G.solids X) (hγ:∀ c∈G.z0.erase X,0≤γ c) :
  (G.z11 v X S route γ).z58 v kind:=by
 let V:=G.z11 v X S route γ
 have hcore:=hreg.core W v
 have hGrep:G.z25 v:=he.z315 hcore.representation
 have hrep:V.z25 v:=G.z200 v X S route γ hGrep
 have hold:∀ c∈V.z0,c∈W.z0:=by
  intro c hc
  exact he.z0 ▸ Finset.mem_of_mem_erase hc
 have hne:∀ c∈V.z0,c≠X:=fun _ hc => (Finset.mem_erase.mp hc).1
 have hGG:∀ c∈V.z0,W.z3 v c≤ G.z3 v c:=
  fun c hc => he.gain c (hne c hc)
 have hVG:∀ c∈V.z0,G.z3 v c≤ V.z3 v c:=
  fun c hc => G.z280 v X S route γ c hG.1 hS hc (hγ c hc)
 have hgain:∀ c∈V.z0,W.z3 v c≤ V.z3 v c:=
  fun c hc => (hGG c hc).trans (hVG c hc)
 have hmin:∀ c∈V.z0,2≤ V.z2 v c:=by
  intro c hc
  have hs:=G.z504 v X S route γ hS hc
  rw [(G.z65 v hGrep c).symm,(V.z65 v hrep c).symm] at hs
  have hcG:2≤ G.z2 v c:=by rw [he.pebbleCounts c]; exact hcore.min_two c (hold c hc)
  exact hcG.trans (Finset.card_le_card hs)
 have hwater:V.z18 v≤ W.z18 v:=by
  have hh:=G.z146 V v v (Finset.sdiff_subset)
   (fun _ _ => le_rfl) (fun _ _ _ => rfl)
  have hw:G.z18 v= W.z18 v:=by simp only [z18,he.live]
  exact hh.trans_eq hw
 have hlen:∀ c∈V.z0,(V.deficits c).length≤(W.deficits c).length:=
  fun c hc => (G.z405 v X S route γ c hG hS hc (hγ c hc)).trans
   (he.z245 c (hold c hc) (hne c hc))
 have hsameSolids:∀ c∈V.z0,V.z3 v c < 1→ V.solids c= G.solids c:=by
  intro c hc hd
  have hz:((G.solids X \ S).filter (fun e => route e= c))=∅:=by
   apply Finset.eq_empty_of_forall_notMem
   intro e hee
   have hex:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp hee).1).1
   have hp:IsPebble v e:=(hGrep e ((z8 G X e).mp hex).1).mp
    ⟨X,((z8 G X e).mp hex).2⟩
   have hsum:v e≤∑ j∈(G.solids X \ S).filter (fun e => route e= c),v j:=
    Finset.single_le_sum (fun j hj => hG.1.value_nonneg j ((z8 G X j).mp
     (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1).1) hee
   have hbase:=hreg.z193 W v c (hold c hc)
   have hgg:=hGG c hc
   have hgam:=hγ c hc
   rw [G.z450 v X S route γ c hS hc] at hd
   change (2/9:ℝ)≤ v e at hp
   linarith
  change (G.z11 v X S route γ).solids c=_
  rw [z226,z186 G X S route γ hc,hz,Finset.union_empty]
  exact Finset.sdiff_eq_self_of_disjoint ((G.z35 (hne c hc)).mono_right hS)
 have hsame:∀ c∈V.z0,V.z3 v c < 1→ V.z2 v c= W.z2 v c:=by
  intro c hc hd
  unfold z2 pebbles
  rw [hsameSolids c hc hd]
  exact he.pebbleCounts c
 have hprotect:∀ c∈V.z0,V.z3 v c < 1→
   W.z20 v c (4/9)→ V.z20 v c (4/9):=by
  intro c hc hd hp
  obtain ⟨p⟩:=he.protection c (hne c hc) (4/9) hp
  unfold z20
  rw [hsameSolids c hc hd]
  exact ⟨p.addFluid (γ c) (hγ c hc)⟩
 cases kind with
 | z87 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_⟩
  ·intro c hc hd
   exact hprotect c hc hd (hreg.protection c (hold c hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   have hh:=hreg.count c (hold c hc) ((hgain c hc).trans_lt hd)
   have hl:=hlen c hc
   change V.z2 v c+(V.deficits c).length≤4
   rw [hsame c hc hd]
   omega
  ·intro c hc d hd
   have hb:=he.entries_lt c (hold c hc) (hne c hc) (2/27) (hreg.entry_lt c (hold c hc))
   have hh:=z192 (G.deficits c) (G.z3 v c)
    (G.z160 v X S route γ c) (2/27) (hG.2 c (Finset.mem_of_mem_erase hc))
    (G.z380 v X S route γ c hG.1 hS (hne c hc) (hγ c hc)) hb
   change d∈(G.z11 v X S route γ).deficits c at hd
   rw [G.z195 v X S route γ c hc] at hd
   exact hh d hd
 | z82 =>
  refine ⟨⟨hmin,hrep⟩,hwater.trans_lt hreg.water_lt,?_,?_,?_,?_⟩
  ·intro c hc hd
   rw [hsame c hc hd]
   exact hreg.z242 c (hold c hc) ((hgain c hc).trans_lt hd)
  ·intro c hc hd
   exact hprotect c hc hd (hreg.protection c (hold c hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   exact (hlen c hc).trans (hreg.entries_le c (hold c hc) ((hgain c hc).trans_lt hd))
  ·intro c hc hd
   exact (hreg.value_gt c (hold c hc) ((hgain c hc).trans_lt hd)).trans_le (hgain c hc)
 | z59 =>
  exact ⟨⟨hmin,hrep⟩,fun c hc => (hreg.clean c (hold c hc)).trans (hgain c hc),hwater.trans_lt hreg.water_lt⟩
theorem z58.z619 {W Q:z1 Id C} {v:Id→ ℝ}
  {kind:z125} (h:W.z58 v kind)
  (hcontainers:Q.z0= W.z0) (hlive:Q.live= W.live)
  (hlocation:Q.location= W.location) (hfluid:Q.fluid= W.fluid)
  (hlists:∀ c∈W.z0,Q.deficits c= W.deficits c):Q.z58 v kind:=by
 have hs:∀ c,Q.solids c= W.solids c:=by intro c; simp only [solids,hlive,hlocation]
 have hv:∀ c,Q.z3 v c= W.z3 v c:=by
  intro c; simp only [z3,hfluid,hs]
 have hp:∀ c,Q.z2 v c= W.z2 v c:=by
  intro c; simp only [z2,pebbles,hs]
 have hw:Q.z18 v= W.z18 v:=by simp only [z18,hlive]
 have hpr:∀ c τ,Q.z20 v c τ↔ W.z20 v c τ:=by
  intro c τ; simp only [z20,hs,hfluid]
 have hcore:=h.core W v
 have hqc:Q.RegularCore v:=⟨by simpa only [hcontainers,hp] using! hcore.min_two,
  by simpa only [z25,hlive,hlocation] using! hcore.representation⟩
 cases kind with
 | z87 =>
  refine ⟨hqc,by simpa only [hw] using! h.water_lt,?_,?_,?_⟩
  ·intro c hc hd
   exact (hpr c _).mpr (h.protection c (hcontainers ▸ hc) ((hv c) ▸ hd))
  ·intro c hc hd
   rw [hp c,hlists c (hcontainers ▸ hc)]
   exact h.count c (hcontainers ▸ hc) ((hv c) ▸ hd)
  ·intro c hc d hd
   rw [hlists c (hcontainers ▸ hc)] at hd
   exact h.entry_lt c (hcontainers ▸ hc) d hd
 | z82 =>
  refine ⟨hqc,by simpa only [hw] using! h.water_lt,?_,?_,?_,?_⟩
  ·intro c hc hd
   rw [hp c]
   exact h.z242 c (hcontainers ▸ hc) ((hv c) ▸ hd)
  ·intro c hc hd
   exact (hpr c _).mpr (h.protection c (hcontainers ▸ hc) ((hv c) ▸ hd))
  ·intro c hc hd
   rw [hlists c (hcontainers ▸ hc)]
   exact h.entries_le c (hcontainers ▸ hc) ((hv c) ▸ hd)
  ·intro c hc hd
   rw [hv c]
   exact h.value_gt c (hcontainers ▸ hc) ((hv c) ▸ hd)
 | z59 =>
  exact ⟨hqc,by simpa only [Clean,hcontainers,hv] using! h.clean,by simpa only [hw] using! h.water_lt⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z460 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (r k:ℕ) (hk:0 < k) (hW:W.z6 v) (hX:X∈W.z0)
  (hlen:r*k+1≤(z4 v W.live.toList).length)
  (q:Fin (r+1)→ Fin (r*k+1)) (hm:StrictMono q)
  (hcar:∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.solids X)
  (hbound:∀ s,(q s).val≤ r*(k-1)+s.val)
  (hfull:∀ j:Fin (r*k+1),
   let e:=(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)
   IsPebble v e∧W.z49 {e}) :
  W.z113
   (W.gather v X (z75 (z4 v W.live.toList) r k hk hlen q)) v X:=by
 let ps:=z75 (z4 v W.live.toList) r k hk hlen q
 have hnd:=z38 v W.live.nodup_toList
 have hcar':∀ p∈ps,p.1∈W.solids X:=by
  intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp; exact hcar s
 have ht:∀ p∈ps,W.z49 {p.2}:=by
  intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact (hfull ⟨r*(k-1)+s.val,z238 hk r s⟩).2
 have hg:∀ p∈ps,v p.2≤ v p.1:=by
  intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  apply W.z140 v _ _
  ·exact (z8 W X _).mp (hcar s) |>.1
  ·exact ((hfull ⟨r*(k-1)+s.val,z238 hk r s⟩).2 _ (by simp)).1
  ·simpa only [hnd.idxOf_getElem] using! hbound s
 have hp:ps.Pairwise (fun p q => p.1≠q.1∧p.1≠q.2):=by
  apply List.pairwise_ofFn.mpr
  intro s t hst
  constructor
  ·intro he
   have hh:=hnd.getElem_inj_iff.mp he
   have hst':=hm hst
   have hh':(q s).val=(q t).val:=hh
   exact (ne_of_lt hst') (Fin.ext hh')
  ·intro he
   have hh:=hnd.getElem_inj_iff.mp he
   have hb:=hbound s
   have hh':(q s).val= r*(k-1)+t.val:=hh
   have hst':s.val < t.val:=hst
   omega
 have hpe:W.z429 v X ps:=W.z944 v X ps (by
  intro p hp; obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact ⟨(hfull (q s)).1,(hfull ⟨r*(k-1)+s.val,z238 hk r s⟩).1⟩)
 exact W.z945 v X ps hW hX hcar' ht hg hp hpe
theorem z1604 [DecidableEq ι]
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ} {kind:z125}
  (hk:2≤ k) (hcard:W.z0.card= k) (rule:z31)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks= z12 k rule) (i:ι) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hvalid:W.z7 v w i U) (hreg:W.z121 v k kind)
  (hR3:rule=.r3→ 3*k < (W.z5 v).card) :
  ∃ hlen:rule.level*k+1≤(z4 v W.live.toList).length,
   ∃ X∈W.z0,∃ q:Fin (rule.level+1)→ Fin (rule.level*k+1),
    StrictMono q∧
    (∀ s,((Finset.univ.filter (fun j:Fin (rule.level*k+1) =>
     (z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈W.solids X)).sort)[s.val]?= some (q s))∧
    let ps:=z75 (z4 v W.live.toList) rule.level k (by omega) hlen q
    let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
    let G:=W.z81 v X ps
    ∃ (route:Id→ C) (γ:C→ ℝ),
     let Q:=G.z11 v X S route γ
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)= G.fluid X∧
     Q.z6 v∧Q.z7 v w i nextU∧Q.z121 v (k-1) kind∧
     Q.live= W.live \ S∧Q.z0= W.z0.erase X∧
     Q.z0.card+1= k∧Q.registry= W.registry∧
     (Q.z5 v).card=(W.z5 v).card-rule.level-1:=by
 classical
 obtain ⟨hlen,hfull,X,hX,q,hm,hcar,hbound,hfirst⟩:=
  hreg.z1581 W v (by omega) hcard hW.1 rule hR3
 let ps:=z75 (z4 v W.live.toList) rule.level k (by omega) hlen q
 let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
 let G:=W.gather v X ps
 let source:=W.z81 v X ps
 obtain ⟨route,γ,hroute,hγ,hsum,hQ,hQV,hL,hC,hcardQ,hregistry,_,_,_,_,hP,_⟩:=
  W.z843 v X hk hcard rule step hranks i ho hn hW hvalid hX
   hlen q hm hcar hbound (fun j => (hfull j).2)
 have he:=W.z460 v X rule.level k (by omega) hW hX
  hlen q hm hcar hbound hfull
 obtain ⟨hG,_,htargets,_,_,_⟩:=W.z374 v X rule.level k (by omega)
  hW hX hlen q hm hcar hbound (fun j => (hfull j).2)
 have hS:S⊆G.solids X:=by
  intro e hee
  have ht:e∈(ps.map Prod.snd).toFinset:=by simpa only [ps,z375] using! hee
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
  exact htargets p hp
 have hchecked:=z1599 W G v X S route γ hreg.regular he hG hS
  (fun c _ => hγ c)
 obtain ⟨hcc,hcl,hco,hcf,hcd⟩:=W.z553 v X ps S route γ
 have htype:(source.z11 v X S route γ).z58 v kind:=
  hchecked.z619 hcc.symm hcl.symm hco.symm hcf.symm (fun c hc => (hcd c hc).symm)
 have hpfx:=hreg.z1584 W v (by omega) rule hR3
 have hdel:(S.filter (IsPebble v)).card= rule.level+1:=by
  change (((z22 (z4 v W.live.toList) (z12 k rule)).toFinset).filter (IsPebble v)).card=_
  rw [W.z419 v (by omega) rule (by simpa using! hlen)]
  apply min_eq_left
  have ht:rule.level*(k-1)+rule.level= rule.level*k:=by
   calc
    rule.level*(k-1)+rule.level= rule.level*((k-1)+1):=by ring
    _= rule.level*k:=by congr 1; omega
  omega
 have hPexact:((source.z11 v X S route γ).z5 v).card=
   (W.z5 v).card-rule.level-1:=by rw [hP,hdel]; omega
 have hsurplus:3*(k-1)≤((source.z11 v X S route γ).z5 v).card:=by
  rw [hPexact]
  have hp:=hreg.pebbles_ge
  cases rule with
  | r0 => simp only [z31.level]; omega
  | r1 => simp only [z31.level]; omega
  | r2 => simp only [z31.level]; omega
  | r3 => have hs:=hR3 rfl; simp only [z31.level]; omega
 have hlarge:z10 (source.z11 v X S route γ).live.toList v 0 < (1/3:ℝ):=by
  rw [hL,z89]
  exact (z91 W.live.toList v (fun e => !decide (e∈S))
   (fun e hee => hW.1.value_nonneg e (Finset.mem_toList.mp hee)) 0).trans_lt hreg.largest_lt
 exact ⟨hlen,X,hX,q,hm,hfirst,route,γ,hroute,hγ,hsum,hQ,hQV,⟨htype,hsurplus,hlarge⟩,
  hL,hC,hcardQ,hregistry,hPexact⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
omit [DecidableEq C] [DecidableEq ι] in
theorem z936 (W:z1 Id C) (v:Id→ ℝ)
  (hice:(W.liveIce v).Nonempty) :
  (4/27:ℝ)≤ z10 W.live.toList v (W.z5 v).card:=by
 classical
 obtain ⟨e,he⟩:=hice
 obtain ⟨hel,hi⟩:=Finset.mem_filter.mp he
 have hp:¬ IsPebble v e:=not_le.mpr hi.2
 have hr:(W.z5 v).card≤(z4 v W.live.toList).idxOf e:=
  Nat.le_of_not_gt (fun hh => hp ((W.z64 v e hel).mpr hh))
 exact hi.1.trans ((z37.z66 W).z271 v e hel _ hr)
omit [DecidableEq C] [DecidableEq ι] in
theorem z519 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι) (U:Finset (Fin m))
  {k:ℕ} (hk:0 < k) (hα:α i=1) (hv:W.z7 v w i U)
  (hP:3*k≤(W.z5 v).card)
  (hs:3*k < (W.z5 v).card∨(W.liveIce v).Nonempty) :
  z36 w α i (z22 (z17 U) (z12 k .r3)):=by
 have h₁:=(z37.z66 W).z209 v (3*k-3) (by
  change 3*k-3 < (W.z5 v).card; omega)
 have h₂:=(z37.z66 W).z209 v (3*k-2) (by
  change 3*k-2 < (W.z5 v).card; omega)
 have h₃:=(z37.z66 W).z209 v (3*k-1) (by
  change 3*k-1 < (W.z5 v).card; omega)
 have h₄:(4/27:ℝ)≤ z10 W.live.toList v (3*k):=by
  by_cases heq:(W.z5 v).card=3*k
  ·rcases hs with hs | hs
   ·omega
   ·simpa only [heq] using! W.z936 v hs
  ·have hh:=(z37.z66 W).z209 v (3*k) (by
    change 3*k < (W.z5 v).card; omega)
   change (2/9:ℝ)≤ z10 W.live.toList v (3*k) at hh
   linarith
 have hbound:=W.z578 v w i U hv (z12 k .r3)
  (z347 hk .r3)
 change (2/9:ℝ)≤ z10 W.live.toList v (3*k-3) at h₁
 change (2/9:ℝ)≤ z10 W.live.toList v (3*k-2) at h₂
 change (2/9:ℝ)≤ z10 W.live.toList v (3*k-1) at h₃
 simp only [z12,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hbound
 change (7/9:ℝ)*α i≤ w.toValuation.val i (z27 U (z12 k .r3))
 rw [hα,mul_one]
 simp only [z12]
 linarith
end z1
end MM
end
section
universe u v s
namespace MM
variable [G₀:z1154]
variable {ι:Type s} [DecidableEq ι] {m:ℕ}
def z147 (w:z9 ι (Fin m)) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∃ (Id:Type u) (order:LinearOrder Id),
  letI:=order
  ∃ (D:z37 Id) (value:Id→ ℝ),D.z102 value w i U A.card
def z130 (C:Type v) [DecidableEq C]
  (w:z9 ι (Fin m)) (i:ι) (A:Finset ι) (U:Finset (Fin m)):Prop:=
 z161.{u} w i A U∨z147.{u} w i A U∨
  ∃ (Id:Type u) (order:LinearOrder Id),
   letI:=order
   ∃ (W:z1 Id C) (value:Id→ ℝ),
    W.z6 value∧W.z0.card= A.card∧W.z7 value w i U∧
    (W.Critical value A.card∨∃ kind,W.z121 value A.card kind)
omit [DecidableEq ι] in
theorem z147.of_view {Id:Type u} [LinearOrder Id]
  (D:z37 Id) (value:Id→ ℝ) (w:z9 ι (Fin m)) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hc:D.z102 value w i U A.card) :
  z147.{u} w i A U:=⟨Id,inferInstance,D,value,hc⟩
theorem z147.z134
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hc:z147.{u} w i A U):z147.{u} w i nextA nextU:=by
 obtain ⟨Id,order,D,value,hc⟩:=hc
 letI:=order
 exact ⟨Id,order,D.maintain value A.card (z27 U step.ranks),value,
  (D.z134 value step i hi hne hα ho hn hc).2⟩
omit [DecidableEq ι] in
theorem z130.z512 {Id:Type u} {C:Type v}
  [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (value:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (A:Finset ι) (U:Finset (Fin m))
  (hW:W.z6 value) (hc:W.z0.card= A.card)
  (hv:W.z7 value w i U) {kind:z1.z125}
  (hr:W.z121 value A.card kind):z130.{u} C w i A U:=
 Or.inr (Or.inr ⟨Id,inferInstance,W,value,hW,hc,hv,Or.inr ⟨kind,hr⟩⟩)
def z219 (C:Type v) [DecidableEq C]
  (w:z9 ι (Fin m)) (i:ι) (A:Finset ι) (U:Finset (Fin m)):Prop:=
 z161.{u} w i A U∨z147.{u} w i A U∨
  ∃ (Id:Type u) (order:LinearOrder Id),
   letI:=order
   ∃ (W:z1 Id C) (value:Id→ ℝ),
    W.z6 value∧W.z0.card= A.card∧W.z7 value w i U∧
    ∃ kind,W.z121 value A.card kind
omit [DecidableEq ι] in
theorem z219.z1136 {C:Type v} [DecidableEq C]
  {w:z9 ι (Fin m)} {i:ι} {A:Finset ι} {U:Finset (Fin m)}
  (h:z219.{u} C w i A U):z130.{u} C w i A U:=by
 rcases h with h | h | ⟨Id,order,W,value,hW,hcard,hvalid,kind,hr⟩
 ·exact Or.inl h
 ·exact Or.inr (Or.inl h)
 ·letI:=order
  exact z130.z512 W value w i A U hW hcard hvalid hr
omit [DecidableEq ι] in
theorem z219.z512 {Id:Type u} {C:Type v}
  [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (value:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (A:Finset ι) (U:Finset (Fin m))
  (hW:W.z6 value) (hc:W.z0.card= A.card)
  (hv:W.z7 value w i U) {kind:z1.z125}
  (hr:W.z121 value A.card kind):z219.{u} C w i A U:=
 Or.inr (Or.inr ⟨Id,inferInstance,W,value,hW,hc,hv,kind,hr⟩)
namespace z1
variable {Id:Type u} {C:Type v} [LinearOrder Id] [DecidableEq C]
omit [DecidableEq ι] in
theorem z121.z1163 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {kind:z125} (hr:W.z121 v k kind) :
  ∀ e∈W.live,v e < (1/3:ℝ):=by
 intro e he
 exact ((z37.z66 W).z271 v e he 0 (Nat.zero_le _)).trans_lt hr.largest_lt
omit [DecidableEq C] [DecidableEq ι] in
theorem z1436 (W:z1 Id C) (v:Id→ ℝ)
  (h:∀ e∈W.live,v e < (1/3:ℝ)) :
  z10 W.live.toList v 0 < (1/3:ℝ):=by
 cases he:(z4 v W.live.toList)[0]? with
 | none => norm_num [z10,z29,he]
 | some e =>
  have hm:=Finset.mem_toList.mp ((z47 v _ e).mp (List.mem_of_getElem? he))
  simpa [z10,z29,he] using! h e hm
theorem z121.z1007 (W:z1 Id C) (value:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 value) (hc:W.z0.card= A.card)
  (hv:W.z7 value w i U) {kind:z125}
  (hr:W.z121 value A.card kind) :
  z219.{u} C w i nextA nextU:=by
 classical
 have hk:2≤ A.card:=by
  have hm:=step.selection.z232.1
  have hsub:({step.chosen,i}:Finset ι)⊆A:=
   Finset.insert_subset hm (Finset.singleton_subset_iff.mpr hi)
  have hh:=Finset.card_le_card hsub
  simpa [hne] using! hh
 have hnext:=step.z46
 have reduction (rule:z31) (hranks:step.ranks= z12 A.card rule)
   (hR3:rule=.r3→ 3*A.card < (W.z5 value).card) :
   z219.{u} C w i nextA nextU:=by
  obtain ⟨hlen,X,_hX,q,_hm,_hfirst,route,γ,_hroute,_hγ,_hsum,hQ,hvalid,hreg,
   _hlive,_hcontainers,hcard,_hregistry,_hP⟩:=
   W.z1604 value hk hc rule step hranks i ho hn hW hv hr hR3
  let Q:=(W.z81 value X
   (z75 (z4 value W.live.toList) rule.level A.card (by omega) hlen q)).z11
   value X ((z22 (z4 value W.live.toList) (z12 A.card rule)).toFinset) route γ
  have hcard':Q.z0.card= nextA.card:=by
   have hh:Q.z0.card+1= A.card:=hcard
   exact Nat.add_right_cancel (hh.trans hnext.symm)
  have hreg':Q.z121 value nextA.card kind:=by
   have heq:A.card-1= nextA.card:=by omega
   simpa only [heq] using! hreg
  exact z219.z512 Q value w i nextA nextU hQ hcard' hvalid hreg'
 have pair (h:ℕ) (hl:A.card≤ h) (hranks:step.ranks= z23 h) :
   z219.{u} C w i nextA nextU:=by
  obtain ⟨X,_hX,route,γ,hQ,hreg,hvalid,_hlive,_hregistry,_hcontainers,hcard,_hP⟩:=
   W.z1603 value step i hi hne ho hn hW hr hc hv hl hranks
  exact z219.z512 _ value w i nextA nextU hQ hcard hvalid hreg
 have triple (ell t:ℕ) (hranks:step.ranks=[0,ell,t]) :
   z219.{u} C w i nextA nextU:=by
  rcases W.z1596 value hW hr.regular step ell t hranks i hi hα ho hn hv hc
   (by omega) (by simpa only [hc] using! hr.pebbles_ge) (hr.z1163 W value) with hd | hQ
  ·exact Or.inr (Or.inl ((z147.of_view _ value w i A U hd).z134
    step i hi hne hα ho hn))
  ·obtain ⟨Q,_htrace,hQ,hreg,hvalid,hcard,hP,hmax⟩:=hQ
   have hcard':Q.z0.card= nextA.card:=by omega
   have hcont:Q.z121 value nextA.card kind:=
    ⟨hreg,by have hh:=hr.pebbles_ge; omega,Q.z1436 value hmax⟩
   exact z219.z512 Q value w i nextA nextU hQ hcard' hvalid hcont
 have canonical (hbag:z124 w α A U)
   (hP:(W.z5 value).card≤3*A.card):z219.{u} C w i nextA nextU:=by
  obtain ⟨hQ,hcan,hvalid,_hcard⟩:=W.z485 value w α i A U hi hα hW hc hv hP
   (hr.regular.wlc W value) hbag
  have hc:=z161.z456 w i A U _ _ rfl hQ hcan hvalid
  exact Or.inl (hc.z134 step i hi hne hα ho hn)
 have hs:=(z174 w α A U _).mp step.selection
 generalize hranks:step.ranks= ranks at hs
 cases hs with
 | pairReduction rule _ _ allowed _ _ _ _ =>
  exact reduction rule (by simpa using! hranks) (by rcases allowed with rfl | rfl | rfl <;> simp)
 | pairOrdinary h _ _ _ hl _ _ => exact pair h (by simpa using! hl.1) hranks
 | tripleReduction _ _ _ _ _ => exact reduction .r2 (by simpa using! hranks) (by simp)
 | tripleOrdinary h _ _ _ _ _ _ _ =>
  exact triple h (max (h+1) (2*A.card)) (by simpa [z99] using! hranks)
 | bagReduction _ hp ht _ _ =>
  by_cases hP:(W.z5 value).card≤3*A.card
  ·exact canonical ⟨by simpa using! hp,by simpa using! ht⟩ hP
  ·exact reduction .r3 (by simpa using! hranks) (fun _ => lt_of_not_ge hP)
 | bagOrdinary _ _ hp ht h3 _ _ _ =>
  by_cases hP:(W.z5 value).card≤3*A.card
  ·exact canonical ⟨by simpa using! hp,by simpa using! ht⟩ hP
  ·have he:=W.z519 value w α i U (by omega) hα hv hr.pebbles_ge
    (Or.inl (lt_of_not_ge hP))
   exact False.elim (h3 ⟨i,by simpa using! hi,by simpa using! he⟩)
theorem z121.z134 (W:z1 Id C) (value:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 value) (hc:W.z0.card= A.card)
  (hv:W.z7 value w i U) {kind:z125}
  (hr:W.z121 value A.card kind):z130.{u} C w i nextA nextU:=
 (hr.z1007 W value step i hi hne hα ho hn hW hc hv).z1136
end z1
end MM
end
section
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
structure StageTwoCriticalCore (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ):Prop where
 gamma_ge:(2/9:ℝ)≤γ
 pebbles_ge:3*k≤(W.z5 v).card
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 z33:W.z56 v
 ice_solid:W.IceSolid v
 true_water:W.z48 v
 ice_unique:∀ c∈W.z0,(W.ice v c).card≤1
 two_early:∀ c∈W.z0,W.z2 v c=2→
  ∀ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k
 three_early:∀ c∈W.z0,W.z2 v c=3→
  ∃ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k
 two_clean:∀ c∈W.z0,W.z2 v c=2→ 1≤ W.z3 v c
 z104:∀ c∈W.z0,4≤ W.z2 v c→ 1≤ W.z3 v c
 deficient_three:∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=3
 deficient_entry:∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length=1
 deficit_le:∀ c∈W.z0,W.z3 v c < 1→
  z26 (W.z3 v c)≤ min (z187 γ) (1/27)
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ)
 largest_lt:z10 W.live.toList v 0 < 1-z42 γ
 frontier:W.z151 v k γ
structure z39 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ)
  : Prop extends W.StageTwoCriticalCore v k γ where
 ice_nonempty:(W.liveIce v).Nonempty
structure z132 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 representation:W.z25 v
 clean:W.Clean v
 pebbles_gt:2*k < (W.z5 v).card
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 largest_lt:z10 W.live.toList v 0 < (5/9:ℝ)
 water_lt:W.z18 v < (4/27:ℝ)
structure z177 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 pebbles_eq:(W.z5 v).card=2*k
 two_count:∀ c∈W.z0,W.z2 v c=2
 representation:W.z25 v
 numerical:W.z78 v
 water_lt:W.z18 v < (1/27:ℝ)
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 largest_lt:z10 W.live.toList v 0 < (5/9:ℝ)
structure z178 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) (γ:ℝ):Prop where
 gamma_ge:(2/9:ℝ)≤γ
 pebbles_eq:(W.z5 v).card=2*k
 two_count:∀ c∈W.z0,W.z2 v c=2
 representation:W.z25 v
 numerical:W.z78 v
 water_lt:W.z18 v < (4/27:ℝ)
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ)
 largest_lt:z10 W.live.toList v 0 < 1-z42 γ
 two_deficit:∀ c∈W.z0,W.z2 v c=2→ z26 (W.z3 v c)≤(1/18:ℝ)
 three_deficit:∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤ z187 γ
structure z142 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 pebbles_eq:(W.z5 v).card=2*k
 two_count:∀ c∈W.z0,W.z2 v c=2
 representation:W.z25 v
 clean:W.Clean v
 largest_lt:z10 W.live.toList v 0 < (5/9:ℝ)
 water_lt:W.z18 v < (2/9:ℝ)
inductive z40 where
 | deficitOrigin
 | cleanOrigin (gamma:ℝ)
 | critical (gamma:ℝ)
 | cleanIce
 | z59
 | pending
 | equalityDeficit
 | equalityCleanOrigin (gamma:ℝ)
 | equalityClean
def z15 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):z40→ Prop
 | .deficitOrigin => W.z45 v k
 | .cleanOrigin γ => W.z32 v k γ
 | .critical γ => W.z39 v k γ
 | .cleanIce => W.z108 v k
 | .z59 => W.z62 v k
 | .pending => W.z132 v k
 | .equalityDeficit => W.z177 v k
 | .equalityCleanOrigin γ => W.z178 v k γ
 | .equalityClean => W.z142 v k
omit [LinearOrder Id] in
theorem z78.z242 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.z78 v) (hW:W.z6 v) {c:C}
  (hc:c∈W.z0) (hd:W.z3 v c < 1) :
  (W.z2 v c=2∨W.z2 v c=3)∧(W.deficits c).length≤2:=by
 have hm:=h.min_two c hc
 have hp:=List.length_pos_iff.mpr (W.z296 v hW hc hd)
 have hcap:=h.capacity c hc hd
 omega
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z103 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ):z1 Id C:=
 W.exchange v Z Y ∅ {q} (min (v q) cap - δ)
@[simp] theorem z1836 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ):(W.z103 v Z Y q cap δ).live= W.live:=rfl
@[simp] theorem z1767 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ):(W.z103 v Z Y q cap δ).z0= W.z0:=rfl
@[simp] theorem z1609 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id):W.z103 v Z Y q (1/3) 0= W.z152 v Z Y q:=by
 simp only [z103,sub_zero,z152]
end z1
end MM
end
section
universe u v s
namespace MM
variable [G₀:z1154]
variable {ι:Type s} [DecidableEq ι] {m:ℕ}
def z286 (C:Type v) [DecidableEq C]
  (w:z9 ι (Fin m)) (i:ι) (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∃ (Id:Type u) (order:LinearOrder Id),
  letI:=order
  ∃ (W:z1 Id C) (value:Id→ ℝ) (mode:z1.z40),
   W.z6 value∧W.z7 value w i U∧W.z0.card=A.card∧
   W.z15 value A.card mode
end MM
end
section
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
@[simp] theorem z774 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ids:List Id) (r:ℕ) (q:Id) :
  (W.z127 v X ids r q).live= W.live:=by
 classical
 unfold z127
 split
 ·split
  ·rfl
  ·split <;> rfl
 ·rfl
end z1
end MM
end
namespace MM
open Finset
variable {n m:ℕ}
lemma choices (w:z9 (Fin n) (Fin m)) (A:Finset (Fin n))
  (U:Finset (Fin m)) (a:Fin n) (r:List ℕ) :
  (rankedMoves n m w.weight A U).choose a r↔
  z93 w (fun _ => 1) A U (.allocate a r):=by
 rw [(rankedMoves n m w.weight A U).choose_spec,z174]
 let O:=fun i p => z36 w (fun _ => 1) i (z22 (z17 U) p)
 let F:=z41 A.toList (z17 U) (z36 w (fun _ => 1))
 let k:=A.toList.length
 let p:=z23 k
 let q:=z109 k
 let b:=bagRanks k
 let t:=z99 k
 let x:=z12 k .r0
 let y:=z12 k .r1
 let z:=z12 k .r2
 let u:=z12 k .r3
 conv_lhs => rw [← mul_one (7/9:ℝ)]
 change (a∈A.toList∧O a r∧
    ((F p∧(r= x∨(¬F x∧r= y)∨(¬F x∧¬F y∧r= z)))∨
    (F p∧¬F x∧¬F y∧¬F z∧∃ h,k≤ h∧r=[0,h]∧∀ j,h < j→ ¬F [0,j])∨
    (¬F p∧F q∧r= z)∨
    (¬F p∧F q∧¬F z∧∃ h,k≤ h∧r= t h∧∀ j,h < j→ ¬F (t j))∨
    (¬F p∧¬F q∧r= u)∨
    (¬F p∧¬F q∧¬F u∧∃ h,h≤(z17 U).length-3*k∧r= b h∧∀ j,j < h→ ¬F (b j))))↔ _
 constructor
 ·rintro ⟨ha,hr,H⟩
  rcases H with ⟨hp,h⟩|⟨hp,hx,hy,hz,j,hj,rfl,hbig⟩|⟨hp,hq,rfl⟩|⟨hp,hq,hz,j,hj,rfl,hbig⟩|⟨hp,hq,rfl⟩|⟨hp,hq,hu,j,hj,rfl,hbig⟩
  ·rcases h with rfl|⟨hx,rfl⟩|⟨hx,hy,rfl⟩
   ·exact .pairReduction .r0 a hp (Or.inl rfl) (by simp) (by simp) ha hr
   ·exact .pairReduction .r1 a hp (Or.inr (Or.inl rfl)) (fun _ => hx) (by simp) ha hr
   ·exact .pairReduction .r2 a hp (Or.inr (Or.inr rfl)) (fun _ => hx) (fun _ => hy) ha hr
  ·refine .pairOrdinary j a hp ?_ ⟨hj,⟨a,ha,hr⟩,hbig⟩ ha hr
   rintro _ (rfl|rfl|rfl)
   ·exact hx
   ·exact hy
   ·exact hz
  ·exact .tripleReduction a hp hq ha hr
  ·exact .tripleOrdinary j a hp hq hz ⟨hj,⟨a,ha,hr⟩,hbig⟩ ha hr
  ·exact .bagReduction a hp hq ha hr
  ·exact .bagOrdinary j a hp hq hu ⟨hj,⟨a,ha,hr⟩,hbig⟩ ha hr
 ·intro h
  cases h with
  | pairReduction rule _ hp allowed hx hy ha hr =>
   refine ⟨ha,hr,Or.inl ⟨hp,?_⟩⟩
   rcases allowed with rfl|rfl|rfl
   ·exact Or.inl rfl
   ·exact Or.inr (Or.inl ⟨hx (by decide),rfl⟩)
   ·exact Or.inr (Or.inr ⟨hx (by decide),hy rfl,rfl⟩)
  | pairOrdinary j _ hp h hj ha hr =>
   exact ⟨ha,hr,Or.inr (Or.inl ⟨hp,h .r0 (by simp),h .r1 (by simp),h .r2 (by simp),j,hj.1,rfl,hj.2.2⟩)⟩
  | tripleReduction _ hp hq ha hr =>
   exact ⟨ha,hr,Or.inr (Or.inr (Or.inl ⟨hp,hq,rfl⟩))⟩
  | tripleOrdinary j _ hp hq hz hj ha hr =>
   exact ⟨ha,hr,Or.inr (Or.inr (Or.inr (Or.inl ⟨hp,hq,hz,j,hj.1,rfl,hj.2.2⟩)))⟩
  | bagReduction _ hp hq ha hr =>
   exact ⟨ha,hr,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp,hq,rfl⟩))))⟩
  | bagOrdinary j _ hp hq hu hj ha hr =>
   exact ⟨ha,hr,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp,hq,hu,j,hj.1,rfl,hj.2.2⟩))))⟩
end MM
namespace MM.z1
open Finset
variable [G₀:z1154] {Id C:Type} [LinearOrder Id] [DecidableEq C]
  (W:z1 Id C) (v:Id→ ℝ)
lemma flatProtection (c:C) (τ:ℝ) :
  W.z20 v c τ↔
  ∃ (s:Finset Id) (x y:ℝ),s⊆W.solids c∧0≤ x∧0≤ y∧x+y= W.fluid c∧
   τ≤ x+∑ e∈s,v e∧τ≤ y+∑ e∈W.solids c \ s,v e∧
   ∀ a,z44 (W.solids c) v a→
    a∈s∧∀ e∈W.solids c,IsPebble v e→ e≠a→ e∉s:=by
 constructor
 ·rintro ⟨⟨s,hs,x,y,hx,hy,hxy,ha,hb,hc⟩⟩
  exact ⟨s,x,y,hs,hx,hy,hxy,ha,hb,hc⟩
 ·rintro ⟨s,x,y,hs,hx,hy,hxy,ha,hb,hc⟩
  exact ⟨⟨s,hs,x,y,hx,hy,hxy,ha,hb,hc⟩⟩
lemma flatMaterialWellFormed:W.z28 v↔
 (∀ e∈W.live,0≤ v e)∧
 (∀ e∈W.live,∀ c,W.location e= some c→ c∈W.z0)∧
 (∀ c∈W.z0,0≤ W.fluid c)∧
 ((∑ c∈W.z0,W.fluid c)=∑ e∈W.registry,v e):=by
 constructor <;> rintro ⟨h0,h1,h2,h3⟩ <;> exact ⟨h0,h1,h2,h3⟩
lemma flatRegularCore:W.RegularCore v↔
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 (W.z25 v):=by
 constructor <;> rintro ⟨h0,h1⟩ <;> exact ⟨h0,h1⟩
lemma flatSmallWater:W.z433 v↔
 (W.RegularCore v)∧
 (W.z18 v < 1/9)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c+(W.deficits c).length≤4)∧
 (∀ c∈W.z0,∀ a∈W.deficits c,a < (2/27:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4⟩ <;> exact ⟨h0,h1,h2,h3,h4⟩
lemma flatMediumWater:W.z260 v↔
 (W.RegularCore v)∧
 (W.z18 v < 4/27)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=2∨W.z2 v c=3)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9))∧
 (∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length≤2)∧
 (∀ c∈W.z0,W.z3 v c < 1→ (25/27:ℝ) < W.z3 v c):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5⟩
lemma flatCleanFluid:W.z598 v↔
 (W.RegularCore v)∧
 (W.Clean v)∧
 (W.z18 v < 2/9):=by
 constructor <;> rintro ⟨h0,h1,h2⟩ <;> exact ⟨h0,h1,h2⟩
lemma flatPreCritical (k:ℕ):W.PreCritical v k↔
 (3*k≤(W.z5 v).card)∧
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 ((W.liveIce v).Nonempty)∧
 (W.z56 v)∧
 (W.IceSolid v)∧
 (∀ c∈W.z0,(W.ice v c).card≤1)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=3)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9))∧
 (∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length≤2)∧
 (∀ c∈W.z0,W.z3 v c < 1→ (25/27:ℝ) < W.z3 v c):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
lemma flatCritical (k:ℕ):W.Critical v k↔
 (W.PreCritical v k)∧
 (z10 W.live.toList v 0 < (1/3:ℝ))∧
 (∀ c∈W.z0,(W.ice v c).Nonempty→ W.z2 v c=3):=by
 constructor <;> rintro ⟨h0,h1,h2⟩ <;> exact ⟨h0,h1,h2⟩
lemma flatInitialAccounting (k:ℕ):W.z57 v k↔
 (W.z49 W.live)∧
 (W.z171 v)∧
 (∀ c∈W.z0,W.z3 v c < 1→ ((W.deficits c).length:ℝ)*(2/9+W.z18 v) < W.water v c)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c+(W.deficits c).length≤4)∧
 (W.z176 v→ k≤(W.z5 v).card)∧
 (W.z176 v→ ∃ q,W.z355 v q∧∀ c∈W.z0,∀ δ∈W.deficits c,δ < v q - (2/9+W.z18 v))∧
 (∀ c∈W.z0,∀ δ∈W.deficits c,δ < 1/6 - W.z18 v):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6⟩
lemma flatStageTwoNumerical:W.z78 v↔
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c+(W.deficits c).length≤4)∧
 (∀ c∈W.z0,∀ e∈W.deficits c,e < (2/27:ℝ))∧
 (∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤(1/18:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3⟩ <;> exact ⟨h0,h1,h2,h3⟩
lemma flatStageTwoCriticalCore (k:ℕ) (γ:ℝ):W.StageTwoCriticalCore v k γ↔
 ((2/9:ℝ)≤γ)∧
 (3*k≤(W.z5 v).card)∧
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 (W.z56 v)∧
 (W.IceSolid v)∧
 (W.z48 v)∧
 (∀ c∈W.z0,(W.ice v c).card≤1)∧
 (∀ c∈W.z0,W.z2 v c=2→ ∀ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k)∧
 (∀ c∈W.z0,W.z2 v c=3→ ∃ e∈W.pebbles v c,(z4 v W.live.toList).idxOf e < k)∧
 (∀ c∈W.z0,W.z2 v c=2→ 1≤ W.z3 v c)∧
 (∀ c∈W.z0,4≤ W.z2 v c→ 1≤ W.z3 v c)∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=3)∧
 (∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length=1)∧
 (∀ c∈W.z0,W.z3 v c < 1→ z26 (W.z3 v c)≤ min (z187 γ) (1/27))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ))∧
 (z10 W.live.toList v 0 < 1-z42 γ)∧
 (W.z151 v k γ):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩
lemma flatStageTwoD1 (k:ℕ):W.z45 v k↔
 (W.z25 v)∧
 (2*k < (W.z5 v).card)∧
 (W.z78 v)∧
 (W.z18 v < (1/27:ℝ))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9))∧
 (z10 W.live.toList v 0 < (5/9:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5⟩
lemma flatStageTwoD2 (k:ℕ) (γ:ℝ):W.z32 v k γ↔
 ((2/9:ℝ)≤γ)∧
 (W.z25 v)∧
 (2*k < (W.z5 v).card)∧
 (W.z78 v)∧
 (W.z18 v < (4/27:ℝ))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ))∧
 (z10 W.live.toList v 0 < 1-z42 γ)∧
 (∀ c∈W.z0,W.z2 v c=2→ z26 (W.z3 v c)≤(1/18:ℝ))∧
 (∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤ z187 γ)∧
 (W.z151 v k γ):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
lemma flatStageTwoI (k:ℕ) (γ:ℝ):W.z39 v k γ↔
 (W.StageTwoCriticalCore v k γ)∧
 ((W.liveIce v).Nonempty):=by
 constructor <;> rintro ⟨h0,h1⟩ <;> exact ⟨h0,h1⟩
lemma flatStageTwoC (k:ℕ):W.z108 v k↔
 (W.z56 v)∧
 (W.IceSolid v)∧
 (W.z48 v)∧
 (∀ c∈W.z0,1≤ W.z3 v c)∧
 (2*k < (W.z5 v).card)∧
 (z10 W.live.toList v 0 < (5/9:ℝ))∧
 ((W.liveIce v).Nonempty):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6⟩
lemma flatStageTwoF (k:ℕ):W.z62 v k↔
 (W.z25 v)∧
 (∀ c∈W.z0,1≤ W.z3 v c)∧
 (2*k < (W.z5 v).card)∧
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 (z10 W.live.toList v 0 < (13/27:ℝ))∧
 (W.z18 v < (2/9:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5⟩
lemma flatStageTwoPending (k:ℕ):W.z132 v k↔
 (W.z25 v)∧
 (W.Clean v)∧
 (2*k < (W.z5 v).card)∧
 (∀ c∈W.z0,2≤ W.z2 v c)∧
 (z10 W.live.toList v 0 < (5/9:ℝ))∧
 (W.z18 v < (4/27:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5⟩
lemma flatStageTwoEqualityD1 (k:ℕ):W.z177 v k↔
 ((W.z5 v).card=2*k)∧
 (∀ c∈W.z0,W.z2 v c=2)∧
 (W.z25 v)∧
 (W.z78 v)∧
 (W.z18 v < (1/27:ℝ))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9))∧
 (z10 W.live.toList v 0 < (5/9:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6⟩
lemma flatStageTwoEqualityD2 (k:ℕ) (γ:ℝ):W.z178 v k γ↔
 ((2/9:ℝ)≤γ)∧
 ((W.z5 v).card=2*k)∧
 (∀ c∈W.z0,W.z2 v c=2)∧
 (W.z25 v)∧
 (W.z78 v)∧
 (W.z18 v < (4/27:ℝ))∧
 (∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (z42 γ))∧
 (z10 W.live.toList v 0 < 1-z42 γ)∧
 (∀ c∈W.z0,W.z2 v c=2→ z26 (W.z3 v c)≤(1/18:ℝ))∧
 (∀ c∈W.z0,W.z2 v c=3→ z26 (W.z3 v c)≤ z187 γ):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
lemma flatStageTwoEqualityClean (k:ℕ):W.z142 v k↔
 ((W.z5 v).card=2*k)∧
 (∀ c∈W.z0,W.z2 v c=2)∧
 (W.z25 v)∧
 (W.Clean v)∧
 (z10 W.live.toList v 0 < (5/9:ℝ))∧
 (W.z18 v < (2/9:ℝ)):=by
 constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5⟩
set_option maxHeartbeats 2400000 in
lemma flatAll (j k:ℕ) (γ:ℝ) :
  (physicalClasses G₀.eps v W.z0 W.live W.location W.fluid W.deficits).choose j k γ↔
  ((j=0∧(W.z6 v))∨
   (j=1∧(W.z57 v k))∨
   (j=2∧(W.z45 v k))∨
   (j=3∧(W.z32 v k γ))∨
   (j=4∧(W.z39 v k γ))∨
   (j=5∧(W.z108 v k))∨
   (j=6∧(W.z62 v k))∨
   (j=7∧(W.z132 v k))∨
   (j=8∧(W.z177 v k))∨
   (j=9∧(W.z178 v k γ))∨
   (j=10∧(W.z142 v k))∨
   (j=11∧(W.Critical v k))∨
   (j=12∧(W.z433 v))∨
   (j=13∧(W.z260 v))∨
   (j=14∧(W.z598 v))∨
   (j=15∧(W.PreCritical v k))∨
   (j=16∧(W.Clean v))∨
   (j=17∧(W.z56 v))∨
   (j=18∧(W.WLC v))∨
   (j=19∧(3*k≤(W.z5 v).card))∨
   (j=20∧(z10 W.live.toList v 0 < 1/3))∨
   (j=21∧((W.z5 v).card≤3*k))∨
   (j=22∧(z10 W.live.toList v 0≤1/3))):=by
 rw [(physicalClasses _ _ _ _ _ _ _).choose_spec]
 conv_rhs => simp only [z6,flatProtection,flatMaterialWellFormed,flatRegularCore,flatSmallWater,flatMediumWater,flatCleanFluid,flatPreCritical,flatCritical,flatInitialAccounting,flatStageTwoNumerical,flatStageTwoCriticalCore,flatStageTwoD1,flatStageTwoD2,flatStageTwoI,flatStageTwoC,flatStageTwoF,flatStageTwoPending,flatStageTwoEqualityD1,flatStageTwoEqualityD2,flatStageTwoEqualityClean]
 dsimp only [z26,z42,z187,ice,liveIce,IsIce]
 apply Iff.of_eq
 congr! <;> first | rfl | (ext; simp [solids])
end MM.z1
namespace MM
open z1
variable [G₀:z1154] {n m:ℕ} (C:Type) [DecidableEq C]
  (w:z9 (Fin n) (Fin m)) (i:Fin n)
  (A:Finset (Fin n)) (U:Finset (Fin m))
noncomputable def marks {Id C:Type} [LinearOrder Id] [DecidableEq C]
  (W:z1 Id C) (v:Id→ ℝ):=
 (physicalClasses G₀.eps v W.z0 W.live W.location W.fluid W.deficits).choose
lemma profileEq (Q:(ℕ→ ℕ→ ℝ→ Prop)→ Prop) :
  (realizable G₀.eps C A.card (w.weight i) U).choose Q↔
  ∃ (Id:Type) (_:LinearOrder Id) (W:z1 Id C) (v:Id→ ℝ),
   W.z6 v∧W.z0.card= A.card∧W.z7 v w i U∧Q (marks W v):=by
 rw [(realizable _ _ _ _ _).choose_spec]
 have he {Id:Type} [LinearOrder Id] (W:z1 Id C) (v:Id→ ℝ) :
   marks W v 0 A.card 0↔ W.z6 v:=by
  rw [marks,flatAll]
  simp
 constructor
 ·rintro ⟨Id,o,v,B,L,x,f,d,hw,hc,hv,hq⟩
  let W:z1 Id C:=⟨B,L,x,f,d⟩
  refine ⟨Id,o,W,v,(he W v).mp hw,hc,?_,hq⟩
  exact hv
 ·rintro ⟨Id,o,W,v,hw,hc,hv,hq⟩
  exact ⟨Id,o,v,W.z0,W.live,W.location,W.fluid,W.deficits,(he W v).mpr hw,hc,hv,hq⟩
lemma denseEq :
  (denseProfiles (w.weight i) U).choose A.card↔ z147.{0} w i A U:=by
 rw [(denseProfiles _ _).choose_spec]
 constructor
 ·rintro ⟨Id,o,v,L,S,f,⟨h1,h2,h3⟩,h4,h5,h6,h7⟩
  exact ⟨Id,o,⟨L,S,f⟩,v,⟨h1,h2,h3⟩,h4,h5,h6,h7⟩
 ·rintro ⟨Id,o,D,v,⟨h1,h2,h3⟩,h4,h5,h6,h7⟩
  exact ⟨Id,o,v,D.live,D.solids,D.fluid,⟨h1,h2,h3⟩,h4,h5,h6,h7⟩
end MM
namespace MM
open z1 Finset
variable [G₀:z1154] {n m:ℕ} {C:Type} [DecidableEq C]
  {w:z9 (Fin n) (Fin m)} {i:Fin n}
  {A:Finset (Fin n)} {U:Finset (Fin m)}
lemma mark2 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 2 k γ↔ W.z45 v k:=by
 rw [marks,flatAll]
 simp
lemma mark3 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 3 k γ↔ W.z32 v k γ:=by
 rw [marks,flatAll]
 simp
lemma mark4 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 4 k γ↔ W.z39 v k γ:=by
 rw [marks,flatAll]
 simp
lemma mark5 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 5 k γ↔ W.z108 v k:=by
 rw [marks,flatAll]
 simp
lemma mark6 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 6 k γ↔ W.z62 v k:=by
 rw [marks,flatAll]
 simp
lemma mark7 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 7 k γ↔ W.z132 v k:=by
 rw [marks,flatAll]
 simp
lemma mark8 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 8 k γ↔ W.z177 v k:=by
 rw [marks,flatAll]
 simp
lemma mark9 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 9 k γ↔ W.z178 v k γ:=by
 rw [marks,flatAll]
 simp
lemma mark10 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 10 k γ↔ W.z142 v k:=by
 rw [marks,flatAll]
 simp
lemma mark22 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 22 k γ↔ z10 W.live.toList v 0≤1/3:=by
 rw [marks,flatAll]
 simp
def stageTags (k:ℕ) (p:ℕ→ ℕ→ ℝ→ Prop):Prop:=
  (p 2 k 0∨(∃ γ,p 3 k γ)∨(∃ γ,p 4 k γ)∨p 5 k 0∨p 6 k 0∨
   p 7 k 0∨p 8 k 0∨(∃ γ,p 9 k γ)∨p 10 k 0)
lemma stageEquiv :
  (realizable G₀.eps C A.card (w.weight i) U).choose (stageTags A.card)↔
   z286.{0} C w i A U:=by
 rw [profileEq C w i A U]
 constructor
 ·rintro ⟨Id,o,W,v,hw,hc,hv,hs⟩
  refine ⟨Id,o,W,v,?_⟩
  simp only [stageTags,mark2,mark3,mark4,mark5,mark6,mark7,mark8,mark9,mark10] at hs
  rcases hs with h | ⟨γ,h⟩ | ⟨γ,h⟩ | h | h | h | h | ⟨γ,h⟩ | h
  ·exact ⟨.deficitOrigin,hw,hv,hc,h⟩
  ·exact ⟨.cleanOrigin γ,hw,hv,hc,h⟩
  ·exact ⟨.critical γ,hw,hv,hc,h⟩
  ·exact ⟨.cleanIce,hw,hv,hc,h⟩
  ·exact ⟨.z59,hw,hv,hc,h⟩
  ·exact ⟨.pending,hw,hv,hc,h⟩
  ·exact ⟨.equalityDeficit,hw,hv,hc,h⟩
  ·exact ⟨.equalityCleanOrigin γ,hw,hv,hc,h⟩
  ·exact ⟨.equalityClean,hw,hv,hc,h⟩
 ·rintro ⟨Id,o,W,v,q,hw,hv,hc,hs⟩
  refine ⟨Id,o,W,v,hw,hc,hv,?_⟩
  simp only [stageTags,mark2,mark3,mark4,mark5,mark6,mark7,mark8,mark9,mark10]
  cases q with
  | deficitOrigin => exact (Or.inl hs)
  | cleanOrigin γ => exact (Or.inr (Or.inl ⟨γ,hs⟩))
  | critical γ => exact (Or.inr (Or.inr (Or.inl ⟨γ,hs⟩)))
  | cleanIce => exact (Or.inr (Or.inr (Or.inr (Or.inl hs))))
  | z59 => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))
  | pending => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs))))))
  | equalityDeficit => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))))
  | equalityCleanOrigin γ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ,hs⟩))))))))
  | equalityClean => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs))))))))
end MM
namespace MM
open z1 Finset
variable [G₀:z1154] {n m:ℕ} {C:Type} [DecidableEq C]
  {w:z9 (Fin n) (Fin m)} {i:Fin n}
  {A:Finset (Fin n)} {U:Finset (Fin m)}
lemma mark0 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 0 k γ↔ W.z6 v:=by
 rw [marks,flatAll]
 simp
lemma mark11 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 11 k γ↔ W.Critical v k:=by
 rw [marks,flatAll]
 simp
lemma mark12 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 12 k γ↔ W.z433 v:=by
 rw [marks,flatAll]
 simp
lemma mark13 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 13 k γ↔ W.z260 v:=by
 rw [marks,flatAll]
 simp
lemma mark14 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 14 k γ↔ W.z598 v:=by
 rw [marks,flatAll]
 simp
lemma mark18 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 18 k γ↔ W.WLC v:=by
 rw [marks,flatAll]
 simp
lemma mark19 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 19 k γ↔ 3*k≤(W.z5 v).card:=by
 rw [marks,flatAll]
 simp
lemma mark20 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 20 k γ↔ z10 W.live.toList v 0 < 1/3:=by
 rw [marks,flatAll]
 simp
lemma mark21 {Id C:Type} [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (γ:ℝ):marks W v 21 k γ↔ (W.z5 v).card≤3*k:=by
 rw [marks,flatAll]
 simp

lemma canonEq :
  (canonicalProfiles G₀.eps (w.weight i) U).choose A.card↔
  z161.{0} w i A U:=by
 rw [(canonicalProfiles _ _ _).choose_spec]
 constructor
 ·rintro ⟨Id,o,v,B,L,x,f,d,hw,hv,hb,hL,hp,hwlc,hsk⟩
  let W:z1 Id (Fin A.card):=⟨B,L,x,f,d⟩
  exact ⟨Id,o,A.card,W,v,rfl,(mark0 W v A.card 0).mp hw,
   ⟨hb,hL,(mark21 W v A.card 0).mp hp,(mark18 W v A.card 0).mp hwlc,hsk⟩,hv⟩
 ·rintro ⟨Id,o,k,W,v,rfl,hw,⟨hb,hL,hp,hwlc,hsk⟩,hv⟩
  exact ⟨Id,o,v,W.z0,W.live,W.location,W.fluid,W.deficits,
   (mark0 W v A.card 0).mpr hw,hv,hb,hL,(mark21 W v A.card 0).mpr hp,
    (mark18 W v A.card 0).mpr hwlc,hsk⟩
def regime (C:Type) [DecidableEq C] (w:z9 (Fin n) (Fin m))
  (i:Fin n) (A:Finset (Fin n)) (U:Finset (Fin m)) (j:ℕ):Prop:=
 (phases G₀.eps C A.card (w.weight i) U).choose j
lemma phaseSix :
  regime C w i A U 6↔ z130.{0} C w i A U:=by
 rw [regime,(phases _ _ _ _ _).choose_spec]
 simp only [show (6:ℕ)≠0 by decide,show (6:ℕ)≠1 by decide,show (6:ℕ)≠2 by decide,
  show (6:ℕ)≠3 by decide,show (6:ℕ)≠4 by decide,show (6:ℕ)≠5 by decide,
  false_and,true_and,false_or,or_false]
 refine or_congr canonEq (or_congr (denseEq w i A U) ?_)
 rw [profileEq C w i A U,profileEq C w i A U]
 simp only [mark11,mark12,mark13,mark14,mark19,mark20]
 constructor
 ·rintro (⟨Id,o,W,v,hw,hc,hv,h⟩ | ⟨Id,o,W,v,hw,hc,hv,h,hp,hl⟩)
  ·exact ⟨Id,o,W,v,hw,hc,hv,Or.inl h⟩
  ·refine ⟨Id,o,W,v,hw,hc,hv,Or.inr ?_⟩
   rcases h with h|h|h
   ·exact ⟨.z87,h,hp,hl⟩
   ·exact ⟨.z82,h,hp,hl⟩
   ·exact ⟨.z59,h,hp,hl⟩
 ·rintro ⟨Id,o,W,v,hw,hc,hv,h|⟨t,h,hp,hl⟩⟩
  ·exact Or.inl ⟨Id,o,W,v,hw,hc,hv,h⟩
  ·refine Or.inr ⟨Id,o,W,v,hw,hc,hv,?_,hp,hl⟩
   cases t with
   | z87 => exact Or.inl h
   | z82 => exact Or.inr (Or.inl h)
   | z59 => exact Or.inr (Or.inr h)
end MM

open MM MM.z1

theorem OMA.solution : OMA.R_g_mms_universal_constant_R2_H2_R1_H2_R1.H2 := by
 intro n m eps he hs x ho hn C dc A U i a r hi ha hm k L V l
 letI inst:z1154:=⟨eps,he,hs⟩
 let w:z9 (Fin n) (Fin m):=⟨x⟩
 have ord:z14 w:=fun i _ _ hij => ho i hij
 have move:=(choices w A U a r).mp hm
 let step:=z1565 (fun _ => ∅) move
 intro X Y h
 change regime C w i (A.erase a) V 6
 apply phaseSix.mpr
 change (realizable inst.eps C A.card (w.weight i) U).choose _ at h
 rw [profileEq C w i A U] at h
 obtain ⟨Id,o,W,v,hW,hc,hv,h⟩:=h
 simp only [mark12,mark13,mark14,mark19,mark20] at h
 have go {t:z125} (ht:W.z58 v t):z130.{0} C w i (A.erase a) V:=by
  have hr:W.z121 v A.card t:=⟨ht,h.2.1,h.2.2⟩
  exact hr.z134 W v step i hi ha rfl ord (fun g _ => hn i g) hW hc hv
 rcases h.1 with ht|ht|ht
 ·exact go (t:=.z87) ht
 ·exact go (t:=.z82) ht
 ·exact go (t:=.z59) ht

