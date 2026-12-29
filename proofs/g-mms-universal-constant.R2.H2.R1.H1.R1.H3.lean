import OMAReductions.R_g_mms_universal_constant_R2_H2_R1_H1_R1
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
theorem z850 {k h:Nat} (hh:0 < h):(z99 k h).Nodup:=by
 simp [z99,List.nodup_cons]
 omega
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
theorem z280 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C)
  (hW:W.z28 v) (hS:S⊆W.solids X)
  (hc:c∈W.z0.erase X) (hγ:0≤γ c) :
  W.z3 v c≤(W.z11 v X S route γ).z3 v c:=by
 rw [W.z307 v X S route γ c hc]
 exact le_add_of_nonneg_right
  (W.z380 v X S route γ c hW hS (Finset.mem_erase.mp hc).1 hγ)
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
noncomputable def shortage (W:z1 Id C) (v:Id→ ℝ):ℕ:=
 ∑ c∈W.z0,(2 - W.z2 v c)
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
noncomputable def z250 (W:z1 Id C) (v:Id→ ℝ) (n:ℕ):Finset Id:=
 ((z4 v W.live.toList).take n).toFinset
omit [DecidableEq C] in
theorem z671 (W:z1 Id C) (v:Id→ ℝ) (n:ℕ) :
  W.z250 v n⊆W.live:=by
 intro e he
 have hmem:=List.mem_of_mem_take (List.mem_toFinset.mp he)
 simpa using! hmem
end
end z1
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
theorem z406 [DecidableEq C]
  (W:z1 Id C) (v:Id→ ℝ) (X:C) (S:Finset Id)
  (route:Id→ C) (γ:C→ ℝ) (hS:S⊆W.live) :
  ((W.z11 v X S route γ).z5 v).card=
   (W.z5 v).card - (S.filter (IsPebble v)).card:=by
 exact W.z506 _ v S hS rfl
theorem z529 [DecidableEq C]
  (W:z1 Id C) (v:Id→ ℝ) (hW:W.z28 v)
  (hsolid:∀ e∈W.live,IsPebble v e→ ∃ c,W.location e= some c) :
  (∑ c∈W.z0,W.z2 v c)=(W.z5 v).card:=by
 classical
 have hset:W.z5 v= W.z0.biUnion (W.pebbles v):=by
  ext e
  simp only [z105,Finset.mem_biUnion,z16,z8]
  constructor
  ·rintro ⟨hl,hp⟩
   obtain ⟨c,hc⟩:=hsolid e hl hp
   exact ⟨c,hW.location_mem e hl c hc,⟨hl,hc⟩,hp⟩
  ·rintro ⟨c,_,⟨hl,_⟩,hp⟩
   exact ⟨hl,hp⟩
 rw [hset,Finset.card_biUnion]
 ·rfl
 ·intro X _ Y _ hXY
  exact (W.z35 hXY).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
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
theorem z321 (W:z1 Id C) (v:Id→ ℝ) :
  W.z18 v < 2 / 9:=by
 classical
 unfold z18
 rw [Finset.max'_lt_iff]
 intro x hx
 rcases Finset.mem_insert.mp hx with rfl | hx
 ·linarith [G₀.small]
 ·obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
  exact lt_of_not_ge (Finset.mem_filter.mp he).2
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
theorem z179 (p:z148 S fluid v τ):p.isolated⊆S:=by
 exact Finset.insert_subset p.first_rank.1 p.nonpebbles_subset
end z148
def z20 [DecidableEq C] (W:z1 Id C) (v:Id→ ℝ)
  (c:C) (τ:ℝ):Prop:=Nonempty (z98 (W.solids c) (W.fluid c) v τ)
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
omit [LinearOrder Id] in
theorem z296 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) {c:C} (hc:c∈W.z0)
  (hd:W.z3 v c < 1):(W.deficits c)≠[]:=by
 intro he
 have hs:=(hW.2 c hc).2
 rw [he,List.sum_nil] at hs
 have hh:=(z71 _).mp hs.symm
 linarith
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
noncomputable def z92 (W:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id):z1 Id C:=
 { W with
  location:=fun e => if e∈S then none else W.location e
  fluid:=fun c => W.fluid c+∑ e∈S ∩ W.solids c,v e }
@[simp] theorem z1763 (W:z1 Id C) (v:Id→ ℝ) (S:Finset Id) :
  (W.z92 v S).z0= W.z0:=rfl
@[simp] theorem z1832 (W:z1 Id C) (v:Id→ ℝ) (S:Finset Id) :
  (W.z92 v S).live= W.live:=rfl
@[simp] theorem z1778 (W:z1 Id C) (v:Id→ ℝ) (S:Finset Id) :
  (W.z92 v S).deficits= W.deficits:=rfl
theorem z525 (W:z1 Id C) (v:Id→ ℝ) (S:Finset Id) (c:C) :
  (W.z92 v S).solids c= W.solids c \ S:=by
 ext e
 by_cases he:e∈S <;> simp [z8,z92,he]
theorem z348 (W:z1 Id C) (v:Id→ ℝ) (S:Finset Id)
  (hS:S⊆W.live):(W.z92 v S).registry= W.registry ∪ S:=by
 ext e
 by_cases he:e∈S
 ·simp [z54,z92,he,hS he]
 ·simp [z54,z92,he]
theorem z241 (W:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (c:C):(W.z92 v S).z3 v c= W.z3 v c:=by
 rw [z3,z525]
 change (W.fluid c+∑ e∈S ∩ W.solids c,v e)+∑ e∈W.solids c \ S,v e=_
 have hh:=Finset.sum_sdiff (f:=v) (show S ∩ W.solids c⊆W.solids c from Finset.inter_subset_right)
 have he:W.solids c \ (S ∩ W.solids c)= W.solids c \ S:=by ext e; simp
 rw [he] at hh
 unfold z3
 linarith
private theorem z1336 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (S:Finset Id) (hS:S⊆W.live) :
  W.z0.biUnion (fun c => S ∩ W.solids c)= S \ W.registry:=by
 ext e
 simp only [Finset.mem_biUnion,Finset.mem_inter,Finset.mem_sdiff]
 constructor
 ·rintro ⟨c,_,he,hc⟩
  exact ⟨he,fun hr => Finset.disjoint_left.mp (W.z397 c) hc hr⟩
 ·rintro ⟨he,hreg⟩
  cases hloc:W.location e with
  | none => exact False.elim (hreg ((W.z54 e).mpr ⟨hS he,hloc⟩))
  | some c => exact ⟨c,hW.location_mem e (hS he) c hloc,he,
    (W.z8 c e).mpr ⟨hS he,hloc⟩⟩
theorem z1479 (W:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hW:W.z28 v) (hS:S⊆W.live) :
  (W.z92 v S).z28 v:=by
 refine ⟨hW.value_nonneg,?_,?_,?_⟩
 ·intro e he c hc
  have hn:e∉S:=by intro hs; simp [z92,hs] at hc
  exact hW.location_mem e he c (by simpa [z92,hn] using! hc)
 ·intro c hc
  exact add_nonneg (hW.z43 c hc) (Finset.sum_nonneg fun e he =>
   hW.value_nonneg e ((W.z8 c e).mp (Finset.mem_inter.mp he).2).1)
 ·rw [z348 W v S hS]
  change (∑ c∈W.z0,(W.fluid c+∑ e∈S ∩ W.solids c,v e))=_
  rw [Finset.sum_add_distrib,hW.fluid_sum_eq]
  have hsum:(∑ c∈W.z0,∑ e∈S ∩ W.solids c,v e)=∑ e∈S \ W.registry,v e:=by
   rw [← z1336 W v hW S hS,Finset.sum_biUnion]
   intro c _ d _ hcd
   exact (W.z35 hcd).mono Finset.inter_subset_right Finset.inter_subset_right
  have hd:Disjoint W.registry (S \ W.registry):=Finset.disjoint_left.mpr
   (fun e he hf => (Finset.mem_sdiff.mp hf).2 he)
  rw [hsum,← Finset.sum_union hd]
  congr 1
  ext e
  simp
theorem z304 (W:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hW:W.z6 v) (hS:S⊆W.live) :
  (W.z92 v S).z6 v:=by
 refine ⟨W.z1479 v S hW.1 hS,?_⟩
 intro c hc
 rw [z241]
 exact hW.2 c hc
theorem z669 (W:z1 Id C) (v:Id→ ℝ)
  (S:Finset Id) (hS:∀ e∈S,¬ IsPebble v e) (c:C) :
  (W.z92 v S).pebbles v c= W.pebbles v c:=by
 ext e
 simp only [z16,z525,Finset.mem_sdiff]
 constructor
 ·exact fun h => ⟨h.1.1,h.2⟩
 ·exact fun h => ⟨⟨h.1,fun hs => hS e hs h.2⟩,h.2⟩
theorem z516 (W:z1 Id C) (v:Id→ ℝ)
  (hsolid:∀ e∈W.live,IsPebble v e→ ∃ c,W.location e= some c) :
  (W.z92 v (W.live.filter (fun e => ¬ IsPebble v e))).z25 v:=by
 classical
 intro e he
 change e∈W.live at he
 by_cases hp:IsPebble v e
 ·simpa [z92,hp] using! hsolid e he hp
 ·simp [z92,he,hp]
theorem z884 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:2*W.z0.card≤(W.z5 v).card)
  {Z:C} (hZ:Z∈W.z0) (hshort:W.z2 v Z < 2) :
  ∃ Y∈W.z0,Y≠Z∧3≤ W.z2 v Y:=by
 classical
 by_contra h
 have hle:∀ Y∈W.z0,W.z2 v Y≤2:=by
  intro Y hY
  by_cases hYZ:Y= Z
  ·subst Y; omega
  ·by_contra hn
   exact h ⟨Y,hY,hYZ,by omega⟩
 have hsum:(∑ Y∈W.z0,W.z2 v Y) <
   ∑ _Y∈W.z0,2:=
  Finset.sum_lt_sum hle ⟨Z,hZ,hshort⟩
 rw [W.z353 v hW hrep] at hsum
 have hlt:(W.z5 v).card < 2*W.z0.card:=by
  simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using! hsum
 exact not_lt_of_ge hP hlt
omit [DecidableEq Id] in
theorem z543 (W:z1 Id C) (v:Id→ ℝ)
  {Y:C} (hY:3≤ W.z2 v Y) :
  ∃ q∈W.pebbles v Y,∀ e∈W.pebbles v Y,v q≤ v e:=by
 classical
 apply Finset.exists_min_image
 exact Finset.card_pos.mp (by change 0 < W.z2 v Y; omega)
omit [DecidableEq Id] in
theorem z1197 (W:z1 Id C) (v:Id→ ℝ)
  (hrep:W.z25 v) (hclean:W.Clean v)
  (hmax:∀ e∈W.live,v e < (2 / 3:ℝ))
  {Z:C} (hZ:Z∈W.z0) (hshort:W.z2 v Z < 2) :
  (1 / 3:ℝ) < W.fluid Z:=by
 classical
 have hcard:(W.solids Z).card < 2:=by
  simpa only [z2,W.z65 v hrep] using! hshort
 have hc:=hclean Z hZ
 rcases Nat.eq_zero_or_pos (W.solids Z).card with hempty | hpos
 ·have he:W.solids Z=∅:=Finset.card_eq_zero.mp hempty
  simp only [z3,he,Finset.sum_empty,add_zero] at hc
  linarith
 ·obtain ⟨e,he⟩:=Finset.card_eq_one.mp (show (W.solids Z).card=1 by omega)
  have hl:e∈W.live:=((z8 W Z e).mp (by simp [he])).1
  have hv:=hmax e hl
  simp only [z3,he,Finset.sum_singleton] at hc
  linarith
omit [DecidableEq Id] in
theorem z885 (W:z1 Id C) (v:Id→ ℝ)
  (hrep:W.z25 v) (hclean:W.Clean v)
  (hmax:∀ e∈W.live,v e < (2 / 3:ℝ))
  {Z Y:C} (hZ:Z∈W.z0) (hshort:W.z2 v Z < 2)
  {q:Id} (hq:q∈W.pebbles v Y) :
  0≤ min (v q) (1 / 3:ℝ)∧min (v q) (1 / 3:ℝ)≤ W.fluid Z:=by
 have hqv:(2 / 9:ℝ)≤ v q:=(z16 W v Y q).mp hq |>.2
 have hf:=W.z1197 v hrep hclean hmax hZ hshort
 constructor
 ·exact le_min (by linarith) (by norm_num)
 ·exact (min_le_right _ _).trans hf.le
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
theorem z894 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  (W.z152 v Z Y q).z3 v Z=
    W.z3 v Z+v q - min (v q) (1 / 3:ℝ)∧
   (W.z152 v Z Y q).z3 v Y=
    W.z3 v Y - v q+min (v q) (1 / 3:ℝ)∧
   (∀ c,c≠Z→ c≠Y→
    (W.z152 v Z Y q).z3 v c= W.z3 v c):=by
 have hs:=Finset.singleton_subset_iff.mpr hq
 refine ⟨?_,?_,?_⟩
 ·simpa [z152] using!
   W.z327 v Z Y ∅ {q} (min (v q) (1 / 3:ℝ))
    hZY (Finset.empty_subset _) hs
 ·simpa [z152] using!
   W.z262 v Z Y ∅ {q} (min (v q) (1 / 3:ℝ))
    hZY (Finset.empty_subset _) hs
 ·intro c hcZ hcY
  exact W.z255 v Z Y ∅ {q} _ c hcZ hcY
   (Finset.empty_subset _) hs
theorem z714 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hclean:W.Clean v)
  (Z Y:C) (q:Id) (hY:Y∈W.z0) (hZY:Z≠Y)
  (hthree:3≤ W.z2 v Y) (hq:q∈W.pebbles v Y)
  (hleast:∀ e∈W.pebbles v Y,v q≤ v e) :
  (W.z152 v Z Y q).Clean v:=by
 classical
 obtain ⟨hqs,_hqp⟩:=(z16 W v Y q).mp hq
 obtain ⟨hvalZ,hvalY,hvalO⟩:=W.z894 v Z Y q hZY hqs
 intro c hc
 by_cases hcZ:c= Z
 ·subst c
  rw [hvalZ]
  have h:=hclean Z hc
  have hm:=min_le_left (v q) (1 / 3:ℝ)
  linarith
 ·by_cases hcY:c= Y
  ·subst c
   by_cases hsmall:v q≤(1 / 3:ℝ)
   ·rw [hvalY,min_eq_left hsmall]
    simpa using! hclean Y hY
   ·have hqbig:(1 / 3:ℝ) < v q:=lt_of_not_ge hsmall
    have hcard:2≤((W.pebbles v Y).erase q).card:=by
     have hh:=Finset.card_erase_add_one hq
     unfold z2 at hthree
     omega
    have hsum:2*v q≤∑ e∈(W.pebbles v Y).erase q,v e:=by
     have hle:(∑ _e∈(W.pebbles v Y).erase q,v q)≤
       ∑ e∈(W.pebbles v Y).erase q,v e:=
      Finset.sum_le_sum (fun e he => hleast e (Finset.mem_of_mem_erase he))
     have hcR:(2:ℝ)≤((W.pebbles v Y).erase q).card:=by exact_mod_cast hcard
     simp only [Finset.sum_const,nsmul_eq_mul] at hle
     nlinarith
    have hsub:(W.pebbles v Y).erase q⊆(W.solids Y).erase q:=
     Finset.erase_subset_erase _ (Finset.filter_subset _ _)
    have hsumall:(∑ e∈(W.pebbles v Y).erase q,v e)≤
      ∑ e∈(W.solids Y).erase q,v e:=by
     apply Finset.sum_le_sum_of_subset_of_nonneg hsub
     intro e he _
     exact hW.value_nonneg e ((z8 W Y e).mp (Finset.mem_of_mem_erase he)).1
    have hf:=hW.z43 Y hY
    change 1≤(W.z152 v Z Y q).fluid Y+
     ∑ e∈(W.z152 v Z Y q).solids Y,v e
    rw [W.z817 v Z Y q hZY hqs]
    change 1≤(W.z53 Z Y ∅ {q} (min (v q) (1 / 3:ℝ))).fluid Y+_
    rw [W.z164 Z Y ∅ {q} _ hZY,min_eq_right hqbig.le]
    linarith
  ·rw [hvalO c hcZ hcY]
   exact hclean c hc
theorem z855 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hrep:W.z25 v) (hclean:W.Clean v)
  (hmax:∀ e∈W.live,v e < (2 / 3:ℝ))
  (Z Y:C) (q:Id) (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hZY:Z≠Y) (hshort:W.z2 v Z < 2) (hq:q∈W.pebbles v Y) :
  (W.z152 v Z Y q).z6 v:=by
 have hpay:=W.z885 v hrep hclean hmax hZ hshort hq
 apply W.z239 v Z Y ∅ {q} _ hW hZ hY hZY
  (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr ((z16 W v Y q).mp hq).1)
  hpay.2
 have hf:=hW.1.z43 Y hY
 linarith [hpay.1]
theorem z1053 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hq:q∈W.pebbles v Y) :
  (W.z152 v Z Y q).registry= W.registry:=by
 exact W.z677 Z Y ∅ {q} (min (v q) (1 / 3:ℝ)) (Finset.empty_subset _)
  (Finset.singleton_subset_iff.mpr ((z16 W v Y q).mp hq).1)
omit [DecidableEq Id] in
theorem z233 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z171 v) (hclean:W.Clean v) {c:C} (hc:c∈W.z0) :
  W.deficits c=[]:=by
 have hr:=hW c hc
 apply (z180 hr.1).mp
 rw [hr.2,z71]
 exact hclean c hc
theorem z1077 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hZ:Z∈W.z0) (hZY:Z≠Y)
  (hshort:W.z2 v Z < 2) (hthree:3≤ W.z2 v Y)
  (hq:q∈W.pebbles v Y) :
  (W.z152 v Z Y q).shortage v+1= W.shortage v:=by
 classical
 obtain ⟨hcZ,hcY,hcO⟩:=W.z1033 v Z Y q hZY hq
 have heq:∀ c∈W.z0,
   (2 - (W.z152 v Z Y q).z2 v c)+
    (if c= Z then 1 else 0)=2 - W.z2 v c:=by
  intro c _
  by_cases hc:c= Z
  ·rw [hc]
   simp only [ite_true,hcZ]
   omega
  ·simp only [if_neg hc,add_zero]
   by_cases hc':c= Y
   ·subst c; omega
   ·rw [hcO c hc hc']
 have hs:=Finset.sum_congr rfl heq
 simpa [shortage,Finset.sum_add_distrib,hZ] using! hs
omit [DecidableEq Id] in
theorem z684 (W:z1 Id C) (v:Id→ ℝ) :
  W.shortage v=0↔ ∀ c∈W.z0,2≤ W.z2 v c:=by
 simp [shortage,Finset.sum_eq_zero_iff,Nat.sub_eq_zero_iff_le]
theorem z172 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hP:(W.z5 v).card=2*W.z0.card)
  (hbalanced:∀ c∈W.z0,2≤ W.z2 v c) :
  ∀ c∈W.z0,W.z2 v c=2:=by
 intro c hc
 by_contra hn
 have hh:2 < W.z2 v c:=by have:=hbalanced c hc; omega
 have hsum:=Finset.sum_lt_sum hbalanced ⟨c,hc,hh⟩
 rw [W.z353 v hW hrep,hP] at hsum
 have heq:(∑ _c∈W.z0,2)=2*W.z0.card:=by simp [mul_comm]
 omega
theorem z1195 (W:z1 Id C) (v:Id→ ℝ)
  (hmax:∀ e∈W.live,v e < (1 / 3:ℝ))
  (Z Y:C) (q:Id) (hZY:Z≠Y) (hq:q∈W.pebbles v Y) :
  ∀ c,(W.z152 v Z Y q).z3 v c= W.z3 v c:=by
 have hqs:=(z16 W v Y q).mp hq |>.1
 have hqv:=hmax q ((z8 W Y q).mp hqs).1
 obtain ⟨hZ,hY,hO⟩:=W.z894 v Z Y q hZY hqs
 intro c
 by_cases hcZ:c= Z
 ·subst c; rw [hZ,min_eq_left hqv.le]; ring
 ·by_cases hcY:c= Y
  ·subst c; rw [hY,min_eq_left hqv.le]; ring
  ·exact hO c hcZ hcY
inductive z170 (v:Id→ ℝ) :
  z1 Id C→ z1 Id C→ ℕ→ Prop where
 | nil (W):z170 v W W 0
 | cons (W V:z1 Id C) (n:ℕ) (Z Y:C) (q:Id)
   (hZ:Z∈W.z0) (hY:Y∈W.z0) (hZY:Z≠Y)
   (hshort:W.z2 v Z < 2) (hthree:3≤ W.z2 v Y)
   (hq:q∈W.pebbles v Y) (hleast:∀ e∈W.pebbles v Y,v q≤ v e)
   (tail:z170 v (W.z152 v Z Y q) V n) :
   z170 v W V (n+1)
theorem z1198 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hrep:W.z25 v) (hclean:W.Clean v)
  (hmax:∀ e∈W.live,v e < (2 / 3:ℝ))
  (hP:2*W.z0.card≤(W.z5 v).card) :
  ∃ V:z1 Id C,
   z170 v W V (W.shortage v)∧V.z6 v∧
   V.z25 v∧V.Clean v∧
   V.live= W.live∧V.z0= W.z0∧V.registry= W.registry∧
   (∀ c∈V.z0,2≤ V.z2 v c):=by
 classical
 generalize hn:W.shortage v= n
 induction n using Nat.strong_induction_on generalizing W with
 | h n ih =>
  by_cases hzero:n=0
  ·have hp0:W.shortage v=0:=hn.trans hzero
   subst n
   exact ⟨W,hp0.symm ▸ z170.nil W,hW,hrep,hclean,rfl,rfl,rfl,
    (W.z684 v).mp hp0⟩
  ·have hnot:¬ ∀ c∈W.z0,2≤ W.z2 v c:=by
    intro hh
    exact hzero (hn.symm.trans ((W.z684 v).mpr hh))
   push_neg at hnot
   obtain ⟨Z,hZ,hshort⟩:=hnot
   obtain ⟨Y,hY,hYZ,hthree⟩:=W.z884 v hW.1 hrep hP hZ hshort
   obtain ⟨q,hq,hleast⟩:=W.z543 v hthree
   let U:=W.z152 v Z Y q
   have hUw:U.z6 v:=W.z855 v hW hrep hclean hmax
    Z Y q hZ hY hYZ.symm hshort hq
   have hUr:U.z25 v:=W.z668 v Z Y q hrep hq
   have hUc:U.Clean v:=W.z714 v hW.1 hclean Z Y q hY hYZ.symm hthree hq hleast
   have hUm:∀ e∈U.live,v e < (2 / 3:ℝ):=hmax
   have hUp:2*U.z0.card≤(U.z5 v).card:=hP
   have hpot:U.shortage v+1= W.shortage v:=
    W.z1077 v Z Y q hZ hYZ.symm hshort hthree hq
   obtain ⟨V,htrace,hVw,hVr,hVc,hVl,hVn,hVreg,hVbal⟩:=
    ih (U.shortage v) (by omega) U hUw hUr hUc hUm hUp rfl
   refine ⟨V,?_,hVw,hVr,hVc,hVl,hVn,?_,hVbal⟩
   ·have ht:=z170.cons W V (U.shortage v) Z Y q hZ hY hYZ.symm
     hshort hthree hq hleast htrace
    simpa only [hpot,hn] using! ht
   ·exact hVreg.trans (W.z1053 v Z Y q hq)
theorem z170.exact {v:Id→ ℝ} {W V:z1 Id C} {n:ℕ}
  (trace:z170 v W V n)
  (hmax:∀ e∈W.live,v e < (1 / 3:ℝ)) :
  ∀ c,V.z3 v c= W.z3 v c:=by
 induction trace with
 | nil W => exact fun _ => rfl
 | cons W V n Z Y q _ _ hZY _ _ hq _ _ ih =>
  intro c
  exact (ih hmax c).trans (W.z1195 v hmax Z Y q hZY hq c)
theorem z542 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hrep:W.z25 v) (hclean:W.Clean v)
  (hmax:∀ e∈W.live,v e < (2 / 3:ℝ))
  (hP:2*W.z0.card≤(W.z5 v).card) :
  ∃ V:z1 Id C,
   z170 v W V (W.shortage v)∧V.z6 v∧
   V.z25 v∧V.Clean v∧
   V.live= W.live∧V.z0= W.z0∧V.registry= W.registry∧
   (W.z5 v).card=(V.z5 v).card∧
   (∀ c∈V.z0,2≤ V.z2 v c∧V.deficits c=[])∧
   ((W.z5 v).card=2*W.z0.card→
    ∀ c∈V.z0,V.z2 v c=2)∧
   ((∀ e∈W.live,v e < (1 / 3:ℝ))→
    ∀ c,V.z3 v c= W.z3 v c):=by
 obtain ⟨V,ht,hw,hr,hc,hl,hn,hreg,hbal⟩:=
  W.z1198 v hW hrep hclean hmax hP
 have hpeq:V.z5 v= W.z5 v:=by unfold z5; rw [hl]
 refine ⟨V,ht,hw,hr,hc,hl,hn,hreg,by rw [hpeq],?_,?_,?_⟩
 ·intro c hmem
  exact ⟨hbal c hmem,V.z233 v hw.2 hc hmem⟩
 ·intro heq
  apply V.z172 v hw.1 hr _ hbal
  simpa only [hpeq,hn] using! heq
 ·exact ht.exact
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
theorem z137 [DecidableEq ι]
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (ranks:List ℕ) (hi:i∈A)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) ranks) :
  ¬ z36 w α i (z22 (z17 U) ranks):=by
 intro he
 exact hf ⟨i,by simpa using! hi,he⟩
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
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [DecidableEq C] in
theorem z60 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (he:e∈W.live) :
  z10 W.live.toList v ((z4 v W.live.toList).idxOf e)= v e:=by
 have hm:e∈z4 v W.live.toList:=(z47 v _ e).mpr (Finset.mem_toList.mpr he)
 simp [z10,z29,List.getElem?_idxOf hm]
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
noncomputable def z350 (γ:ℝ):ℝ:=min (γ-2/9) (1/27)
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
theorem z107 (γ:ℝ) (hγ:(2/9:ℝ)≤γ) :
  (4/9:ℝ)≤ z42 γ∧z42 γ≤(13/27:ℝ)∧
  (1/54:ℝ)≤ z187 γ∧z187 γ≤(1/18:ℝ)∧
  z187 γ+z350 γ=(1/18:ℝ):=by
 unfold z187 z350 z42
 by_cases h:γ+2/9≤(13/27:ℝ)
 ·rw [min_eq_right h,min_eq_left (by linarith:γ-2/9≤(1/27:ℝ))]
  constructor
  ·linarith
  ·constructor
   ·exact h
   ·constructor
    ·linarith
    ·constructor <;> linarith
 ·rw [min_eq_left (le_of_not_ge h),min_eq_right (by linarith:(1/27:ℝ)≤γ-2/9)]
  norm_num
theorem z1648 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hrep:W.z25 v) (hclean:W.Clean v)
  (hP:2*k < (W.z5 v).card) (hmin:∀ c∈W.z0,2≤ W.z2 v c)
  (hsmall:z10 W.live.toList v 0 < (13/27:ℝ)):W.z62 v k:=
 ⟨hrep,hclean,hP,hmin,hsmall,W.z321 v⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
theorem z650 (w:z9 ι (Fin m))
  (α:ι→ ℝ) (A:Finset ι) (U:Finset (Fin m)) (a:ι) (ha:a∈A)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  z29 (z17 U) (w.weight a) 0+
   z29 (z17 U) (w.weight a) A.card < (7/9:ℝ)*α a:=by
 have he:=z137 w α a A U _ ha hf
 have hk:0 < A.card:=Finset.card_pos.mpr ⟨a,ha⟩
 have hh:w.toValuation.val a (z27 U (z23 A.card)) < (7/9:ℝ)*α a:=
  lt_of_not_ge he
 rw [z316 w a U _ (by simp [z23]; omega)] at hh
 simpa only [z23,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using! hh
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [DecidableEq C] in
theorem z403 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  z10 W.live.toList v 0+z10 W.live.toList v A.card < (7/9:ℝ):=by
 have hh:=z650 w α A U i hi hf
 rw [hα,mul_one] at hh
 linarith [hv 0,hv A.card]
omit [DecidableEq C] in
theorem z503 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U) (hP:2*A.card < (W.z5 v).card)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  z10 W.live.toList v 0 < (5/9:ℝ):=by
 have hs:=W.z403 v w α i A U hi hα hv hf
 have hp:=(z37.z66 W).z209 v A.card (by
  change A.card < (W.z5 v).card; omega)
 change (2/9:ℝ)≤ z10 W.live.toList v A.card at hp
 linarith
omit [DecidableEq C] in
theorem z978 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z28 v) (hv:W.z7 v w i U)
  (hP:2*A.card < (W.z5 v).card)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  let γ:=z10 W.live.toList v A.card
  (2/9:ℝ)≤γ∧W.z151 v A.card γ∧
   z10 W.live.toList v 0 < 1-z42 γ∧
   (4/9:ℝ)≤ z42 γ∧z42 γ≤(13/27:ℝ)∧
   (1/54:ℝ)≤ z187 γ∧z187 γ≤(1/18:ℝ)∧
   z187 γ+z350 γ=(1/18:ℝ):=by
 let γ:=z10 W.live.toList v A.card
 have hp:(2/9:ℝ)≤γ:=(z37.z66 W).z209 v A.card (by
  change A.card < (W.z5 v).card; omega)
 have hs:=W.z403 v w α i A U hi hα hv hf
 have hm:=W.z205 v hW.value_nonneg
 have hfront:W.z151 v A.card γ:=by
  intro r hr hg
  exact False.elim (not_lt_of_ge (hm hr) hg)
 refine ⟨hp,hfront,?_,z107 γ hp⟩
 have ht:z42 γ≤γ+2/9:=min_le_right _ _
 change z10 W.live.toList v 0+γ < (7/9:ℝ) at hs
 linarith
end z1
end MM
namespace MM
variable [G₀:z1154]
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
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z269 (W:z1 Id C) (v:Id→ ℝ)
  (hwater:W.z48 v) (c:C):W.solids c= W.pebbles v c ∪ W.ice v c:=by
 classical
 ext e
 simp only [Finset.mem_union,z16,ice,Finset.mem_filter]
 constructor
 ·intro he
  by_cases hp:IsPebble v e
  ·exact Or.inl ⟨he,hp⟩
  ·refine Or.inr ⟨he,?_,lt_of_not_ge hp⟩
   by_contra hh
   have hl:=(W.z8 c e).mp he
   have hw:=hwater e hl.1 (lt_of_not_ge hh)
   rw [hw] at hl
   cases hl.2
 ·exact fun h => h.elim And.left And.left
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
end MM
end
section
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [LinearOrder Id] [DecidableEq C] in
theorem z88 (W Q:z1 Id C) (P:Id→ Prop)
  (hl:Q.live⊆W.live) (hr:Q.registry= W.registry)
  (hp:∀ e∈W.live,P e→ ∃ c,W.location e= some c) :
  ∀ e∈Q.live,P e→ ∃ c,Q.location e= some c:=by
 intro e he hpe
 obtain ⟨c,hc⟩:=hp e (hl he) hpe
 cases hq:Q.location e with
 | none =>
  have hQr:e∈Q.registry:=(Q.z54 e).mpr ⟨he,hq⟩
  rw [hr] at hQr
  have hWr:=((W.z54 e).mp hQr).2
  rw [hc] at hWr
  contradiction
 | some d => exact ⟨d,rfl⟩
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
def z98.weaken {S:Finset Id} {f τ τ':ℝ} {v:Id→ ℝ}
  (p:z98 S f v τ) (h:τ'≤τ):z98 S f v τ':=
 { p with isolatedValue:=h.trans p.isolatedValue,otherValue:=h.trans p.otherValue }
theorem z20.weaken (W:z1 Id C) (v:Id→ ℝ)
  {c:C} {τ τ':ℝ} (h:W.z20 v c τ) (hle:τ'≤τ) :
  W.z20 v c τ':=by
 obtain ⟨p⟩:=h
 exact ⟨p.weaken hle⟩
omit [LinearOrder Id] in
theorem z78.z242 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.z78 v) (hW:W.z6 v) {c:C}
  (hc:c∈W.z0) (hd:W.z3 v c < 1) :
  (W.z2 v c=2∨W.z2 v c=3)∧(W.deficits c).length≤2:=by
 have hm:=h.min_two c hc
 have hp:=List.length_pos_iff.mpr (W.z296 v hW hc hd)
 have hcap:=h.capacity c hc hd
 omega
theorem z177.z87 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z177 v k):W.z433 v:=
 ⟨⟨h.numerical.min_two,h.representation⟩,by linarith [h.water_lt],
  h.protection,h.numerical.capacity,h.numerical.entry_lt⟩
theorem z178.z82 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z178 v k γ):W.z260 v:=by
 refine ⟨⟨h.numerical.min_two,h.representation⟩,h.water_lt,
  fun c hc _ => Or.inl (h.two_count c hc),
  fun c hc hd => (h.protection c hc hd).weaken W v (z107 γ h.gamma_ge).1,?_,?_⟩
 ·intro c hc hd
  have hh:=h.numerical.capacity c hc hd
  rw [h.two_count c hc] at hh
  omega
 ·intro c hc hd
  have hh:=h.two_deficit c hc (h.two_count c hc)
  have hl:1-W.z3 v c≤ z26 (W.z3 v c):=le_max_right _ _
  linarith
omit [DecidableEq C] in
theorem z1414 (W:z1 Id C) (v:Id→ ℝ)
  (r:ℕ) (hP:(W.z5 v).card≤ r) :
  z10 W.live.toList v r≤ W.z18 v:=by
 by_cases hr:r < (z4 v W.live.toList).length
 ·let e:=(z4 v W.live.toList)[r]
  have he:e∈W.live:=Finset.mem_toList.mp ((z47 v _ e).mp (List.getElem_mem hr))
  have heidx:(z4 v W.live.toList).idxOf e= r:=
   (z38 v W.live.nodup_toList).idxOf_getElem r hr
  have hn:¬ IsPebble v e:=by
   intro hp
   have hh:=(W.z64 v e he).mp hp
   rw [heidx] at hh
   omega
  have hh:=W.z264 v he hn
  simpa only [z10,z29,List.getElem?_eq_getElem hr,
   Option.map_some,Option.getD_some,e] using! hh
 ·rw [z10,z502 _ _ (le_of_not_gt hr)]
  exact W.z175 v
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
theorem z975 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z6 v) (hc:W.z0.card= A.card)
  (hv:W.z7 v w i U) (hP:(W.z5 v).card≤2*A.card)
  (hwlc:W.WLC v)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  let Q:=W.canonicalize v (Finset.card_pos.mpr ⟨i,hi⟩)
  Q.z6 (z30 v)∧Q.z70 (z30 v)∧
   Q.z7 (z30 v) w i U∧Q.z0.card= A.card:=by
 have hk:=Finset.card_pos.mpr ⟨i,hi⟩
 have hsum:=W.z403 v w α i A U hi hα hv hf
 have hthird:=W.z1414 v (2*A.card) hP
 have hfirst:(∑ e∈z94 (z4 v W.live.toList) A.card ⟨0,hk⟩,v e) <
   (7/9:ℝ)+W.z18 v:=by
  rw [z484 _ (z38 _ W.live.nodup_toList)]
  simp only [Nat.add_zero]
  change z10 W.live.toList v 0+z10 W.live.toList v A.card+
   z10 W.live.toList v (2*A.card) < _
  linarith
 have hp:=W.z875 v hW.1 hk hc (by omega) hwlc hfirst.le
 exact ⟨hp.1,hp.2,W.z874 v hk hW.1.value_nonneg hv,W.z876 v hk⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z1106 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z6 v) (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (he:W.z177 v A.card∨(∃ γ,W.z178 v A.card γ)∨
   W.z142 v A.card)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  let Q:=W.canonicalize v (Finset.card_pos.mpr ⟨i,hi⟩)
  Q.z6 (z30 v)∧Q.z70 (z30 v)∧
   Q.z7 (z30 v) w i U∧Q.z0.card= A.card:=by
 have hdata:(W.z5 v).card=2*A.card∧W.WLC v:=by
  rcases he with h | ⟨γ,h⟩ | h
  ·exact ⟨h.pebbles_eq,z58.wlc W v (kind:=.z87) (h.z87 W v)⟩
  ·exact ⟨h.pebbles_eq,z58.wlc W v (kind:=.z82) (h.z82 W v)⟩
  ·refine ⟨h.pebbles_eq,?_⟩
   intro c hcc
   have hh:=h.clean c hcc
   have hw:=h.water_lt
   linarith
 exact W.z975 v w α i A U hi hα hW hc hv hdata.1.le hdata.2 hf
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {Id:Type*} [LinearOrder Id]
theorem z1393 {v:Id→ ℝ} {a b:Id}
  (hab:z86 v a b) (hba:z86 v b a):a= b:=by
 have hv:v a= v b:=le_antisymm (z244 hba) (z244 hab)
 exact le_antisymm ((z447 v a b hv).mp hab)
  ((z447 v b a hv.symm).mp hba)
theorem z335 (ids:List Id) (v:Id→ ℝ)
  (hs:ids.Pairwise (z86 v)) {a b:Id}
  (ha:a∈ids) (hb:b∈ids) (hne:a≠b) :
  z86 v a b↔ ids.idxOf a < ids.idxOf b:=by
 have hA:=List.idxOf_lt_length_of_mem ha
 have hB:=List.idxOf_lt_length_of_mem hb
 have hgetA:ids[ids.idxOf a]= a:=List.getElem_idxOf hA
 have hgetB:ids[ids.idxOf b]= b:=List.getElem_idxOf hB
 constructor
 ·intro hab
  by_contra hh
  have hneidx:ids.idxOf a≠ids.idxOf b:=fun he => hne ((List.idxOf_inj ha).mp he)
  have hlt:ids.idxOf b < ids.idxOf a:=by omega
  have hba:=(List.pairwise_iff_getElem.mp hs) _ _ hB hA hlt
  rw [hgetA,hgetB] at hba
  exact hne (z1393 hab hba)
 ·intro hlt
  have hh:=(List.pairwise_iff_getElem.mp hs) _ _ hA hB hlt
  simpa only [hgetA,hgetB] using! hh
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
def z116 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∀ a∈A,z29 (z17 U) (w.weight a) 0 < (7/9:ℝ)*α a
end MM
namespace MM
variable [G₀:z1154]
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
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
noncomputable def z76 (W:z1 Id C) (v:Id→ ℝ):z1 Id C:=
 W.z92 v (W.live.filter (fun e => ¬ IsPebble v e))
@[simp] theorem z813 (W:z1 Id C) (v:Id→ ℝ) (c:C) :
  (W.z76 v).fluid c= W.water v c:=by
 classical
 unfold z76 z92 water
 dsimp only
 congr 1
 apply Finset.sum_congr
 ·ext e
  simp only [Finset.mem_inter,Finset.mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨((W.z8 c e).mp h.1).1,h.2⟩,h.1⟩⟩
 ·intro e he; rfl
theorem z522 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hsolid:W.z56 v) :
  (W.z76 v).z6 v∧(W.z76 v).z25 v∧
  (∀ c,(W.z76 v).z3 v c= W.z3 v c)∧
  (∀ c,(W.z76 v).deficits c= W.deficits c)∧
  (∀ c,(W.z76 v).pebbles v c= W.pebbles v c)∧
  (W.z76 v).live= W.live∧(W.z76 v).z0= W.z0:=by
 exact ⟨W.z304 v _ hW (Finset.filter_subset _ _),
  W.z516 v hsolid,
  fun c => W.z241 v _ c,fun _ => rfl,
  fun c => W.z669 v _ (fun _ he => (Finset.mem_filter.mp he).2) c,rfl,rfl⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z828 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z6 v) (hv:W.z7 v w i U)
  (hclean:W.Clean v) (hrep:W.z25 v)
  (hmin:∀ c∈W.z0,2≤ W.z2 v c)
  (hP:2*A.card < (W.z5 v).card) (hwater:W.z18 v < (4/27:ℝ))
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  W.z32 v A.card (z10 W.live.toList v A.card):=by
 have hnil:∀ c∈W.z0,W.deficits c=[]:=by
  intro c hc
  apply (z180 (hW.2 c hc).1).mp
  rw [(hW.2 c hc).2,(z71 _).mpr (hclean c hc)]
 have hd0:∀ c∈W.z0,z26 (W.z3 v c)=0:=
  fun c hc => (z71 _).mpr (hclean c hc)
 obtain ⟨hγ,hfront,hlargest,_htlo,_hthi,hβlo,_hβhi,_hβη⟩:=
  W.z978 v w α i A U hi hα hW.1 hv hP hf
 refine ⟨hγ,hrep,hP,⟨hmin,?_,?_,?_⟩,hwater,?_,hlargest,?_,?_,hfront⟩
 ·intro c hc hd; exact False.elim (not_lt_of_ge (hclean c hc) hd)
 ·intro c hc e he; rw [hnil c hc] at he; contradiction
 ·intro c hc _; rw [hd0 c hc]; norm_num
 ·intro c hc hd; exact False.elim (not_lt_of_ge (hclean c hc) hd)
 ·intro c hc _; rw [hd0 c hc]; norm_num
 ·intro c hc _; rw [hd0 c hc]; linarith
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [LinearOrder Id] [DecidableEq C] in
theorem z766 (W:z1 Id C) (v:Id→ ℝ)
  (h:¬ (W.liveIce v).Nonempty):W.z18 v < (4/27:ℝ):=by
 classical
 unfold z18
 rw [Finset.max'_lt_iff]
 intro x hx
 rcases Finset.mem_insert.mp hx with rfl | hx
 ·linarith [G₀.small]
 ·obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨hel,hp⟩:=Finset.mem_filter.mp he
  by_contra hh
  apply h
  refine ⟨e,Finset.mem_filter.mpr ⟨hel,?_,?_⟩⟩
  ·exact le_of_not_gt hh
  ·exact lt_of_not_ge hp
theorem z1661 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (hW:W.z6 v) (hsolid:W.z56 v) (hclean:W.Clean v)
  (hc:W.z0.card= k) (hP:2*k≤(W.z5 v).card)
  (hmax:z10 W.live.toList v 0 < (5/9:ℝ))
  (hi:¬ (W.liveIce v).Nonempty) :
  ∃ Q:z1 Id C,
   z170 v (W.z76 v) Q ((W.z76 v).shortage v)∧
   Q.z6 v∧Q.Clean v∧Q.WLC v∧Q.live= W.live∧Q.z0= W.z0∧
   Q.registry= W.registry ∪ W.live.filter (fun e => ¬ IsPebble v e)∧
   (∀ c∈Q.z0,Q.deficits c=[])∧
   (Q.z132 v k∨Q.z142 v k):=by
 classical
 let F:=W.z76 v
 obtain ⟨hF,hr,hvals,_,_,_,_⟩:=W.z522 v hW hsolid
 have hfc:F.Clean v:=by intro c hcc; rw [hvals c]; exact hclean c hcc
 have hm:∀ e∈F.live,v e < (2/3:ℝ):=by
  intro e he
  have hh:=(W.z110 v he).trans_lt hmax
  linarith
 obtain ⟨Q,ht,hQ,hrQ,hQc,hl,hct,hreg,hpebs,hbal,htwo,_⟩:=F.z542 v hF hr hfc hm
  (by change 2*W.z0.card≤_; rwa [hc])
 have hw:Q.z18 v < (4/27:ℝ):=by
  rw [Q.z320 W v hl]
  exact W.z766 v hi
 have hmQ:z10 Q.live.toList v 0 < (5/9:ℝ):=by simpa only [hl] using! hmax
 have hpQ:(Q.z5 v).card=(W.z5 v).card:=hpebs.symm
 have hwlc:Q.WLC v:=by
  intro c hcc
  have hh:=hQc c hcc
  linarith
 refine ⟨Q,ht,hQ,hQc,hwlc,hl,hct,
  hreg.trans (W.z348 v _ (Finset.filter_subset _ _)),
  fun c hcc => (hbal c hcc).2,?_⟩
 by_cases hp:2*k < (W.z5 v).card
 ·exact Or.inl ⟨hrQ,hQc,by rwa [hpQ],fun c hcc => (hbal c hcc).1,hmQ,hw⟩
 ·have he:(W.z5 v).card=2*k:=by omega
  exact Or.inr ⟨hpQ.trans he,htwo (by change (W.z5 v).card=2*W.z0.card; rwa [hc]),
   hrQ,hQc,hmQ,by linarith⟩
omit [DecidableEq C] in
theorem z788 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) {e:Id} (he:e∈W.live) :
  e∈W.z250 v k↔ (z4 v W.live.toList).idxOf e < k:=by
 exact List.mem_toFinset.trans (List.mem_take_iff_idxOf_lt (by simpa using! he))
omit [DecidableEq C] in
theorem z1192 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hk:k≤ W.live.card):(W.z250 v k).card= k:=by
 rw [z250,List.toFinset_card_of_nodup
  ((z38 v W.live.nodup_toList).take),List.length_take,
  z85,Finset.length_toList,Nat.min_eq_left hk]
omit [DecidableEq C] in
theorem z1542 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hk:k≤(W.z5 v).card) :
  W.z250 v k⊆W.z5 v:=by
 intro e he
 have hl:=W.z671 v k he
 refine (W.z105 v e).mpr ⟨hl,?_⟩
 exact (W.z64 v e hl).mpr
  (((W.z788 v k hl).mp he).trans_le hk)
noncomputable def z188 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (c:C):Finset Id:=W.pebbles v c ∩ W.z250 v k
theorem z453 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (c:C) (e:Id) :
  e∈W.z188 v k c↔ e∈W.pebbles v c∧
   (z4 v W.live.toList).idxOf e < k:=by
 rw [z188,Finset.mem_inter]
 constructor
 ·rintro ⟨he,hp⟩
  exact ⟨he,(W.z788 v k
   ((W.z8 c e).mp ((W.z16 v c e).mp he).1).1).mp hp⟩
 ·rintro ⟨he,hp⟩
  exact ⟨he,(W.z788 v k
   ((W.z8 c e).mp ((W.z16 v c e).mp he).1).1).mpr hp⟩
theorem z844 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hW:W.z28 v) (hsolid:W.z56 v)
  (hk:k≤(W.z5 v).card) :
  (∑ c∈W.z0,(W.z188 v k c).card)= k:=by
 classical
 have hset:W.z0.biUnion (W.z188 v k)= W.z250 v k:=by
  ext e
  simp only [Finset.mem_biUnion,z188,Finset.mem_inter]
  constructor
  ·rintro ⟨c,_,_,he⟩; exact he
  ·intro he
   obtain ⟨hl,hp⟩:=(W.z105 v e).mp (W.z1542 v k hk he)
   obtain ⟨c,hc⟩:=hsolid e hl hp
   exact ⟨c,hW.location_mem e hl c hc,(W.z16 v c e).mpr
    ⟨(W.z8 c e).mpr ⟨hl,hc⟩,hp⟩,he⟩
 rw [← Finset.card_biUnion,hset,W.z1192 v k]
 ·exact hk.trans (Finset.card_le_card (Finset.filter_subset _ _))
 ·intro c hc d hd hcd
  exact (W.z35 hcd).mono
   ((Finset.inter_subset_left).trans (Finset.filter_subset _ _))
   ((Finset.inter_subset_left).trans (Finset.filter_subset _ _))
theorem z1109 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) {c:C} (hmin:2≤ W.z2 v c)
  (htwo:W.z2 v c=2→ ∀ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k)
  (hthree:W.z2 v c=3→ ∃ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k) :
  4≤ W.z2 v c+(W.z188 v k c).card:=by
 by_cases hp2:W.z2 v c=2
 ·have heq:W.z188 v k c= W.pebbles v c:=by
   ext e
   rw [z453]
   exact ⟨And.left,fun he => ⟨he,htwo hp2 e he⟩⟩
  change 4≤ W.z2 v c+_
  rw [heq]
  change 4≤ W.z2 v c+W.z2 v c
  omega
 ·by_cases hp3:W.z2 v c=3
  ·obtain ⟨e,he,hr⟩:=hthree hp3
   have hh:=Finset.card_pos.mpr ⟨e,(W.z453 v k c e).mpr ⟨he,hr⟩⟩
   omega
  ·omega
theorem z1662 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hW:W.z28 v) (hsolid:W.z56 v)
  (hcard:W.z0.card= k) (hk:k≤(W.z5 v).card)
  (hmin:∀ c∈W.z0,2≤ W.z2 v c)
  (htwo:∀ c∈W.z0,W.z2 v c=2→ ∀ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k)
  (hthree:∀ c∈W.z0,W.z2 v c=3→ ∃ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k) :
  3*k≤(W.z5 v).card:=by
 have hs:=Finset.sum_le_sum (fun c hc =>
  W.z1109 v k (hmin c hc) (htwo c hc) (hthree c hc))
 rw [Finset.sum_add_distrib,W.z529 v hW hsolid,
  W.z844 v k hW hsolid hk] at hs
 simp only [Finset.sum_const,smul_eq_mul,hcard] at hs
 omega
end z1
inductive z1156 where
 | smallAnchor | twoIce | iceLate | sparse | twoLate | threeNoEarly | critical
 deriving DecidableEq,Repr
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
noncomputable def z154 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ) :
  z1156:=by
 classical
 exact if z10 W.live.toList v 0 < (13/27:ℝ) then .smallAnchor
  else if ∃ c∈W.z0,2≤(W.ice v c).card then .twoIce
  else if ∃ c∈W.z0,(W.ice v c).Nonempty∧
   ∃ e∈W.pebbles v c,k≤(z4 v W.live.toList).idxOf e then .iceLate
  else if ∃ c∈W.z0,W.z2 v c < 2 then .sparse
  else if ∃ c∈W.z0,W.z2 v c=2∧
   ∃ e∈W.pebbles v c,k≤(z4 v W.live.toList).idxOf e then .twoLate
  else if ∃ c∈W.z0,W.z2 v c=3∧
   ∀ e∈W.pebbles v c,k≤(z4 v W.live.toList).idxOf e then .threeNoEarly
  else .critical
theorem z1097 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (h:W.z154 v k=.critical) :
  (13/27:ℝ)≤ z10 W.live.toList v 0∧
  (∀ c∈W.z0,(W.ice v c).card≤1)∧
  (∀ c∈W.z0,(W.ice v c).Nonempty→ ∀ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k)∧
  (∀ c∈W.z0,2≤ W.z2 v c)∧
  (∀ c∈W.z0,W.z2 v c=2→ ∀ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k)∧
  (∀ c∈W.z0,W.z2 v c=3→ ∃ e∈W.pebbles v c,
   (z4 v W.live.toList).idxOf e < k):=by
 classical
 unfold z154 at h
 split_ifs at h with hsmall htwo hice hsparse htwoLate hthree; try contradiction
 refine ⟨le_of_not_gt hsmall,?_,?_,?_,?_,?_⟩
 ·intro c hc
  by_contra hh
  exact htwo ⟨c,hc,by omega⟩
 ·intro c hc hi e he
  by_contra hh
  exact hice ⟨c,hc,hi,e,he,by omega⟩
 ·intro c hc
  by_contra hh
  exact hsparse ⟨c,hc,by omega⟩
 ·intro c hc hp e he
  by_contra hh
  exact htwoLate ⟨c,hc,hp,e,he,by omega⟩
 ·intro c hc hp
  by_contra hh
  push_neg at hh
  exact hthree ⟨c,hc,hp,hh⟩
theorem z108.z915 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z6 v) (hc:W.z0.card= A.card)
  (hv:W.z7 v w i U) (hC:W.z108 v A.card)
  (hpair:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card))
  (htest:W.z154 v A.card=.critical) :
  W.z39 v A.card (z10 W.live.toList v A.card):=by
 obtain ⟨_,hice,_,hmin,htwo,hthree⟩:=W.z1097 v A.card htest
 obtain ⟨hγ,hfront,hmax,_,_,_,_,_⟩:=W.z978 v w α i A U hi hα
  hW.1 hv hC.pebbles_gt hpair
 have hP:=W.z1662 v A.card hW.1 hC.z33 hc
  (by have hh:=hC.pebbles_gt; omega) hmin htwo hthree
 have hfalse:∀ c∈W.z0,W.z3 v c < 1→ False:=
  fun c hcc hd => not_lt_of_ge (hC.clean c hcc) hd
 refine ⟨⟨hγ,hP,hmin,hC.z33,hC.ice_solid,hC.true_water,hice,htwo,hthree,
  fun c hcc _ => hC.clean c hcc,fun c hcc _ => hC.clean c hcc,
  fun c hcc hd => False.elim (hfalse c hcc hd),
  fun c hcc hd => False.elim (hfalse c hcc hd),
  fun c hcc hd => False.elim (hfalse c hcc hd),
  fun c hcc hd => False.elim (hfalse c hcc hd),hmax,hfront⟩,hC.ice_nonempty⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
theorem z93.z299
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ} {ell t:ℕ}
  (hs:z93 w α A U (.allocate a ranks))
  (hr:ranks=[0,ell,t]) (hk:1 < A.card) :
  z288 A.toList (z17 U) (z36 w α) ell:=by
 cases (z174 w α A U _).mp hs with
 | pairReduction rule _ _ allowed _ _ _ _ =>
  rcases allowed with rfl | rfl | rfl <;> simp [z12] at hr
  omega
 | pairOrdinary h _ _ _ _ _ _ => simp [z23] at hr
 | tripleReduction _ _ _ _ _ => simp [z12] at hr; omega
 | tripleOrdinary h _ _ _ _ hl _ _ =>
  simp only [z99,Finset.length_toList,List.cons.injEq,true_and,
   and_true] at hr
  simpa only [hr.1] using! hl
 | bagReduction _ _ _ _ _ => simp [z12] at hr
 | bagOrdinary n _ _ hn _ hfirst _ _ =>
  have hh:=congrArg List.length hr
  have hn0:n=0:=by simpa [bagRanks,z109] using! hh
  exact False.elim (hn (by simpa [bagRanks,hn0] using! hfirst.2.1))
theorem z93.z343
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ} {ell t:ℕ}
  (hs:z93 w α A U (.allocate a ranks))
  (hr:ranks=[0,ell,t]) (hk:1 < A.card) :
  ¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card):=by
 cases (z174 w α A U _).mp hs with
 | pairReduction rule _ _ allowed _ _ _ _ =>
  rcases allowed with rfl | rfl | rfl <;> simp [z12] at hr
  omega
 | pairOrdinary h _ _ _ _ _ _ => simp [z23] at hr
 | tripleReduction _ hp _ _ _ => simpa only [Finset.length_toList] using! hp
 | tripleOrdinary h _ hp _ _ _ _ _ => simpa only [Finset.length_toList] using! hp
 | bagReduction _ hp _ _ _ => simpa only [Finset.length_toList] using! hp
 | bagOrdinary n _ hp _ _ _ _ _ => simpa only [Finset.length_toList] using! hp
namespace z1
variable {Id C:Type*} [LinearOrder Id]
omit [DecidableEq ι] in
theorem z595 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (he:e∈W.live) (hice:IsIce v e) :
  (W.z5 v).card≤(z4 v W.live.toList).idxOf e:=by
 by_contra h
 have hp:=(W.z64 v e he).2 (by omega)
 exact not_lt_of_ge hp hice.2
omit [DecidableEq ι] in
theorem z1669 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z28 v) (hv:W.z7 v w i U) {ell rb:ℕ}
  (hl:z288 A.toList (z17 U) (z36 w α) ell)
  (hP:2*A.card < (W.z5 v).card)
  (hh:(13/27:ℝ)≤ z10 W.live.toList v 0)
  (e:Id) (he:e∈W.live) (hice:IsIce v e)
  (hb:rb < (z4 v W.live.toList).idxOf e) :
  rb≤ ell∧(z4 v W.live.toList).idxOf e≤ max (ell+1) (2*A.card):=by
 let r:=(z4 v W.live.toList).idxOf e
 have hr:2*A.card < r:=lt_of_lt_of_le hP (W.z595 v e he hice)
 have hell:A.card≤ ell:=by simpa only [Finset.length_toList] using! hl.1
 have hbr:r-1≤ ell:=by
  by_contra hn
  have hlate:ell < r-1:=lt_of_not_ge hn
  have hp1:(4/27:ℝ)≤ z10 W.live.toList v (r-1):=by
   have hm:=W.z205 v hW.value_nonneg (show r-1≤ r by omega)
   have heq:=W.z60 v e he
   change z10 W.live.toList v r= v e at heq
   linarith [hice.1]
  have hmax:max ((r-1)+1) (2*A.card)= r:=by omega
  have hp2:(4/27:ℝ)≤ z10 W.live.toList v (max ((r-1)+1) (2*A.card)):=by
   rw [hmax]
   exact (W.z60 v e he).symm ▸ hice.1
  have helig:z36 w α i (z22 (z17 U) (z99 A.card (r-1))):=by
   change (7/9:ℝ)*α i≤ w.toValuation.val i (z27 U (z99 A.card (r-1)))
   rw [hα,mul_one,z316 w i U _ (z850 (by omega))]
   simp only [z99,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
   linarith [hv 0,hv (r-1),hv (max ((r-1)+1) (2*A.card))]
  apply hl.2.2 (r-1) hlate
  exact ⟨i,by simpa using! hi,by simpa only [Finset.length_toList] using! helig⟩
 constructor
 ·change rb < r at hb; omega
 ·change r≤_; exact (show r≤ ell+1 by omega).trans (le_max_left _ _)
omit [DecidableEq ι] in
theorem z1693 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U) (hP:2*A.card < (W.z5 v).card)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card))
  (a b c:Id) (ha:a∈W.live) (hra:(z4 v W.live.toList).idxOf a=0)
  (hb:IsIce v b) (hc:IsIce v c):v a+v b+v c < 1:=by
 classical
 have hmax:=W.z503 v w α i A U hi hα hv hP hf
 have haeq:=W.z60 v a ha
 rw [hra] at haeq
 linarith [hb.2,hc.2]
omit [DecidableEq ι] in
theorem z838 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card))
  (a q c:Id) (ha:a∈W.live) (hq:q∈W.live)
  (hra:(z4 v W.live.toList).idxOf a=0)
  (hrq:A.card≤(z4 v W.live.toList).idxOf q)
  (hc:IsIce v c):v a+v q+v c < 1:=by
 classical
 have hsum:=W.z403 v w α i A U hi hα hv hf
 have hqv:=(z37.z66 W).z271 v q hq A.card hrq
 change v q≤ z10 W.live.toList v A.card at hqv
 have haeq:=W.z60 v a ha
 rw [hra] at haeq
 linarith [hc.2]
end z1
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1666 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hY:Y∈W.z0) (hXY:X≠Y)
  (hS:S⊆W.solids X ∪ W.solids Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).z3 v Y=
   W.z3 v X+W.z3 v Y-∑ e∈S,v e:=by
 classical
 have hs:(W.solids X ∩ S) ∪ (W.solids Y ∩ S)= S:=by
  ext e
  simp only [Finset.mem_union,Finset.mem_inter]
  constructor
  ·rintro (h | h) <;> exact h.2
  ·intro he
   rcases Finset.mem_union.mp (hS he) with h | h
   ·exact Or.inl ⟨h,he⟩
   ·exact Or.inr ⟨h,he⟩
 have hdis:Disjoint (W.solids X ∩ S) (W.solids Y ∩ S):=
  (W.z35 hXY).mono Finset.inter_subset_left Finset.inter_subset_left
 have hi:=Finset.sum_union (f:=v) hdis
 rw [hs] at hi
 have hx:=Finset.sum_sdiff (f:=v) (Finset.inter_subset_left:W.solids X ∩ S⊆W.solids X)
 rw [Finset.sdiff_inter_self_left] at hx
 rw [W.z331 v X Y S hY hXY]
 unfold z3
 linarith
theorem z590 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hW:W.z6 v) (hclean:W.Clean v)
  (hX:X∈W.z0) (hY:Y∈W.z0) (hk:2≤ W.z0.card)
  (hS:S⊆W.solids X ∪ W.solids Y) (hvalue:(∑ e∈S,v e) < 1)
  (hpebs:W.z56 v) (hice:W.IceSolid v) (hwater:W.z48 v) :
  ∃ route γ,
   (∀ e∈W.solids X \ S,route e∈W.z0.erase X)∧
   (∀ c∈W.z0.erase X,0≤γ c)∧
   (∑ c∈W.z0.erase X,γ c)= W.fluid X∧
   let Q:=W.z11 v X S route γ
   Q.z6 v∧Q.Clean v∧Q.z56 v∧Q.IceSolid v∧Q.z48 v∧
   Q.live= W.live \ S∧Q.registry= W.registry∧Q.z0= W.z0.erase X∧
   Q.z0.card+1= W.z0.card∧
   (Q.z5 v).card=(W.z5 v).card-(S.filter (IsPebble v)).card∧
   (∀ c∈Q.z0,Q.deficits c=[])∧
   (∀ r,z10 Q.live.toList v r≤ z10 W.live.toList v r):=by
 classical
 have hmat:W.z49 S:=by
  intro e he
  rcases Finset.mem_union.mp (hS he) with heX | heY
  ·exact ⟨((W.z8 X e).mp heX).1,X,((W.z8 X e).mp heX).2⟩
  ·exact ⟨((W.z8 Y e).mp heY).1,Y,((W.z8 Y e).mp heY).2⟩
 have hlive:S⊆W.live:=by
  intro e he
  rcases Finset.mem_union.mp (hS he) with heX | heY
  ·exact ((W.z8 X e).mp heX).1
  ·exact ((W.z8 Y e).mp heY).1
 have hex:∃ route γ,
   (∀ e∈W.solids X \ S,route e∈W.z0.erase X)∧
   (∀ c∈W.z0.erase X,0≤γ c)∧
   (∑ c∈W.z0.erase X,γ c)= W.fluid X∧
   (W.z11 v X S route γ).z6 v∧
   (W.z11 v X S route γ).Clean v:=by
  by_cases hXY:X= Y
  ·subst Y
   have hSX:S⊆W.solids X:=by simpa using! hS
   obtain ⟨route,γ,hr,hγ,hs⟩:=W.z234 v X hW.1 hX hk
   refine ⟨route,γ,fun e _ => hr e,(fun c _ => hγ c),hs,
    W.z214 v X S route γ hW hX hSX (fun e _ => hr e) (fun c _ => hγ c) hs,?_⟩
   intro c hc
   exact (hclean c (Finset.mem_of_mem_erase hc)).trans
    (W.z280 v X S route γ c hW.1 hSX hc (hγ c))
  ·obtain ⟨hr,hγ,hs⟩:=W.z741 v X Y hW.1 hX hY hXY
   refine ⟨(fun _ => Y),z21 (W.fluid X) Y,
    fun e _ => hr e,(fun c _ => hγ c),hs,
    W.z189 v X Y S hW hX hY hXY hS,?_⟩
   intro c hc
   by_cases hcY:c= Y
   ·subst c
    rw [W.z1666 v X Y S hY hXY hS]
    linarith [hclean X hX,hclean Y hY]
   ·rw [(W.z223 v X Y c S hS hc hcY hW.2).1]
    exact hclean c (Finset.mem_of_mem_erase hc)
 obtain ⟨route,γ,hr,hγ,hs,hQ,hQc⟩:=hex
 let Q:=W.z11 v X S route γ
 have hR:Q.registry= W.registry:=W.z119 v X S route γ hmat
 refine ⟨route,γ,hr,hγ,hs,hQ,hQc,
  W.z88 Q (IsPebble v) Finset.sdiff_subset hR hpebs,
  W.z88 Q (IsIce v) Finset.sdiff_subset hR hice,?_,rfl,hR,rfl,
  W.z273 v X S route γ hX,
  W.z406 v X S route γ hlive,
  fun c hc => Q.z233 v hQ.2 hQc hc,?_⟩
 ·intro e he hv
  have heW:e∈W.live:=Finset.sdiff_subset he
  have her:e∈W.registry:=(W.z54 e).mpr ⟨heW,hwater e heW hv⟩
  rw [←hR] at her
  exact ((Q.z54 e).mp her).2
 ·intro r
  change z10 (W.live \ S).toList v r≤_
  rw [z89]
  exact z91 W.live.toList v (fun e => !decide (e∈S))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) r
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z594 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a b c:Id) (route:Id→ C) (γ:C→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hα:α i=1)
  (hk:1 < A.card) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z28 v) (hv:W.z7 v w i U)
  (hP:2*A.card < (W.z5 v).card)
  (hh:(13/27:ℝ)≤ z10 W.live.toList v 0)
  (ha:a∈W.live) (hb:b∈W.live) (hc:c∈W.live) (hice:IsIce v c)
  (hra:(z4 v W.live.toList).idxOf a=0)
  (hrb:0 < (z4 v W.live.toList).idxOf b)
  (hrbc:(z4 v W.live.toList).idxOf b < (z4 v W.live.toList).idxOf c) :
  (W.z11 v X {a,b,c} route γ).z7 v w i nextU:=by
 obtain ⟨hell,ht,_⟩:=step.selection.z143 hranks hk
 have hl:=step.selection.z299 hranks hk
 obtain ⟨hbdom,hcdom⟩:=W.z1669 v w α i A U hi hα hW hv hl hP hh c hc hice hrbc
 rw [←ht] at hcdom
 have ha':a∈z4 v W.live.toList:=by simpa using! ha
 have hb':b∈z4 v W.live.toList:=by simpa using! hb
 have hc':c∈z4 v W.live.toList:=by simpa using! hc
 have cert:=z309 (z17 U) (z4 v W.live.toList)
  a b c ell t (z145 U) (z38 v W.live.nodup_toList)
  ha' hb' hc' hra hrb hrbc (by omega) (by omega) hbdom hcdom
 apply W.z117 v X _ route γ step i ho hn hv
 simpa only [hranks,z27,List.mem_toFinset] using! cert
theorem z1692 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a b c:Id) (route:Id→ C) (γ:C→ ℝ)
  (ha:a∈W.live) (hb:b∈W.live) (hc:c∈W.live)
  (hap:IsPebble v a) (hbi:IsIce v b) (hci:IsIce v c) :
  ((W.z11 v X {a,b,c} route γ).z5 v).card=(W.z5 v).card-1:=by
 classical
 have hfilter:({a,b,c}:Finset Id).filter (IsPebble v)={a}:=by
  ext e
  simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  ·rintro ⟨(rfl | rfl | rfl),hp⟩
   ·rfl
   ·exact False.elim (not_lt_of_ge hp hbi.2)
   ·exact False.elim (not_lt_of_ge hp hci.2)
  ·rintro rfl; exact ⟨Or.inl rfl,hap⟩
 rw [W.z406 v X {a,b,c} route γ (by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> assumption),hfilter,Finset.card_singleton]
theorem z693 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (a q c:Id) (route:Id→ C) (γ:C→ ℝ)
  (ha:a∈W.live) (hq:q∈W.live) (hc:c∈W.live)
  (hap:IsPebble v a) (hqp:IsPebble v q) (hci:IsIce v c) (haq:a≠q) :
  ((W.z11 v X {a,q,c} route γ).z5 v).card=(W.z5 v).card-2:=by
 classical
 have hfilter:({a,q,c}:Finset Id).filter (IsPebble v)={a,q}:=by
  ext e
  simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  ·rintro ⟨(rfl | rfl | rfl),hp⟩
   ·exact Or.inl rfl
   ·exact Or.inr rfl
   ·exact False.elim (not_lt_of_ge hp hci.2)
  ·rintro (rfl | rfl)
   ·exact ⟨Or.inl rfl,hap⟩
   ·exact ⟨Or.inr (Or.inl rfl),hqp⟩
 rw [W.z406 v X {a,q,c} route γ (by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> assumption),hfilter]
 simp [haq]
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1654 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (htest:W.z154 v k=.twoIce) :
  (13/27:ℝ)≤ z10 W.live.toList v 0∧
   ∃ Y∈W.z0,2≤(W.ice v Y).card:=by
 classical
 unfold z154 at htest
 split_ifs at htest with hsmall htwo hice hsparse htwoLate hthree; try contradiction
 exact ⟨le_of_not_gt hsmall,htwo⟩
theorem z378 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hp:W.z56 v)
  (hP:0 < (W.z5 v).card) :
  ∃ a X,X∈W.z0∧a∈W.pebbles v X∧
   (z4 v W.live.toList).idxOf a=0:=by
 classical
 let ids:=z4 v W.live.toList
 have hlen:0 < ids.length:=by
  have hh:=Finset.card_le_card (Finset.filter_subset (IsPebble v) W.live)
  simp only [ids,z85,Finset.length_toList]
  change (W.z5 v).card≤ W.live.card at hh
  omega
 let a:=ids[0]'hlen
 have ha:a∈W.live:=by
  exact Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hlen))
 have hr:ids.idxOf a=0:=(z38 v W.live.nodup_toList).idxOf_getElem 0 hlen
 have hap:IsPebble v a:=(W.z64 v a ha).mpr (by change ids.idxOf a < _; omega)
 obtain ⟨X,hX⟩:=hp a ha hap
 exact ⟨a,X,hW.location_mem a ha X hX,
  (W.z16 v X a).mpr ⟨(W.z8 X a).mpr ⟨ha,hX⟩,hap⟩,hr⟩
theorem z1694 (W:z1 Id C) (v:Id→ ℝ)
  (Y:C) (hY:2≤(W.ice v Y).card) :
  ∃ b∈W.ice v Y,∃ c∈W.ice v Y,b≠c∧
   (z4 v W.live.toList).idxOf b < (z4 v W.live.toList).idxOf c∧
   (∀ e∈W.ice v Y,(z4 v W.live.toList).idxOf b≤
    (z4 v W.live.toList).idxOf e)∧
   (∀ e∈W.ice v Y,e≠b→ (z4 v W.live.toList).idxOf c≤
    (z4 v W.live.toList).idxOf e)∧
   (∀ e∈W.ice v Y,v e≤ v b)∧
   (∀ e∈W.ice v Y,e≠b→ v e≤ v c):=by
 classical
 let ids:=z4 v W.live.toList
 let E:=W.ice v Y
 change 2≤ E.card at hY
 have hlive:∀ e∈E,e∈W.live:=fun e he =>
  ((W.z8 Y e).mp (Finset.mem_filter.mp he).1).1
 have hmem:∀ e∈E,e∈ids:=fun e he => by simpa only [ids,z47,Finset.mem_toList] using! hlive e he
 obtain ⟨b,hb,hminb⟩:=Finset.exists_min_image E ids.idxOf (Finset.card_pos.mp (by omega))
 have hEb:0 < (E.erase b).card:=by rw [Finset.card_erase_of_mem hb]; omega
 obtain ⟨c,hc,hminc⟩:=Finset.exists_min_image (E.erase b) ids.idxOf (Finset.card_pos.mp hEb)
 have hcE:=Finset.mem_of_mem_erase hc
 have hcb:=(Finset.mem_erase.mp hc).1
 have hbc:ids.idxOf b < ids.idxOf c:=by
  have hh:=hminb c hcE
  have hne:ids.idxOf b≠ids.idxOf c:=fun he => hcb (((List.idxOf_inj (hmem b hb)).mp he).symm)
  omega
 have hvle:∀ d∈E,∀ e∈E,ids.idxOf d≤ ids.idxOf e→ v e≤ v d:=by
  intro d hd e he hr
  have hh:=(z37.z66 W).z271 v e (hlive e he) (ids.idxOf d) hr
  change v e≤ z10 W.live.toList v (ids.idxOf d) at hh
  exact hh.trans_eq (W.z60 v d (hlive d hd))
 exact ⟨b,hb,c,hcE,hcb.symm,hbc,hminb,
  fun e he hne => hminc e (Finset.mem_erase.mpr ⟨hne,he⟩),
  fun e he => hvle b hb e he (hminb e he),
  fun e he hne => hvle c hcE e he (hminc e (Finset.mem_erase.mpr ⟨hne,he⟩))⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
theorem z589 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hW:W.z6 v) (hp:W.z56 v) (hi:W.IceSolid v)
  (ht:W.z48 v) (hclean:W.Clean v)
  (hc:W.z0.card= k) (hP:2*k < (W.z5 v).card)
  (hmax:z10 W.live.toList v 0 < (5/9:ℝ))
  (hv:W.z7 v w i U) :
  ∃ R:z1 Id C,
   R.z6 v∧R.z7 v w i U∧R.Clean v∧
   R.z0.card= k∧R.live= W.live∧R.z0= W.z0∧
   (∀ c∈R.z0,R.deficits c=[])∧
   ((R= W∧R.z108 v k)∨
    (¬ (W.liveIce v).Nonempty∧
    z170 v (W.z76 v) R ((W.z76 v).shortage v)∧
    R.registry= W.registry ∪ W.live.filter (fun e => ¬ IsPebble v e)∧
    R.z132 v k)):=by
 classical
 by_cases hice:(W.liveIce v).Nonempty
 ·exact ⟨W,hW,hv,hclean,hc,rfl,rfl,
   fun c hcc => W.z233 v hW.2 hclean hcc,
   Or.inl ⟨rfl,⟨hp,hi,ht,hclean,hP,hmax,hice⟩⟩⟩
 ·obtain ⟨R,htrace,hR,hRc,_,hl,hct,hreg,hnil,hmode⟩:=
   W.z1661 v k hW hp hclean hc hP.le hmax hice
  have hvalid:R.z7 v w i U:=by intro r; rw [hl]; exact hv r
  have hpend:R.z132 v k:=by
   rcases hmode with hh | hh
   ·exact hh
   ·have he:(R.z5 v).card=(W.z5 v).card:=by unfold z5; rw [hl]
    have hhP:=hh.pebbles_eq
    omega
  exact ⟨R,hR,hvalid,hRc,hct ▸ hc,hl,hct,hnil,Or.inr ⟨hice,htrace,hreg,hpend⟩⟩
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
theorem z93.z1110
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {a:ι} {ranks:List ℕ}
  (hs:z93 w α A U (.allocate a ranks)) :
  (∃ rule:z31,rule≠.r3∧ranks=z12 A.card rule)∨
  (∃ j,ranks=z23 j∧
   z41 A.toList (z17 U) (z36 w α) (z23 A.card))∨
  (∃ ell t,ranks=[0,ell,t]∧
   ¬z41 A.toList (z17 U) (z36 w α) (z23 A.card))∨
  z124 w α A U:=by
 cases (z174 w α A U _).mp hs with
 | pairReduction rule a hp allowed _ _ _ _ =>
  left
  refine ⟨rule,?_,by simp only [Finset.length_toList]⟩
  rcases allowed with rfl|rfl|rfl <;> decide
 | pairOrdinary j a hp _ _ _ _ =>
  exact Or.inr (Or.inl ⟨j,rfl,by simpa only [Finset.length_toList] using! hp⟩)
 | tripleReduction a hp ht _ _ =>
  exact Or.inl ⟨.r2,by decide,by simp only [Finset.length_toList]⟩
 | tripleOrdinary j a hp ht hr _ _ _ =>
  exact Or.inr (Or.inr (Or.inl ⟨j,max (j+1) (2*A.card),
   by simp only [z99,Finset.length_toList],by simpa only [Finset.length_toList] using! hp⟩))
 | bagReduction a hp ht _ _ =>
  exact Or.inr (Or.inr (Or.inr ⟨by simpa only [Finset.length_toList] using! hp,
   by simpa only [Finset.length_toList] using! ht⟩))
 | bagOrdinary t a hp ht _ _ _ _ =>
  exact Or.inr (Or.inr (Or.inr ⟨by simpa only [Finset.length_toList] using! hp,
   by simpa only [Finset.length_toList] using! ht⟩))
end MM
end
section
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
noncomputable def z156 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (e:Id):ℝ:=if e∈W.solids Z then 0 else v e
private theorem z1118 (S:Finset Id) (v:Id→ ℝ) (M:ℝ)
  (hc:S.card≤1) (hM:0≤ M) (hv:∀ e∈S,v e≤ M):(∑ e∈S,v e)≤ M:=by
 by_cases h:S=∅
 ·simpa [h] using! hM
 ·obtain ⟨e,he⟩:=Finset.nonempty_iff_ne_empty.mpr h
  have heq:S={e}:=Finset.eq_singleton_iff_unique_mem.mpr
   ⟨he,fun f hf => Finset.card_le_one.mp hc f hf e he⟩
  rw [heq,Finset.sum_singleton]
  exact hv e he
theorem z1670 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z28 v) (hv:W.z7 v w i U)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card))
  (hwater:W.z48 v) (Z:C) (hclean:1≤ W.z3 v Z)
  (q a:Id) (hq:q∈W.live) (ha:IsIce v a) (hqp:IsPebble v q)
  (hqr:A.card≤(z4 v W.live.toList).idxOf q)
  (hice:W.ice v Z⊆{a})
  (hbranch:W.z2 v Z < 2∨(W.z2 v Z=2∧q∈W.solids Z)) :
  W.z156 v Z q+W.z156 v Z a < W.fluid Z:=by
 classical
 let M:=z10 W.live.toList v 0
 have hM:0≤ M:=W.z685 v hW.value_nonneg 0
 have hqnon:0≤ v q:=hW.value_nonneg q hq
 have hb:∀ e∈W.pebbles v Z,v e≤ M:=by
  intro e he
  exact W.z110 v ((W.z8 Z e).mp ((W.z16 v Z e).mp he).1).1
 have hcost:W.z156 v Z q≤ v q:=by
  unfold z156
  split_ifs <;> first | assumption | exact le_rfl
 have hp:(∑ e∈W.pebbles v Z,v e)+W.z156 v Z q≤ M+v q:=by
  rcases hbranch with hs | ⟨hp,hqs⟩
  ·have hh:=z1118 (W.pebbles v Z) v M (by change (W.pebbles v Z).card < 2 at hs; omega) hM hb
   linarith
  ·have hqm:q∈W.pebbles v Z:=(W.z16 v Z q).mpr ⟨hqs,hqp⟩
   have herase:((W.pebbles v Z).erase q).card≤1:=by
    have hh:=Finset.card_erase_add_one hqm
    change (W.pebbles v Z).card=2 at hp
    omega
   have hh:=z1118 ((W.pebbles v Z).erase q) v M herase hM
    (fun e he => hb e (Finset.mem_of_mem_erase he))
   have heq:=Finset.sum_erase_add (s:=W.pebbles v Z) v hqm
   rw [z156,if_pos hqs]
   linarith
 have hiceval:(∑ e∈W.ice v Z,v e)+W.z156 v Z a= v a:=by
  by_cases has:a∈W.solids Z
  ·have him:a∈W.ice v Z:=Finset.mem_filter.mpr ⟨has,ha⟩
   have heq:W.ice v Z={a}:=Finset.Subset.antisymm hice (Finset.singleton_subset_iff.mpr him)
   simp [heq,z156,has]
  ·have heq:W.ice v Z=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hea:e= a:=Finset.mem_singleton.mp (hice he)
    subst e
    exact has (Finset.mem_filter.mp he).1
   simp [heq,z156,has]
 have hdis:Disjoint (W.pebbles v Z) (W.ice v Z):=by
  apply Finset.disjoint_left.mpr
  intro e hp hi
  exact not_lt_of_ge ((W.z16 v Z e).mp hp).2 (Finset.mem_filter.mp hi).2.2
 have hsolid:=W.z269 v hwater Z
 have hval:W.z3 v Z= W.fluid Z+
   (∑ e∈W.pebbles v Z,v e)+(∑ e∈W.ice v Z,v e):=by
  rw [z3,hsolid,Finset.sum_union hdis]
  ring
 have hpair:=W.z403 v w α i A U hi hα hv hf
 have hqval:=(z37.z66 W).z271 v q hq A.card hqr
 change v q≤ z10 W.live.toList v A.card at hqval
 change M+z10 W.live.toList v A.card < (7/9:ℝ) at hpair
 linarith [ha.2]
noncomputable def z120 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (e:Id):z1 Id C:=
 if e∈W.solids Z then W else
  W.exchange v Z ((W.location e).getD Z) ∅ {e} (v e)
omit [LinearOrder Id] [DecidableEq C] in
theorem z592 (W Q:z1 Id C) (v:Id→ ℝ)
  (hl:Q.live= W.live) (hr:Q.registry= W.registry)
  (hp:W.z56 v) (hi:W.IceSolid v) (hw:W.z48 v) :
  Q.z56 v∧Q.IceSolid v∧Q.z48 v:=by
 refine ⟨W.z88 Q (IsPebble v) (hl ▸ Finset.Subset.rfl) hr hp,
  W.z88 Q (IsIce v) (hl ▸ Finset.Subset.rfl) hr hi,?_⟩
 intro e he hv
 have heW:e∈W.live:=hl ▸ he
 have her:e∈W.registry:=(W.z54 e).mpr ⟨heW,hw e heW hv⟩
 rw [←hr] at her
 exact ((Q.z54 e).mp her).2
theorem z687 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (e:Id) (hW:W.z6 v) (hZ:Z∈W.z0)
  (he:e∈W.live) (hsolid:∃Y,W.location e= some Y)
  (hfund:W.z156 v Z e≤ W.fluid Z) :
  let Q:=W.z120 v Z e
  Q.z6 v∧Q.live= W.live∧Q.z0= W.z0∧Q.registry= W.registry∧
   (∀ c,Q.z3 v c= W.z3 v c)∧
   (∀ c∈W.z0,Q.deficits c= W.deficits c)∧
   Q.solids Z= insert e (W.solids Z)∧Q.fluid Z= W.fluid Z-W.z156 v Z e∧
   (∀ f,f≠e→ Q.location f= W.location f):=by
 classical
 dsimp only
 by_cases heZ:e∈W.solids Z
 ·simpa [z120,z156,heZ] using! hW
 ·obtain ⟨Y,hYloc⟩:=hsolid
  have hY:Y∈W.z0:=hW.1.location_mem e he Y hYloc
  have heY:e∈W.solids Y:=(W.z8 Y e).mpr ⟨he,hYloc⟩
  have hZY:Z≠Y:=by intro hh; subst Y; exact heZ heY
  have hpay:v e≤ W.fluid Z:=by simpa [z156,heZ] using! hfund
  have he0:0≤ v e:=hW.1.value_nonneg e he
  have hSX:(∅:Finset Id)⊆W.solids Z:=Finset.empty_subset _
  have hSY:({e}:Finset Id)⊆W.solids Y:=Finset.singleton_subset_iff.mpr heY
  simp only [z120,if_neg heZ,hYloc,Option.getD_some]
  have hvals:∀ c,(W.exchange v Z Y ∅ {e} (v e)).z3 v c= W.z3 v c:=by
   intro c
   by_cases hcZ:c= Z
   ·subst c
    rw [z254,W.z327 v Z Y ∅ {e} (v e) hZY hSX hSY]
    simp
   ·by_cases hcY:c= Y
    ·subst c
     rw [z254,W.z262 v Z Y ∅ {e} (v e) hZY hSX hSY]
     simp
    ·exact W.z255 v Z Y ∅ {e} (v e) c hcZ hcY hSX hSY
  refine ⟨W.z239 v Z Y ∅ {e} (v e) hW hZ hY hZY hSX hSY hpay
   (by linarith [hW.1.z43 Y hY]),rfl,rfl,
   W.z215 v Z Y ∅ {e} (v e) hSX hSY,hvals,
   fun c hc => W.z439 v Z Y ∅ {e} (v e) c hc hW.2 (hvals c),?_,?_,?_⟩
  ·rw [z111,W.z203 Z Y ∅ {e} (v e) hZY hSX hSY]
   simp [Finset.union_comm]
  ·rw [z163,W.z184 Z Y ∅ {e} (v e) hZY]
   simp [z156,heZ]
  ·intro f hfe
   exact W.z235 Z Y ∅ {e} (v e) (by simp) (by simpa using! hfe)
noncomputable def z587 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (q a:Id):z1 Id C:=
 (W.z120 v Z q).z120 v Z a
theorem z1649 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (q a:Id) (hW:W.z6 v) (hZ:Z∈W.z0)
  (hq:q∈W.live) (ha:a∈W.live)
  (hqsolid:∃Y,W.location q= some Y) (hasolid:∃Y,W.location a= some Y)
  (hqa:q≠a)
  (hfund:W.z156 v Z q+W.z156 v Z a≤ W.fluid Z) :
  let Q:=W.z587 v Z q a
  Q.z6 v∧Q.live= W.live∧Q.z0= W.z0∧Q.registry= W.registry∧
   (∀ c,Q.z3 v c= W.z3 v c)∧
   (∀ c∈W.z0,Q.deficits c= W.deficits c)∧
   Q.solids Z= insert a (insert q (W.solids Z))∧
   Q.fluid Z= W.fluid Z-W.z156 v Z q-W.z156 v Z a∧
   (∀ f,f≠q→ f≠a→ Q.location f= W.location f):=by
 classical
 have hcost:∀e∈W.live,0≤ W.z156 v Z e:=by
  intro e he
  unfold z156
  split_ifs <;> first | exact le_rfl | exact hW.1.value_nonneg e he
 obtain ⟨hP,hPl,hPc,hPr,hPv,hPd,hPs,hPf,hPo⟩:=W.z687 v Z q hW hZ hq hqsolid
  (by linarith [hcost a ha])
 let P:=W.z120 v Z q
 have hacost:P.z156 v Z a= W.z156 v Z a:=by
  unfold z156
  rw [hPs]
  simp [Ne.symm hqa]
 have haP:a∈P.live:=hPl ▸ ha
 have hasP:∃Y,P.location a= some Y:=by
  obtain ⟨Y,hY⟩:=hasolid
  exact ⟨Y,(hPo a (Ne.symm hqa)).trans hY⟩
 obtain ⟨hQ,hQl,hQc,hQr,hQv,hQd,hQs,hQf,hQo⟩:=P.z687 v Z a hP (hPc ▸ hZ) haP hasP
  (by rw [hacost,hPf]; linarith)
 refine ⟨hQ,hQl.trans hPl,hQc.trans hPc,hQr.trans hPr,
  fun c => (hQv c).trans (hPv c),
  fun c hc => (hQd c (hPc ▸ hc)).trans (hPd c hc),?_,?_,?_⟩
 ·change (P.z120 v Z a).solids Z=_
  rw [hQs,hPs]
 ·change (P.z120 v Z a).fluid Z=_
  rw [hQf,hPf,hacost]
 ·intro f hfq hfa
  exact (hQo f hfa).trans (hPo f hfq)
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] {m:ℕ}
def z326:z40→ z40
 | .deficitOrigin => .equalityDeficit
 | .cleanOrigin γ => .equalityCleanOrigin γ
 | .z59 => .equalityClean
 | mode => mode
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z108.z1726 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hC:W.z108 v A.card)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z154 v A.card=.twoIce) :
  ∃ (a:Id) (X Y:C) (b c:Id) (route:Id→ C) (δ:C→ ℝ) (R:z1 Id C),
   X∈W.z0∧Y∈W.z0∧a∈W.pebbles v X∧
   (z4 v W.live.toList).idxOf a=0∧
   b∈W.ice v Y∧c∈W.ice v Y∧b≠c∧
   (∀ e∈W.ice v Y,(z4 v W.live.toList).idxOf b≤(z4 v W.live.toList).idxOf e)∧
   (∀ e∈W.ice v Y,e≠b→ (z4 v W.live.toList).idxOf c≤(z4 v W.live.toList).idxOf e)∧
   (∀ e∈W.ice v Y,v e≤ v b)∧(∀ e∈W.ice v Y,e≠b→ v e≤ v c)∧
   (∀ e∈W.solids X \ {a,b,c},route e∈W.z0.erase X)∧
   (∀ Z∈W.z0.erase X,0≤δ Z)∧
   (∑ Z∈W.z0.erase X,δ Z)= W.fluid X∧
   let Q:=W.z11 v X {a,b,c} route δ
   Q.z6 v∧Q.Clean v∧Q.z7 v w i nextU∧
   Q.live= W.live \ {a,b,c}∧Q.registry= W.registry∧
   Q.z0= W.z0.erase X∧Q.z0.card= nextA.card∧
   (Q.z5 v).card+1=(W.z5 v).card∧
   R.z6 v∧R.z7 v w i nextU∧R.Clean v∧
   R.z0.card= nextA.card∧R.live= Q.live∧R.z0= Q.z0∧
   (∀ Z∈R.z0,R.deficits Z=[])∧
   ((R= Q∧R.z108 v nextA.card)∨
    (¬ (Q.liveIce v).Nonempty∧
    z170 v (Q.z76 v) R ((Q.z76 v).shortage v)∧
    R.registry= Q.registry ∪ Q.live.filter (fun e => ¬ IsPebble v e)∧
    R.z132 v nextA.card)):=by
 classical
 have hnext:i∈nextA:=by rw [step.next_active]; exact Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩
 have hnp:=Finset.card_pos.mpr ⟨i,hnext⟩
 have hdrop:=step.z46
 have hk:1 < A.card:=by omega
 have hP:=hC.pebbles_gt
 obtain ⟨hhigh,Y,hY,hYtwo⟩:=W.z1654 v A.card htest
 obtain ⟨a,X,hX,ha,hra⟩:=W.z378 v hW.1 hC.z33 (by omega)
 obtain ⟨b,hb,c,hc,hbc,hbrc,hminb,hminc,hmaxb,hmaxc⟩:=W.z1694 v Y hYtwo
 obtain ⟨has,hap⟩:=(W.z16 v X a).mp ha
 obtain ⟨hbs,hbi⟩:=Finset.mem_filter.mp hb
 obtain ⟨hcs,hci⟩:=Finset.mem_filter.mp hc
 have haL:=((W.z8 X a).mp has).1
 have hbL:=((W.z8 Y b).mp hbs).1
 have hcL:=((W.z8 Y c).mp hcs).1
 have hab:a≠b:=by intro he; subst b; exact not_lt_of_ge hap hbi.2
 have hac:a≠c:=by intro he; subst c; exact not_lt_of_ge hap hci.2
 have hbr:0 < (z4 v W.live.toList).idxOf b:=by
  have hh:=W.z595 v b hbL hbi
  omega
 have hpair:=step.selection.z343 hranks hk
 have hvalue:(∑e∈({a,b,c}:Finset Id),v e) < 1:=by
  have hh:=W.z1693 v w α i A U hi hα hv hP hpair a b c haL hra hbi hci
  simpa [hab,hac,hbc,add_assoc] using! hh
 have hS:({a,b,c}:Finset Id)⊆W.solids X ∪ W.solids Y:=by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  ·exact Finset.mem_union_left _ has
  ·exact Finset.mem_union_right _ hbs
  ·exact Finset.mem_union_right _ hcs
 obtain ⟨route,δ,hr,hδ,hsum,hQ,hQc,hQp,hQi,hQt,hQl,hQr,hQct,hQcard,_,_,hQmax⟩:=
  W.z590 v X Y {a,b,c} hW hC.clean hX hY (by omega) hS hvalue
   hC.z33 hC.ice_solid hC.true_water
 let Q:=W.z11 v X {a,b,c} route δ
 have hvalid:Q.z7 v w i nextU:=W.z594 v X a b c route δ
  step hranks i hi hα hk ho hn hW.1 hv hP hhigh haL hbL hcL hci hra hbr hbrc
 have hPeq:(Q.z5 v).card+1=(W.z5 v).card:=by
  have hh:=W.z1692 v X a b c route δ haL hbL hcL hap hbi hci
  change (Q.z5 v).card=_ at hh
  omega
 have hct:Q.z0.card= nextA.card:=by change Q.z0.card+1=_ at hQcard; omega
 have hPnext:2*nextA.card < (Q.z5 v).card:=by omega
 have hmax:z10 Q.live.toList v 0 < (5/9:ℝ):=(hQmax 0).trans_lt hC.largest_lt
 obtain ⟨R,hR,hRv,hRc,hRcard,hRl,hRct,hRnil,hmode⟩:=
  Q.z589 v nextA.card w i nextU hQ hQp hQi hQt hQc hct hPnext hmax hvalid
 exact ⟨a,X,Y,b,c,route,δ,R,hX,hY,ha,hra,hb,hc,hbc,hminb,hminc,hmaxb,hmaxc,hr,hδ,hsum,
  hQ,hQc,hvalid,hQl,hQr,hQct,hct,hPeq,hR,hRv,hRc,hRcard,hRl,hRct,hRnil,hmode⟩
theorem z15.z1139 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hC:W.z15 v A.card .cleanIce)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z154 v A.card=.twoIce) :
  step.chosen= i∨∃ (R:z1 Id C) (mode:z40),
   (mode=.cleanIce∨mode=.pending)∧
   R.z6 v∧R.z7 v w i nextU∧R.z0.card= nextA.card∧
   R.z15 v nextA.card mode∧R.live⊆W.live∧
   (R.z5 v).card+1=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨a,X,Y,b,c,route,δ,R,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hQ,hQc,hQv,hQl,_,_,_,hP,
  hR,hRv,_,hRc,hRl,_,_,hmode⟩:=hC.z1726 W v step hranks i hi he hα ho hn hW hcard hv htest
 have hl:R.live⊆W.live:=by rw [hRl,hQl]; exact Finset.sdiff_subset
 have hPR:(R.z5 v).card+1=(W.z5 v).card:=by
  unfold z5; rw [hRl]; exact hP
 refine Or.inr ?_
 rcases hmode with ⟨_,hh⟩ | ⟨_,_,_,hh⟩
 ·exact ⟨R,.cleanIce,Or.inl rfl,hR,hRv,hRc,hh,hl,hPR⟩
 ·exact ⟨R,.pending,Or.inr rfl,hR,hRv,hRc,hh,hl,hPR⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1651 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (htest:W.z154 v k=.iceLate) :
  (13/27:ℝ)≤ z10 W.live.toList v 0∧
   (∀ Y∈W.z0,(W.ice v Y).card≤1)∧
   ∃ Y∈W.z0,(W.ice v Y).Nonempty∧
    ∃ q∈W.pebbles v Y,k≤(z4 v W.live.toList).idxOf q:=by
 classical
 unfold z154 at htest
 split_ifs at htest with hsmall htwo hice hsparse htwoLate hthree; try contradiction
 refine ⟨le_of_not_gt hsmall,?_,hice⟩
 intro Y hY
 by_contra hh
 exact htwo ⟨Y,hY,by omega⟩
theorem z1668 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (htest:W.z154 v k=.iceLate) :
  (13/27:ℝ)≤ z10 W.live.toList v 0∧
   ∃ (Y:C) (a q:Id),Y∈W.z0∧W.ice v Y={a}∧
    q∈W.pebbles v Y∧k≤(z4 v W.live.toList).idxOf q∧
    (∀ e∈W.pebbles v Y,k≤(z4 v W.live.toList).idxOf e→
     (z4 v W.live.toList).idxOf e≤(z4 v W.live.toList).idxOf q)∧
    (∀ e∈W.pebbles v Y,k≤(z4 v W.live.toList).idxOf e→ v q≤ v e):=by
 classical
 obtain ⟨hhigh,hunique,Y,hY,⟨a,ha⟩,q₀,hq₀,hr₀⟩:=W.z1651 v k htest
 have hice:W.ice v Y={a}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,by
  intro e he
  by_contra hne
  have hsub:({a,e}:Finset Id)⊆W.ice v Y:=by
   intro d hd
   rcases Finset.mem_insert.mp hd with rfl | hd
   ·exact ha
   ·exact (Finset.mem_singleton.mp hd) ▸ he
  have hh:=Finset.card_le_card hsub
  have huu:=hunique Y hY
  rw [Finset.card_pair (Ne.symm hne)] at hh
  omega⟩
 let ids:=z4 v W.live.toList
 let E:=(W.pebbles v Y).filter (fun e => k≤ ids.idxOf e)
 have hE:E.Nonempty:=⟨q₀,Finset.mem_filter.mpr ⟨hq₀,hr₀⟩⟩
 obtain ⟨q,hq,hmax⟩:=Finset.exists_max_image E ids.idxOf hE
 obtain ⟨hqp,hqr⟩:=Finset.mem_filter.mp hq
 have hqL:=((W.z8 Y q).mp ((W.z16 v Y q).mp hqp).1).1
 refine ⟨hhigh,Y,a,q,hY,hice,hqp,hqr,?_,?_⟩
 ·intro e he hr
  exact hmax e (Finset.mem_filter.mpr ⟨he,hr⟩)
 ·intro e he hr
  have heL:=((W.z8 Y e).mp ((W.z16 v Y e).mp he).1).1
  have hh:=(z37.z66 W).z271 v q hqL (ids.idxOf e)
   (hmax e (Finset.mem_filter.mpr ⟨he,hr⟩))
  change v q≤ z10 W.live.toList v (ids.idxOf e) at hh
  exact hh.trans_eq (W.z60 v e heL)
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z108.z1389 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hC:W.z108 v A.card)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z154 v A.card=.iceLate) :
  ∃ (a:Id) (X Y:C) (q b:Id) (route:Id→ C) (δ:C→ ℝ) (R:z1 Id C),
   X∈W.z0∧Y∈W.z0∧a∈W.pebbles v X∧
   (z4 v W.live.toList).idxOf a=0∧W.ice v Y={b}∧
   q∈W.pebbles v Y∧A.card≤(z4 v W.live.toList).idxOf q∧
   (∀ e∈W.pebbles v Y,A.card≤(z4 v W.live.toList).idxOf e→
    (z4 v W.live.toList).idxOf e≤(z4 v W.live.toList).idxOf q)∧
   (∀ e∈W.pebbles v Y,A.card≤(z4 v W.live.toList).idxOf e→ v q≤ v e)∧
   (∀ e∈W.solids X \ {a,q,b},route e∈W.z0.erase X)∧
   (∀ Z∈W.z0.erase X,0≤δ Z)∧
   (∑ Z∈W.z0.erase X,δ Z)= W.fluid X∧
   let Q:=W.z11 v X {a,q,b} route δ
   Q.z6 v∧Q.Clean v∧Q.z7 v w i nextU∧
   Q.live= W.live \ {a,q,b}∧Q.registry= W.registry∧
   Q.z0= W.z0.erase X∧Q.z0.card= nextA.card∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   R.z6 v∧R.z7 v w i nextU∧R.Clean v∧
   R.z0.card= nextA.card∧R.live= Q.live∧R.z0= Q.z0∧
   (∀ Z∈R.z0,R.deficits Z=[])∧
   ((R= Q∧R.z108 v nextA.card)∨
    (¬ (Q.liveIce v).Nonempty∧
    z170 v (Q.z76 v) R ((Q.z76 v).shortage v)∧
    R.registry= Q.registry ∪ Q.live.filter (fun e => ¬ IsPebble v e)∧
    R.z132 v nextA.card)):=by
 classical
 have hnext:i∈nextA:=by rw [step.next_active]; exact Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩
 have hnp:=Finset.card_pos.mpr ⟨i,hnext⟩
 have hdrop:=step.z46
 have hk:1 < A.card:=by omega
 have hP:=hC.pebbles_gt
 obtain ⟨hhigh,Y,b,q,hY,hice,hq,hqr,hmaxq,hleast⟩:=W.z1668 v A.card htest
 obtain ⟨a,X,hX,ha,hra⟩:=W.z378 v hW.1 hC.z33 (by omega)
 obtain ⟨has,hap⟩:=(W.z16 v X a).mp ha
 obtain ⟨hqs,hqp⟩:=(W.z16 v Y q).mp hq
 have hb:b∈W.ice v Y:=by rw [hice]; simp
 obtain ⟨hbs,hbi⟩:=Finset.mem_filter.mp hb
 have haL:=((W.z8 X a).mp has).1
 have hqL:=((W.z8 Y q).mp hqs).1
 have hbL:=((W.z8 Y b).mp hbs).1
 have haq:a≠q:=by intro he; subst q; omega
 have hab:a≠b:=by intro he; subst b; exact not_lt_of_ge hap hbi.2
 have hqb:q≠b:=by intro he; subst b; exact not_lt_of_ge hqp hbi.2
 have hqbr:(z4 v W.live.toList).idxOf q < (z4 v W.live.toList).idxOf b:=
  ((W.z64 v q hqL).mp hqp).trans_le (W.z595 v b hbL hbi)
 have hpair:=step.selection.z343 hranks hk
 have hvalue:(∑e∈({a,q,b}:Finset Id),v e) < 1:=by
  have hh:=W.z838 v w α i A U hi hα hv hpair a q b haL hqL hra hqr hbi
  simpa [haq,hab,hqb,add_assoc] using! hh
 have hS:({a,q,b}:Finset Id)⊆W.solids X ∪ W.solids Y:=by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  ·exact Finset.mem_union_left _ has
  ·exact Finset.mem_union_right _ hqs
  ·exact Finset.mem_union_right _ hbs
 obtain ⟨route,δ,hr,hδ,hsum,hQ,hQc,hQp,hQi,hQt,hQl,hQr,hQct,hQcard,_,_,hQmax⟩:=
  W.z590 v X Y {a,q,b} hW hC.clean hX hY (by omega) hS hvalue
   hC.z33 hC.ice_solid hC.true_water
 let Q:=W.z11 v X {a,q,b} route δ
 have hvalid:Q.z7 v w i nextU:=W.z594 v X a q b route δ
  step hranks i hi hα hk ho hn hW.1 hv hP hhigh haL hqL hbL hbi hra (by omega) hqbr
 have hPeq:(Q.z5 v).card+2=(W.z5 v).card:=by
  have hh:=W.z693 v X a q b route δ haL hqL hbL hap hqp hbi haq
  change (Q.z5 v).card=_ at hh
  omega
 have hct:Q.z0.card= nextA.card:=by change Q.z0.card+1=_ at hQcard; omega
 have hPnext:2*nextA.card < (Q.z5 v).card:=by omega
 have hmax:z10 Q.live.toList v 0 < (5/9:ℝ):=(hQmax 0).trans_lt hC.largest_lt
 obtain ⟨R,hR,hRv,hRc,hRcard,hRl,hRct,hRnil,hmode⟩:=
  Q.z589 v nextA.card w i nextU hQ hQp hQi hQt hQc hct hPnext hmax hvalid
 exact ⟨a,X,Y,q,b,route,δ,R,hX,hY,ha,hra,hice,hq,hqr,hmaxq,hleast,hr,hδ,hsum,
  hQ,hQc,hvalid,hQl,hQr,hQct,hct,hPeq,hR,hRv,hRc,hRcard,hRl,hRct,hRnil,hmode⟩
theorem z15.z963 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hC:W.z15 v A.card .cleanIce)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z154 v A.card=.iceLate) :
  step.chosen= i∨∃ (R:z1 Id C) (mode:z40),
   (mode=.cleanIce∨mode=.pending)∧
   R.z6 v∧R.z7 v w i nextU∧R.z0.card= nextA.card∧
   R.z15 v nextA.card mode∧R.live⊆W.live∧
   (R.z5 v).card+2=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨a,X,Y,q,b,route,δ,R,_,_,_,_,_,_,_,_,_,_,_,_,hQ,hQc,hQv,hQl,_,_,_,hP,
  hR,hRv,_,hRc,hRl,_,_,hmode⟩:=hC.z1389 W v step hranks i hi he hα ho hn hW hcard hv htest
 have hl:R.live⊆W.live:=by rw [hRl,hQl]; exact Finset.sdiff_subset
 have hPR:(R.z5 v).card+2=(W.z5 v).card:=by
  unfold z5; rw [hRl]; exact hP
 refine Or.inr ?_
 rcases hmode with ⟨_,hh⟩ | ⟨_,_,_,hh⟩
 ·exact ⟨R,.cleanIce,Or.inl rfl,hR,hRv,hRc,hh,hl,hPR⟩
 ·exact ⟨R,.pending,Or.inr rfl,hR,hRv,hRc,hh,hl,hPR⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1652 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (htest:W.z154 v k=.sparse∨W.z154 v k=.twoLate) :
  (13/27:ℝ)≤ z10 W.live.toList v 0∧
   (∀ Y∈W.z0,(W.ice v Y).card≤1)∧
   ∃ Z∈W.z0,W.z2 v Z < 2∨
    (W.z2 v Z=2∧∃ q∈W.pebbles v Z,k≤(z4 v W.live.toList).idxOf q):=by
 classical
 have hcases:∀ T,W.z154 v k= T→ (T=.sparse∨T=.twoLate)→
   (13/27:ℝ)≤ z10 W.live.toList v 0∧
   (∀ Y∈W.z0,(W.ice v Y).card≤1)∧
   ∃ Z∈W.z0,W.z2 v Z < 2∨
    (W.z2 v Z=2∧∃ q∈W.pebbles v Z,k≤(z4 v W.live.toList).idxOf q):=by
  intro T he hT
  unfold z154 at he
  split_ifs at he with hsmall htwo hice hsparse htwoLate hthree
  all_goals subst T
  all_goals try simp at hT
  ·refine ⟨le_of_not_gt hsmall,?_,?_⟩
   ·intro Y hY; by_contra hh; exact htwo ⟨Y,hY,by omega⟩
   ·obtain ⟨Z,hZ,hp⟩:=hsparse; exact ⟨Z,hZ,Or.inl hp⟩
  ·refine ⟨le_of_not_gt hsmall,?_,?_⟩
   ·intro Y hY; by_contra hh; exact htwo ⟨Y,hY,by omega⟩
   ·obtain ⟨Z,hZ,hp,q,hq,hr⟩:=htwoLate; exact ⟨Z,hZ,Or.inr ⟨hp,q,hq,hr⟩⟩
 rcases htest with hh | hh
 ·exact hcases .sparse hh (Or.inl rfl)
 ·exact hcases .twoLate hh (Or.inr rfl)
theorem z1677 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (hunique:(W.ice v Z).card≤1) (hn:(W.liveIce v).Nonempty) :
  ∃ a∈W.live,IsIce v a∧W.ice v Z⊆{a}∧
   (W.ice v Z={a}∨
    (W.ice v Z=∅∧
     (∀ e∈W.liveIce v,(z4 v W.live.toList).idxOf a≤(z4 v W.live.toList).idxOf e)∧
     (∀ e∈W.liveIce v,v e≤ v a))):=by
 classical
 by_cases hz:(W.ice v Z).Nonempty
 ·obtain ⟨a,ha⟩:=hz
  obtain ⟨has,hai⟩:=Finset.mem_filter.mp ha
  have heq:W.ice v Z={a}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,by
   intro e he
   exact (Finset.card_le_one.mp hunique) e he a ha⟩
  exact ⟨a,((W.z8 Z a).mp has).1,hai,heq ▸ Finset.Subset.rfl,Or.inl heq⟩
 ·let ids:=z4 v W.live.toList
  obtain ⟨a,ha,hmin⟩:=Finset.exists_min_image (W.liveIce v) ids.idxOf hn
  obtain ⟨haL,hai⟩:=Finset.mem_filter.mp ha
  have heq:W.ice v Z=∅:=Finset.not_nonempty_iff_eq_empty.mp hz
  refine ⟨a,haL,hai,by rw [heq]; exact Finset.empty_subset _,Or.inr ⟨heq,hmin,?_⟩⟩
  intro e he
  have hh:=(z37.z66 W).z271 v e (Finset.mem_filter.mp he).1 (ids.idxOf a) (hmin e he)
  change v e≤ z10 W.live.toList v (ids.idxOf a) at hh
  exact hh.trans_eq (W.z60 v a haL)
theorem z1678 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (Z:C) (hP:2*k < (W.z5 v).card)
  (hZ:W.z2 v Z < 2∨(W.z2 v Z=2∧
   ∃ q∈W.pebbles v Z,k≤(z4 v W.live.toList).idxOf q)) :
  ∃ q∈W.live,IsPebble v q∧k≤(z4 v W.live.toList).idxOf q∧
   ((W.z2 v Z < 2∧(z4 v W.live.toList).idxOf q+1=(W.z5 v).card)∨
    (W.z2 v Z=2∧q∈W.pebbles v Z∧
     (∀ e∈W.pebbles v Z,k≤(z4 v W.live.toList).idxOf e→
      (z4 v W.live.toList).idxOf e≤(z4 v W.live.toList).idxOf q)∧
     (∀ e∈W.pebbles v Z,k≤(z4 v W.live.toList).idxOf e→ v q≤ v e))):=by
 classical
 let ids:=z4 v W.live.toList
 rcases hZ with hs | ⟨h2,q₀,hq₀,hr₀⟩
 ·have hlen:(W.z5 v).card-1 < ids.length:=by
   have hh:=Finset.card_le_card (Finset.filter_subset (IsPebble v) W.live)
   change (W.z5 v).card≤ W.live.card at hh
   simp only [ids,z85,Finset.length_toList]
   omega
  let q:=ids[(W.z5 v).card-1]'hlen
  have hqL:q∈W.live:=Finset.mem_toList.mp ((z47 v _ q).mp (List.getElem_mem hlen))
  have hr:ids.idxOf q=(W.z5 v).card-1:=
   (z38 v W.live.nodup_toList).idxOf_getElem _ hlen
  have hqp:IsPebble v q:=(W.z64 v q hqL).mpr (by change ids.idxOf q < _; omega)
  exact ⟨q,hqL,hqp,by change k≤ ids.idxOf q; omega,Or.inl ⟨hs,by change ids.idxOf q+1=_; omega⟩⟩
 ·let E:=(W.pebbles v Z).filter (fun e => k≤ ids.idxOf e)
  have hE:E.Nonempty:=⟨q₀,Finset.mem_filter.mpr ⟨hq₀,hr₀⟩⟩
  obtain ⟨q,hq,hmax⟩:=Finset.exists_max_image E ids.idxOf hE
  obtain ⟨hqp,hqr⟩:=Finset.mem_filter.mp hq
  obtain ⟨hqs,hqpeb⟩:=(W.z16 v Z q).mp hqp
  have hqL:=((W.z8 Z q).mp hqs).1
  refine ⟨q,hqL,hqpeb,hqr,Or.inr ⟨h2,hqp,?_,?_⟩⟩
  ·intro e he hr; exact hmax e (Finset.mem_filter.mpr ⟨he,hr⟩)
  ·intro e he hr
   have heL:=((W.z8 Z e).mp ((W.z16 v Z e).mp he).1).1
   have hh:=(z37.z66 W).z271 v q hqL (ids.idxOf e)
    (hmax e (Finset.mem_filter.mpr ⟨he,hr⟩))
   change v q≤ z10 W.live.toList v (ids.idxOf e) at hh
   exact hh.trans_eq (W.z60 v e heL)
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z1650 (W:z1 Id C) (v:Id→ ℝ)
  (X Z:C) (first q iceId:Id) (ell t:ℕ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z108 v A.card)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hX:X∈W.z0) (hZ:Z∈W.z0)
  (hf:first∈W.solids X) (hfr:(z4 v W.live.toList).idxOf first=0)
  (hhigh:(13/27:ℝ)≤ z10 W.live.toList v 0)
  (hq:q∈W.live) (hqp:IsPebble v q)
  (hqr:A.card≤(z4 v W.live.toList).idxOf q)
  (hai:iceId∈W.live) (ha:IsIce v iceId) (hice:W.ice v Z⊆{iceId})
  (hbranch:W.z2 v Z < 2∨(W.z2 v Z=2∧q∈W.solids Z)) :
  let G:=W.z587 v Z q iceId
  ∃ route δ,
   let Q:=G.z11 v X {first,q,iceId} route δ
   G.z6 v∧(∀ c,G.z3 v c= W.z3 v c)∧
   Q.z6 v∧Q.Clean v∧Q.z7 v w i nextU∧
   Q.live= W.live \ {first,q,iceId}∧Q.registry= W.registry∧
   Q.z0= W.z0.erase X∧Q.z0.card= nextA.card∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   Q.z56 v∧Q.IceSolid v∧Q.z48 v∧
   (∀ c∈Q.z0,Q.deficits c=[])∧
   z10 Q.live.toList v 0 < (5/9:ℝ)∧
   ((Q.liveIce v).Nonempty→ Q.z108 v nextA.card):=by
 classical
 have hnext:i∈nextA:=by rw [step.next_active]; exact Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩
 have hnp:=Finset.card_pos.mpr ⟨i,hnext⟩
 have hdrop:=step.z46
 have hk:1 < A.card:=by omega
 have hpFail:=step.selection.z343 hranks hk
 have hqa:q≠iceId:=by intro hh; subst iceId; exact not_lt_of_ge hqp ha.2
 have hfL:=((W.z8 X first).mp hf).1
 have hfp:IsPebble v first:=by
  have hh:=W.z60 v first hfL
  rw [hfr] at hh
  change (2/9:ℝ)≤ v first
  linarith
 have hfq:first≠q:=by intro hh; subst q; omega
 have hfa:first≠iceId:=by intro hh; subst iceId; exact not_lt_of_ge hfp ha.2
 have hfund:=W.z1670 v w α i A U hi hα hW.1 hv hpFail h.true_water
  Z (h.clean Z hZ) q iceId hq ha hqp hqr hice hbranch
 obtain ⟨hG,hGl,hGc,hGr,hGv,hGd,hGs,hGf,hGo⟩:=W.z1649 v Z q iceId
  hW hZ hq hai (h.z33 q hq hqp) (h.ice_solid iceId hai ha) hqa hfund.le
 let G:=W.z587 v Z q iceId
 have hGclean:G.Clean v:=fun c hc => (hGv c).symm ▸ h.clean c (hGc ▸ hc)
 obtain ⟨hGp,hGi,hGw⟩:=W.z592 G v hGl hGr h.z33 h.ice_solid h.true_water
 have hfirst:first∈G.solids X:=(G.z8 X first).mpr
  ⟨hGl ▸ hfL,(hGo first hfq hfa).trans ((W.z8 X first).mp hf).2⟩
 have hqZ:q∈G.solids Z:=by rw [hGs]; simp
 have haZ:iceId∈G.solids Z:=by rw [hGs]; simp
 have hS:({first,q,iceId}:Finset Id)⊆G.solids X ∪ G.solids Z:=by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  ·exact Finset.mem_union_left _ hfirst
  ·exact Finset.mem_union_right _ hqZ
  ·exact Finset.mem_union_right _ haZ
 have hsum:(∑e∈({first,q,iceId}:Finset Id),v e) < 1:=by
  have hh:=W.z838 v w α i A U hi hα hv hpFail first q iceId hfL hq hfr hqr ha
  simpa [hfq,hfa,hqa,add_assoc] using! hh
 obtain ⟨route,δ,_,_,_,hQ,hclean,hQp,hQi,hQw,hQl,hQr,hQc,hQcard,hPc,hNil,hlarge⟩:=
  G.z590 v X Z {first,q,iceId} hG hGclean (hGc ▸ hX) (hGc ▸ hZ)
   (by rw [hGc,hcard]; omega) hS hsum hGp hGi hGw
 let Q:=G.z11 v X {first,q,iceId} route δ
 have hGvalid:G.z7 v w i U:=by intro r; rw [hGl]; exact hv r
 have hGP:(G.z5 v).card=(W.z5 v).card:=by unfold z5; rw [hGl]
 have hqice:(z4 v G.live.toList).idxOf q < (z4 v G.live.toList).idxOf iceId:=by
  rw [hGl]
  exact ((W.z64 v q hq).mp hqp).trans_le (W.z595 v iceId hai ha)
 have hvalid:=G.z594 v X first q iceId route δ step hranks i hi hα hk ho hn hG.1
  hGvalid (by rw [hGP]; exact h.pebbles_gt) (by rwa [hGl]) (hGl ▸ hfL) (hGl ▸ hq) (hGl ▸ hai) ha
  (by rwa [hGl]) (by rw [hGl]; omega) hqice
 have hPexact:(Q.z5 v).card+2=(W.z5 v).card:=by
  have heq:=G.z693 v X first q iceId route δ
   (hGl ▸ hfL) (hGl ▸ hq) (hGl ▸ hai) hfp hqp ha hfq
  rw [hGP] at heq
  have hp:=h.pebbles_gt
  change (Q.z5 v).card=_ at heq
  omega
 have hmaxQ:z10 Q.live.toList v 0 < (5/9:ℝ):=
  (hlarge 0).trans_lt (hGl ▸ h.largest_lt)
 have hcfinal:Q.z0.card= nextA.card:=by rw [hGc] at hQcard; change Q.z0.card+1=_ at hQcard; omega
 exact ⟨route,δ,hG,hGv,hQ,hclean,hvalid,hQl.trans (congrArg (fun S => S \ {first,q,iceId}) hGl),
  hQr.trans hGr,hQc.trans (congrArg (fun S => S.erase X) hGc),hcfinal,hPexact,hQp,hQi,hQw,hNil,hmaxQ,
  fun hiceQ => ⟨hQp,hQi,hQw,hclean,by change 2*nextA.card < (Q.z5 v).card; have hp:=h.pebbles_gt; omega,hmaxQ,hiceQ⟩⟩
theorem z108.z1511 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hC:W.z108 v A.card)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z154 v A.card=.sparse∨W.z154 v A.card=.twoLate) :
  ∃ (first:Id) (X Z:C) (q a:Id) (route:Id→ C) (δ:C→ ℝ) (R:z1 Id C),
   X∈W.z0∧Z∈W.z0∧first∈W.pebbles v X∧
   (z4 v W.live.toList).idxOf first=0∧
   a∈W.live∧IsIce v a∧
   (W.ice v Z={a}∨(W.ice v Z=∅∧
    (∀ e∈W.liveIce v,(z4 v W.live.toList).idxOf a≤(z4 v W.live.toList).idxOf e)∧
    (∀ e∈W.liveIce v,v e≤ v a)))∧
   q∈W.live∧IsPebble v q∧
   ((W.z2 v Z < 2∧(z4 v W.live.toList).idxOf q+1=(W.z5 v).card)∨
    (W.z2 v Z=2∧q∈W.pebbles v Z∧
     (∀ e∈W.pebbles v Z,A.card≤(z4 v W.live.toList).idxOf e→
      (z4 v W.live.toList).idxOf e≤(z4 v W.live.toList).idxOf q)∧
     (∀ e∈W.pebbles v Z,A.card≤(z4 v W.live.toList).idxOf e→ v q≤ v e)))∧
   let G:=W.z587 v Z q a
   let Q:=G.z11 v X {first,q,a} route δ
   G.z6 v∧(∀ c,G.z3 v c= W.z3 v c)∧
   Q.z6 v∧Q.Clean v∧Q.z7 v w i nextU∧
   Q.live= W.live \ {first,q,a}∧Q.registry= W.registry∧
   Q.z0= W.z0.erase X∧Q.z0.card= nextA.card∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   R.z6 v∧R.z7 v w i nextU∧R.Clean v∧
   R.z0.card= nextA.card∧R.live= Q.live∧R.z0= Q.z0∧
   (∀ Y∈R.z0,R.deficits Y=[])∧
   ((R= Q∧R.z108 v nextA.card)∨
    (¬ (Q.liveIce v).Nonempty∧
    z170 v (Q.z76 v) R ((Q.z76 v).shortage v)∧
    R.registry= Q.registry ∪ Q.live.filter (fun e => ¬ IsPebble v e)∧
    R.z132 v nextA.card)):=by
 classical
 have hnext:i∈nextA:=by rw [step.next_active]; exact Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩
 have hnp:=Finset.card_pos.mpr ⟨i,hnext⟩
 have hdrop:=step.z46
 have hP:=hC.pebbles_gt
 obtain ⟨hhigh,hunique,Z,hZ,hZbranch⟩:=W.z1652 v A.card htest
 obtain ⟨a,ha,hai,hasub,hachoice⟩:=W.z1677 v Z (hunique Z hZ) hC.ice_nonempty
 obtain ⟨q,hq,hqp,hqr,hqchoice⟩:=W.z1678 v A.card Z hP hZbranch
 obtain ⟨first,X,hX,hfirst,hfr⟩:=W.z378 v hW.1 hC.z33 (by omega)
 have hbranch:W.z2 v Z < 2∨(W.z2 v Z=2∧q∈W.solids Z):=by
  rcases hqchoice with hh | hh
  ·exact Or.inl hh.1
  ·exact Or.inr ⟨hh.1,((W.z16 v Z q).mp hh.2.1).1⟩
 obtain ⟨route,δ,hG,hGv,hQ,hQc,hQv,hQl,hQr,hQct,hQcard,hPeq,hQp,hQi,hQt,_,hQmax,_⟩:=
  W.z1650 v X Z first q a ell t step hranks i hi hne hα ho hn hW hC hcard hv
   hX hZ ((W.z16 v X first).mp hfirst).1 hfr hhigh hq hqp hqr ha hai hasub hbranch
 let G:=W.z587 v Z q a
 let Q:=G.z11 v X {first,q,a} route δ
 have hPnext:2*nextA.card < (Q.z5 v).card:=by change (Q.z5 v).card+2=_ at hPeq; omega
 obtain ⟨R,hR,hRv,hRc,hRcard,hRl,hRct,hRnil,hmode⟩:=
  Q.z589 v nextA.card w i nextU hQ hQp hQi hQt hQc hQcard hPnext hQmax hQv
 exact ⟨first,X,Z,q,a,route,δ,R,hX,hZ,hfirst,hfr,ha,hai,hachoice,hq,hqp,hqchoice,
  hG,hGv,hQ,hQc,hQv,hQl,hQr,hQct,hQcard,hPeq,hR,hRv,hRc,hRcard,hRl,hRct,hRnil,hmode⟩
theorem z15.z666 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hC:W.z15 v A.card .cleanIce)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z154 v A.card=.sparse∨W.z154 v A.card=.twoLate) :
  step.chosen= i∨∃ (R:z1 Id C) (mode:z40),
   (mode=.cleanIce∨mode=.pending)∧
   R.z6 v∧R.z7 v w i nextU∧R.z0.card= nextA.card∧
   R.z15 v nextA.card mode∧R.live⊆W.live∧
   (R.z5 v).card+2=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨first,X,Z,q,a,route,δ,R,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hQl,_,_,_,hP,
  hR,hRv,_,hRc,hRl,_,_,hmode⟩:=hC.z1511 W v step hranks i hi he hα ho hn hW hcard hv htest
 have hl:R.live⊆W.live:=by rw [hRl,hQl]; exact Finset.sdiff_subset
 have hPR:(R.z5 v).card+2=(W.z5 v).card:=by
  unfold z5; rw [hRl]; exact hP
 refine Or.inr ?_
 rcases hmode with ⟨_,hh⟩ | ⟨_,_,_,hh⟩
 ·exact ⟨R,.cleanIce,Or.inl rfl,hR,hRv,hRc,hh,hl,hPR⟩
 ·exact ⟨R,.pending,Or.inr rfl,hR,hRv,hRc,hh,hl,hPR⟩
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z181 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (x y:Id) (S:Finset Id) (f0:ℝ):z1 Id C:=
 let R:=W.exchange v Z Y {x} {y} 0
 let D:=R.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 D.exchange v Z Y ∅ ∅ (W.fluid Z-f0)
theorem z847 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (x y:Id) (S:Finset Id) (f0:ℝ)
  (hW:W.z6 v) (hX:X∈W.z0) (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hXZ:X≠Z) (hXY:X≠Y) (hZY:Z≠Y)
  (hx:x∈W.solids Z) (hy:y∈W.solids Y) (hS:W.z49 S)
  (hf0:0≤ f0) (hfund:f0≤ W.fluid Z) :
  let R:=W.exchange v Z Y {x} {y} 0
  let D:=R.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
  let Q:=W.z181 v X Z Y x y S f0
  R.z6 v∧D.z6 v∧Q.z6 v∧
   Q.live= W.live \ S∧Q.z0= W.z0.erase X∧
   Q.registry= W.registry∧Q.z0.card+1= W.z0.card∧
   Q.fluid Z= f0∧Q.fluid Y= W.fluid X+W.fluid Z+W.fluid Y-f0:=by
 classical
 let R:=W.exchange v Z Y {x} {y} 0
 let D:=R.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 let Q:=W.z181 v X Z Y x y S f0
 have hxsub:{x}⊆W.solids Z:=Finset.singleton_subset_iff.mpr hx
 have hysub:{y}⊆W.solids Y:=Finset.singleton_subset_iff.mpr hy
 have hR:R.z6 v:=W.z239 v Z Y {x} {y} 0 hW hZ hY hZY
  hxsub hysub (hW.1.z43 Z hZ) (by simpa using! hW.1.z43 Y hY)
 have hSm:R.z49 S:=W.z567 v Z Y {x} {y} 0 S hS
 have hZX:Z∈R.z0.erase X:=Finset.mem_erase.mpr ⟨Ne.symm hXZ,hZ⟩
 have hYX:Y∈R.z0.erase X:=Finset.mem_erase.mpr ⟨Ne.symm hXY,hY⟩
 have hfX:R.fluid X= W.fluid X:=by
  simpa only [R,z163] using! W.z196 Z Y {x} {y} 0 X hXZ hXY
 have hD:D.z6 v:=R.z703 v X S (fun _ => Y)
  (z21 (W.fluid X) Y) hR hX hSm (fun _ _ => hYX)
  (fun c _ => z202 _ _ c (hW.1.z43 X hX))
  (by rw [z524 _ _ Y hYX,hfX])
 have hfZ:D.fluid Z= W.fluid Z:=by
  simp only [D,z444,z552,R,z163]
  rw [W.z184 Z Y {x} {y} 0 hZY]
  simp [z21,hZY]
 have hfY:D.fluid Y= W.fluid Y+W.fluid X:=by
  simp only [D,z444,z552,R,z163]
  rw [W.z164 Z Y {x} {y} 0 hZY]
  simp [z21]
 have hQ:Q.z6 v:=D.z239 v Z Y ∅ ∅ (W.fluid Z-f0) hD
  hZX hYX hZY (Finset.empty_subset _) (Finset.empty_subset _)
  (by rw [hfZ]; linarith) (by have hh:=hD.1.z43 Y hYX; linarith)
 have hregR:=W.z215 v Z Y {x} {y} 0 hxsub hysub
 have hregD:=R.z809 X S (fun _ => Y) (z21 (W.fluid X) Y) hSm
 refine ⟨hR,hD,hQ,rfl,rfl,?_,Finset.card_erase_add_one hX,?_,?_⟩
 ·calc Q.registry= D.registry:=D.z215 v Z Y ∅ ∅ _ (Finset.empty_subset _) (Finset.empty_subset _)
     _= R.registry:=hregD
     _= W.registry:=hregR
 ·change (D.z53 Z Y ∅ ∅ _).fluid Z= f0
  rw [D.z184 Z Y ∅ ∅ _ hZY,hfZ]
  ring
 ·change (D.z53 Z Y ∅ ∅ _).fluid Y=_
  rw [D.z164 Z Y ∅ ∅ _ hZY,hfY]
  ring
theorem z1709 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (x y:Id) (S:Finset Id) (f0:ℝ)
  (hZ:Z∈W.z0) (hXZ:X≠Z) (hZY:Z≠Y)
  (hx:x∈W.solids Z) (hy:y∈W.solids Y) :
  (W.z181 v X Z Y x y S f0).solids Z=
   ((W.solids Z \ {x}) ∪ {y}) \ S:=by
 classical
 let R:=W.exchange v Z Y {x} {y} 0
 let D:=R.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 change (D.z53 Z Y ∅ ∅ (W.fluid Z-f0)).solids Z=_
 rw [D.z203 Z Y ∅ ∅ (W.fluid Z-f0) hZY (Finset.empty_subset _) (Finset.empty_subset _)]
 simp only [Finset.sdiff_empty,Finset.union_empty]
 rw [show D.solids Z=(R.solids Z \ S) ∪ ((R.solids X \ S).filter (fun _ => Y= Z)) from
  R.z186 X S (fun _ => Y) (z21 (W.fluid X) Y) (Finset.mem_erase.mpr ⟨Ne.symm hXZ,hZ⟩)]
 simp only [Ne.symm hZY,Finset.filter_false,Finset.union_empty]
 congr 1
 exact W.z203 Z Y {x} {y} 0 hZY
  (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_subset_iff.mpr hy)
theorem z1710 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (x y:Id) (S:Finset Id) (f0:ℝ)
  (hY:Y∈W.z0) (hXZ:X≠Z) (hXY:X≠Y) (hZY:Z≠Y)
  (hx:x∈W.solids Z) (hy:y∈W.solids Y) :
  (W.z181 v X Z Y x y S f0).solids Y=
   (((W.solids Y \ {y}) ∪ {x}) \ S) ∪ (W.solids X \ S):=by
 classical
 let R:=W.exchange v Z Y {x} {y} 0
 let D:=R.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 change (D.z53 Z Y ∅ ∅ (W.fluid Z-f0)).solids Y=_
 rw [D.z204 Z Y ∅ ∅ (W.fluid Z-f0) hZY (Finset.empty_subset _) (Finset.empty_subset _)]
 simp only [Finset.sdiff_empty,Finset.union_empty]
 rw [show D.solids Y=(R.solids Y \ S) ∪ ((R.solids X \ S).filter (fun _ => Y= Y)) from
  R.z186 X S (fun _ => Y) (z21 (W.fluid X) Y) (Finset.mem_erase.mpr ⟨Ne.symm hXY,hY⟩)]
 simp only [Finset.filter_true]
 have hxsub:{x}⊆W.solids Z:=Finset.singleton_subset_iff.mpr hx
 have hysub:{y}⊆W.solids Y:=Finset.singleton_subset_iff.mpr hy
 rw [show R.solids Y=(W.solids Y \ {y}) ∪ {x} from
  W.z204 Z Y {x} {y} 0 hZY hxsub hysub]
 rw [show R.solids X= W.solids X from
  W.z153 Z Y {x} {y} 0 X hXZ hXY hxsub hysub]
theorem z1130 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (x y:Id) (S:Finset Id) (f0:ℝ)
  (hx:x∈W.solids Z) (hy:y∈W.solids Y)
  (hS:S⊆W.solids X ∪ W.solids Z ∪ W.solids Y)
  (c:C) (hc:c∈W.z0) (hcX:c≠X) (hcZ:c≠Z) (hcY:c≠Y) :
  (W.z181 v X Z Y x y S f0).solids c= W.solids c∧
  (W.z181 v X Z Y x y S f0).fluid c= W.fluid c∧
  (W.z181 v X Z Y x y S f0).z3 v c= W.z3 v c:=by
 classical
 let R:=W.exchange v Z Y {x} {y} 0
 let D:=R.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)
 let Q:=W.z181 v X Z Y x y S f0
 have hxsub:{x}⊆W.solids Z:=Finset.singleton_subset_iff.mpr hx
 have hysub:{y}⊆W.solids Y:=Finset.singleton_subset_iff.mpr hy
 have hdis:Disjoint (W.solids c) S:=by
  apply Finset.disjoint_left.mpr
  intro e he hs
  rcases Finset.mem_union.mp (hS hs) with hs | hs
  ·rcases Finset.mem_union.mp hs with hs | hs
   ·exact Finset.disjoint_left.mp (W.z35 hcX) he hs
   ·exact Finset.disjoint_left.mp (W.z35 hcZ) he hs
  ·exact Finset.disjoint_left.mp (W.z35 hcY) he hs
 have hs:Q.solids c= W.solids c:=by
  change (D.z53 Z Y ∅ ∅ (W.fluid Z-f0)).solids c=_
  rw [D.z153 Z Y ∅ ∅ (W.fluid Z-f0) c hcZ hcY (Finset.empty_subset _) (Finset.empty_subset _)]
  rw [show D.solids c=(R.solids c \ S) ∪ ((R.solids X \ S).filter (fun _ => Y= c)) from
   R.z186 X S (fun _ => Y) (z21 (W.fluid X) Y) (Finset.mem_erase.mpr ⟨hcX,hc⟩)]
  simp only [Ne.symm hcY,Finset.filter_false,Finset.union_empty]
  rw [show R.solids c= W.solids c from
   W.z153 Z Y {x} {y} 0 c hcZ hcY hxsub hysub]
  exact Finset.sdiff_eq_self_iff_disjoint.mpr hdis
 have hf:Q.fluid c= W.fluid c:=by
  change (D.z53 Z Y ∅ ∅ (W.fluid Z-f0)).fluid c=_
  rw [D.z196 Z Y ∅ ∅ (W.fluid Z-f0) c hcZ hcY]
  change R.fluid c+z21 (W.fluid X) Y c=_
  rw [show R.fluid c= W.fluid c from W.z196 Z Y {x} {y} 0 c hcZ hcY]
  simp [z21,hcY]
 change Q.solids c=_∧Q.fluid c=_∧Q.z3 v c=_
 exact ⟨hs,hf,by simp only [z3,hs,hf]⟩
theorem z1712 (W Q:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (S:Finset Id) (hW:W.z28 v) (hQ:Q.z28 v)
  (hX:X∈W.z0) (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hXZ:X≠Z) (hXY:X≠Y) (hZY:Z≠Y)
  (hl:Q.live= W.live \ S) (hct:Q.z0= W.z0.erase X)
  (hS:S⊆W.live)
  (hout:∀ c∈W.z0,c≠X→ c≠Z→ c≠Y→ Q.z3 v c= W.z3 v c) :
  Q.z3 v Z+Q.z3 v Y+(∑ e∈S,v e)=
   W.z3 v X+W.z3 v Z+W.z3 v Y:=by
 classical
 have hZX:Z∈W.z0.erase X:=Finset.mem_erase.mpr ⟨Ne.symm hXZ,hZ⟩
 have hYZX:Y∈(W.z0.erase X).erase Z:=Finset.mem_erase.mpr
  ⟨Ne.symm hZY,Finset.mem_erase.mpr ⟨Ne.symm hXY,hY⟩⟩
 have h1:=Finset.sum_erase_add W.z0 (W.z3 v) hX
 have h2:=Finset.sum_erase_add (W.z0.erase X) (W.z3 v) hZX
 have h3:=Finset.sum_erase_add ((W.z0.erase X).erase Z) (W.z3 v) hYZX
 have h4:=Finset.sum_erase_add (W.z0.erase X) (Q.z3 v) hZX
 have h5:=Finset.sum_erase_add ((W.z0.erase X).erase Z) (Q.z3 v) hYZX
 have hs:(∑ c∈((W.z0.erase X).erase Z).erase Y,Q.z3 v c)=
   ∑ c∈((W.z0.erase X).erase Z).erase Y,W.z3 v c:=by
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨hcY,hc⟩:=Finset.mem_erase.mp hc
  obtain ⟨hcZ,hc⟩:=Finset.mem_erase.mp hc
  obtain ⟨hcX,hc⟩:=Finset.mem_erase.mp hc
  exact hout c hc hcX hcZ hcY
 have hw:=W.z466 v hW
 have hq:=Q.z466 v hQ
 rw [hl,hct] at hq
 have hdel:=Finset.sum_sdiff (f:=v) hS
 linarith
theorem z1131 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (w x a y:Id) (f0:ℝ)
  (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hXZ:X≠Z) (hXY:X≠Y) (hZY:Z≠Y)
  (hw:w∈W.solids X) (hx:x∈W.solids Z)
  (ha:a∈W.solids Y) (hy:y∈W.solids Y) (hya:y≠a) :
  let Q:=W.z181 v X Z Y x y {w,x,a} f0
  Q.solids Z=(W.solids Z).erase x ∪ {y}∧
  Q.solids Y=(W.solids X).erase w ∪ (W.solids Y \ {y,a}):=by
 classical
 have hwZ:w∉W.solids Z:=fun he => Finset.disjoint_left.mp (W.z35 hXZ) hw he
 have hwY:w∉W.solids Y:=fun he => Finset.disjoint_left.mp (W.z35 hXY) hw he
 have hxX:x∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXZ) he hx
 have hxY:x∉W.solids Y:=fun he => Finset.disjoint_left.mp (W.z35 hZY) hx he
 have haX:a∉W.solids X:=fun he => Finset.disjoint_left.mp (W.z35 hXY) he ha
 have haZ:a∉W.solids Z:=fun he => Finset.disjoint_left.mp (W.z35 hZY) he ha
 have hyw:y≠w:=by rintro rfl; exact hwY hy
 have hyx:y≠x:=by rintro rfl; exact hxY hy
 constructor
 ·rw [W.z1709 v X Z Y x y {w,x,a} f0 hZ hXZ hZY hx hy]
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton,Finset.mem_insert,Finset.mem_erase]
  aesop
 ·rw [W.z1710 v X Z Y x y {w,x,a} f0 hY hXZ hXY hZY hx hy]
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton,Finset.mem_insert,Finset.mem_erase]
  aesop
theorem z1706 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (w x a y:Id) (f0:ℝ)
  (hW:W.z6 v) (hX:X∈W.z0) (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hXZ:X≠Z) (hXY:X≠Y) (hZY:Z≠Y)
  (hw:w∈W.solids X) (hx:x∈W.solids Z)
  (ha:a∈W.solids Y) (hy:y∈W.solids Y) (hya:y≠a)
  (hf0:0≤ f0) (hfund:f0≤ W.fluid Z) :
  (W.z181 v X Z Y x y {w,x,a} f0).z3 v Y=
   W.z3 v X-v w+W.fluid Z+W.fluid Y+(∑ e∈W.solids Y \ {y,a},v e)-f0:=by
 classical
 have hm:W.z49 {w,x,a}:=by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  ·exact ⟨((W.z8 X _).mp hw).1,X,((W.z8 X _).mp hw).2⟩
  ·exact ⟨((W.z8 Z _).mp hx).1,Z,((W.z8 Z _).mp hx).2⟩
  ·exact ⟨((W.z8 Y _).mp ha).1,Y,((W.z8 Y _).mp ha).2⟩
 have hf:=(W.z847 v X Z Y x y {w,x,a} f0 hW hX hZ hY
  hXZ hXY hZY hx hy hm hf0 hfund).2.2.2.2.2.2.2.2
 have hs:=(W.z1131 v X Z Y w x a y f0 hZ hY hXZ hXY hZY hw hx ha hy hya).2
 have hd:Disjoint ((W.solids X).erase w) (W.solids Y \ {y,a}):=
  (W.z35 hXY).mono (Finset.erase_subset _ _) (Finset.sdiff_subset)
 unfold z3
 rw [hs,Finset.sum_union hd,hf]
 have hh:=Finset.sum_erase_add (W.solids X) v hw
 linarith
theorem z1129 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (x y:Id) (hW:W.z28 v)
  (hZ:Z∈W.z0) (hclean:1≤ W.z3 v Z)
  (hZY:Z≠Y) (hx:x∈W.solids Z) (hy:y∈W.solids Y) (hxy:v x≤ v y) :
  z26 (∑ e∈(W.solids Z).erase x ∪ {y},v e)≤ W.fluid Z:=by
 classical
 have hyZ:y∉W.solids Z:=fun he => Finset.disjoint_left.mp (W.z35 hZY) he hy
 have hd:Disjoint ((W.solids Z).erase x) {y}:=by simp [hyZ]
 rw [Finset.sum_union hd,Finset.sum_singleton]
 apply max_le (hW.z43 Z hZ)
  (by unfold z3 at hclean; have hh:=Finset.sum_erase_add (W.solids Z) v hx; linarith)
theorem z1704 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (w x a y:Id)
  (hW:W.z6 v) (hX:X∈W.z0) (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hXZ:X≠Z) (hXY:X≠Y) (hZY:Z≠Y)
  (hw:w∈W.solids X) (hx:x∈W.solids Z)
  (ha:a∈W.solids Y) (hy:y∈W.solids Y) (hya:y≠a)
  (hclean:W.Clean v) (hxy:v x≤ v y)
  (hpacket:(∑ e∈({w,x,a}:Finset Id),v e) < 1)
  (hRX:(2/9:ℝ)+v x < W.z3 v X-v w)
  (hwater:(1/9:ℝ) < W.fluid Z) (hpeb:(2/9:ℝ)≤ v x)
  (hbranch:(4/9:ℝ)≤∑ e∈W.solids Y \ {y,a},v e∨
   (v y≤∑ e∈W.solids Y \ {y,a},v e)∧
   (∑ e∈(W.solids Z).erase x,v e) < v x+(1/3:ℝ)) :
  let B:=(W.solids Z).erase x ∪ {y}
  let f0:=z26 (∑ e∈B,v e)
  let Q:=W.z181 v X Z Y x y {w,x,a} f0
  Q.z6 v∧Q.Clean v∧(∀ c∈Q.z0,Q.deficits c=[])∧
   Q.live= W.live \ {w,x,a}∧Q.z0= W.z0.erase X∧
   Q.registry= W.registry∧Q.z0.card+1= W.z0.card:=by
 classical
 let B:=(W.solids Z).erase x ∪ {y}
 let f0:=z26 (∑ e∈B,v e)
 let Q:=W.z181 v X Z Y x y {w,x,a} f0
 have hm:W.z49 {w,x,a}:=by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  ·exact ⟨((W.z8 X _).mp hw).1,X,((W.z8 X _).mp hw).2⟩
  ·exact ⟨((W.z8 Z _).mp hx).1,Z,((W.z8 Z _).mp hx).2⟩
  ·exact ⟨((W.z8 Y _).mp ha).1,Y,((W.z8 Y _).mp ha).2⟩
 have hS:({w,x,a}:Finset Id)⊆W.solids X ∪ W.solids Z ∪ W.solids Y:=by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [hw,hx,ha]
 have hf0:0≤ f0:=z480 _
 have hfund:=W.z1129 v Z Y x y hW.1 hZ (hclean Z hZ) hZY hx hy hxy
 obtain ⟨_,_,hQ,hl,hct,hreg,hcard,hfZ,_⟩:=W.z847 v X Z Y x y
  {w,x,a} f0 hW hX hZ hY hXZ hXY hZY hx hy hm hf0 hfund
 have hsol:=W.z1131 v X Z Y w x a y f0 hZ hY hXZ hXY hZY hw hx ha hy hya
 have hvZ:Q.z3 v Z= f0+∑ e∈B,v e:=by
  unfold z3; rw [hsol.1,hfZ]
 have hcZ:1≤ Q.z3 v Z:=by
  rw [hvZ]; have hh:1-(∑ e∈B,v e)≤ f0:=le_max_right _ _; linarith
 have hcY:1≤ Q.z3 v Y:=by
  by_cases hB:(∑ e∈B,v e) < 1
  ·have hfB:f0=1-(∑ e∈B,v e):=max_eq_right (by linarith)
   have hvZ1:Q.z3 v Z=1:=by rw [hvZ,hfB]; ring
   have hout:=fun c hc hcX hcZ hcY =>
    (W.z1130 v X Z Y x y {w,x,a} f0 hx hy hS c hc hcX hcZ hcY).2.2
   have hbal:=W.z1712 Q v X Z Y {w,x,a} hW.1 hQ.1 hX hZ hY hXZ hXY hZY
    hl hct (fun e he => (hm e he).1) hout
   have h1:=hclean X hX; have h2:=hclean Z hZ; have h3:=hclean Y hY
   linarith
  ·have hfB:f0=0:=max_eq_left (by linarith)
   have hyZ:y∉W.solids Z:=fun he => Finset.disjoint_left.mp (W.z35 hZY) he hy
   have hd:Disjoint ((W.solids Z).erase x) {y}:=by simp [hyZ]
   have hvB:(∑ e∈B,v e)=(∑ e∈(W.solids Z).erase x,v e)+v y:=by
    dsimp [B]; rw [Finset.sum_union hd,Finset.sum_singleton]
   have hvY:=W.z1706 v X Z Y w x a y f0 hW hX hZ hY
    hXZ hXY hZY hw hx ha hy hya hf0 hfund
   have hFY:=hW.1.z43 Y hY
   change Q.z3 v Y=_ at hvY
   rcases hbranch with hr | ⟨hy,hr⟩ <;> linarith
 have hcleanQ:Q.Clean v:=by
  intro c hc
  obtain ⟨hcX,hc⟩:=Finset.mem_erase.mp hc
  by_cases heZ:c= Z
  ·subst c; exact hcZ
  by_cases heY:c= Y
  ·subst c; exact hcY
  rw [(W.z1130 v X Z Y x y {w,x,a} f0 hx hy hS c hc hcX heZ heY).2.2]
  exact hclean c hc
 exact ⟨hQ,hcleanQ,(fun c hc => Q.z233 v hQ.2 hcleanQ hc),hl,hct,hreg,hcard⟩
theorem z1711 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (w x x2 x3 a y:Id)
  (hW:W.z6 v) (hX:X∈W.z0) (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hXZ:X≠Z) (hXY:X≠Y) (hZY:Z≠Y)
  (hw:w∈W.solids X) (ha:a∈W.solids Y) (hy:y∈W.pebbles v Y)
  (hZsol:W.solids Z={x,x2,x3})
  (hxx2:x≠x2) (hxx3:x≠x3) (hx23:x2≠x3)
  (horder2:v x2≤ v x) (horder3:v x3≤ v x)
  (hpeb:IsPebble v x) (haice:v a < (2/9:ℝ))
  (hYtwo:2≤ W.z2 v Y)
  (hyleast:∀ e∈W.pebbles v Y,v y≤ v e)
  (hyx:v x≤ v y) (hclean:W.Clean v)
  (hanchor:(13/27:ℝ)≤ v w) (hpair:v w+v x < (7/9:ℝ)) :
  let B:=(W.solids Z).erase x ∪ {y}
  let Q:=W.z181 v X Z Y x y {w,x,a} (z26 (∑ e∈B,v e))
  Q.z6 v∧Q.Clean v∧(∀ c∈Q.z0,Q.deficits c=[])∧
   Q.live= W.live \ {w,x,a}∧Q.z0= W.z0.erase X∧
   Q.registry= W.registry∧Q.z0.card+1= W.z0.card:=by
 classical
 have hx:x∈W.solids Z:=by rw [hZsol]; simp
 obtain ⟨hys,hyp⟩:=(W.z16 v Y y).mp hy
 have hya:y≠a:=by intro he; rw [he] at hyp; exact not_le_of_gt haice hyp
 have hwx:w≠x:=by rintro rfl; exact Finset.disjoint_left.mp (W.z35 hXZ) hw hx
 have hwa:w≠a:=by rintro rfl; exact Finset.disjoint_left.mp (W.z35 hXY) hw ha
 have hxa:x≠a:=by rintro rfl; exact Finset.disjoint_left.mp (W.z35 hZY) hx ha
 have hpacket:(∑ e∈({w,x,a}:Finset Id),v e) < 1:=by
  simp only [Finset.sum_insert (show w∉({x,a}:Finset Id) by simp [hwx,hwa]),Finset.sum_insert (show x∉({a}:Finset Id) by simp [hxa]),Finset.sum_singleton]
  linarith
 have hRX:(2/9:ℝ)+v x < W.z3 v X-v w:=by have hh:=hclean X hX; linarith
 have hxsmall:v x < (8/27:ℝ):=by linarith
 have hzval:W.z3 v Z= W.fluid Z+v x+v x2+v x3:=by
  unfold z3; rw [hZsol]
  simp only [Finset.sum_insert (show x∉({x2,x3}:Finset Id) by simp [hxx2,hxx3]),Finset.sum_insert (show x2∉({x3}:Finset Id) by simp [hx23]),Finset.sum_singleton]
  ring
 have hwater:(1/9:ℝ) < W.fluid Z:=by have hh:=hclean Z hZ; linarith
 have hzrest:(W.solids Z).erase x={x2,x3}:=by rw [hZsol]; simp [hxx2,hxx3]
 have hsmall:(∑ e∈(W.solids Z).erase x,v e) < v x+(1/3:ℝ):=by
  rw [hzrest,Finset.sum_insert (by simpa using! hx23),Finset.sum_singleton]
  linarith
 obtain ⟨y1,hy1,hne⟩:=Finset.exists_mem_ne (s:=W.pebbles v Y) (by unfold z2 at hYtwo; omega) y
 obtain ⟨hy1s,hy1p⟩:=(W.z16 v Y y1).mp hy1
 have hy1a:y1≠a:=by intro he; rw [he] at hy1p; exact not_le_of_gt haice hy1p
 have hy1rest:y1∈W.solids Y \ {y,a}:=by simp [hy1s,hne,hy1a]
 have hsum:v y≤∑ e∈W.solids Y \ {y,a},v e:=
  (hyleast y1 hy1).trans (Finset.single_le_sum
   (fun e he => hW.1.value_nonneg e ((W.z8 Y e).mp (Finset.mem_sdiff.mp he).1).1) hy1rest)
 exact W.z1704 v X Z Y w x a y hW hX hZ hY hXZ hXY hZY hw hx ha hys hya
  hclean hyx hpacket hRX hwater hpeb (Or.inr ⟨hsum,hsmall⟩)
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z1708 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (x y:Id) (S:Finset Id) (f0:ℝ)
  (hW:W.z6 v) (hX:X∈W.z0) (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hXZ:X≠Z) (hXY:X≠Y) (hZY:Z≠Y)
  (hx:x∈W.solids Z) (hy:y∈W.solids Y) (hS:W.z49 S)
  (hf0:0≤ f0) (hfund:f0≤ W.fluid Z)
  (hp:W.z56 v) (hi:W.IceSolid v) (ht:W.z48 v) :
  let Q:=W.z181 v X Z Y x y S f0
  Q.z56 v∧Q.IceSolid v∧Q.z48 v:=by
 let Q:=W.z181 v X Z Y x y S f0
 have hr:=(W.z847 v X Z Y x y S f0 hW hX hZ hY
  hXZ hXY hZY hx hy hS hf0 hfund).2.2.2.2.2.1
 refine ⟨W.z88 Q (IsPebble v) Finset.sdiff_subset hr hp,
  W.z88 Q (IsIce v) Finset.sdiff_subset hr hi,?_⟩
 intro e he hv
 have heW:e∈W.live:=Finset.sdiff_subset he
 have heR:e∈W.registry:=(W.z54 e).mpr ⟨heW,ht e heW hv⟩
 rw [←hr] at heR
 exact ((Q.z54 e).mp heR).2
theorem z1705 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (a b c y:Id) (f0:ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hα:α i=1)
  (hk:1 < A.card) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z28 v) (hv:W.z7 v w i U)
  (hP:2*A.card < (W.z5 v).card)
  (hh:(13/27:ℝ)≤ z10 W.live.toList v 0)
  (ha:a∈W.live) (hb:b∈W.live) (hc:c∈W.live) (hice:IsIce v c)
  (hra:(z4 v W.live.toList).idxOf a=0)
  (hrb:0 < (z4 v W.live.toList).idxOf b)
  (hrbc:(z4 v W.live.toList).idxOf b < (z4 v W.live.toList).idxOf c) :
  (W.z181 v X Z Y b y {a,b,c} f0).z7 v w i nextU:=
 W.z594 v X a b c (fun _ => Y) (fun _ => 0) step hranks i hi hα hk ho hn
  hW hv hP hh ha hb hc hice hra hrb hrbc
theorem z1707 (W:z1 Id C) (v:Id→ ℝ)
  (X Z Y:C) (a b c y:Id) (f0:ℝ)
  (ha:a∈W.live) (hb:b∈W.live) (hc:c∈W.live)
  (hap:IsPebble v a) (hbp:IsPebble v b) (hci:IsIce v c) (hab:a≠b) :
  ((W.z181 v X Z Y b y {a,b,c} f0).z5 v).card=
   (W.z5 v).card-2:=
 W.z693 v X a b c (fun _ => Y) (fun _ => 0) ha hb hc hap hbp hci hab
theorem z1686 (W:z1 Id C) (v:Id→ ℝ)
  (X Z:C) (a q c:Id)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hα:α i=1)
  (hk:1 < A.card) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hC:W.z108 v A.card) (hX:X∈W.z0) (hZ:Z∈W.z0) (hXZ:X≠Z)
  (ha:a∈W.solids X) (hq:q∈W.pebbles v Z) (hc:c∈W.solids X) (hci:IsIce v c)
  (hh:(13/27:ℝ)≤ z10 W.live.toList v 0)
  (hra:(z4 v W.live.toList).idxOf a=0)
  (hrq:A.card≤(z4 v W.live.toList).idxOf q) :
  ∃ route γ,
   (∀ e∈W.solids X \ {a,q,c},route e∈W.z0.erase X)∧
   (∀ d∈W.z0.erase X,0≤γ d)∧
   (∑ d∈W.z0.erase X,γ d)= W.fluid X∧
   let Q:=W.z11 v X {a,q,c} route γ
   Q.z6 v∧Q.Clean v∧Q.z56 v∧Q.IceSolid v∧Q.z48 v∧
   Q.z7 v w i nextU∧Q.live= W.live \ {a,q,c}∧Q.registry= W.registry∧
   Q.z0= W.z0.erase X∧Q.z0.card+1= W.z0.card∧
   (Q.z5 v).card=(W.z5 v).card-2∧
   (∀ d∈Q.z0,Q.deficits d=[])∧
   (∀ r,z10 Q.live.toList v r≤ z10 W.live.toList v r):=by
 classical
 obtain ⟨hqs,hqp⟩:=(W.z16 v Z q).mp hq
 have hal:=((W.z8 X a).mp ha).1
 have hql:=((W.z8 Z q).mp hqs).1
 have hcl:=((W.z8 X c).mp hc).1
 have haq:a≠q:=by rintro rfl; exact Finset.disjoint_left.mp (W.z35 hXZ) ha hqs
 have hqc:q≠c:=by rintro rfl; exact not_lt_of_ge hqp hci.2
 have hav:=W.z60 v a hal
 rw [hra] at hav
 have hap:IsPebble v a:=by unfold IsPebble; linarith
 have hac:a≠c:=by intro he; rw [he] at hap; exact not_lt_of_ge hap hci.2
 have hqr:(z4 v W.live.toList).idxOf q < (z4 v W.live.toList).idxOf c:=
  (z335 _ v (z155 v W.live.toList)
   (by simpa using! hql) (by simpa using! hcl) hqc).mp (Or.inl (lt_of_lt_of_le hci.2 hqp))
 have hf:=step.selection.z343 hranks hk
 have hval:=W.z838 v w α i A U hi hα hv hf a q c hal hql hra hrq hci
 have hsum:(∑ e∈({a,q,c}:Finset Id),v e) < 1:=by
  simpa [Finset.sum_insert,haq,hac,hqc,add_assoc] using! hval
 have hs:({a,q,c}:Finset Id)⊆W.solids X ∪ W.solids Z:=by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [ha,hqs,hc]
 obtain ⟨route,γ,hr,hγ,hγsum,hQ,hclean,hp,hiQ,ht,hl,hreg,hct,hctn,_,hlist,hord⟩:=
  W.z590 v X Z {a,q,c} hW hC.clean hX hZ (by omega) hs hsum
   hC.z33 hC.ice_solid hC.true_water
 exact ⟨route,γ,hr,hγ,hγsum,hQ,hclean,hp,hiQ,ht,
  W.z594 v X a q c route γ step hranks i hi hα hk ho hn hW.1 hv
   hC.pebbles_gt hh hal hql hcl hci hra (by omega) hqr,
  hl,hreg,hct,hctn,W.z693 v X a q c route γ hal hql hcl hap hqp hci haq,
  hlist,hord⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1653 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (htest:W.z154 v k=.threeNoEarly) :
  (13/27:ℝ)≤ z10 W.live.toList v 0∧
   (∀ Y∈W.z0,(W.ice v Y).card≤1)∧
   (∀ Y∈W.z0,(W.ice v Y).Nonempty→ ∀ e∈W.pebbles v Y,
    (z4 v W.live.toList).idxOf e < k)∧
   (∀ Y∈W.z0,2≤ W.z2 v Y)∧
   ∃ Z∈W.z0,W.z2 v Z=3∧
    ∀ e∈W.pebbles v Z,k≤(z4 v W.live.toList).idxOf e:=by
 classical
 unfold z154 at htest
 split_ifs at htest with hsmall htwo hice hsparse htwoLate hthree; try contradiction
 refine ⟨le_of_not_gt hsmall,?_,?_,?_,hthree⟩
 ·intro Y hY; by_contra hh; exact htwo ⟨Y,hY,by omega⟩
 ·intro Y hY hi e he; by_contra hh; exact hice ⟨Y,hY,hi,e,he,by omega⟩
 ·intro Y hY; by_contra hh; exact hsparse ⟨Y,hY,by omega⟩
theorem z1687 (W:z1 Id C) (v:Id→ ℝ)
  (Z:C) (hZ:(W.solids Z).card=3) :
  ∃ x x2 x3,W.solids Z={x,x2,x3}∧x≠x2∧x≠x3∧x2≠x3∧
   (z4 v W.live.toList).idxOf x < (z4 v W.live.toList).idxOf x2∧
   (z4 v W.live.toList).idxOf x2 < (z4 v W.live.toList).idxOf x3∧
   v x2≤ v x∧v x3≤ v x2:=by
 classical
 let ids:=z4 v W.live.toList
 let E:=W.solids Z
 change E.card=3 at hZ
 have hmem:∀ e∈E,e∈ids:=fun e he => by simpa only [ids,z47,Finset.mem_toList] using! ((W.z8 Z e).mp he).1
 obtain ⟨x,hx,hmin⟩:=Finset.exists_min_image E ids.idxOf (Finset.card_pos.mp (by omega))
 have herase:(E.erase x).card=2:=by rw [Finset.card_erase_of_mem hx]; omega
 obtain ⟨b,c,hbc,he⟩:=Finset.card_eq_two.mp herase
 have hb:b∈E.erase x:=by rw [he]; simp
 have hc:c∈E.erase x:=by rw [he]; simp
 have hbE:=Finset.mem_of_mem_erase hb
 have hcE:=Finset.mem_of_mem_erase hc
 have hxb:=(Finset.mem_erase.mp hb).1.symm
 have hxc:=(Finset.mem_erase.mp hc).1.symm
 have hset:W.solids Z={x,b,c}:=by change E=_; rw [← Finset.insert_erase hx,he]
 have hxbR:ids.idxOf x < ids.idxOf b:=by
  have hh:=hmin b hbE
  have hne:ids.idxOf x≠ids.idxOf b:=fun h => hxb ((List.idxOf_inj (hmem x hx)).mp h)
  omega
 have hxcR:ids.idxOf x < ids.idxOf c:=by
  have hh:=hmin c hcE
  have hne:ids.idxOf x≠ids.idxOf c:=fun h => hxc ((List.idxOf_inj (hmem x hx)).mp h)
  omega
 have hvle:∀ d∈E,∀ e∈E,ids.idxOf d≤ ids.idxOf e→ v e≤ v d:=by
  intro d hd e he hr
  have hh:=(z37.z66 W).z271 v e ((W.z8 Z e).mp he).1 (ids.idxOf d) hr
  change v e≤ z10 W.live.toList v (ids.idxOf d) at hh
  exact hh.trans_eq (W.z60 v d ((W.z8 Z d).mp hd).1)
 by_cases hbr:ids.idxOf b < ids.idxOf c
 ·exact ⟨x,b,c,hset,hxb,hxc,hbc,hxbR,hbr,hvle x hx b hbE hxbR.le,hvle b hbE c hcE hbr.le⟩
 ·have hcr:ids.idxOf c < ids.idxOf b:=by
   have hne:ids.idxOf b≠ids.idxOf c:=fun h => hbc ((List.idxOf_inj (hmem b hbE)).mp h)
   omega
  exact ⟨x,c,b,by rw [hset]; ext e; simp [or_comm],hxc,hxb,hbc.symm,
   hxcR,hcr,hvle x hx c hcE hxcR.le,hvle c hcE b hbE hcr.le⟩
theorem z108.z1713 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hW:W.z28 v) (hC:W.z108 v k)
  (htest:W.z154 v k=.threeNoEarly) :
  (13/27:ℝ)≤ z10 W.live.toList v 0∧
   ∃ (Z Y:C) (x x2 x3 a y:Id),Z∈W.z0∧Y∈W.z0∧Z≠Y∧
    W.solids Z={x,x2,x3}∧x≠x2∧x≠x3∧x2≠x3∧
    x∈W.pebbles v Z∧v x2≤ v x∧v x3≤ v x2∧
    k≤(z4 v W.live.toList).idxOf x∧
    (∀ e∈W.pebbles v Z,k≤(z4 v W.live.toList).idxOf e)∧
    W.ice v Y={a}∧2≤ W.z2 v Y∧y∈W.pebbles v Y∧
    (∀ e∈W.pebbles v Y,(z4 v W.live.toList).idxOf e≤(z4 v W.live.toList).idxOf y)∧
    (∀ e∈W.pebbles v Y,v y≤ v e)∧v x≤ v y:=by
 classical
 obtain ⟨hhigh,hunique,hearly,hmin,Z,hZ,hpZ,hlate⟩:=W.z1653 v k htest
 have hiceZ:W.ice v Z=∅:=by
  by_contra hh
  have hn:=Finset.nonempty_iff_ne_empty.mpr hh
  have hp:(W.pebbles v Z).Nonempty:=Finset.card_pos.mp (by change 0 < W.z2 v Z; omega)
  obtain ⟨e,he⟩:=hp
  exact (not_lt_of_ge (hlate e he)) (hearly Z hZ hn e he)
 have hsol:W.solids Z= W.pebbles v Z:=by rw [W.z269 v hC.true_water Z,hiceZ,Finset.union_empty]
 have hcard:(W.solids Z).card=3:=by rw [hsol]; exact hpZ
 obtain ⟨x,x2,x3,hset,hxx2,hxx3,hx23,_,_,hval2,hval3⟩:=W.z1687 v Z hcard
 have hx:x∈W.pebbles v Z:=by rw [←hsol,hset]; simp
 obtain ⟨a,ha⟩:=hC.ice_nonempty
 obtain ⟨haL,hai⟩:=Finset.mem_filter.mp ha
 obtain ⟨Y,hYloc⟩:=hC.ice_solid a haL hai
 have hY:=hW.location_mem a haL Y hYloc
 have haY:a∈W.ice v Y:=Finset.mem_filter.mpr ⟨(W.z8 Y a).mpr ⟨haL,hYloc⟩,hai⟩
 have hiceY:W.ice v Y={a}:=Finset.eq_singleton_iff_unique_mem.mpr
  ⟨haY,fun e he => (Finset.card_le_one.mp (hunique Y hY)) e he a haY⟩
 have hZY:Z≠Y:=by intro h; subst Y; rw [hiceZ] at haY; simp at haY
 have hYtwo:=hmin Y hY
 let ids:=z4 v W.live.toList
 obtain ⟨y,hy,hmaxy⟩:=Finset.exists_max_image (W.pebbles v Y) ids.idxOf (Finset.card_pos.mp (by
  change 0 < W.z2 v Y; omega))
 have hyL:=((W.z8 Y y).mp ((W.z16 v Y y).mp hy).1).1
 have hyleast:∀ e∈W.pebbles v Y,v y≤ v e:=by
  intro e he
  have heL:=((W.z8 Y e).mp ((W.z16 v Y e).mp he).1).1
  have hh:=(z37.z66 W).z271 v y hyL (ids.idxOf e) (hmaxy e he)
  change v y≤ z10 W.live.toList v (ids.idxOf e) at hh
  exact hh.trans_eq (W.z60 v e heL)
 have hyearly:=hearly Y hY ⟨a,haY⟩ y hy
 have hxy:v x≤ v y:=by
  have hxL:=((W.z8 Z x).mp ((W.z16 v Z x).mp hx).1).1
  have hh:=(z37.z66 W).z271 v x hxL (ids.idxOf y) (by
   change ids.idxOf y≤ ids.idxOf x
   change ids.idxOf y < k at hyearly
   have hh:=hlate x hx
   change k≤ ids.idxOf x at hh
   omega)
  change v x≤ z10 W.live.toList v (ids.idxOf y) at hh
  exact hh.trans_eq (W.z60 v y hyL)
 exact ⟨hhigh,Z,Y,x,x2,x3,a,y,hZ,hY,hZY,hset,hxx2,hxx3,hx23,hx,hval2,hval3,hlate x hx,hlate,
  hiceY,hYtwo,hy,hmaxy,hyleast,hxy⟩
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z108.z1714 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A) (hne:step.chosen≠i)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hC:W.z108 v A.card)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z154 v A.card=.threeNoEarly) :
  ∃ (first:Id) (X Z Y:C) (x x2 x3 a y:Id) (Q R:z1 Id C),
   X∈W.z0∧Z∈W.z0∧Y∈W.z0∧X≠Z∧Z≠Y∧
   first∈W.pebbles v X∧(z4 v W.live.toList).idxOf first=0∧
   W.solids Z={x,x2,x3}∧x≠x2∧x≠x3∧x2≠x3∧
   x∈W.pebbles v Z∧v x2≤ v x∧v x3≤ v x2∧
   A.card≤(z4 v W.live.toList).idxOf x∧W.ice v Y={a}∧
   y∈W.pebbles v Y∧(∀ e∈W.pebbles v Y,v y≤ v e)∧
   ((X= Y∧∃ route δ,Q= W.z11 v X {first,x,a} route δ)∨
    (X≠Y∧Q= W.z181 v X Z Y x y {first,x,a}
     (z26 (∑ e∈(W.solids Z).erase x ∪ {y},v e))))∧
   Q.z6 v∧Q.Clean v∧Q.z7 v w i nextU∧
   Q.live= W.live \ {first,x,a}∧Q.registry= W.registry∧
   Q.z0= W.z0.erase X∧Q.z0.card= nextA.card∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   R.z6 v∧R.z7 v w i nextU∧R.Clean v∧
   R.z0.card= nextA.card∧R.live= Q.live∧R.z0= Q.z0∧
   (∀ Z∈R.z0,R.deficits Z=[])∧
   ((R= Q∧R.z108 v nextA.card)∨
    (¬ (Q.liveIce v).Nonempty∧
    z170 v (Q.z76 v) R ((Q.z76 v).shortage v)∧
    R.registry= Q.registry ∪ Q.live.filter (fun e => ¬ IsPebble v e)∧
    R.z132 v nextA.card)):=by
 classical
 have hnext:i∈nextA:=by rw [step.next_active]; exact Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩
 have hnp:=Finset.card_pos.mpr ⟨i,hnext⟩
 have hdrop:=step.z46
 have hk:1 < A.card:=by omega
 have hP:=hC.pebbles_gt
 obtain ⟨hhigh,Z,Y,x,x2,x3,a,y,hZ,hY,hZY,hset,hxx2,hxx3,hx23,hx,hv2,hv3,hxr,hlate,hice,hYtwo,hy,_,hyleast,hxy⟩:=
  hC.z1713 W v A.card hW.1 htest
 obtain ⟨first,X,hX,hfirst,hfr⟩:=W.z378 v hW.1 hC.z33 (by omega)
 obtain ⟨hfs,hfp⟩:=(W.z16 v X first).mp hfirst
 obtain ⟨hxs,hxp⟩:=(W.z16 v Z x).mp hx
 obtain ⟨hys,_⟩:=(W.z16 v Y y).mp hy
 have haY:a∈W.ice v Y:=by rw [hice]; simp
 obtain ⟨has,hai⟩:=Finset.mem_filter.mp haY
 have hfL:=((W.z8 X first).mp hfs).1
 have hxL:=((W.z8 Z x).mp hxs).1
 have haL:=((W.z8 Y a).mp has).1
 have hXZ:X≠Z:=by intro he; subst Z; have hh:=hlate first hfirst; omega
 have hfx:first≠x:=by intro he; subst x; omega
 have hpFail:=step.selection.z343 hranks hk
 have hfirstval:=W.z60 v first hfL
 rw [hfr] at hfirstval
 have hanchor:(13/27:ℝ)≤ v first:=by linarith
 have hpair:v first+v x < (7/9:ℝ):=by
  have hh:=W.z403 v w α i A U hi hα hv hpFail
  have hxv:=(z37.z66 W).z271 v x hxL A.card hxr
  change v x≤ z10 W.live.toList v A.card at hxv
  linarith
 have hqr:(z4 v W.live.toList).idxOf x < (z4 v W.live.toList).idxOf a:=
  ((W.z64 v x hxL).mp hxp).trans_le (W.z595 v a haL hai)
 have hex:∃ Q:z1 Id C,
   ((X= Y∧∃ route δ,Q= W.z11 v X {first,x,a} route δ)∨
    (X≠Y∧Q= W.z181 v X Z Y x y {first,x,a}
     (z26 (∑ e∈(W.solids Z).erase x ∪ {y},v e))))∧
   Q.z6 v∧Q.Clean v∧Q.z7 v w i nextU∧
   Q.live= W.live \ {first,x,a}∧Q.registry= W.registry∧
   Q.z0= W.z0.erase X∧Q.z0.card= nextA.card∧
   (Q.z5 v).card+2=(W.z5 v).card∧
   Q.z56 v∧Q.IceSolid v∧Q.z48 v:=by
  by_cases hXY:X= Y
  ·have haX:a∈W.solids X:=hXY ▸ has
   obtain ⟨route,δ,_,_,_,hQ,hQc,hQp,hQi,hQt,hQv,hQl,hQr,hQct,hQcard,hPeq,_,_⟩:=
    W.z1686 v X Z first x a step hranks i hi hα hk ho hn hW hcard hv hC
     hX hZ hXZ hfs hx haX hai hhigh hfr hxr
   have hct:(W.z11 v X {first,x,a} route δ).z0.card= nextA.card:=by omega
   have hPexact:((W.z11 v X {first,x,a} route δ).z5 v).card+2=(W.z5 v).card:=by omega
   exact ⟨_,Or.inl ⟨hXY,route,δ,rfl⟩,hQ,hQc,hQv,hQl,hQr,hQct,hct,hPexact,hQp,hQi,hQt⟩
  ·let f0:=z26 (∑ e∈(W.solids Z).erase x ∪ {y},v e)
   let Q:=W.z181 v X Z Y x y {first,x,a} f0
   obtain ⟨hQ,hQc,_,hQl,hQct,hQr,hQcard⟩:=W.z1711 v X Z Y first x x2 x3 a y
    hW hX hZ hY hXZ hXY hZY hfs has hy hset hxx2 hxx3 hx23 hv2 (hv3.trans hv2) hxp hai.2
    hYtwo hyleast hxy hC.clean hanchor hpair
   have hmat:W.z49 {first,x,a}:=by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    ·exact ⟨hfL,X,((W.z8 X _).mp hfs).2⟩
    ·exact ⟨hxL,Z,((W.z8 Z _).mp hxs).2⟩
    ·exact ⟨haL,Y,((W.z8 Y _).mp has).2⟩
   have hfund:=W.z1129 v Z Y x y hW.1 hZ (hC.clean Z hZ) hZY hxs hys hxy
   obtain ⟨hQp,hQi,hQt⟩:=W.z1708 v X Z Y x y {first,x,a} f0
    hW hX hZ hY hXZ hXY hZY hxs hys hmat (z480 _) hfund hC.z33 hC.ice_solid hC.true_water
   have hQv:Q.z7 v w i nextU:=W.z1705 v X Z Y first x a y f0
    step hranks i hi hα hk ho hn hW.1 hv hP hhigh hfL hxL haL hai hfr (by omega) hqr
   have hPeq:=W.z1707 v X Z Y first x a y f0 hfL hxL haL hfp hxp hai hfx
   have hPexact:(Q.z5 v).card+2=(W.z5 v).card:=by
    change (Q.z5 v).card=_ at hPeq; omega
   have hct:Q.z0.card= nextA.card:=by change Q.z0.card+1=_ at hQcard; omega
   exact ⟨Q,Or.inr ⟨hXY,rfl⟩,hQ,hQc,hQv,hQl,hQr,hQct,hct,hPexact,hQp,hQi,hQt⟩
 obtain ⟨Q,hphysical,hQ,hQc,hQv,hQl,hQr,hQct,hQcard,hPeq,hQp,hQi,hQt⟩:=hex
 have hPnext:2*nextA.card < (Q.z5 v).card:=by omega
 have hmax:z10 Q.live.toList v 0 < (5/9:ℝ):=by
  rw [hQl,z89]
  exact (z91 W.live.toList v (fun e => !decide (e∈({first,x,a}:Finset Id)))
   (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he)) 0).trans_lt hC.largest_lt
 obtain ⟨R,hR,hRv,hRc,hRcard,hRl,hRct,hRnil,hmode⟩:=
  Q.z589 v nextA.card w i nextU hQ hQp hQi hQt hQc hQcard hPnext hmax hQv
 exact ⟨first,X,Z,Y,x,x2,x3,a,y,Q,R,hX,hZ,hY,hXZ,hZY,hfirst,hfr,hset,hxx2,hxx3,hx23,hx,hv2,hv3,hxr,hice,hy,hyleast,
  hphysical,hQ,hQc,hQv,hQl,hQr,hQct,hQcard,hPeq,hR,hRv,hRc,hRcard,hRl,hRct,hRnil,hmode⟩
theorem z15.z1132 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hC:W.z15 v A.card .cleanIce)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U)
  (htest:W.z154 v A.card=.threeNoEarly) :
  step.chosen= i∨∃ (R:z1 Id C) (mode:z40),
   (mode=.cleanIce∨mode=.pending)∧
   R.z6 v∧R.z7 v w i nextU∧R.z0.card= nextA.card∧
   R.z15 v nextA.card mode∧R.live⊆W.live∧
   (R.z5 v).card+2=(W.z5 v).card:=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 obtain ⟨first,X,Z,Y,x,x2,x3,a,y,Q,R,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hQl,_,_,_,hP,
  hR,hRv,_,hRc,hRl,_,_,hmode⟩:=hC.z1714 W v step hranks i hi he hα ho hn hW hcard hv htest
 have hl:R.live⊆W.live:=by rw [hRl,hQl]; exact Finset.sdiff_subset
 have hPR:(R.z5 v).card+2=(W.z5 v).card:=by
  unfold z5; rw [hRl]; exact hP
 refine Or.inr ?_
 rcases hmode with ⟨_,hh⟩ | ⟨_,_,_,hh⟩
 ·exact ⟨R,.cleanIce,Or.inl rfl,hR,hRv,hRc,hh,hl,hPR⟩
 ·exact ⟨R,.pending,Or.inr rfl,hR,hRv,hRc,hh,hl,hPR⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z108.z1080 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (hW:W.z6 v) (hc:W.z0.card= k) (h:W.z108 v k)
  (hsmall:z10 W.live.toList v 0 < (13/27:ℝ)) :
  ∃ Q:z1 Id C,
   z170 v (W.z76 v) Q ((W.z76 v).shortage v)∧
   Q.z6 v∧Q.z62 v k∧Q.WLC v∧
   Q.live= W.live∧Q.z0= W.z0∧
   Q.registry= W.registry ∪ W.live.filter (fun e => ¬ IsPebble v e)∧
   (∀ c∈Q.z0,Q.deficits c=[]):=by
 classical
 let F:=W.z76 v
 obtain ⟨hF,hr,hvals,_,_,_,_⟩:=W.z522 v hW h.z33
 have hclean:F.Clean v:=by intro c hcc; rw [hvals c]; exact h.clean c hcc
 have hm:∀ e∈F.live,v e < (2/3:ℝ):=by
  intro e he
  have hh:=(W.z110 v he).trans_lt hsmall
  linarith
 obtain ⟨Q,ht,hQ,hrQ,hQc,hl,hct,hreg,hpebs,hbal,_,_⟩:=F.z542 v hF hr hclean hm
  (by change 2*W.z0.card≤_; rw [hc]; exact h.pebbles_gt.le)
 have hpQ:(Q.z5 v).card=(W.z5 v).card:=hpebs.symm
 have hmode:Q.z62 v k:=Q.z1648 v hrQ hQc (by rw [hpQ]; exact h.pebbles_gt)
  (fun c hcc => (hbal c hcc).1) (by simpa only [hl] using! hsmall)
 refine ⟨Q,ht,hQ,hmode,?_,hl,hct,hreg.trans (W.z348 v _ (Finset.filter_subset _ _)),
  fun c hcc => (hbal c hcc).2⟩
 intro c hcc
 have hh:=hQc c hcc
 have hw:=hmode.water_lt
 linarith
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
omit [DecidableEq ι] in
theorem z1098 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (htest:W.z154 v k=.smallAnchor) :
  z10 W.live.toList v 0 < (13/27:ℝ):=by
 classical
 unfold z154 at htest
 split_ifs at htest with hs ht hi hz hp hc; try contradiction
 exact hs
theorem z108.z1502 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)} {ell t:ℕ}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (hranks:step.ranks=[0,ell,t]) (i:ι) (hi:i∈A)
  (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hC:W.z108 v A.card)
  (hcard:W.z0.card= A.card) (hv:W.z7 v w i U) :
  step.chosen= i∨
   (∃ R:z1 Id C,
    R.z6 v∧R.z7 v w i U∧R.z0.card= A.card∧
    R.live= W.live∧R.z0= W.z0∧
    ((z170 v (W.z76 v) R ((W.z76 v).shortage v)∧
     R.registry= W.registry ∪ W.live.filter (fun e => ¬ IsPebble v e)∧
     R.z62 v A.card)∨
     (R= W∧R.z39 v A.card (z10 W.live.toList v A.card))))∨
   (∃ (R:z1 Id C) (mode:z40),
    (mode=.cleanIce∨mode=.pending)∧
    R.z6 v∧R.z7 v w i nextU∧R.z0.card= nextA.card∧
    R.z15 v nextA.card mode∧R.live⊆W.live∧
    ((R.z5 v).card+1=(W.z5 v).card∨
     (R.z5 v).card+2=(W.z5 v).card)):=by
 classical
 by_cases he:step.chosen= i
 ·exact Or.inl he
 have hnext:i∈nextA:=by rw [step.next_active]; exact Finset.mem_erase.mpr ⟨Ne.symm he,hi⟩
 have hnp:=Finset.card_pos.mpr ⟨i,hnext⟩
 have hdrop:=step.z46
 have hk:1 < A.card:=by omega
 have hpFail:=step.selection.z343 hranks hk
 have one:(step.chosen= i∨∃ (R:z1 Id C) (mode:z40),
   (mode=.cleanIce∨mode=.pending)∧R.z6 v∧R.z7 v w i nextU∧
   R.z0.card= nextA.card∧R.z15 v nextA.card mode∧R.live⊆W.live∧
   (R.z5 v).card+1=(W.z5 v).card)→
   ∃ (R:z1 Id C) (mode:z40),
    (mode=.cleanIce∨mode=.pending)∧R.z6 v∧R.z7 v w i nextU∧
    R.z0.card= nextA.card∧R.z15 v nextA.card mode∧R.live⊆W.live∧
    ((R.z5 v).card+1=(W.z5 v).card∨
     (R.z5 v).card+2=(W.z5 v).card):=by
  intro hh
  obtain ⟨R,mode,hm,hR,hRv,hRc,hmode,hl,hP⟩:=hh.resolve_left he
  exact ⟨R,mode,hm,hR,hRv,hRc,hmode,hl,Or.inl hP⟩
 have two:(step.chosen= i∨∃ (R:z1 Id C) (mode:z40),
   (mode=.cleanIce∨mode=.pending)∧R.z6 v∧R.z7 v w i nextU∧
   R.z0.card= nextA.card∧R.z15 v nextA.card mode∧R.live⊆W.live∧
   (R.z5 v).card+2=(W.z5 v).card)→
   ∃ (R:z1 Id C) (mode:z40),
    (mode=.cleanIce∨mode=.pending)∧R.z6 v∧R.z7 v w i nextU∧
    R.z0.card= nextA.card∧R.z15 v nextA.card mode∧R.live⊆W.live∧
    ((R.z5 v).card+1=(W.z5 v).card∨
     (R.z5 v).card+2=(W.z5 v).card):=by
  intro hh
  obtain ⟨R,mode,hm,hR,hRv,hRc,hmode,hl,hP⟩:=hh.resolve_left he
  exact ⟨R,mode,hm,hR,hRv,hRc,hmode,hl,Or.inr hP⟩
 cases htest:W.z154 v A.card with
 | smallAnchor =>
   have hs:=W.z1098 v A.card htest
   obtain ⟨R,htrace,hR,hmode,_,hl,hct,hreg,_⟩:=hC.z1080 W v A.card hW hcard hs
   have hRv:R.z7 v w i U:=by intro r; rw [hl]; exact hv r
   exact Or.inr (Or.inl ⟨R,hR,hRv,hct ▸ hcard,hl,hct,Or.inl ⟨htrace,hreg,hmode⟩⟩)
 | twoIce =>
   exact Or.inr (Or.inr (one (z15.z1139 W v step hranks i hi hα ho hn hW hC hcard hv htest)))
 | iceLate =>
   exact Or.inr (Or.inr (two (z15.z963 W v step hranks i hi hα ho hn hW hC hcard hv htest)))
 | sparse =>
   exact Or.inr (Or.inr (two (z15.z666 W v step hranks i hi hα ho hn hW hC hcard hv (Or.inl htest))))
 | twoLate =>
   exact Or.inr (Or.inr (two (z15.z666 W v step hranks i hi hα ho hn hW hC hcard hv (Or.inr htest))))
 | threeNoEarly =>
   exact Or.inr (Or.inr (two (z15.z1132 W v step hranks i hi hα ho hn hW hC hcard hv htest)))
 | critical =>
   have hI:=hC.z915 W v w α i A U hi hα hW hcard hv hpFail htest
   exact Or.inr (Or.inl ⟨W,hW,hv,hcard,rfl,rfl,Or.inr ⟨rfl,hI⟩⟩)
theorem z132.seed (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z6 v) (hv:W.z7 v w i U)
  (h:W.z132 v A.card)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  W.z32 v A.card (z10 W.live.toList v A.card):=
 W.z828 v w α i A U hi hα hW hv h.clean h.representation
  h.min_two h.pebbles_gt h.water_lt hf
end z1
end MM
end
section
universe u v s
namespace MM
variable [G₀:z1154]
variable {ι:Type s} [DecidableEq ι] {m:ℕ}
def z252 (C:Type v) [DecidableEq C]
  (w:z9 ι (Fin m)) (i:ι) (A:Finset ι) (U:Finset (Fin m)):Prop:=
 z286.{u} C w i A U∨z161.{u} w i A U∨
  z147.{u} w i A U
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
lemma phaseFive :
  regime C w i A U 5↔ z252.{0} C w i A U:=by
 rw [regime,(phases _ _ _ _ _).choose_spec]
 simp only [show (5:ℕ)≠0 by decide,show (5:ℕ)≠1 by decide,show (5:ℕ)≠2 by decide,
  show (5:ℕ)≠3 by decide,show (5:ℕ)≠4 by decide,show (5:ℕ)≠6 by decide,
  false_and,true_and,false_or,or_false]
 exact or_congr stageEquiv (or_congr canonEq (denseEq w i A U))
lemma beforeEq :
  (phaseTests w.weight A U).choose 0↔ ¬z124 w (fun _ => 1) A U:=by
 rw [(phaseTests _ _ _).choose_spec]
 simp [z124,z41,z36,z9.toValuation,
  z23,z109,z22,z17]
lemma historyEq :
  (phaseTests w.weight A U).choose 1↔ z116 w (fun _ => 1) A U:=by
 rw [(phaseTests _ _ _).choose_spec]
 simp [z116,z29,z17]
end MM
namespace MM
open z1 Finset
variable [G₀:z1154] {n m:ℕ} {C:Type} [DecidableEq C]
  {w:z9 (Fin n) (Fin m)} {i:Fin n}
  {A:Finset (Fin n)} {U:Finset (Fin m)}

lemma phaseZero :
  regime C w i A U 0↔ z286.{0} C w i A U:=by
 rw [regime,(phases _ _ _ _ _).choose_spec]
 simp only [show (0:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (0:ℕ)≠3 by decide,
  show (0:ℕ)≠4 by decide,show (0:ℕ)≠5 by decide,show (0:ℕ)≠6 by decide,
  false_and,true_and,false_or,or_false]
 exact stageEquiv
lemma phaseTwo :
  regime C w i A U 2↔ z147.{0} w i A U:=by
 rw [regime,(phases _ _ _ _ _).choose_spec]
 simp only [show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,show (2:ℕ)≠3 by decide,
  show (2:ℕ)≠4 by decide,show (2:ℕ)≠5 by decide,show (2:ℕ)≠6 by decide,
  false_and,true_and,false_or,or_false]
 exact denseEq w i A U
lemma pairEq :
  (phaseTests w.weight A U).choose 2↔ z41 A.toList (z17 U)
   (z36 w (fun _ => 1)) (z23 A.card):=by
 rw [(phaseTests _ _ _).choose_spec]
 simp [z41,z36,z9.toValuation,z23,z22,z17]
end MM

open MM MM.z1
theorem OMA.solution : OMA.R_g_mms_universal_constant_R2_H2_R1_H1_R1.H3 := by
 intro n m eps he hs x ho hn C dc A U i a r hi ha hm k L V l
 letI inst:z1154:=⟨eps,he,hs⟩
 let w:z9 (Fin n) (Fin m):=⟨x⟩
 have ord:z14 w:=fun i _ _ hij => ho i hij
 have move:=(choices w A U a r).mp hm
 let step:=z1565 (fun _ => ∅) move
 intro X Y hS hT before hist h0
 have hn':∀ g∈U,0≤ w.weight i g:=fun g _ => hn i g
 change regime C w i A U 5 at h0
 change regime C w i (A.erase a) V 5
 rw [phaseFive] at h0 ⊢
 rcases h0 with cert|can|den
 case inr.inl => exact Or.inr (Or.inl (can.z134 step i hi ha rfl ord hn'))
 case inr.inr => exact Or.inr (Or.inr (den.z134 step i hi ha rfl ord hn'))
 have hs0:regime C w i A U 0:=phaseZero.mpr cert
 have short (hr:(r=[0]∨r=[k-1,k]∨r=[2*k-2,2*k-1,2*k])∨
   (∃ h,r=[0,h]∧(phaseTests x A U).choose 2)) :
   z252.{0} C w i (A.erase a) V:=by
  have hx:regime C w i (A.erase a) V 0:=hS hist hr hs0
  exact Or.inl (phaseZero.mp hx)
 rcases move.z1110 with ⟨rule,hr,hranks⟩ | ⟨j,hj,hp⟩ | ⟨s,t,hr,hp⟩ | hb
 ·apply short
  left
  cases rule with
  | r0 => exact Or.inl hranks
  | r1 => exact Or.inr (Or.inl hranks)
  | r2 => exact Or.inr (Or.inr hranks)
  | r3 => exact (hr rfl).elim
 ·exact short (Or.inr ⟨j,hj,pairEq.mpr hp⟩)
 case inr.inr.inr => exact ((beforeEq.mp before) hb).elim
 have ordinary {Id:Type} [LinearOrder Id] (W:z1 Id C) (v:Id→ ℝ)
   (hW:W.z6 v) (hc:W.z0.card=A.card) (hv:W.z7 v w i U)
   (ht:(W.z45 v k∨(∃ g,W.z32 v k g)∨W.z62 v k)∨∃ g,W.z39 v k g) :
   z252.{0} C w i (A.erase a) V:=by
  have hq:(realizable inst.eps C k (w.weight i) U).choose
    (fun p => (p 2 k 0∨(∃ γ,p 3 k γ)∨p 6 k 0)∨(∃ γ,p 4 k γ)):=by
   rw [profileEq C w i A U]
   refine ⟨Id,inferInstance,W,v,hW,hc,hv,?_⟩
   simp only [mark2,mark3,mark6,mark4]
   exact ht
  have hy:regime C w i (A.erase a) V 0∨regime C w i A U 2:=hT ⟨s,t,hr⟩ hq
  rw [phaseZero,phaseTwo] at hy
  rcases hy with ht | hd
  ·exact Or.inl ht
  ·exact Or.inr (Or.inr (hd.z134 step i hi ha rfl ord hn'))
 obtain ⟨Id,o,W,v,mode,hW,hv,hc,h⟩:=cert
 letI:=o
 have equality
   (he:W.z177 v A.card∨
    (∃γ,W.z178 v A.card γ)∨W.z142 v A.card) :
   z252.{0} C w i (A.erase a) V:=by
  let Q:=W.canonicalize v (Finset.card_pos.mpr ⟨i,hi⟩)
  obtain ⟨hQ,hCan,hQV,_⟩:=W.z1106 v w (fun _ => 1) i A U hi rfl hW hc hv he hp
  have current:z161.{0} w i A U:=
   z161.z456 w i A U Q (z30 v) rfl hQ hCan hQV
  exact Or.inr (Or.inl (current.z134 step i hi ha rfl ord hn'))
 cases mode with
 | deficitOrigin => exact ordinary W v hW hc hv (.inl (.inl h))
 | cleanOrigin g => exact ordinary W v hW hc hv (.inl (.inr (.inl ⟨g,h⟩)))
 | critical g => exact ordinary W v hW hc hv (.inr ⟨g,h⟩)
 | z59 => exact ordinary W v hW hc hv (.inl (.inr (.inr h)))
 | equalityDeficit => exact equality (.inl h)
 | equalityCleanOrigin g => exact equality (.inr (.inl ⟨g,h⟩))
 | equalityClean => exact equality (.inr (.inr h))
 | pending =>
  have hd:=z132.seed W v w (fun _ => 1) i A U hi rfl hW hv h hp
  exact ordinary W v hW hc hv (.inl (.inr (.inl ⟨_,hd⟩)))
 | cleanIce =>
  rcases z108.z1502 W v step hr i hi rfl ord hn' hW h hc hv with heq | hOut
  ·exact (ha heq).elim
  rcases hOut with ⟨R,hR,hRV,hRC,_,_,hMode⟩ | ⟨R,nm,_,hR,hRV,hRC,hRT,_,_⟩
  ·rcases hMode with ⟨_,_,hF⟩ | ⟨_,hI⟩
   ·exact ordinary R v hR hRC hRV (.inl (.inr (.inr hF)))
   ·exact ordinary R v hR hRC hRV (.inr ⟨_,hI⟩)
  ·exact Or.inl ⟨Id,o,R,v,nm,hR,hRV,hRC,hRT⟩

