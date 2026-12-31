import OMAReductions.R_g_mms_universal_constant_R2_H2_R1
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
theorem z1722 {k:Nat} (hk:0 < k) :
  z99 k k= z109 k:=by
 have hmax:max (k+1) (2*k)=2*k:=by omega
 simp [z99,z109,hmax]
theorem z347 {k:Nat} (hk:0 < k) (rule:z31) :
  (z12 k rule).Nodup:=by
 cases rule <;> simp [z12,List.nodup_cons]
 all_goals omega
theorem z1029 {h:Nat} (hh:0 < h):(z23 h).Nodup:=by
 simp [z23,List.nodup_cons]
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
theorem z168.z1316
  {active:List Agent} {U:List G} {eligible:Agent→ List G→ Prop}
  (h:z168 active U eligible .failure) :
  active≠[]∧
   ¬ z41 active U eligible
    (bagRanks active.length (z261 U.length active.length)):=by
 cases h with
 | bagFailure hn _ _ _ hnone => exact ⟨hn,hnone _ (Nat.le_refl _)⟩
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
theorem z1510 [DecidableEq ι]
  (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) (ranks:List ℕ) :
  z41 A.toList (z17 U) (z36 w α) ranks↔
   ∃ a∈A,(7 / 9:ℝ)*α a≤ w.toValuation.val a (z27 U ranks):=by
 simp [z41,z36,z27]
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
theorem z93.z1317 [DecidableEq ι]
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)}
  (h:z93 w α A U .failure) :
  A.Nonempty∧∀ a∈A,
   w.toValuation.val a (z27 U (bagRanks A.card (U.card - 3*A.card))) <
    (7 / 9:ℝ)*α a:=by
 have hp:=((z174 w α A U _).mp h).z1316
 constructor
 ·apply Finset.nonempty_iff_ne_empty.mpr
  intro hA
  exact hp.1 (by simp [hA])
 ·intro a ha
  apply lt_of_not_ge
  intro he
  apply hp.2
  refine ⟨a,by simpa using! ha,?_⟩
  simpa [z36,z27,z261] using! he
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
theorem z295 (step:z19 w α A U bundles nextA nextU nextBundles) :
  step.chosen∉nextA:=by simp [step.next_active]
theorem z883
  (step:z19 w α A U bundles nextA nextU nextBundles) :
  nextBundles step.chosen= z27 U step.ranks:=by
 simp [step.next_bundles]
theorem z1509
  (step:z19 w α A U bundles nextA nextU nextBundles)
  {a:ι} (ha:a≠step.chosen):nextBundles a= bundles a:=by
 simp [step.next_bundles,ha]
theorem z306
  (step:z19 w α A U bundles nextA nextU nextBundles) :
  (7 / 9:ℝ)*α step.chosen≤ w.toValuation.val step.chosen (nextBundles step.chosen):=by
 simpa only [step.z883] using! step.selection.z232.2.2
end z19
end MM
namespace MM
private theorem z1568 {G:Type*} (U:List G) {h:ℕ}
  (hh:U.length≤ h):z22 U (z23 h)= z22 U [0]:=by
 cases h0:U[0]? <;> simp [z22,z23,h0,List.getElem?_eq_none hh]
private theorem z1571 {G:Type*} (U:List G) (k:ℕ) {h:ℕ}
  (hh:U.length≤ h):z22 U (z99 k h)= z22 U [0]:=by
 have hh':U.length≤ max (h+1) (2*k):=by omega
 cases h0:U[0]? <;>
  simp [z22,z99,h0,List.getElem?_eq_none hh,List.getElem?_eq_none hh']
private theorem z930 (P:ℕ→ Prop) (k n:ℕ)
  (hk:P k) (hb:∀ j,P j→ j < n) :
  ∃ h,k≤ h∧P h∧∀ j,h < j→ ¬ P j:=by
 classical
 refine ⟨Nat.findGreatest P n,Nat.le_findGreatest (Nat.le_of_lt (hb k hk)) hk,
  Nat.findGreatest_spec (Nat.le_of_lt (hb k hk)) hk,?_⟩
 intro j hj hP
 exact (Nat.not_lt_of_ge (Nat.le_findGreatest (Nat.le_of_lt (hb j hP)) hP)) hj
theorem z1169 {Agent G:Type*} (active:List Agent) (U:List G)
  (eligible:Agent→ List G→ Prop) (hne:active≠[])
  (hmono:z41 active U eligible [0]→
   z41 active U eligible (z23 active.length)) :
  ∃ outcome,z168 active U eligible outcome:=by
 classical
 let F:=z41 active U eligible
 have hk:0 < active.length:=List.length_pos_iff.mpr hne
 by_cases hp:F (z23 active.length)
 ·by_cases h0:F (z12 active.length .r0)
  ·obtain ⟨a,ha,he⟩:=h0
   exact ⟨_,.pairReduction .r0 a hp (Or.inl rfl) (by simp) (by simp) ha he⟩
  ·by_cases h1:F (z12 active.length .r1)
   ·obtain ⟨a,ha,he⟩:=h1
    exact ⟨_,.pairReduction .r1 a hp (Or.inr (Or.inl rfl))
     (fun _ => h0) (by simp) ha he⟩
   ·by_cases h2:F (z12 active.length .r2)
    ·obtain ⟨a,ha,he⟩:=h2
     exact ⟨_,.pairReduction .r2 a hp (Or.inr (Or.inr rfl))
      (fun _ => h0) (fun _ => h1) ha he⟩
    ·obtain ⟨h,hkh,hF,hmax⟩:=z930
      (fun j => F (z23 j)) active.length U.length hp (by
       intro j hj
       by_contra hjn
       have heq:=z1568 U (Nat.le_of_not_gt hjn)
       exact h0 (by simpa only [F,z41,z12,heq] using! hj))
     obtain ⟨a,ha,he⟩:=hF
     refine ⟨_,.pairOrdinary h a hp ?_ ⟨hkh,⟨a,ha,he⟩,hmax⟩ ha he⟩
     intro rule hr
     rcases hr with rfl | rfl | rfl <;> assumption
 ·by_cases ht:F (z109 active.length)
  ·by_cases h2:F (z12 active.length .r2)
   ·obtain ⟨a,ha,he⟩:=h2
    exact ⟨_,.tripleReduction a hp ht ha he⟩
   ·have hbase:F (z99 active.length active.length):=by
     simpa only [z1722 hk] using! ht
    obtain ⟨h,hkh,hF,hmax⟩:=z930
     (fun j => F (z99 active.length j)) active.length U.length hbase (by
      intro j hj
      by_contra hjn
      have heq:=z1571 U active.length (Nat.le_of_not_gt hjn)
      exact hp (hmono (by simpa only [F,z41,heq] using! hj)))
    obtain ⟨a,ha,he⟩:=hF
    exact ⟨_,.tripleOrdinary h a hp ht h2 ⟨hkh,⟨a,ha,he⟩,hmax⟩ ha he⟩
  ·by_cases h3:F (z12 active.length .r3)
   ·obtain ⟨a,ha,he⟩:=h3
    exact ⟨_,.bagReduction a hp ht ha he⟩
   ·by_cases hf:∃ t,t≤ z261 U.length active.length∧F (bagRanks active.length t)
    ·have hs:=Nat.find_spec hf
     obtain ⟨a,ha,he⟩:=hs.2
     refine ⟨_,.bagOrdinary (Nat.find hf) a hp ht h3
      ⟨hs.1,⟨a,ha,he⟩,?_⟩ ha he⟩
     intro s hst hFs
     exact Nat.find_min hf hst ⟨Nat.le_trans (Nat.le_of_lt hst) hs.1,hFs⟩
    ·refine ⟨_,.bagFailure hne hp ht h3 ?_⟩
     intro t ht hF
     exact hf ⟨t,ht,hF⟩
end MM
namespace MM
variable {ι:Type*} {m:ℕ} [DecidableEq ι]
theorem z1572 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) (hA:A.Nonempty)
  (hn:∀ a∈A,∀ g∈U,0≤ w.weight a g) :
  ∃ outcome,z93 w α A U outcome:=by
 obtain ⟨outcome,hs⟩:=z1169 A.toList (z17 U)
  (z36 w α) (by simpa using! hA.ne_empty) (by
   intro h
   obtain ⟨a,ha,he⟩:=h
   refine ⟨a,ha,le_trans he ?_⟩
   change w.toValuation.val a (z27 U [0])≤
    w.toValuation.val a (z27 U (z23 A.toList.length))
   simp only [z9.toValuation]
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·intro g hg
    obtain ⟨r,hr,hrlookup⟩:=(z411 U [0] g).mp hg
    apply (z411 U _ g).mpr
    exact ⟨r,by simpa [z23] using! Or.inl (by simpa using! hr),hrlookup⟩
   ·intro g hg _
    exact hn a (by simpa using! ha) g (z459 U _ hg))
 exact ⟨outcome,(z174 w α A U _).mpr hs⟩
inductive z97 (w:z9 ι (Fin m)) (α:ι→ ℝ) :
  Finset ι→ Finset (Fin m)→ z13 ι (Fin m)→
  Finset ι→ Finset (Fin m)→ z13 ι (Fin m)→ ℕ→ Prop where
 | nil (A U b):z97 w α A U b A U b 0
 | cons {A U b nextA nextU nextB finalA finalU finalB n}
   (step:z19 w α A U b nextA nextU nextB)
   (rest:z97 w α nextA nextU nextB finalA finalU finalB n) :
   z97 w α A U b finalA finalU finalB (n+1)
def z864 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 A=∅∨z93 w α A U .failure
def z112 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) (b:z13 ι (Fin m))
  (finalA:Finset ι) (finalU:Finset (Fin m)) (finalB:z13 ι (Fin m))
  (n:ℕ):Prop:=
 z97 w α A U b finalA finalU finalB n∧z864 w α finalA finalU
namespace z97
variable {w:z9 ι (Fin m)} {α:ι→ ℝ}
 {A finalA:Finset ι} {U finalU:Finset (Fin m)}
 {b finalB:z13 ι (Fin m)} {n:ℕ}
theorem z1158 (run:z97 w α A U b finalA finalU finalB n) :
  finalA.card+n= A.card:=by
 induction run with
 | nil => simp
 | cons step _ ih => have:=step.z46; omega
theorem z245 (run:z97 w α A U b finalA finalU finalB n):n≤ A.card:=by
 have:=run.z1158
 omega
theorem z194 (run:z97 w α A U b finalA finalU finalB n):finalA⊆A:=by
 induction run with
 | nil => exact Finset.Subset.refl _
 | cons step _ ih => exact ih.trans (by rw [step.next_active]; exact Finset.erase_subset _ _)
theorem append (run:z97 w α A U b finalA finalU finalB n)
  {lastA:Finset ι} {lastU:Finset (Fin m)} {lastB:z13 ι (Fin m)} {q:ℕ}
  (tail:z97 w α finalA finalU finalB lastA lastU lastB q) :
  z97 w α A U b lastA lastU lastB (n+q):=by
 induction run with
 | nil => simpa using! tail
 | cons step _ ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using! z97.cons step (ih tail)
theorem z555 (run:z97 w α A U b finalA finalU finalB n):finalU⊆U:=by
 induction run with
 | nil => exact Finset.Subset.refl _
 | cons step _ ih => exact ih.trans (by rw [step.next_goods]; exact Finset.sdiff_subset)
theorem z297 (run:z97 w α A U b finalA finalU finalB n)
  {i:ι} (hi:i∉A):finalB i= b i:=by
 induction run with
 | nil => rfl
 | cons step rest ih =>
  have hne:i≠step.chosen:=fun heq => hi (heq ▸ step.selection.z232.1)
  apply Eq.trans (ih ?_) (step.z1509 hne)
  intro h
  rw [step.next_active] at h
  exact hi (Finset.mem_of_mem_erase h)
end z97
theorem z544 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) (b:z13 ι (Fin m))
  (hn:∀ a∈A,∀ g∈U,0≤ w.weight a g) :
  ∃ finalA finalU finalB n,z112 w α A U b finalA finalU finalB n∧n≤ A.card:=by
 classical
 by_cases hA:A=∅
 ·exact ⟨A,U,b,0,⟨.nil A U b,Or.inl hA⟩,Nat.zero_le _⟩
 ·obtain ⟨outcome,hs⟩:=z1572 w α A U
   (Finset.nonempty_iff_ne_empty.mpr hA) hn
  cases outcome with
  | failure => exact ⟨A,U,b,0,⟨.nil A U b,Or.inr hs⟩,Nat.zero_le _⟩
  | allocate a ranks =>
   let step:=z1565 b hs
   obtain ⟨fA,fU,fB,n,hrun,_⟩:=z544 w α
    (A.erase a) (U \ z27 U ranks)
    (Function.update b a (z27 U ranks)) (by
     intro j hj g hg
     exact hn j (Finset.mem_of_mem_erase hj) g (Finset.mem_sdiff.mp hg).1)
   have hrun':=z97.cons step hrun.1
   exact ⟨fA,fU,fB,n+1,⟨hrun',hrun.2⟩,hrun'.z245⟩
termination_by A.card
decreasing_by
 have:=Finset.card_erase_add_one hs.z232.1
 omega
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
theorem z1399 (value:Id→ ℝ) (ids:List Id)
  (h:(ids.map value).Pairwise (·≥·)) :
  (z4 value ids).map value= ids.map value:=by
 apply List.Perm.eq_of_pairwise' (z337 value ids) h
 exact (z213 value ids).map value
theorem z1632 (ids:List Id) (value:Id→ ℝ)
  (h:(ids.map value).Pairwise (·≥·)) (rank:ℕ) :
  z10 ids value rank= z29 ids value rank:=by
 simp only [z10,z501,
  z1399 value ids h]
omit [LinearOrder Id] in
theorem z1731 (ids:List Id) (value:Id→ ℝ)
  (h:Antitone (z29 ids value)):(ids.map value).Pairwise (·≥·):=by
 apply List.pairwise_map.mpr
 apply List.pairwise_iff_getElem.mpr
 intro i j hi hj hij
 have hv:=h hij.le
 simpa only [z29,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
  Option.map_some,Option.getD_some] using! hv
theorem z820 (ids:List Id) (value:Id→ ℝ)
  (h:Antitone (z29 ids value)) (rank:ℕ) :
  z10 ids value rank= z29 ids value rank:=
 z1632 ids value
  (z1731 ids value h) rank
@[simp] theorem z1635 (ids:List Id) (value:Id→ ℝ)
  {rank:ℕ} (h:ids.length≤ rank):z10 ids value rank=0:=by
 apply z502
 simpa only [z85] using! h
theorem z1633 {Other:Type*} [LinearOrder Other]
  (ids:List Id) (other:List Other) (value:Id→ ℝ) (otherValue:Other→ ℝ)
  (hp:(ids.map value).Perm (other.map otherValue)) (rank:ℕ) :
  z10 ids value rank= z10 other otherValue rank:=by
 have hv:(z4 value ids).map value=
   (z4 otherValue other).map otherValue:=by
  apply List.Perm.eq_of_pairwise' (z337 value ids)
   (z337 otherValue other)
  exact ((z213 value ids).map value).trans
   (hp.trans ((z213 otherValue other).map otherValue).symm)
 simp only [z10,z501,hv]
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
theorem z550 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (S:Finset Id) (hY:Y∈W.z0) (hXY:X≠Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).deficits Y=
   z34 (W.deficits Y)
    (W.z3 v Y+
     (W.fluid X+(∑ e∈W.solids X \ S,v e) - ∑ e∈W.solids Y ∩ S,v e)):=by
 rw [W.z195 v X S _ _ Y (Finset.mem_erase.mpr ⟨Ne.symm hXY,hY⟩),
  W.z1137 v X Y S]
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
theorem z441 (W:z1 Id C) (v:Id→ ℝ)
  (X Y c:C) (S:Finset Id) (hcY:c≠Y) :
  (W.z11 v X S (fun _ => Y) (z21 (W.fluid X) Y)).fluid c=
   W.fluid c:=by
 simp [z444,z21,hcY]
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
theorem z407 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C) {e:Id} (he:e∈Z) :
  (W.z106 Z route).location e= some (route e):=by simp [z106,he]
omit [DecidableEq C] in
theorem z507 (W:z1 Id C) (Z:Finset Id)
  (route:Id→ C) {e:Id} (he:e∉Z) :
  (W.z106 Z route).location e= W.location e:=by simp [z106,he]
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
theorem z1697 (W:z1 Id C) (v:Id→ ℝ)
  (Z:Finset Id) (route:Id→ C) (hZ:∀ e∈Z,v e=0) :
  (∑ e∈(W.z106 Z route).registry,v e)=∑ e∈W.registry,v e:=by
 apply z1116
 intro e hv
 have he:e∉Z:=fun h => hv (hZ e h)
 simp [z678,he]
omit [DecidableEq C] in
theorem z1481 (W:z1 Id C) (v:Id→ ℝ)
  (Z:Finset Id) (route:Id→ C) (hW:W.z28 v)
  (hZ:∀ e∈Z,v e=0) (hr:∀ e∈Z,route e∈W.z0) :
  (W.z106 Z route).z28 v:=by
 refine ⟨?_,?_,hW.z43,?_⟩
 ·intro e he
  rcases Finset.mem_union.mp he with he | he
  ·exact hW.value_nonneg e he
  ·exact (hZ e he).ge
 ·intro e he c hl
  by_cases heZ:e∈Z
  ·have hrc:route e= c:=Option.some.inj
    ((W.z407 Z route heZ).symm.trans hl)
   exact hrc ▸ hr e heZ
  ·have heL:=(Finset.mem_union.mp he).resolve_right heZ
   have hec:=(W.z507 Z route heZ).symm.trans hl
   exact hW.location_mem e heL c hec
 ·rw [z625,z748,W.z1697 v Z route hZ]
  exact hW.fluid_sum_eq
theorem z1151 (W:z1 Id C) (v:Id→ ℝ)
  (Z:Finset Id) (route:Id→ C) (hW:W.z6 v)
  (hZ:∀ e∈Z,v e=0) (hr:∀ e∈Z,route e∈W.z0) :
  (W.z106 Z route).z6 v:=by
 refine ⟨W.z1481 v Z route hW.1 hZ hr,?_⟩
 intro c hc
 rw [z491,W.z622 v Z route hZ]
 exact hW.2 c hc
omit [DecidableEq C] in
theorem z1540 (W:z1 Id C) (v:Id→ ℝ)
  (Z:Finset Id) (route:Id→ C) (hZ:∀ e∈Z,v e=0) {e:Id} (he:0 < v e) :
  (e∈(W.z106 Z route).live↔ e∈W.live)∧
  (W.z106 Z route).location e= W.location e:=by
 have hn:e∉Z:=fun h => (ne_of_gt he) (hZ e h)
 exact ⟨by simp [hn],W.z507 Z route hn⟩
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
omit [DecidableEq Id] in
theorem z1087 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) (c:C) :
  (W.z69 count route).solids c=
   ((W.solids c).disjSum ((Finset.range count).filter (fun n => route n= c))).map
    toLex.toEmbedding:=by
 ext e
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e => simp [z8,z69]
  | inr n => simp [z8,z69]
omit [DecidableEq Id] [DecidableEq C] in
theorem z1056 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  (W.z69 count route).registry=
   (W.registry.disjSum (∅:Finset ℕ)).map toLex.toEmbedding:=by
 ext e
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e => simp [z54,z69]
  | inr n => simp [z54,z69]
omit [DecidableEq Id] in
theorem z621 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (route:ℕ→ C) (c:C) :
  (W.z69 count route).z3 (z30 v) c=
   W.z3 v c:=by
 unfold z3
 rw [z937,z1087,Finset.sum_map,Finset.sum_disjSum]
 simp [z30,z166]
omit [DecidableEq Id] [DecidableEq C] in
theorem z1480 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (route:ℕ→ C) (hW:W.z28 v)
  (hr:∀ n < count,route n∈W.z0) :
  (W.z69 count route).z28 (z30 v):=by
 refine ⟨?_,?_,hW.z43,?_⟩
 ·intro e he
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e => exact hW.value_nonneg e (by simpa [z69] using! he)
   | inr n => exact le_rfl
 ·intro e he c hl
  induction e using Lex.rec with | h e =>
   cases e with
   | inl e => exact hW.location_mem e (by simpa [z69] using! he) c hl
   | inr n =>
    have hn:n < count:=by simpa [z69] using! he
    have hrc:route n= c:=Option.some.inj hl
    exact hrc ▸ hr n hn
 ·rw [z1056,Finset.sum_map,Finset.sum_disjSum]
  simpa [z30,z166,z69] using! hW.fluid_sum_eq
omit [DecidableEq Id] in
theorem z1149 (W:z1 Id C) (v:Id→ ℝ)
  (count:ℕ) (route:ℕ→ C) (hW:W.z6 v)
  (hr:∀ n < count,route n∈W.z0) :
  (W.z69 count route).z6 (z30 v):=by
 refine ⟨W.z1480 v count route hW.1 hr,?_⟩
 intro c hc
 rw [z490,W.z621 v count route]
 exact hW.2 c hc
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
omit [DecidableEq Id] [DecidableEq C] in
theorem z878 (W:z1 Id C) (count:ℕ) (route:ℕ→ C) :
  (W.z69 count route).live.card= W.live.card+count:=by
 simp [z69]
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
noncomputable def z138 (W:z1 Id C) (v:Id→ ℝ) (n:ℕ) (c:C) :
  z1 (Id ⊕ₗ ℕ) C:=
 let P:=W.z69 (n - W.live.card) (fun _ => c)
 P.z106 ((P.z250 (z30 v) n).filter (fun e => z30 v e=0))
  (fun _ => c)
omit [DecidableEq C] in
theorem z364 (W:z1 Id C) (v:Id→ ℝ) (n:ℕ) (c:C) :
  (W.z138 v n c).live=(W.z69 (n - W.live.card) (fun _ => c)).live:=by
 apply z565
 exact Finset.Subset.trans (Finset.filter_subset _ _) (z671 _ _ _)
omit [DecidableEq C] in
@[simp] theorem z1765 (W:z1 Id C) (v:Id→ ℝ) (n:ℕ) (c:C) :
  (W.z138 v n c).z0= W.z0:=rfl
omit [DecidableEq C] in
@[simp] theorem z1803 (W:z1 Id C) (v:Id→ ℝ) (n:ℕ) (c:C) :
  (W.z138 v n c).fluid= W.fluid:=rfl
omit [DecidableEq C] in
@[simp] theorem z1781 (W:z1 Id C) (v:Id→ ℝ) (n:ℕ) (c:C) :
  (W.z138 v n c).deficits= W.deficits:=rfl
theorem z1734 (W:z1 Id C) (v:Id→ ℝ) (n:ℕ) (c:C)
  (hW:W.z6 v) (hc:c∈W.z0) :
  (W.z138 v n c).z6 (z30 v):=by
 apply z1151
 ·exact W.z1149 v _ _ hW (fun _ _ => hc)
 ·intro e he
  exact (Finset.mem_filter.mp he).2
 ·intro _ _
  exact hc
theorem z1219 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (c d:C) :
  (W.z138 v n c).z3 (z30 v) d= W.z3 v d:=by
 unfold z138
 rw [z622 _ _ _ _ (fun _ he => (Finset.mem_filter.mp he).2),
  z621]
omit [DecidableEq C] in
theorem z1546 {ι:Type*} {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) (n:ℕ) (c:C)
  {w:z9 ι (Fin m)} {i:ι} {U:Finset (Fin m)}
  (hn:∀ e∈W.live,0≤ v e) (hv:W.z7 v w i U) :
  (W.z138 v n c).z7 (z30 v) w i U:=by
 intro rank
 rw [z364,W.z686 v _ _ hn]
 exact hv rank
omit [DecidableEq C] in
theorem z879 (W:z1 Id C) (v:Id→ ℝ) (n:ℕ) (c:C) :
  (W.z138 v n c).live.card= max W.live.card n:=by
 rw [z364,z878]
 omega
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
def z229 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop:=
 ((W.z5 v).card≤3*k∧W.WLC v)∨
 (3*k < (W.z5 v).card∧W.Clean v)∨
 (3*k < (W.z5 v).card∧∃ kind,W.z58 v kind)∨
 W.PreCritical v k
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
theorem z1342 (W:z1 Id C) (v:Id→ ℝ)
  (C₀ Y:C) (q t:Id) (hYC:Y≠C₀)
  (hq:q∈W.solids C₀) (ht:t∈W.solids Y) :
  (W.z72 v C₀ q t).z3 v Y=
   W.z3 v Y+(v q - v t):=by
 simp only [z72,((z8 W Y t).mp ht).2,if_neg hYC,
  z254]
 rw [W.z262 v C₀ Y {q} {t} 0 (Ne.symm hYC)
  (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_subset_iff.mpr ht)]
 simp only [Finset.sum_singleton]
 ring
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
omit [DecidableEq Id] in
theorem z715 (W:z1 Id C) (v:Id→ ℝ) (c:C) :
  W.z3 v c=(∑ e∈W.pebbles v c,v e)+W.water v c:=by
 classical
 rw [z3,water,pebbles]
 have hh:=Finset.sum_filter_add_sum_filter_not (W.solids c) (IsPebble v) v
 linarith
omit [DecidableEq Id] in
theorem z1732 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) {c:C} (hc:c∈W.z0):0≤ W.water v c:=by
 classical
 exact add_nonneg (hW.z43 c hc) (Finset.sum_nonneg (fun e he =>
  hW.value_nonneg e ((W.z8 c e).mp (Finset.mem_filter.mp he).1).1))
omit [DecidableEq Id] in
theorem z1142 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (c:C):W.water v c≤ W.z3 v c:=by
 rw [W.z715 v c]
 have hh:0≤∑ e∈W.pebbles v c,v e:=Finset.sum_nonneg (fun e he =>
  hW.value_nonneg e ((W.z8 c e).mp ((W.z16 v c e).mp he).1).1)
 linarith
omit [DecidableEq Id] [DecidableEq C] in
theorem z49.z808 (W:z1 Id C) (h:W.z49 W.live) :
  W.registry=∅:=by
 apply Finset.eq_empty_iff_forall_notMem.mpr
 intro e he
 obtain ⟨hl,hn⟩:=(W.z54 e).mp he
 obtain ⟨_,c,hc⟩:=h e hl
 rw [hc] at hn
 contradiction
omit [DecidableEq Id] [DecidableEq C] in
theorem z49.z641 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (h:W.z49 W.live)
  {c:C} (hc:c∈W.z0):W.fluid c=0:=by
 have hs:(∑ d∈W.z0,W.fluid d)=0:=by
  rw [hW.fluid_sum_eq,h.z808 W,Finset.sum_empty]
 apply le_antisymm _ (hW.z43 c hc)
 calc W.fluid c≤∑ d∈W.z0,W.fluid d:=
  Finset.single_le_sum (fun d hd => hW.z43 d hd) hc
  _=0:=hs
omit [DecidableEq Id] in
theorem z57.z33 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (h:W.z57 v k):W.z56 v:=
 fun e he _ => (h.all_solid e he).2
omit [DecidableEq Id] in
theorem z57.z399 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (h:W.z57 v k) {c:C} (hc:c∈W.z0)
  {δ:ℝ} (hd:δ∈W.deficits c) {q:Id} (hq:q∈W.z5 v) :
  δ < v q - (2/9+W.z18 v):=by
 have hrec:=h.actual c hc
 have hδ:=hrec.1 δ hd
 have hsum:0 < (W.deficits c).sum:=lt_of_lt_of_le hδ
  (List.single_le_sum (fun d hd => le_of_lt (hrec.1 d hd)) δ hd)
 have hcv:W.z3 v c < 1:=by
  rw [hrec.2,z26] at hsum
  have hh:=(lt_max_iff.mp hsum).resolve_left (lt_irrefl _)
  linarith
 obtain ⟨r,hr,hb⟩:=h.minimum ⟨c,hc,hcv⟩
 exact (hb c hc δ hd).trans_le (sub_le_sub_right (hr.2 q hq) _)
omit [DecidableEq Id] in
theorem z1400 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (hW:W.z6 v) (hall:W.z49 W.live) (hc:W.Clean v) :
  W.z57 v k:=by
 have hn:¬ W.z176 v:=by rintro ⟨c,hc',hd⟩; exact (not_lt_of_ge (hc c hc')) hd
 have hnil:∀ c∈W.z0,W.deficits c=[]:=by
  intro c hcc
  apply (z180 (hW.2 c hcc).1).mp
  rw [(hW.2 c hcc).2,(z71 _).mpr (hc c hcc)]
 refine ⟨hall,hW.2,fun c hcc hd => False.elim ((not_lt_of_ge (hc c hcc)) hd),
  fun c hcc hd => False.elim ((not_lt_of_ge (hc c hcc)) hd),fun hd => False.elim (hn hd),
  fun hd => False.elim (hn hd),?_⟩
 intro c hcc δ hd
 rw [hnil c hcc] at hd
 contradiction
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
omit [DecidableEq ι] in
theorem z1507 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) :
  (z266 P hP).z49 (z266 P hP).live:=by
 intro g hg
 exact ⟨hg,z665 P hP g,rfl⟩
theorem z1027 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (v:Fin m→ ℝ)
  (hn:∀ g,0≤ v g) (hval:∀ c,1≤∑ g∈P c,v g) :
  (z266 P hP).z6 v:=by
 refine ⟨⟨fun g _ => hn g,?_,?_,?_⟩,?_⟩
 ·intro g hg c hc
  exact Finset.mem_univ c
 ·intro c hc
  exact le_rfl
 ·simp [z266,registry]
 ·intro c hc
  refine ⟨by simp [z182,z266],?_⟩
  change 0= z26 ((z266 P hP).z3 v c)
  rw [z1218]
  exact
   ((z71 _).mpr (hval c)).symm
theorem z1506 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (v:Fin m→ ℝ)
  (hn:∀ g,0≤ v g) (hval:∀ c,1≤∑ g∈P c,v g) :
  (z266 P hP).z57 v (Fintype.card ι):=by
 apply z1400 _ _ _
  (z1027 P hP v hn hval)
  (z1507 P hP)
 intro c hc
 simpa using! hval c
omit [Fintype ι] [DecidableEq ι] in
theorem z1508 (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (r:ℕ) :
  z10 U.toList (w.weight i) r=
   z29 (z17 U) (w.weight i) r:=by
 have hp:U.toList.Perm (z17 U):=by
  apply List.perm_ext_iff_of_nodup U.nodup_toList (z145 U) |>.mpr
  intro g
  simp [z17]
 rw [z1633 U.toList (z17 U) (w.weight i) (w.weight i) (hp.map _) r]
 exact z820 _ _ (z300 w i U ho hn) r
omit [DecidableEq ι] in
theorem z1505 (P:z13 ι (Fin m))
  (hP:IsAllocation Finset.univ P) (w:z9 ι (Fin m))
  (i:ι) (ho:z14 w) (hn:∀ g,0≤ w.weight i g) :
  (z266 P hP).z7 (w.weight i) w i Finset.univ:=by
 intro r
 exact le_of_eq (z1508 w i Finset.univ ho (fun g _ => hn g) r)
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
theorem z1196 [LinearOrder Id] (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hrep:W.z25 v) (hclean:W.Clean v)
  (hmax:z10 W.live.toList v 0 < (2 / 3:ℝ))
  (hP:2*W.z0.card≤(W.z5 v).card) :
  ∃ V:z1 Id C,
   z170 v W V (W.shortage v)∧V.z6 v∧
   V.z25 v∧V.Clean v∧
   V.live= W.live∧V.z0= W.z0∧V.registry= W.registry∧
   z4 v V.live.toList= z4 v W.live.toList∧
   (W.z5 v).card=(V.z5 v).card∧
   (∀ c∈V.z0,2≤ V.z2 v c∧V.deficits c=[])∧
   ((W.z5 v).card=2*W.z0.card→
    ∀ c∈V.z0,V.z2 v c=2)∧
   (z10 W.live.toList v 0 < (1 / 3:ℝ)→
    ∀ c,V.z3 v c= W.z3 v c):=by
 have hbound:∀ e∈W.live,v e < (2 / 3:ℝ):=
  fun _ he => (W.z110 v he).trans_lt hmax
 obtain ⟨V,ht,hw,hr,hc,hl,hn,hreg,hp,hbal,htwo,hexact⟩:=
  W.z542 v hW hrep hclean hbound hP
 refine ⟨V,ht,hw,hr,hc,hl,hn,hreg,by rw [hl],hp,hbal,htwo,?_⟩
 intro hstrong
 exact hexact (fun _ he => (W.z110 v he).trans_lt hstrong)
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
theorem z442 (W:z1 Id C) (value:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (U:Finset (Fin m)) {k:ℕ} (hk:0 < k) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hv:W.z7 value w i U)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k .r1)))
  {j:ℕ} (hj:k≤ j):z10 W.live.toList value j < (7 / 18:ℝ):=by
 have hf:=z420 w α i U hk .r1 hα hf
 simp only [z12,List.map_cons,List.map_nil,List.sum_cons,
  List.sum_nil,add_zero] at hf
 have hmono:=z300 w i U ho hn
 have h₁:=hmono (show k - 1≤ k by omega)
 have h₂:=hmono hj
 have h₃:=hv j
 linarith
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
theorem z93.z1491
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {i:ι} (hi:i∈A)
  (he:(7 / 9:ℝ)*α i≤
   w.toValuation.val i (z27 U (z12 A.card .r3))) :
  ¬ z93 w α A U .failure:=by
 intro hs
 cases (z174 w α A U _).mp hs with
 | bagFailure _ _ _ hn _ =>
  exact hn ⟨i,by simpa using! hi,by simpa [z36,z27] using! he⟩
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
theorem z1044 {G:Type*} (ids:List G) (k t:ℕ) :
  ∀ g∈z22 ids (bagRanks k t),
   g∈z22 ids (bagRanks k (z261 ids.length k)):=by
 intro g hg
 obtain ⟨r,hr,hlookup⟩:=(z249 ids _ g).mp hg
 apply (z249 ids _ g).mpr
 refine ⟨r,?_,hlookup⟩
 simp only [bagRanks,List.mem_append,List.mem_map,List.mem_range] at hr ⊢
 rcases hr with hr | ⟨s,_,rfl⟩
 ·exact Or.inl hr
 ·exact Or.inr ⟨s,by have:=(List.getElem?_eq_some_iff.mp hlookup).1; unfold z261; omega,rfl⟩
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
theorem z70.z891 (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (hk:0 < k) (hC:W.z70 v) :
  (z22 (z4 v W.live.toList)
   (bagRanks k (W.live.card - 3*k))).toFinset= W.solids ⟨0,hk⟩ ∪ W.registry:=by
 classical
 let ids:=z4 v W.live.toList
 have hn:ids.Nodup:=z38 v W.live.nodup_toList
 ext e
 rw [Finset.mem_union,hC.2.2.2.2 ⟨0,hk⟩,
  z365 _ hn,hC.z1012 W v e]
 rw [List.mem_toFinset,z342 _ _ hn]
 simp only [bagRanks,z109,List.mem_append,List.mem_cons,List.not_mem_nil,
  or_false,List.mem_map,List.mem_range,Nat.add_zero]
 have hem:e∈ids↔ e∈W.live:=by simp [ids]
 have hidx:ids.idxOf e=(z4 v W.live.toList).idxOf e:=rfl
 constructor
 ·rintro ⟨he,hr | ⟨s,hs,hsEq⟩⟩
  ·exact Or.inl ⟨he,by simpa only [eq_comm] using! hr⟩
  ·exact Or.inr ⟨hem.mp he,by omega⟩
 ·rintro (⟨he,hr⟩ | ⟨he,hr⟩)
  ·exact ⟨he,Or.inl (by simpa only [eq_comm] using! hr)⟩
  ·have he':=hem.mpr he
   have hi:=List.idxOf_lt_length_iff.mpr he'
   have hl:ids.length= W.live.card:=by simp [ids]
   exact ⟨he',Or.inr ⟨ids.idxOf e - 3*k,by omega,by omega⟩⟩
theorem z70.z283 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hk:A.card= k)
  (hα:α i=1) (hC:W.z70 v) (hW:W.z28 v)
  (hv:W.z7 v w i U) (hn:∀ g∈U,0≤ w.weight i g) :
  ¬ z93 w α A U .failure:=by
 classical
 intro hs
 have hkpos:0 < k:=hk ▸ Finset.card_pos.mpr ⟨i,hi⟩
 let first:Fin k:=⟨0,hkpos⟩
 let ids:=z4 v W.live.toList
 let ranks:=bagRanks k (W.live.card - 3*k)
 have hdis:Disjoint (W.solids first) W.registry:=by
  apply Finset.disjoint_left.mpr
  intro e he hr
  have he:=(W.z8 first e).mp he
  have hr:=(W.z54 e).mp hr
  simp [he.2] at hr
 have hfirst:first∈W.z0:=by rw [hC.1]; exact Finset.mem_univ _
 have hf:W.fluid first≤∑ e∈W.registry,v e:=by
  rw [← hW.fluid_sum_eq]
  exact Finset.single_le_sum (fun c hc => hW.z43 c hc) hfirst
 have hwle:W.z3 v first≤
   w.toValuation.val i (z27 U ranks):=by
  calc
   W.z3 v first≤(∑ e∈W.solids first,v e)+∑ e∈W.registry,v e:=by
    unfold z3
    linarith
   _=∑ e∈W.solids first ∪ W.registry,v e:=(Finset.sum_union hdis).symm
   _=∑ e∈(z22 ids ranks).toFinset,v e:=by
    rw [hC.z891 W v hkpos]
   _=(ranks.map (z10 W.live.toList v)).sum:=
    z696 ids v ranks (z38 v W.live.nodup_toList)
     (z385 hkpos _)
   _≤ w.toValuation.val i (z27 U ranks):=
    W.z578 v w i U hv ranks (z385 hkpos _)
 have hsub:z27 U ranks⊆
   z27 U (bagRanks A.card (U.card - 3*A.card)):=by
  intro g hg
  apply List.mem_toFinset.mpr
  have h:=z1044 (z17 U) k (W.live.card - 3*k) g
   (List.mem_toFinset.mp hg)
  simpa [hk,z261] using! h
 have hm:w.toValuation.val i (z27 U ranks)≤
   w.toValuation.val i (z27 U (bagRanks A.card (U.card - 3*A.card))):=
  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g hg _ =>
   hn g (z459 U _ hg))
 have hfail:=hs.z1317.2 i hi
 have hwlc:=hC.2.2.2.1 first hfirst
 have hd:=W.z175 v
 rw [hα,mul_one] at hfail
 linarith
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
theorem z161.z283
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hn:∀ g∈U,0≤ w.weight i g) (hc:z161.{u} w i A U) :
  ¬ z93 w α A U .failure:=by
 obtain ⟨Id,order,k,W,value,hk,hW,hC,hv⟩:=hc
 letI:=order
 exact hC.z283 W value w α i A U hi hk hα hW.1 hv hn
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
theorem z93.z742
  {w:z9 ι (Fin m)} {α:ι→ ℝ} {A:Finset ι} {U:Finset (Fin m)}
  (h:z93 w α A U .failure):z124 w α A U:=by
 rw [z174] at h
 cases h with
 | bagFailure hn hp ht h3 hf => exact ⟨by simpa using! hp,by simpa using! ht⟩
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [DecidableEq C] in
theorem z772 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U) (hP:2*A.card < (W.z5 v).card)
  (hf:¬ z41 A.toList (z17 U)
   (z36 w α) (z109 A.card)) :
  z10 W.live.toList v 0 < (1/3:ℝ):=by
 have hsum:=W.z710 v w α i A U hi hα hv hf
 have h₁:=(z37.z66 W).z209 v A.card (by
  change A.card < (W.z5 v).card
  omega)
 have h₂:=(z37.z66 W).z209 v (2*A.card) hP
 change (2/9:ℝ)≤ z10 W.live.toList v A.card at h₁
 change (2/9:ℝ)≤ z10 W.live.toList v (2*A.card) at h₂
 simp only [z109,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hsum
 linarith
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
theorem z1202 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z6 v) (hc:W.z0.card= A.card)
  (hv:W.z7 v w i U) (hP:3*A.card < (W.z5 v).card)
  (hclean:W.Clean v) (hsolid:W.z56 v)
  (hbag:z124 w α A U) :
  let S:=W.live.filter (fun e => ¬ IsPebble v e)
  let F:=W.z92 v S
  ∃ V:z1 Id C,
   z170 v F V (F.shortage v)∧V.z6 v∧
   V.z121 v A.card .z59∧V.z7 v w i U∧
   V.live= W.live∧V.z0= W.z0∧V.registry= W.registry ∪ S∧
   (∀ c,V.z3 v c= W.z3 v c)∧
   (∀ c∈V.z0,V.deficits c=[]):=by
 classical
 let S:=W.live.filter (fun e => ¬ IsPebble v e)
 let F:=W.z92 v S
 have hmax:=W.z772 v w α i A U hi hα hv (by omega) hbag.2
 have hF:F.z6 v:=W.z304 v S hW (Finset.filter_subset _ _)
 have hrep:F.z25 v:=W.z516 v hsolid
 have hFc:F.Clean v:=by
  intro c hc'
  simpa only [F,W.z241 v S c] using! hclean c hc'
 have hFm:z10 F.live.toList v 0 < (1/3:ℝ):=hmax
 have hFP:2*F.z0.card≤(F.z5 v).card:=by
  change 2*W.z0.card≤(W.z5 v).card
  omega
 obtain ⟨V,ht,hw,hr,hcl,hl,hn,hreg,hsort,hp,hbal,htwo,hexact⟩:=
  F.z1196 v hF hrep hFc (by linarith) hFP
 refine ⟨V,ht,hw,?_,?_,hl,hn,?_,?_,?_⟩
 ·refine ⟨⟨⟨fun c hc' => (hbal c hc').1,hr⟩,hcl,V.z321 v⟩,?_,?_⟩
  ·change 3*A.card≤(V.z5 v).card
   change (W.z5 v).card=(V.z5 v).card at hp
   omega
  ·simpa only [hl] using! hFm
 ·intro r
  simpa only [hl] using! hv r
 ·rw [hreg]
  exact W.z348 v S (Finset.filter_subset _ _)
 ·intro c
  rw [hexact hFm c]
  exact W.z241 v S c
 ·exact fun c hc' => (hbal c hc').2
theorem z1602 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U) (hP:3*A.card < (W.z5 v).card)
  {kind:z125} (hr:W.z58 v kind) (hbag:z124 w α A U) :
  W.z121 v A.card kind:=
 ⟨hr,hP.le,W.z772 v w α i A U hi hα hv (by omega) hbag.2⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} {m:ℕ} [DecidableEq ι]
def z477 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 z41 A.toList (z17 U) (z36 w α) (z23 A.card)∨
 (z41 A.toList (z17 U) (z36 w α) (z109 A.card)∧
  z41 A.toList (z17 U) (z36 w α) (z12 A.card .r2))
def z537 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 (¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card))∧
 z41 A.toList (z17 U) (z36 w α) (z109 A.card)∧
 (¬ z41 A.toList (z17 U) (z36 w α) (z12 A.card .r2))
def z476 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 z537 w α A U∨z124 w α A U
omit [DecidableEq ι] in
theorem z477.z793 {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} (h:z477 w α A U) :
  ¬ z476 w α A U:=by
 rintro (ht | hb)
 ·rcases h with hp | ⟨_,hr⟩
  ·exact ht.1 hp
  ·exact ht.2.2 hr
 ·rcases h with hp | ⟨ht,_⟩
  ·exact hb.1 hp
  ·exact hb.2 ht
theorem z93.z984
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} {o:z479 ι}
  (h:z93 w α A U o) :
  z477 w α A U∨z476 w α A U:=by
 rw [z174] at h
 cases h with
 | pairReduction rule a hp _ _ _ _ _ => exact Or.inl (Or.inl (by simpa using! hp))
 | pairOrdinary h a hp _ _ _ _ => exact Or.inl (Or.inl (by simpa using! hp))
 | tripleReduction a _ ht ha he =>
  exact Or.inl (Or.inr ⟨by simpa using! ht,by simpa using! (show z41 _ _ _ _ from ⟨a,ha,he⟩)⟩)
 | tripleOrdinary h a hp ht hr _ _ _ =>
  exact Or.inr (Or.inl ⟨by simpa using! hp,by simpa using! ht,by simpa using! hr⟩)
 | bagReduction a hp ht _ _ => exact Or.inr (Or.inr ⟨by simpa using! hp,by simpa using! ht⟩)
 | bagOrdinary t a hp ht _ _ _ _ => exact Or.inr (Or.inr ⟨by simpa using! hp,by simpa using! ht⟩)
 | bagFailure _ hp ht _ _ => exact Or.inr (Or.inr ⟨by simpa using! hp,by simpa using! ht⟩)
inductive z259 (w:z9 ι (Fin m)) (α:ι→ ℝ) :
  Finset ι→ Finset (Fin m)→ z13 ι (Fin m)→
  Finset ι→ Finset (Fin m)→ z13 ι (Fin m)→ ℕ→ Prop where
 | nil (A U b):z259 w α A U b A U b 0
 | cons {A U b nextA nextU nextB finalA finalU finalB n}
   (step:z19 w α A U b nextA nextU nextB)
   (initial:z477 w α A U)
   (rest:z259 w α nextA nextU nextB finalA finalU finalB n) :
   z259 w α A U b finalA finalU finalB (n+1)
theorem z259.real
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A finalA:Finset ι} {U finalU:Finset (Fin m)}
  {b finalB:z13 ι (Fin m)} {n:ℕ}
  (run:z259 w α A U b finalA finalU finalB n) :
  z97 w α A U b finalA finalU finalB n:=by
 induction run with
 | nil => exact .nil _ _ _
 | cons step _ _ ih => exact .cons step ih
def z206 (w:z9 ι (Fin m)) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∃ (Id:Type) (_:LinearOrder Id) (W:z1 Id ι) (v:Id→ ℝ),
  W.z6 v∧W.z57 v A.card∧W.z7 v w i U∧
  W.z0.card= A.card∧W.live.card= U.card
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
omit [LinearOrder Id] in
theorem z448 (W:z1 Id C) (v:Id→ ℝ)
  (h:W.z171 v) {c:C} (hc:c∈W.z0)
  (hd:W.z3 v c < 1):0 < (W.deficits c).length:=by
 by_contra hh
 have hl:W.deficits c=[]:=List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hh)
 have hs:=(h c hc).2
 rw [hl,List.sum_nil] at hs
 have hv:=(z71 _).mp hs.symm
 linarith
theorem z974 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hall:W.z49 W.live)
  {X:C} (hX:X∈W.z0) {a:Id} (ha:a∈W.solids X) :
  W.z3 v X= v a+∑ e∈(W.solids X).erase a,v e:=by
 rw [z3,hall.z641 W v hW hX,zero_add]
 exact (Finset.sum_erase_add _ _ ha).symm.trans (add_comm _ _)
theorem z988 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hall:W.z49 W.live)
  {X:C} (hX:X∈W.z0) {a:Id} (ha:a∈W.solids X)
  (hp:IsPebble v a):W.water v X≤∑ e∈(W.solids X).erase a,v e:=by
 have hs:=W.z974 v hW hall hX ha
 have hd:=W.z715 v X
 have hv:v a≤∑ e∈W.pebbles v X,v e:=Finset.single_le_sum
  (fun e he => hW.value_nonneg e ((W.z8 X e).mp ((W.z16 v X e).mp he).1).1)
  ((W.z16 v X a).mpr ⟨ha,hp⟩)
 linarith
theorem z1417 (W:z1 Id C) (v:Id→ ℝ)
  {k j:ℕ} (hW:W.z6 v) (h:W.z57 v k)
  {X:C} (hX:X∈W.z0) {a q:Id}
  (ha:a∈W.solids X) (hq:q∈W.live)
  (ha0:(z4 v W.live.toList).idxOf a=0)
  (hqj:(z4 v W.live.toList).idxOf q= j)
  (haBound:v a < (7/9:ℝ)) (hqBound:v q < (7/18:ℝ))
  (hsize:(W.live.card:ℝ)*G₀.eps < 2/9)
  (later:∀ e∈W.live,j < (z4 v W.live.toList).idxOf e→ v a+v e < (7/9:ℝ))
  (hloss:(∑ e∈(W.solids X).erase a,v e) < v q) :
  W.z355 v q∧
   (∀ e∈(W.solids X).erase a,¬ IsPebble v e)∧
   (2/9+W.z18 v < ∑ e∈(W.solids X).erase a,v e)∧
   (v q - (∑ e∈(W.solids X).erase a,v e) < v q - (2/9+W.z18 v))∧
   (v q - (∑ e∈(W.solids X).erase a,v e) < 1/6 - W.z18 v):=by
 classical
 let rem:=∑ e∈(W.solids X).erase a,v e
 have hrem:W.z3 v X= v a+rem:=W.z974 v hW.1 h.all_solid hX ha
 have haL:=((W.z8 X a).mp ha).1
 have hmono:=W.z205 v hW.1.value_nonneg
 have hqle:v q≤ v a:=by
  have hh:=hmono (show 0≤ j by omega)
  rw [← ha0,W.z60 v a haL,← hqj,W.z60 v q hq] at hh
  exact hh
 have hdelta:=W.z175 v
 have hdlt:=W.z321 v
 have hpq:IsPebble v q:=by
  by_contra hnq
  have hqd:=W.z264 v hq hnq
  by_cases hd:W.z3 v X < 1
  ·have hcpos:=W.z448 v h.actual hX hd
   have hreserv:=h.reservoir X hX hd
   have hlen:(1:ℝ)≤(W.deficits X).length:=by exact_mod_cast hcpos
   have hres:2/9+W.z18 v < W.water v X:=by nlinarith
   by_cases hpa:IsPebble v a
   ·have hw:=W.z988 v hW.1 h.all_solid hX ha hpa
    linarith
   ·have had:=W.z264 v haL hpa
    have hw:=W.z1142 v hW.1 X
    linarith
  ·have hh:1≤ W.z3 v X:=le_of_not_gt hd
   linarith
 have hpa:IsPebble v a:=hpq.trans hqle
 have hwater:=W.z988 v hW.1 h.all_solid hX ha hpa
 have hlenone (hd:W.z3 v X < 1):(W.deficits X).length=1:=by
  have hp:=W.z448 v h.actual hX hd
  have hr:=h.reservoir X hX hd
  have hlt:((W.deficits X).length:ℝ) < 2:=by
   change rem < v q at hloss
   nlinarith
  have hn:(W.deficits X).length < 2:=by exact_mod_cast hlt
  omega
 have hnoLater:∀ e∈W.z5 v,(z4 v W.live.toList).idxOf e≤ j:=by
  intro e he
  obtain ⟨heL,hep⟩:=(W.z105 v e).mp he
  by_contra hh
  have hlate:=later e heL (Nat.lt_of_not_ge hh)
  by_cases hd:W.z3 v X < 1
  ·obtain ⟨d,heq⟩:=List.length_eq_one_iff.mp (hlenone hd)
   have hb:=h.z399 W v hX (δ:=d) (by rw [heq]; simp) he
   have hsum:=(h.actual X hX).2
   rw [heq,List.sum_singleton,z26,max_eq_right (by linarith)] at hsum
   change rem < v q at hloss
   linarith
  ·have hh:1≤ W.z3 v X:=le_of_not_gt hd
   change (2/9:ℝ)≤ v e at hep
   change rem < v q at hloss
   linarith
 have hmin:W.z355 v q:=by
  refine ⟨(W.z105 v q).mpr ⟨hq,hpq⟩,?_⟩
  intro e he
  have hh:=hmono (hnoLater e he)
  rw [← hqj,W.z60 v q hq,
   W.z60 v e ((W.z105 v e).mp he).1] at hh
  exact hh
 have hremNo:∀ e∈(W.solids X).erase a,¬ IsPebble v e:=by
  intro e he hp
  have heL:=((W.z8 X e).mp (Finset.mem_of_mem_erase he)).1
  have hqle:=hmin.2 e ((W.z105 v e).mpr ⟨heL,hp⟩)
  have hle:v e≤ rem:=Finset.single_le_sum (fun f hf => hW.1.value_nonneg f
   ((W.z8 X f).mp (Finset.mem_of_mem_erase hf)).1) he
  change rem < v q at hloss
  linarith
 have hremgt:2/9+W.z18 v < rem:=by
  by_cases hd:W.z3 v X < 1
  ·have hr:=h.reservoir X hX hd
   rw [hlenone hd] at hr
   norm_num at hr
   exact hr.trans_le hwater
  ·have hfirstWater:v a+W.z18 v < (7/9:ℝ):=by
    suffices hh:W.z18 v < 7/9-v a by linarith
    unfold z18
    rw [Finset.max'_lt_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    ·have hgt:G₀.eps < W.z18 v:=by
      by_contra! hle
      have hsum:rem≤((W.solids X).erase a).card*G₀.eps:=by
       have hb:=Finset.sum_le_sum (s:=(W.solids X).erase a) (fun e he =>
        (W.z264 v ((W.z8 X e).mp (Finset.mem_of_mem_erase he)).1 (hremNo e he)).trans hle)
       rw [Finset.sum_const,nsmul_eq_mul] at hb
       exact hb
      have hsub:(W.solids X).erase a⊆W.live:=
       fun e he => ((W.z8 X e).mp (Finset.mem_of_mem_erase he)).1
      have hcc:(((W.solids X).erase a).card:ℝ)≤ W.live.card:=
       by exact_mod_cast Finset.card_le_card hsub
      linarith [mul_le_mul_of_nonneg_right hcc G₀.pos.le]
     obtain ⟨e,he,hve⟩:∃ e∈W.live,¬ IsPebble v e∧G₀.eps < v e:=by
      by_contra! hno
      exact (not_le.mpr hgt) ((W.z700 v _).mpr ⟨le_rfl,hno⟩)
     have hegt:j < (z4 v W.live.toList).idxOf e:=by
      by_contra hh
      have hve':=hmono (Nat.le_of_not_gt hh)
      rw [← hqj,W.z60 v q hq,W.z60 v e he] at hve'
      exact hve.1 (hpq.trans hve')
     linarith [later e he hegt,hve.2]
    ·obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
     obtain ⟨heL,hnp⟩:=Finset.mem_filter.mp he
     have hegt:j < (z4 v W.live.toList).idxOf e:=by
      by_contra hh
      have hve:=hmono (Nat.le_of_not_gt hh)
      rw [← hqj,W.z60 v q hq,W.z60 v e heL] at hve
      exact hnp (hpq.trans hve)
     linarith [later e heL hegt]
   have hh:=le_of_not_gt hd
   linarith
 refine ⟨hmin,hremNo,hremgt,?_,?_⟩ <;> change _ < _ <;> change rem < v q at hloss <;> linarith
end z1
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
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [LinearOrder Id] in
theorem z1404 (W:z1 Id C) (v:Id→ ℝ)
  {c:C} (hd:W.z3 v c < 1)
  (hw:((W.deficits c).length:ℝ)*(2/9+W.z18 v) < W.water v c) :
  W.z2 v c+(W.deficits c).length≤4:=by
 have hsum:(W.z2 v c:ℝ)*(2/9)≤∑ e∈W.pebbles v c,v e:=by
  simpa [z2] using! Finset.sum_le_sum (s:=W.pebbles v c)
   (f:=fun _ => (2/9:ℝ)) (g:=v) (fun e he => ((W.z16 v c e).mp he).2)
 have hvalue:=W.z715 v c
 have hdelta:=W.z175 v
 have hcount:((W.z2 v c:ℝ)+(W.deficits c).length) < 5:=by nlinarith
 have hn:W.z2 v c+(W.deficits c).length < 5:=by exact_mod_cast hcount
 omega
theorem z449 (L:List ℝ) (oldValue gain oldWater newWater h:ℝ)
  (hr:z141 L oldValue) (hg:0≤ gain) (hh:0≤ h)
  (hwater:oldWater≤ newWater)
  (hold:oldValue < 1→ (L.length:ℝ)*h < oldWater)
  (hdef:oldValue+gain < 1) :
  ((z34 L (oldValue+gain)).length:ℝ)*h < newWater:=by
 have hd:oldValue < 1:=by linarith
 have hl:=z227 L oldValue gain hr hg
 have hl':((z34 L (oldValue+gain)).length:ℝ)≤ L.length:=by exact_mod_cast hl
 exact (mul_le_mul_of_nonneg_right hl' hh).trans_lt ((hold hd).trans_le hwater)
theorem z979 (L:List ℝ)
  (oldValue gain oldWater newWater rho delta:ℝ)
  (hr:z141 L oldValue) (hd0:0≤ delta) (hdlt:delta < (2/9:ℝ))
  (hg:rho-delta≤ gain)
  (hentry:∀ d∈L,d < rho-(2/9+delta))
  (hwater:oldWater-delta≤ newWater)
  (hold:oldValue < 1→ (L.length:ℝ)*(2/9+delta) < oldWater)
  (hdef:oldValue+gain < 1) (hpebble:(2/9:ℝ)≤ rho) :
  ((z34 L (oldValue+gain)).length:ℝ)*(2/9+delta) < newWater:=by
 have hg0:0≤ gain:=by linarith
 by_cases hL:L=[]
 ·subst L
  have hclean:=(z71 oldValue).mp (by simpa using! hr.2.symm)
  exact False.elim (by linarith)
 ·obtain ⟨d,hd⟩:=List.exists_mem_of_ne_nil L hL
  have hpositive:=hr.1 d hd
  have hb:=hentry d hd
  have hdold:oldValue < 1:=by linarith
  have hld:=z698 L oldValue gain d hr hd (by linarith)
  have hld':((z34 L (oldValue+gain)).length:ℝ)+1≤ L.length:=by exact_mod_cast hld
  have hres:=hold hdold
  nlinarith
omit [LinearOrder Id] [DecidableEq C] in
theorem z1413 (W:z1 Id C) (v:Id→ ℝ)
  (hp:0 < (W.z5 v).card):∃ q,W.z355 v q:=by
 obtain ⟨q,hq,hmin⟩:=Finset.exists_min_image (W.z5 v) v (Finset.card_pos.mp hp)
 exact ⟨q,hq,hmin⟩
omit [LinearOrder Id] in
theorem z762 (W Q:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hk:0 < k) (hQ:Q.z6 v) (hsolid:Q.z49 Q.live)
  (hlive:Q.live⊆W.live)
  (hp:Q.z176 v→ k≤(Q.z5 v).card)
  (hwater:∀ c∈Q.z0,Q.z3 v c < 1→
   ((Q.deficits c).length:ℝ)*(2/9+W.z18 v) < Q.water v c)
  (hentry:∀ c∈Q.z0,∀ d∈Q.deficits c,
   ∀ e∈Q.z5 v,d < v e-(2/9+W.z18 v))
  (habs:∀ c∈Q.z0,∀ d∈Q.deficits c,d < 1/6-W.z18 v) :
  Q.z57 v k:=by
 have hdelta:Q.z18 v≤ W.z18 v:=(Q.z700 v _).mpr
  ⟨W.z530 v,fun e he hn => W.z264 v (hlive he) hn⟩
 have hres:∀ c∈Q.z0,Q.z3 v c < 1→
   ((Q.deficits c).length:ℝ)*(2/9+Q.z18 v) < Q.water v c:=by
  intro c hc hd
  exact (mul_le_mul_of_nonneg_left (show 2/9+Q.z18 v≤2/9+W.z18 v by linarith) (Nat.cast_nonneg _)).trans_lt (hwater c hc hd)
 refine ⟨hsolid,hQ.2,hres,fun c hc hd => Q.z1404 v hd (hres c hc hd),hp,?_,?_⟩
 ·intro hd
  obtain ⟨q,hq⟩:=Q.z1413 v (hk.trans_le (hp hd))
  refine ⟨q,hq,fun c hc d hd => (hentry c hc d hd q hq.1).trans_le ?_⟩
  linarith
 ·intro c hc d hd
  exact (habs c hc d hd).trans_le (by linarith)
theorem z765 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (h:W.z49 W.live) :
  (W.z11 v X S route γ).z49 (W.z11 v X S route γ).live:=by
 intro e he
 have hl:e∈W.live:=Finset.sdiff_subset he
 obtain ⟨_,c,hc⟩:=h e hl
 refine ⟨he,?_⟩
 by_cases hX:W.location e= some X
 ·exact ⟨route e,by simp [z11,z136,z115,hX]⟩
 ·exact ⟨c,by simp only [z11,z136,z115,if_neg hX]; exact hc⟩
theorem z981 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hW:W.z28 v) (hS:S⊆W.solids X)
  {c:C} (hc:c∈W.z0.erase X) (hγ:0≤γ c) :
  W.water v c≤(W.z11 v X S route γ).water v c:=by
 classical
 have hsub:W.solids c⊆(W.z11 v X S route γ).solids c:=by
  rw [W.z226,W.z186 X S route γ hc]
  intro e he
  apply Finset.mem_union_left
  apply Finset.mem_sdiff.mpr ⟨he,?_⟩
  intro heS
  exact Finset.disjoint_left.mp (W.z35 (Finset.mem_erase.mp hc).1) he (hS heS)
 have hs:(∑ e∈(W.solids c).filter (fun e => ¬ IsPebble v e),v e)≤
   ∑ e∈((W.z11 v X S route γ).solids c).filter (fun e => ¬ IsPebble v e),v e:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
  intro e he _
  have hel:=((W.z11 v X S route γ).z8 c e).mp (Finset.mem_filter.mp he).1
  exact hW.value_nonneg e (Finset.sdiff_subset hel.1)
 simpa only [water,z444,z552] using! add_le_add (le_add_of_nonneg_right hγ) hs
theorem z57.z770 (W:z1 Id C) (v:Id→ ℝ)
  {k nextk:ℕ} (h:W.z57 v k) (hW:W.z6 v)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ)
  (hk:0 < nextk) (hX:X∈W.z0) (hS:S⊆W.solids X)
  (hroute:∀ e∈W.solids X \ S,route e∈W.z0.erase X)
  (hγ:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X)
  (hbudget:W.z176 v→ nextk≤(W.z5 v).card-(S.filter (IsPebble v)).card) :
  (W.z11 v X S route γ).z6 v∧
   (W.z11 v X S route γ).z57 v nextk:=by
 classical
 let Q:=W.z11 v X S route γ
 have hQ:=W.z214 v X S route γ hW hX hS hroute hγ hsum
 have hgain (c:C) (hc:c∈Q.z0):0≤ W.z160 v X S route γ c:=
  W.z380 v X S route γ c hW.1 hS (Finset.mem_erase.mp hc).1 (hγ c hc)
 have hval (c:C) (hc:c∈Q.z0):Q.z3 v c=
   W.z3 v c+W.z160 v X S route γ c:=
  W.z307 v X S route γ c hc
 refine ⟨hQ,W.z762 Q v hk hQ
  (W.z765 v X S route γ h.all_solid) Finset.sdiff_subset ?_ ?_ ?_ ?_⟩
 ·rintro ⟨c,hc,hd⟩
  have hv:=hval c hc
  have hg:=hgain c hc
  have hold:W.z176 v:=⟨c,Finset.mem_of_mem_erase hc,by linarith⟩
  rw [W.z506 Q v S (fun e he => ((W.z8 X e).mp (hS he)).1) rfl]
  exact hbudget hold
 ·intro c hc hd
  have hlist:=W.z195 v X S route γ c hc
  change Q.deficits c=_ at hlist
  rw [hlist]
  apply z449 _ _ _ _ _ _ (hW.2 c (Finset.mem_of_mem_erase hc)) (hgain c hc)
   (by linarith [W.z175 v]) (W.z981 v X S route γ hW.1 hS hc (hγ c hc))
   (h.reservoir c (Finset.mem_of_mem_erase hc))
  rwa [← hval c hc]
 ·intro c hc d hd e he
  have hl:=W.z195 v X S route γ c hc
  change Q.deficits c=_ at hl
  rw [hl] at hd
  have heold:e∈W.z5 v:=(W.z105 v e).mpr
   ⟨Finset.sdiff_subset ((Q.z105 v e).mp he).1,((Q.z105 v e).mp he).2⟩
  exact z192 _ _ _ _ (hW.2 c (Finset.mem_of_mem_erase hc)) (hgain c hc)
   (fun x hx => h.z399 W v (Finset.mem_of_mem_erase hc) hx heold) d hd
 ·intro c hc d hd
  have hl:=W.z195 v X S route γ c hc
  change Q.deficits c=_ at hl
  rw [hl] at hd
  exact z192 _ _ _ _ (hW.2 c (Finset.mem_of_mem_erase hc)) (hgain c hc)
   (h.entry_absolute c (Finset.mem_of_mem_erase hc)) d hd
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
noncomputable def z185 (v:Id→ ℝ) (e:Id):ℝ:=by
 classical
 exact if IsPebble v e then 0 else v e
omit [LinearOrder Id] in
theorem z469 (W:z1 Id C) (v:Id→ ℝ) (c:C) :
  W.water v c= W.z3 (z185 v) c:=by
 classical
 simp [water,z3,z185,Finset.sum_filter]
theorem z1428 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) (c:C) :
  (W.z11 v X S route γ).water v c=
   (W.z11 (z185 v) X S route γ).z3 (z185 v) c:=by
 rw [z469]
 rfl
theorem z1406 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hall:W.z49 W.live)
  {X Y:C} (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  {a q:Id} (ha:a∈W.solids X) (hq:q∈W.solids Y) :
  let Q:=W.z11 v X {a,q} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z3 v Y= W.z3 v Y+((∑ e∈(W.solids X).erase a,v e)-v q)∧
  Q.deficits Y= z34 (W.deficits Y)
   (W.z3 v Y+((∑ e∈(W.solids X).erase a,v e)-v q))∧
  Q.water v Y= W.water v Y+
   ((∑ e∈(W.solids X).erase a,z185 v e)-z185 v q):=by
 classical
 obtain ⟨_,_,hy,hxa,_⟩:=W.z400 hXY ha hq
 have hf:=hall.z641 W v hW hX
 refine ⟨?_,?_,?_⟩
 ·rw [W.z331 v X Y {a,q} hY hXY,hxa,hy,Finset.sum_singleton,hf,zero_add]
 ·rw [W.z550 v X Y {a,q} hY hXY,hxa,hy,Finset.sum_singleton,hf,zero_add]
 ·rw [W.z1428 v X {a,q} _ _ Y,
   W.z331 (z185 v) X Y {a,q} hY hXY,
   ← W.z469 v Y,hxa,hy,Finset.sum_singleton,hf,zero_add]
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
structure z258 (W:z1 Id C) (v:Id→ ℝ) (X:C):Prop where
 reservoir:∀ c∈W.z0,c≠X→ W.z3 v c < 1→
  ((W.deficits c).length:ℝ)*(2/9+W.z18 v) < W.water v c
 entry_pebble:∀ c∈W.z0,c≠X→ ∀ d∈W.deficits c,
  ∀ e∈W.z5 v,d < v e-(2/9+W.z18 v)
 entry_absolute:∀ c∈W.z0,c≠X→ ∀ d∈W.deficits c,
  d < 1/6-W.z18 v
omit [LinearOrder Id] in
theorem z57.outside (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z57 v k) (X:C):W.z258 v X:=
 ⟨fun c hc _ => h.reservoir c hc,
  fun _ hc _ _ hd _ he => h.z399 W v hc hd he,
  fun c hc _ => h.entry_absolute c hc⟩
theorem z1427 (W:z1 Id C) (v:Id→ ℝ)
  (X Y:C) (q t:Id) (hXY:X≠Y) (hq:q∈W.solids X) (ht:t∈W.solids Y) :
  (W.exchange v X Y {q} {t} 0).water v Y= W.water v Y+
   (if IsPebble v q then 0 else v q) - (if IsPebble v t then 0 else v t):=by
 classical
 rw [z469,z469]
 change (W.z53 X Y {q} {t} 0).z3 _ Y=_
 rw [W.z262 _ X Y {q} {t} 0 hXY
  (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_subset_iff.mpr ht)]
 simp only [Finset.sum_singleton,z185]
 ring
theorem z258.z72 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (q t:Id) (hW:W.z6 v) (h:W.z258 v X)
  (hq:q∈W.solids X) (ht:W.z49 {t}) (hgain:v t≤ v q) :
  (W.z72 v X q t).z258 v X:=by
 classical
 let Q:=W.z72 v X q t
 have hl:Q.live= W.live:=W.z773 v X q t
 have hct:Q.z0= W.z0:=W.z719 v X q t
 have hwater:Q.z18 v= W.z18 v:=Q.z320 W v hl
 have hpeb:Q.z5 v= W.z5 v:=by unfold z5; rw [hl]
 have hout:=W.z751 v X q t hq ht hgain
 have hlist:∀ c∈W.z0,Q.deficits c=
   z34 (W.deficits c) (Q.z3 v c):=
  W.z727 v X q t hW
 have he:∀ c,Q.z3 v c= W.z3 v c+
   (Q.z3 v c-W.z3 v c):=by intro c; ring
 change Q.z258 v X
 refine ⟨?_,?_,?_⟩
 ·intro c hc hcX hd
  have hcW:c∈W.z0:=hct ▸ hc
  rw [hwater,hlist c hcW,he c]
  obtain ⟨htL,Y,htY⟩:=ht t (Finset.mem_singleton_self _)
  by_cases hYX:Y= X
  ·have hQ:Q= W:=by simp [Q,z1.z72,htY,hYX]
   simpa [hQ] using! z449 (W.deficits c) (W.z3 v c) 0
    (W.water v c) (W.water v c) (2/9+W.z18 v) (hW.2 c hcW) le_rfl
    (by linarith [W.z175 v]) le_rfl (h.reservoir c hcW hcX)
    (by simpa [hQ] using! hd)
  ·have hXY:=Ne.symm hYX
   have htS:t∈W.solids Y:=(W.z8 Y t).mpr ⟨htL,htY⟩
   have hQ:Q= W.exchange v X Y {q} {t} 0:=by simp [Q,z1.z72,htY,hYX]
   by_cases hcY:c= Y
   ·subst c
    have hvalue:Q.z3 v Y= W.z3 v Y+(v q-v t):=by
     simpa [Q,z1.z72,htY,hYX] using! W.z1342 v X Y q t hYX hq htS
    have hw:=W.z1427 v X Y q t hXY hq htS
    rw [← hQ] at hw
    rw [hvalue,add_sub_cancel_left]
    have hdef:W.z3 v Y+(v q-v t) < 1:=hvalue ▸ hd
    by_cases hqp:IsPebble v q
    ·by_cases htp:IsPebble v t
     ·have hsame:W.water v Y= Q.water v Y:=by simpa [hqp,htp] using! hw.symm
      exact z449 _ _ _ _ _ _ (hW.2 Y hcW) (sub_nonneg.mpr hgain)
       (by linarith [W.z175 v]) hsame.le (h.reservoir Y hcW hYX) hdef
     ·have hqt:q∈W.z5 v:=(W.z105 v q).mpr
       ⟨(W.z8 X q).mp hq |>.1,hqp⟩
      have htwater:=W.z264 v htL htp
      apply z979 _ _ _ _ _ (v q) (W.z18 v)
       (hW.2 Y hcW) (W.z175 v) (W.z321 v)
       (by linarith) (fun d hd => h.entry_pebble Y hcW hYX d hd q hqt)
       ?_ (h.reservoir Y hcW hYX) hdef hqp
      simp only [hqp,htp,if_pos,if_false,add_zero] at hw
      linarith
    ·have htp:¬ IsPebble v t:=by
      intro hp
      apply hqp
      exact le_trans hp hgain
     have hle:W.water v Y≤ Q.water v Y:=by
      simp only [hqp,htp,if_false] at hw
      linarith
     exact z449 _ _ _ _ _ _ (hW.2 Y hcW) (sub_nonneg.mpr hgain)
      (by linarith [W.z175 v]) hle (h.reservoir Y hcW hYX) hdef
   ·have hv:Q.z3 v c= W.z3 v c:=by
     rw [hQ]
     exact W.z255 v X Y {q} {t} 0 c hcX hcY
      (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_subset_iff.mpr htS)
    have hw:Q.water v c= W.water v c:=by
     rw [z469,z469,hQ]
     exact W.z255 _ X Y {q} {t} 0 c hcX hcY
      (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_subset_iff.mpr htS)
    rw [hv,sub_self,hw]
    exact z449 _ _ 0 _ _ _ (hW.2 c hcW) le_rfl
     (by linarith [W.z175 v]) le_rfl (h.reservoir c hcW hcX)
     (by simpa [hv] using! hd)
 ·intro c hc hcX d hd e hep
  have hcW:c∈W.z0:=hct ▸ hc
  rw [hwater]
  rw [hpeb] at hep
  rw [hlist c hcW,he c] at hd
  exact z192 _ _ _ _ (hW.2 c hcW)
   (sub_nonneg.mpr (hout c hcX)) (fun x hx => h.entry_pebble c hcW hcX x hx e hep) d hd
 ·intro c hc hcX d hd
  have hcW:c∈W.z0:=hct ▸ hc
  rw [hwater]
  rw [hlist c hcW,he c] at hd
  exact z192 _ _ _ _ (hW.2 c hcW)
   (sub_nonneg.mpr (hout c hcX)) (h.entry_absolute c hcW hcX) d hd
theorem z258.gather (W:z1 Id C) (v:Id→ ℝ) (X:C)
  (ps:List (Id × Id)) (hW:W.z6 v) (hX:X∈W.z0)
  (h:W.z258 v X)
  (hcar:∀ p∈ps,p.1∈W.solids X)
  (htarget:∀ p∈ps,W.z49 {p.2})
  (hgain:∀ p∈ps,v p.2≤ v p.1)
  (hpairs:ps.Pairwise (fun p q => p.1≠q.1∧p.1≠q.2)) :
  (W.gather v X ps).z258 v X:=by
 induction ps with
 | nil => exact h
 | cons p ps ih =>
  obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp hpairs
  have hcarTail:=fun q hq => hcar q (List.mem_cons_of_mem _ hq)
  have htargetTail:=fun q hq => htarget q (List.mem_cons_of_mem _ hq)
  have hgainTail:=fun q hq => hgain q (List.mem_cons_of_mem _ hq)
  have hout:=ih hcarTail htargetTail hgainTail htail
  have hwf:=(W.z643 v X ps hW hX hcarTail htargetTail hgainTail htail).1
  have hpq:=W.z496 v X ps p.1 (hcar p List.mem_cons_self)
   (fun q hq => (hhead q hq).1)
  have hpt:=W.z509 v X ps {p.2} (htarget p List.mem_cons_self)
  exact hout.z72 _ v X p.1 p.2 hwf hpq hpt (hgain p List.mem_cons_self)
theorem z258.z770 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (S:Finset Id) (route:Id→ C) (γ:C→ ℝ) {k:ℕ}
  (h:W.z258 v X) (hW:W.z6 v) (hall:W.z49 W.live)
  (hk:0 < k) (hX:X∈W.z0) (hS:S⊆W.solids X)
  (hroute:∀ e∈W.solids X \ S,route e∈W.z0.erase X)
  (hγ:∀ c∈W.z0.erase X,0≤γ c)
  (hsum:(∑ c∈W.z0.erase X,γ c)= W.fluid X)
  (hbudget:(∃ c∈W.z0,c≠X∧W.z3 v c < 1)→
   k≤(W.z5 v).card-(S.filter (IsPebble v)).card) :
  (W.z11 v X S route γ).z6 v∧
   (W.z11 v X S route γ).z57 v k:=by
 classical
 let Q:=W.z11 v X S route γ
 have hQ:=W.z214 v X S route γ hW hX hS hroute hγ hsum
 have hgain (c:C) (hc:c∈Q.z0):0≤ W.z160 v X S route γ c:=
  W.z380 v X S route γ c hW.1 hS (Finset.mem_erase.mp hc).1 (hγ c hc)
 have hval (c:C) (hc:c∈Q.z0):Q.z3 v c=
   W.z3 v c+W.z160 v X S route γ c:=
  W.z307 v X S route γ c hc
 refine ⟨hQ,W.z762 Q v hk hQ
  (W.z765 v X S route γ hall) Finset.sdiff_subset ?_ ?_ ?_ ?_⟩
 ·rintro ⟨c,hc,hd⟩
  have hv:=hval c hc
  have hg:=hgain c hc
  rw [W.z506 Q v S (fun e he => ((W.z8 X e).mp (hS he)).1) rfl]
  exact hbudget ⟨c,Finset.mem_of_mem_erase hc,(Finset.mem_erase.mp hc).1,by linarith⟩
 ·intro c hc hd
  have hlist:=W.z195 v X S route γ c hc
  change Q.deficits c=_ at hlist
  rw [hlist]
  apply z449 _ _ _ _ _ _ (hW.2 c (Finset.mem_of_mem_erase hc)) (hgain c hc)
   (by linarith [W.z175 v]) (W.z981 v X S route γ hW.1 hS hc (hγ c hc))
   (h.reservoir c (Finset.mem_of_mem_erase hc) (Finset.mem_erase.mp hc).1)
  rwa [← hval c hc]
 ·intro c hc d hd e he
  have hl:=W.z195 v X S route γ c hc
  change Q.deficits c=_ at hl
  rw [hl] at hd
  have heold:e∈W.z5 v:=(W.z105 v e).mpr
   ⟨(Finset.mem_sdiff.mp ((Q.z105 v e).mp he).1).1,((Q.z105 v e).mp he).2⟩
  exact z192 _ _ _ _ (hW.2 c (Finset.mem_of_mem_erase hc)) (hgain c hc)
   (fun x hx => h.entry_pebble c (Finset.mem_of_mem_erase hc) (Finset.mem_erase.mp hc).1 x hx e heold) d hd
 ·intro c hc d hd
  have hl:=W.z195 v X S route γ c hc
  change Q.deficits c=_ at hl
  rw [hl] at hd
  exact z192 _ _ _ _ (hW.2 c (Finset.mem_of_mem_erase hc)) (hgain c hc)
   (h.entry_absolute c (Finset.mem_of_mem_erase hc) (Finset.mem_erase.mp hc).1) d hd
omit [LinearOrder Id] in
theorem z57.z1495 {W Q:z1 Id C}
  (v:Id→ ℝ) {X:C} {k:ℕ} (h:W.z57 v k)
  (ha:W.z129 Q X) (hx:X∉W.z0) :
  Q.z57 v k:=by
 have hc:∀ c∈Q.z0,c∈W.z0:=fun c hc => ha.1 ▸ hc
 have hd:∀ c∈Q.z0,W.deficits c= Q.deficits c:=
  fun c hcc => ha.2.2.2.2 c (fun he => hx (he ▸ hc c hcc))
 have hwater:∀ c,W.water v c= Q.water v c:=by
  intro c
  simp only [water,ha.solids c,ha.2.2.2.1]
 have hdelta:W.z18 v= Q.z18 v:=W.z320 Q v ha.2.1
 have hpeb:W.z5 v= Q.z5 v:=by simp only [z5,ha.2.1]
 have hpc:∀ c,W.z2 v c= Q.z2 v c:=by
  intro c
  simp only [z2,pebbles,ha.solids c]
 have hh:Q.z176 v→ W.z176 v:=by
  rintro ⟨c,hcc,hcv⟩
  exact ⟨c,hc c hcc,by simpa only [ha.z3 v c] using! hcv⟩
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·simpa only [z49,ha.2.1,ha.2.2.1] using! h.all_solid
 ·intro c hcc
  simpa only [hd c hcc,ha.z3 v c] using! h.actual c (hc c hcc)
 ·intro c hcc hcv
  have hh':=h.reservoir c (hc c hcc) (by simpa only [ha.z3 v c] using! hcv)
  simpa only [hd c hcc,hdelta,hwater c] using! hh'
 ·intro c hcc hcv
  have hh':=h.capacity c (hc c hcc) (by simpa only [ha.z3 v c] using! hcv)
  simpa only [hd c hcc,hpc c] using! hh'
 ·intro hdef
  simpa only [hpeb] using! h.pebbles_ge (hh hdef)
 ·intro hdef
  obtain ⟨q,hq,hb⟩:=h.minimum (hh hdef)
  refine ⟨q,?_,?_⟩
  ·simpa only [z355,hpeb] using! hq
  ·intro c hcc d hdd
   have hb':=hb c (hc c hcc) d (by simpa only [hd c hcc] using! hdd)
   simpa only [hdelta] using! hb'
 ·intro c hcc d hdd
  have hb':=h.entry_absolute c (hc c hcc) d (by simpa only [hd c hcc] using! hdd)
  simpa only [hdelta] using! hb'
theorem z258.z75 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (r k:ℕ) (hk:0 < k) (hW:W.z6 v) (hX:X∈W.z0)
  (h:W.z258 v X)
  (hlen:r*k+1≤(z4 v W.live.toList).length)
  (q:Fin (r+1)→ Fin (r*k+1)) (hmono:StrictMono q)
  (hcar:∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.solids X)
  (hbound:∀ s,(q s).val≤ r*(k-1)+s.val)
  (hsolid:∀ j:Fin (r*k+1),W.z49
   {(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)}) :
  let ps:=z75 (z4 v W.live.toList) r k hk hlen q
  (W.gather v X ps).z258 v X:=by
 let ids:=z4 v W.live.toList
 let ps:=MM.z75 ids r k hk hlen q
 have hn:=z38 v W.live.nodup_toList
 have hdom:∀ p∈ps,ids.idxOf p.1≤ ids.idxOf p.2:=by
  intro p hp
  obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  simpa only [ids,hn.idxOf_getElem] using! hbound s
 have hcar':∀ p∈ps,p.1∈W.solids X:=by
  intro p hp
  obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact hcar s
 have htarget:∀ p∈ps,W.z49 {p.2}:=by
  intro p hp
  obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact hsolid ⟨r*(k-1)+s.val,z238 hk r s⟩
 have hm:ps.Pairwise (fun p q => ids.idxOf p.1 < ids.idxOf q.1∧ids.idxOf p.2 < ids.idxOf q.2):=by
  apply List.pairwise_ofFn.mpr
  intro s t hst
  simp only [ids,hn.idxOf_getElem]
  exact ⟨hmono hst,Nat.add_lt_add_left hst _⟩
 apply h.gather W v X ps hW hX hcar' htarget
 ·intro p hp
  exact W.z140 v p.1 p.2 ((W.z8 X p.1).mp (hcar' p hp)).1
   (htarget p hp p.2 (Finset.mem_singleton_self _)).1 (hdom p hp)
 ·apply List.pairwise_iff_getElem.mpr
  intro a b ha hb hab
  have hmo:=List.pairwise_iff_getElem.mp hm a b ha hb hab
  have hd:=hdom ps[a] (List.getElem_mem ha)
  constructor
  ·intro heq
   rw [heq] at hmo
   exact lt_irrefl _ hmo.1
  ·intro heq
   rw [heq] at hd
   omega
theorem z57.z1585
  {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) (X:C) {k:ℕ}
  (hk:2≤ k) (hc:W.z0.card= k) (rule:z31)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (hranks:step.ranks= z12 k rule)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z57 v k)
  (hv:W.z7 v w i U) (hX:X∈W.z0)
  (hlen:rule.level*k+1≤(z4 v W.live.toList).length)
  (q:Fin (rule.level+1)→ Fin (rule.level*k+1)) (hmono:StrictMono q)
  (hcar:∀ s,(z4 v W.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈W.solids X)
  (hbound:∀ s,(q s).val≤ rule.level*(k-1)+s.val) :
  let ps:=z75 (z4 v W.live.toList) rule.level k (by omega) hlen q
  let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
  ∃ (route:Id→ C) (γ:C→ ℝ),
   let G:=W.z81 v X ps
   let Q:=G.z11 v X S route γ
   (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
   (∑ c∈W.z0.erase X,γ c)= G.fluid X∧
   Q.z6 v∧Q.z57 v (k-1)∧Q.z7 v w i nextU∧
   Q.live= W.live \ S∧Q.z0= W.z0.erase X∧
   Q.registry= W.registry∧Q.z0.card+1= k∧
   (∀ c∈Q.z0,W.z3 v c≤ Q.z3 v c):=by
 classical
 let ps:=z75 (z4 v W.live.toList) rule.level k (by omega) hlen q
 let S:=(z22 (z4 v W.live.toList) (z12 k rule)).toFinset
 let G:=W.gather v X ps
 have hsolid:∀ j:Fin (rule.level*k+1),W.z49
   {(z4 v W.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)}:=by
  intro j e he
  have heq:=Finset.mem_singleton.mp he
  subst e
  exact h.all_solid _ (Finset.mem_toList.mp ((z47 v W.live.toList _).mp
   (List.getElem_mem (lt_of_lt_of_le j.isLt hlen))))
 obtain ⟨hG,hreg,hTargets,hgain,_,_⟩:=W.z374 v X rule.level k (by omega)
  hW hX hlen q hmono hcar hbound hsolid
 have hout:G.z258 v X:=(h.outside W v X).z75 W v X rule.level k
  (by omega) hW hX hlen q hmono hcar hbound hsolid
 have hGS:S⊆G.solids X:=by
  intro e he
  have ht:e∈(ps.map Prod.snd).toFinset:=by
   simpa only [ps,z375] using! he
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
  exact hTargets p hp
 have hSlive:S⊆W.live:=by
  intro e he
  simpa using! z373 _ _ (List.mem_toFinset.mp he)
 obtain ⟨route,γ,hr,hγ,hsum,hQ,hValid,hl,hct,hcount,hRegistry,_,hValues,_,_,hpc,hbudget⟩:=
  W.z843 v X hk hc rule step hranks i ho hn hW hv hX
   hlen q hmono hcar hbound hsolid
 let R:=G.z11 v X S route γ
 let Q:=(W.z81 v X ps).z11 v X S route γ
 have hag:=(W.z312 v X ps).z11 v S route γ
 change R.z129 Q X at hag
 have hSG:=W.z312 v X ps
 have hGsolid:G.z49 G.live:=by
  simpa only [G,z338] using! W.z509 v X ps W.live h.all_solid
 have hi:=hout.z770 G v X S route γ (k:=k-1) hG hGsolid (by omega) (by simpa [G] using! hX) hGS
  (fun e _ => by simpa [G] using! hr e) (fun c _ => hγ c) ?_ ?_
 ·refine ⟨route,γ,hr,hγ,hsum,hQ,?_,hValid,hl,hct,hRegistry,hcount,fun c hc => (hValues c hc).1⟩
  exact hi.2.z1495 v hag (by simp [G])
 ·simpa only [G,z718] using! hsum.trans (congrFun hSG.2.2.2.1 X).symm
 ·rintro ⟨c,hcc,hcx,hcv⟩
  have hOld:W.z176 v:=⟨c,by simpa [G] using! hcc,(hgain c hcx).trans_lt hcv⟩
  have hb:=hbudget (h.pebbles_ge hOld)
  rw [hpc] at hb
  simpa only [G,z5,z338] using! hb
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
theorem z1150 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)) (hW:W.z6 v) (hX:X∈W.z0) :
  (W.z135 v X ps).z6 v:=
 W.z1151 v _ _ hW
  (fun e he => (z511 v ps e).mp he |>.2) (fun _ _ => hX)
theorem z712 (W:z1 Id C) (v:Id→ ℝ)
  (X:C) (ps:List (Id × Id)) {q:Id} (hq:q∈W.solids X) :
  q∈(W.z135 v X ps).solids X:=by
 obtain ⟨hl,ho⟩:=(z8 W X q).mp hq
 apply (z8 _ _ _).mpr
 refine ⟨Finset.mem_union_left _ hl,?_⟩
 by_cases hz:q∈z354 v ps
 ·exact W.z407 _ _ hz
 ·exact (W.z507 _ _ hz).trans ho
end z1
namespace z1
section
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
theorem z1145 (W:z1 Id C) (v:Id→ ℝ)
  (Z:Finset Id) (route:Id→ C) (hz:∀ e∈Z,v e=0) (c:C) :
  (W.z106 Z route).water v c= W.water v c:=by
 classical
 unfold water
 simp only [z748,Finset.sum_filter]
 congr 1
 exact W.z1122 (fun e => if ¬ IsPebble v e then v e else 0) Z route
  (fun e he => by simp [hz e he]) c
theorem z1534 (W:z1 Id C) (v:Id→ ℝ)
  (Z:Finset Id) (route:Id→ C) (hz:∀ e∈Z,v e=0) (c:C) :
  (W.z106 Z route).pebbles v c= W.pebbles v c:=by
 classical
 ext e
 by_cases hp:IsPebble v e
 ·have hpos:0 < v e:=lt_of_lt_of_le (by norm_num) hp
  obtain ⟨hl,ho⟩:=W.z1540 v Z route hz hpos
  simp only [pebbles,Finset.mem_filter,hp,and_true,z8,hl,ho]
 ·simp [pebbles,hp]
omit [DecidableEq C] in
theorem z1402 (W:z1 Id C)
  (Z:Finset Id) (route:Id→ C) (h:W.z49 W.live) :
  (W.z106 Z route).z49 (W.z106 Z route).live:=by
 intro e he
 refine ⟨he,?_⟩
 by_cases hz:e∈Z
 ·exact ⟨route e,W.z407 Z route hz⟩
 ·obtain ⟨_,c,hc⟩:=h e ((Finset.mem_union.mp he).resolve_right hz)
  exact ⟨c,(W.z507 Z route hz).trans hc⟩
theorem z57.z106 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z57 v k) (Z:Finset Id) (route:Id→ C)
  (hz:∀ e∈Z,v e=0) (hZ:Z⊆W.live) :
  (W.z106 Z route).z57 v k:=by
 classical
 have hl:=W.z565 Z route hZ
 have hw:(W.z106 Z route).z18 v= W.z18 v:=by
  simp only [z18,hl]
 have hp:(W.z106 Z route).z5 v= W.z5 v:=by
  unfold z5
  rw [hl]
 have hv:=W.z622 v Z route hz
 refine ⟨W.z1402 Z route h.all_solid,?_,?_,?_,?_,?_,?_⟩
 ·intro c hc
  simpa only [z491,hv] using! h.actual c hc
 ·intro c hc hd
  simpa only [z491,hw,W.z1145 v Z route hz] using!
   h.reservoir c hc (by simpa only [hv] using! hd)
 ·intro c hc hd
  simpa only [z2,W.z1534 v Z route hz,z491] using!
   h.capacity c hc (by simpa only [hv] using! hd)
 ·rintro ⟨c,hc,hd⟩
  rw [hp]
  exact h.pebbles_ge ⟨c,hc,by simpa only [hv] using! hd⟩
 ·rintro ⟨c,hc,hd⟩
  obtain ⟨q,hq,hb⟩:=h.minimum ⟨c,hc,by simpa only [hv] using! hd⟩
  refine ⟨q,?_,?_⟩
  ·simpa only [z355,hp] using! hq
  ·simpa only [z625,z491,hw] using! hb
 ·simpa only [z625,z491,hw] using! h.entry_absolute
omit [DecidableEq Id] in
theorem z1144 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (route:ℕ→ C) (c:C) :
  (W.z69 n route).water (z30 v) c= W.water v c:=by
 classical
 unfold water
 rw [z937,Finset.sum_filter,z1087,Finset.sum_map,
  Finset.sum_disjSum]
 simp [z30,z166,Finset.sum_filter,IsPebble]
omit [DecidableEq Id] in
theorem z1533 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (route:ℕ→ C) (c:C) :
  (W.z69 n route).pebbles (z30 v) c=
   ((W.pebbles v c).disjSum (∅:Finset ℕ)).map toLex.toEmbedding:=by
 classical
 ext e
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e => simp [pebbles,z8,z69,z30,z166,IsPebble]
  | inr e =>
   norm_num [pebbles,z8,z69,z30,z166,IsPebble]
   intro a _ _ _ h
   cases h
omit [DecidableEq Id] in
theorem z1529 (W:z1 Id C) (v:Id→ ℝ)
  (n:ℕ) (route:ℕ→ C) (c:C) :
  (W.z69 n route).z2 (z30 v) c= W.z2 v c:=by
 simp [z2,z1533]
omit [DecidableEq Id] [DecidableEq C] in
theorem z1401 (W:z1 Id C)
  (n:ℕ) (route:ℕ→ C) (h:W.z49 W.live) :
  (W.z69 n route).z49 (W.z69 n route).live:=by
 intro e he
 refine ⟨he,?_⟩
 induction e using Lex.rec with | h e =>
  cases e with
  | inl e =>
   obtain ⟨_,c,hc⟩:=h e (by simpa [z69] using! he)
   exact ⟨c,hc⟩
  | inr e => exact ⟨route e,rfl⟩
omit [DecidableEq Id] in
theorem z57.z69 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z57 v k) (n:ℕ) (route:ℕ→ C) :
  (W.z69 n route).z57 (z30 v) k:=by
 classical
 have hv:=W.z621 v n route
 have hw:=W.z854 v n route
 refine ⟨W.z1401 n route h.all_solid,?_,?_,?_,?_,?_,?_⟩
 ·intro c hc
  simpa only [z490,hv] using! h.actual c hc
 ·intro c hc hd
  simpa only [z490,hw,W.z1144 v n route] using!
   h.reservoir c hc (by simpa only [hv] using! hd)
 ·intro c hc hd
  simpa only [W.z1529 v n route,z490] using!
   h.capacity c hc (by simpa only [hv] using! hd)
 ·rintro ⟨c,hc,hd⟩
  rw [W.z877]
  exact h.pebbles_ge ⟨c,hc,by simpa only [hv] using! hd⟩
 ·rintro ⟨c,hc,hd⟩
  obtain ⟨q,hq,hb⟩:=h.minimum ⟨c,hc,by simpa only [hv] using! hd⟩
  refine ⟨toLex (Sum.inl q),⟨?_,?_⟩,?_⟩
  ·simpa [z5,z69,z30,z166] using! hq.1
  ·intro e he
   induction e using Lex.rec with | h e =>
    cases e with
    | inl e => exact hq.2 e (by simpa [z5,z69,
      z30,z166] using! he)
    | inr e =>
     have hf:(2:ℝ)/9≤0:=(Finset.mem_filter.mp he).2
     norm_num at hf
  ·simpa only [z899,z490,hw,z30,
    z166,ofLex_toLex] using! hb
 ·simpa only [z899,z490,hw] using! h.entry_absolute
end
section
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z57.z138 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z57 v k) (n:ℕ) (c:C) :
  (W.z138 v n c).z57 (z30 v) k:=by
 classical
 unfold z1.z138
 apply z57.z106 _ _ (h.z69 W v _ _)
 ·intro e he
  exact (Finset.mem_filter.mp he).2
 ·exact Finset.Subset.trans (Finset.filter_subset _ _) (z671 _ _ _)
theorem z57.z135 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z57 v k) (X:C) (ps:List (Id × Id))
  (hl:∀ p∈ps,p.2∈W.live) :
  (W.z135 v X ps).z57 v k:=by
 unfold z1.z135
 apply h.z106 W v _ _ (fun e he => (z511 v ps e).mp he |>.2)
 exact z1127 W v ps hl
end
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z57.z1583 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hk:2≤ k) (hc:W.z0.card= k) (rule:z31)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)} {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (hranks:step.ranks= z12 k rule)
  (i:ι) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z57 v k) (hv:W.z7 v w i U) :
  ∃ Z∈W.z0,
   let P:=W.z138 v (rule.level*k+1) Z
   let pv:=z30 v
   ∃ hlen:rule.level*k+1≤(z4 pv P.live.toList).length,
   ∃ X∈P.z0,∃ q:Fin (rule.level+1)→ Fin (rule.level*k+1),
    StrictMono q∧
    (∀ s,(z4 pv P.live.toList)[(q s).val]'(lt_of_lt_of_le (q s).isLt hlen)∈P.solids X)∧
    (∀ s,(q s).val≤ rule.level*(k-1)+s.val)∧
    let ps:=z75 (z4 pv P.live.toList) rule.level k (by omega) hlen q
    let B:=P.z135 pv X ps
    let S:=(z22 (z4 pv P.live.toList) (z12 k rule)).toFinset
    ∃ (route:(Id ⊕ₗ ℕ)→ C) (γ:C→ ℝ),
     let G:=B.z81 pv X ps
     let Q:=G.z11 pv X S route γ
     (∀ e,route e∈W.z0.erase X)∧(∀ c,0≤γ c)∧
     (∑ c∈W.z0.erase X,γ c)= G.fluid X∧
     Q.z6 pv∧Q.z57 pv (k-1)∧Q.z7 pv w i nextU∧
     Q.live= P.live \ S∧Q.z0= W.z0.erase X∧
     Q.registry=∅∧Q.z0.card+1= k∧
     (∀ c∈Q.z0,W.z3 v c≤ Q.z3 pv c):=by
 classical
 obtain ⟨Z,hZ⟩:=Finset.card_pos.mp (show 0 < W.z0.card by omega)
 let P:=W.z138 v (rule.level*k+1) Z
 let pv:=z30 v
 have hPW:P.z6 pv:=W.z1734 v _ Z hW hZ
 have hPI:P.z57 pv k:=h.z138 W v _ Z
 have hPV:P.z7 pv w i U:=W.z1546 v _ Z hW.1.value_nonneg hv
 have hlen:rule.level*k+1≤(z4 pv P.live.toList).length:=by
  simpa only [P,z85,Finset.length_toList,z879] using!
   (le_max_right W.live.card (rule.level*k+1))
 have howners:∀ j:Fin (rule.level*k+1),∃ c∈P.z0,
   (z4 pv P.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈P.solids c:=by
  intro j
  have hl:(z4 pv P.live.toList)[j.val]'(lt_of_lt_of_le j.isLt hlen)∈P.live:=
   Finset.mem_toList.mp ((z47 pv P.live.toList _).mp (List.getElem_mem _))
  obtain ⟨_,c,hc'⟩:=hPI.all_solid _ hl
  exact ⟨c,hPW.1.location_mem _ hl c hc',(P.z8 c _).mpr ⟨hl,hc'⟩⟩
 obtain ⟨X,hX,q,hmono,hcar,hbound,_,_⟩:=
  P.z815 (z4 pv P.live.toList) rule.level k (by omega) hc hlen
   (z38 pv P.live.nodup_toList) howners
 let ps:=z75 (z4 pv P.live.toList) rule.level k (by omega) hlen q
 let B:=P.z135 pv X ps
 have htlive:∀ p∈ps,p.2∈P.live:=by
  intro p hp
  obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hp
  exact Finset.mem_toList.mp ((z47 pv P.live.toList _).mp (List.getElem_mem _))
 have hBL:B.live= P.live:=P.z775 pv X ps htlive
 have horder:z4 pv B.live.toList= z4 pv P.live.toList:=by rw [hBL]
 have hBW:B.z6 pv:=P.z1150 pv X ps hPW hX
 have hBI:B.z57 pv k:=hPI.z135 P pv X ps htlive
 have hBV:B.z7 pv w i U:=by simpa only [z7,hBL] using! hPV
 have hBlen:rule.level*k+1≤(z4 pv B.live.toList).length:=by simpa only [horder] using! hlen
 have hBcar:∀ s,(z4 pv B.live.toList)[(q s).val]'
   (lt_of_lt_of_le (q s).isLt hBlen)∈B.solids X:=by
  intro s
  simpa only [horder] using! P.z712 pv X ps (hcar s)
 obtain ⟨route,γ,hr,hγ,hsum,hQ,hI,hV,hl,hct,hreg,hcount,hvalues⟩:=
  hBI.z1585 B pv X hk hc rule step hranks i ho hn hBW hBV hX hBlen q hmono hBcar hbound
 simp only [horder] at hr hsum hQ hI hV hl hct hreg hcount hvalues
 refine ⟨Z,hZ,hlen,X,hX,q,hmono,hcar,hbound,route,γ,hr,hγ,hsum,hQ,hI,hV,?_,hct,?_,hcount,?_⟩
 ·simpa only [hBL] using! hl
 ·exact hreg.trans (hBI.all_solid.z808 B)
 ·intro c hcc
  have hh:=hvalues c hcc
  rw [P.z895 pv X ps c,W.z1219 v _ Z c] at hh
  exact hh
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [LinearOrder Id] [DecidableEq C] in
theorem z982 (L:List ℝ) (value loss cap:ℝ)
  (hr:z141 L value) (hl:0≤ loss) (hcap:loss < cap)
  (hold:∀ d∈L,d < cap):∀ d∈z34 L (value-loss),d < cap:=by
 rcases z468 L value loss hr hl with he | ⟨x,hx,hxl,he⟩
 ·simpa only [he] using! hold
 ·intro d hd
  rw [he,List.mem_append,List.mem_singleton] at hd
  rcases hd with hd | rfl
  ·exact hold d hd
  ·exact hxl.trans_lt hcap
omit [LinearOrder Id] [DecidableEq C] in
theorem z1410 (L:List ℝ) (value loss oldWater added h:ℝ)
  (hr:z141 L value) (hl:0≤ loss) (hh:0≤ h)
  (hW:0≤ oldWater) (ha:h < added)
  (hold:value < 1→ (L.length:ℝ)*h < oldWater) :
  ((z34 L (value-loss)).length:ℝ)*h < oldWater+added:=by
 have hc:=z699 L value loss hr hl
 have hc':((z34 L (value-loss)).length:ℝ)≤ L.length+1:=by exact_mod_cast hc
 by_cases hd:value < 1
 ·have hres:=hold hd
  nlinarith
 ·have hnil:L=[]:=(z180 hr.1).mp (by
   rw [hr.2,(z71 _).mpr (le_of_not_gt hd)])
  have hlen0:L.length=0:=by simp [hnil]
  simp only [hlen0,Nat.cast_zero,zero_add] at hc'
  nlinarith
theorem z57.z1312 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z57 v k) (hW:W.z6 v)
  {X Y:C} (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  {a q:Id} (ha:a∈W.solids X) (hq:q∈W.solids Y)
  (hpositive:(∑ e∈(W.solids X).erase a,v e) < v q→
   W.z355 v q∧(∀ e∈(W.solids X).erase a,¬ IsPebble v e)∧
   (2/9+W.z18 v < ∑ e∈(W.solids X).erase a,v e)∧
   (v q-(∑ e∈(W.solids X).erase a,v e) < v q-(2/9+W.z18 v))∧
   (v q-(∑ e∈(W.solids X).erase a,v e) < 1/6-W.z18 v)) :
  let Q:=W.z11 v X {a,q} (fun _ => Y) (z21 (W.fluid X) Y)
  (∀ c∈Q.z0,Q.z3 v c < 1→
   ((Q.deficits c).length:ℝ)*(2/9+W.z18 v) < Q.water v c)∧
  (∀ c∈Q.z0,∀ d∈Q.deficits c,∀ e∈Q.z5 v,
   d < v e-(2/9+W.z18 v))∧
  (∀ c∈Q.z0,∀ d∈Q.deficits c,d < 1/6-W.z18 v)∧
  (Q.z176 v→ W.z176 v∨IsPebble v q):=by
 classical
 let Q:=W.z11 v X {a,q} (fun _ => Y) (z21 (W.fluid X) Y)
 let rem:=∑ e∈(W.solids X).erase a,v e
 let wat:=∑ e∈(W.solids X).erase a,z185 v e
 have hvals:=W.z1406 v hW.1 h.all_solid hX hY hXY ha hq
 change Q.z3 v Y= W.z3 v Y+(rem-v q)∧
  Q.deficits Y= z34 (W.deficits Y) (W.z3 v Y+(rem-v q))∧
  Q.water v Y= W.water v Y+(wat-z185 v q) at hvals
 have hqL:=((W.z8 Y q).mp hq).1
 have hs:({a,q}:Finset Id)⊆W.solids X ∪ W.solids Y:=Finset.insert_subset
  (Finset.mem_union_left _ ha) (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hq))
 have holdpeb {e:Id} (he:e∈Q.z5 v):e∈W.z5 v:=
  (W.z105 v e).mpr ⟨Finset.sdiff_subset ((Q.z105 v e).mp he).1,
   ((Q.z105 v e).mp he).2⟩
 have hwat0:0≤ wat:=Finset.sum_nonneg (fun e he => by
  unfold z185
  split_ifs
  ·exact le_rfl
  ·exact hW.1.value_nonneg e ((W.z8 X e).mp (Finset.mem_of_mem_erase he)).1)
 have hdd:=W.z175 v
 have hh:0≤(2/9:ℝ)+W.z18 v:=by linarith
 have hrecipient :
   (Q.z3 v Y < 1→ ((Q.deficits Y).length:ℝ)*(2/9+W.z18 v) < Q.water v Y)∧
   (∀ d∈Q.deficits Y,∀ e∈Q.z5 v,d < v e-(2/9+W.z18 v))∧
   (∀ d∈Q.deficits Y,d < 1/6-W.z18 v)∧
   (Q.z3 v Y < 1→ W.z3 v Y < 1∨IsPebble v q):=by
  by_cases hloss:rem < v q
  ·obtain ⟨hmin,hnp,hwater,hlrho,hlabs⟩:=hpositive hloss
   have hpq:=((W.z105 v q).mp hmin.1).2
   have hwat:wat= rem:=Finset.sum_congr rfl (fun e he => by simp [z185,hnp e he])
   have hg:W.z3 v Y+(rem-v q)= W.z3 v Y-(v q-rem):=by ring
   have hl0:0≤ v q-rem:=by linarith
   rw [hwat,show z185 v q=0 by simp [z185,hpq],sub_zero] at hvals
   refine ⟨?_,?_,?_,fun _ => Or.inr hpq⟩
   ·intro _
    rw [hvals.2.1,hvals.2.2,hg]
    exact z1410 _ _ _ _ _ _ (hW.2 Y hY) hl0 hh (W.z1732 v hW.1 hY)
     hwater (h.reservoir Y hY)
   ·intro d hd e he
    rw [hvals.2.1,hg] at hd
    have hqcap:=z982 _ _ _ _ (hW.2 Y hY) hl0 hlrho
     (fun d hd => h.z399 W v hY hd hmin.1) d hd
    exact hqcap.trans_le (sub_le_sub_right (hmin.2 e (holdpeb he)) _)
   ·intro d hd
    rw [hvals.2.1,hg] at hd
    exact z982 _ _ _ _ (hW.2 Y hY) hl0 hlabs (h.entry_absolute Y hY) d hd
  ·have hg:0≤ rem-v q:=sub_nonneg.mpr (le_of_not_gt hloss)
   refine ⟨?_,?_,?_,fun hd => Or.inl (by rw [hvals.1] at hd; linarith)⟩
   ·intro hd
    rw [hvals.1] at hd
    rw [hvals.2.1]
    by_cases hwater:W.water v Y≤ Q.water v Y
    ·exact z449 _ _ _ _ _ _ (hW.2 Y hY) hg hh hwater (h.reservoir Y hY) hd
    ·have hpq:¬ IsPebble v q:=by
      intro hp
      have hn:z185 v q=0:=by simp [z185,hp]
      exact hwater (by rw [hvals.2.2,hn]; linarith)
     have hex:∃ e∈(W.solids X).erase a,IsPebble v e:=by
      by_contra he
      push_neg at he
      have hw:wat= rem:=Finset.sum_congr rfl (fun e hee => by simp [z185,he e hee])
      exact hwater (by rw [hvals.2.2,hw,show z185 v q= v q by simp [z185,hpq]]; linarith)
     obtain ⟨e,he,hep⟩:=hex
     have heL:=((W.z8 X e).mp (Finset.mem_of_mem_erase he)).1
     have heP:=(W.z105 v e).mpr ⟨heL,hep⟩
     have heval:v e≤ rem:=Finset.single_le_sum (fun f hf => hW.1.value_nonneg f
      ((W.z8 X f).mp (Finset.mem_of_mem_erase hf)).1) he
     have hqval:=W.z264 v hqL hpq
     apply z979 _ _ _ _ _ (v e) (W.z18 v)
      (hW.2 Y hY) hdd (W.z321 v) (by linarith)
      (fun d hd => h.z399 W v hY hd heP) ?_ (h.reservoir Y hY) hd hep
     rw [hvals.2.2,show z185 v q= v q by simp [z185,hpq]]
     linarith
   ·intro d hd e he
    rw [hvals.2.1] at hd
    exact z192 _ _ _ _ (hW.2 Y hY) hg
     (fun x hx => h.z399 W v hY hx (holdpeb he)) d hd
   ·intro d hd
    rw [hvals.2.1] at hd
    exact z192 _ _ _ _ (hW.2 Y hY) hg (h.entry_absolute Y hY) d hd
 have hother (c:C) (hc:c∈Q.z0) (hcy:c≠Y) :
   Q.z3 v c= W.z3 v c∧Q.deficits c= W.deficits c∧Q.water v c= W.water v c:=by
  have he:=W.z223 v X Y c {a,q} hs hc hcy h.actual
  refine ⟨he.1,he.2,?_⟩
  have hsol:=W.z243 v X Y c {a,q} hs hc hcy
  have hflu:=W.z441 v X Y c {a,q} hcy
  change Q.solids c= W.solids c at hsol
  change Q.fluid c= W.fluid c at hflu
  simp only [water,hsol,hflu]
 refine ⟨?_,?_,?_,?_⟩
 ·intro c hc hd
  by_cases he:c= Y
  ·subst c; exact hrecipient.1 hd
  ·obtain ⟨hv,hl,hw⟩:=hother c hc he
   rw [hv] at hd
   rw [hl,hw]
   exact h.reservoir c (Finset.mem_of_mem_erase hc) hd
 ·intro c hc d hd e he
  by_cases hy:c= Y
  ·subst c; exact hrecipient.2.1 d hd e he
  ·rw [(hother c hc hy).2.1] at hd
   exact h.z399 W v (Finset.mem_of_mem_erase hc) hd (holdpeb he)
 ·intro c hc d hd
  by_cases hy:c= Y
  ·subst c; exact hrecipient.2.2.1 d hd
  ·rw [(hother c hc hy).2.1] at hd
   exact h.entry_absolute c (Finset.mem_of_mem_erase hc) d hd
 ·rintro ⟨c,hc,hd⟩
  by_cases hy:c= Y
  ·subst c
   exact (hrecipient.2.2.2 hd).imp (fun hh => ⟨Y,hY,hh⟩) id
  ·exact Or.inl ⟨c,Finset.mem_of_mem_erase hc,by rwa [← (hother c hc hy).1]⟩
theorem z57.z1030 (W:z1 Id C) (v:Id→ ℝ)
  {k j:ℕ} (h:W.z57 v k) (hj:k≤ j) {a q:Id}
  (hq:q∈W.live) (hqj:(z4 v W.live.toList).idxOf q= j)
  (hd:W.z176 v∨IsPebble v q) :
  k-1≤(W.z5 v).card-(({a,q}:Finset Id).filter (IsPebble v)).card:=by
 classical
 by_cases hqp:IsPebble v q
 ·have hP:=(W.z64 v q hq).mp hqp
  rw [hqj] at hP
  have htwo:(({a,q}:Finset Id).filter (IsPebble v)).card≤2:=
   (Finset.card_filter_le _ _).trans (Finset.card_insert_le _ _ |>.trans (by simp))
  omega
 ·have hdef:=hd.resolve_right hqp
  have hP:=h.pebbles_ge hdef
  have hsub:({a,q}:Finset Id).filter (IsPebble v)⊆{a}:=by
   intro e he
   obtain ⟨he,hp⟩:=Finset.mem_filter.mp he
   rcases Finset.mem_insert.mp he with rfl | he
   ·simp
   ·have he:e= q:=Finset.mem_singleton.mp he
    subst e; exact False.elim (hqp hp)
  have hone:(({a,q}:Finset Id).filter (IsPebble v)).card≤1:=by
   simpa only [Finset.card_singleton] using! Finset.card_le_card hsub
  omega
theorem z57.z1315 (W:z1 Id C) (v:Id→ ℝ)
  {k j:ℕ} (h:W.z57 v k) (hW:W.z6 v)
  (hk:1 < k) (hj:k≤ j)
  {X Y:C} (hX:X∈W.z0) (hY:Y∈W.z0) (hXY:X≠Y)
  {a q:Id} (ha:a∈W.solids X) (hq:q∈W.solids Y)
  (ha0:(z4 v W.live.toList).idxOf a=0)
  (hqj:(z4 v W.live.toList).idxOf q= j)
  (haBound:v a < (7/9:ℝ)) (hqBound:v q < (7/18:ℝ))
  (hsize:(W.live.card:ℝ)*G₀.eps < 2/9)
  (later:∀ e∈W.live,j < (z4 v W.live.toList).idxOf e→ v a+v e < (7/9:ℝ)) :
  let Q:=W.z11 v X {a,q} (fun _ => Y) (z21 (W.fluid X) Y)
  Q.z6 v∧Q.z57 v (k-1):=by
 classical
 let Q:=W.z11 v X {a,q} (fun _ => Y) (z21 (W.fluid X) Y)
 have hqL:=((W.z8 Y q).mp hq).1
 have haL:=((W.z8 X a).mp ha).1
 have hloc:=h.z1312 W v hW hX hY hXY ha hq
  (W.z1417 v hW h hX ha hqL ha0 hqj haBound hqBound hsize later)
 have hS:({a,q}:Finset Id)⊆W.solids X ∪ W.solids Y:=Finset.insert_subset
  (Finset.mem_union_left _ ha) (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hq))
 have hQ:=W.z189 v X Y {a,q} hW hX hY hXY hS
 refine ⟨hQ,W.z762 Q v (by omega) hQ
  (W.z765 v X {a,q} _ _ h.all_solid) Finset.sdiff_subset ?_
  hloc.1 hloc.2.1 hloc.2.2.1⟩
 intro hd
 have hb:=h.z1030 W v hj (a:=a) hqL hqj (hloc.2.2.2 hd)
 rw [W.z506 Q v {a,q}
  (Finset.insert_subset haL (Finset.singleton_subset_iff.mpr hqL)) rfl]
 exact hb
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
omit [DecidableEq ι] in
theorem z985 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)) {j:ℕ}
  (hl:z608 A.toList (z17 U) (z36 w α) j)
  (h0:¬ z41 A.toList (z17 U) (z36 w α) (z12 A.card .r0)) :
  j < U.card:=by
 by_contra hh
 have hnone:(z17 U)[j]?= none:=List.getElem?_eq_none_iff.mpr (by
  simpa only [z463] using! Nat.le_of_not_gt hh)
 have heq:z22 (z17 U) (z23 j)=
   z22 (z17 U) (z12 A.card .r0):=by
  simp only [z22,z23,z12,List.filterMap_cons,List.filterMap_nil,hnone]
 exact h0 (by simpa only [z41,heq] using! hl.2.1)
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1419 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι) (A:Finset ι) (U:Finset (Fin m))
  (hi:i∈A) (hα:α i=1) (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z57 v A.card)
  (hv:W.z7 v w i U) (hc:W.live.card= U.card) {j:ℕ}
  (hl:z608 A.toList (z17 U) (z36 w α) j)
  (hR:∀ r,r=.r0∨r=.r1∨r=.r2→
   ¬ z41 A.toList (z17 U) (z36 w α) (z12 A.card r)) :
  ∃ (a q:Id) (X Y:C),a≠q∧a∈W.solids X∧q∈W.solids Y∧
   X∈W.z0∧Y∈W.z0∧
   (z4 v W.live.toList).idxOf a=0∧
   (z4 v W.live.toList).idxOf q= j∧
   (z22 (z4 v W.live.toList) (z23 j)).toFinset={a,q}∧
   v a < (7/9:ℝ)∧v q < (7/18:ℝ)∧
   (∀ e∈W.live,j < (z4 v W.live.toList).idxOf e→ v a+v e < (7/9:ℝ))∧
   Nonempty (z83 (z17 U) (z4 v W.live.toList)
    (fun g => decide (g∈z27 U (z23 j))) (fun e => decide (e∈({a,q}:Finset Id)))):=by
 classical
 have hk:0 < A.card:=Finset.card_pos.mpr ⟨i,hi⟩
 have hkj:A.card≤ j:=by simpa only [Finset.length_toList] using! hl.1
 have hj:0 < j:=hk.trans_le hkj
 have hlen:j < (z4 v W.live.toList).length:=by
  simpa only [z85,Finset.length_toList,hc] using! z985 w α A U hl (hR .r0 (Or.inl rfl))
 have hzero:0 < (z4 v W.live.toList).length:=hj.trans hlen
 let a:=(z4 v W.live.toList)[0]'hzero
 let q:=(z4 v W.live.toList)[j]'hlen
 have haL:a∈W.live:=Finset.mem_toList.mp ((z47 v _ a).mp (List.getElem_mem hzero))
 have hqL:q∈W.live:=Finset.mem_toList.mp ((z47 v _ q).mp (List.getElem_mem hlen))
 have hnod:=z38 v W.live.nodup_toList
 have ha0:(z4 v W.live.toList).idxOf a=0:=hnod.idxOf_getElem 0 hzero
 have hqj:(z4 v W.live.toList).idxOf q= j:=hnod.idxOf_getElem j hlen
 have haq:a≠q:=by intro he; have hr:=hnod.getElem_inj_iff.mp he; omega
 obtain ⟨_,X,hXa⟩:=h.all_solid a haL
 obtain ⟨_,Y,hYq⟩:=h.all_solid q hqL
 have hs:(z22 (z4 v W.live.toList) (z23 j)).toFinset={a,q}:=by
  simp [z23,z22,List.getElem?_eq_getElem hzero,List.getElem?_eq_getElem hlen,a,q]
 have h0:=z420 w α i U hk .r0 hα
  (z137 w α i A U _ hi (hR .r0 (Or.inl rfl)))
 have h1:=W.z442 v w α i U hk hα ho hn hv
  (z137 w α i A U _ hi (hR .r1 (Or.inr (Or.inl rfl)))) hkj
 have hav:v a < (7/9:ℝ):=by
  have hh:=hv 0
  simp only [z12,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h0
  rw [← ha0,W.z60 v a haL,ha0] at hh
  exact hh.trans_lt h0
 have hqv:v q < (7/18:ℝ):=by rwa [← hqj,W.z60 v q hqL] at h1
 have hlate:∀ e∈W.live,j < (z4 v W.live.toList).idxOf e→ v a+v e < (7/9:ℝ):=by
  intro e he hjr
  let r:=(z4 v W.live.toList).idxOf e
  have hf:=z137 w α i A U _ hi (hl.2.2 r hjr)
  have hb:w.toValuation.val i (z27 U (z23 r)) < (7/9:ℝ):=by
   simpa [z36,z27,hα] using! lt_of_not_ge hf
  rw [z316 w i U _ (z1029 (by omega))] at hb
  simp only [z23,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hb
  have ha':=hv 0
  have he':=hv r
  rw [← ha0,W.z60 v a haL,ha0] at ha'
  rw [W.z60 v e he] at he'
  linarith
 refine ⟨a,q,X,Y,haq,(W.z8 X a).mpr ⟨haL,hXa⟩,(W.z8 Y q).mpr ⟨hqL,hYq⟩,
  hW.1.location_mem a haL X hXa,hW.1.location_mem q hqL Y hYq,ha0,hqj,hs,hav,hqv,hlate,?_⟩
 refine ⟨?_⟩
 rw [← hs]
 have hf:∀ r∈z23 j,r < (z4 v W.live.toList).length:=by
  intro r hr; simp only [z23,List.mem_cons,List.not_mem_nil,or_false] at hr; omega
 simpa only [z27,List.mem_toFinset] using!
  z416 (z17 U) (z4 v W.live.toList) (z23 j) (z23 j)
   id (z145 U) hnod hzero (fun _ h => h) (fun _ _ _ _ hh => hh) (fun _ _ => le_rfl) hf
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
variable [hsmall:Fact ((m:ℝ)*G₀.eps < 2/9)]
theorem z1422 (U:Finset (Fin m)) {j:ℕ} (hj:0 < j) (hlen:j < U.card) :
  (z27 U (z23 j)).card=2:=by
 have hjL:j < (z17 U).length:=by simpa only [z463] using! hlen
 have hzero:0 < (z17 U).length:=hj.trans hjL
 have hne:(z17 U)[0]'hzero≠(z17 U)[j]'hjL:=by
  intro he
  have hh:=(z145 U).getElem_inj_iff.mp he
  omega
 simp [z27,z23,z22,List.getElem?_eq_getElem hzero,List.getElem?_eq_getElem hjL,hne]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1418 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)}
  {bundles nextBundles:z13 ι (Fin m)}
  (step:z19 w α A U bundles nextA nextU nextBundles)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z57 v A.card)
  (hc:W.z0.card= A.card) (hlive:W.live.card= U.card)
  (hv:W.z7 v w i U) {j:ℕ} (hranks:step.ranks= z23 j)
  (hl:z608 A.toList (z17 U) (z36 w α) j)
  (hR:∀ r,r=.r0∨r=.r1∨r=.r2→
   ¬ z41 A.toList (z17 U) (z36 w α) (z12 A.card r)) :
  let S:=(z22 (z4 v W.live.toList) (z23 j)).toFinset
  ∃ X∈W.z0,∃ (route:Id→ C) (γ:C→ ℝ),
   let Q:=W.z11 v X S route γ
   Q.z6 v∧Q.z57 v nextA.card∧Q.z7 v w i nextU∧
   Q.z0.card= nextA.card∧Q.live.card= nextU.card∧
   Q.live= W.live \ S∧Q.registry=∅:=by
 classical
 have hnxt:0 < nextA.card:=Finset.card_pos.mpr ⟨i,by
  rw [step.next_active]; exact Finset.mem_erase.mpr ⟨hne.symm,hi⟩⟩
 have hnext:=step.z46
 have hk:1 < A.card:=by omega
 have hkj:A.card≤ j:=by simpa only [Finset.length_toList] using! hl.1
 obtain ⟨a,q,X,Y,haq,ha,hq,hX,hY,ha0,hqj,hS,hav,hqv,hlater,⟨cert⟩⟩:=
  W.z1419 v w α i A U hi hα ho hn hW h hv hlive hl hR
 let S:=(z22 (z4 v W.live.toList) (z23 j)).toFinset
 change S={a,q} at hS
 have haL:=((W.z8 X a).mp ha).1
 have hqL:=((W.z8 Y q).mp hq).1
 have hcert:z83 (z17 U) (z4 v W.live.toList)
   (fun g => decide (g∈z27 U step.ranks)) (fun e => decide (e∈S)):=by
  simpa only [hranks,hS] using! cert
 have hSlive:S⊆W.live:=by rw [hS]; exact Finset.insert_subset haL (Finset.singleton_subset_iff.mpr hqL)
 have hSsize:S.card=2:=by simp [hS,haq]
 have hRealSize:(z27 U step.ranks).card=2:=by
  rw [hranks]
  exact z1422 U (by omega) (z985 w α A U hl (hR .r0 (Or.inl rfl)))
 have finish (route:Id→ C) (γ:C→ ℝ)
   (hQ:(W.z11 v X S route γ).z6 v)
   (hI:(W.z11 v X S route γ).z57 v (A.card-1)) :
   let Q:=W.z11 v X S route γ
   Q.z6 v∧Q.z57 v nextA.card∧Q.z7 v w i nextU∧
   Q.z0.card= nextA.card∧Q.live.card= nextU.card∧Q.live= W.live \ S∧Q.registry=∅:=by
  refine ⟨hQ,?_,W.z117 v X S route γ step i ho hn hv hcert,?_,?_,rfl,?_⟩
  ·have he:A.card-1= nextA.card:=by omega
   exact he ▸ hI
  ·change (W.z0.erase X).card= nextA.card
   rw [Finset.card_erase_of_mem hX,hc]
   omega
  ·change (W.live \ S).card= nextU.card
   rw [Finset.card_sdiff_of_subset hSlive,hSsize,hlive,step.next_goods,
    Finset.card_sdiff_of_subset (z459 U step.ranks),hRealSize]
  ·exact hI.all_solid.z808 _
 refine ⟨X,hX,?_⟩
 by_cases hXY:X= Y
 ·subst Y
  have hsX:S⊆W.solids X:=by
   rw [hS]; exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hq)
  obtain ⟨route,γ,hroute,hγ,hsum⟩:=W.z234 v X hW.1 hX (by omega)
  have hb:W.z176 v→ A.card-1≤(W.z5 v).card-(S.filter (IsPebble v)).card:=by
   intro hd
   rw [hS]
   exact h.z1030 W v hkj hqL hqj (Or.inl hd)
  have hi:=h.z770 W v hW X S route γ (by omega:0 < A.card-1) hX hsX
   (fun e _ => hroute e) (fun c _ => hγ c) hsum hb
  exact ⟨route,γ,finish route γ hi.1 hi.2⟩
 ·let route:Id→ C:=fun _ => Y
  let γ:=z21 (W.fluid X) Y
  have hi:=h.z1315 W v hW hk hkj hX hY hXY ha hq ha0 hqj hav hqv (by
   rw [hlive]
   have hle:(U.card:ℝ)≤ m:=by exact_mod_cast (U.card_le_univ.trans (by simp))
   exact (mul_le_mul_of_nonneg_right hle G₀.pos.le).trans_lt hsmall.out) hlater
  change (W.z11 v X {a,q} route γ).z6 v∧
   (W.z11 v X {a,q} route γ).z57 v (A.card-1) at hi
  rw [← hS] at hi
  exact ⟨route,γ,finish route γ hi.1 hi.2⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z987 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hall:W.z49 W.live) :
  (∑ c∈W.z0,(W.solids c).card)= W.live.card:=by
 classical
 have hU:W.z0.biUnion W.solids= W.live:=by
  ext e
  simp only [Finset.mem_biUnion]
  constructor
  ·rintro ⟨c,_,hc⟩; exact ((W.z8 c e).mp hc).1
  ·intro he
   obtain ⟨_,c,hc⟩:=hall e he
   exact ⟨c,hW.location_mem e he c hc,(W.z8 c e).mpr ⟨he,hc⟩⟩
 rw [← hU,Finset.card_biUnion]
 intro c hc d hd hne
 exact W.z35 hne
omit [LinearOrder Id] in
theorem z57.z896 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z57 v k) (hW:W.z28 v)
  {c:C} (hc:c∈W.z0):0 < W.z3 v c:=by
 by_cases hd:W.z3 v c < 1
 ·have hr:=h.reservoir c hc hd
  have hv:=W.z1142 v hW c
  have hp:=W.z175 v
  have hl:(0:ℝ)≤(W.deficits c).length:=Nat.cast_nonneg _
  nlinarith
 ·linarith
theorem z57.z1444 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z57 v k) (hW:W.z28 v) :
  W.z0.card≤ W.live.card:=by
 classical
 have hpos (c:C) (hc:c∈W.z0):1≤(W.solids c).card:=by
  by_contra hh
  have hem:W.solids c=∅:=Finset.card_eq_zero.mp (by omega)
  have hv:=h.z896 W v hW hc
  rw [z3,h.all_solid.z641 W v hW hc,hem,Finset.sum_empty] at hv
  norm_num at hv
 have hs:=Finset.sum_le_sum hpos
 simpa only [Finset.sum_const_nat,W.z987 v hW h.all_solid,mul_one] using! hs
theorem z57.z1445 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z57 v k) (hW:W.z28 v)
  (hfirst:z10 W.live.toList v 0 < 1) :
  2*W.z0.card≤ W.live.card:=by
 classical
 have htwo (c:C) (hc:c∈W.z0):2≤(W.solids c).card:=by
  by_contra hh
  have hvpos:=h.z896 W v hW hc
  have hf:=h.all_solid.z641 W v hW hc
  have hn:0 < (W.solids c).card:=by
   by_contra hp
   have he:W.solids c=∅:=Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hp)
   simp [z3,hf,he] at hvpos
  obtain ⟨e,he⟩:=Finset.card_eq_one.mp (by omega:(W.solids c).card=1)
  have hem:e∈W.solids c:=by rw [he]; simp
  have heL:=((W.z8 c e).mp hem).1
  have hval:W.z3 v c= v e:=by simp [z3,hf,he]
  have hbound:=(W.z110 v heL).trans_lt hfirst
  have hd:W.z3 v c < 1:=by simpa only [hval] using! hbound
  have hr:=h.reservoir c hc hd
  have hlen:=W.z448 v h.actual hc hd
  have hlen':(1:ℝ)≤(W.deficits c).length:=by exact_mod_cast hlen
  have hdelta:=W.z175 v
  have hwater:W.water v c≤ W.z18 v:=by
   rw [z469,z3,hf,he,Finset.sum_singleton,zero_add]
   by_cases hp:IsPebble v e
   ·simpa [z185,hp] using! hdelta
   ·simpa [z185,hp] using! W.z264 v heL hp
  nlinarith
 have hs:=Finset.sum_le_sum htwo
 simpa only [Finset.sum_const_nat,W.z987 v hW h.all_solid,Nat.mul_comm] using! hs
end z1
theorem z764 {G:Type*} [DecidableEq G]
  (ids:List G) (ranks:List ℕ) (hn:ids.Nodup) (hr:ranks.Nodup)
  (hf:∀ r∈ranks,r < ids.length):(z22 ids ranks).toFinset.card= ranks.length:=by
 rw [List.toFinset_card_of_nodup (z520 hn hr)]
 have hlen:∀ rs:List ℕ,(∀ r∈rs,r < ids.length)→ (z22 ids rs).length= rs.length:=by
  intro rs
  induction rs with
  | nil => simp [z22]
  | cons r rs ih =>
   intro hfull
   have hb:=hfull r (by simp)
   have ht:=ih (fun s hs => hfull s (List.mem_cons_of_mem _ hs))
   simpa only [z22,List.filterMap_cons,List.getElem?_eq_getElem hb,List.length_cons] using! congrArg Nat.succ ht
 exact hlen ranks hf
theorem z1424 {m:ℕ} (U:Finset (Fin m)) {k:ℕ}
  (hk:2≤ k) (hM0:0 < U.card) (rule:z31)
  (hr:rule=.r0∨rule=.r1∨rule=.r2)
  (hM:rule≠.r0→ 2*k≤ U.card) :
  (z27 U (z12 k rule)).card+(rule.level*k+1-U.card)= rule.level+1:=by
 have full (r:z31) (hf:∀ j∈z12 k r,j < U.card) :
   (z27 U (z12 k r)).card= r.level+1:=by
  have hh:=z764 (z17 U) (z12 k r)
   (z145 U) (z347 (by omega) r) (by
    simpa only [z463] using! hf)
  simpa only [z27] using! hh.trans (by cases r <;> rfl)
 cases rule with
 | r0 =>
  have hc:=full .r0 (by intro j hj; simp [z12] at hj; subst j; exact hM0)
  simp only [z31.level] at hc ⊢
  omega
 | r1 =>
  have hm:=hM (by decide)
  have hc:=full .r1 (by intro j hj; simp only [z12,List.mem_cons,List.not_mem_nil,or_false] at hj; omega)
  simp only [z31.level] at hc ⊢
  omega
 | r2 =>
  have hm:=hM (by decide)
  by_cases he:U.card=2*k
  ·have hnone:(z17 U)[2*k]?= none:=List.getElem?_eq_none_iff.mpr (by simp [he])
   have hpacket:z22 (z17 U) (z12 k .r2)=
     z22 (z17 U) [2*k-2,2*k-1]:=by
    simp only [z22,z12,List.filterMap_cons,List.filterMap_nil,hnone]
   have hc:=z764 (z17 U) [2*k-2,2*k-1]
    (z145 U) (by simp; omega) (by
     intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
     simp only [z463]; omega)
   change (z22 (z17 U) (z12 k .r2)).toFinset.card+(2*k+1-U.card)=3
   rw [hpacket,hc,he]
   simp
  ·have hc:=full .r2 (by intro j hj; simp only [z12,List.mem_cons,List.not_mem_nil,or_false] at hj; omega)
   simp only [z31.level] at hc ⊢
   omega
 | r3 => simp at hr
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
omit [DecidableEq C] in
theorem z1425 (W:z1 Id C) (v:Id→ ℝ) (X:C)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)} {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (rule:z31) (hranks:step.ranks= z12 A.card rule)
  (hk:2≤ A.card) (hlive:W.live.card= U.card) (hM0:0 < U.card)
  (hr:rule=.r0∨rule=.r1∨rule=.r2)
  (hM:rule≠.r0→ 2*A.card≤ U.card) :
  let P:=W.z138 v (rule.level*A.card+1) X
  (P.live \ (z22 (z4 (z30 v) P.live.toList)
   (z12 A.card rule)).toFinset).card= nextU.card:=by
 classical
 let P:=W.z138 v (rule.level*A.card+1) X
 let ids:=z4 (z30 v) P.live.toList
 let S:=(z22 ids (z12 A.card rule)).toFinset
 have hP:P.live.card= max U.card (rule.level*A.card+1):=by rw [z879,hlive]
 have hlen:rule.level*A.card+1≤ ids.length:=by
  simp only [ids,z85,Finset.length_toList,hP]
  exact le_max_right _ _
 have hfull:∀ j∈z12 A.card rule,j < ids.length:=by
  intro j hj
  rw [z346 (by omega)] at hj
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hj
  have hh:s < rule.level+1:=List.mem_range.mp hs
  exact (z238 (by omega) rule.level ⟨s,hh⟩).trans_le hlen
 have hSc:S.card= rule.level+1:=(z764 ids _
  (z38 _ P.live.nodup_toList) (z347 (by omega) rule) hfull).trans
  (by cases rule <;> rfl)
 have hSl:S⊆P.live:=by
  intro e he
  exact Finset.mem_toList.mp ((z47 _ _ e).mp (z373 ids _ (List.mem_toFinset.mp he)))
 have hReal:=z1424 U hk hM0 rule hr hM
 change (P.live \ S).card= nextU.card
 rw [Finset.card_sdiff_of_subset hSl,hSc,hP,step.next_goods,
  Finset.card_sdiff_of_subset (z459 U step.ranks),hranks]
 omega
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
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
theorem z45.z87 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (h:W.z45 v k):W.z433 v:=by
 exact ⟨⟨h.numerical.min_two,h.representation⟩,by linarith [h.water_lt],
  h.protection,h.numerical.capacity,h.numerical.entry_lt⟩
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
end
section
universe u uC uI
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id:Type u} {C:Type uC} {ι:Type uI}
 [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
variable [hsmall:Fact ((m:ℝ)*G₀.eps < 2/9)]
theorem z1426 (W:z1 Id C) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)} {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (h:W.z57 v A.card)
  (hc:W.z0.card= A.card) (hlive:W.live.card= U.card)
  (hv:W.z7 v w i U) (hguard:z477 w α A U) :
  ∃ (J:Type u) (order:LinearOrder J),letI:=order
   ∃ (Q:z1 J C) (v':J→ ℝ),
    Q.z6 v'∧Q.z57 v' nextA.card∧Q.z7 v' w i nextU∧
    Q.z0.card= nextA.card∧Q.live.card= nextU.card:=by
 classical
 have hnxt:0 < nextA.card:=Finset.card_pos.mpr ⟨i,by
  rw [step.next_active]; exact Finset.mem_erase.mpr ⟨hne.symm,hi⟩⟩
 have hnext:=step.z46
 have hk:2≤ A.card:=by omega
 have hM0:0 < U.card:=by
  have hh:=h.z1444 W v hW.1
  rw [hc,hlive] at hh
  omega
 have hfirst0 (hf:¬ z41 A.toList (z17 U) (z36 w α)
   (z12 A.card .r0)):z10 W.live.toList v 0 < 1:=by
  have hh:=z420 w α i U (by omega) .r0 hα
   (z137 w α i A U _ hi hf)
  simp only [z12,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hh
  linarith [hv 0]
 have hfirstP (hf:¬ z41 A.toList (z17 U) (z36 w α)
   (z23 A.card)):z10 W.live.toList v 0 < 1:=by
  have hh:=W.z403 v w α i A U hi hα hv hf
  have hn':=W.z685 v hW.1.value_nonneg A.card
  linarith
 have reduction (rule:z31) (hranks:step.ranks= z12 A.card rule)
   (hr:rule=.r0∨rule=.r1∨rule=.r2)
   (hfirst:rule≠.r0→ z10 W.live.toList v 0 < 1) :
   ∃ (J:Type u) (order:LinearOrder J),letI:=order
    ∃ (Q:z1 J C) (v':J→ ℝ),
     Q.z6 v'∧Q.z57 v' nextA.card∧Q.z7 v' w i nextU∧
     Q.z0.card= nextA.card∧Q.live.card= nextU.card:=by
  have hM (hr0:rule≠.r0):2*A.card≤ U.card:=by
   have hh:=h.z1445 W v hW.1 (hfirst hr0)
   simpa only [hc,hlive] using! hh
  obtain ⟨Z,hZ,hlen,X,hX,q,hmono,hcar,hbound,route,γ,hroute,hγ,hsum,hQ,hI,hV,hQl,hQc,hReg,hCard,hgain⟩:=
   h.z1583 W v hk hc rule step hranks i ho hn hW hv
  refine ⟨Id ⊕ₗ ℕ,inferInstance,_,z30 v,hQ,?_,hV,?_,?_⟩
  ·have he:A.card-1= nextA.card:=by omega
   exact he ▸ hI
  ·have hh:=hCard
   omega
  ·rw [hQl]
   exact W.z1425 v Z step rule hranks hk hlive hM0 hr hM
 have hs:=(z174 w α A U _).mp step.selection
 generalize hranks:step.ranks= ranks at hs
 cases hs with
 | pairReduction rule a hp allowed h0 h1 ha he =>
  apply reduction rule (by simpa only [Finset.length_toList] using! hranks) allowed
  intro hr0
  exact hfirst0 (by simpa only [Finset.length_toList] using! h0 hr0)
 | pairOrdinary j a hp hR hl ha he =>
  obtain ⟨X,hX,route,γ,hQ,hI,hV,hC,hL,_,_⟩:=W.z1418 v step i hi hne hα ho hn
   hW h hc hlive hv hranks hl (by simpa only [Finset.length_toList] using! hR)
  exact ⟨Id,inferInstance,_,v,hQ,hI,hV,hC,hL⟩
 | tripleReduction a hp ht ha he =>
  exact reduction .r2 (by simpa only [Finset.length_toList] using! hranks) (Or.inr (Or.inr rfl))
   (fun _ => hfirstP (by simpa only [Finset.length_toList] using! hp))
 | tripleOrdinary j a hp ht hr hl ha he =>
  exact False.elim (hguard.z793 (Or.inl ⟨by simpa using! hp,by simpa using! ht,by simpa using! hr⟩))
 | bagReduction a hp ht ha he =>
  exact False.elim (hguard.z793 (Or.inr ⟨by simpa using! hp,by simpa using! ht⟩))
 | bagOrdinary t a hp ht h3 hfirst ha he =>
  exact False.elim (hguard.z793 (Or.inr ⟨by simpa using! hp,by simpa using! ht⟩))
end z1
end MM
end
section
namespace MM
variable [G₀:z1154]
variable {ι:Type*} {m:ℕ} [DecidableEq ι]
variable [hsmall:Fact ((m:ℝ)*G₀.eps < 2/9)]
theorem z206.z134
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A nextA:Finset ι} {U nextU:Finset (Fin m)} {b nextB:z13 ι (Fin m)}
  (step:z19 w α A U b nextA nextU nextB)
  (i:ι) (hi:i∈A) (hne:step.chosen≠i) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (h:z206 w i A U) (hg:z477 w α A U) :
  z206 w i nextA nextU:=by
 obtain ⟨Id,order,W,v,hW,hIA,hv,hc,hl⟩:=h
 letI:=order
 exact W.z1426 v step i hi hne hα ho hn hW hIA hc hl hv hg
theorem z259.z1152
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A finalA:Finset ι} {U finalU:Finset (Fin m)}
  {b finalB:z13 ι (Fin m)} {n:ℕ}
  (run:z259 w α A U b finalA finalU finalB n)
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) (h:z206 w i A U) :
  (i∈finalA∧z206 w i finalA finalU)∨
   (i∉finalA∧(7/9:ℝ)*α i≤ w.toValuation.val i (finalB i)):=by
 induction run with
 | nil => exact Or.inl ⟨hi,h⟩
 | cons step hg rest ih =>
  by_cases heq:step.chosen= i
  ·have hi':i∉_:=heq ▸ step.z295
   refine Or.inr ⟨fun hh => hi' (rest.real.z194 hh),?_⟩
   rw [rest.real.z297 hi']
   simpa only [heq] using! step.z306
  ·apply ih
   ·rw [step.next_active]
    exact Finset.mem_erase.mpr ⟨Ne.symm heq,hi⟩
   ·intro g hgg
    rw [step.next_goods] at hgg
    exact hn g (Finset.mem_sdiff.mp hgg).1
   ·exact h.z134 step i hi heq hα ho hn hg
end MM
namespace MM
variable [G₀:z1154]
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
end z1
namespace z37
variable {Id ι:Type*} [LinearOrder Id] [DecidableEq ι] {m:ℕ}
theorem z1022 (D:z37 Id) (v:Id→ ℝ)
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} (i:ι) (hi:i∈A) (hα:α i=1)
  (hD:D.z102 v w i U A.card):¬ z93 w α A U .failure:=by
 exact z93.z1491 hi
  (D.z518 v w α i U A.card (Finset.card_pos.mpr ⟨i,hi⟩) hα hD)
end z37
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z623 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (c:C) (he:e∉W.solids c) :
  W.z3 (Function.update v e a) c= W.z3 v c:=by
 unfold z3
 congr 1
 apply Finset.sum_congr rfl
 intro f hf
 have hfe:f≠e:=by intro h; subst f; exact he hf
 exact Function.update_of_ne hfe a v
theorem z624 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (c:C) (he:e∈W.solids c) :
  W.z3 (Function.update v e a) c= W.z3 v c - v e+a:=by
 have hsum:=Finset.sum_erase_add (W.solids c) v he
 have hsum':=Finset.sum_erase_add (W.solids c) (Function.update v e a) he
 have heq:(∑ f∈(W.solids c).erase e,Function.update v e a f)=
   ∑ f∈(W.solids c).erase e,v f:=by
  apply Finset.sum_congr rfl
  intro f hf
  exact Function.update_of_ne (Finset.mem_erase.mp hf).1 a v
 rw [heq] at hsum'
 simp only [Function.update_self] at hsum'
 unfold z3
 linarith
noncomputable def z100 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ):z1 Id C:=
 W.z136 (Function.update v e a)
theorem z856 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (c:C) (he:e∈W.solids c)
  (ha:0≤ a) (hW:W.z6 v) :
  (W.z100 v e a).z6 (Function.update v e a):=by
 refine ⟨(W.z660 _).mpr ?_,
  W.z644 _ (fun d hd => (hW.2 d hd).1)⟩
 refine ⟨?_,hW.1.location_mem,hW.1.z43,?_⟩
 ·intro f hf
  by_cases hfe:f= e
  ·subst f; simpa using! ha
  ·simpa [Function.update_of_ne hfe] using! hW.1.value_nonneg f hf
 ·rw [hW.1.fluid_sum_eq]
  apply Finset.sum_congr rfl
  intro f hf
  have hfe:f≠e:=by
   intro h; subst f
   exact Finset.disjoint_left.mp (W.z397 c) he hf
  simp [Function.update_of_ne hfe]
theorem z508 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (c d:C) (he:e∈W.solids c) (hdc:d≠c)
  (hd:d∈W.z0) (hW:W.z171 v) :
  (W.z100 v e a).deficits d= W.deficits d:=by
 change z34 _ _=_
 rw [W.z623 v e a d
  (fun h => Finset.disjoint_left.mp (W.z35 hdc) h he)]
 exact (z319 _ _ _ (hW d hd)).2.2.2 rfl
theorem z1477 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (he:¬ IsPebble v e) (ha:a < 2/9) (c:C) :
  (W.z100 v e a).pebbles (Function.update v e a) c= W.pebbles v c:=by
 change ¬ (2/9:ℝ)≤ v e at he
 ext f
 by_cases hfe:f= e
 ·subst f; simp [z16,z100,IsPebble,not_le.mpr ha,he]
 ·simp [z16,z100,IsPebble,Function.update_of_ne hfe]
theorem z1476 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (a:ℝ) (he:¬ IsPebble v e) (ha:a < 2/9) :
  (W.z100 v e a).z5 (Function.update v e a)= W.z5 v:=by
 change ¬ (2/9:ℝ)≤ v e at he
 ext f
 by_cases hfe:f= e
 ·subst f; simp [z105,z100,IsPebble,not_le.mpr ha,he]
 ·simp [z105,z100,IsPebble,Function.update_of_ne hfe]
theorem z1217 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (c:C) (hc:c∈W.z0)
  (e:Id) (he:e∈W.solids c) (hne:¬ IsPebble v e) :
  (W.z2 v c:ℝ)*(2/9)+v e≤ W.z3 v c:=by
 have hsum:(W.z2 v c:ℝ)*(2/9)≤∑ f∈W.pebbles v c,v f:=by
  have hh:=Finset.sum_le_sum (s:=W.pebbles v c)
   (f:=fun _ => (2/9:ℝ)) (g:=v) (fun f hf => (W.z16 v c f).mp hf |>.2)
  simpa [z2] using! hh
 have hsub:W.pebbles v c⊆(W.solids c).erase e:=by
  intro f hf
  have h:=(W.z16 v c f).mp hf
  exact Finset.mem_erase.mpr ⟨fun hfe => hne (hfe ▸ h.2),h.1⟩
 have hsum2:(∑ f∈W.pebbles v c,v f)≤∑ f∈(W.solids c).erase e,v f:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro f hf _
  exact hW.value_nonneg f ((W.z8 c f).mp (Finset.mem_of_mem_erase hf)).1
 have heq:=Finset.sum_erase_add (W.solids c) v he
 have hfluid:=hW.z43 c hc
 unfold z3
 linarith
noncomputable def z68 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id):z1 Id C:=
 (W.z100 v e (1/9)).z92 (Function.update v e (1/9)) {e}
theorem z568 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (c:C) (hc:c∈W.z0)
  (e:Id) (he:e∈W.solids c) (hice:IsIce v e)
  (hp:4≤ W.z2 v c) :
  1≤(W.z68 v e).z3 (Function.update v e (1/9)) c:=by
 rw [z68,z241]
 change 1≤ W.z3 (Function.update v e (1/9)) c
 rw [W.z624 v e (1/9) c he]
 have hn:¬ IsPebble v e:=not_le.mpr hice.2
 have hval:=W.z1217 v hW.1 c hc e he hn
 have hp':(4:ℝ)≤ W.z2 v c:=by exact_mod_cast hp
 linarith
theorem z470 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (c:C) (he:e∈W.solids c) (hW:W.z6 v) :
  (W.z68 v e).z6 (Function.update v e (1/9)):=by
 apply z304
 ·exact W.z856 v e (1/9) c he (by norm_num) hW
 ·exact Finset.singleton_subset_iff.mpr ((W.z8 c e).mp he).1
@[simp] theorem z1833 (W:z1 Id C) (v:Id→ ℝ) (e:Id) :
  (W.z68 v e).live= W.live:=rfl
@[simp] theorem z1220 (W:z1 Id C) (v:Id→ ℝ) (e:Id) :
  (W.z68 v e).z0= W.z0:=rfl
theorem z367 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (he:IsIce v e) (c:C) :
  (W.z68 v e).pebbles (Function.update v e (1/9)) c= W.pebbles v c:=by
 rw [z68,z669]
 ·exact W.z1477 v e (1/9) (not_le.mpr he.2) (by norm_num) c
 ·intro f hf
  have hf':f= e:=Finset.mem_singleton.mp hf
  subst f
  norm_num [IsPebble]
theorem z455 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (he:IsIce v e) :
  (W.z68 v e).z5 (Function.update v e (1/9))= W.z5 v:=
 W.z1476 v e (1/9) (not_le.mpr he.2) (by norm_num)
theorem z661 (W:z1 Id C) (v:Id→ ℝ) (e:Id) :
  (W.z68 v e).liveIce (Function.update v e (1/9))=(W.liveIce v).erase e:=by
 classical
 ext f
 by_cases hfe:f= e
 ·subst f; norm_num [liveIce,IsIce]
 ·simp [liveIce,IsIce,hfe]
theorem z454 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (c:C) :
  (W.z68 v e).ice (Function.update v e (1/9)) c=(W.ice v c).erase e:=by
 classical
 ext f
 by_cases hfe:f= e
 ·subst f; norm_num [ice,IsIce]
 ·simp [ice,IsIce,z68,z525,z100,hfe]
theorem z662 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (c:C) :
  (W.z68 v e).solids c=(W.solids c).erase e:=by
 rw [z68,z525]
 ext f
 simp [z100,and_comm]
theorem z664 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (c d:C) (he:e∈W.solids c) (hdc:d≠c) :
  (W.z68 v e).z3 (Function.update v e (1/9)) d=
   W.z3 v d:=by
 rw [z68,z241]
 exact W.z623 v e (1/9) d
  (fun h => Finset.disjoint_left.mp (W.z35 hdc) h he)
theorem z905 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z28 v) (hsolid:W.z56 v)
  (hP:3*W.z0.card≤(W.z5 v).card)
  {Z:C} (hZ:Z∈W.z0) (hshort:W.z2 v Z < 3) :
  ∃ Y∈W.z0,Y≠Z∧4≤ W.z2 v Y:=by
 classical
 by_contra h
 have hle:∀ Y∈W.z0,W.z2 v Y≤3:=by
  intro Y hY
  by_cases hYZ:Y= Z
  ·subst Y; omega
  ·by_contra hn
   exact h ⟨Y,hY,hYZ,by omega⟩
 have hsum:=Finset.sum_lt_sum hle ⟨Z,hZ,hshort⟩
 rw [W.z529 v hW hsolid] at hsum
 have hlt:(W.z5 v).card < 3*W.z0.card:=by
  simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using! hsum
 exact not_lt_of_ge hP hlt
private theorem z1119 (S F:Finset Id) (v:Id→ ℝ) :
  (∑ e∈S \ F,v e)+(∑ e∈F ∩ S,v e)=∑ e∈S,v e:=by
 have h:=Finset.sum_sdiff (f:=v) (show F ∩ S⊆S from Finset.inter_subset_right)
 have he:S \ (F ∩ S)= S \ F:=by ext e; simp
 rwa [he] at h
theorem z98.z1337 {S:Finset Id} {fluid τ:ℝ}
  {v:Id→ ℝ} (p:z98 S fluid v τ) (F:Finset Id)
  (hn:∀ e∈S,0≤ v e) (hF:∀ e∈F,¬ IsPebble v e) :
  ∃ q:z98 (S \ F) (fluid+∑ e∈F ∩ S,v e) v τ,
   q.isolated= p.isolated \ F∧
   q.isolatedFluid= p.isolatedFluid+∑ e∈F ∩ p.isolated,v e∧
   q.otherFluid= p.otherFluid+∑ e∈F ∩ (S \ p.isolated),v e:=by
 classical
 have hparts:(F ∩ p.isolated) ∪ (F ∩ (S \ p.isolated))= F ∩ S:=by
  ext e
  simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  constructor
  ·rintro (⟨hf,hi⟩ | ⟨hf,hs,_⟩)
   ·exact ⟨hf,p.z179 hi⟩
   ·exact ⟨hf,hs⟩
  ·rintro ⟨hf,hs⟩
   by_cases hi:e∈p.isolated
   ·exact Or.inl ⟨hf,hi⟩
   ·exact Or.inr ⟨hf,hs,hi⟩
 have hd:Disjoint (F ∩ p.isolated) (F ∩ (S \ p.isolated)):=by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hf).2).2 (Finset.mem_inter.mp he).2
 have hsum:(∑ e∈F ∩ p.isolated,v e)+
   (∑ e∈F ∩ (S \ p.isolated),v e)=∑ e∈F ∩ S,v e:=by
  rw [← Finset.sum_union hd,hparts]
 have hother:(S \ F) \ (p.isolated \ F)=(S \ p.isolated) \ F:=by
  ext e
  simp only [Finset.mem_sdiff]
  tauto
 let q:z98 (S \ F) (fluid+∑ e∈F ∩ S,v e) v τ:={
  isolated:=p.isolated \ F
  z179:=fun _ he => Finset.mem_sdiff.mpr
   ⟨p.z179 (Finset.mem_sdiff.mp he).1,(Finset.mem_sdiff.mp he).2⟩
  isolatedFluid:=p.isolatedFluid+∑ e∈F ∩ p.isolated,v e
  otherFluid:=p.otherFluid+∑ e∈F ∩ (S \ p.isolated),v e
  isolatedFluid_nonneg:=add_nonneg p.isolatedFluid_nonneg (Finset.sum_nonneg fun e he =>
   hn e (p.z179 (Finset.mem_inter.mp he).2))
  otherFluid_nonneg:=add_nonneg p.otherFluid_nonneg (Finset.sum_nonneg fun e he =>
   hn e (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).1)
  fluid_eq:=by linarith [p.fluid_eq]
  isolatedValue:=by
   have hs:=z1119 p.isolated F v
   linarith [p.isolatedValue]
  otherValue:=by
   rw [hother]
   have hs:=z1119 (S \ p.isolated) F v
   linarith [p.otherValue]
  pebble_separation:=by
   intro first hf
   have hfirstF:first∉F:=fun h => hF first h hf.2.1
   have hfirst:z44 S v first:=⟨(Finset.mem_sdiff.mp hf.1).1,hf.2.1,by
    intro e he hp
    exact hf.2.2 e (Finset.mem_sdiff.mpr ⟨he,fun h => hF e h hp⟩) hp⟩
   obtain ⟨hi,hrest⟩:=p.pebble_separation first hfirst
   refine ⟨Finset.mem_sdiff.mpr ⟨hi,hfirstF⟩,?_⟩
   intro e he hp hne hi
   exact hrest e (Finset.mem_sdiff.mp he).1 hp hne (Finset.mem_sdiff.mp hi).1 }
 exact ⟨q,rfl,rfl,rfl⟩
theorem z947 (W:z1 Id C) (v:Id→ ℝ)
  (F:Finset Id) (hW:W.z28 v)
  (hF:∀ e∈F,¬ IsPebble v e) (c:C) (τ:ℝ)
  (hp:W.z20 v c τ):(W.z92 v F).z20 v c τ:=by
 obtain ⟨p⟩:=hp
 obtain ⟨q,_⟩:=p.z1337 F
  (fun e he => hW.value_nonneg e (Finset.mem_filter.mp he).1) hF
 unfold z20
 rw [z525]
 exact ⟨q⟩
def z98.z486 {S:Finset Id} {fluid τ:ℝ}
  {v v':Id→ ℝ} (p:z98 S fluid v τ)
  (h:∀ e∈S,v' e= v e):z98 S fluid v' τ where
 isolated:=p.isolated
 z179:=p.z179
 isolatedFluid:=p.isolatedFluid
 otherFluid:=p.otherFluid
 isolatedFluid_nonneg:=p.isolatedFluid_nonneg
 otherFluid_nonneg:=p.otherFluid_nonneg
 fluid_eq:=p.fluid_eq
 isolatedValue:=by
  have he:(∑ e∈p.isolated,v' e)=∑ e∈p.isolated,v e:=
   Finset.sum_congr rfl fun e he => h e (p.z179 he)
  rw [he]
  exact p.isolatedValue
 otherValue:=by
  have he:(∑ e∈S \ p.isolated,v' e)=∑ e∈S \ p.isolated,v e:=
   Finset.sum_congr rfl fun e he => h e (Finset.mem_sdiff.mp he).1
  rw [he]
  exact p.otherValue
 pebble_separation:=by
  intro first hf
  have hp:z44 S v first:=by
   refine ⟨hf.1,by simpa only [IsPebble,← h first hf.1] using! hf.2.1,?_⟩
   intro e he hpe
   have hpe':IsPebble v' e:=by simpa only [IsPebble,h e he] using! hpe
   have hh:=hf.2.2 e he hpe'
   simpa only [z86,h first hf.1,h e he] using! hh
  obtain ⟨hi,ho⟩:=p.pebble_separation first hp
  refine ⟨hi,?_⟩
  intro e he hpe hne
  apply ho e he _ hne
  simpa only [IsPebble,h e he] using! hpe
structure z123 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ):Prop where
 pebbles_ge:3*k≤(W.z5 v).card
 min_two:∀ c∈W.z0,2≤ W.z2 v c
 z33:W.z56 v
 ice_solid:W.IceSolid v
 ice_unique:∀ c∈W.z0,(W.ice v c).card≤1
 deficient_three:∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c=3
 protection:∀ c∈W.z0,W.z3 v c < 1→ W.z20 v c (4/9)
 entries_le:∀ c∈W.z0,W.z3 v c < 1→ (W.deficits c).length≤2
 value_gt:∀ c∈W.z0,W.z3 v c < 1→ (25/27:ℝ) < W.z3 v c
theorem PreCritical.z366 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.PreCritical v k):W.z123 v k:=
 ⟨h.pebbles_ge,h.min_two,h.z33,h.ice_solid,h.ice_unique,
  h.deficient_three,h.protection,h.entries_le,h.value_gt⟩
theorem z123.z414 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z123 v k) (hi:(W.liveIce v).Nonempty) :
  W.PreCritical v k:=
 ⟨h.pebbles_ge,h.min_two,hi,h.z33,h.ice_solid,h.ice_unique,
  h.deficient_three,h.protection,h.entries_le,h.value_gt⟩
theorem z123.z387 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z123 v k) {c:C} (hc:c∈W.z0)
  (hp:W.z2 v c≠3):1≤ W.z3 v c:=by
 by_contra hh
 exact hp (h.deficient_three c hc (lt_of_not_ge hh))
theorem z123.z786 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hW:W.z6 v) (h:W.z123 v k)
  (hi:W.liveIce v=∅) :
  (W.z92 v (W.live.filter (fun e => ¬ IsPebble v e))).z260 v:=by
 classical
 let F:=W.live.filter (fun e => ¬ IsPebble v e)
 have hF:∀ e∈F,¬ IsPebble v e:=fun e he => (Finset.mem_filter.mp he).2
 have hp:=W.z669 v F hF
 have hw:W.z18 v < (4/27:ℝ):=by
  unfold z18
  rw [Finset.max'_lt_iff]
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  ·linarith [G₀.small]
  ·obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
   obtain ⟨he,hne⟩:=Finset.mem_filter.mp he
   by_contra hb
   have hi':e∈W.liveIce v:=Finset.mem_filter.mpr
    ⟨he,le_of_not_gt hb,lt_of_not_ge hne⟩
   simp [hi] at hi'
 refine ⟨⟨?_,W.z516 v h.z33⟩,?_,?_,?_,?_,?_⟩
 ·intro c hc
  change 2≤((W.z92 v F).pebbles v c).card
  rw [hp c]
  exact h.min_two c hc
 ·exact hw
 ·intro c hc hd
  exact Or.inr (by
   change ((W.z92 v F).pebbles v c).card=3
   rw [hp c]
   exact h.deficient_three c hc (by simpa only [z241] using! hd))
 ·intro c hc hd
  exact W.z947 v F hW.1 hF c (4/9)
   (h.protection c hc (by simpa only [z241] using! hd))
 ·intro c hc hd
  exact h.entries_le c hc (by simpa only [z241] using! hd)
 ·intro c hc hd
  simpa only [z241] using!
   h.value_gt c hc (by simpa only [z241] using! hd)
noncomputable def z114 (W:z1 Id C) (v:Id→ ℝ):z1 Id C:=
 W.z92 v (W.live.filter (fun e => v e < (4/27:ℝ)))
theorem z672 (W:z1 Id C) (v:Id→ ℝ) :
  (W.z114 v).z48 v:=by
 intro e he hv
 change e∈W.live at he
 change (W.z92 v _).location e= none
 simp [z92,he,hv]
theorem z1040 (W:z1 Id C) (v:Id→ ℝ) (c:C) :
  (W.z114 v).pebbles v c= W.pebbles v c:=by
 apply z669
 intro e he
 have hh:=(Finset.mem_filter.mp he).2
 unfold IsPebble
 linarith
theorem z804 (W:z1 Id C) (v:Id→ ℝ) (c:C) :
  (W.z114 v).ice v c= W.ice v c:=by
 classical
 ext e
 simp only [ice,Finset.mem_filter,z114,z525,Finset.mem_sdiff]
 constructor
 ·exact fun h => ⟨h.1.1,h.2⟩
 ·intro h
  refine ⟨⟨h.1,?_⟩,h.2⟩
  intro he
  exact not_lt_of_ge h.2.1 he.2
theorem z123.z114 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hW:W.z6 v) (h:W.z123 v k) :
  (W.z114 v).z123 v k:=by
 classical
 have hn:∀ e∈W.live.filter (fun e => v e < (4/27:ℝ)),¬ IsPebble v e:=by
  intro e he
  have hh:=(Finset.mem_filter.mp he).2
  unfold IsPebble
  linarith
 have hp:=W.z1040 v
 have heq:∀ c,(W.z114 v).z3 v c= W.z3 v c:=
  W.z241 v (W.live.filter (fun e => v e < (4/27:ℝ)))
 refine ⟨h.pebbles_ge,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro c hc
  change 2≤((W.z114 v).pebbles v c).card
  rw [hp]
  exact h.min_two c hc
 ·intro e he hpe
  obtain ⟨c,hc⟩:=h.z33 e he hpe
  refine ⟨c,?_⟩
  have hh:¬ v e < (4/27:ℝ):=by unfold IsPebble at hpe; linarith
  simpa [z1.z114,z92,hh] using! hc
 ·intro e he hie
  obtain ⟨c,hc⟩:=h.ice_solid e he hie
  refine ⟨c,?_⟩
  simpa [z1.z114,z92,not_lt_of_ge hie.1] using! hc
 ·intro c hc
  rw [W.z804]
  exact h.ice_unique c hc
 ·intro c hc hd
  change ((W.z114 v).pebbles v c).card=3
  rw [hp]
  exact h.deficient_three c hc (by rwa [heq] at hd)
 ·intro c hc hd
  apply W.z947 v _ hW.1 hn c (4/9)
  exact h.protection c hc (by rwa [heq] at hd)
 ·intro c hc hd
  exact h.entries_le c hc (by rwa [heq] at hd)
 ·intro c hc hd
  rw [heq]
  exact h.value_gt c hc (by rwa [heq] at hd)
theorem z123.z68 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hW:W.z6 v) (h:W.z123 v k)
  (c:C) (hc:c∈W.z0) (e:Id) (he:e∈W.solids c)
  (hice:IsIce v e) (hp:4≤ W.z2 v c) :
  (W.z68 v e).z123 (Function.update v e (1/9)) k:=by
 classical
 let Q:=W.z68 v e
 let v':=Function.update v e (1/9:ℝ)
 have hpeb:=W.z367 v e hice
 have hval:=W.z664 v e c
 have hclean:=W.z568 v hW c hc e he hice hp
 have hdiff:∀ d,Q.z3 v' d < 1→ d≠c:=by
  intro d hd hdc
  subst d
  exact not_lt_of_ge hclean hd
 have hidx:∀ d,d≠c→ e∉W.solids d:=
  fun d hdc hes => Finset.disjoint_left.mp (W.z35 hdc) hes he
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·rw [W.z455 v e hice]
  exact h.pebbles_ge
 ·intro d hd
  change 2≤((W.z68 v e).pebbles v' d).card
  rw [hpeb]
  exact h.min_two d hd
 ·intro f hf hpf
  have hfe:f≠e:=by intro hh; subst f; norm_num [IsPebble] at hpf
  have hpf':IsPebble v f:=by simpa [Function.update_of_ne hfe,IsPebble] using! hpf
  obtain ⟨d,hd⟩:=h.z33 f hf hpf'
  exact ⟨d,by simpa [z1.z68,z100,z92,hfe] using! hd⟩
 ·intro f hf hif
  have hfe:f≠e:=by intro hh; subst f; norm_num [IsIce] at hif
  have hif':IsIce v f:=by simpa [Function.update_of_ne hfe,IsIce] using! hif
  obtain ⟨d,hd⟩:=h.ice_solid f hf hif'
  exact ⟨d,by simpa [z1.z68,z100,z92,hfe] using! hd⟩
 ·intro d hd
  rw [W.z454]
  exact (Finset.card_erase_le).trans (h.ice_unique d hd)
 ·intro d hd hh
  have hdc:=hdiff d hh
  change ((W.z68 v e).pebbles v' d).card=3
  rw [hpeb]
  exact h.deficient_three d hd (by rwa [hval d he hdc] at hh)
 ·intro d hd hh
  have hdc:=hdiff d hh
  obtain ⟨p⟩:=h.protection d hd (by rwa [hval d he hdc] at hh)
  have hn:=hidx d hdc
  have hs:(W.z68 v e).solids d= W.solids d:=by
   rw [W.z662,Finset.erase_eq_of_notMem hn]
  have hf:(W.z68 v e).fluid d= W.fluid d:=by
   simp [z1.z68,z100,z92,hn]
  unfold z20
  rw [hs,hf]
  exact ⟨p.z486 (fun f hfs => Function.update_of_ne (by intro hfe; subst f; exact hn hfs) _ _)⟩
 ·intro d hd hh
  have hdc:=hdiff d hh
  change ((W.z100 v e (1/9)).deficits d).length≤2
  rw [W.z508 v e (1/9) c d he hdc hd hW.2]
  exact h.entries_le d hd (by rwa [hval d he hdc] at hh)
 ·intro d hd hh
  have hdc:=hdiff d hh
  rw [hval d he hdc]
  exact h.value_gt d hd (by rwa [hval d he hdc] at hh)
theorem z663 (W:z1 Id C) (v:Id→ ℝ)
  (e:Id) (h:W.z48 v) :
  (W.z68 v e).z48 (Function.update v e (1/9)):=by
 intro f hf hh
 by_cases hfe:f= e
 ·subst f
  simp [z68,z92]
 ·have hv:v f < (4/27:ℝ):=by simpa [Function.update_of_ne hfe] using! hh
  have ho:=h f hf hv
  simpa [z68,z100,z92,hfe] using! ho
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
omit [LinearOrder Id] in
theorem z561 (W:z1 Id C) (v:Id→ ℝ) (c:C)
  (e:Id) (he:e∈W.ice v c) (hcard:(W.ice v c).card≤1) :
  W.ice v c={e}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨he,fun f hf =>
   Finset.card_le_one.mp hcard f hf e he⟩
theorem z964 (W:z1 Id C) (v:Id→ ℝ)
  (hwater:W.z48 v)
  (hmax:z10 W.live.toList v 0 < (1/3:ℝ))
  (Z:C) (a q:Id) (ha:a∈W.ice v Z)
  (hi:(W.ice v Z).card≤1) (hp:W.z2 v Z=2)
  (hclean:1≤ W.z3 v Z) (hq:q∈W.live) :
  v q - v a < W.fluid Z:=by
 classical
 have hs:=W.z269 v hwater Z
 rw [W.z561 v Z a ha hi] at hs
 have hap:a∉W.pebbles v Z:=by
  intro hh
  have h₁:=(W.z16 v Z a).mp hh
  have h₂:=(Finset.mem_filter.mp ha).2.2
  exact not_lt_of_ge h₁.2 h₂
 have hsum:(∑ e∈W.pebbles v Z,v e) < (2/3:ℝ):=by
  have hne:(W.pebbles v Z).Nonempty:=Finset.card_pos.mp (by change 0 < W.z2 v Z; omega)
  have hh:=Finset.sum_lt_sum_of_nonempty hne (fun e he =>
   (W.z110 v ((W.z8 Z e).mp ((W.z16 v Z e).mp he).1).1).trans_lt hmax)
  have hhcard:(W.pebbles v Z).card=2:=hp
  simpa [hhcard] using! hh
 have hqv:=(W.z110 v hq).trans_lt hmax
 have hval:W.z3 v Z= W.fluid Z+(∑ e∈W.pebbles v Z,v e)+v a:=by
  rw [z3,hs,Finset.sum_union (Finset.disjoint_singleton_right.mpr hap)]
  simp
  ring
 rw [hval] at hclean
 linarith
noncomputable def z73 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id):z1 Id C:=
 W.exchange v Z Y {a} {q} (v q-v a)
theorem z498 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (hZY:Z≠Y)
  (ha:a∈W.solids Z) (hq:q∈W.solids Y) (c:C) :
  (W.z73 v Z Y a q).z3 v c= W.z3 v c:=by
 classical
 have hsa:=Finset.singleton_subset_iff.mpr ha
 have hsq:=Finset.singleton_subset_iff.mpr hq
 by_cases hcZ:c= Z
 ·subst c
  rw [z73,z254,
   W.z327 v Z Y {a} {q} _ hZY hsa hsq]
  simp
  ring
 ·by_cases hcY:c= Y
  ·subst c
   rw [z73,z254,
    W.z262 v Z Y {a} {q} _ hZY hsa hsq]
   simp
  ·exact W.z255 v Z Y {a} {q} _ c hcZ hcY hsa hsq
theorem z1391 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hwater:W.z48 v)
  (hmax:z10 W.live.toList v 0 < (1/3:ℝ))
  (Z Y:C) (a q:Id) (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hZY:Z≠Y) (ha:a∈W.ice v Z) (hi:(W.ice v Z).card≤1)
  (hp:W.z2 v Z=2) (hclean:1≤ W.z3 v Z)
  (hq:q∈W.pebbles v Y):(W.z73 v Z Y a q).z6 v:=by
 classical
 have has:=(Finset.mem_filter.mp ha).1
 have hqs:=(W.z16 v Y q).mp hq
 apply W.z239 v Z Y {a} {q} _ hW hZ hY hZY
  (Finset.singleton_subset_iff.mpr has) (Finset.singleton_subset_iff.mpr hqs.1)
 ·exact (W.z964 v hwater hmax Z a q ha hi hp hclean
   ((W.z8 Y q).mp hqs.1).1).le
 ·have hva:=(Finset.mem_filter.mp ha).2.2
  have hvq:=hqs.2
  have hyf:=hW.1.z43 Y hY
  unfold IsPebble at hvq
  linarith
theorem z647 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (hZY:Z≠Y)
  (ha:a∈W.solids Z) (hq:q∈W.solids Y)
  (hW:W.z171 v) (c:C) (hc:c∈W.z0) :
  (W.z73 v Z Y a q).deficits c= W.deficits c:=
 W.z439 v Z Y {a} {q} _ c hc hW
  (W.z498 v Z Y a q hZY ha hq c)
theorem z560 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (hZY:Z≠Y)
  (ha:a∈W.ice v Z) (hq:q∈W.pebbles v Y) :
  (W.z73 v Z Y a q).pebbles v Z= insert q (W.pebbles v Z)∧
  (W.z73 v Z Y a q).pebbles v Y=(W.pebbles v Y).erase q∧
  ∀ c,c≠Z→ c≠Y→ (W.z73 v Z Y a q).pebbles v c= W.pebbles v c:=by
 classical
 have has:=(Finset.mem_filter.mp ha).1
 have han:¬ IsPebble v a:=not_le.mpr (Finset.mem_filter.mp ha).2.2
 have hqs:=(W.z16 v Y q).mp hq
 have hsa:=Finset.singleton_subset_iff.mpr has
 have hsq:=Finset.singleton_subset_iff.mpr hqs.1
 refine ⟨?_,?_,?_⟩
 ·ext f
  simp only [z16,z73,z111,
   W.z203 Z Y {a} {q} _ hZY hsa hsq,
   Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_insert]
  by_cases hfa:f= a
  ·subst f; simp [han]; intro h; subst a; exact han hqs.2
  ·by_cases hfq:f= q
   ·subst f; simp [hqs.2]
   ·simp [hfa,hfq]
 ·ext f
  simp only [z16,z73,z111,
   W.z204 Z Y {a} {q} _ hZY hsa hsq,
   Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_erase]
  by_cases hfa:f= a
  ·subst f; simp [han]
  ·simp [hfa,and_comm,and_left_comm]
 ·intro c hcZ hcY
  unfold pebbles
  rw [z73,z111,
   W.z153 Z Y {a} {q} _ c hcZ hcY hsa hsq]
theorem z758 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (hZY:Z≠Y)
  (ha:a∈W.ice v Z) (hq:q∈W.pebbles v Y) :
  (W.z73 v Z Y a q).z2 v Z= W.z2 v Z+1∧
  (W.z73 v Z Y a q).z2 v Y= W.z2 v Y-1∧
  ∀ c,c≠Z→ c≠Y→ (W.z73 v Z Y a q).z2 v c= W.z2 v c:=by
 classical
 obtain ⟨hZ,hY,hO⟩:=W.z560 v Z Y a q hZY ha hq
 have hn:q∉W.pebbles v Z:=fun hz => Finset.disjoint_left.mp (W.z35 hZY)
  ((W.z16 v Z q).mp hz).1 ((W.z16 v Y q).mp hq).1
 refine ⟨?_,?_,?_⟩
 ·unfold z2; rw [hZ,Finset.card_insert_of_notMem hn]
 ·unfold z2; rw [hY,Finset.card_erase_of_mem hq]
 ·intro c hcZ hcY
  unfold z2
  rw [hO c hcZ hcY]
theorem z559 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (hZY:Z≠Y)
  (ha:a∈W.ice v Z) (hq:q∈W.pebbles v Y)
  (hiceZ:(W.ice v Z).card≤1) (hiceY:W.ice v Y=∅) :
  (W.z73 v Z Y a q).ice v Z=∅∧
  (W.z73 v Z Y a q).ice v Y={a}∧
  ∀ c,c≠Z→ c≠Y→ (W.z73 v Z Y a q).ice v c= W.ice v c:=by
 classical
 have has:=(Finset.mem_filter.mp ha).1
 have hai:=(Finset.mem_filter.mp ha).2
 have hqs:=(W.z16 v Y q).mp hq
 have hqn:¬ IsIce v q:=fun h => not_lt_of_ge hqs.2 h.2
 have hsa:=Finset.singleton_subset_iff.mpr has
 have hsq:=Finset.singleton_subset_iff.mpr hqs.1
 have hZ:=W.z561 v Z a ha hiceZ
 have hZa:∀ f∈W.solids Z,IsIce v f→ f= a:=by
  intro f hf hi
  exact Finset.mem_singleton.mp (hZ ▸ Finset.mem_filter.mpr ⟨hf,hi⟩)
 have hYn:∀ f∈W.solids Y,¬ IsIce v f:=by
  intro f hf hi
  have hm:f∈W.ice v Y:=Finset.mem_filter.mpr ⟨hf,hi⟩
  simp [hiceY] at hm
 refine ⟨?_,?_,?_⟩
 ·ext f
  simp only [ice,Finset.mem_filter,z73,z111,
   W.z203 Z Y {a} {q} _ hZY hsa hsq,
   Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Finset.notMem_empty,iff_false]
  rintro ⟨(⟨hf,hfa⟩ | rfl),hi⟩
  ·exact hfa (hZa f hf hi)
  ·exact hqn hi
 ·ext f
  simp only [ice,Finset.mem_filter,z73,z111,
   W.z204 Z Y {a} {q} _ hZY hsa hsq,
   Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  ·rintro ⟨(⟨hf,_⟩ | hfa),hi⟩
   ·exact False.elim (hYn f hf hi)
   ·exact hfa
  ·intro hfa; subst f; exact ⟨Or.inr rfl,hai⟩
 ·intro c hcZ hcY
  unfold ice
  rw [z73,z111,
   W.z153 Z Y {a} {q} _ c hcZ hcY hsa hsq]
theorem z1390 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (ha:IsIce v a) (hq:IsPebble v q)
  (hw:W.z48 v):(W.z73 v Z Y a q).z48 v:=by
 intro f hf hfv
 have hfa:f≠a:=by intro h; subst f; linarith [ha.1]
 have hfq:f≠q:=by intro h; subst f; unfold IsPebble at hq; linarith
 simpa [z73,exchange,z53,hfa,hfq] using! hw f hf hfv
theorem z123.z73 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hW:W.z6 v) (h:W.z123 v k)
  (Z Y:C) (a q:Id) (hZ:Z∈W.z0) (hY:Y∈W.z0)
  (hZY:Z≠Y) (ha:a∈W.ice v Z) (hq:q∈W.pebbles v Y)
  (hpZ:W.z2 v Z=2) (hpY:4≤ W.z2 v Y)
  (hiceY:W.ice v Y=∅) :
  (W.z73 v Z Y a q).z123 v k:=by
 classical
 have has:=(Finset.mem_filter.mp ha).1
 have hai:=(Finset.mem_filter.mp ha).2
 have hqs:=(W.z16 v Y q).mp hq
 have hqn:¬ IsIce v q:=fun h => not_lt_of_ge hqs.2 h.2
 have han:¬ IsPebble v a:=not_le.mpr hai.2
 have hsa:=Finset.singleton_subset_iff.mpr has
 have hsq:=Finset.singleton_subset_iff.mpr hqs.1
 have hcv:=W.z498 v Z Y a q hZY has hqs.1
 obtain ⟨hpz,hpy,hpo⟩:=W.z758 v Z Y a q hZY ha hq
 obtain ⟨hiz,hiy,hio⟩:=W.z559 v Z Y a q hZY ha hq (h.ice_unique Z hZ) hiceY
 have hcz:1≤ W.z3 v Z:=h.z387 W v hZ (by omega)
 have hcy:1≤ W.z3 v Y:=h.z387 W v hY (by omega)
 have hdif:∀ c,(W.z73 v Z Y a q).z3 v c < 1→ c≠Z∧c≠Y:=by
  intro c hc
  rw [hcv] at hc
  exact ⟨fun hh => by subst c; exact not_lt_of_ge hcz hc,
   fun hh => by subst c; exact not_lt_of_ge hcy hc⟩
 refine ⟨h.pebbles_ge,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro c hc
  by_cases hcZ:c= Z
  ·subst c; rw [hpz,hpZ]; omega
  ·by_cases hcY:c= Y
   ·subst c; rw [hpy]; omega
   ·rw [hpo c hcZ hcY]; exact h.min_two c hc
 ·intro f hf hpf
  have hfa:f≠a:=fun hh => han (hh ▸ hpf)
  by_cases hfq:f= q
  ·subst f
   exact ⟨Z,by simp [z1.z73,exchange,z53,hfa]⟩
  ·obtain ⟨c,hc⟩:=h.z33 f hf hpf
   exact ⟨c,by simpa [z1.z73,exchange,z53,hfa,hfq] using! hc⟩
 ·intro f hf hif
  by_cases hfa:f= a
  ·subst f
   exact ⟨Y,by simp [z1.z73,exchange,z53]⟩
  ·have hfq:f≠q:=fun hh => hqn (hh ▸ hif)
   obtain ⟨c,hc⟩:=h.ice_solid f hf hif
   exact ⟨c,by simpa [z1.z73,exchange,z53,hfa,hfq] using! hc⟩
 ·intro c hc
  by_cases hcZ:c= Z
  ·subst c; rw [hiz]; simp
  ·by_cases hcY:c= Y
   ·subst c; rw [hiy]; simp
   ·rw [hio c hcZ hcY]; exact h.ice_unique c hc
 ·intro c hc hd
  obtain ⟨hcZ,hcY⟩:=hdif c hd
  rw [hpo c hcZ hcY]
  exact h.deficient_three c hc (by rwa [hcv] at hd)
 ·intro c hc hd
  obtain ⟨hcZ,hcY⟩:=hdif c hd
  have hp:=h.protection c hc (by rwa [hcv] at hd)
  unfold z20 at*
  rw [z1.z73,z111,
   W.z153 Z Y {a} {q} (v q-v a) c hcZ hcY hsa hsq,
   z163,W.z196 Z Y {a} {q} (v q-v a) c hcZ hcY]
  exact hp
 ·intro c hc hd
  rw [W.z647 v Z Y a q hZY has hqs.1 hW.2 c hc]
  exact h.entries_le c hc (by rwa [hcv] at hd)
 ·intro c hc hd
  rw [hcv]
  exact h.value_gt c hc (by rwa [hcv] at hd)
inductive z79:z1 Id C→ (Id→ ℝ)→
  z1 Id C→ (Id→ ℝ)→ ℕ→ Prop where
 | refl (W:z1 Id C) (v:Id→ ℝ):z79 W v W v 0
 | step {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
   (c:C) (e:Id) (hc:c∈W.z0) (he:e∈W.solids c)
   (hi:IsIce v e) (hp:4≤ W.z2 v c)
   (tail:z79 (W.z68 v e) (Function.update v e (1/9)) Q v' n) :
   z79 W v Q v' (n+1)
theorem z79.live {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n):Q.live= W.live:=by
 induction h with
 | refl => rfl
 | step _ _ _ _ _ _ _ ih => exact ih
theorem z79.z0 {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n):Q.z0= W.z0:=by
 induction h with
 | refl => rfl
 | step _ _ _ _ _ _ _ ih => exact ih
theorem z79.z5 {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n):Q.z5 v'= W.z5 v:=by
 induction h with
 | refl => rfl
 | @step W _ v _ _ _ e _ _ hi _ _ ih =>
  exact ih.trans (W.z455 v e hi)
theorem z79.decrease {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n):∀ e,v' e≤ v e:=by
 induction h with
 | refl => exact fun _ => le_rfl
 | @step W Q v v' n c e hc he hi hp tail ih =>
  intro f
  apply (ih f).trans
  by_cases hf:f= e
  ·subst f; simp only [Function.update_self]; linarith [hi.1]
  ·simp [Function.update_of_ne hf]
theorem z79.z402 {ι:Type*} {m:ℕ}
  {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z79 W v Q v' n) (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (hW:W.z28 v) (hv:W.z7 v w i U) :
  Q.z7 v' w i U:=by
 intro r
 rw [z7] at hv
 rw [h.live]
 exact (z270 W.live.toList v v'
  (fun e he => hW.value_nonneg e (Finset.mem_toList.mp he)) (fun e _ => h.decrease e) r).trans (hv r)
theorem z1021 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hW:W.z6 v) (h:W.z123 v k) (hw:W.z48 v) :
  ∃ (Q:z1 Id C) (v':Id→ ℝ) (n:ℕ),
   z79 W v Q v' n∧n≤(W.liveIce v).card∧
   Q.z6 v'∧Q.z123 v' k∧Q.z48 v'∧
   ∀ c∈Q.z0,4≤ Q.z2 v' c→ Q.ice v' c=∅:=by
 classical
 generalize hn:(W.liveIce v).card= t
 induction t using Nat.strong_induction_on generalizing W v with
 | h t ih =>
  by_cases hd:∀ c∈W.z0,4≤ W.z2 v c→ W.ice v c=∅
  ·exact ⟨W,v,0,.refl W v,by omega,hW,h,hw,hd⟩
  ·push_neg at hd
   obtain ⟨c,hc,hp,hi⟩:=hd
   obtain ⟨e,he⟩:=hi
   have hes:=(Finset.mem_filter.mp he).1
   have hei:=(Finset.mem_filter.mp he).2
   have hel:e∈W.liveIce v:=Finset.mem_filter.mpr
    ⟨((W.z8 c e).mp hes).1,hei⟩
   let R:=W.z68 v e
   let u:=Function.update v e (1/9:ℝ)
   have hR:=W.z470 v e c hes hW
   have hs:=h.z68 W v hW c hc e hes hei hp
   have ht:=W.z663 v e hw
   have hsize:(R.liveIce u).card < t:=by
    rw [W.z661,Finset.card_erase_of_mem hel]
    have htpos:0 < t:=by rw [← hn]; exact Finset.card_pos.mpr ⟨e,hel⟩
    omega
   obtain ⟨Q,v',n,htr,hnb,hQ,hS,hT,hN⟩:=ih (R.liveIce u).card hsize R u hR hs ht rfl
   refine ⟨Q,v',n+1,.step c e hc hes hei hp htr,?_,hQ,hS,hT,hN⟩
   omega
noncomputable def z216 (W:z1 Id C) (v:Id→ ℝ):Finset C:=by
 classical
 exact W.z0.filter (fun c => W.z2 v c=2∧(W.ice v c).Nonempty)
def z539 (W:z1 Id C) (v:Id→ ℝ):Prop:=
 ∀ c∈W.z0,4≤ W.z2 v c→ W.ice v c=∅
theorem z1724 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (hZY:Z≠Y)
  (ha:a∈W.ice v Z) (hq:q∈W.pebbles v Y)
  (hpZ:W.z2 v Z=2) (hpY:4≤ W.z2 v Y)
  (hiceZ:(W.ice v Z).card≤1) (hiceY:W.ice v Y=∅) :
  (W.z73 v Z Y a q).z216 v=(W.z216 v).erase Z:=by
 classical
 obtain ⟨hZ,hY,hO⟩:=W.z758 v Z Y a q hZY ha hq
 obtain ⟨hiZ,hiY,hiO⟩:=W.z559 v Z Y a q hZY ha hq hiceZ hiceY
 ext c
 by_cases hcZ:c= Z
 ·subst c
  simp [z216,hZ,hpZ]
 ·by_cases hcY:c= Y
  ·subst c
   have hh:W.z2 v Y-1≠2:=by omega
   have hh':W.z2 v Y≠2:=by omega
   simp [z216,hY,hh,hh']
  ·simp [z216,hO c hcZ hcY,hiO c hcZ hcY,hcZ,
    show (W.z73 v Z Y a q).z0= W.z0 from rfl]
theorem z1725 (W:z1 Id C) (v:Id→ ℝ)
  (c:C) (e:Id) (he:e∈W.solids c) (hi:IsIce v e)
  (hp:4≤ W.z2 v c) :
  (W.z68 v e).z216 (Function.update v e (1/9))=
   W.z216 v:=by
 classical
 have hpeb:=W.z367 v e hi
 ext d
 simp only [z216,Finset.mem_filter,z1220]
 have hcnt:(W.z68 v e).z2 (Function.update v e (1/9)) d=
   W.z2 v d:=congrArg Finset.card (hpeb d)
 rw [hcnt]
 by_cases hpd:W.z2 v d=2
 ·have hdc:d≠c:=by intro hh; subst d; omega
  have heN:e∉W.ice v d:=fun hh => Finset.disjoint_left.mp (W.z35 hdc)
   (Finset.mem_filter.mp hh).1 he
  rw [W.z454,Finset.erase_eq_of_notMem heN]
 ·simp [hpd]
noncomputable def z237 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id):z1 Id C × (Id→ ℝ):=
 if 4≤ W.z2 v Y-1 then
  ((W.z73 v Z Y a q).z68 v a,Function.update v a (1/9))
 else (W.z73 v Z Y a q,v)
theorem z1553 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (hW:W.z6 v) (h:W.z123 v k)
  (hw:W.z48 v) (hmax:z10 W.live.toList v 0 < (1/3:ℝ))
  (hbig:W.z539 v) (Z Y:C) (a q:Id)
  (hZ:Z∈W.z0) (hY:Y∈W.z0) (hZY:Z≠Y)
  (ha:a∈W.ice v Z) (hq:q∈W.pebbles v Y)
  (hpZ:W.z2 v Z=2) (hpY:4≤ W.z2 v Y) :
  let out:=W.z237 v Z Y a q
  out.1.z6 out.2∧out.1.z123 out.2 k∧
   out.1.z48 out.2∧out.1.z539 out.2∧
   out.1.z216 out.2=(W.z216 v).erase Z:=by
 classical
 let B:=W.z73 v Z Y a q
 have hcZ:1≤ W.z3 v Z:=h.z387 W v hZ (by omega)
 have hfree:=hbig Y hY hpY
 have hBW:=W.z1391 v hW hw hmax Z Y a q hZ hY hZY ha
  (h.ice_unique Z hZ) hpZ hcZ hq
 have hBS:=h.z73 W v hW Z Y a q hZ hY hZY ha hq hpZ hpY hfree
 have hai:=(Finset.mem_filter.mp ha).2
 have hBT:=W.z1390 v Z Y a q hai ((W.z16 v Y q).mp hq).2 hw
 obtain ⟨hpz,hpy,hpo⟩:=W.z758 v Z Y a q hZY ha hq
 obtain ⟨hiz,hiy,hio⟩:=W.z559 v Z Y a q hZY ha hq (h.ice_unique Z hZ) hfree
 have has:a∈B.solids Y:=(Finset.mem_filter.mp (show a∈B.ice v Y from
  hiy.symm ▸ Finset.mem_singleton_self a)).1
 have hmeasure:=W.z1724 v Z Y a q hZY ha hq hpZ hpY
  (h.ice_unique Z hZ) hfree
 unfold z237
 split_ifs with hb
 ·have hpB:4≤ B.z2 v Y:=by rw [hpy]; exact hb
  refine ⟨B.z470 v a Y has hBW,
   hBS.z68 B v hBW Y hY a has hai hpB,
   B.z663 v a hBT,?_,?_⟩
  ·intro c hc hpc
   rw [B.z454]
   have hpBC:(B.z68 v a).z2 (Function.update v a (1/9)) c=
     B.z2 v c:=congrArg Finset.card (B.z367 v a hai c)
   rw [hpBC] at hpc
   by_cases hcZ:c= Z
   ·subst c; rw [hpz,hpZ] at hpc; omega
   ·by_cases hcY:c= Y
    ·subst c; rw [hiy]; simp
    ·rw [hio c hcZ hcY,hbig c hc (by rwa [hpo c hcZ hcY] at hpc)]
     simp
  ·rw [B.z1725 v Y a has hai hpB]
   exact hmeasure
 ·refine ⟨hBW,hBS,hBT,?_,hmeasure⟩
  intro c hc hpc
  by_cases hcZ:c= Z
  ·subst c; rw [hpz,hpZ] at hpc; omega
  ·by_cases hcY:c= Y
   ·subst c; rw [hpy] at hpc; exact False.elim (hb hpc)
   ·rw [hio c hcZ hcY]
    exact hbig c hc (by rwa [hpo c hcZ hcY] at hpc)
theorem z1043 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id):(W.z237 v Z Y a q).1.live= W.live:=by
 unfold z237
 split_ifs <;> rfl
theorem z1041 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id):(W.z237 v Z Y a q).1.z0= W.z0:=by
 unfold z237
 split_ifs <;> rfl
theorem z1042 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (ha:IsIce v a) :
  ∀ e,(W.z237 v Z Y a q).2 e≤ v e:=by
 intro e
 unfold z237
 split_ifs
 ·by_cases he:e= a
  ·subst e; simp only [Function.update_self]; linarith [ha.1]
  ·simp [Function.update_of_ne he]
 ·exact le_rfl
theorem z1554 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (a q:Id) (ha:IsIce v a) :
  (W.z237 v Z Y a q).1.z5 (W.z237 v Z Y a q).2=
   W.z5 v:=by
 unfold z237
 split_ifs
 ·exact (W.z73 v Z Y a q).z455 v a ha
 ·rfl
inductive z220:z1 Id C→ (Id→ ℝ)→
  z1 Id C→ (Id→ ℝ)→ ℕ→ Prop where
 | refl (W:z1 Id C) (v:Id→ ℝ):z220 W v W v 0
 | step {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
   (Z Y:C) (a q:Id) (hZ:Z∈W.z0) (hY:Y∈W.z0)
   (hZY:Z≠Y) (ha:a∈W.ice v Z) (hq:q∈W.pebbles v Y)
   (hpZ:W.z2 v Z=2) (hpY:4≤ W.z2 v Y)
   (hfree:W.ice v Y=∅) (hleast:∀ e∈W.pebbles v Y,v q≤ v e)
   (hfund:v q-v a < W.fluid Z)
   (tail:z220 (W.z237 v Z Y a q).1
    (W.z237 v Z Y a q).2 Q v' n) :
   z220 W v Q v' (n+1)
theorem z220.live {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z220 W v Q v' n):Q.live= W.live:=by
 induction h with
 | refl => rfl
 | @step W _ v _ _ Z Y a q _ _ _ _ _ _ _ _ _ _ _ ih =>
  exact ih.trans (W.z1043 v Z Y a q)
theorem z220.z0 {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z220 W v Q v' n):Q.z0= W.z0:=by
 induction h with
 | refl => rfl
 | @step W _ v _ _ Z Y a q _ _ _ _ _ _ _ _ _ _ _ ih =>
  exact ih.trans (W.z1041 v Z Y a q)
theorem z220.decrease {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z220 W v Q v' n):∀ e,v' e≤ v e:=by
 classical
 induction h with
 | refl => exact fun _ => le_rfl
 | @step W _ v _ _ Z Y a q _ _ _ ha _ _ _ _ _ _ _ ih =>
  exact fun e => (ih e).trans (W.z1042 v Z Y a q (Finset.mem_filter.mp ha).2 e)
theorem z220.z5 {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z220 W v Q v' n):Q.z5 v'= W.z5 v:=by
 classical
 induction h with
 | refl => rfl
 | @step W _ v _ _ Z Y a q _ _ _ ha _ _ _ _ _ _ _ ih =>
  exact ih.trans (W.z1554 v Z Y a q (Finset.mem_filter.mp ha).2)
theorem z220.z402 {ι:Type*} {m:ℕ}
  {W Q:z1 Id C} {v v':Id→ ℝ} {n:ℕ}
  (h:z220 W v Q v' n) (w:z9 ι (Fin m))
  (i:ι) (U:Finset (Fin m)) (hW:W.z28 v) (hv:W.z7 v w i U) :
  Q.z7 v' w i U:=by
 intro r
 rw [h.live]
 exact (z270 W.live.toList v v'
  (fun e he => hW.value_nonneg e (Finset.mem_toList.mp he)) (fun e _ => h.decrease e) r).trans (hv r)
theorem z1490 (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hW:W.z6 v) (h:W.z123 v k) (hc:W.z0.card= k)
  (hw:W.z48 v) (hmax:z10 W.live.toList v 0 < (1/3:ℝ))
  (hbig:W.z539 v) :
  ∃ (Q:z1 Id C) (v':Id→ ℝ) (n:ℕ),
   z220 W v Q v' n∧n≤(W.z216 v).card∧
   Q.z6 v'∧Q.z123 v' k∧Q.z48 v'∧
   Q.z539 v'∧Q.z216 v'=∅∧
   z10 Q.live.toList v' 0 < (1/3:ℝ):=by
 classical
 generalize ht:(W.z216 v).card= t
 induction t using Nat.strong_induction_on generalizing W v with
 | h t ih =>
  by_cases hz:W.z216 v=∅
  ·exact ⟨W,v,0,.refl W v,by omega,hW,h,hw,hbig,hz,hmax⟩
  ·obtain ⟨Z,hZ⟩:=Finset.nonempty_iff_ne_empty.mpr hz
   obtain ⟨hZc,hpZ,hiZ⟩:=Finset.mem_filter.mp hZ
   obtain ⟨a,ha⟩:=hiZ
   have hP:3*W.z0.card≤(W.z5 v).card:=by rw [hc]; exact h.pebbles_ge
   obtain ⟨Y,hY,hYZ,hpY⟩:=W.z905 v hW.1 h.z33 hP hZc (by omega)
   have hZY:=hYZ.symm
   obtain ⟨q,hq,hleast⟩:=W.z543 v (show 3≤ W.z2 v Y by omega)
   have hclean:=h.z387 W v hZc (by omega)
   have hfund:=W.z964 v hw hmax Z a q ha (h.ice_unique Z hZc) hpZ hclean
    ((W.z8 Y q).mp ((W.z16 v Y q).mp hq).1).1
   let out:=W.z237 v Z Y a q
   obtain ⟨hQ,hS,hT,hN,hM⟩:=W.z1553 v hW h hw hmax hbig
    Z Y a q hZc hY hZY ha hq hpZ hpY
   have hcnt:out.1.z0.card= k:=by rw [W.z1041]; exact hc
   have hsize:(out.1.z216 out.2).card < t:=by
    rw [hM,Finset.card_erase_of_mem hZ]
    have hp:0 < t:=by rw [← ht]; exact Finset.card_pos.mpr ⟨Z,hZ⟩
    omega
   have hmaxQ:z10 out.1.live.toList out.2 0 < (1/3:ℝ):=by
    rw [W.z1043]
    exact (z270 W.live.toList v out.2
     (fun e he => hW.1.value_nonneg e (Finset.mem_toList.mp he))
     (fun e _ => W.z1042 v Z Y a q (Finset.mem_filter.mp ha).2 e) 0).trans_lt hmax
   obtain ⟨R,u,n,htr,hnb,hR,hRS,hRT,hRN,hR0,hRM⟩:=
    ih (out.1.z216 out.2).card hsize out.1 out.2 hQ hS hcnt hT hmaxQ hN rfl
   refine ⟨R,u,n+1,.step Z Y a q hZc hY hZY ha hq hpZ hpY (hbig Y hY hpY) hleast hfund htr,
    ?_,hR,hRS,hRT,hRN,hR0,hRM⟩
   omega
theorem z123.z1265 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z123 v k)
  (hi:(W.liveIce v).Nonempty) (hb:W.z539 v) (ht:W.z216 v=∅)
  (hm:z10 W.live.toList v 0 < (1/3:ℝ)):W.Critical v k:=by
 classical
 refine ⟨h.z414 W v hi,hm,?_⟩
 intro c hc hice
 have hp:=h.min_two c hc
 have hn2:W.z2 v c≠2:=by
  intro hh
  have he:c∈W.z216 v:=Finset.mem_filter.mpr ⟨hc,hh,hice⟩
  simp [ht] at he
 have hn4:¬ 4≤ W.z2 v c:=fun hh => by
  have he:=hb c hc hh
  simp [he] at hice
 omega
noncomputable def z157 (W:z1 Id C) (v:Id→ ℝ) :
  z1 Id C:=
 if (W.liveIce v).Nonempty then W
 else W.z92 v (W.live.filter (fun e => ¬ IsPebble v e))
@[simp] theorem z332 (W:z1 Id C) (v:Id→ ℝ) :
  (W.z157 v).live= W.live:=by
 unfold z157
 split_ifs <;> rfl
@[simp] theorem z934 (W:z1 Id C) (v:Id→ ℝ) :
  (W.z157 v).z0= W.z0:=by
 unfold z157
 split_ifs <;> rfl
theorem z1020 {ι:Type*} {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ) {k:ℕ}
  (hW:W.z6 v) (h:W.PreCritical v k) (hc:W.z0.card= k)
  (hmax:z10 W.live.toList v 0 < (1/3:ℝ))
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hv:W.z7 v w i U) :
  ∃ (L B:z1 Id C) (u v':Id→ ℝ) (n t:ℕ),
   z79 (W.z114 v) v L u n∧
   z220 L u B v' t∧
   n≤(W.liveIce v).card∧t≤(L.z216 u).card∧
   let Q:=B.z157 v'
   Q.z6 v'∧(Q.Critical v' k∨Q.z260 v')∧
   Q.z7 v' w i U∧Q.z0= W.z0∧Q.live= W.live∧
   Q.z5 v'= W.z5 v∧(∀ e,v' e≤ v e)∧
   z10 Q.live.toList v' 0 < (1/3:ℝ):=by
 classical
 let P:=W.z114 v
 have hP:P.z6 v:=W.z304 v _ hW (Finset.filter_subset _ _)
 have hS:=h.z366 W v
 have hPS:=hS.z114 W v hW
 have hPT:=W.z672 v
 obtain ⟨L,u,n,hlt,hnb,hL,hLS,hLT,hLN⟩:=P.z1021 v hP hPS hPT
 have hLc:L.z0.card= k:=by rw [hlt.z0]; exact hc
 have hLm:z10 L.live.toList u 0 < (1/3:ℝ):=by
  rw [hlt.live]
  exact (z270 P.live.toList v u
   (fun e he => hP.1.value_nonneg e (Finset.mem_toList.mp he)) (fun e _ => hlt.decrease e) 0).trans_lt hmax
 obtain ⟨B,v',t,hbt,htb,hB,hBS,hBT,hBN,hB0,hBM⟩:=
  L.z1490 u hL hLS hLc hLT hLm hLN
 have hvL:=hlt.z402 w i U hP.1 hv
 have hvB:=hbt.z402 w i U hL.1 hvL
 have hBP:B.z5 v'= W.z5 v:=
  hbt.z5.trans hlt.z5
 have hBlive:B.live= W.live:=hbt.live.trans hlt.live
 have hBcont:B.z0= W.z0:=hbt.z0.trans hlt.z0
 have hdec:∀ e,v' e≤ v e:=fun e => (hbt.decrease e).trans (hlt.decrease e)
 refine ⟨L,B,u,v',n,t,hlt,hbt,hnb,htb,?_,?_,?_,?_,?_,?_,hdec,?_⟩
 ·unfold z157
  split_ifs
  ·exact hB
  ·exact B.z304 v' _ hB (Finset.filter_subset _ _)
 ·unfold z157
  split_ifs with hi
  ·exact Or.inl (hBS.z1265 B v' hi hBN hB0 hBM)
  ·exact Or.inr (hBS.z786 B v' hB (Finset.not_nonempty_iff_eq_empty.mp hi))
 ·intro r
  simpa only [z332] using! hvB r
 ·simpa using! hBcont
 ·simpa using! hBlive
 ·simpa only [z5,z332] using! hBP
 ·simpa only [z332] using! hBM
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z1297 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z6 v) (hc:W.z0.card= A.card)
  (hv:W.z7 v w i U) (hsolid:W.z56 v)
  (hbag:z124 w α A U) (hentry:W.z229 v A.card) :
  (let Q:=W.canonicalize v (Finset.card_pos.mpr ⟨i,hi⟩);
   Q.z6 (z30 v)∧Q.z70 (z30 v)∧
    Q.z7 (z30 v) w i U∧Q.z0.card= A.card)∨
  ∃ (Q:z1 Id C) (u:Id→ ℝ),
   Q.z6 u∧Q.z7 u w i U∧
   Q.z0= W.z0∧Q.z0.card= A.card∧Q.live= W.live∧
   (∀ e,u e≤ v e)∧
   (Q.Critical u A.card∨∃ kind,Q.z121 u A.card kind):=by
 rcases hentry with ⟨hp,hwlc⟩ | ⟨hp,hclean⟩ | ⟨hp,kind,hregular⟩ | hcritical
 ·exact Or.inl (W.z485 v w α i A U hi hα hW hc hv hp hwlc hbag)
 ·obtain ⟨Q,htrace,hQ,hreg,hvalid,hl,hcont,hregistry,hvalues,hlists⟩:=
   W.z1202 v w α i A U hi hα hW hc hv hp hclean hsolid hbag
  exact Or.inr ⟨Q,v,hQ,hvalid,hcont,by rw [hcont]; exact hc,hl,fun _ => le_rfl,
   Or.inr ⟨.z59,hreg⟩⟩
 ·exact Or.inr ⟨W,v,hW,hv,rfl,hc,rfl,fun _ => le_rfl,
   Or.inr ⟨kind,W.z1602 v w α i A U hi hα hv hp hregular hbag⟩⟩
 ·have hk:0 < A.card:=Finset.card_pos.mpr ⟨i,hi⟩
  have hP:=hcritical.pebbles_ge
  have hmax:=W.z772 v w α i A U hi hα hv (by omega) hbag.2
  obtain ⟨L,B,u,v',n,t,hlt,hbt,hn,ht,hQ,hstate,hvalid,hcont,hl,hpeb,hdec,hmax'⟩:=
   W.z1020 v hW hcritical hc hmax w i U hv
  refine Or.inr ⟨B.z157 v',v',hQ,hvalid,hcont,by rw [hcont]; exact hc,
   hl,hdec,?_⟩
  rcases hstate with hstate | hstate
  ·exact Or.inl hstate
  ·refine Or.inr ⟨.z82,⟨hstate,?_,hmax'⟩⟩
   rw [hpeb]
   exact hP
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
theorem z121.z283 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hn:∀ g∈U,0≤ w.weight i g) (hW:W.z6 v)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  {kind:z125} (hr:W.z121 v A.card kind) :
  ¬ z93 w α A U .failure:=by
 intro hf
 by_cases hP:(W.z5 v).card≤3*A.card
 ·obtain ⟨hw,hcan,hvalid,_⟩:=W.z485 v w α i A U hi hα hW hc hv hP
   (hr.regular.wlc W v) hf.z742
  exact (z161.z456 w i A U _ _ rfl hw hcan hvalid).z283
   w α i A U hi hα hn hf
 ·have he:=W.z519 v w α i U (Finset.card_pos.mpr ⟨i,hi⟩)
   hα hv hr.pebbles_ge (Or.inl (lt_of_not_ge hP))
  rw [z174] at hf
  cases hf with
  | bagFailure hn hp ht h3 hf => exact h3 ⟨i,by simpa using! hi,by simpa using! he⟩
theorem PreCritical.z283 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hv:W.z7 v w i U) (hr:W.PreCritical v A.card) :
  ¬ z93 w α A U .failure:=by
 intro hf
 have he:=W.z519 v w α i U (Finset.card_pos.mpr ⟨i,hi⟩)
  hα hv hr.pebbles_ge (Or.inr hr.ice_nonempty)
 rw [z174] at hf
 cases hf with
 | bagFailure hn hp ht h3 hf => exact h3 ⟨i,by simpa using! hi,by simpa using! he⟩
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
theorem z130.z1025 {Id:Type u} {C:Type v}
  [LinearOrder Id] [DecidableEq C] (W:z1 Id C) (value:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z6 value) (hc:W.z0.card= A.card)
  (hv:W.z7 value w i U) (hp:W.z56 value)
  (hb:z124 w α A U) (he:W.z229 value A.card) :
  z130.{u} C w i A U:=by
 rcases W.z1297 value w α i A U hi hα hW hc hv hp hb he with h | h
 ·exact Or.inl (z161.z456 w i A U _ _ rfl h.1 h.2.1 h.2.2.1)
 ·obtain ⟨Q,value',hQ,hvalid,_,hcard,_,_,htype⟩:=h
  exact Or.inr (Or.inr ⟨Id,inferInstance,Q,value',hQ,hcard,hvalid,htype⟩)
theorem z130.z283 {C:Type v} [DecidableEq C]
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hn:∀ g∈U,0≤ w.weight i g) (hc:z130.{u} C w i A U) :
  ¬ z93 w α A U .failure:=by
 rcases hc with hc | ⟨Id,order,D,value,hc⟩ | ⟨Id,order,W,value,hW,hcard,hv,hr⟩
 ·exact hc.z283 w α i A U hi hα hn
 ·letI:=order
  exact D.z1022 value i hi hα hc
 ·letI:=order
  rcases hr with hr | ⟨kind,hr⟩
  ·exact hr.toPreCritical.z283 W value w α i A U hi hα hv
  ·exact hr.z283 W value w α i A U hi hα hn hW hcard hv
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
theorem z32.z630 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z32 v k γ) (hW:W.z6 v)
  {c:C} (hc:c∈W.z0):z26 (W.z3 v c)≤(1/18:ℝ):=by
 by_cases hd:W.z3 v c < 1
 ·rcases (h.numerical.z242 W v hW hc hd).1 with hp | hp
  ·exact h.two_deficit c hc hp
  ·exact (h.three_deficit c hc hp).trans (z107 γ h.gamma_ge).2.2.2.1
 ·rw [(z71 _).mpr (le_of_not_gt hd)]
  norm_num
theorem z32.z82 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z32 v k γ) (hW:W.z6 v):W.z260 v:=by
 refine ⟨⟨h.numerical.min_two,h.representation⟩,h.water_lt,
  fun c hc hd => (h.numerical.z242 W v hW hc hd).1,
  fun c hc hd => (h.protection c hc hd).weaken W v (z107 γ h.gamma_ge).1,
  fun c hc hd => (h.numerical.z242 W v hW hc hd).2,?_⟩
 intro c hc hd
 have hh:=h.z630 W v hW hc
 have hl:1-W.z3 v c≤ z26 (W.z3 v c):=le_max_right _ _
 linarith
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
theorem StageTwoCriticalCore.z414 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.StageTwoCriticalCore v k γ)
  (hi:(W.liveIce v).Nonempty):W.PreCritical v k:=by
 refine ⟨h.pebbles_ge,h.min_two,hi,h.z33,h.ice_solid,h.ice_unique,
  h.deficient_three,
  fun c hc hd => (h.protection c hc hd).weaken W v (z107 γ h.gamma_ge).1,
  fun c hc hd => by rw [h.deficient_entry c hc hd]; omega,?_⟩
 intro c hc hd
 have hh:=(h.deficit_le c hc hd).trans (min_le_right _ _)
 have hl:1-W.z3 v c≤ z26 (W.z3 v c):=le_max_right _ _
 linarith
theorem z39.z414 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z39 v k γ):W.PreCritical v k:=
 h.toStageTwoCriticalCore.z414 W v h.ice_nonempty
theorem z32.wlc (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z32 v k γ) (hW:W.z6 v):W.WLC v:=
 z58.wlc W v (kind:=.z82) (h.z82 W v hW)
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
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
def z116 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∀ a∈A,z29 (z17 U) (w.weight a) 0 < (7/9:ℝ)*α a
theorem z1656 (w:z9 ι (Fin m)) (α:ι→ ℝ)
  (A:Finset ι) (U:Finset (Fin m))
  (hn:∀ a∈A,∀ g∈U,0≤ w.weight a g)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  z116 w α A U:=by
 intro a ha
 have hs:=z650 w α A U a ha hf
 have hg:0≤ z29 (z17 U) (w.weight a) A.card:=
  z563 _ _ (fun g hg => hn a ha g (by simpa [z17] using! hg)) _
 linarith
omit [DecidableEq ι] in
theorem z1423 (w:z9 ι (Fin m)) (a:ι)
  (U V:Finset (Fin m)) (hVU:V⊆U) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight a g) :
  z29 (z17 V) (w.weight a) 0≤
   z29 (z17 U) (w.weight a) 0:=by
 have hmono:=z300 w a U ho hn
 cases hV:(z17 V)[0]? with
 | none =>
  have hh:=z563 (z17 U) (w.weight a)
   (fun g hg => hn g (by simpa [z17] using! hg)) 0
  simpa [z29,hV] using! hh
 | some g =>
  have hgV:g∈V:=by simpa [z17] using! (List.mem_of_getElem? hV)
  have hgU:g∈z17 U:=by simpa [z17] using! (hVU hgV)
  have hi:=hmono (Nat.zero_le ((z17 U).idxOf g))
  have hlu:(z17 U)[(z17 U).idxOf g]?= some g:=List.getElem?_idxOf hgU
  simpa only [z29,hV,hlu,Option.map_some,Option.getD_some] using! hi
omit [DecidableEq ι] in
theorem z116.mono {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A B:Finset ι} {U V:Finset (Fin m)} (h:z116 w α A U)
  (hBA:B⊆A) (hVU:V⊆U) (ho:z14 w)
  (hn:∀ a∈A,∀ g∈U,0≤ w.weight a g):z116 w α B V:=by
 intro a ha
 exact (z1423 w a U V hVU ho (hn a (hBA ha))).trans_lt (h a (hBA ha))
end MM
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
noncomputable def z517 (S:Finset Id) (fluid:ℝ)
  (v:Id→ ℝ) (τ:ℝ) (first:Id) (hf:z44 S v first)
  (hfluid:0≤ fluid) (hisolated:τ≤ v first+fluid)
  (hother:τ≤(∑ e∈S,v e)-v first+fluid)
  (htotal:2*τ≤ fluid+∑ e∈S,v e):z148 S fluid v τ:=by
 classical
 by_cases hv:v first≤τ
 ·exact z372 S fluid v τ first hf hv (by linarith) htotal
 ·exact {
   first:=first
   first_rank:=hf
   nonpebbles:=∅
   nonpebbles_subset:=Finset.empty_subset _
   nonpebbles_not_pebble:=by simp
   isolatedFluid:=0
   otherFluid:=fluid
   isolatedFluid_nonneg:=le_rfl
   otherFluid_nonneg:=hfluid
   fluid_eq:=zero_add _
   isolatedValue:=by simp only [Finset.sum_empty,zero_add]; exact le_of_not_ge hv
   otherValue:=by simp only [Finset.sum_empty,sub_zero]; linarith }
theorem z1358 (W:z1 Id C) (v:Id→ ℝ)
  (c:C) (hW:W.z28 v) (hc:c∈W.z0)
  (hp:2≤ W.z2 v c) (hf:(2/9:ℝ)≤ W.fluid c)
  (htotal:(8/9:ℝ)≤ W.z3 v c):W.z20 v c (4/9):=by
 classical
 obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0 < (W.pebbles v c).card by change 0 < W.z2 v c; omega)
 have hep:=(W.z16 v c e).mp he
 obtain ⟨a,ha⟩:=z126 (W.solids c) v hep.1 hep.2
 have haP:a∈W.pebbles v c:=(W.z16 v c a).mpr ⟨ha.1,ha.2.1⟩
 obtain ⟨b,hb,hba⟩:=Finset.exists_mem_ne (show 1 < (W.pebbles v c).card by change 1 < W.z2 v c; omega) a
 have hbs:=(W.z16 v c b).mp hb
 have hbE:b∈(W.solids c).erase a:=Finset.mem_erase.mpr ⟨hba,hbs.1⟩
 have hbSum:v b≤∑ e∈(W.solids c).erase a,v e:=
  Finset.single_le_sum (fun e he => hW.value_nonneg e ((W.z8 c e).mp (Finset.mem_of_mem_erase he)).1) hbE
 have hs:=Finset.sum_erase_add (W.solids c) v ha.1
 have hisolated:(4/9:ℝ)≤ v a+W.fluid c:=by have hh:=ha.2.1; unfold IsPebble at hh; linarith
 have hother:(4/9:ℝ)≤(∑ e∈W.solids c,v e)-v a+W.fluid c:=by
  have hh:=hbs.2; unfold IsPebble at hh; linarith
 exact ⟨(z517 (W.solids c) (W.fluid c) v (4/9) a ha
  (hW.z43 c hc) hisolated hother (by change 2*(4/9:ℝ)≤ W.z3 v c; linarith)).toWhole⟩
theorem z1359 (W:z1 Id C) (v:Id→ ℝ)
  (c:C) (hp:(W.solids c).card=2)
  (hall:∀ e∈W.solids c,IsPebble v e∧v e≤(4/9:ℝ))
  (htotal:(8/9:ℝ)≤ W.z3 v c):W.z20 v c (4/9):=by
 obtain ⟨a,b,hab,hs⟩:=Finset.card_eq_two.mp hp
 have ha:=hall a (by rw [hs]; simp)
 have hb:=hall b (by rw [hs]; simp)
 exact W.z497 v c a b (4/9) hab hs ha.1 hb.1 ha.2 hb.2 (by linarith)
theorem z1357 (W:z1 Id C) (v:Id→ ℝ)
  (c:C) (a q:Id) (hW:W.z28 v) (hc:c∈W.z0)
  (hs:W.solids c={a,q}) (hab:a≠q)
  (ha:(4/9:ℝ)≤ v a) (hq:IsPebble v q) (hqsmall:v q < (4/9:ℝ))
  (hother:(4/9:ℝ)≤ v q+W.fluid c)
  (htotal:(8/9:ℝ)≤ W.z3 v c):W.z20 v c (4/9):=by
 classical
 have hfirst:z44 (W.solids c) v a:=by
  refine ⟨by rw [hs]; simp,by unfold IsPebble; linarith,?_⟩
  intro e he _
  rcases (show e= a∨e= q by simpa [hs] using! he) with rfl | rfl
  ·exact Or.inr ⟨rfl,le_rfl⟩
  ·exact Or.inl (by linarith)
 have hsum:(∑ e∈W.solids c,v e)= v a+v q:=by simp [hs,hab]
 have hf:=hW.z43 c hc
 exact ⟨(z517 (W.solids c) (W.fluid c) v (4/9) a hfirst hf
  (by linarith) (by rw [hsum]; linarith)
  (by change 2*(4/9:ℝ)≤ W.z3 v c; linarith)).toWhole⟩
theorem z1361 (F Q:z1 Id C) (v:Id→ ℝ)
  (c:C) (hQ:Q.z28 v) (hc:c∈Q.z0)
  (hFrep:F.z25 v) (hQrep:Q.z25 v)
  (hpF:F.z2 v c=1) (hpQ:Q.z2 v c=2)
  (hkeep:F.solids c⊆Q.solids c) (hreserve:(4/9:ℝ)≤ F.fluid c)
  (hgain:F.z3 v c≤ Q.z3 v c)
  (hnew:∀ e∈Q.solids c,e∉F.solids c→ v e < (4/9:ℝ))
  (htotal:(8/9:ℝ)≤ Q.z3 v c):Q.z20 v c (4/9):=by
 classical
 have hSF:F.pebbles v c= F.solids c:=Finset.filter_eq_self.mpr (by
  intro e he
  obtain ⟨hel,hl⟩:=(F.z8 c e).mp he
  exact (hFrep e hel).mp ⟨c,hl⟩)
 have hSQ:Q.pebbles v c= Q.solids c:=Finset.filter_eq_self.mpr (by
  intro e he
  obtain ⟨hel,hl⟩:=(Q.z8 c e).mp he
  exact (hQrep e hel).mp ⟨c,hl⟩)
 have hcardF:(F.solids c).card=1:=by rw [← hSF]; exact hpF
 obtain ⟨a,ha⟩:=Finset.card_eq_one.mp hcardF
 have haF:a∈F.solids c:=by rw [ha]; simp
 have haQ:=hkeep haF
 have hcardQ:(Q.solids c).card=2:=by rw [← hSQ]; exact hpQ
 have hcardErase:((Q.solids c).erase a).card=1:=by rw [Finset.card_erase_of_mem haQ,hcardQ]
 obtain ⟨q,hq⟩:=Finset.card_eq_one.mp hcardErase
 have hqa:q≠a:=by
  have hmem:q∈(Q.solids c).erase a:=by rw [hq]; simp
  exact (Finset.mem_erase.mp hmem).1
 have hs:Q.solids c={a,q}:=by
  rw [← Finset.insert_erase haQ,hq]
 have hqQ:q∈Q.solids c:=by rw [hs]; simp
 have hpa:IsPebble v a:=by
  rw [← hSQ] at haQ
  exact (Q.z16 v c a).mp haQ |>.2
 have hpq:IsPebble v q:=by
  rw [← hSQ] at hqQ
  exact (Q.z16 v c q).mp hqQ |>.2
 have hqsmall:v q < (4/9:ℝ):=hnew q hqQ (by simpa only [ha,Finset.mem_singleton] using! hqa)
 by_cases hsmall:v a≤(4/9:ℝ)
 ·exact Q.z497 v c a q (4/9) hqa.symm hs hpa hpq hsmall hqsmall.le (by linarith)
 ·have hother:(4/9:ℝ)≤ v q+Q.fluid c:=by
   have hsumF:(∑ e∈F.solids c,v e)= v a:=by rw [ha]; simp
   have hsumQ:(∑ e∈Q.solids c,v e)= v a+v q:=by simp [hs,hqa.symm]
   unfold z3 at hgain
   rw [hsumF,hsumQ] at hgain
   linarith
  exact Q.z1357 v c a q hQ hc hs hqa.symm
   (le_of_not_ge hsmall) hpq hqsmall hother htotal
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
theorem z802 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ) (hrep:W.z25 v)
  (hq:q∈W.pebbles v Y) :
  (W.z103 v Z Y q cap δ).z25 v:=by
 intro e he
 by_cases heq:e= q
 ·subst e
  have hp:=(z16 W v Y q).mp hq |>.2
  simp [z103,exchange,z53,hp]
 ·simpa [z103,exchange,z53,heq] using! hrep e he
theorem z819 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  (W.z103 v Z Y q cap δ).solids Z= insert q (W.solids Z):=by
 rw [z103,z111,
  W.z203 Z Y ∅ {q} _ hZY (Finset.empty_subset _)
   (Finset.singleton_subset_iff.mpr hq)]
 simp
theorem z818 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  (W.z103 v Z Y q cap δ).solids Y=(W.solids Y).erase q:=by
 rw [z103,z111,
  W.z204 Z Y ∅ {q} _ hZY (Finset.empty_subset _)
   (Finset.singleton_subset_iff.mpr hq)]
 simp [Finset.sdiff_singleton_eq_erase]
theorem z573 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ) (hZY:Z≠Y) (hq:q∈W.pebbles v Y) :
  (W.z103 v Z Y q cap δ).z2 v Z= W.z2 v Z+1∧
   (W.z103 v Z Y q cap δ).z2 v Y+1= W.z2 v Y∧
   (∀ c,c≠Z→ c≠Y→
    (W.z103 v Z Y q cap δ).z2 v c= W.z2 v c):=by
 classical
 obtain ⟨hqs,hqp⟩:=(z16 W v Y q).mp hq
 have hqZ:q∉W.solids Z:=fun h => Finset.disjoint_left.mp (W.z35 hZY) h hqs
 refine ⟨?_,?_,?_⟩
 ·simp [z2,pebbles,W.z819 v Z Y q cap δ hZY hqs,
   Finset.filter_insert,hqp,hqZ]
 ·simpa [z2,pebbles,W.z818 v Z Y q cap δ hZY hqs,
   Finset.filter_erase] using! Finset.card_erase_add_one hq
 ·intro c hcZ hcY
  unfold z2 pebbles z103
  rw [z111,W.z153 Z Y ∅ {q} _ c hcZ hcY
   (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hqs)]
theorem z388 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  (W.z103 v Z Y q cap δ).z3 v Z=
    W.z3 v Z+(v q - min (v q) cap+δ)∧
   (W.z103 v Z Y q cap δ).z3 v Y=
    W.z3 v Y - (v q - min (v q) cap+δ)∧
   (∀ c,c≠Z→ c≠Y→
    (W.z103 v Z Y q cap δ).z3 v c= W.z3 v c):=by
 have hs:=Finset.singleton_subset_iff.mpr hq
 refine ⟨?_,?_,?_⟩
 ·have hh:=W.z327 v Z Y ∅ {q} (min (v q) cap-δ)
   hZY (Finset.empty_subset _) hs
  simp only [Finset.sum_empty,Finset.sum_singleton,sub_zero] at hh
  change (W.z53 Z Y ∅ {q} (min (v q) cap-δ)).z3 v Z=_
  rw [hh]; ring
 ·have hh:=W.z262 v Z Y ∅ {q} (min (v q) cap-δ)
   hZY (Finset.empty_subset _) hs
  simp only [Finset.sum_empty,Finset.sum_singleton,add_zero] at hh
  change (W.z53 Z Y ∅ {q} (min (v q) cap-δ)).z3 v Y=_
  rw [hh]; ring
 ·intro c hcZ hcY
  exact W.z255 v Z Y ∅ {q} _ c hcZ hcY
   (Finset.empty_subset _) hs
theorem z749 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ) (hZY:Z≠Y) :
  (W.z103 v Z Y q cap δ).fluid Z= W.fluid Z - (min (v q) cap-δ)∧
  (W.z103 v Z Y q cap δ).fluid Y= W.fluid Y+(min (v q) cap-δ)∧
  ∀ c,c≠Z→ c≠Y→ (W.z103 v Z Y q cap δ).fluid c= W.fluid c:=by
 exact ⟨W.z184 Z Y ∅ {q} _ hZY,
  W.z164 Z Y ∅ {q} _ hZY,
  fun c hcZ hcY => W.z196 Z Y ∅ {q} _ c hcZ hcY⟩
theorem z702 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ) (hW:W.z6 v)
  (hZ:Z∈W.z0) (hY:Y∈W.z0) (hZY:Z≠Y)
  (hq:q∈W.solids Y) (ha:0≤ min (v q) cap-δ)
  (hfund:min (v q) cap-δ≤ W.fluid Z):(W.z103 v Z Y q cap δ).z6 v:=by
 exact W.z239 v Z Y ∅ {q} _ hW hZ hY hZY (Finset.empty_subset _)
  (Finset.singleton_subset_iff.mpr hq) hfund ((neg_nonpos.mpr ha).trans (hW.1.z43 Y hY))
theorem z1058 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ) (hq:q∈W.solids Y) :
  (W.z103 v Z Y q cap δ).registry= W.registry:=
 W.z215 v Z Y ∅ {q} _ (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hq)
theorem z922 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  (W.z103 v Z Y q cap δ).deficits Z= z34 (W.deficits Z)
   (W.z3 v Z+(v q-min (v q) cap+δ))∧
  (W.z103 v Z Y q cap δ).deficits Y= z34 (W.deficits Y)
   (W.z3 v Y-(v q-min (v q) cap+δ)):=by
 obtain ⟨hZ,hY,_⟩:=W.z388 v Z Y q cap δ hZY hq
 exact ⟨congrArg (z34 (W.deficits Z)) hZ,
  congrArg (z34 (W.deficits Y)) hY⟩
theorem z1140 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ) (hZY:Z≠Y) (hq:q∈W.solids Y)
  (hW:W.z171 v) (c:C) (hc:c∈W.z0) (hcZ:c≠Z) (hcY:c≠Y) :
  (W.z103 v Z Y q cap δ).solids c= W.solids c∧
  (W.z103 v Z Y q cap δ).fluid c= W.fluid c∧
  (W.z103 v Z Y q cap δ).deficits c= W.deficits c:=by
 refine ⟨W.z153 Z Y ∅ {q} (min (v q) cap-δ) c hcZ hcY
  (Finset.empty_subset _) (Finset.singleton_subset_iff.mpr hq),
  (W.z749 v Z Y q cap δ hZY).2.2 c hcZ hcY,?_⟩
 exact W.z439 v Z Y ∅ {q} _ c hc hW
  ((W.z388 v Z Y q cap δ hZY hq).2.2 c hcZ hcY)
end z1
noncomputable def z96 (l:List ℝ):ℝ:=
 if h:l.toFinset.Nonempty then l.toFinset.max' h else 0
theorem z376 (l:List ℝ) :
  (l=[]∧z96 l=0)∨
  (z96 l∈l∧∀ d∈l,d≤ z96 l):=by
 classical
 by_cases h:l.toFinset.Nonempty
 ·right
  simp only [z96,dif_pos h]
  exact ⟨List.mem_toFinset.mp (Finset.max'_mem _ h),
   fun d hd => Finset.le_max' _ d (List.mem_toFinset.mpr hd)⟩
 ·left
  have hl:l=[]:=by simpa using! Finset.not_nonempty_iff_eq_empty.mp h
  simp [hl,z96]
theorem z682 (l:List ℝ) (hp:z182 l):0≤ z96 l:=by
 rcases z376 l with ⟨_,hd⟩ | ⟨hm,_⟩
 ·rw [hd]
 ·exact (hp _ hm).le
theorem z681 (l:List ℝ) (cap:ℝ) (hcap:0 < cap)
  (he:∀ d∈l,d < cap):z96 l < cap:=by
 rcases z376 l with ⟨_,hd⟩ | ⟨hm,_⟩
 ·simpa only [hd] using! hcap
 ·exact he _ hm
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
theorem z812 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap:ℝ) (hW:W.z171 v)
  (hZ:Z∈W.z0) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  let Q:=W.z103 v Z Y q cap (z96 (W.deficits Z))
  (Q.deficits Z).length≤(W.deficits Z).length∧
  (W.z3 v Z < 1→ (Q.deficits Z).length < (W.deficits Z).length)∧
  (∀ b:ℝ,(∀ e∈W.deficits Z,e < b)→ ∀ e∈Q.deficits Z,e < b):=by
 have hr:=hW Z hZ
 have hd:=z682 (W.deficits Z) hr.1
 have hg:0≤ v q-min (v q) cap+z96 (W.deficits Z):=by
  have hm:=min_le_left (v q) cap
  linarith
 have hgain:z96 (W.deficits Z)≤ v q-min (v q) cap+z96 (W.deficits Z):=by
  have hm:=min_le_left (v q) cap
  linarith
 dsimp only
 rw [(W.z922 v Z Y q cap _ hZY hq).1]
 refine ⟨z227 _ _ _ hr hg,?_,?_⟩
 ·intro hdef
  rcases z376 (W.deficits Z) with ⟨hl,_⟩ | ⟨hm,_⟩
  ·have hs:=hr.2
   rw [hl,List.sum_nil,z26,max_eq_right (by linarith:0≤1-W.z3 v Z)] at hs
   linarith
  ·exact z698 _ _ _ _ hr hm hgain
 ·intro b hb
  exact z192 _ _ _ b hr hg hb
end z1
theorem z1608 (l:List ℝ) (old new δ:ℝ)
  (hr:z141 l old) (hd:0≤δ) (hle:new≤ old)
  (hbound:old-new≤δ∨(1≤ old∧1-δ≤ new)) :
  z34 l new= l∨∃ e,0 < e∧e≤δ∧
   z34 l new= l++[e]:=by
 have hg:0≤ old-new:=sub_nonneg.mpr hle
 have hex:=z468 l old (old-new) hr hg
 simp only [sub_sub_cancel] at hex
 rcases hex with he | ⟨e,he,hel,heq⟩
 ·exact Or.inl he
 ·refine Or.inr ⟨e,he,?_,heq⟩
  rcases hbound with hl | ⟨ho,hn⟩
  ·exact hel.trans hl
  ·have hzero:l.sum=0:=hr.2.trans ((z71 old).mpr ho)
   have hsum:=(z428 l new hr.1).2
   rw [heq,List.sum_append,List.sum_singleton,hzero,zero_add] at hsum
   rw [hsum,z26]
   exact max_le hd (by linarith)
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
structure z222 (W:z1 Id C) (v:Id→ ℝ) (H:ℝ) (c:C):Prop where
 reservoir:W.z3 v c < 1→ (W.deficits c).length*H < W.fluid c
 capacity:W.z3 v c < 1→ W.z2 v c+(W.deficits c).length≤4
omit [DecidableEq Id] in
theorem z683 (W:z1 Id C) (v:Id→ ℝ)
  (hrep:W.z25 v) (c:C) (a:ℝ)
  (ha:∀ e∈W.pebbles v c,a≤ v e) :
  W.fluid c+W.z2 v c*a≤ W.z3 v c:=by
 classical
 unfold z3 z2
 rw [← W.z65 v hrep c]
 gcongr
 simpa only [Finset.sum_const,nsmul_eq_mul] using! Finset.sum_le_sum ha
theorem z1071 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ H:ℝ) (hW:W.z6 v)
  (hrep:W.z25 v) (hlocal:W.z222 v H Y)
  (hY:Y∈W.z0) (hZY:Z≠Y) (hq:q∈W.pebbles v Y)
  (hleast:∀ e∈W.pebbles v Y,v q≤ v e)
  (hcap:(cap=(1/3:ℝ)∧3≤ W.z2 v Y)∨
   (cap=(1/2:ℝ)∧2≤ W.z2 v Y))
  (hd:0≤δ) (hH:(2/9:ℝ)≤ H) (hpay:H < min (v q) cap-δ) :
  let Q:=W.z103 v Z Y q cap δ
  Q.z222 v H Y∧
   (Q.deficits Y= W.deficits Y∨∃ e,0 < e∧e≤δ∧Q.deficits Y= W.deficits Y++[e])∧
   (∀ b,(∀ e∈W.deficits Y,e < b)→ δ < b→ ∀ e∈Q.deficits Y,e < b)∧
   (δ=0→ 1≤ W.z3 v Y→ 1≤ Q.z3 v Y):=by
 classical
 let Q:=W.z103 v Z Y q cap δ
 have hs:=(W.z16 v Y q).mp hq
 have hqr:=W.z802 v Z Y q cap δ hrep hq
 have hp:=(W.z573 v Z Y q cap δ hZY hq).2.1
 have hf:=(W.z749 v Z Y q cap δ hZY).2.1
 have hv:=(W.z388 v Z Y q cap δ hZY hs.1).2.1
 have hl:=(W.z922 v Z Y q cap δ hZY hs.1).2
 have hfn:=hW.1.z43 Y hY
 have hgain:0≤ v q-min (v q) cap+δ:=by have hm:=min_le_left (v q) cap; linarith
 have hdecrease:Q.z3 v Y≤ W.z3 v Y:=by rw [hv]; linarith
 have hbound:W.z3 v Y-Q.z3 v Y≤δ∨
   (1≤ W.z3 v Y∧1-δ≤ Q.z3 v Y):=by
  by_cases hsmall:v q≤ cap
  ·left; rw [hv,min_eq_left hsmall]; linarith
  ·right
   have hbig:cap < v q:=lt_of_not_ge hsmall
   have hlower:=W.z683 v hrep Y (v q) hleast
   have hpost:∀ e∈Q.pebbles v Y,v q≤ v e:=by
    intro e he
    change e∈(Q.solids Y).filter (IsPebble v) at he
    rw [W.z818 v Z Y q cap δ hZY hs.1] at he
    exact hleast e (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp he).1,
     (Finset.mem_filter.mp he).2⟩)
   have hlower':=Q.z683 v hqr Y (v q) hpost
   change Q.fluid Y=_ at hf
   change Q.z2 v Y+1=_ at hp
   rw [hf,min_eq_right hbig.le] at hlower'
   rcases hcap with ⟨rfl,hp3⟩ | ⟨rfl,hp2⟩
   ·have ha:(3:ℝ)≤ W.z2 v Y:=by exact_mod_cast hp3
    have hb:(2:ℝ)≤ Q.z2 v Y:=by exact_mod_cast (show 2≤ Q.z2 v Y by omega)
    constructor <;> nlinarith
   ·have ha:(2:ℝ)≤ W.z2 v Y:=by exact_mod_cast hp2
    have hb:(1:ℝ)≤ Q.z2 v Y:=by exact_mod_cast (show 1≤ Q.z2 v Y by omega)
    constructor <;> nlinarith
 have hlist:Q.deficits Y= W.deficits Y∨∃ e,0 < e∧e≤δ∧Q.deficits Y= W.deficits Y++[e]:=by
  have hh:=z1608 (W.deficits Y) (W.z3 v Y) (Q.z3 v Y) δ
   (hW.2 Y hY) hd hdecrease hbound
  exact hh
 have hlen:(Q.deficits Y).length≤(W.deficits Y).length+1:=by
  rcases hlist with he | ⟨e,_,_,he⟩ <;> simp [he]
 have hcleanFour:4≤ Q.z2 v Y→ 1≤ Q.z3 v Y:=by
  intro hp4
  have hlower:=Q.z683 v hqr Y (2/9) (fun e he => (Q.z16 v Y e).mp he |>.2)
  have hp4r:(4:ℝ)≤ Q.z2 v Y:=by exact_mod_cast hp4
  rw [hf] at hlower
  nlinarith
 refine ⟨⟨?_,?_⟩,hlist,?_,?_⟩
 ·intro hdef
  change (Q.deficits Y).length*H < Q.fluid Y
  have hlenr:((Q.deficits Y).length:ℝ)≤(W.deficits Y).length+1:=by exact_mod_cast hlen
  by_cases ho:W.z3 v Y < 1
  ·have hr:=hlocal.reservoir ho
   rw [hf]
   nlinarith
  ·have hz:W.deficits Y=[]:=by
    apply (z180 (hW.2 Y hY).1).mp
    rw [(hW.2 Y hY).2]
    exact (z71 _).mpr (le_of_not_gt ho)
   rw [hz,List.length_nil] at hlenr
   norm_num at hlenr
   have hm:(Q.deficits Y).length*H≤ H:=by
    calc
     _≤1*H:=mul_le_mul_of_nonneg_right (by exact_mod_cast hlenr) (by linarith)
     _= H:=one_mul H
   rw [hf]
   nlinarith
 ·intro hdef
  change Q.z2 v Y+(Q.deficits Y).length≤4
  by_cases ho:W.z3 v Y < 1
  ·have hc:=hlocal.capacity ho
   change Q.z2 v Y+1=_ at hp
   omega
  ·have hz:W.deficits Y=[]:=by
    apply (z180 (hW.2 Y hY).1).mp
    rw [(hW.2 Y hY).2]
    exact (z71 _).mpr (le_of_not_gt ho)
   have hp3:Q.z2 v Y≤3:=by
    by_contra hn
    exact not_lt_of_ge (hcleanFour (by omega)) hdef
   rw [hz,List.length_nil] at hlen
   omega
 ·intro b hb hd e he
  rcases hlist with heq | ⟨extra,_,hecap,heq⟩
  ·exact hb e (heq ▸ he)
  ·rw [heq] at he
   rcases List.mem_append.mp he with he | he
   ·exact hb e he
   ·have hee:e= extra:=by simpa using! he
    exact hee ▸ hecap.trans_lt hd
 ·intro hd0 hclean
  rcases hbound with hb | ⟨_,hb⟩ <;> linarith
end z1
theorem z814 (l:List ℝ) (b:ℝ) (h:∀ e∈l,e≤ b) :
  l.sum≤ l.length*b:=by
 induction l with
 | nil => simp
 | cons a l ih =>
  have ha:=h a (by simp)
  have hl:=ih (fun e he => h e (List.mem_cons_of_mem _ he))
  simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
  nlinarith
theorem z1072 (l:List ℝ) (b:ℝ) (hl:l≠[]) (h:∀ e∈l,e < b) :
  l.sum < l.length*b:=by
 cases l with
 | nil => exact False.elim (hl rfl)
 | cons a l =>
  have ha:=h a (by simp)
  have ht:=z814 l b (fun e he => (h e (List.mem_cons_of_mem _ he)).le)
  simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
  nlinarith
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
omit [LinearOrder Id] in
theorem z523 (W:z1 Id C) (v:Id→ ℝ) (c:C)
  (hc:c∈W.z0) (hW:W.z171 v) (ε:ℝ)
  (hd:W.z3 v c < 1) (he:∀ e∈W.deficits c,e < ε) :
  1-(W.deficits c).length*ε < W.z3 v c:=by
 have hr:=hW c hc
 have hs:(W.deficits c).sum=1-W.z3 v c:=by
  rw [hr.2,z26,max_eq_right (by linarith:0≤1-W.z3 v c)]
 have hn:W.deficits c≠[]:=by intro hh; rw [hh,List.sum_nil] at hs; linarith
 have hl:=z1072 (W.deficits c) ε hn he
 linarith
omit [LinearOrder Id] in
theorem z1371 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hrep:W.z25 v)
  (H ε:ℝ) (hH:(2/9:ℝ)≤ H) (heps:ε≤(1/27:ℝ))
  (hmax:∀ e∈W.live,v e < (5/9:ℝ))
  (hloc:∀ c∈W.z0,W.z222 v H c)
  (hentry:∀ c∈W.z0,∀ e∈W.deficits c,e < ε) :
  (∀ c∈W.z0,W.z2 v c=0→ (2/3:ℝ) < W.fluid c)∧
  (∀ c∈W.z0,W.z2 v c=1→ (1/3:ℝ) < W.fluid c):=by
 classical
 have hvalue:∀ c∈W.z0,W.z3 v c < 1→
   1-(W.deficits c).length*ε < W.z3 v c:=
  fun c hc hd => W.z523 v c hc hW.2 ε hd (hentry c hc)
 constructor
 ·intro c hc hp
  have hs:W.solids c=∅:=Finset.card_eq_zero.mp (by
   simpa only [z2,W.z65 v hrep] using! hp)
  have hv:W.z3 v c= W.fluid c:=by simp [z3,hs]
  by_cases hd:W.z3 v c < 1
  ·have hb:=hvalue c hc hd
   have hc4:=(hloc c hc).capacity hd
   have hc4r:((W.deficits c).length:ℝ)≤4:=by exact_mod_cast (show (W.deficits c).length≤4 by omega)
   rw [hv] at hb
   nlinarith
  ·rw [hv] at hd
   linarith
 ·intro c hc hp
  have hs:(W.solids c).card=1:=by
   simpa only [z2,W.z65 v hrep] using! hp
  obtain ⟨e,he⟩:=Finset.card_eq_one.mp hs
  have hl:e∈W.live:=((W.z8 c e).mp (by simp [he])).1
  have hve:=hmax e hl
  have hv:W.z3 v c= W.fluid c+v e:=by simp [z3,he]
  by_cases hd:W.z3 v c < 1
  ·by_cases hn:(W.deficits c).length≤1
   ·have hnr:((W.deficits c).length:ℝ)≤1:=by exact_mod_cast hn
    have hb:=hvalue c hc hd
    rw [hv] at hb
    nlinarith
   ·have hnr:(2:ℝ)≤(W.deficits c).length:=by exact_mod_cast (show 2≤(W.deficits c).length by omega)
    have hr:=(hloc c hc).reservoir hd
    nlinarith
  ·rw [hv] at hd
   linarith
inductive z257 (v:Id→ ℝ):z1 Id C→ z1 Id C→ ℕ→ Prop
 | refl (W):z257 v W W 0
 | step {W Q:z1 Id C} {n:ℕ} (Z Y:C) (q:Id)
   (hZ:Z∈W.z0) (hY:Y∈W.z0) (hZY:Z≠Y)
   (hshort:W.z2 v Z < 2) (hdonor:3≤ W.z2 v Y)
   (hq:q∈W.pebbles v Y) (hleast:∀ e∈W.pebbles v Y,v q≤ v e)
   (hpay:0 < min (v q) (1/3:ℝ)-z96 (W.deficits Z))
   (hfund:min (v q) (1/3:ℝ)-z96 (W.deficits Z)≤ W.fluid Z)
   (tail:z257 v (W.z103 v Z Y q (1/3) (z96 (W.deficits Z))) Q n) :
   z257 v W Q (n+1)
inductive z291 (v:Id→ ℝ) (donors:Finset C) :
  z1 Id C→ z1 Id C→ ℕ→ Prop
 | refl (W):z291 v donors W W 0
 | step {W Q:z1 Id C} {n:ℕ} (Z Y:C) (q:Id)
   (hZ:Z∈W.z0) (hY:Y∈W.z0) (hZY:Z≠Y)
   (hbad:W.z3 v Z≤(7/9:ℝ)+W.z18 v)
   (hzero:W.z2 v Z=0) (hD:Y∈donors) (hdonor:2≤ W.z2 v Y)
   (hq:q∈W.pebbles v Y) (hleast:∀ e∈W.pebbles v Y,v q≤ v e)
   (hentry:z96 (W.deficits Z)∈W.deficits Z)
   (hpay:0 < min (v q) (1/2:ℝ)-z96 (W.deficits Z))
   (hfund:min (v q) (1/2:ℝ)-z96 (W.deficits Z)≤ W.fluid Z)
   (tail:z291 v donors (W.z103 v Z Y q (1/2) (z96 (W.deficits Z))) Q n) :
   z291 v donors W Q (n+1)
theorem z1078 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap δ:ℝ) (hZ:Z∈W.z0) (hZY:Z≠Y)
  (hshort:W.z2 v Z < 2) (hthree:3≤ W.z2 v Y)
  (hq:q∈W.pebbles v Y) :
  (W.z103 v Z Y q cap δ).shortage v+1= W.shortage v:=by
 classical
 obtain ⟨hcZ,hcY,hcO⟩:=W.z573 v Z Y q cap δ hZY hq
 have heq:∀ c∈W.z0,
   (2-(W.z103 v Z Y q cap δ).z2 v c)+(if c= Z then 1 else 0)=
    2-W.z2 v c:=by
  intro c _
  by_cases hc:c= Z
  ·rw [hc]; simp only [ite_true,hcZ]; omega
  ·simp only [if_neg hc,add_zero]
   by_cases hc':c= Y
   ·subst c; omega
   ·rw [hcO c hc hc']
 have hs:=Finset.sum_congr rfl heq
 simpa [shortage,Finset.sum_add_distrib,hZ] using! hs
theorem z291.z806 {v:Id→ ℝ} {D:Finset C} {W Q:z1 Id C} {n:ℕ}
  (ht:z291 v D W Q n) (hW:W.z6 v) :
  Q.z6 v∧Q.live= W.live∧Q.z0= W.z0∧Q.registry= W.registry:=by
 induction ht with
 | refl => exact ⟨hW,rfl,rfl,rfl⟩
 | @step W Q n Z Y q hZ hY hZY hbad hzero hD hdonor hq hleast hentry hpay hfund ht ih =>
  have hs:=(W.z16 v Y q).mp hq
  have hM:=W.z702 v Z Y q (1/2) _ hW hZ hY hZY hs.1 hpay.le hfund
  obtain ⟨hQ,hl,hc,hr⟩:=ih hM
  exact ⟨hQ,hl,hc,hr.trans (W.z1058 v Z Y q (1/2) _ hs.1)⟩
theorem z811 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap:ℝ) (hW:W.z171 v)
  (hZ:Z∈W.z0) (hZY:Z≠Y) (hq:q∈W.solids Y) :
  W.z3 v Z≤
   (W.z103 v Z Y q cap (z96 (W.deficits Z))).z3 v Z:=by
 rw [(W.z388 v Z Y q cap _ hZY hq).1]
 have hd:=z682 (W.deficits Z) (hW Z hZ).1
 have hm:=min_le_left (v q) cap
 linarith
theorem z1611 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (cap:ℝ) (hW:W.z171 v)
  (hZ:Z∈W.z0) (hZY:Z≠Y) (hq:q∈W.pebbles v Y) :
  let Q:=W.z103 v Z Y q cap (z96 (W.deficits Z))
  Q.z3 v Z < 1→
   Q.z2 v Z+(Q.deficits Z).length≤ W.z2 v Z+(W.deficits Z).length:=by
 let Q:=W.z103 v Z Y q cap (z96 (W.deficits Z))
 dsimp only
 intro hd
 have hs:=(W.z16 v Y q).mp hq
 have hg:=W.z811 v Z Y q cap hW hZ hZY hs.1
 have hdef:W.z3 v Z < 1:=hg.trans_lt hd
 have hl:=(W.z812 v Z Y q cap hW hZ hZY hs.1).2.1 hdef
 have hp:=(W.z573 v Z Y q cap (z96 (W.deficits Z)) hZY hq).1
 change Q.z2 v Z=_ at hp
 change (Q.deficits Z).length < _ at hl
 change Q.z2 v Z+(Q.deficits Z).length≤_
 omega
theorem z1610 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (hW:W.z171 v)
  (hZ:Z∈W.z0) (hZY:Z≠Y) (hq:q∈W.solids Y)
  (hcap:W.z3 v Z < 1→ (W.deficits Z).length≤4)
  (he:∀ e∈W.deficits Z,e < (1/27:ℝ)) (hqbig:(4/9:ℝ)≤ v q) :
  1≤(W.z103 v Z Y q (1/3) (z96 (W.deficits Z))).z3 v Z:=by
 have hg:=W.z811 v Z Y q (1/3) hW hZ hZY hq
 by_cases hd:W.z3 v Z < 1
 ·have hr:=hW Z hZ
  have hsum:(W.deficits Z).sum=1-W.z3 v Z:=by
   rw [hr.2,z26,max_eq_right (by linarith:0≤1-W.z3 v Z)]
  rcases z376 (W.deficits Z) with ⟨hl,_⟩ | ⟨hm,hmax⟩
  ·rw [hl,List.sum_nil] at hsum
   linarith
  ·have hδ:=he _ hm
   have hδ0:=hr.1 _ hm
   have hc:((W.deficits Z).length:ℝ)≤4:=by exact_mod_cast hcap hd
   have hbound:=z814 (W.deficits Z) (z96 (W.deficits Z)) hmax
   rw [hsum] at hbound
   rw [(W.z388 v Z Y q (1/3) _ hZY hq).1,
    min_eq_right (by linarith:(1/3:ℝ)≤ v q)]
   nlinarith
 ·exact (le_of_not_gt hd).trans hg
structure z230 (F W:z1 Id C) (v:Id→ ℝ) (H ε R:ℝ):Prop where
 wellFormed:W.z6 v
 representation:W.z25 v
 live:W.live= F.live
 z0:W.z0= F.z0
 entries:∀ c∈W.z0,∀ e∈W.deficits c,e < ε∧e < R
 capacity:∀ c∈W.z0,W.z3 v c < 1→ W.z2 v c+(W.deficits c).length≤4
 donor_count:∀ c∈F.z0,2≤ F.z2 v c→ 2≤ W.z2 v c
 donor_local:∀ c∈F.z0,2≤ F.z2 v c→ W.z222 v H c
 donor_solids:∀ c∈F.z0,2≤ F.z2 v c→ W.solids c⊆F.solids c
 target_count:∀ c∈F.z0,F.z2 v c < 2→
  F.z2 v c≤ W.z2 v c∧W.z2 v c≤2
 target_fluid:∀ c∈F.z0,F.z2 v c < 2→
  F.fluid c≤ W.fluid c+((W.z2 v c:ℝ)-F.z2 v c)/3
 target_value:∀ c∈F.z0,F.z2 v c < 2→ F.z3 v c≤ W.z3 v c
 target_solids:∀ c∈F.z0,F.z2 v c < 2→ F.solids c⊆W.solids c
 target_capacity:∀ c∈F.z0,F.z2 v c < 2→ W.z3 v c < 1→
  W.z2 v c+(W.deficits c).length≤ F.z2 v c+(F.deficits c).length
 target_incoming:∀ c∈F.z0,F.z2 v c < 2→ W.z3 v c < 1→
  ∀ e∈W.solids c,e∉F.solids c→ v e < (4/9:ℝ)
omit [LinearOrder Id] in
theorem z230.initial (F:z1 Id C) (v:Id→ ℝ) (H ε R:ℝ)
  (hF:F.z6 v) (hrep:F.z25 v)
  (he:∀ c∈F.z0,∀ e∈F.deficits c,e < ε∧e < R)
  (hl:∀ c∈F.z0,F.z222 v H c):F.z230 F v H ε R:=by
 refine ⟨hF,hrep,rfl,rfl,he,fun c hc => (hl c hc).capacity,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact fun _ _ hp => hp
 ·exact fun c hc _ => hl c hc
 ·exact fun _ _ _ => Finset.Subset.refl _
 ·exact fun _ _ hp => ⟨le_rfl,hp.le⟩
 ·intro c hc hp; simp
 ·exact fun _ _ _ => le_rfl
 ·exact fun _ _ _ => Finset.Subset.refl _
 ·exact fun _ _ _ _ => le_rfl
 ·exact fun _ _ _ _ _ he hn => False.elim (hn he)
omit [LinearOrder Id] in
theorem z230.funding (F W:z1 Id C) (v:Id→ ℝ) {H ε R:ℝ}
  (h:F.z230 W v H ε R)
  (hzero:∀ c∈F.z0,F.z2 v c=0→ (2/3:ℝ) < F.fluid c)
  (hone:∀ c∈F.z0,F.z2 v c=1→ (1/3:ℝ) < F.fluid c)
  (Z:C) (hZ:Z∈W.z0) (hshort:W.z2 v Z < 2) :
  F.z2 v Z < 2∧(1/3:ℝ) < W.fluid Z:=by
 have hZF:Z∈F.z0:=h.z0 ▸ hZ
 have hfew:F.z2 v Z < 2:=by
  by_contra hh
  have hn:=h.donor_count Z hZF (le_of_not_gt hh)
  omega
 have hc:=h.target_count Z hZF hfew
 have hf:=h.target_fluid Z hZF hfew
 refine ⟨hfew,?_⟩
 have hcurr:W.z2 v Z≤1:=by omega
 have hcurrR:(W.z2 v Z:ℝ)≤1:=by exact_mod_cast hcurr
 rcases Nat.eq_zero_or_pos (F.z2 v Z) with hz | hp
 ·have hFf:=hzero Z hZF hz
  rw [hz,Nat.cast_zero] at hf
  linarith
 ·have ho:F.z2 v Z=1:=by omega
  have hFf:=hone Z hZF ho
  rw [ho,Nat.cast_one] at hf
  linarith
theorem z230.step (F W:z1 Id C) (v:Id→ ℝ) {H ε R:ℝ}
  (h:F.z230 W v H ε R) (hH:(2/9:ℝ)≤ H)
  (heps:0 < ε) (hR:0 < R) (heH:H+ε < (1/3:ℝ)) (heSmall:ε≤(1/27:ℝ))
  (hmin:∀ e∈F.z5 v,H+R≤ v e)
  (hzero:∀ c∈F.z0,F.z2 v c=0→ (2/3:ℝ) < F.fluid c)
  (hone:∀ c∈F.z0,F.z2 v c=1→ (1/3:ℝ) < F.fluid c)
  (Z Y:C) (q:Id) (hZ:Z∈W.z0) (hY:Y∈W.z0) (hZY:Z≠Y)
  (hshort:W.z2 v Z < 2) (hdonor:3≤ W.z2 v Y)
  (hq:q∈W.pebbles v Y) (hleast:∀ e∈W.pebbles v Y,v q≤ v e) :
  let δ:=z96 (W.deficits Z)
  0 < min (v q) (1/3:ℝ)-δ∧min (v q) (1/3:ℝ)-δ≤ W.fluid Z∧
   F.z230 (W.z103 v Z Y q (1/3) δ) v H ε R:=by
 classical
 let δ:=z96 (W.deficits Z)
 let Q:=W.z103 v Z Y q (1/3) δ
 have hWF:=h.wellFormed
 have hs:=(W.z16 v Y q).mp hq
 have hZF:Z∈F.z0:=h.z0 ▸ hZ
 have hYF:Y∈F.z0:=h.z0 ▸ hY
 obtain ⟨hZ0,hfund0⟩:=h.funding F W v hzero hone Z hZ hshort
 have hY0:2≤ F.z2 v Y:=by
  by_contra hh
  have hp:=(h.target_count Y hYF (lt_of_not_ge hh)).2
  omega
 have hd0:0≤δ:=z682 _ (hWF.2 Z hZ).1
 have hdε:δ < ε:=z681 _ ε heps (fun e he => (h.entries Z hZ e he).1)
 have hdR:δ < R:=z681 _ R hR (fun e he => (h.entries Z hZ e he).2)
 have hqmin:H+R≤ v q:=hmin q (by
  apply Finset.mem_filter.mpr
  exact ⟨h.live ▸ ((W.z8 Y q).mp hs.1).1,hs.2⟩)
 have hpayH:H < min (v q) (1/3:ℝ)-δ:=by
  have hm:H+δ < min (v q) (1/3:ℝ):=lt_min (by linarith) (by linarith)
  linarith
 have hpay:0 < min (v q) (1/3:ℝ)-δ:=by linarith
 have hfund:min (v q) (1/3:ℝ)-δ≤ W.fluid Z:=by
  have hm:=min_le_right (v q) (1/3:ℝ)
  linarith
 have hQ:=W.z702 v Z Y q (1/3) δ hWF hZ hY hZY hs.1 hpay.le hfund
 have hp:=W.z573 v Z Y q (1/3) δ hZY hq
 have hval:=W.z388 v Z Y q (1/3) δ hZY hs.1
 have hfl:=W.z749 v Z Y q (1/3) δ hZY
 have hgain:=W.z811 v Z Y q (1/3) hWF.2 hZ hZY hs.1
 have htl:=W.z812 v Z Y q (1/3) hWF.2 hZ hZY hs.1
 have htc:=W.z1611 v Z Y q (1/3) hWF.2 hZ hZY hq
 obtain ⟨hdl,_,hde,_⟩:=W.z1071 v Z Y q (1/3) δ H hWF h.representation
  (h.donor_local Y hYF hY0) hY hZY hq hleast (Or.inl ⟨rfl,hdonor⟩) hd0 hH hpayH
 have hother:∀ c∈W.z0,c≠Z→ c≠Y→
   Q.solids c= W.solids c∧Q.fluid c= W.fluid c∧Q.deficits c= W.deficits c:=
  fun c hc hz hy => W.z1140 v Z Y q (1/3) δ hZY hs.1 hWF.2 c hc hz hy
 have hpcO:∀ c,c≠Z→ c≠Y→ Q.z2 v c= W.z2 v c:=hp.2.2
 have hvalO:∀ c,c≠Z→ c≠Y→ Q.z3 v c= W.z3 v c:=hval.2.2
 have hnewdef:Q.z3 v Z < 1→ W.z3 v Z < 1:=fun hd => hgain.trans_lt hd
 have hzNe:∀ c,2≤ F.z2 v c→ c≠Z:=by intro c hc he; subst c; omega
 have hyNe:∀ c,F.z2 v c < 2→ c≠Y:=by intro c hc he; subst c; omega
 refine ⟨hpay,hfund,hQ,W.z802 v Z Y q (1/3) δ h.representation hq,
  h.live,h.z0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro c hc e he
  by_cases hz:c= Z
  ·subst c
   exact ⟨htl.2.2 ε (fun e he => (h.entries Z hZ e he).1) e he,
    htl.2.2 R (fun e he => (h.entries Z hZ e he).2) e he⟩
  ·by_cases hy:c= Y
   ·subst c
    exact ⟨hde ε (fun e he => (h.entries Y hY e he).1) hdε e he,
     hde R (fun e he => (h.entries Y hY e he).2) hdR e he⟩
   ·exact h.entries c hc e ((hother c hc hz hy).2.2 ▸ he)
 ·intro c hc hd
  by_cases hz:c= Z
  ·subst c; exact (htc hd).trans (h.capacity Z hZ (hnewdef hd))
  ·by_cases hy:c= Y
   ·subst c; exact hdl.capacity hd
   ·rw [hpcO c hz hy,(hother c hc hz hy).2.2]
    exact h.capacity c hc (hvalO c hz hy ▸ hd)
 ·intro c hc ho
  have hz:=hzNe c ho
  by_cases hy:c= Y
  ·subst c
   have hh:=hp.2.1
   change 2≤ Q.z2 v Y
   change Q.z2 v Y+1=_ at hh
   omega
  ·rw [hpcO c hz hy]
   exact h.donor_count c hc ho
 ·intro c hc ho
  have hz:=hzNe c ho
  by_cases hy:c= Y
  ·subst c; exact hdl
  ·have hcW:c∈W.z0:=h.z0 ▸ hc
   have he:=hother c hcW hz hy
   constructor
   ·intro hd
    rw [he.2.1,he.2.2]
    exact (h.donor_local c hc ho).reservoir (hvalO c hz hy ▸ hd)
   ·intro hd
    rw [hpcO c hz hy,he.2.2]
    exact (h.donor_local c hc ho).capacity (hvalO c hz hy ▸ hd)
 ·intro c hc ho
  have hz:=hzNe c ho
  by_cases hy:c= Y
  ·subst c
   rw [W.z818 v Z Y q (1/3) δ hZY hs.1]
   exact (Finset.erase_subset _ _).trans (h.donor_solids Y hc ho)
  ·rw [(hother c (h.z0 ▸ hc) hz hy).1]
   exact h.donor_solids c hc ho
 ·intro c hc ho
  have hy:=hyNe c ho
  by_cases hz:c= Z
  ·subst c
   have hpc:=hp.1
   have h0:=h.target_count Z hc ho
   change Q.z2 v Z=_ at hpc
   change F.z2 v Z≤ Q.z2 v Z∧Q.z2 v Z≤2
   omega
  ·rw [hpcO c hz hy]
   exact h.target_count c hc ho
 ·intro c hc ho
  have hy:=hyNe c ho
  by_cases hz:c= Z
  ·subst c
   have h0:=h.target_fluid Z hc ho
   have hm:=min_le_right (v q) (1/3:ℝ)
   rw [hfl.1,hp.1,Nat.cast_add,Nat.cast_one]
   linarith
  ·rw [(hother c (h.z0 ▸ hc) hz hy).2.1,hpcO c hz hy]
   exact h.target_fluid c hc ho
 ·intro c hc ho
  have hy:=hyNe c ho
  by_cases hz:c= Z
  ·subst c; exact (h.target_value Z hc ho).trans hgain
  ·rw [hvalO c hz hy]; exact h.target_value c hc ho
 ·intro c hc ho
  have hy:=hyNe c ho
  by_cases hz:c= Z
  ·subst c
   rw [W.z819 v Z Y q (1/3) δ hZY hs.1]
   exact (h.target_solids Z hc ho).trans (Finset.subset_insert _ _)
  ·rw [(hother c (h.z0 ▸ hc) hz hy).1]
   exact h.target_solids c hc ho
 ·intro c hc ho hd
  have hy:=hyNe c ho
  by_cases hz:c= Z
  ·subst c
   exact (htc hd).trans (h.target_capacity Z hc ho (hnewdef hd))
  ·rw [hpcO c hz hy,(hother c (h.z0 ▸ hc) hz hy).2.2]
   exact h.target_capacity c hc ho (hvalO c hz hy ▸ hd)
 ·intro c hc ho hd e he hn
  have hy:=hyNe c ho
  by_cases hz:c= Z
  ·subst c
   rw [W.z819 v Z Y q (1/3) δ hZY hs.1] at he
   rcases Finset.mem_insert.mp he with heq | he
   ·subst e
    by_contra hh
    have hclean:=W.z1610 v Z Y q hWF.2 hZ hZY hs.1
     (fun hd => by have hh:=h.capacity Z hZ hd; omega)
     (fun e he => ((h.entries Z hZ e he).1).trans_le heSmall) (le_of_not_gt hh)
    exact not_lt_of_ge hclean hd
   ·exact h.target_incoming Z hc ho (hnewdef hd) e he hn
  ·rw [(hother c (h.z0 ▸ hc) hz hy).1] at he
   exact h.target_incoming c hc ho (hvalO c hz hy ▸ hd) e he hn
theorem z230.z846 (F W:z1 Id C) (v:Id→ ℝ) {H ε R:ℝ}
  (h:F.z230 W v H ε R) (hH:(2/9:ℝ)≤ H)
  (heps:0 < ε) (hR:0 < R) (heH:H+ε < (1/3:ℝ)) (heSmall:ε≤(1/27:ℝ))
  (hmin:∀ e∈F.z5 v,H+R≤ v e)
  (hP:2*F.z0.card≤(F.z5 v).card)
  (hzero:∀ c∈F.z0,F.z2 v c=0→ (2/3:ℝ) < F.fluid c)
  (hone:∀ c∈F.z0,F.z2 v c=1→ (1/3:ℝ) < F.fluid c) :
  ∃ (Q:z1 Id C) (n:ℕ),z257 v W Q n∧
   F.z230 Q v H ε R∧(∀ c∈Q.z0,2≤ Q.z2 v c)∧
   n= W.shortage v:=by
 classical
 generalize hm:W.shortage v= m
 induction m using Nat.strong_induction_on generalizing W with
 | h m ih =>
  by_cases hz:W.shortage v=0
  ·exact ⟨W,0,.refl W,h,(W.z684 v).mp hz,by omega⟩
  ·have hneed:∃ Z∈W.z0,W.z2 v Z < 2:=by
    by_contra hh
    apply hz
    apply (W.z684 v).mpr
    push_neg at hh
    exact hh
   obtain ⟨Z,hZ,hshort⟩:=hneed
   have hpW:2*W.z0.card≤(W.z5 v).card:=by
    simpa only [h.z0,z5,h.live] using! hP
   obtain ⟨Y,hY,hYZ,hdonor⟩:=W.z884 v h.wellFormed.1 h.representation hpW hZ hshort
   obtain ⟨q,hq,hleast⟩:=W.z543 v hdonor
   let V:=W.z103 v Z Y q (1/3) (z96 (W.deficits Z))
   obtain ⟨hpay,hfund,hV⟩:=h.step F W v hH heps hR heH heSmall hmin hzero hone
    Z Y q hZ hY hYZ.symm hshort hdonor hq hleast
   have hd:=W.z1078 v Z Y q (1/3) (z96 (W.deficits Z)) hZ hYZ.symm hshort hdonor hq
   change V.shortage v+1= W.shortage v at hd
   have hlt:V.shortage v < m:=by omega
   obtain ⟨Q,n,ht,hQ,hminQ,hn⟩:=ih (V.shortage v) hlt V hV rfl
   refine ⟨Q,n+1,.step Z Y q hZ hY hYZ.symm hshort hdonor hq hleast hpay hfund ht,hQ,hminQ,?_⟩
   omega
theorem z1370 (F:z1 Id C) (v:Id→ ℝ)
  (H ε R:ℝ) (hF:F.z6 v) (hrep:F.z25 v)
  (hH:(2/9:ℝ)≤ H) (heps:0 < ε) (hR:0 < R)
  (heH:H+ε < (1/3:ℝ)) (heSmall:ε≤(1/27:ℝ))
  (hmin:∀ e∈F.z5 v,H+R≤ v e)
  (hP:2*F.z0.card≤(F.z5 v).card)
  (hmax:∀ e∈F.live,v e < (5/9:ℝ))
  (hentry:∀ c∈F.z0,∀ e∈F.deficits c,e < ε∧e < R)
  (hloc:∀ c∈F.z0,F.z222 v H c) :
  ∃ (Q:z1 Id C) (n:ℕ),z257 v F Q n∧
   F.z230 Q v H ε R∧(∀ c∈Q.z0,2≤ Q.z2 v c)∧
   n= F.shortage v:=by
 obtain ⟨hzero,hone⟩:=F.z1371 v hF hrep H ε hH heSmall hmax hloc
  (fun c hc e he => (hentry c hc e he).1)
 exact (z230.initial F v H ε R hF hrep hentry hloc).z846 F F v
  hH heps hR heH heSmall hmin hP hzero hone
end z1
namespace z1
variable {Id C ι:Type*} [LinearOrder Id] [DecidableEq C] [DecidableEq ι] {m:ℕ}
omit [DecidableEq ι] in
theorem z57.z1378 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι) (U:Finset (Fin m))
  {k:ℕ} (hk:0 < k) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (h:W.z57 v k) (hv:W.z7 v w i U)
  (hP:2*k < (W.z5 v).card)
  (hf:¬ z36 w α i (z22 (z17 U) (z12 k .r2))) :
  ∀ c∈W.z0,∀ δ∈W.deficits c,δ < 1/27 - W.z18 v:=by
 have hp:=(z37.z66 W).z209 v (2*k) hP
 change (2/9:ℝ)≤ z10 W.live.toList v (2*k) at hp
 have htail:=W.z224 v w α i U hk hα ho hn hv hf (j:=2*k) le_rfl
 have hlen:2*k < (z4 v W.live.toList).length:=by
  have hh:=Finset.card_le_card (Finset.filter_subset (IsPebble v) W.live)
  simp only [z85,Finset.length_toList]
  change (W.z5 v).card≤ W.live.card at hh
  omega
 let q:=(z4 v W.live.toList)[2*k]'hlen
 have hq:q∈W.z5 v:=by
  apply (W.z105 v q).mpr
  refine ⟨Finset.mem_toList.mp ((z47 v _ q).mp (List.getElem_mem hlen)),?_⟩
  simpa [IsPebble,q,z10,z29,List.getElem?_eq_getElem hlen] using! hp
 have hqv:v q < (7/27:ℝ):=by
  simpa [IsPebble,q,z10,z29,List.getElem?_eq_getElem hlen] using! htail
 intro c hc δ hd
 have hb:=h.z399 W v hc hd hq
 linarith
theorem z57.z928 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hv:W.z7 v w i U) (h:W.z57 v A.card)
  (hP:2*A.card < (W.z5 v).card)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z12 A.card .r2)) :
  ∀ c∈W.z0,∀ δ∈W.deficits c,δ < (1/27:ℝ)-W.z18 v:=by
 exact h.z1378 W v w α i U (Finset.card_pos.mpr ⟨i,hi⟩) hα ho hn hv hP
  (z137 w α i A U _ hi hf)
omit [LinearOrder Id] in
theorem z57.z1143 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) {k:ℕ} (h:W.z57 v k)
  (hb:∀ c∈W.z0,∀ δ∈W.deficits c,δ < (1/27:ℝ)-W.z18 v)
  (hd:W.z176 v):W.z18 v < (1/27:ℝ):=by
 obtain ⟨c,hc,hd⟩:=hd
 obtain ⟨δ,hδ⟩:=List.exists_mem_of_ne_nil (W.deficits c) (W.z296 v hW hc hd)
 have hp:=(h.actual c hc).1 δ hδ
 have he:=hb c hc δ hδ
 linarith
theorem z57.z1079 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hv:W.z7 v w i U) (h:W.z57 v A.card)
  (hP:2*A.card < (W.z5 v).card) (hice:(W.liveIce v).Nonempty)
  (hf:¬ z41 A.toList (z17 U) (z36 w α) (z12 A.card .r2)) :
  W.Clean v∧∀ c∈W.z0,W.deficits c=[]:=by
 classical
 obtain ⟨e,he⟩:=hice
 obtain ⟨hel,hei⟩:=Finset.mem_filter.mp he
 have hd:(4/27:ℝ)≤ W.z18 v:=hei.1.trans (W.z264 v hel (not_le.mpr hei.2))
 have hbound:=h.z928 W v w α i A U hi hα ho hn hv hP hf
 have hclean:W.Clean v:=by
  intro c hc
  by_contra hh
  have hl:=h.z1143 W v hW hbound ⟨c,hc,lt_of_not_ge hh⟩
  linarith
 refine ⟨hclean,?_⟩
 intro c hc
 apply (z180 (hW.2 c hc).1).mp
 rw [(hW.2 c hc).2,(z71 _).mpr (hclean c hc)]
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [LinearOrder Id] in
theorem z230.output (F Q:z1 Id C) (v:Id→ ℝ) {H R:ℝ}
  (h:F.z230 Q v H ((1/27:ℝ)-F.z18 v) R)
  (he:F.z18 v < (1/27:ℝ)) (hm:∀ c∈Q.z0,2≤ Q.z2 v c) :
  Q.WLC v∧∀ c∈Q.z0,Q.z3 v c < 1→
   z26 (Q.z3 v c) < (Q.deficits c).length / (27:ℝ):=by
 have hd0:=F.z175 v
 have hw:Q.z18 v= F.z18 v:=by simp only [z18,h.live]
 have hε:0 < (1/27:ℝ)-F.z18 v:=by linarith
 have hv:∀ c∈Q.z0,Q.z3 v c < 1→
   1-(Q.deficits c).length*((1/27:ℝ)-F.z18 v) < Q.z3 v c:=
  fun c hc hd => Q.z523 v c hc h.wellFormed.2 _ hd (fun e he => (h.entries c hc e he).1)
 constructor
 ·intro c hc
  rw [hw]
  by_cases hd:Q.z3 v c < 1
  ·have hlen:(Q.deficits c).length≤2:=by have hp:=hm c hc; have hh:=h.capacity c hc hd; omega
   have hlr:((Q.deficits c).length:ℝ)≤2:=by exact_mod_cast hlen
   have hb:=hv c hc hd
   nlinarith
  ·linarith
 ·intro c hc hd
  have hb:=hv c hc hd
  rw [z26,max_eq_right (by linarith:0≤1-Q.z3 v c)]
  have hlr:(0:ℝ)≤(Q.deficits c).length:=Nat.cast_nonneg _
  nlinarith
theorem z1408 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hIA:W.z57 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hdef:W.z176 v) (hP:2*A.card < (W.z5 v).card)
  (hpair:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card))
  (hR2:¬ z41 A.toList (z17 U) (z36 w α) (z12 A.card .r2)) :
  ∃ ρ:Id,W.z355 v ρ∧∃ (Q:z1 Id C) (n:ℕ),
   z257 v (W.z76 v) Q n∧
   (W.z76 v).z230 Q v (2/9+W.z18 v)
    ((1/27:ℝ)-W.z18 v) (v ρ-(2/9+W.z18 v))∧
   Q.WLC v∧(∀ c∈Q.z0,2≤ Q.z2 v c)∧
   W.z18 v < (1/27:ℝ)∧
   (∀ c∈Q.z0,Q.z3 v c < 1→
    z26 (Q.z3 v c) < (Q.deficits c).length / (27:ℝ))∧
   Q.z7 v w i U∧n=(W.z76 v).shortage v:=by
 classical
 let F:=W.z76 v
 let H:=(2/9:ℝ)+W.z18 v
 let ε:=(1/27:ℝ)-W.z18 v
 obtain ⟨ρ,hρ,hentryR⟩:=hIA.minimum hdef
 let R:=v ρ-H
 have hentryε:=hIA.z928 W v w α i A U hi hα ho hn hv hP hR2
 have hΔ:=hIA.z1143 W v hW hentryε hdef
 have hd0:=W.z175 v
 have heps:0 < ε:=by dsimp [ε]; linarith
 have hRpos:0 < R:=by
  obtain ⟨c,hcc,hd⟩:=hdef
  obtain ⟨e,he⟩:=List.exists_mem_of_ne_nil (W.deficits c) (W.z296 v hW hcc hd)
  exact ((hW.2 c hcc).1 e he).trans (hentryR c hcc e he)
 obtain ⟨hF,hrep,hvalue,hlists,hpebs,_,_⟩:=W.z522 v hW (hIA.z33 W v)
 have hloc:∀ c∈F.z0,F.z222 v H c:=by
  intro c hcc
  constructor
  ·intro hd
   change (F.deficits c).length*H < F.fluid c
   rw [W.z813 v c]
   exact hIA.reservoir c hcc (hvalue c ▸ hd)
  ·intro hd
   change (F.pebbles v c).card+(F.deficits c).length≤4
   rw [hpebs c]
   exact hIA.capacity c hcc (hvalue c ▸ hd)
 have hmax:=W.z503 v w α i A U hi hα hv hP hpair
 obtain ⟨Q,n,ht,hstate,hminQ,hsteps⟩:=F.z1370 v H ε R hF hrep
  (by dsimp [H]; linarith) heps hRpos (by dsimp [H,ε]; norm_num)
  (by dsimp [ε]; linarith)
  (fun e he => by have hh:=hρ.2 e he; dsimp [H,R] at*; linarith)
  (by change 2*W.z0.card≤_; rw [hc]; exact hP.le)
  (fun e he => (W.z110 v he).trans_lt hmax)
  (fun c hcc e he => ⟨hentryε c hcc e he,hentryR c hcc e he⟩) hloc
 have hout:=hstate.output F Q v hΔ hminQ
 have hidx:Q.z7 v w i U:=by
  intro j
  simpa only [hstate.live] using! hv j
 exact ⟨ρ,hρ,Q,n,ht,hstate,hout.1,hminQ,hΔ,hout.2,hidx,hsteps⟩
theorem z230.z1647 (F Q:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {R:ℝ}
  (h:F.z230 Q v (2/9+F.z18 v) ((1/27:ℝ)-F.z18 v) R)
  (hrep:F.z25 v)
  (hloc:∀ c∈F.z0,F.z222 v (2/9+F.z18 v) c)
  (hmin:∀ c∈Q.z0,2≤ Q.z2 v c)
  (hΔ:F.z18 v < (1/27:ℝ)) (hP:2*k < (F.z5 v).card)
  (hmax:z10 F.live.toList v 0 < (5/9:ℝ)):Q.z45 v k:=by
 classical
 have hd0:=F.z175 v
 have hwater:Q.z18 v= F.z18 v:=by simp only [z18,h.live]
 have hvalue:∀ c∈Q.z0,Q.z3 v c < 1→
   (8/9:ℝ)≤ Q.z3 v c:=by
  intro c hc hd
  have hb:=Q.z523 v c hc h.wellFormed.2 ((1/27:ℝ)-F.z18 v)
   hd (fun e he => (h.entries c hc e he).1)
  have hl:(Q.deficits c).length≤2:=by have hp:=hmin c hc; have hh:=h.capacity c hc hd; omega
  have hlr:((Q.deficits c).length:ℝ)≤2:=by exact_mod_cast hl
  have hn:(0:ℝ)≤(Q.deficits c).length:=Nat.cast_nonneg _
  nlinarith
 refine ⟨h.representation,?_,⟨hmin,h.capacity,?_,?_⟩,?_,?_,?_⟩
 ·simpa only [z5,h.live] using! hP
 ·intro c hc e he
  have hh:=(h.entries c hc e he).1
  linarith
 ·intro c hc hp
  by_cases hd:Q.z3 v c < 1
  ·have hl:(Q.deficits c).length≤1:=by have hh:=h.capacity c hc hd; omega
   have hlr:((Q.deficits c).length:ℝ)≤1:=by exact_mod_cast hl
   have hb:=(h.output F Q v hΔ hmin).2 c hc hd
   linarith
  ·rw [(z71 _).mpr (le_of_not_gt hd)]
   norm_num
 ·exact hwater ▸ hΔ
 ·intro c hc hd
  have hcF:c∈F.z0:=h.z0 ▸ hc
  have hn:0 < (Q.deficits c).length:=List.length_pos_iff.mpr
   (Q.z296 v h.wellFormed hc hd)
  have hnr:(1:ℝ)≤(Q.deficits c).length:=by exact_mod_cast hn
  by_cases hpF:2≤ F.z2 v c
  ·have hr:=(h.donor_local c hcF hpF).reservoir hd
   apply Q.z1358 v c h.wellFormed.1 hc (hmin c hc) _ (hvalue c hc hd)
   nlinarith
  ·have hpF':F.z2 v c < 2:=by omega
   have hpc:Q.z2 v c=2:=by have ht:=h.target_count c hcF hpF'; have hh:=hmin c hc; omega
   have hFV:=h.target_value c hcF hpF'
   have hFd:F.z3 v c < 1:=hFV.trans_lt hd
   rcases Nat.eq_zero_or_pos (F.z2 v c) with hz | ho
   ·have hs:F.solids c=∅:=Finset.card_eq_zero.mp (by
     simpa only [z2,F.z65 v hrep] using! hz)
    apply Q.z1359 v c
     (by simpa only [z2,Q.z65 v h.representation] using! hpc)
     _ (hvalue c hc hd)
    intro e he
    refine ⟨(h.representation e ((Q.z8 c e).mp he).1).mp
     ⟨c,((Q.z8 c e).mp he).2⟩,?_⟩
    exact (h.target_incoming c hcF hpF' hd e he (by simp [hs])).le
   ·have hpF1:F.z2 v c=1:=by omega
    have hcapacity:=h.target_capacity c hcF hpF' hd
    have hlen:2≤(F.deficits c).length:=by omega
    have hlr:(2:ℝ)≤(F.deficits c).length:=by exact_mod_cast hlen
    have hres:=(hloc c hcF).reservoir hFd
    exact z1361 F Q v c h.wellFormed.1 hc hrep h.representation
     hpF1 hpc (h.target_solids c hcF hpF') (by nlinarith) hFV
     (h.target_incoming c hcF hpF' hd) (hvalue c hc hd)
 ·simpa only [h.live] using! hmax
theorem z980 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hIA:W.z57 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hdef:W.z176 v) (hP:2*A.card < (W.z5 v).card)
  (hpair:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card))
  (hR2:¬ z41 A.toList (z17 U) (z36 w α) (z12 A.card .r2)) :
  ∃ (Q:z1 Id C) (n:ℕ),z257 v (W.z76 v) Q n∧
   Q.z6 v∧Q.z45 v A.card∧Q.WLC v∧Q.z7 v w i U∧
   Q.live= W.live∧Q.z0= W.z0∧n=(W.z76 v).shortage v:=by
 obtain ⟨ρ,_,Q,n,ht,hs,hwlc,hmin,hΔ,_,hidx,hsteps⟩:=
  W.z1408 v w α i A U hi hα ho hn hW hIA hc hv hdef hP hpair hR2
 obtain ⟨_,hrep,hvalue,_,hpebs,_,_⟩:=W.z522 v hW (hIA.z33 W v)
 have hloc:∀ c∈(W.z76 v).z0,
   (W.z76 v).z222 v (2/9+(W.z76 v).z18 v) c:=by
  intro c hcc
  constructor
  ·intro hd
   rw [z813]
   exact hIA.reservoir c hcc (hvalue c ▸ hd)
  ·intro hd
   change ((W.z76 v).pebbles v c).card+(W.deficits c).length≤4
   rw [hpebs c]
   exact hIA.capacity c hcc (hvalue c ▸ hd)
 have hD:=hs.z1647 (W.z76 v) Q v hrep hloc hmin hΔ hP
  (W.z503 v w α i A U hi hα hv hP hpair)
 exact ⟨Q,n,ht,hs.wellFormed,hD,hwlc,hidx,hs.live,hs.z0,hsteps⟩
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
omit [LinearOrder Id] in
theorem z1405 (W:z1 Id C) (v:Id→ ℝ)
  (hclean:W.Clean v) (hw:W.z18 v < (2/9:ℝ)):W.WLC v:=by
 intro c hc
 have hh:=hclean c hc
 linarith
theorem z1641 (W:z1 Id C) (v:Id→ ℝ) (k:ℕ)
  (hW:W.z6 v) (hall:W.z49 W.live) (hclean:W.Clean v)
  (hP:2*k < (W.z5 v).card) (hmax:z10 W.live.toList v 0 < (5/9:ℝ))
  (hice:(W.liveIce v).Nonempty) :
  let Q:=W.z114 v
  Q.z6 v∧Q.z108 v k∧Q.z0= W.z0∧Q.live= W.live∧
   (∀ c,Q.z3 v c= W.z3 v c)∧Q.deficits= W.deficits∧
   (∀ c,Q.ice v c= W.ice v c):=by
 classical
 let Q:=W.z114 v
 have hQ:Q.z6 v:=W.z304 v _ hW (Finset.filter_subset _ _)
 have hkeep:∀ e∈W.live,(4/27:ℝ)≤ v e→ Q.location e= W.location e:=by
  intro e _ he
  have hn:¬ v e < (4/27:ℝ):=not_lt_of_ge he
  simp only [Q,z114,z92,Finset.mem_filter,hn,and_false,reduceIte]
 have hp:Q.z56 v:=by
  intro e he hpe
  obtain ⟨_,c,hc⟩:=hall e he
  exact ⟨c,(hkeep e he (by unfold IsPebble at hpe; linarith)).trans hc⟩
 have hi:Q.IceSolid v:=by
  intro e he hei
  obtain ⟨_,c,hc⟩:=hall e he
  exact ⟨c,(hkeep e he hei.1).trans hc⟩
 have hvalues:∀ c,Q.z3 v c= W.z3 v c:=W.z241 v _
 refine ⟨hQ,⟨hp,hi,W.z672 v,?_,hP,hmax,hice⟩,rfl,rfl,hvalues,rfl,
  W.z804 v⟩
 intro c hc
 rw [hvalues c]
 exact hclean c hc
theorem z57.z1640 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hv:W.z7 v w i U) (h:W.z57 v A.card)
  (hP:2*A.card < (W.z5 v).card) (hice:(W.liveIce v).Nonempty)
  (hpair:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card))
  (hR2:¬ z41 A.toList (z17 U) (z36 w α) (z12 A.card .r2)) :
  (W.z114 v).z6 v∧(W.z114 v).z108 v A.card∧
   (W.z114 v).z7 v w i U:=by
 have hc:=(h.z1079 W v w α i A U hi hα ho hn hW hv hP hice hR2).1
 have hm:=W.z503 v w α i A U hi hα hv hP hpair
 have hh:=W.z1641 v A.card hW h.all_solid hc hP hm hice
 exact ⟨hh.1,hh.2.1,hv⟩
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z170.z1368 {v:Id→ ℝ}
  {W Q:z1 Id C} {n:ℕ} (ht:z170 v W Q n)
  (hW:W.z6 v) (hr:W.z25 v) (hc:W.Clean v)
  (hm:∀ e∈W.live,v e < (2/3:ℝ)):z257 v W Q n:=by
 induction ht with
 | nil => exact .refl _
 | cons W Q n Z Y q hZ hY hZY hshort hthree hq hleast ht ih =>
  have hd:z96 (W.deficits Z)=0:=by
   rw [W.z233 v hW.2 hc hZ]
   simp [z96]
  have hM:=W.z855 v hW hr hc hm Z Y q hZ hY hZY hshort hq
  have hMr:=W.z668 v Z Y q hr hq
  have hMc:=W.z714 v hW.1 hc Z Y q hY hZY hthree hq hleast
  have hpay:=W.z885 v hr hc hm hZ hshort hq
  have hqv:=((W.z16 v Y q).mp hq).2
  apply z257.step Z Y q hZ hY hZY hshort hthree hq hleast
  ·rw [hd,sub_zero]
   exact lt_min (by change (2/9:ℝ)≤ v q at hqv; linarith) (by norm_num)
  ·simpa only [hd,sub_zero] using! hpay.2
  ·simpa only [hd,z1609] using! ih hM hMr hMc hm
theorem z1369 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hr:W.z25 v) (hc:W.Clean v)
  (hm:z10 W.live.toList v 0 < (5/9:ℝ))
  (hP:2*W.z0.card < (W.z5 v).card) :
  ∃ Q:z1 Id C,
   z257 v W Q (W.shortage v)∧Q.z6 v∧
   Q.z25 v∧Q.Clean v∧Q.WLC v∧
   Q.live= W.live∧Q.z0= W.z0∧Q.registry= W.registry∧
   Q.z18 v= W.z18 v∧
   (∀ c∈Q.z0,2≤ Q.z2 v c∧Q.deficits c=[]):=by
 have hm':∀ e∈W.live,v e < (2/3:ℝ):=by
  intro e he
  have hv:=(W.z110 v he).trans_lt hm
  linarith
 obtain ⟨Q,ht,hQ,hQr,hQc,hl,hct,hreg,_,hbal,_,_⟩:=
  W.z542 v hW hr hc hm' hP.le
 refine ⟨Q,ht.z1368 hW hr hc hm',hQ,hQr,hQc,?_,hl,hct,hreg,?_,hbal⟩
 ·intro c hcc
  have hval:=hQc c hcc
  have hwater:=Q.z321 v
  linarith
 ·exact Q.z320 W v hl
theorem z976 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hp:W.z56 v) (hc:W.Clean v)
  (hm:z10 W.live.toList v 0 < (5/9:ℝ))
  (hP:2*W.z0.card < (W.z5 v).card) :
  let S:=W.live.filter (fun e => ¬ IsPebble v e)
  let F:=W.z92 v S
  ∃ Q:z1 Id C,
   z257 v F Q (F.shortage v)∧Q.z6 v∧
   Q.z25 v∧Q.Clean v∧Q.WLC v∧
   Q.live= W.live∧Q.z0= W.z0∧Q.registry= W.registry ∪ S∧
   Q.z18 v= W.z18 v∧
   (∀ c∈Q.z0,2≤ Q.z2 v c∧Q.deficits c=[]):=by
 classical
 let S:=W.live.filter (fun e => ¬ IsPebble v e)
 let F:=W.z92 v S
 have hF:=W.z304 v S hW (Finset.filter_subset _ _)
 have hr:F.z25 v:=W.z516 v hp
 have hfc:F.Clean v:=by
  intro c hcc
  rw [z241]
  exact hc c hcc
 obtain ⟨Q,ht,hQ,hQr,hQc,hQw,hl,hct,hreg,hw,hbal⟩:=F.z1369 v hF hr hfc hm hP
 exact ⟨Q,ht,hQ,hQr,hQc,hQw,hl,hct,
  hreg.trans (W.z348 v S (Finset.filter_subset _ _)),hw,hbal⟩
theorem z977 (W:z1 Id C) (v:Id→ ℝ)
  (hW:W.z6 v) (hp:W.z56 v) (hc:W.Clean v)
  (hP:(W.z5 v).card≤2*W.z0.card) :
  let S:=W.live.filter (fun e => ¬ IsPebble v e)
  let F:=W.z92 v S
  let donors:=F.z0.filter (fun c => 0 < F.z2 v c)
  z291 v donors F F 0∧F.z6 v∧F.z25 v∧
   F.Clean v∧F.WLC v∧F.live= W.live∧F.z0= W.z0∧
   F.registry= W.registry ∪ S∧
   (F.z5 v).card≤2*F.z0.card∧
   (∀ c∈F.z0,F.deficits c=[])∧
   (∀ c,F.z3 v c= W.z3 v c):=by
 classical
 let S:=W.live.filter (fun e => ¬ IsPebble v e)
 let F:=W.z92 v S
 have hF:=W.z304 v S hW (Finset.filter_subset _ _)
 have hfc:F.Clean v:=by
  intro c hcc
  rw [z241]
  exact hc c hcc
 refine ⟨.refl _,hF,W.z516 v hp,hfc,?_,rfl,rfl,
  W.z348 v S (Finset.filter_subset _ _),hP,?_,W.z241 v S⟩
 ·intro c hcc
  have hv:=hfc c hcc
  have hw:=F.z321 v
  linarith
 ·intro c hcc
  exact F.z233 v hF.2 hfc hcc
end z1
namespace z1
variable {Id C:Type*} [DecidableEq Id] [DecidableEq C]
noncomputable def z165 (W:z1 Id C) (v:Id→ ℝ):Finset C:=
 W.z0.filter (fun c => 0 < W.z2 v c)
noncomputable def z248 (W:z1 Id C) (v:Id→ ℝ) (D:Finset C):Finset C:=
 W.z0.filter (fun c => c∉D∧W.z2 v c=0)
noncomputable def z566 (W:z1 Id C) (v:Id→ ℝ) (D:Finset C):ℕ:=
 ∑ c∈D,(W.z2 v c-1)
theorem z1000 (W:z1 Id C) (v:Id→ ℝ) (D:Finset C)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hD:D⊆W.z0) (hd:∀ c∈D,1≤ W.z2 v c)
  (ho:∀ c∈W.z0,c∉D→ W.z2 v c≤1) :
  W.z566 v D+W.z0.card=
   (W.z5 v).card+(W.z248 v D).card:=by
 classical
 have hh:∀ c∈W.z0,
   (if c∈D then W.z2 v c-1 else 0)+1=
   W.z2 v c+(if c∉D∧W.z2 v c=0 then 1 else 0):=by
  intro c hc
  by_cases hm:c∈D
  ·have hp:=hd c hm
   simp only [hm,not_true_eq_false,false_and,if_false,if_true,add_zero]
   omega
  ·have hp:=ho c hc hm
   by_cases hz:W.z2 v c=0
   ·simp [hm,hz]
   ·have hh:W.z2 v c=1:=by omega
    simp [hm,hh]
 have hs:=Finset.sum_congr rfl hh
 have hsD:(∑ c∈W.z0,if c∈D then W.z2 v c-1 else 0)= W.z566 v D:=by
  rw [← Finset.sum_filter]
  rw [z566,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hD]
 have hsZ:(∑ c∈W.z0,if c∉D∧W.z2 v c=0 then 1 else 0)=
   (W.z248 v D).card:=by
  rw [← Finset.sum_filter]
  simp [z248]
 simpa only [Finset.sum_add_distrib,hsD,hsZ,Finset.sum_const,smul_eq_mul,mul_one,
  W.z353 v hW hrep] using! hs
theorem z1451 (W:z1 Id C) (v:Id→ ℝ) (D:Finset C)
  (hW:W.z28 v) (hrep:W.z25 v)
  (hD:D⊆W.z0) (hd:∀ c∈D,1≤ W.z2 v c)
  (ho:∀ c∈W.z0,c∉D→ W.z2 v c≤1)
  (hP:W.z0.card≤(W.z5 v).card)
  (Z:C) (hZ:Z∈W.z0) (hz:W.z2 v Z=0) :
  ∃ Y∈D,Y∈W.z0∧Y≠Z∧2≤ W.z2 v Y:=by
 classical
 have hnD:Z∉D:=by intro hh; have hh':=hd Z hh; omega
 have hZzero:Z∈W.z248 v D:=Finset.mem_filter.mpr ⟨hZ,hnD,hz⟩
 have hpos:0 < (W.z248 v D).card:=Finset.card_pos.mpr ⟨Z,hZzero⟩
 have heq:=W.z1000 v D hW hrep hD hd ho
 have hex:0 < W.z566 v D:=by omega
 change 0 < ∑ c∈D,(W.z2 v c-1) at hex
 obtain ⟨Y,hYD,hYY⟩:=(Finset.sum_pos_iff_of_nonneg (s:=D) (fun c hc => Nat.zero_le (W.z2 v c-1))).mp hex
 refine ⟨Y,hYD,hD hYD,?_,?_⟩
 ·intro hh; subst Y; omega
 ·omega
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
omit [LinearOrder Id] in
theorem z1001 (W:z1 Id C) (v:Id→ ℝ)
  (c:C) (Δ ρ:ℝ) (hΔ:0≤Δ) (hΔlt:Δ < (2/9:ℝ))
  (hW:W.z6 v) (hrep:W.z25 v) (hc:c∈W.z0)
  (hp:1≤ W.z2 v c) (hl:W.z222 v (2/9+Δ) c)
  (hρ:∀ e∈W.pebbles v c,ρ≤ v e)
  (he:∀ e∈W.deficits c,e < ρ-(2/9+Δ))
  (ha:∀ e∈W.deficits c,e < 1/6-Δ) :
  (7/9:ℝ)+Δ < W.z3 v c:=by
 by_cases hd:W.z3 v c < 1
 ·have hres:=hl.reservoir hd
  have hcap:=hl.capacity hd
  have hb:=W.z683 v hrep c ρ hρ
  have hr:=W.z523 v c hc hW.2 (ρ-(2/9+Δ)) hd he
  have hab:=W.z523 v c hc hW.2 (1/6-Δ) hd ha
  have hn:0 < (W.deficits c).length:=by
   by_contra hh
   have hn:W.deficits c=[]:=List.length_eq_zero_iff.mp (by omega)
   have hs:=(hW.2 c hc).2
   rw [hn,List.sum_nil,z26,max_eq_right (by linarith:0≤1-W.z3 v c)] at hs
   linarith
  have hp3:W.z2 v c≤3:=by omega
  interval_cases hpc:W.z2 v c
  all_goals simp only [Nat.cast_one,Nat.cast_ofNat] at hb
  all_goals have hn3:(W.deficits c).length≤3:=by omega
  all_goals interval_cases hnc:(W.deficits c).length
  all_goals simp only [Nat.cast_one,Nat.cast_ofNat] at hres hr hab
  all_goals linarith
 ·linarith
omit [LinearOrder Id] in
theorem z1613 (l:List ℝ) (b:ℝ) (hb:0 < b)
  (hne:l≠[]) (hc:l.length≤4)
  (he:∀ e∈l,e < b):l.sum-z96 l < 3*b:=by
 rcases z376 l with ⟨hn,_⟩ | ⟨hm,hmax⟩
 ·exact False.elim (hne hn)
 ·classical
  have hs:(l.erase (z96 l)).sum= l.sum-z96 l:=by
   have hh:=(List.perm_cons_erase hm).sum_eq
   simp only [List.sum_cons] at hh
   linarith
  have hlen:(l.erase (z96 l)).length+1= l.length:=List.length_erase_add_one hm
  by_cases hn:l.erase (z96 l)=[]
  ·rw [← hs,hn,List.sum_nil]
   linarith
  ·have hh:=z1072 (l.erase (z96 l)) b hn
    (fun e he' => he e (List.mem_of_mem_erase he'))
   have hcr:((l.erase (z96 l)).length:ℝ)≤3:=by exact_mod_cast (show (l.erase (z96 l)).length≤3 by omega)
   rw [hs] at hh
   nlinarith
theorem z1452 (W:z1 Id C) (v:Id→ ℝ)
  (Z Y:C) (q:Id) (Δ ρ:ℝ) (hΔ:0≤Δ) (hΔlt:Δ < (2/9:ℝ))
  (hW:W.z6 v) (hrep:W.z25 v)
  (hZ:Z∈W.z0) (hZY:Z≠Y) (hq:q∈W.pebbles v Y)
  (hp:W.z2 v Z=0) (hviol:W.z3 v Z≤7/9+Δ)
  (hl:W.z222 v (2/9+Δ) Z) (hρ:ρ≤ v q)
  (he:∀ e∈W.deficits Z,e < ρ-(2/9+Δ))
  (ha:∀ e∈W.deficits Z,e < 1/6-Δ) :
  let δ:=z96 (W.deficits Z)
  (2/9:ℝ)+Δ < min (v q) (1/2)-δ∧
  min (v q) (1/2)-δ < W.fluid Z∧
  (7/9:ℝ)+Δ < (W.z103 v Z Y q (1/2) δ).z3 v Z:=by
 classical
 dsimp only
 have hd:W.z3 v Z < 1:=by linarith
 have hr:=hW.2 Z hZ
 have hs:(W.deficits Z).sum=1-W.z3 v Z:=by
  rw [hr.2,z26,max_eq_right (by linarith:0≤1-W.z3 v Z)]
 have hn:W.deficits Z≠[]:=by intro hh; rw [hh,List.sum_nil] at hs; linarith
 obtain ⟨hm,hmax⟩:z96 (W.deficits Z)∈W.deficits Z∧
   ∀ d∈W.deficits Z,d≤ z96 (W.deficits Z):=by
  exact (z376 (W.deficits Z)).resolve_left (fun hh => hn hh.1)
 have hδa:=ha _ hm
 have hδr:=he _ hm
 have hδ0:=hr.1 _ hm
 have hpos:0 < 1/6-Δ:=lt_trans hδ0 hδa
 have hpay:(2/9:ℝ)+Δ < min (v q) (1/2)-z96 (W.deficits Z):=by
  rw [← min_sub_sub_right]
  apply lt_min
  ·linarith
  ·linarith
 have hcap:(W.deficits Z).length≤4:=by have hh:=hl.capacity hd; omega
 have hempty:W.solids Z=∅:=Finset.card_eq_zero.mp (by
  simpa only [z2,W.z65 v hrep] using! hp)
 have hf:W.z3 v Z= W.fluid Z:=by simp [z3,hempty]
 have hfund:=z1613 (W.deficits Z) (1/6-Δ) hpos hn hcap ha
 have hmin:=min_le_right (v q) (1/2:ℝ)
 have hsum:=z814 (W.deficits Z) (z96 (W.deficits Z)) hmax
 have hres:=hl.reservoir hd
 have hnew:=(W.z388 v Z Y q (1/2) (z96 (W.deficits Z)) hZY
  ((W.z16 v Y q).mp hq).1).1
 have hminq:=min_le_left (v q) (1/2:ℝ)
 refine ⟨hpay,?_,?_⟩
 ·rw [hs] at hfund
  linarith
 ·have hnpos:0 < (W.deficits Z).length:=List.length_pos_iff.mpr hn
  have hsmall:=W.z523 v Z hZ hW.2 (1/6-Δ) hd ha
  interval_cases hnc:(W.deficits Z).length
  all_goals simp only [Nat.cast_one,Nat.cast_ofNat] at hres hsum hsmall
  all_goals rw [hs] at hsum
  all_goals linarith
structure z290 (F W:z1 Id C) (v:Id→ ℝ) (ρ:ℝ):Prop where
 wellFormed:W.z6 v
 representation:W.z25 v
 live:W.live= F.live
 z0:W.z0= F.z0
 entries:∀ c∈W.z0,∀ e∈W.deficits c,
  e < ρ-(2/9+F.z18 v)∧e < (1/6:ℝ)-F.z18 v
 donor_count:∀ c∈F.z165 v,1≤ W.z2 v c
 donor_local:∀ c∈F.z165 v,W.z222 v (2/9+F.z18 v) c
 donor_wlc:∀ c∈F.z165 v,(7/9:ℝ)+F.z18 v < W.z3 v c
 other_count:∀ c∈F.z0,c∉F.z165 v→ W.z2 v c≤1
 zero_unchanged:∀ c∈F.z0,W.z2 v c=0→
  W.solids c= F.solids c∧W.fluid c= F.fluid c∧W.deficits c= F.deficits c
 other_wlc:∀ c∈F.z0,c∉F.z165 v→ 0 < W.z2 v c→
  (7/9:ℝ)+F.z18 v < W.z3 v c
omit [LinearOrder Id] in
theorem z290.violator (F W:z1 Id C) (v:Id→ ℝ) {ρ:ℝ}
  (h:F.z290 W v ρ) (Z:C) (hZ:Z∈W.z0)
  (hb:W.z3 v Z≤(7/9:ℝ)+F.z18 v)
  (hloc:∀ c∈F.z0,F.z222 v (2/9+F.z18 v) c) :
  Z∉F.z165 v∧W.z2 v Z=0∧
   W.z222 v (2/9+F.z18 v) Z:=by
 have hc:Z∈F.z0:=h.z0 ▸ hZ
 have hn:Z∉F.z165 v:=fun hm => not_lt_of_ge hb (h.donor_wlc Z hm)
 have hz:W.z2 v Z=0:=by
  by_contra hh
  exact not_lt_of_ge hb (h.other_wlc Z hc hn (Nat.pos_of_ne_zero hh))
 obtain ⟨hs,hf,hd⟩:=h.zero_unchanged Z hc hz
 have hv:W.z3 v Z= F.z3 v Z:=by simp only [z3,hs,hf]
 have hp:W.z2 v Z= F.z2 v Z:=by simp only [z2,pebbles,hs]
 refine ⟨hn,hz,⟨?_,?_⟩⟩
 ·intro hdef; rw [hd,hf]; exact (hloc Z hc).reservoir (hv ▸ hdef)
 ·intro hdef; rw [hp,hd]; exact (hloc Z hc).capacity (hv ▸ hdef)
omit [LinearOrder Id] in
theorem z290.initial (F:z1 Id C) (v:Id→ ℝ) (ρ:ℝ)
  (hF:F.z6 v) (hrep:F.z25 v)
  (hΔ:F.z18 v < (2/9:ℝ))
  (hmin:∀ e∈F.z5 v,ρ≤ v e)
  (he:∀ c∈F.z0,∀ e∈F.deficits c,
   e < ρ-(2/9+F.z18 v)∧e < (1/6:ℝ)-F.z18 v)
  (hl:∀ c∈F.z0,F.z222 v (2/9+F.z18 v) c) :
  F.z290 F v ρ:=by
 refine ⟨hF,hrep,rfl,rfl,he,?_,?_,?_,?_,?_,?_⟩
 ·intro c hc; have hp:=(Finset.mem_filter.mp hc).2; omega
 ·intro c hc; exact hl c (Finset.mem_filter.mp hc).1
 ·intro c hc
  obtain ⟨hc,hp⟩:=Finset.mem_filter.mp hc
  exact F.z1001 v c (F.z18 v) ρ (F.z175 v) hΔ hF hrep hc
   (by omega) (hl c hc) (fun e he => hmin e (Finset.mem_filter.mpr
    ⟨((F.z8 c e).mp ((F.z16 v c e).mp he).1).1,((F.z16 v c e).mp he).2⟩))
   (fun e hee => (he c hc e hee).1) (fun e hee => (he c hc e hee).2)
 ·intro c hc hn
  have hp:F.z2 v c=0:=by
   by_contra hh
   exact hn (Finset.mem_filter.mpr ⟨hc,Nat.pos_of_ne_zero hh⟩)
  omega
 ·exact fun _ _ _ => ⟨rfl,rfl,rfl⟩
 ·intro c hc hn hp
  exact False.elim (hn (Finset.mem_filter.mpr ⟨hc,hp⟩))
theorem z290.step (F W:z1 Id C) (v:Id→ ℝ) {ρ:ℝ}
  (h:F.z290 W v ρ) (hΔ:F.z18 v < (2/9:ℝ))
  (hR:0 < ρ-(2/9+F.z18 v)) (hB:0 < (1/6:ℝ)-F.z18 v)
  (hmin:∀ e∈F.z5 v,ρ≤ v e)
  (hloc:∀ c∈F.z0,F.z222 v (2/9+F.z18 v) c)
  (Z Y:C) (q:Id) (hZ:Z∈W.z0) (hYD:Y∈F.z165 v)
  (hZY:Z≠Y) (hdonor:2≤ W.z2 v Y)
  (hb:W.z3 v Z≤(7/9:ℝ)+F.z18 v)
  (hq:q∈W.pebbles v Y) (hleast:∀ e∈W.pebbles v Y,v q≤ v e) :
  let δ:=z96 (W.deficits Z)
  let Q:=W.z103 v Z Y q (1/2) δ
  δ∈W.deficits Z∧0 < min (v q) (1/2:ℝ)-δ∧
   min (v q) (1/2:ℝ)-δ≤ W.fluid Z∧F.z290 Q v ρ∧
   Q.z248 v (F.z165 v)=(W.z248 v (F.z165 v)).erase Z:=by
 classical
 let δ:=z96 (W.deficits Z)
 let Q:=W.z103 v Z Y q (1/2) δ
 have hWF:=h.wellFormed
 have hYF:Y∈F.z0:=(Finset.mem_filter.mp hYD).1
 have hY:Y∈W.z0:=h.z0 ▸ hYF
 have hZF:Z∈F.z0:=h.z0 ▸ hZ
 obtain ⟨hZn,hzero,hZlocal⟩:=h.violator F W v Z hZ hb hloc
 have hs:=(W.z16 v Y q).mp hq
 have hqmin:ρ≤ v q:=hmin q (Finset.mem_filter.mpr
  ⟨h.live ▸ ((W.z8 Y q).mp hs.1).1,hs.2⟩)
 have hd0:0≤δ:=z682 _ (hWF.2 Z hZ).1
 have hdR:δ < ρ-(2/9+F.z18 v):=z681 _ _ hR (fun e he => (h.entries Z hZ e he).1)
 have hdB:δ < (1/6:ℝ)-F.z18 v:=z681 _ _ hB (fun e he => (h.entries Z hZ e he).2)
 have hentry:δ∈W.deficits Z:=by
  rcases z376 (W.deficits Z) with ⟨hl,_⟩ | ⟨he,_⟩
  ·have hs:=(hWF.2 Z hZ).2
   have hcV:W.z3 v Z < 1:=by linarith
   rw [hl,List.sum_nil,z26,max_eq_right (by linarith:0≤1-W.z3 v Z)] at hs
   linarith
  ·exact he
 obtain ⟨hpayH,hfund,htarget⟩:=W.z1452 v Z Y q (F.z18 v) ρ
  (F.z175 v) hΔ hWF h.representation hZ hZY hq hzero hb hZlocal hqmin
  (fun e he => (h.entries Z hZ e he).1) (fun e he => (h.entries Z hZ e he).2)
 have hpay:0 < min (v q) (1/2:ℝ)-δ:=by
  have hh:=F.z175 v
  linarith
 have hQ:=W.z702 v Z Y q (1/2) δ hWF hZ hY hZY hs.1 hpay.le hfund.le
 have hrep:=W.z802 v Z Y q (1/2) δ h.representation hq
 have hp:=W.z573 v Z Y q (1/2) δ hZY hq
 have hpcZ:Q.z2 v Z=1:=by simpa only [hzero,zero_add] using! hp.1
 have hpcY:1≤ Q.z2 v Y:=by
  have he:=hp.2.1
  change Q.z2 v Y+1=_ at he
  omega
 obtain ⟨hdl,_,hde,_⟩:=W.z1071 v Z Y q (1/2) δ (2/9+F.z18 v)
  hWF h.representation (h.donor_local Y hYD) hY hZY hq hleast (Or.inr ⟨rfl,hdonor⟩) hd0
  (by linarith [F.z175 v]) hpayH
 have htl:=W.z812 v Z Y q (1/2) hWF.2 hZ hZY hs.1
 have hother:∀ c∈W.z0,c≠Z→ c≠Y→
   Q.solids c= W.solids c∧Q.fluid c= W.fluid c∧Q.deficits c= W.deficits c:=
  fun c hc hz hy => W.z1140 v Z Y q (1/2) δ hZY hs.1 hWF.2 c hc hz hy
 have hpcO:∀ c,c≠Z→ c≠Y→ Q.z2 v c= W.z2 v c:=hp.2.2
 have hvalO:∀ c,c≠Z→ c≠Y→ Q.z3 v c= W.z3 v c:=
  (W.z388 v Z Y q (1/2) δ hZY hs.1).2.2
 have heAll:∀ c∈Q.z0,∀ e∈Q.deficits c,
   e < ρ-(2/9+F.z18 v)∧e < (1/6:ℝ)-F.z18 v:=by
  intro c hc e he
  by_cases hz:c= Z
  ·subst c
   exact ⟨htl.2.2 _ (fun e he => (h.entries Z hZ e he).1) e he,
    htl.2.2 _ (fun e he => (h.entries Z hZ e he).2) e he⟩
  ·by_cases hy:c= Y
   ·subst c
    exact ⟨hde _ (fun e he => (h.entries Y hY e he).1) hdR e he,
     hde _ (fun e he => (h.entries Y hY e he).2) hdB e he⟩
   ·exact h.entries c hc e ((hother c hc hz hy).2.2 ▸ he)
 have hdonorWLC:(7/9:ℝ)+F.z18 v < Q.z3 v Y:=
  Q.z1001 v Y (F.z18 v) ρ (F.z175 v) hΔ hQ hrep hY hpcY hdl
   (fun e he => hmin e (Finset.mem_filter.mpr
    ⟨h.live ▸ ((Q.z8 Y e).mp ((Q.z16 v Y e).mp he).1).1,
     ((Q.z16 v Y e).mp he).2⟩))
   (fun e he => (heAll Y hY e he).1) (fun e he => (heAll Y hY e he).2)
 refine ⟨hentry,hpay,hfund.le,⟨hQ,hrep,h.live,h.z0,heAll,?_,?_,?_,?_,?_,?_⟩,?_⟩
 ·intro c hc
  have hz:c≠Z:=by intro he; subst c; exact hZn hc
  by_cases hy:c= Y
  ·subst c; exact hpcY
  ·rw [hpcO c hz hy]; exact h.donor_count c hc
 ·intro c hc
  have hz:c≠Z:=by intro he; subst c; exact hZn hc
  by_cases hy:c= Y
  ·subst c; exact hdl
  ·have hcW:c∈W.z0:=h.z0 ▸ (Finset.mem_filter.mp hc).1
   obtain ⟨_,hf,hl⟩:=hother c hcW hz hy
   constructor
   ·intro hd; rw [hf,hl]; exact (h.donor_local c hc).reservoir (hvalO c hz hy ▸ hd)
   ·intro hd; rw [hpcO c hz hy,hl]; exact (h.donor_local c hc).capacity (hvalO c hz hy ▸ hd)
 ·intro c hc
  have hz:c≠Z:=by intro he; subst c; exact hZn hc
  by_cases hy:c= Y
  ·subst c; exact hdonorWLC
  ·rw [hvalO c hz hy]; exact h.donor_wlc c hc
 ·intro c hc hn
  have hy:c≠Y:=by intro he; subst c; exact hn hYD
  by_cases hz:c= Z
  ·subst c; exact hpcZ.le
  ·rw [hpcO c hz hy]; exact h.other_count c hc hn
 ·intro c hc hz
  have hcZ:c≠Z:=by intro he; subst c; change Q.z2 v Z=0 at hz; omega
  have hcY:c≠Y:=by intro he; subst c; change Q.z2 v Y=0 at hz; omega
  have hzOld:W.z2 v c=0:=hpcO c hcZ hcY ▸ hz
  obtain ⟨hs,hf,hl⟩:=hother c (h.z0 ▸ hc) hcZ hcY
  obtain ⟨hs0,hf0,hl0⟩:=h.zero_unchanged c hc hzOld
  exact ⟨hs.trans hs0,hf.trans hf0,hl.trans hl0⟩
 ·intro c hc hn hp
  have hy:c≠Y:=by intro he; subst c; exact hn hYD
  by_cases hz:c= Z
  ·subst c; exact htarget
  ·rw [hvalO c hz hy]
   exact h.other_wlc c hc hn (hpcO c hz hy ▸ hp)
 ·ext c
  simp only [z248,Finset.mem_filter,Finset.mem_erase]
  have hcEq:Q.z0= W.z0:=rfl
  rw [hcEq]
  by_cases hz:c= Z
  ·subst c
   rw [hpcZ]
   simp
  ·by_cases hy:c= Y
   ·subst c; simp [hYD]
   ·rw [hpcO c hz hy]
    simp [hz]
theorem z290.z846 (F W:z1 Id C) (v:Id→ ℝ) {ρ:ℝ}
  (h:F.z290 W v ρ) (hΔ:F.z18 v < (2/9:ℝ))
  (hR:0 < ρ-(2/9+F.z18 v)) (hB:0 < (1/6:ℝ)-F.z18 v)
  (hmin:∀ e∈F.z5 v,ρ≤ v e)
  (hloc:∀ c∈F.z0,F.z222 v (2/9+F.z18 v) c)
  (hP:F.z0.card≤(F.z5 v).card) :
  ∃ (Q:z1 Id C) (n:ℕ),
   z291 v (F.z165 v) W Q n∧F.z290 Q v ρ∧
   Q.WLC v∧n≤(W.z248 v (F.z165 v)).card:=by
 classical
 generalize hm:(W.z248 v (F.z165 v)).card= m
 induction m using Nat.strong_induction_on generalizing W with
 | h m ih =>
  by_cases hwlc:W.WLC v
  ·exact ⟨W,0,.refl W,h,hwlc,Nat.zero_le _⟩
  ·have hbad:∃ Z∈W.z0,W.z3 v Z≤(7/9:ℝ)+W.z18 v:=by
    simpa only [WLC,not_forall,not_lt,exists_prop] using! hwlc
   obtain ⟨Z,hZ,hb⟩:=hbad
   have hwater:W.z18 v= F.z18 v:=by simp only [z18,h.live]
   have hbF:W.z3 v Z≤(7/9:ℝ)+F.z18 v:=hwater ▸ hb
   obtain ⟨hZn,hzero,_⟩:=h.violator F W v Z hZ hbF hloc
   have hP':W.z0.card≤(W.z5 v).card:=by
    simpa only [h.z0,z5,h.live] using! hP
   obtain ⟨Y,hYD,hY,hYZ,hdonor⟩:=W.z1451 v (F.z165 v)
    h.wellFormed.1 h.representation
    (fun _ hc => h.z0 ▸ (Finset.mem_filter.mp hc).1) h.donor_count
    (fun c hc hn => h.other_count c (h.z0 ▸ hc) hn) hP' Z hZ hzero
   have hex:∃ q∈W.pebbles v Y,∀ e∈W.pebbles v Y,v q≤ v e:=
    Finset.exists_min_image _ v (Finset.card_pos.mp (by change 0 < W.z2 v Y; omega))
   obtain ⟨q,hq,hleast⟩:=hex
   let V:=W.z103 v Z Y q (1/2) (z96 (W.deficits Z))
   obtain ⟨he,hpay,hfund,hV,hzeros⟩:=h.step F W v hΔ hR hB hmin hloc
    Z Y q hZ hYD hYZ.symm hdonor hbF hq hleast
   have hzmem:Z∈W.z248 v (F.z165 v):=
    Finset.mem_filter.mpr ⟨hZ,hZn,hzero⟩
   have hd:(V.z248 v (F.z165 v)).card+1=
     (W.z248 v (F.z165 v)).card:=by
    rw [hzeros,Finset.card_erase_add_one hzmem]
   have hlt:(V.z248 v (F.z165 v)).card < m:=by omega
   obtain ⟨Q,n,ht,hQ,hwlcQ,hn⟩:=ih _ hlt V hV rfl
   refine ⟨Q,n+1,.step Z Y q hZ hY hYZ.symm hb hzero hYD hdonor hq hleast he hpay hfund ht,
    hQ,hwlcQ,?_⟩
   omega
theorem z983 {ι:Type*} {m k:ℕ}
  (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hW:W.z6 v) (hIA:W.z57 v k)
  (hc:W.z0.card= k) (hv:W.z7 v w i U)
  (hdef:W.z176 v) :
  ∃ ρ:Id,W.z355 v ρ∧∃ (Q:z1 Id C) (n:ℕ),
   z291 v ((W.z76 v).z165 v) (W.z76 v) Q n∧
   (W.z76 v).z290 Q v (v ρ)∧Q.z6 v∧Q.WLC v∧
   Q.z7 v w i U∧Q.live= W.live∧Q.z0= W.z0∧
   Q.registry=(W.z76 v).registry∧
   n≤((W.z76 v).z248 v ((W.z76 v).z165 v)).card:=by
 classical
 let F:=W.z76 v
 obtain ⟨ρ,hρ,hentryR⟩:=hIA.minimum hdef
 obtain ⟨hF,hrep,hvalue,hlists,hpebs,_,_⟩:=W.z522 v hW (hIA.z33 W v)
 have hloc:∀ c∈F.z0,F.z222 v (2/9+F.z18 v) c:=by
  intro c hcc
  constructor
  ·intro hd
   change (F.deficits c).length*(2/9+F.z18 v) < F.fluid c
   rw [W.z813 v c]
   exact hIA.reservoir c hcc (hvalue c ▸ hd)
  ·intro hd
   change (F.pebbles v c).card+(F.deficits c).length≤4
   rw [hpebs c]
   exact hIA.capacity c hcc (hvalue c ▸ hd)
 have hentries:∀ c∈F.z0,∀ e∈F.deficits c,
   e < v ρ-(2/9+F.z18 v)∧e < (1/6:ℝ)-F.z18 v:=
  fun c hcc e he => ⟨hentryR c hcc e he,hIA.entry_absolute c hcc e he⟩
 have hpos:0 < v ρ-(2/9+F.z18 v)∧0 < (1/6:ℝ)-F.z18 v:=by
  obtain ⟨c,hcc,hd⟩:=hdef
  obtain ⟨e,he⟩:=List.exists_mem_of_ne_nil (W.deficits c) (W.z296 v hW hcc hd)
  exact ⟨((hW.2 c hcc).1 e he).trans (hentryR c hcc e he),
   ((hW.2 c hcc).1 e he).trans (hIA.entry_absolute c hcc e he)⟩
 have hmin:∀ e∈F.z5 v,v ρ≤ v e:=hρ.2
 have hΔ:=F.z321 v
 have hP:F.z0.card≤(F.z5 v).card:=by
  change W.z0.card≤(W.z5 v).card
  rw [hc]
  exact hIA.pebbles_ge hdef
 obtain ⟨Q,n,ht,hstate,hwlc,hsteps⟩:=(z290.initial F v (v ρ) hF hrep hΔ hmin hentries hloc).z846
  F F v hΔ hpos.1 hpos.2 hmin hloc hP
 have hidx:Q.z7 v w i U:=by
  intro j
  simpa only [hstate.live] using! hv j
 have hpres:=ht.z806 hF
 exact ⟨ρ,hρ,Q,n,ht,hstate,hstate.wellFormed,hwlc,hidx,hstate.live,hstate.z0,hpres.2.2.2,hsteps⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} {m:ℕ} [DecidableEq ι]
omit [DecidableEq ι] in
theorem z1421 (w:z9 ι (Fin m)) (i:ι)
  (U:Finset (Fin m)) {k:ℕ} (hk:0 < k)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g) :
  w.toValuation.val i (z27 U (z12 k .r2))≤
   w.toValuation.val i (z27 U (z109 k)):=by
 have ha:(z109 k).Nodup:=by
  simp [z109]
  omega
 rw [z316 w i U _ (z347 hk .r2),
  z316 w i U _ ha]
 have hanti:=z300 w i U ho hn
 have h₀:=hanti (show 0≤2*k-2 by omega)
 have h₁:=hanti (show k≤2*k-1 by omega)
 simp only [z12,z109,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil]
 linarith
omit [DecidableEq ι] in
theorem z124.z986
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} (hb:z124 w α A U)
  (i:ι) (hi:i∈A) (ho:z14 w)
  (hn:∀ g∈U,0≤ w.weight i g) :
  ¬ z36 w α i (z22 (z17 U) (z12 A.card .r2)):=by
 intro he
 apply hb.2
 refine ⟨i,by simpa using! hi,?_⟩
 exact he.trans (z1421 w i U (Finset.card_pos.mpr ⟨i,hi⟩) ho hn)
omit [DecidableEq ι] in
theorem z124.z1420
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)} (hb:z124 w α A U)
  (ho:z14 w) (hn:∀ a∈A,∀ g∈U,0≤ w.weight a g) :
  ¬ z41 A.toList (z17 U) (z36 w α) (z12 A.card .r2):=by
 rintro ⟨i,hi,he⟩
 have hi':i∈A:=by simpa using! hi
 exact hb.z986 i hi' ho (hn i hi') he
end MM
namespace MM
variable [G₀:z1154]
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
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
theorem z1409 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ g∈U,0≤ w.weight i g)
  (hW:W.z6 v) (hIA:W.z57 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hP:2*A.card < (W.z5 v).card)
  (hpair:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card))
  (hR2:¬ z41 A.toList (z17 U) (z36 w α) (z12 A.card .r2)) :
  ∃ Q:z1 Id C,Q.z6 v∧Q.z7 v w i U∧
   Q.live= W.live∧Q.z0= W.z0∧
   ((Q.z176 v∧Q.z45 v A.card)∨
    (Q.Clean v∧Q.z32 v A.card (z10 Q.live.toList v A.card))∨
    Q.z108 v A.card):=by
 classical
 by_cases hice:(W.liveIce v).Nonempty
 ·obtain ⟨hQ,hC,hidx⟩:=hIA.z1640 W v w α i A U
   hi hα ho hn hW hv hP hice hpair hR2
  exact ⟨W.z114 v,hQ,hidx,rfl,rfl,Or.inr (Or.inr hC)⟩
 ·have hΔ:=W.z766 v hice
  by_cases hd:W.z176 v
  ·obtain ⟨Q,n,_,hQ,hD,_,hidx,hl,hct,_⟩:=W.z980 v w α i A U
    hi hα ho hn hW hIA hc hv hd hP hpair hR2
   refine ⟨Q,hQ,hidx,hl,hct,?_⟩
   by_cases hdQ:Q.z176 v
   ·exact Or.inl ⟨hdQ,hD⟩
   ·have hclean:Q.Clean v:=by intro c hcc; by_contra hd; exact hdQ ⟨c,hcc,lt_of_not_ge hd⟩
    exact Or.inr (Or.inl ⟨hclean,Q.z828 v w α i A U hi hα hQ hidx
     hclean hD.representation hD.numerical.min_two hD.pebbles_gt
     (by have hh:=hD.water_lt; linarith) hpair⟩)
  ·have hclean:W.Clean v:=by intro c hcc; by_contra hh; exact hd ⟨c,hcc,lt_of_not_ge hh⟩
   have hm:=W.z503 v w α i A U hi hα hv hP hpair
   obtain ⟨Q,_,hQ,hr,hcleanQ,_,hl,hct,_,hw,hmin⟩:=W.z976 v hW
    (hIA.z33 W v) hclean hm (by rwa [hc])
   have hidx:Q.z7 v w i U:=by intro j; simpa only [hl] using! hv j
   have hpQ:2*A.card < (Q.z5 v).card:=by simpa only [z5,hl] using! hP
   exact ⟨Q,hQ,hidx,hl,hct,Or.inr (Or.inl ⟨hcleanQ,
    Q.z828 v w α i A U hi hα hQ hidx hcleanQ hr
     (fun c hc => (hmin c hc).1) hpQ (hw ▸ hΔ) hpair⟩)⟩
theorem z1412 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (hW:W.z6 v) (hIA:W.z57 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hP:(W.z5 v).card≤2*A.card)
  (hpair:¬ z41 A.toList (z17 U) (z36 w α) (z23 A.card)) :
  ∃ (R:z1 Id C) (n:ℕ),
   z291 v ((W.z76 v).z165 v) (W.z76 v) R n∧
   R.z6 v∧R.WLC v∧R.live= W.live∧R.z0= W.z0∧
   (let Q:=R.canonicalize v (Finset.card_pos.mpr ⟨i,hi⟩)
    Q.z6 (z30 v)∧Q.z70 (z30 v)∧
     Q.z7 (z30 v) w i U∧Q.z0.card= A.card):=by
 classical
 have hex:∃ (R:z1 Id C) (n:ℕ),
   z291 v ((W.z76 v).z165 v) (W.z76 v) R n∧
   R.z6 v∧R.WLC v∧R.z7 v w i U∧
   R.live= W.live∧R.z0= W.z0:=by
  by_cases hd:W.z176 v
  ·obtain ⟨_,_,R,n,ht,_,hR,hw,hidx,hl,hct,_,_⟩:=
    W.z983 v w i U hW hIA hc hv hd
   exact ⟨R,n,ht,hR,hw,hidx,hl,hct⟩
  ·have hclean:W.Clean v:=by intro c hcc; by_contra hh; exact hd ⟨c,hcc,lt_of_not_ge hh⟩
   obtain ⟨ht,hF,_,_,hw,hl,hct,_,_,_,_⟩:=W.z977 v hW
    (hIA.z33 W v) hclean (by rwa [hc])
   exact ⟨W.z76 v,0,ht,hF,hw,hv,hl,hct⟩
 obtain ⟨R,n,ht,hR,hw,hidx,hl,hct⟩:=hex
 exact ⟨R,n,ht,hR,hw,hl,hct,R.z975 v w α i A U hi hα
  hR (by rw [hct,hc]) hidx (by simpa only [z5,hl] using! hP) hw hpair⟩
theorem z1416 (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ a∈A,∀ g∈U,0≤ w.weight a g)
  (hW:W.z6 v) (hIA:W.z57 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hfirst:z537 w α A U) :
  z116 w α A U∧
  ((∃ (R:z1 Id C) (n:ℕ),
    z291 v ((W.z76 v).z165 v) (W.z76 v) R n∧
    R.z6 v∧R.WLC v∧R.live= W.live∧R.z0= W.z0∧
    (let Q:=R.canonicalize v (Finset.card_pos.mpr ⟨i,hi⟩)
    Q.z6 (z30 v)∧Q.z70 (z30 v)∧
     Q.z7 (z30 v) w i U∧Q.z0.card= A.card))∨
   ∃ Q:z1 Id C,Q.z6 v∧Q.z7 v w i U∧
    Q.live= W.live∧Q.z0= W.z0∧
    ((Q.z176 v∧Q.z45 v A.card)∨
     (Q.Clean v∧Q.z32 v A.card (z10 Q.live.toList v A.card))∨
     Q.z108 v A.card)):=by
 refine ⟨z1656 w α A U hn hfirst.1,?_⟩
 by_cases hP:(W.z5 v).card≤2*A.card
 ·exact Or.inl (W.z1412 v w α i A U hi hα hW hIA hc hv hP hfirst.1)
 ·exact Or.inr (W.z1409 v w α i A U hi hα ho (hn i hi) hW hIA hc hv
   (lt_of_not_ge hP) hfirst.1 hfirst.2.2)
end z1
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z763 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (hc:W.Clean v):W.z229 v k:=by
 by_cases hp:(W.z5 v).card≤3*k
 ·exact Or.inl ⟨hp,W.z1405 v hc (W.z321 v)⟩
 ·exact Or.inr (Or.inl ⟨lt_of_not_ge hp,hc⟩)
theorem z45.z359 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} (h:W.z45 v k):W.z229 v k:=by
 have hr:W.z58 v .z87:=h.z87 W v
 by_cases hp:(W.z5 v).card≤3*k
 ·exact Or.inl ⟨hp,hr.wlc W v⟩
 ·exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge hp,.z87,hr⟩))
theorem z1407 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ a∈A,∀ g∈U,0≤ w.weight a g)
  (hW:W.z6 v) (h:W.z57 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hP:2*A.card < (W.z5 v).card) (hb:z124 w α A U) :
  ∃ Q:z1 Id C,Q.z6 v∧Q.z229 v A.card∧
   Q.z56 v∧Q.z7 v w i U∧Q.z0= W.z0∧Q.live= W.live∧
   ((W.liveIce v).Nonempty→ Q= W)∧
   (¬ (W.liveIce v).Nonempty→
    z257 v (W.z76 v) Q ((W.z76 v).shortage v)):=by
 classical
 have hR2:=hb.z1420 ho hn
 by_cases hice:(W.liveIce v).Nonempty
 ·have hcl:=(h.z1079 W v w α i A U hi hα ho (hn i hi) hW hv hP hice hR2).1
  exact ⟨W,hW,W.z763 v A.card hcl,h.z33 W v,hv,rfl,rfl,
   fun _ => rfl,fun hn => False.elim (hn hice)⟩
 ·by_cases hd:W.z176 v
  ·obtain ⟨Q,n,ht,hQ,hD,_,hV,hl,hct,hsteps⟩:=
    W.z980 v w α i A U hi hα ho (hn i hi) hW h hc hv hd hP hb.1 hR2
   have hr:Q.z58 v .z87:=hD.z87 Q v
   refine ⟨Q,hQ,hD.z359 Q v,(hr.core Q v).z33 Q v,hV,hct,hl,
    fun he => False.elim (hice he),?_⟩
   intro _
   simpa only [hsteps] using! ht
  ·have hcl:W.Clean v:=by
    intro c hcc
    exact le_of_not_gt (fun hcv => hd ⟨c,hcc,hcv⟩)
   have hmax:=W.z503 v w α i A U hi hα hv hP hb.1
   obtain ⟨Q,ht,hQ,hr,hQc,_,hl,hct,_,_,_⟩:=W.z976 v hW
    (h.z33 W v) hcl hmax (by simpa only [hc] using! hP)
   have hidx:Q.z7 v w i U:=by simpa only [z7,hl] using! hv
   refine ⟨Q,hQ,Q.z763 v A.card hQc,?_,hidx,hct,hl,
    fun he => False.elim (hice he),fun _ => ht⟩
   exact fun e he hp => (hr e he).mpr hp
theorem z689 (W:z1 Id C) (v:Id→ ℝ)
  (k:ℕ) (h:W.Clean v):W.z229 v k:=
 W.z763 v k h
theorem z32.z359 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {γ:ℝ} (h:W.z32 v k γ) (hW:W.z6 v):W.z229 v k:=by
 by_cases hP:(W.z5 v).card≤3*k
 ·exact Or.inl ⟨hP,h.wlc W v hW⟩
 ·exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge hP,.z82,h.z82 W v hW⟩))
theorem z15.z33 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {mode:z40} (h:W.z15 v k mode):W.z56 v:=by
 cases mode with
 | deficitOrigin => exact fun e he hp => (h.representation e he).mpr hp
 | cleanOrigin γ => exact fun e he hp => (h.representation e he).mpr hp
 | critical γ => exact (show W.z39 v k γ from h).toStageTwoCriticalCore.z33
 | cleanIce => exact z108.z33 h
 | z59 => exact fun e he hp => (h.representation e he).mpr hp
 | pending => exact fun e he hp => (h.representation e he).mpr hp
 | equalityDeficit => exact fun e he hp => (h.representation e he).mpr hp
 | equalityCleanOrigin γ => exact fun e he hp => (h.representation e he).mpr hp
 | equalityClean => exact fun e he hp => (h.representation e he).mpr hp
theorem z15.z359 (W:z1 Id C) (v:Id→ ℝ)
  {k:ℕ} {mode:z40} (h:W.z15 v k mode)
  (hW:W.z6 v):W.z229 v k:=by
 cases mode with
 | deficitOrigin => exact z45.z359 W v h
 | cleanOrigin γ => exact z32.z359 W v h hW
 | critical γ => exact Or.inr (Or.inr (Or.inr (h.z414 W v)))
 | cleanIce => exact W.z689 v k h.clean
 | z59 => exact W.z689 v k h.clean
 | pending => exact W.z689 v k h.clean
 | equalityDeficit =>
  refine Or.inl ⟨?_,z58.wlc W v (kind:=.z87) (h.z87 W v)⟩
  rw [h.pebbles_eq]; omega
 | equalityCleanOrigin γ =>
  refine Or.inl ⟨?_,z58.wlc W v (kind:=.z82) (h.z82 W v)⟩
  rw [h.pebbles_eq]; omega
 | equalityClean => exact W.z689 v k h.clean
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
def z252 (C:Type v) [DecidableEq C]
  (w:z9 ι (Fin m)) (i:ι) (A:Finset ι) (U:Finset (Fin m)):Prop:=
 z286.{u} C w i A U∨z161.{u} w i A U∨
  z147.{u} w i A U
inductive z167 (w:z9 ι (Fin m)) (α:ι→ ℝ) :
  Finset ι→ Finset (Fin m)→ z13 ι (Fin m)→
  Finset ι→ Finset (Fin m)→ z13 ι (Fin m)→ ℕ→ Prop where
 | nil (A U b):z167 w α A U b A U b 0
 | cons {A U b nextA nextU nextB finalA finalU finalB n}
   (step:z19 w α A U b nextA nextU nextB)
   (before:¬z124 w α A U)
   (rest:z167 w α nextA nextU nextB finalA finalU finalB n) :
   z167 w α A U b finalA finalU finalB (n+1)
theorem z167.toRealExecution
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A finalA:Finset ι} {U finalU:Finset (Fin m)}
  {b finalB:z13 ι (Fin m)} {n:ℕ}
  (run:z167 w α A U b finalA finalU finalB n) :
  z97 w α A U b finalA finalU finalB n:=by
 induction run with
 | nil => exact z97.nil _ _ _
 | cons step _ _ ih => exact z97.cons step ih
theorem z97.z1330
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A finalA:Finset ι} {U finalU:Finset (Fin m)}
  {b finalB:z13 ι (Fin m)} {n:ℕ}
  (run:z97 w α A U b finalA finalU finalB n) :
  z167 w α A U b finalA finalU finalB n∨
   ∃ midA midU midB p q,
    z167 w α A U b midA midU midB p∧
    z124 w α midA midU∧
    z97 w α midA midU midB finalA finalU finalB q∧p+q=n:=by
 induction run with
 | nil => exact Or.inl (z167.nil _ _ _)
 | @cons A U b nextA nextU nextB finalA finalU finalB n step rest ih =>
  by_cases hb:z124 w α A U
  ·exact Or.inr ⟨A,U,b,0,n+1,z167.nil _ _ _,hb,
    z97.cons step rest,by omega⟩
  ·rcases ih with hbefore | ⟨midA,midU,midB,p,q,pre,hbag,tail,hlen⟩
   ·exact Or.inl (z167.cons step hb hbefore)
   ·exact Or.inr ⟨midA,midU,midB,p+1,q,z167.cons step hb pre,
     hbag,tail,by omega⟩
end MM
end
section
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
variable [hsmall:Fact ((m:ℝ)*G₀.eps < 2/9)]
theorem z206.z1500
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)}
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w)
  (hn:∀a∈A,∀g∈U,0≤w.weight a g)
  (h:z206 w i A U)
  (hfirst:z537 w α A U) :
  z116 w α A U∧z252.{0} ι w i A U:=by
 obtain ⟨Id,order,W,value,hW,hIA,hv,hc,_⟩:=h
 letI:=order
 obtain ⟨history,hout⟩:=W.z1416 value w α i A U
  hi hα ho hn hW hIA hc hv hfirst
 refine ⟨history,?_⟩
 rcases hout with hcan | ⟨Q,hQ,hQV,_,hQC,hType⟩
 ·obtain ⟨R,_,_,_,_,_,_,hcan⟩:=hcan
  exact Or.inr (Or.inl (z161.z456 w i A U
   (R.canonicalize value (Finset.card_pos.mpr ⟨i,hi⟩))
   (z1.z30 value) rfl hcan.1 hcan.2.1 hcan.2.2.1))
 ·have hm:∃ mode,Q.z15 value A.card mode:=by
   rcases hType with ⟨_,hD⟩ | ⟨_,hD⟩ | hC
   ·exact ⟨.deficitOrigin,hD⟩
   ·exact ⟨.cleanOrigin (z10 Q.live.toList value A.card),hD⟩
   ·exact ⟨.cleanIce,hC⟩
  obtain ⟨mode,hMode⟩:=hm
  exact Or.inl ⟨Id,order,Q,value,mode,hQ,hQV,by rw [hQC,hc],hMode⟩
theorem z167.z651
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A finalA:Finset ι} {U finalU:Finset (Fin m)}
  {b finalB:z13 ι (Fin m)} {n:ℕ}
  (run:z167 w α A U b finalA finalU finalB n) :
  z259 w α A U b finalA finalU finalB n∨
   ∃ midA midU midB p q,
    z259 w α A U b midA midU midB p∧
    z537 w α midA midU∧
    z167 w α midA midU midB finalA finalU finalB q∧p+q=n:=by
 induction run with
 | nil => exact Or.inl (.nil _ _ _)
 | @cons A U b nextA nextU nextB finalA finalU finalB n step before rest ih =>
  rcases step.selection.z984 with hg | hb
  ·rcases ih with ha | ⟨midA,midU,midB,p,q,hp,hb,hq,hn⟩
   ·exact Or.inl (.cons step hg ha)
   ·exact Or.inr ⟨midA,midU,midB,p+1,q,.cons step hg hp,hb,hq,by omega⟩
  ·have ht:=hb.resolve_right before
   exact Or.inr ⟨A,U,b,0,n+1,.nil _ _ _,ht,.cons step before rest,by omega⟩
theorem z167.z1429
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A finalA:Finset ι} {U finalU:Finset (Fin m)}
  {b finalB:z13 ι (Fin m)} {n:ℕ}
  (run:z167 w α A U b finalA finalU finalB n)
  (i:ι) (hi:i∈finalA) (hα:α i=1) (ho:z14 w)
  (hn:∀a∈A,∀g∈U,0≤w.weight a g)
  (h:z206 w i A U) :
  z206 w i finalA finalU∨
   ∃ midA midU midB p q,
    z259 w α A U b midA midU midB p∧
    z537 w α midA midU∧
    i∈midA∧z116 w α midA midU∧
    z252.{0} ι w i midA midU∧
    z167 w α midA midU midB finalA finalU finalB q∧p+q=n:=by
 have hiA:=run.toRealExecution.z194 hi
 rcases run.z651 with hp | ⟨midA,midU,midB,p,q,hp,hfirst,rest,hlen⟩
 ·rcases hp.z1152 i hiA hα ho (hn i hiA) h with hI | hreceipt
  ·exact Or.inl hI.2
  ·exact (hreceipt.1 hi).elim
 ·have hiMid:=rest.toRealExecution.z194 hi
  have hInit:z206 w i midA midU:=by
   rcases hp.z1152 i hiA hα ho (hn i hiA) h with hI | hreceipt
   ·exact hI.2
   ·exact (hreceipt.1 hiMid).elim
  have hnMid:∀a∈midA,∀g∈midU,0≤w.weight a g:=
   fun a ha g hg => hn a (hp.real.z194 ha) g (hp.real.z555 hg)
  obtain ⟨history,hCert⟩:=hInit.z1500 i hiMid hα ho hnMid hfirst
  exact Or.inr ⟨midA,midU,midB,p,q,hp,hfirst,hiMid,history,hCert,rest,hlen⟩
end MM
end
section
universe u s
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id:Type u} [LinearOrder Id] {k:ℕ}
theorem z70.z359 (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (h:W.z70 v):W.z229 v k:=
 Or.inl ⟨h.2.2.1,h.2.2.2.1⟩
theorem z70.z33 (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (h:W.z70 v):W.z56 v:=by
 intro e he hp
 cases hl:W.location e with
 | none =>
  exact False.elim (h.z1055 W v ((z54 W e).mpr ⟨he,hl⟩) hp)
 | some c => exact ⟨c,rfl⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type s} [DecidableEq ι] {m:ℕ}
omit [DecidableEq ι] in
theorem z161.z1535
  {w:z9 ι (Fin m)} {i:ι} {A:Finset ι} {U:Finset (Fin m)}
  (h:z161.{u} w i A U) :
  ∃ (Id:Type u) (order:LinearOrder Id),
   letI:=order
   ∃ (k:ℕ) (W:z1 Id (Fin k)) (v:Id→ ℝ),
    A.card=k∧W.z6 v∧W.z70 v∧W.z7 v w i U∧
    W.z0.card=A.card∧W.z56 v∧W.z229 v A.card:=by
 obtain ⟨Id,order,k,W,v,hk,hW,hC,hv⟩:=h
 letI:=order
 exact ⟨Id,order,k,W,v,hk,hW,hC,hv,by simp [hC.1,hk],
  hC.z33 W v,hk ▸ hC.z359 W v⟩
end MM
end
section
universe u v s
namespace MM
variable [G₀:z1154]
variable {ι:Type s} [DecidableEq ι] {m:ℕ}
def z536 (C:Type v) [DecidableEq C]
  (w:z9 ι (Fin m)) (i:ι) (A:Finset ι) (U:Finset (Fin m)):Prop:=
 ∃ (Id:Type u) (order:LinearOrder Id),
  letI:=order
  ∃ (W:z1 Id C) (value:Id→ ℝ),
   W.z6 value∧W.z0.card=A.card∧W.z7 value w i U∧
   W.z56 value∧W.z229 value A.card
def z861 (C:Type v) [DecidableEq C]
  (w:z9 ι (Fin m)) (i:ι) (A:Finset ι) (U:Finset (Fin m)):Prop:=
 z536.{u} C w i A U∨
  (∃ k:ℕ,z536.{u} (Fin k) w i A U)∨
  z147.{u} w i A U
omit [DecidableEq ι] in
theorem z252.z494
  {C:Type v} [DecidableEq C]
  {w:z9 ι (Fin m)} {i:ι} {A:Finset ι} {U:Finset (Fin m)}
  (h:z252.{u} C w i A U) :
  z861.{u} C w i A U:=by
 rcases h with hStage | hCanonical | hDense
 ·obtain ⟨Id,order,W,value,mode,hW,hv,hc,hMode⟩:=hStage
  letI:=order
  exact Or.inl ⟨Id,order,W,value,hW,hc,hv,hMode.z33 W value,
   hMode.z359 W value hW⟩
 ·obtain ⟨Id,order,k,W,value,_,hW,_,hv,hc,hp,he⟩:=hCanonical.z1535
  letI:=order
  exact Or.inr (Or.inl ⟨k,Id,order,W,value,hW,hc,hv,hp,he⟩)
 ·exact Or.inr (Or.inr hDense)
end MM
end
section
namespace MM
variable [G₀:z1154]
namespace z1
variable {Id C:Type*} [LinearOrder Id] [DecidableEq C]
theorem z1411 {ι:Type*} {m k:ℕ}
  (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι) (U:Finset (Fin m))
  (hW:W.z6 v) (h:W.z57 v k)
  (hc:W.z0.card= k) (hv:W.z7 v w i U)
  (hP:(W.z5 v).card≤2*k) :
  ∃ (Q:z1 Id C) (n:ℕ),
   z291 v ((W.z76 v).z165 v) (W.z76 v) Q n∧
   Q.z6 v∧Q.z229 v k∧Q.z56 v∧
   Q.z7 v w i U∧Q.z0= W.z0∧Q.live= W.live∧
   Q.registry=(W.z76 v).registry:=by
 classical
 by_cases hd:W.z176 v
 ·obtain ⟨ρ,_,Q,n,ht,hs,hQ,hwlc,hidx,hl,hct,hreg,_⟩:=
   W.z983 v w i U hW h hc hv hd
  have hpQ:(Q.z5 v).card≤3*k:=by
   simp only [z5,hl]
   change (W.z5 v).card≤3*k
   omega
  exact ⟨Q,n,ht,hQ,Or.inl ⟨hpQ,hwlc⟩,
   fun e he hp => (hs.representation e he).mpr hp,hidx,hct,hl,hreg⟩
 ·have hcl:W.Clean v:=by
   intro c hcc
   exact le_of_not_gt (fun hcv => hd ⟨c,hcc,hcv⟩)
  obtain ⟨ht,hF,hr,_,hwlc,hl,hct,hreg,_,_,_⟩:=
   W.z977 v hW (h.z33 W v) hcl (by simpa only [hc] using! hP)
  let F:=W.z76 v
  refine ⟨F,0,ht,hF,Or.inl ⟨?_,hwlc⟩,fun e he hp => (hr e he).mpr hp,?_,hct,hl,rfl⟩
  ·change (W.z5 v).card≤3*k
   omega
  ·simpa only [z7,hl] using! hv
theorem z57.z494 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id C) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (α:ι→ ℝ) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hα:α i=1)
  (ho:z14 w) (hn:∀ a∈A,∀ g∈U,0≤ w.weight a g)
  (hW:W.z6 v) (h:W.z57 v A.card)
  (hc:W.z0.card= A.card) (hv:W.z7 v w i U)
  (hb:z124 w α A U) :
  ∃ Q:z1 Id C,Q.z6 v∧Q.z229 v A.card∧
   Q.z56 v∧Q.z7 v w i U∧Q.z0= W.z0∧Q.live= W.live:=by
 by_cases hP:2*A.card < (W.z5 v).card
 ·obtain ⟨Q,hQ,he,hp,hv,hct,hl,_,_⟩:=W.z1407 v w α i A U hi hα ho hn hW h hc hv hP hb
  exact ⟨Q,hQ,he,hp,hv,hct,hl⟩
 ·obtain ⟨Q,n,_,hQ,he,hp,hv,hct,hl,_⟩:=
   W.z1411 v w i U hW h hc hv (le_of_not_gt hP)
  exact ⟨Q,hQ,he,hp,hv,hct,hl⟩
end z1
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
variable [hsmall:Fact ((m:ℝ)*G₀.eps < 2/9)]
theorem z206.z1329
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A:Finset ι} {U:Finset (Fin m)}
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w)
  (hn:∀a∈A,∀g∈U,0≤w.weight a g)
  (h:z206 w i A U) (hb:z124 w α A U) :
  z536.{0} ι w i A U:=by
 obtain ⟨Id,order,W,value,hW,hIA,hv,hc,_⟩:=h
 letI:=order
 obtain ⟨Q,hQ,hE,hP,hQV,hQC,_⟩:=hIA.z494 W value w α i A U
  hi hα ho hn hW hc hv hb
 exact ⟨Id,order,Q,value,hQ,by rw [hQC,hc],hQV,hP,hE⟩
end MM
namespace MM
variable [G₀:z1154]
variable {ι:Type*} [DecidableEq ι] {m:ℕ}
structure z322 (original:Finset (Fin m))
  (A:Finset ι) (U:Finset (Fin m)) (b:z13 ι (Fin m)):Prop where
 active_empty:∀ i∈A,b i=∅
 disjoint:∀ i j,i≠j→ Disjoint (b i) (b j)
 remaining_disjoint:∀ i,Disjoint U (b i)
 conservation:∀ g,g∈original↔ g∈U∨∃ i,g∈b i
theorem z322.step
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {original U nextU:Finset (Fin m)} {A nextA:Finset ι}
  {b nextB:z13 ι (Fin m)}
  (h:z322 original A U b)
  (step:z19 w α A U b nextA nextU nextB) :
  z322 original nextA nextU nextB:=by
 obtain ⟨a,r,hs,hA,hU,hB⟩:=step
 have hc:=hs.z232.1
 have he:=h.active_empty a hc
 rw [hA,hU,hB]
 let T:=z27 U r
 have hTU:T⊆U:=hs.z232.2.1
 constructor
 ·intro i hi
  have hm:=Finset.mem_erase.mp hi
  simpa [Function.update,hm.1] using! h.active_empty i hm.2
 ·intro i j hij
  by_cases hi:i= a
  ·subst i
   have hj:j≠a:=Ne.symm hij
   simpa [Function.update,hj] using!
    (Finset.disjoint_left.mpr (fun g hg hg' =>
     Finset.disjoint_left.mp (h.remaining_disjoint j) (hTU hg) hg'):Disjoint T (b j))
  ·by_cases hj:j= a
   ·subst j
    simpa [Function.update,hi] using!
     (Finset.disjoint_left.mpr (fun g hg hg' =>
      Finset.disjoint_left.mp (h.remaining_disjoint i) (hTU hg') hg):Disjoint (b i) T)
   ·simpa [Function.update,hi,hj] using! h.disjoint i j hij
 ·intro i
  by_cases hi:i= a
  ·subst i
   simpa [Function.update] using!
    (Finset.disjoint_left.mpr (fun g hg hg' => (Finset.mem_sdiff.mp hg).2 hg') :
     Disjoint (U \ T) T)
  ·simpa [Function.update,hi] using!
    (Finset.disjoint_left.mpr (fun g hg hg' =>
     Finset.disjoint_left.mp (h.remaining_disjoint i) (Finset.mem_sdiff.mp hg).1 hg') :
     Disjoint (U \ T) (b i))
 ·intro g
  rw [h.conservation]
  constructor
  ·rintro (hg | ⟨i,hg⟩)
   ·by_cases ht:g∈T
    ·exact Or.inr ⟨a,by simpa [Function.update] using! ht⟩
    ·exact Or.inl (Finset.mem_sdiff.mpr ⟨hg,ht⟩)
   ·have hi:i≠a:=by
     intro hi
     subst i
     simp [he] at hg
    exact Or.inr ⟨i,by simpa [Function.update,hi] using! hg⟩
  ·rintro (hg | ⟨i,hg⟩)
   ·exact Or.inl (Finset.mem_sdiff.mp hg).1
   ·by_cases hi:i= a
    ·subst i
     exact Or.inl (hTU (by simpa [Function.update] using! hg))
    ·exact Or.inr ⟨i,by simpa [Function.update,hi] using! hg⟩
theorem z97.z1164
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {original U finalU:Finset (Fin m)} {A finalA:Finset ι}
  {b finalB:z13 ι (Fin m)} {n:ℕ}
  (run:z97 w α A U b finalA finalU finalB n)
  (h:z322 original A U b) :
  z322 original finalA finalU finalB:=by
 induction run with
 | nil => exact h
 | cons step rest ih => exact ih (h.step step)
theorem z97.z1403 [Fintype ι]
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {finalA:Finset ι} {finalU:Finset (Fin m)}
  {finalB:z13 ι (Fin m)} {n:ℕ}
  (run:z97 w α Finset.univ Finset.univ
   (fun _ => ∅) finalA finalU finalB n) :
  z322 Finset.univ finalA finalU finalB:=by
 apply run.z1164
 constructor <;> simp
theorem z322.z739 [Fintype ι] [Nonempty ι]
  {original U:Finset (Fin m)} {A:Finset ι} {b:z13 ι (Fin m)}
  (h:z322 original A U b) :
  ∃ X:z13 ι (Fin m),IsAllocation original X∧∀ i,b i⊆X i:=by
 classical
 obtain ⟨a⟩:=‹Nonempty ι›
 let X:z13 ι (Fin m):=Function.update b a (b a ∪ U)
 have hext:∀ i,b i⊆X i:=by
  intro i
  by_cases hi:i= a
  ·subst i
   simp [X]
  ·simp [X,hi]
 refine ⟨X,⟨?_,?_⟩,hext⟩
 ·intro i j hij
  by_cases hi:i= a
  ·subst i
   have hj:j≠a:=Ne.symm hij
   simpa [X,hj] using! (Finset.disjoint_union_left.mpr
    ⟨h.disjoint a j hij,h.remaining_disjoint j⟩)
  ·by_cases hj:j= a
   ·subst j
    simpa [X,hi] using! (Finset.disjoint_union_right.mpr
     ⟨h.disjoint i a hij,(h.remaining_disjoint i).symm⟩)
   ·simpa [X,hi,hj] using! h.disjoint i j hij
 ·ext g
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
  rw [h.conservation]
  constructor
  ·rintro (hg | ⟨i,hg⟩)
   ·exact ⟨a,by simp [X,hg]⟩
   ·exact ⟨i,hext i hg⟩
  ·rintro ⟨i,hg⟩
   by_cases hi:i= a
   ·subst i
    have hm:g∈b a ∪ U:=by simpa [X] using! hg
    rcases Finset.mem_union.mp hm with hb | hu
    ·exact Or.inr ⟨a,hb⟩
    ·exact Or.inl hu
   ·exact Or.inr ⟨i,by simpa [X,hi] using! hg⟩
theorem z97.z739 [Fintype ι] [Nonempty ι]
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {finalA:Finset ι} {finalU:Finset (Fin m)}
  {finalB:z13 ι (Fin m)} {n:ℕ}
  (run:z97 w α Finset.univ Finset.univ
   (fun _ => ∅) finalA finalU finalB n) :
  ∃ X:z13 ι (Fin m),IsAllocation Finset.univ X∧∀ i,finalB i⊆X i:=
 run.z1403.z739
end MM
end
namespace MM
open Finset
variable [G₀:z1154]
namespace z1
variable {Id:Type} [LinearOrder Id] {k:ℕ}
theorem z70.z642 {ι:Type*} [DecidableEq ι] {m:ℕ}
  (W:z1 Id (Fin k)) (v:Id→ ℝ)
  (w:z9 ι (Fin m)) (i:ι)
  (A:Finset ι) (U:Finset (Fin m)) (hi:i∈A) (hk:A.card= k)
  (hC:W.z70 v) (hW:W.z28 v)
  (hv:W.z7 v w i U) (hn:∀ g∈U,0≤ w.weight i g) :
  7/9+G₀.eps < w.toValuation.val i (z27 U (bagRanks A.card (U.card - 3*A.card))):=by
 classical
 have hkpos:0 < k:=hk ▸ Finset.card_pos.mpr ⟨i,hi⟩
 let first:Fin k:=⟨0,hkpos⟩
 let ids:=z4 v W.live.toList
 let ranks:=bagRanks k (W.live.card - 3*k)
 have hdis:Disjoint (W.solids first) W.registry:=by
  apply Finset.disjoint_left.mpr
  intro e he hr
  have he:=(W.z8 first e).mp he
  have hr:=(W.z54 e).mp hr
  simp [he.2] at hr
 have hfirst:first∈W.z0:=by rw [hC.1]; exact Finset.mem_univ _
 have hf:W.fluid first≤∑ e∈W.registry,v e:=by
  rw [← hW.fluid_sum_eq]
  exact Finset.single_le_sum (fun c hc => hW.z43 c hc) hfirst
 have hwle:W.z3 v first≤
   w.toValuation.val i (z27 U ranks):=by
  calc
   W.z3 v first≤(∑ e∈W.solids first,v e)+∑ e∈W.registry,v e:=by
    unfold z3
    linarith
   _=∑ e∈W.solids first ∪ W.registry,v e:=(Finset.sum_union hdis).symm
   _=∑ e∈(z22 ids ranks).toFinset,v e:=by
    rw [hC.z891 W v hkpos]
   _=(ranks.map (z10 W.live.toList v)).sum:=
    z696 ids v ranks (z38 v W.live.nodup_toList)
     (z385 hkpos _)
   _≤ w.toValuation.val i (z27 U ranks):=
    W.z578 v w i U hv ranks (z385 hkpos _)
 have hsub:z27 U ranks⊆
   z27 U (bagRanks A.card (U.card - 3*A.card)):=by
  intro g hg
  apply List.mem_toFinset.mpr
  have h:=z1044 (z17 U) k (W.live.card - 3*k) g
   (List.mem_toFinset.mp hg)
  simpa [hk,z261] using! h
 have hm:w.toValuation.val i (z27 U ranks)≤
   w.toValuation.val i (z27 U (bagRanks A.card (U.card - 3*A.card))):=
  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g hg _ =>
   hn g (z459 U _ hg))
 exact (add_le_add le_rfl (W.z530 v)).trans_lt
  ((hC.2.2.2.1 first hfirst).trans_le (hwle.trans hm))
end z1
end MM
namespace MM
open Finset
variable [G₀:z1154]
variable {ι:Type} [DecidableEq ι] {m:ℕ}
 {w:z9 ι (Fin m)} {α:ι→ ℝ}
 {A F:Finset ι} {U V:Finset (Fin m)} {b f:z13 ι (Fin m)}
 {i:ι} {n:ℕ} {C:Type} [DecidableEq C]
theorem z130.z642 (hi:i∈A) (hα:α i=1)
  (hn:∀ g∈U,0≤ w.weight i g) (hc:z130.{0} C w i A U)
  (hb:z124 w α A U)
  (h3:¬ z41 A.toList (z17 U) (z36 w α)
   (z12 A.card .r3)) :
  7/9+G₀.eps < w.toValuation.val i (z27 U (bagRanks A.card (U.card - 3*A.card))):=by
 have hbad:¬ (7/9:ℝ)*α i≤ w.toValuation.val i
   (z27 U (z12 A.card .r3)):=
  fun h => h3 ((z1510 _ _ _ _ _).mpr ⟨i,hi,h⟩)
 rcases hc with ⟨Id,o,k,W,v,hk,hW,hC,hv⟩ | ⟨Id,o,D,v,hD⟩ | ⟨Id,o,W,v,hW,hcard,hv,hr⟩
 ·letI:=o
  exact hC.z642 W v w i A U hi hk hW.1 hv hn
 ·letI:=o
  exact (hbad (D.z518 v w α i U A.card (card_pos.mpr ⟨i,hi⟩) hα hD)).elim
 ·letI:=o
  rcases hr with hr | ⟨kind,hr⟩
  ·exact (hbad (W.z519 v w α i U (card_pos.mpr ⟨i,hi⟩)
    hα hv hr.toPreCritical.pebbles_ge (Or.inr hr.toPreCritical.ice_nonempty))).elim
  by_cases hP:(W.z5 v).card≤3*A.card
  ·obtain ⟨hw,hcan,hvalid,_⟩:=W.z485 v w α i A U hi hα hW hcard hv hP
    (hr.regular.wlc W v) hb
   exact hcan.z642 _ _ w i A U hi rfl hw.1 hvalid hn
  ·exact (hbad (W.z519 v w α i U (card_pos.mpr ⟨i,hi⟩)
    hα hv hr.pebbles_ge (Or.inl (lt_of_not_ge hP)))).elim
end MM
namespace MM
open Finset
variable [G₀:z1154] {ι:Type} [DecidableEq ι] {m:ℕ}
 {w:z9 ι (Fin m)} {i:ι} {A:Finset ι} {U:Finset (Fin m)}
 {d:ℝ}
noncomputable def cutValue (d x:ℝ):=if x≤ d then 0 else x
lemma cut_nn {x:ℝ} (hx:0≤ x):0≤ cutValue d x:=by
 unfold cutValue
 split <;> linarith
lemma z918 (v:Fin m→ ℝ) (S:Finset (Fin m)) (hd:0≤ d) :
  ∑ g∈S,v g≤(∑ g∈S,cutValue d (v g))+S.card*d:=by
 have h:=sum_le_sum (s:=S) (f:=v) (g:=fun g => cutValue d (v g)+d)
  (by intro g hg; unfold cutValue; split <;> linarith)
 simpa [sum_add_distrib] using h
lemma z1719 (k t:ℕ) (ho:z14 w) (hn:∀ g,0≤ w.weight i g)
  (hd:0 < d) (hm:m*d < G₀.eps)
  (hs:7/9≤ w.toValuation.val i (z27 U (bagRanks k t)))
  (hb:7/9+G₀.eps < w.toValuation.val i
   (z27 U (bagRanks k (U.card - 3*k)))) :
  7/9≤∑ g∈z27 U (bagRanks k t),cutValue d (w.weight i g):=by
 let T:=z27 U (bagRanks k t)
 let S:=z27 U (bagRanks k (U.card - 3*k))
 let v:=w.weight i
 change 7/9≤∑ g∈T,v g at hs
 change 7/9+G₀.eps < ∑ g∈S,v g at hb
 change 7/9≤∑ g∈T,cutValue d (v g)
 by_cases h:∀ g∈T,d < v g
 ·exact hs.trans_eq (sum_congr rfl (fun g hg => (if_neg (h g hg).not_ge).symm))
 push Not at h
 obtain ⟨j,hj,hj'⟩:=h
 obtain ⟨r,hr,hrj⟩:=(z411 _ _ _).mp hj
 have hr':r < 3*k+t∨r≤2*k:=by
  simp [bagRanks,z109] at hr
  rcases hr with h|h|h|⟨x,hx,h⟩ <;> omega
 have hc:(S.card:ℝ)*d≤(m:ℝ)*d:=by
  have hsc:S.card≤ m:=by simpa using card_le_univ S
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsc) hd.le
 have hle:(∑ g∈S,cutValue d (v g))≤∑ g∈T,cutValue d (v g):=by
  refine le_trans (b:=∑ g∈S ∩ T,cutValue d (v g)) (le_of_eq ?_)
   (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun g _ _ => cut_nn (hn g)))
  symm
  apply sum_subset inter_subset_left
  intro g hg hgt
  have hnt:g∉T:=fun h => hgt (mem_inter.mpr ⟨hg,h⟩)
  obtain ⟨s,hs',hsg⟩:=(z411 _ _ _).mp hg
  have hs0:s∉bagRanks k t:=fun h => hnt ((z411 _ _ _).mpr ⟨s,h,hsg⟩)
  have hrs:r≤ s:=by
   rw [bagRanks,List.mem_append] at hs' hs0
   rcases hs' with h|h
   ·exact (hs0 (Or.inl h)).elim
   obtain ⟨x,hx,h⟩:=List.mem_map.mp h
   have htx:t≤ x:=le_of_not_gt (fun hlt =>
    hs0 (Or.inr (List.mem_map.mpr ⟨x,List.mem_range.mpr hlt,h⟩)))
   change 3*k+x=s at h
   omega
  exact if_pos ((z613.z1024 ho i hrs hrj hsg).trans hj')
 linarith [z918 v S hd.le]
lemma z1720 {ranks:List ℕ} (ho:z14 w)
  (hn:∀ g,0≤ w.weight i g) (hd:0 < d) (hm:m*d < G₀.eps)
  (hs:z93 w (fun _ => 1) A U (.allocate i ranks))
  (hfull:z124 w (fun _ => 1) A U→
   ¬ z41 A.toList (z17 U) (z36 w (fun _ => 1))
    (z12 A.card .r3)→
   7/9+G₀.eps < w.toValuation.val i
    (z27 U (bagRanks A.card (U.card - 3*A.card)))) :
  7/9 - 4*d≤∑ g∈z27 U ranks,cutValue d (w.weight i g):=by
 have he:7/9≤ w.toValuation.val i (z27 U ranks):=by
  simpa using! hs.z232.2.2
 by_cases h:ranks.length≤4
 ·let S:=z27 U ranks
  have hc:S.card≤4:=(z580 _ _).trans h
  have hc':(S.card:ℝ)*d≤4*d:=mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hd.le
  change 7/9≤∑ g∈S,w.weight i g at he
  change 7/9 - 4*d≤∑ g∈S,cutValue d (w.weight i g)
  linarith [z918 (w.weight i) S hd.le]
 rw [z174] at hs
 cases hs with
 | pairReduction rule _ _ _ _ _ _ _ => cases rule <;> simp [z12] at h
 | pairOrdinary => simp [z23] at h
 | tripleReduction => simp [z12] at h
 | tripleOrdinary => simp [z99] at h
 | bagReduction => simp [z12] at h
 | bagOrdinary t _ hp ht h3 _ _ _ =>
  simp only [length_toList] at hp ht h3 he ⊢
  exact (show 7/9 - 4*d≤7/9 by linarith).trans
   (z1719 _ t ho hn hd hm he (hfull ⟨hp,ht⟩ h3))
end MM
namespace MM
open Finset
theorem z1631 (n m:ℕ) (d:ℝ)
  (h:∀ w:z9 (Fin n) (Fin m),z14 w→ (∀ i g,0≤ w.weight i g)→
   (∀ i,∃ P:z13 (Fin n) (Fin m),IsAllocation univ P∧
    ∀ j,1≤∑ g∈P j,w.weight i g)→
   ∃ X:z13 (Fin n) (Fin m),IsAllocation univ X∧
    ∀ i,7/9 - 4*d≤∑ g∈X i,cutValue d (w.weight i g))
  (G:Type) [Fintype G] (eG:Fin m ≃ G)
  (w:Fin n→ G→ ℝ) (hw:∀ i g,0≤ w i g)
  (hp:∀ i,∃ b:G→ Fin n,∀ k,1≤∑ g,if b g= k then w i g else 0) :
  ∃ a:G→ Fin n,∀ i,7/9 - 4*d≤
   ∑ g,if a g= i then (if w i g≤ d then 0 else w i g) else 0:=by
 classical
 let w0 (i:Fin n) (g:Fin m):=w i (eG g)
 let σ:Fin n→ Equiv.Perm (Fin m):=fun i => Tuple.sort (fun g => -w0 i g)
 have hσ:∀ i,Antitone (fun g => w0 i (σ i g)):=fun i a b hab =>
  neg_le_neg_iff.mp (Tuple.monotone_sort (fun g => -w0 i g) hab)
 let v:z9 (Fin n) (Fin m):=⟨fun i g => w0 i (σ i g)⟩
 have hpart:∀ i,∃ P:z13 (Fin n) (Fin m),IsAllocation univ P∧
   ∀ j,1≤∑ g∈P j,v.weight i g:=by
  intro i
  obtain ⟨b,hb⟩:=hp i
  let p:=(σ i).trans eG
  refine ⟨fun j => univ.filter (fun g => b (p g)= j),⟨?_,?_⟩,?_⟩
  ·intro j k hne
   exact disjoint_left.mpr fun _ hj hk => hne ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2)
  ·ext g
   simp
  ·intro j
   rw [sum_filter]
   have hj:=hb j
   rw [← Equiv.sum_comp p] at hj
   exact hj
 obtain ⟨X,hX,hval⟩:=h v (fun i _ _ hab => hσ i hab) (fun i g => hw _ _) hpart
 choose A hA using (fun g => hX.mem_biUnion g (mem_univ g))
 have ha (i:Fin n):X i= univ.filter (fun g => A g= i):=by
  ext g
  simp only [mem_filter,mem_univ,true_and]
  constructor
  ·intro hg
   by_contra hn
   exact disjoint_left.mp (hX.disjoint _ _ hn) (hA g) hg
  ·intro hg
   rw [← hg]
   exact hA g
 obtain ⟨f,hfi,hf⟩:∃ f:Fin m→ Fin m,Function.Injective f∧
   ∀ r:Fin m,f r∈univ.filter (fun g => w0 (A r) (σ (A r) r)≤ w0 (A r) g):=by
  apply (all_card_le_biUnion_card_iff_exists_injective _).1
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  ·simp
  calc s.card≤(Iic (s.max' hs)).card:=card_le_card fun q hq => mem_Iic.mpr (le_max' s q hq)
   _=((Iic (s.max' hs)).image (σ (A (s.max' hs)))).card:=
    (card_image_of_injective _ (σ _).injective).symm
   _≤(univ.filter (fun g => w0 (A (s.max' hs)) (σ (A (s.max' hs)) (s.max' hs))≤
      w0 (A (s.max' hs)) g)).card:=card_le_card fun g hg => by
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hg
    exact mem_filter.mpr ⟨mem_univ _,hσ _ (mem_Iic.mp hq)⟩
   _≤_:=card_le_card (subset_biUnion_of_mem
    (fun r:Fin m => univ.filter fun g => w0 (A r) (σ (A r) r)≤ w0 (A r) g) (max'_mem s hs))
 let e:=(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)).trans eG
 refine ⟨fun g => A (e.symm g),fun i => ?_⟩
 have hi:=hval i
 rw [ha,sum_filter] at hi
 rw [← Equiv.sum_comp e]
 simp only [Equiv.symm_apply_apply]
 refine hi.trans (sum_le_sum fun r _ => ?_)
 by_cases hr:A r= i
 ·have ht:=(mem_filter.mp (hf r)).2
  rw [hr] at ht
  simp only [hr,if_true]
  change cutValue d (w0 i (σ i r))≤ cutValue d (w0 i (f r))
  unfold cutValue
  have hz:0≤ w0 i (f r):=hw _ _
  split_ifs <;> linarith
 ·simp [hr]
end MM
namespace MM
open Finset
variable [G₀:z1154] {ι:Type} [DecidableEq ι] {m:ℕ}
 {w:z9 ι (Fin m)} {α:ι→ ℝ}
 {A F D:Finset ι} {U V T:Finset (Fin m)} {b f c:z13 ι (Fin m)}
 {i:ι} {n p:ℕ} {C:Type} [DecidableEq C]
lemma z536.certify (h:z536.{0} C w i A U)
  (hi:i∈A) (hα:α i=1) (hb:z124 w α A U) :
  z130.{0} C w i A U:=by
 obtain ⟨Id,o,W,v,hW,hc,hv,hp,he⟩:=h
 letI:=o
 exact z130.z1025 W v w α i A U hi hα hW hc hv hp hb he
end MM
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
variable [G₀:z1154]
def Stable {ι:Type} [DecidableEq ι] {m:ℕ}
  (w:z9 ι (Fin m)) (α:ι→ ℝ):Prop:=
 ∀ {A B:Finset ι} {U V:Finset (Fin m)} {b c:z13 ι (Fin m)},
  ∀ step:z19 w α A U b B V c,
  ∀ i,i∈A→ step.chosen≠i→ ∀ (C:Type) [DecidableEq C],
  (¬z124 w α A U→ z116 w α A U→
   z252.{0} C w i A U→ z252.{0} C w i B V)∧
  (z130.{0} C w i A U→ z130.{0} C w i B V)
end MM

-- StageTwoHighPrefix
section
universe u v s
namespace MM
variable [G₀:z1154]
variable {C:Type} {ι:Type} [DecidableEq C] [DecidableEq ι] {m:ℕ}
theorem z167.z1675
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A finalA:Finset ι} {U finalU:Finset (Fin m)}
  {b finalB:z13 ι (Fin m)} {n:ℕ}
  (hSt:Stable w α) (run:z167 w α A U b finalA finalU finalB n)
  (i:ι) (hi:i∈A) (hα:α i=1) (ho:z14 w)
  (hn:∀a∈A,∀g∈U,0≤w.weight a g) (history:z116 w α A U)
  (h:z252.{0} C w i A U) :
  (i∉finalA∧(7/9:ℝ)≤w.toValuation.val i (finalB i))∨
   (i∈finalA∧z116 w α finalA finalU∧
    z252.{0} C w i finalA finalU):=by
 induction run with
 | nil => exact Or.inr ⟨hi,history,h⟩
 | @cons A U b nextA nextU nextB finalA finalU finalB n step before rest ih =>
  by_cases he:step.chosen=i
  ·have hi':i∉nextA:=he ▸ step.z295
   refine Or.inl ⟨fun hf => hi' (rest.toRealExecution.z194 hf),?_⟩
   rw [rest.toRealExecution.z297 hi']
   simpa only [he,hα,mul_one] using! step.z306
  ·have hNext:=(hSt step i hi he C).1 before history h
   have hA:nextA⊆A:=by rw [step.next_active]; exact Finset.erase_subset _ _
   have hU:nextU⊆U:=by rw [step.next_goods]; exact Finset.sdiff_subset
   exact ih (by rw [step.next_active]; exact Finset.mem_erase.mpr ⟨Ne.symm he,hi⟩)
    (fun a ha g hg => hn a (hA ha) g (hU hg))
    (history.mono hA hU ho hn) hNext
theorem z167.z1659
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A finalA:Finset ι} {U finalU:Finset (Fin m)}
  {b finalB:z13 ι (Fin m)} {n:ℕ}
  (hSt:Stable w α) (run:z167 w α A U b finalA finalU finalB n)
  (i:ι) (hi:i∈finalA) (hα:α i=1) (ho:z14 w)
  (hn:∀a∈A,∀g∈U,0≤w.weight a g) (history:z116 w α A U)
  (h:z252.{0} C w i A U) :
  z116 w α finalA finalU∧z252.{0} C w i finalA finalU:=by
 rcases run.z1675 hSt i (run.toRealExecution.z194 hi) hα ho hn history h with
  ⟨hnot,_⟩ | ⟨_,hHistory,hCert⟩
 ·exact (hnot hi).elim
 ·exact ⟨hHistory,hCert⟩
-- StageTwoHighPrefixInitialClosure
end MM
end
section
namespace MM
variable [G₀:z1154]
variable {ι:Type} [DecidableEq ι] {m:ℕ}
variable [hsmall:Fact ((m:ℝ)*G₀.eps < 2/9)]
theorem z167.z1415
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A finalA:Finset ι} {U finalU:Finset (Fin m)}
  {b finalB:z13 ι (Fin m)} {n:ℕ}
  (hSt:Stable w α) (run:z167 w α A U b finalA finalU finalB n)
  (i:ι) (hi:i∈finalA) (hα:α i=1) (ho:z14 w)
  (hn:∀a∈A,∀g∈U,0≤w.weight a g)
  (h:z206 w i A U) :
  z206 w i finalA finalU∨
   (z116 w α finalA finalU∧z252.{0} ι w i finalA finalU):=by
 rcases run.z1429 i hi hα ho hn h with hInitial |
  ⟨midA,midU,midB,p,q,pre,_,_,history,hCert,rest,_⟩
 ·exact Or.inl hInitial
 ·have hnMid:∀a∈midA,∀g∈midU,0≤w.weight a g:=
   fun a ha g hg => hn a (pre.real.z194 ha) g (pre.real.z555 hg)
  exact Or.inr (rest.z1659 hSt i hi hα ho hnMid history hCert)
-- StageTwoHighPrefixInitialBag
theorem z167.z494
  {w:z9 ι (Fin m)} {α:ι→ ℝ}
  {A finalA:Finset ι} {U finalU:Finset (Fin m)}
  {b finalB:z13 ι (Fin m)} {n:ℕ}
  (hSt:Stable w α) (run:z167 w α A U b finalA finalU finalB n)
  (i:ι) (hi:i∈finalA) (hα:α i=1) (ho:z14 w)
  (hn:∀a∈A,∀g∈U,0≤w.weight a g)
  (h:z206 w i A U) (hb:z124 w α finalA finalU) :
  z861.{0} ι w i finalA finalU:=by
 rcases run.z1415 hSt i hi hα ho hn h with hI | ⟨_,hS⟩
 ·have hnFinal:∀a∈finalA,∀g∈finalU,0≤w.weight a g:=
   fun a ha g hg => hn a (run.toRealExecution.z194 ha) g (run.toRealExecution.z555 hg)
  exact Or.inl (hI.z1329 i hi hα ho hnFinal hb)
 ·exact hS.z494
-- Bound
end MM
end
namespace MM
open Finset
variable [G₀:z1154]
variable {ι:Type} [DecidableEq ι] {m:ℕ}
 {w:z9 ι (Fin m)} {α:ι→ ℝ}
 {A F:Finset ι} {U V:Finset (Fin m)} {b f:z13 ι (Fin m)}
 {i:ι} {n:ℕ} {C:Type} [DecidableEq C]
theorem z97.z1549 (hSt:Stable w α) (run:z97 w α A U b F V f n)
  (hi:i∈F) (hα:α i=1) (ho:z14 w)
  (hn:∀ g,0≤ w.weight i g) (hc:z130.{0} C w i A U) :
  z130.{0} C w i F V:=by
 induction run with
 | nil => exact hc
 | cons step rest ih =>
  have hi':=rest.z194 hi
  rw [step.next_active,mem_erase] at hi'
  exact ih hi ((hSt step i hi'.2 (Ne.symm hi'.1) C).2 hc)
-- Finish
end MM
namespace MM
open Finset
variable [G₀:z1154] {ι:Type} [DecidableEq ι] {m:ℕ}
 {w:z9 ι (Fin m)} {α:ι→ ℝ}
 {A F D:Finset ι} {U V T:Finset (Fin m)} {b f c:z13 ι (Fin m)}
 {i:ι} {n p:ℕ} {C:Type} [DecidableEq C]
variable [hsmall:Fact ((m:ℝ)*G₀.eps < 2/9)]
lemma z97.bag_cert (hSt:Stable w α) (run:z97 w α A U b F V f n)
  (hi:i∈F) (hα:α i=1) (ho:z14 w) (hn:∀ a g,0≤ w.weight a g)
  (hw:z206 w i A U) (hb:z124 w α F V) :
  ∃ (J:Type) (_:DecidableEq J),z130.{0} J w i F V:=by
 have mid {A' U' b' p'} (pre:z167 w α A U b A' U' b' p')
   (hi':i∈A') (hbag:z124 w α A' U') :
   ∃ (J:Type) (_:DecidableEq J),z130.{0} J w i A' U':=by
  rcases pre.z494 hSt i hi' hα ho (fun a _ g _ => hn a g) hw hbag with
   h | ⟨k,h⟩ | h
  ·exact ⟨ι,inferInstance,h.certify hi' hα hbag⟩
  ·exact ⟨Fin k,inferInstance,h.certify hi' hα hbag⟩
  ·exact ⟨ι,inferInstance,Or.inr (Or.inl h)⟩
 rcases run.z1330 with pre | ⟨_,_,_,_,_,pre,hbag,rest,_⟩
 ·exact mid pre hi hb
 ·obtain ⟨J,j,h⟩:=mid pre (rest.z194 hi) hbag
  exact ⟨J,j,rest.z1549 hSt hi hα ho (hn i) h⟩
lemma z97.z1351 {d:ℝ} (hSt:Stable w (fun _ => 1)) (run:z97 w (fun _ => 1) D T c F V f n)
  (ht:z864 w (fun _ => 1) F V)
  (pre:z97 w (fun _ => 1) A U b D T c p) (hi:i∈D)
  (ho:z14 w) (hn:∀ a g,0≤ w.weight a g)
  (hw:z206 w i A U) (hd:0 < d) (hm:m*d < G₀.eps) :
  7/9 - 4*d≤∑ g∈f i,cutValue d (w.weight i g):=by
 induction run generalizing p with
 | nil =>
  rcases ht with ht|ht
  ·simp [ht] at hi
  obtain ⟨J,j,h⟩:=pre.bag_cert hSt hi rfl ho hn hw ht.z742
  exact (h.z283 w _ i _ _ hi rfl (fun g _ => hn i g) ht).elim
 | cons step rest ih =>
  by_cases he:step.chosen= i
  ·subst i
   rw [rest.z297 step.z295,step.z883]
   apply z1720 ho (hn _) hd hm step.selection
   intro hb h3
   obtain ⟨J,j,h⟩:=pre.bag_cert hSt hi rfl ho hn hw hb
   exact h.z642 hi rfl (fun g _ => hn _ g) hb h3
  ·apply ih ht (pre.append (.cons step (.nil _ _ _)))
   rw [step.next_active]
   exact mem_erase.mpr ⟨Ne.symm he,hi⟩
end MM
namespace MM
open Finset
variable [G₀:z1154] {ι:Type} [DecidableEq ι] {m:ℕ}
 {w:z9 ι (Fin m)} {α:ι→ ℝ}
 {A F D:Finset ι} {U V T:Finset (Fin m)} {b f c:z13 ι (Fin m)}
 {i:ι} {n p:ℕ} {C:Type} [DecidableEq C]
variable [hsmall:Fact ((m:ℝ)*G₀.eps < 2/9)]
open z1
lemma z1499 [Fintype ι] [Nonempty ι] {d:ℝ} (hSt:Stable w (fun _ => 1)) (hd:0 < d) (hm:m*d < G₀.eps)
  (ho:z14 w) (hn:∀ i g,0≤ w.weight i g)
  (hp:∀ i,∃ P:z13 ι (Fin m),IsAllocation univ P∧
   ∀ j,1≤∑ g∈P j,w.weight i g) :
  ∃ X:z13 ι (Fin m),IsAllocation univ X∧
   ∀ i,7/9 - 4*d≤∑ g∈X i,cutValue d (w.weight i g):=by
 obtain ⟨F,V,f,n,⟨run,ht⟩,_⟩:=z544 w (fun _ => 1) univ univ
  (fun _ => ∅) (fun a _ g _ => hn a g)
 obtain ⟨X,hX,sub⟩:=run.z739
 refine ⟨X,hX,fun i => ?_⟩
 obtain ⟨P,hP,hval⟩:=hp i
 have hw:z206 w i univ univ:=by
  refine ⟨Fin m,inferInstance,z266 P hP,w.weight i,
   z1027 P hP _ (hn i) hval,?_,
   z1505 P hP w i ho (hn i),rfl,rfl⟩
  rw [card_univ]
  exact z1506 P hP _ (hn i) hval
 exact (run.z1351 hSt ht (.nil _ _ _) (mem_univ i) ho hn hw hd hm).trans
  (sum_le_sum_of_subset_of_nonneg (sub i) (fun g _ _ => cut_nn (hn i g)))
end MM
namespace MM
theorem allFromRules :
 ∀ n:ℕ,0 < n→ ∀ (G:Type) [Fintype G],
 (∀ (m:ℕ) (eps:ℝ),0 < eps→ eps < 1/27→
 ∀ (w:Fin n→ Fin m→ ℝ),(∀ i,Antitone (w i))→ (∀ i g,0≤ w i g)→
 ∀ (C:Type) [DecidableEq C] (A:Finset (Fin n)) (U:Finset (Fin m)) (i a:Fin n) (r:List ℕ),i∈A→ a≠i→
 (rankedMoves n m w A U).choose a r→
 let k:=A.card
 let L:=U.sort (·≤·)
 let V:=U \ (r.filterMap (fun j => L[j]?)).toFinset
 let l:=(A.erase a).card
 let X:=(phases eps C k (w i) U).choose
 let Y:=(phases eps C l (w i) V).choose
 ((phaseTests w A U).choose 0→ (phaseTests w A U).choose 1→ X 5→ Y 5)∧(X 6→ Y 6))→
 ∃ d:ℝ,0 < d∧6*d < 1∧
  ∀ w:Fin n→ G→ ℝ,(∀ i g,0≤ w i g)→
  (∀ i,∃ b:G→ Fin n,∀ k,1≤∑ g,if b g= k then w i g else 0)→
  ∃ a:G→ Fin n,∀ i,7/9 - 4*d≤
   ∑ g,if a g= i then (if w i g≤ d then 0 else w i g) else 0:=by
 intro n hn G hG moveLaw
 letI:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
 let m:=Fintype.card G
 have hm:(0:ℝ)≤ m:=by positivity
 let eps:ℝ:=1/(30+30*m)
 have he:0 < eps:=by unfold eps; positivity
 have hes:eps < 1/27:=by
  unfold eps
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith
 have her:m*eps < 2/9:=by
  unfold eps
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith
 letI inst:z1154:=⟨eps,he,hes⟩
 letI:Fact ((m:ℝ)*inst.eps < 2/9):=⟨her⟩
 let d:=eps/(m+1)
 have hd:0 < d:=by unfold d; positivity
 have hd':m*d < eps:=by
  unfold d
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith
 have hde:d≤ eps:=by
  unfold d
  rw [div_le_iff₀ (by positivity)]
  nlinarith
 refine ⟨d,hd,by linarith,z1631 n m d ?_ G (Fintype.equivFin G).symm⟩
 intro w ho hw hp
 apply z1499 _ hd hd' ho hw hp
 intro A B U V b c step i hi hne C dc
 obtain ⟨a,r,move,rfl,rfl,rfl⟩:=step
 have ch:=(choices w A U a r).mpr move
 have q:=moveLaw m eps he hes w.weight (fun i _ _ h => ho i _ _ h) hw C A U i a r hi hne ch
 constructor
 ·intro hb hh hS
  exact phaseFive.mp (q.1 (beforeEq.mpr hb) (historyEq.mpr hh) (phaseFive.mpr hS))
 ·intro hE
  exact phaseSix.mp (q.2 (phaseSix.mpr hE))
end MM


theorem OMA.solution : OMA.R_g_mms_universal_constant_R2_H2_R1.H3 := MM.allFromRules
