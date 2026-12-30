import FormalConjectures.ErdosProblems.«838»
import Mathlib
/-
JSP-000694 / Erdős Problem #838 — Lean 4 Formalization

Copyright 2026 Qin Zhao (Drag0ndddd1118)
Licensed under the Apache License, Version 2.0 (see LICENSE).

Mathematical solution reference:
- Will Howe (H0W4RD-dev), Grant Huffman (Ghuffy1), Jensen Kohlmeyer (JENW1N),
  and Liam Kruer (lkruer),
  "The minimum number of convex subsets of a planar point set",
  Version 1, 12 December 2026.
  Source: https://github.com/Ghuffy1/erdos-838
  Pinned commit: 8021edaff518f9d24e28f163fb4a5e6ed8c9c44e
  TheJustinSunPrize/awards PR: https://github.com/TheJustinSunPrize/awards/pull/5771

Prior results cited in the mathematical manuscript:
- C. Davis, "Counting chains improves the lower bound in the Erdős–Hammer problem",
  Theorem 1, 11 December 2026.
- Y. Hu, G. Shao, and G. Shen, "A new upper bound for the Erdős–Szekeres conjecture",
  arXiv:2611.29344v4 (2026).
- I. Csiszár, J. Körner, L. Lovász, K. Marton, and G. Simonyi,
  "Entropy splitting for antiblocking corners and perfect graphs",
  Combinatorica 10 (1990), 27–40.

Third-party statement definitions:
- FormalConjectures/ErdosProblems/838.lean
- FormalConjecturesForMathlib/Geometry/2d.lean
- FormalConjecturesForMathlib/Data/Set/Triplewise.lean
  Source: https://github.com/google-deepmind/formal-conjectures
  Authors: The Formal Conjectures Authors
  License: Apache License, Version 2.0

Adapted for part ii. Modules merged, proofs abridged, original definitions imported.
https://github.com/Drag0ndddd1118/jsp-000694-formalization
https://www.apache.org/licenses/LICENSE-2.0
-/
noncomputable section
section
open Real Finset
open scoped EuclideanGeometry Finset
open Filter Asymptotics EuclideanGeometry
namespace Erdos838
lemma aX (P:Finset ℝ²):
  numConvexSubsets P=
   open scoped Classical in
   (P.powerset.filter (fun S:Finset ℝ² ↦ConvexIndep (S:Set ℝ²))).card:=by
 classical
 unfold numConvexSubsets
 have a:
   {S:Finset ℝ²|S⊆ P∧ConvexIndep (S:Set ℝ²)}=
    ((P.powerset.filter (fun S↦ConvexIndep (S:Set ℝ²)):Finset (Finset ℝ²)):
     Set (Finset ℝ²)):=by
  ext S
  simp [Finset.mem_powerset]
 rw [a,Set.ncard_coe_finset]
def ad (p q r:ℝ²):ℝ:=
 (q 0- p 0)*(r 1- p 1)- (q 1- p 1)*(r 0- p 0)
lemma aO {p q r:ℝ²} (h:Collinear ℝ ({p,q,r}:Set ℝ²)):
  ad p q r=0:=by
 rw [collinear_iff_exists_forall_eq_smul_vadd] at h
 obtain ⟨p0,v,hv⟩:=h
 obtain ⟨tp,a⟩:=hv p (by simp)
 obtain ⟨tq,c⟩:=hv q (by simp)
 obtain ⟨tr,d⟩:=hv r (by simp)
 have e:p 0=tp*v 0+p0 0:=by simpa [vadd_eq_add] using congrArg (fun w:ℝ² ↦w 0) a
 have g:p 1=tp*v 1+p0 1:=by simpa [vadd_eq_add] using congrArg (fun w:ℝ² ↦w 1) a
 have i:q 0=tq*v 0+p0 0:=by simpa [vadd_eq_add] using congrArg (fun w:ℝ² ↦w 0) c
 have k:q 1=tq*v 1+p0 1:=by simpa [vadd_eq_add] using congrArg (fun w:ℝ² ↦w 1) c
 have l:r 0=tr*v 0+p0 0:=by simpa [vadd_eq_add] using congrArg (fun w:ℝ² ↦w 0) d
 have m:r 1=tr*v 1+p0 1:=by simpa [vadd_eq_add] using congrArg (fun w:ℝ² ↦w 1) d
 unfold ad
 rw [e,g,i,k,l,m]
 ring
lemma cK {p q r:ℝ²} (h:ad p q r≠0):
  ¬ Collinear ℝ ({p,q,r}:Set ℝ²):=
 fun hc↦h (aO hc)
def a8 (t:ℝ):ℝ²:=
 WithLp.equiv 2 (Fin 2→ℝ)|>.symm ![t,t^2]
@[simp] lemma bV (t:ℝ):a8 t 0=t:=rfl
@[simp] lemma cT (t:ℝ):a8 t 1=t^2:=rfl
lemma cS:Function.Injective a8:=by
 intro a b h
 have:=congrArg (fun p:ℝ² ↦p 0) h
 simpa using this
lemma cQ (a b c:ℝ):
  ad (a8 a) (a8 b) (a8 c)=
   (b- a)*(c- a)*(c- b):=by
 unfold ad
 simp only [bV,cT]
 ring
def au (n:ℕ):Finset ℝ²:=
 (Finset.range n).image (fun i:ℕ↦a8 (i:ℝ))
lemma a0 (n:ℕ):(au n).card=n:=by
 unfold au
 rw [card_image_of_injective]
 ·simp
 ·intro a b h
  exact Nat.cast_injective (cS h)
lemma bm (n:ℕ):NonTrilinear (au n:Set ℝ²):=by
 intro x hx y hy z hz i l k
 simp only [au,Finset.mem_coe,Finset.mem_image,Finset.mem_range] at hx hy hz
 obtain ⟨a,_,rfl⟩:=hx
 obtain ⟨b,_,rfl⟩:=hy
 obtain ⟨c,_,rfl⟩:=hz
 have d:(a:ℝ)≠(b:ℝ):=fun h↦i (by rw [h])
 have g:(b:ℝ)≠(c:ℝ):=fun h↦l (by rw [h])
 have e:(a:ℝ)≠(c:ℝ):=fun h↦k (by rw [h])
 apply cK
 rw [cQ]
 exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr d.symm) (sub_ne_zero.mpr e.symm))
  (sub_ne_zero.mpr g.symm)
lemma bM (n:ℕ):
  {m:ℕ| ∃ P:Finset ℝ²,P.card=n∧NonTrilinear (P:Set ℝ²)∧
   numConvexSubsets P=m}.Nonempty:=
 ⟨numConvexSubsets (au n),au n,a0 n,
  bm n,rfl⟩
lemma ch {S:Finset ℝ²} (g:S.card≤2):
  ConvexIndep (S:Set ℝ²):=by
 intro a ha c
 have e:(S.erase a).card≤1:=by
  have:=card_erase_of_mem ha
  omega
 have d:(S:Set ℝ²) \ {a}=((S.erase a:Finset ℝ²):Set ℝ²):=by
  ext x; simp [and_comm]
 rw [d] at c
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp e with h0|h1
 ·rw [card_eq_zero.mp h0] at c
  simp [convexHull_empty] at c
 ·obtain ⟨b,hb⟩:=card_eq_one.mp h1
  rw [hb] at c
  simp only [coe_singleton,convexHull_singleton,Set.mem_singleton_iff] at c
  have:b∈ S.erase a:=by rw [hb]; simp
  exact (Finset.mem_erase.mp this).1 c.symm
lemma bS (n:ℕ):1≤ f n:=by
 classical
 obtain ⟨P,_,_,hm⟩:=Nat.sInf_mem (bM n)
 rw [f, ← hm,aX]
 refine card_pos.mpr ⟨∅, ?_⟩
 simp [ConvexIndep]
end Erdos838
end
section
open Real Finset
open scoped EuclideanGeometry Finset
open EuclideanGeometry Finset
namespace Erdos838
lemma cR (p q:ℝ²):ad p q q=0:=by
 unfold ad; ring
lemma a7 (p q:ℝ²):ad p q p=0:=by
 unfold ad; ring
lemma cN {p q:ℝ²} {ι:Type*} (s:Finset ι) (w:ι→ℝ) (z:ι→ℝ²)
  (a: ∑ i∈ s,w i=1):
  ad p q (∑ i∈ s,w i • z i)= ∑ i∈ s,w i*ad p q (z i):=by
 unfold ad
 have h0:(∑ i∈ s,w i • z i) 0= ∑ i∈ s,w i*z i 0:=by
  change (WithLp.ofLp (∑ i∈ s,w i • z i)) 0= ∑ i∈ s,w i*z i 0
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  simp [PiLp.smul_apply]
 have h1:(∑ i∈ s,w i • z i) 1= ∑ i∈ s,w i*z i 1:=by
  change (WithLp.ofLp (∑ i∈ s,w i • z i)) 1= ∑ i∈ s,w i*z i 1
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  simp [PiLp.smul_apply]
 rw [h0,h1]
 have c:p 0= ∑ i∈ s,w i*p 0:=by rw [← sum_mul,a,one_mul]
 have d:p 1= ∑ i∈ s,w i*p 1:=by rw [← sum_mul,a,one_mul]
 conv_lhs=>
  arg 1; arg 2; arg 2; rw [d]
 conv_lhs=>
  arg 2; arg 2; arg 2; rw [c]
 rw [← sum_sub_distrib, ← sum_sub_distrib,mul_sum,mul_sum,
  ← sum_sub_distrib]
 refine sum_congr rfl fun i _↦by ring
lemma cO {p q a:ℝ²} {S:Set ℝ²}
  (h: ∀ z∈ S,0≤ ad p q z) (ha:a∈ convexHull ℝ S):
  0≤ ad p q a:=by
 rw [_root_.convexHull_eq] at ha
 obtain ⟨ι,t,w,z,d,c,e,rfl⟩:=ha
 rw [centerMass_eq_of_sum_1 _ _ c,cN t w z c]
 exact sum_nonneg fun i hi↦mul_nonneg (d i hi) (h (z i) (e i hi))
lemma cP {p q a:ℝ²} {S:Set ℝ²}
  (h: ∀ z∈ S,ad p q z≤0) (ha:a∈ convexHull ℝ S):
  ad p q a≤0:=by
 have h': ∀ z∈ S,0≤ ad q p z:=fun z hz↦by
  have:ad q p z= -ad p q z:=by unfold ad; ring
  linarith [h z hz]
 have:=cO h' ha
 have c:ad q p a= -ad p q a:=by unfold ad; ring
 linarith
def aW (x y:ℝ):ℝ²:=
 (WithLp.equiv 2 (Fin 2→ℝ)).symm ![x,y]
@[simp] lemma aH (x y:ℝ):aW x y 0=x:=rfl
@[simp] lemma aQ (x y:ℝ):aW x y 1=y:=rfl
lemma aw {p q:ℝ²} (h0:p 0=q 0) (h1:p 1=q 1):p=q:=by
 ext i
 fin_cases i
 ·exact h0
 ·exact h1
lemma aD {p q r:ℝ²} (h:ad p q r=0):
  Collinear ℝ ({p,q,r}:Set ℝ²):=by
 rw [collinear_iff_exists_forall_eq_smul_vadd]
 by_cases c:p=q
 ·subst c
  refine ⟨p,r- p, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl
  ·exact ⟨0,by simp⟩
  ·exact ⟨0,by simp⟩
  ·exact ⟨1,by simp [vadd_eq_add]⟩
 ·refine ⟨p,q- p, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|hx
  ·exact ⟨0,by simp⟩
  ·exact ⟨1,by simp [vadd_eq_add]⟩
  ·subst hx
   by_cases hdx:q 0- p 0≠0
   ·refine ⟨(x 0- p 0)/(q 0- p 0), ?_⟩
    apply aw
    ·simp only [vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
     field_simp [hdx]; ring
    ·simp only [vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
     unfold ad at h
     field_simp [hdx]; linarith
   ·push Not at hdx
    have a:q 1- p 1≠0:=by
     intro h0; apply c; apply aw<;> linarith
    refine ⟨(x 1- p 1)/(q 1- p 1), ?_⟩
    apply aw
    ·simp only [vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
     unfold ad at h
     field_simp [a]; linarith
    ·simp only [vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
     field_simp [a]; ring
def ak (P:Finset ℝ²):Prop:=
 ∀ p∈ P, ∀ q∈ P,p 0=q 0→ p=q
def slope (p q:ℝ²):ℝ:=
 (q 1- p 1)/(q 0- p 0)
lemma bb {p q r:ℝ²} (a:p 0< q 0) (c:q 0< r 0):
  ad p q r=(q 0- p 0)*(r 0- q 0)*(slope q r- slope p q):=by
 unfold ad slope
 have h1:q 0- p 0≠0:=by linarith
 have h2:r 0- q 0≠0:=by linarith
 field_simp [h1,h2]
 ring
lemma ar {p q r:ℝ²} (a:p 0< q 0) (c:q 0< r 0):
  ad p q r<0↔slope q r< slope p q:=by
 rw [bb a c]
 have d:0<(q 0- p 0)*(r 0- q 0):=mul_pos (sub_pos.mpr a) (sub_pos.mpr c)
 constructor
 ·intro h; nlinarith
 ·intro h; nlinarith
lemma aU {p q r:ℝ²} (a:p 0< q 0) (c:q 0< r 0):
  0< ad p q r↔slope p q< slope q r:=by
 rw [bb a c]
 have d:0<(q 0- p 0)*(r 0- q 0):=mul_pos (sub_pos.mpr a) (sub_pos.mpr c)
 constructor
 ·intro h; nlinarith
 ·intro h; nlinarith
lemma a9 {p q r:ℝ²} (a:p 0< q 0) (c:q 0< r 0)
  (h:ad p q r<0):
  slope q r< slope p r∧slope p r< slope p q:=by
 have h1:slope q r< slope p q:=(ar a c).mp h
 have e:0< q 0- p 0:=sub_pos.mpr a
 have g:0< r 0- q 0:=sub_pos.mpr c
 have hd:0< r 0- p 0:=by linarith
 have d:slope p r=
   ((q 0- p 0)*slope p q+(r 0- q 0)*slope q r)/(r 0- p 0):=by
  unfold slope
  field_simp [e.ne',g.ne',hd.ne']
  ring
 rw [d]
 constructor
 ·rw [lt_div_iff₀ hd]; nlinarith
 ·rw [div_lt_iff₀ hd]; nlinarith
lemma bn {p q r:ℝ²} (a:p 0< q 0) (c:q 0< r 0)
  (h:0< ad p q r):
  slope p q< slope p r∧slope p r< slope q r:=by
 have h1:slope p q< slope q r:=(aU a c).mp h
 have e:0< q 0- p 0:=sub_pos.mpr a
 have g:0< r 0- q 0:=sub_pos.mpr c
 have hd:0< r 0- p 0:=by linarith
 have d:slope p r=
   ((q 0- p 0)*slope p q+(r 0- q 0)*slope q r)/(r 0- p 0):=by
  unfold slope
  field_simp [e.ne',g.ne',hd.ne']
  ring
 rw [d]
 constructor
 ·rw [lt_div_iff₀ hd]; nlinarith
 ·rw [div_lt_iff₀ hd]; nlinarith
def av (t:ℝ):ℝ² ≃ₗ[ℝ] ℝ² where
 toFun p:=aW (p 0+t*p 1) (p 1)
 invFun p:=aW (p 0- t*p 1) (p 1)
 left_inv p:=by apply aw<;> simp
 right_inv p:=by apply aw<;> simp
 map_add' p q:=by apply aw<;> simp<;> ring
 map_smul' c p:=by apply aw<;> simp<;> ring
lemma bX (t:ℝ) (p q r:ℝ²):
  ad (av t p) (av t q) (av t r)=ad p q r:=by
 unfold ad av
 simp only [LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,aH,aQ]
 ring
lemma bW (t:ℝ) (S:Set ℝ²):
  ConvexIndep (av t '' S)↔ConvexIndep S:=by
 let L:ℝ² →ₗ[ℝ] ℝ²:=(av t).toLinearMap
 have g:Function.Injective L:=(av t).injective
 have v:(av t:ℝ² →ℝ²)=(L:ℝ² →ℝ²):=rfl
 constructor
 ·intro h a ha d
  apply h (L a) ⟨a,ha,rfl⟩
  have e:L '' (S \ {a})=(L '' S) \ {L a}:=by
   ext x; constructor
   ·rintro ⟨y,⟨k,o⟩,rfl⟩
    exact ⟨⟨y,k,rfl⟩,fun c↦o (g c)⟩
   ·rintro ⟨⟨y,k,rfl⟩,i⟩
    exact ⟨y,⟨k,fun c↦i (by simp [Set.mem_singleton_iff.mp c])⟩,rfl⟩
  change L a∈ convexHull ℝ ((L '' S) \ {L a})
  rw [← e, ← LinearMap.image_convexHull]
  exact ⟨a,d,rfl⟩
 ·intro h x hx d
  obtain ⟨a,ha,rfl⟩:=hx
  apply h a ha
  have e:L '' (S \ {a})=(L '' S) \ {L a}:=by
   ext y; constructor
   ·rintro ⟨z,⟨l,q⟩,rfl⟩
    exact ⟨⟨z,l,rfl⟩,fun c↦q (g c)⟩
   ·rintro ⟨⟨z,l,rfl⟩,i⟩
    exact ⟨z,⟨l,fun c↦i (by simp [Set.mem_singleton_iff.mp c])⟩,rfl⟩
  change L a∈ convexHull ℝ ((L '' S) \ {L a}) at d
  rw [← e, ← LinearMap.image_convexHull] at d
  obtain ⟨b,hb,m⟩:=d
  have:b=a:=g m
  exact this ▸ hb
lemma cV (t:ℝ) (A:Set ℝ²):
  NonTrilinear (av t '' A)↔NonTrilinear A:=by
 have a:Function.Injective (av t):=(av t).injective
 constructor
 ·intro h x hx y hy z hz c g d hc
  apply h ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
   (fun e↦c (a e)) (fun e↦g (a e)) (fun e↦d (a e))
  exact aD (by rw [bX]; exact aO hc)
 ·intro h x hx y hy z hz c g d hc
  obtain ⟨x',i,rfl⟩:=hx
  obtain ⟨y',k,rfl⟩:=hy
  obtain ⟨z',l,rfl⟩:=hz
  apply h i k l (fun e↦c (by rw [e])) (fun e↦g (by rw [e]))
   (fun e↦d (by rw [e]))
  exact aD (by rw [← bX t]; exact aO hc)
lemma cv (P:Finset ℝ²):
  ∃ t:ℝ,ak (P.image (av t)):=by
 classical
 let bad:Finset ℝ:=(P.offDiag).image fun pq↦
  if pq.1 1=pq.2 1 then 0 else-(pq.1 0- pq.2 0)/(pq.1 1- pq.2 1)
 obtain ⟨t,ht⟩:=Infinite.exists_notMem_finset bad
 refine ⟨t, ?_⟩
 intro a ha b hb c
 simp only [Finset.mem_image] at ha hb
 obtain ⟨p,hp,rfl⟩:=ha
 obtain ⟨q,hq,rfl⟩:=hb
 by_contra h
 have d:p≠q:=fun e↦h (by rw [e])
 simp only [av,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,aH] at c
 by_cases hy:p 1=q 1
 ·have hx:p 0=q 0:=by rw [hy] at c; linarith
  exact d (aw hx hy)
 ·have g:p 1- q 1≠0:=sub_ne_zero.mpr hy
  have i:t= -(p 0- q 0)/(p 1- q 1):=by
   field_simp [g]; linarith
  apply ht
  rw [i]
  exact Finset.mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,d⟩,by simp [hy]⟩
def ao (S:Finset ℝ²):Prop:=
 ∀ p∈ S, ∀ q∈ S, ∀ r∈ S,p 0< q 0→ q 0< r 0→ ad p q r<0
def aq (S:Finset ℝ²):Prop:=
 ∀ p∈ S, ∀ q∈ S, ∀ r∈ S,p 0< q 0→ q 0< r 0→0< ad p q r
def af (P:Finset ℝ²):ℕ:=
 open scoped Classical in
 (P.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧ao S)).card
def ag (P:Finset ℝ²):ℕ:=
 open scoped Classical in
 (P.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧aq S)).card
lemma aB {P:Finset ℝ²} (hP:P.Nonempty):1≤ af P:=by
 classical
 obtain ⟨p,hp⟩:=hP
 unfold af
 refine card_pos.mpr ⟨{p}, ?_⟩
 simp only [Finset.mem_filter,Finset.mem_powerset,Finset.singleton_subset_iff]
 refine ⟨hp,singleton_nonempty p, ?_⟩
 intro a ha b hb _ _ c _
 simp only [Finset.mem_singleton] at ha hb
 subst ha; subst hb; exact absurd c (lt_irrefl _)
lemma aM {P:Finset ℝ²} (hP:P.Nonempty):1≤ ag P:=by
 classical
 obtain ⟨p,hp⟩:=hP
 unfold ag
 refine card_pos.mpr ⟨{p}, ?_⟩
 simp only [Finset.mem_filter,Finset.mem_powerset,Finset.singleton_subset_iff]
 refine ⟨hp,singleton_nonempty p, ?_⟩
 intro a ha b hb _ _ c _
 simp only [Finset.mem_singleton] at ha hb
 subst ha; subst hb; exact absurd c (lt_irrefl _)
lemma bA {Q P:Finset ℝ²} (h:Q⊆ P):af Q≤ af P:=by
 classical
 unfold af
 refine card_le_card fun S hS↦ ?_
 simp only [Finset.mem_filter,Finset.mem_powerset] at hS ⊢
 exact ⟨hS.1.trans h,hS.2⟩
lemma bG {Q P:Finset ℝ²} (h:Q⊆ P):ag Q≤ ag P:=by
 classical
 unfold ag
 refine card_le_card fun S hS↦ ?_
 simp only [Finset.mem_filter,Finset.mem_powerset] at hS ⊢
 exact ⟨hS.1.trans h,hS.2⟩
def g (n:ℕ):ℕ:=
 sInf {m:ℕ| ∃ P:Finset ℝ²,P.card=n∧NonTrilinear (P:Set ℝ²)∧
  ak P∧af P*ag P=m}
lemma bt (n:ℕ):ak (au n):=by
 intro p hp q hq h0
 simp only [au,Finset.mem_image,Finset.mem_range] at hp hq
 obtain ⟨a,_,rfl⟩:=hp
 obtain ⟨b,_,rfl⟩:=hq
 simp only [bV] at h0
 rw [h0]
lemma bf (n:ℕ):
  {m:ℕ| ∃ P:Finset ℝ²,P.card=n∧NonTrilinear (P:Set ℝ²)∧
   ak P∧af P*ag P=m}.Nonempty:=
 ⟨af (au n)*ag (au n),
  au n,a0 n,bm n,
  bt n,rfl⟩
lemma ba {n:ℕ} {P:Finset ℝ²} (a:P.card=n)
  (hP:NonTrilinear (P:Set ℝ²)) (hdx:ak P):
  g n≤ af P*ag P:=
 Nat.sInf_le ⟨P,a,hP,hdx,rfl⟩
lemma aS {n:ℕ} (hn:1≤ n):1≤ g n:=by
 obtain ⟨P,c,_,_,hm⟩:=Nat.sInf_mem (bf n)
 rw [g, ← hm]
 have a:P.Nonempty:=card_pos.mp (by omega)
 exact Nat.mul_le_mul (aB a) (aM a)
lemma bO:Monotone g:=by
 intro m n i
 obtain ⟨P,h,hnt,hdx,hm⟩:=Nat.sInf_mem (bf n)
 obtain ⟨Q,a,c⟩:=exists_subset_card_eq (h ▸ i)
 have e:NonTrilinear (Q:Set ℝ²):=fun x hx y hy z hz↦
  hnt (Finset.mem_coe.mpr (a (Finset.mem_coe.mp hx)))
    (Finset.mem_coe.mpr (a (Finset.mem_coe.mp hy)))
    (Finset.mem_coe.mpr (a (Finset.mem_coe.mp hz)))
 have d:ak Q:=fun p hp q hq↦hdx p (a hp) q (a hq)
 calc g m≤ af Q*ag Q:=ba c e d
   _≤ af P*ag P:=Nat.mul_le_mul (bA a) (bG a)
   _=g n:=hm
lemma bB {S:Finset ℝ²} (hdx:ak S) (y:ao S):
  ConvexIndep (S:Set ℝ²):=by
 intro a ha l
 by_cases N:S.card≤2
 ·exact ch N a ha l
 let L:=S.filter (fun z↦z 0< a 0)
 let R:=S.filter (fun z↦a 0< z 0)
 have C: ∀ z∈(S:Set ℝ²) \ {a},z 0< a 0∨a 0< z 0:=by
  intro z ⟨V,W⟩
  rcases lt_trichotomy (z 0) (a 0) with h|h|h
  ·exact Or.inl h
  ·exact absurd (hdx z V a ha h) W
  ·exact Or.inr h
 by_cases hL:L.Nonempty
 ·by_cases hR:R.Nonempty
  ·obtain ⟨p,hp,P⟩:=exists_max_image L (fun z↦z 0) hL
   obtain ⟨q,hq,Q⟩:=exists_min_image R (fun z↦z 0) hR
   have m:p∈ S:=(Finset.mem_filter.mp hp).1
   have o:q∈ S:=(Finset.mem_filter.mp hq).1
   have D:p 0< a 0:=(Finset.mem_filter.mp hp).2
   have x:a 0< q 0:=(Finset.mem_filter.mp hq).2
   have di:0< ad p q a:=by
    have:=y p m a ha q o D x
    have dk:ad p q a= -ad p a q:=by unfold ad; ring
    linarith
   have O: ∀ z∈(S:Set ℝ²) \ {a},ad p q z≤0:=by
    intro z hz
    rcases C z hz with X|dh
    ·have T:z∈ L:=Finset.mem_filter.mpr ⟨hz.1,X⟩
     rcases eq_or_lt_of_le (P z T) with c|c
     ·have Y:z=p:=hdx z hz.1 p m c
      rw [Y,a7]
     ·have:=y z hz.1 p m q o c (D.trans x)
      have dj:ad p q z=ad z p q:=by unfold ad; ring
      linarith
    ·have U:z∈ R:=Finset.mem_filter.mpr ⟨hz.1,dh⟩
     rcases eq_or_lt_of_le (Q z U) with c|c
     ·have dg:z=q:=hdx z hz.1 q o c.symm
      rw [dg,cR]
     ·exact (y p m q o z hz.1 (D.trans x) c).le
   have:=cP O l
   linarith
  ·
   rw [not_nonempty_iff_eq_empty] at hR
   have K: ∀ z∈(S:Set ℝ²) \ {a},z 0< a 0:=by
    intro z hz
    rcases C z hz with h|h
    ·exact h
    ·have:z∈ R:=Finset.mem_filter.mpr ⟨hz.1,h⟩
     simp [hR] at this
   have v: ∀ z∈ convexHull ℝ ((S:Set ℝ²) \ {a}),z 0< a 0:=by
    intro z hz
    rw [_root_.convexHull_eq] at hz
    obtain ⟨ι,t,w,u,G,k,g,rfl⟩:=hz
    rw [centerMass_eq_of_sum_1 _ _ k]
    have h0:(∑ i∈ t,w i • u i) 0= ∑ i∈ t,w i*u i 0:=by
     change (WithLp.ofLp (∑ i∈ t,w i • u i)) 0= ∑ i∈ t,w i*u i 0
     rw [WithLp.ofLp_sum,Finset.sum_apply]
     simp [PiLp.smul_apply]
    rw [h0]
    have E: ∃ i∈ t,0< w i:=by
     by_contra d; push Not at d
     linarith [sum_nonpos d]
    obtain ⟨i0,e,I⟩:=E
    calc ∑ i∈ t,w i*u i 0
        < ∑ i∈ t,w i*a 0:=
          sum_lt_sum (fun i hi↦mul_le_mul_of_nonneg_left (K (u i) (g i hi)).le (G i hi))
            ⟨i0,e,mul_lt_mul_of_pos_left (K (u i0) (g i0 e)) I⟩
      _=a 0:=by rw [← sum_mul,k,one_mul]
   exact (lt_irrefl (a 0)) (v a l)
 ·
  rw [not_nonempty_iff_eq_empty] at hL
  have J: ∀ z∈(S:Set ℝ²) \ {a},a 0< z 0:=by
   intro z hz
   rcases C z hz with h|h
   ·have:z∈ L:=Finset.mem_filter.mpr ⟨hz.1,h⟩
    simp [hL] at this
   ·exact h
  have v: ∀ z∈ convexHull ℝ ((S:Set ℝ²) \ {a}),a 0< z 0:=by
   intro z hz
   rw [_root_.convexHull_eq] at hz
   obtain ⟨ι,t,w,u,G,k,g,rfl⟩:=hz
   rw [centerMass_eq_of_sum_1 _ _ k]
   have h0:(∑ i∈ t,w i • u i) 0= ∑ i∈ t,w i*u i 0:=by
    change (WithLp.ofLp (∑ i∈ t,w i • u i)) 0= ∑ i∈ t,w i*u i 0
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    simp [PiLp.smul_apply]
   rw [h0]
   have E: ∃ i∈ t,0< w i:=by
    by_contra d; push Not at d
    linarith [sum_nonpos d]
   obtain ⟨i0,e,I⟩:=E
   calc a 0= ∑ i∈ t,w i*a 0:=by rw [← sum_mul,k,one_mul]
     _< ∑ i∈ t,w i*u i 0:=
         sum_lt_sum (fun i hi↦mul_le_mul_of_nonneg_left (J (u i) (g i hi)).le (G i hi))
           ⟨i0,e,mul_lt_mul_of_pos_left (J (u i0) (g i0 e)) I⟩
  exact (lt_irrefl (a 0)) (v a l)
def aa:ℝ² ≃ₗ[ℝ] ℝ² where
 toFun p:=aW (p 0) (-p 1)
 invFun p:=aW (p 0) (-p 1)
 left_inv p:=by apply aw<;> simp
 right_inv p:=by apply aw<;> simp
 map_add' p q:=by apply aw<;> simp<;> ring
 map_smul' c p:=by apply aw<;> simp
lemma aV (p q r:ℝ²):
  ad (aa p) (aa q) (aa r)= -ad p q r:=by
 unfold ad aa
 simp only [LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,aH,aQ]
 ring
lemma aP {S:Finset ℝ²} (a:aq S):
  ao (S.image aa):=by
 intro p hp q hq r hr d g
 obtain ⟨p',c,rfl⟩:=Finset.mem_image.mp hp
 obtain ⟨q',e,rfl⟩:=Finset.mem_image.mp hq
 obtain ⟨r',h,rfl⟩:=Finset.mem_image.mp hr
 rw [aV]
 linarith [a p' c q' e r' h d g]
lemma aR {S:Finset ℝ²} (a:ao S):
  aq (S.image aa):=by
 intro p hp q hq r hr d g
 obtain ⟨p',c,rfl⟩:=Finset.mem_image.mp hp
 obtain ⟨q',e,rfl⟩:=Finset.mem_image.mp hq
 obtain ⟨r',h,rfl⟩:=Finset.mem_image.mp hr
 rw [aV]
 linarith [a p' c q' e r' h d g]
lemma b3 (S:Set ℝ²):
  ConvexIndep (aa '' S)↔ConvexIndep S:=by
 let L:ℝ² →ₗ[ℝ] ℝ²:=aa.toLinearMap
 have g:Function.Injective L:=aa.injective
 constructor
 ·intro h a ha c
  apply h (L a) ⟨a,ha,rfl⟩
  have d:L '' (S \ {a})=(L '' S) \ {L a}:=by
   ext x; constructor
   ·rintro ⟨y,⟨k,o⟩,rfl⟩; exact ⟨⟨y,k,rfl⟩,fun e↦o (g e)⟩
   ·rintro ⟨⟨y,k,rfl⟩,i⟩; exact ⟨y,⟨k,fun e↦i (by simp [Set.mem_singleton_iff.mp e])⟩,rfl⟩
  change L a∈ convexHull ℝ ((L '' S) \ {L a})
  rw [← d, ← LinearMap.image_convexHull]
  exact ⟨a,c,rfl⟩
 ·intro h x hx c
  obtain ⟨a,ha,rfl⟩:=hx
  apply h a ha
  have d:L '' (S \ {a})=(L '' S) \ {L a}:=by
   ext y; constructor
   ·rintro ⟨z,⟨l,q⟩,rfl⟩; exact ⟨⟨z,l,rfl⟩,fun e↦q (g e)⟩
   ·rintro ⟨⟨z,l,rfl⟩,i⟩; exact ⟨z,⟨l,fun e↦i (by simp [Set.mem_singleton_iff.mp e])⟩,rfl⟩
  change L a∈ convexHull ℝ ((L '' S) \ {L a}) at c
  rw [← d, ← LinearMap.image_convexHull] at c
  obtain ⟨b,hb,m⟩:=c
  exact (g m) ▸ hb
lemma cm {S:Finset ℝ²} (hdx:ak S) (g:aq S):
  ConvexIndep (S:Set ℝ²):=by
 have h:ak (S.image aa):=by
  intro a ha b hb c
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hb
  have:p=q:=hdx p hp q hq c
  rw [this]
 have d:ao (S.image aa):=aP g
 have:=bB h d
 have e:((S.image aa:Finset ℝ²):Set ℝ²)=aa '' (S:Set ℝ²):=by simp
 rw [e] at this
 exact (b3 (S:Set ℝ²)).mp this
lemma bE {S:Finset ℝ²} (hdx:ak S)
  (hnt:NonTrilinear (S:Set ℝ²)) (J:ConvexIndep (S:Set ℝ²))
  {p q:ℝ²} (hp:p∈ S) (hq:q∈ S)
  (V: ∀ z∈ S,p 0≤ z 0) (W: ∀ z∈ S,z 0≤ q 0):
  ao (S.filter (fun z↦0≤ ad p q z)):=by
 intro a ha b hb c hc x C
 have i:a∈ S:=(Finset.mem_filter.mp ha).1
 have y:b∈ S:=(Finset.mem_filter.mp hb).1
 have k:c∈ S:=(Finset.mem_filter.mp hc).1
 have dj:0≤ ad p q a:=(Finset.mem_filter.mp ha).2
 have dk:0≤ ad p q b:=(Finset.mem_filter.mp hb).2
 have dl:0≤ ad p q c:=(Finset.mem_filter.mp hc).2
 have D:a≠b:=fun e↦(lt_irrefl _) (e ▸ x)
 have E:b≠c:=fun e↦(lt_irrefl _) (e ▸ C)
 have Q:a≠c:=fun e↦(lt_irrefl _) (e ▸ (x.trans C))
 have U:ad a b c≠0:=
  fun hz↦hnt i y k D E Q (aD hz)
 rcases lt_or_gt_of_ne U with K|dn
 ·exact K
 ·exfalso
  have dq:p 0≤ a 0:=V a i
  have dm:c 0≤ q 0:=W c k
  have dr:p 0< q 0:=by linarith
  let u:ℝ:=(c 0- b 0)/(c 0- a 0)
  have d:0< c 0- a 0:=by linarith
  have Y:0< u:=div_pos (by linarith) d
  have dt:u<1:=(div_lt_one d).mpr (by linarith)
  let m:ℝ²:=u • a+(1- u) • c
  have N:m 0=b 0:=by
   simp only [m,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,u]
   field_simp [d.ne']; ring
  have dp:b 1< m 1:=by
   have:(m 1- b 1)*(c 0- a 0)=ad a b c:=by
    simp only [m,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,u,ad]
    field_simp [d.ne']; ring
   nlinarith
  let v:ℝ:=(q 0- b 0)/(q 0- p 0)
  have g:0< q 0- p 0:=by linarith
  have dg:0< v:=div_pos (by linarith) g
  have du:v<1:=(div_lt_one g).mpr (by linarith)
  let r:ℝ²:=v • p+(1- v) • q
  have X:r 0=b 0:=by
   simp only [r,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,v]
   field_simp [g.ne']; ring
  have ds:r 1≤ b 1:=by
   have:(b 1- r 1)*(q 0- p 0)=ad p q b:=by
    simp only [r,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,v,ad]
    field_simp [g.ne']; ring
   nlinarith
  let w:ℝ:=(m 1- b 1)/(m 1- r 1)
  have o:0< m 1- r 1:=by linarith
  have dh:0≤ w:=div_nonneg (by linarith) o.le
  have di:w≤1:=(div_le_one o).mpr (by linarith)
  have G:b=w • r+(1- w) • m:=by
   apply aw
   ·simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,X,N]; ring
   ·simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,w]
    field_simp [o.ne']; ring
  have O:m∈ convexHull ℝ ((S:Set ℝ²) \ {b}):=by
   have l:=convex_convexHull ℝ ((S:Set ℝ²) \ {b})
   exact l (subset_convexHull ℝ _ ⟨i,D⟩)
          (subset_convexHull ℝ _ ⟨k,E.symm⟩)
          Y.le (by linarith) (by ring)
  have P:r∈ convexHull ℝ ((S:Set ℝ²) \ {b}):=by
   have R:p≠b:=fun e↦by linarith [congrArg (fun z:ℝ² ↦z 0) e]
   have T:q≠b:=fun e↦by linarith [congrArg (fun z:ℝ² ↦z 0) e]
   have l:=convex_convexHull ℝ ((S:Set ℝ²) \ {b})
   exact l (subset_convexHull ℝ _ ⟨hp,R⟩)
          (subset_convexHull ℝ _ ⟨hq,T⟩)
          dg.le (by linarith) (by ring)
  have I:b∈ convexHull ℝ ((S:Set ℝ²) \ {b}):=by
   have h:=(convex_convexHull ℝ ((S:Set ℝ²) \ {b})) P O dh (sub_nonneg.mpr di) (by ring)
   rwa [← G] at h
  exact J b y I
lemma cg {S:Finset ℝ²} (hdx:ak S)
  (hnt:NonTrilinear (S:Set ℝ²)) (o:ConvexIndep (S:Set ℝ²))
  {p q:ℝ²} (hp:p∈ S) (hq:q∈ S)
  (E: ∀ z∈ S,p 0≤ z 0) (G: ∀ z∈ S,z 0≤ q 0):
  aq (S.filter (fun z↦ad p q z≤0)):=by
 have C:ak (S.image aa):=by
  intro a ha b hb d
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
  rw [hdx x hx y hy d]
 have D:NonTrilinear ((S.image aa:Finset ℝ²):Set ℝ²):=by
  intro x hx y hy z hz K P N hc
  obtain ⟨x',J,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨y',O,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨z',Q,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
  apply hnt J O Q (fun e↦K (by rw [e])) (fun e↦P (by rw [e]))
   (fun e↦N (by rw [e]))
  exact aD (by have:=aO hc; rw [aV] at this; linarith)
 have v:ConvexIndep ((S.image aa:Finset ℝ²):Set ℝ²):=by
  have m:((S.image aa:Finset ℝ²):Set ℝ²)=aa '' (S:Set ℝ²):=by simp
  rw [m]
  exact (b3 (S:Set ℝ²)).mpr o
 have l:=bE C D v
  (mem_image_of_mem aa hp) (mem_image_of_mem aa hq)
  (fun z hz↦by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz; exact E w hw)
  (fun z hz↦by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz; exact G w hw)
 intro a ha b hb c hc d i
 have g:aa a∈(S.image aa).filter (fun z↦0≤ ad (aa p) (aa q) z):=by
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨mem_image_of_mem aa ha.1,by rw [aV]; linarith [ha.2]⟩
 have h:aa b∈(S.image aa).filter (fun z↦0≤ ad (aa p) (aa q) z):=by
  simp only [Finset.mem_filter] at hb ⊢
  exact ⟨mem_image_of_mem aa hb.1,by rw [aV]; linarith [hb.2]⟩
 have k:aa c∈(S.image aa).filter (fun z↦0≤ ad (aa p) (aa q) z):=by
  simp only [Finset.mem_filter] at hc ⊢
  exact ⟨mem_image_of_mem aa hc.1,by rw [aV]; linarith [hc.2]⟩
 have I:=l (aa a) g (aa b) h (aa c) k d i
 rw [aV] at I
 linarith
lemma bN {n:ℕ} (hn:2≤ n):f n≤ g n:=by
 classical
 obtain ⟨P,N,hnt,hdx,hm⟩:=Nat.sInf_mem (bf n)
 rw [g, ← hm]
 calc f n≤ numConvexSubsets P:=f_le N hnt
   _≤ af P*ag P:=by
     rw [aX]
     let allConv:=P.powerset.filter (fun S:Finset ℝ² ↦ConvexIndep (S:Set ℝ²))
     let caps:=P.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧ao S)
     let cups:=P.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧aq S)
     obtain ⟨Q,E,R⟩:=exists_subset_card_eq (N ▸ hn)
     obtain ⟨a,b,K,G⟩:=card_eq_two.mp R
     have T:a∈ P:=E (G ▸ by simp)
     have U:b∈ P:=E (G ▸ by simp)
     let split:Finset ℝ² → Finset ℝ²×Finset ℝ²:=fun S↦
       if hS:S.Nonempty then
         let p:=(exists_min_image S (fun z↦z 0) hS).choose
         let q:=(exists_max_image S (fun z↦z 0) hS).choose
         (S.filter (fun z↦0≤ ad p q z),S.filter (fun z↦ad p q z≤0))
       else ({a}, {b})
     change allConv.card≤ caps.card*cups.card
     rw [← card_product]
     refine card_le_card_of_injOn split ?_ ?_
     · intro S hS
       simp only [allConv,Finset.mem_coe,Finset.mem_filter,Finset.mem_powerset] at hS
       by_cases d:S.Nonempty
       · simp only [split,d,dite_true,Finset.mem_coe,Finset.mem_product,caps,cups,
           Finset.mem_filter,Finset.mem_powerset]
         have c:=(exists_min_image S (fun z↦z 0) d).choose_spec
         have l:=(exists_max_image S (fun z↦z 0) d).choose_spec
         set p:=(exists_min_image S (fun z↦z 0) d).choose
         set q:=(exists_max_image S (fun z↦z 0) d).choose
         have I:ak S:=fun u hu v hv↦hdx u (hS.1 hu) v (hS.1 hv)
         have J:NonTrilinear (S:Set ℝ²):=fun x hx y hy z hz↦
           hnt (Finset.mem_coe.mpr (hS.1 (Finset.mem_coe.mp hx)))
               (Finset.mem_coe.mpr (hS.1 (Finset.mem_coe.mp hy)))
               (Finset.mem_coe.mpr (hS.1 (Finset.mem_coe.mp hz)))
         refine ⟨⟨(filter_subset _ _).trans hS.1,
             ⟨p,Finset.mem_filter.mpr ⟨c.1,by simp [a7]⟩⟩,
             bE I J hS.2 c.1 l.1 c.2 l.2⟩,
           ⟨(filter_subset _ _).trans hS.1,
             ⟨p,Finset.mem_filter.mpr ⟨c.1,by simp [a7]⟩⟩,
             cg I J hS.2 c.1 l.1 c.2 l.2⟩⟩
       · simp only [split,d,dite_false,Finset.mem_coe,Finset.mem_product,caps,cups,
           Finset.mem_filter,Finset.mem_powerset,Finset.singleton_subset_iff]
         refine ⟨⟨T,singleton_nonempty a,fun u hu v hv _ _ D _↦by
           simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact absurd D (lt_irrefl _)⟩,
           ⟨U,singleton_nonempty b,fun u hu v hv _ _ D _↦by
             simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact absurd D (lt_irrefl _)⟩⟩
     · intro S1 _ S2 _ e
       have O: ∀ S:Finset ℝ²,S.Nonempty→(split S).1∪(split S).2=S:=by
         intro S d
         simp only [split,d,dite_true]
         ext z; simp only [Finset.mem_union,Finset.mem_filter]
         constructor
         · rintro (⟨hz,_⟩|⟨hz,_⟩)<;> exact hz
         · intro hz
           rcases le_total 0 (ad (exists_min_image S (fun w↦w 0) d).choose
             (exists_max_image S (fun w↦w 0) d).choose z) with h|h
           · exact Or.inl ⟨hz,h⟩
           · exact Or.inr ⟨hz,h⟩
       by_cases h1:S1.Nonempty<;> by_cases h2:S2.Nonempty
       · rw [← O S1 h1,e,O S2 h2]
       · exfalso
         have o:split S2=({a}, {b}):=by simp [split,h2]
         rw [o] at e
         have m:(split S1).1= {a}:=congrArg Prod.fst e
         have C:(split S1).2= {b}:=congrArg Prod.snd e
         have c:=(exists_min_image S1 (fun z↦z 0) h1).choose_spec
         have i:(exists_min_image S1 (fun z↦z 0) h1).choose∈(split S1).1:=by
           simp only [split,h1,dite_true,Finset.mem_filter]
           exact ⟨c.1,by simp [a7]⟩
         have k:(exists_min_image S1 (fun z↦z 0) h1).choose∈(split S1).2:=by
           simp only [split,h1,dite_true,Finset.mem_filter]
           exact ⟨c.1,by simp [a7]⟩
         rw [m,Finset.mem_singleton] at i
         rw [C,Finset.mem_singleton] at k
         exact K (i.symm.trans k)
       · exfalso
         have o:split S1=({a}, {b}):=by simp [split,h1]
         rw [o] at e
         have m:(split S2).1= {a}:=(congrArg Prod.fst e).symm
         have C:(split S2).2= {b}:=(congrArg Prod.snd e).symm
         have c:=(exists_min_image S2 (fun z↦z 0) h2).choose_spec
         have i:(exists_min_image S2 (fun z↦z 0) h2).choose∈(split S2).1:=by
           simp only [split,h2,dite_true,Finset.mem_filter]
           exact ⟨c.1,by simp [a7]⟩
         have k:(exists_min_image S2 (fun z↦z 0) h2).choose∈(split S2).2:=by
           simp only [split,h2,dite_true,Finset.mem_filter]
           exact ⟨c.1,by simp [a7]⟩
         rw [m,Finset.mem_singleton] at i
         rw [C,Finset.mem_singleton] at k
         exact K (i.symm.trans k)
       · rw [not_nonempty_iff_eq_empty.mp h1,not_nonempty_iff_eq_empty.mp h2]
def aG (e f:ℝ²) (x:ℝ):ℝ:=
 e 1+(x- e 0)*slope e f
lemma cF {e f z:ℝ²} (c:e 0< f 0):
  (z 1- aG e f (z 0))*(f 0- e 0)=ad e f z:=by
 unfold aG slope ad
 have a:f 0- e 0≠0:=by linarith
 field_simp [a]; ring
lemma cA {C₁ C₂:Finset ℝ²}
  (h1:C₁.Nonempty) (h2:C₂.Nonempty)
  (hsep: ∀ u∈ C₁, ∀ v∈ C₂,u 0< v 0)
  (hnt:NonTrilinear ((C₁∪C₂:Finset ℝ²):Set ℝ²))
  (hdx:ak (C₁∪C₂)):
  ∃ (e:ℝ²) (f:ℝ²),e∈ C₁∧f∈ C₂∧
   ∀ z∈ C₁∪C₂,z≠e→ z≠f→ ad e f z<0:=by
 classical
 obtain ⟨u0,l,E⟩:=exists_max_image C₁ (fun z↦z 0) h1
 obtain ⟨v0,m,G⟩:=exists_min_image C₂ (fun z↦z 0) h2
 let xmid:ℝ:=(u0 0+v0 0)/2
 have I: ∀ u∈ C₁,u 0< xmid:=fun u hu↦by
  have:=E u hu; have:=hsep u0 l v0 m; dsimp only [xmid]; linarith
 have J: ∀ v∈ C₂,xmid< v 0:=fun v hv↦by
  have:=G v hv; have:=hsep u0 l v0 m; dsimp only [xmid]; linarith
 obtain ⟨⟨e,f⟩,i,h⟩:=
  exists_max_image (C₁×ˢ C₂) (fun p:ℝ²×ℝ² ↦aG p.1 p.2 xmid)
   (h1.product h2)
 have he:e∈ C₁:=(Finset.mem_product.mp i).1
 have hf:f∈ C₂:=(Finset.mem_product.mp i).2
 have g:e 0< f 0:=hsep e he f hf
 refine ⟨e,f,he,hf, ?_⟩
 intro z hz K N
 have D:ad e f z≠0:=by
  intro h0
  apply hnt (Finset.mem_coe.mpr (mem_union_left _ he))
       (Finset.mem_coe.mpr (mem_union_right _ hf))
       (Finset.mem_coe.mpr hz)
       (fun eEq↦(lt_irrefl _) (eEq ▸ g))
       N.symm K.symm
  exact aD h0
 rcases lt_or_gt_of_ne D with C|P
 ·exact C
 ·exfalso
  have w:aG e f (z 0)< z 1:=by
   have:=cF g (z:=z)
   have k:0< f 0- e 0:=by linarith
   nlinarith
  rcases Finset.mem_union.mp hz with o|q
  ·
   have O:z 0< f 0:=hsep z o f hf
   have y:=h (z,f) (Finset.mem_product.mpr ⟨o,hf⟩)
   have d:aG z f xmid- aG e f xmid=
     (f 0- xmid)*(z 1- aG e f (z 0))/(f 0- z 0):=by
    unfold aG slope
    have a:f 0- e 0≠0:=by linarith
    have c:f 0- z 0≠0:=by linarith
    field_simp [a,c]; ring
   have k:0< aG z f xmid- aG e f xmid:=by
    rw [d]
    exact div_pos (mul_pos (sub_pos.mpr (J f hf)) (sub_pos.mpr w)) (sub_pos.mpr O)
   linarith
  ·
   have x:e 0< z 0:=hsep e he z q
   have y:=h (e,z) (Finset.mem_product.mpr ⟨he,q⟩)
   have d:aG e z xmid- aG e f xmid=
     (xmid- e 0)*(z 1- aG e f (z 0))/(z 0- e 0):=by
    unfold aG slope
    have a:f 0- e 0≠0:=by linarith
    have c:z 0- e 0≠0:=by linarith
    field_simp [a,c]; ring
   have k:0< aG e z xmid- aG e f xmid:=by
    rw [d]
    exact div_pos (mul_pos (sub_pos.mpr (I e he)) (sub_pos.mpr w)) (sub_pos.mpr x)
   linarith
lemma cr (kCap kCup:ℕ):
  ∀ {S:Finset ℝ²},
   ak S→
   NonTrilinear (S:Set ℝ²)→
   (∀ C⊆ S,ao C→ C.card≤ kCap+1)→
   (∀ C⊆ S,aq C→ C.card≤ kCup+1)→
   S.card≤(kCap+kCup).choose kCap:=by
 classical
 induction dG:kCap+kCup generalizing kCap kCup with
 |zero=>
   have h0:kCap=0:=by omega
   have h1:kCup=0:=by omega
   subst h0; subst h1
   intro S hdx _ N _
   simp only [Nat.choose_zero_right]
   refine card_le_one.mpr fun a ha b hb↦ ?_
   by_contra du
   have dg:({a,b}:Finset ℝ²)⊆ S:=by intro x hx; rcases Finset.mem_insert.mp hx with rfl|hx<;> simp_all
   have R:ao ({a,b}:Finset ℝ²):=by
    intro u hu v hv w hw d h
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hw
    rcases hu with rfl|rfl<;> rcases hv with rfl|rfl<;> rcases hw with rfl|rfl<;> linarith
   have:=N {a,b} dg R
   rw [card_pair du] at this
   omega
 |succ m ih=>
   intro S hdx hnt N dj
   by_cases dH:kCap=0
   ·subst dH
    simp only [zero_add,Nat.choose_zero_right]
    have dU:=N S Subset.rfl ?_
    ·omega
    ·intro u hu v hv w hw d h
     exfalso
     have dg:({u,v}:Finset ℝ²)⊆ S:=by intro x hx; rcases Finset.mem_insert.mp hx with rfl|hx<;> simp_all
     have R:ao ({u,v}:Finset ℝ²):=fun a ha b hb c hc du dQ↦by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
      rcases ha with rfl|rfl<;> rcases hb with rfl|rfl<;> rcases hc with rfl|rfl<;> linarith
     have:=N {u,v} dg R
     rw [card_pair (fun e↦(lt_irrefl _) (e ▸ d))] at this
     omega
   by_cases d8:kCup=0
   ·rw [show m+1=kCap by omega,Nat.choose_self]
    have dU:=dj S Subset.rfl ?_
    ·omega
    ·intro u hu v hv w hw d h
     exfalso
     have dg:({u,v}:Finset ℝ²)⊆ S:=by intro x hx; rcases Finset.mem_insert.mp hx with rfl|hx<;> simp_all
     have J:aq ({u,v}:Finset ℝ²):=fun a ha b hb c hc du dQ↦by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
      rcases ha with rfl|rfl<;> rcases hb with rfl|rfl<;> rcases hc with rfl|rfl<;> linarith
     have:=dj {u,v} dg J
     rw [card_pair (fun e↦(lt_irrefl _) (e ▸ d))] at this
     omega
   let T:Finset ℝ²:=S.filter fun p↦
    ∃ C⊆ S,p∈ C∧(∀ z∈ C,z 0≤ p 0)∧ao C∧C.card=kCap+1
   let U:Finset ℝ²:=S.filter fun p↦
    ∃ C⊆ S,p∈ C∧(∀ z∈ C,z 0≤ p 0)∧aq C∧C.card=kCup+1
   have dN:(S \ T).card≤((kCap- 1)+kCup).choose (kCap- 1):=by
    rw [show (kCap- 1)+kCup=m by omega]
    refine ih (kCap- 1) kCup (by omega)
     (fun a ha b hb↦hdx a (sdiff_subset ha) b (sdiff_subset hb))
     (fun x hx y hy z hz↦hnt (sdiff_subset hx) (sdiff_subset hy) (sdiff_subset hz))
     ?_ (fun C hC↦dj C (hC.trans sdiff_subset))
    intro C hC R
    by_contra I
    push Not at I
    have Q:kCap+1≤ C.card:=by omega
    obtain ⟨C',l,ds⟩:=exists_subset_card_eq Q
    have dt:C'.Nonempty:=card_pos.mp (by omega)
    obtain ⟨p,hp,dw⟩:=exists_max_image C' (fun z↦z 0) dt
    have V:p∈ S \ T:=hC (l hp)
    have dv:p∈ T:=Finset.mem_filter.mpr
     ⟨(Finset.mem_sdiff.mp V).1,C',l.trans (hC.trans sdiff_subset),
      hp,dw,fun u hu v hv w hw↦R u (l hu) v (l hv) w (l hw),ds⟩
    exact (Finset.mem_sdiff.mp V).2 dv
   have d9:(S \ U).card≤(kCap+(kCup- 1)).choose kCap:=by
    rw [show kCap+(kCup- 1)=m by omega]
    refine ih kCap (kCup- 1) (by omega)
     (fun a ha b hb↦hdx a (sdiff_subset ha) b (sdiff_subset hb))
     (fun x hx y hy z hz↦hnt (sdiff_subset hx) (sdiff_subset hy) (sdiff_subset hz))
     (fun C hC↦N C (hC.trans sdiff_subset)) ?_
    intro C hC J
    by_contra I
    push Not at I
    have Q:kCup+1≤ C.card:=by omega
    obtain ⟨C',l,ds⟩:=exists_subset_card_eq Q
    have dt:C'.Nonempty:=card_pos.mp (by omega)
    obtain ⟨p,hp,dw⟩:=exists_max_image C' (fun z↦z 0) dt
    have V:p∈ S \ U:=hC (l hp)
    have dX:p∈ U:=Finset.mem_filter.mpr
     ⟨(Finset.mem_sdiff.mp V).1,C',l.trans (hC.trans sdiff_subset),
      hp,dw,fun u hu v hv w hw↦J u (l hu) v (l hv) w (l hw),ds⟩
    exact (Finset.mem_sdiff.mp V).2 dX
   have dP: ∀ C⊆ T,aq C→ C.card≤ kCup:=by
    intro C O J
    by_contra I
    push Not at I
    have Q:kCup+1≤ C.card:=by omega
    obtain ⟨C2,g,dK⟩:=exists_subset_card_eq Q
    have dM:C2.Nonempty:=card_pos.mp (by omega)
    obtain ⟨p,hp,dl⟩:=exists_min_image C2 (fun z↦z 0) dM
    have dv:p∈ T:=O (g hp)
    obtain ⟨_,C1,k,D,dk,di,dI⟩:=Finset.mem_filter.mp dv
    have dJ:(C1.erase p).Nonempty:=
     card_pos.mp (by rw [card_erase_of_mem D]; omega)
    have dL:(C2.erase p).Nonempty:=
     card_pos.mp (by rw [card_erase_of_mem hp]; omega)
    obtain ⟨r,hr,dC⟩:=exists_max_image (C1.erase p) (fun z↦z 0) dJ
    obtain ⟨s,hs,dE⟩:=exists_min_image (C2.erase p) (fun z↦z 0) dL
    have K:r∈ C1:=(Finset.mem_erase.mp hr).2
    have dD:r≠p:=(Finset.mem_erase.mp hr).1
    have dm:s∈ C2:=(Finset.mem_erase.mp hs).2
    have dF:s≠p:=(Finset.mem_erase.mp hs).1
    have W:s∈ S:=(Finset.mem_filter.mp (O (g dm))).1
    have q:r 0< p 0:=
     lt_of_le_of_ne (dk r K) (fun e↦dD (hdx r (k K) p (k D) e))
    have o:p 0< s 0:=
     lt_of_le_of_ne (dl s dm) (fun e↦dF (hdx s W p (k D) e.symm))
    have dV:r≠s:=fun e↦by linarith [congrArg (fun z:ℝ² ↦z 0) e]
    have dW:ad r p s≠0:=
     fun hz↦hnt (k K) (k D) W dD dF.symm dV
      (aD hz)
    rcases lt_or_gt_of_ne dW with dB|I
    ·
     have d0:s ∉ C1:=fun hm↦by have:=dk s hm; linarith
     have d3:insert s C1⊆ S:=insert_subset W k
     have dR:ao (insert s C1):=by
      intro u hu v hv w hw d h
      have dy: ∀ z∈ C1,z 0< s 0:=fun z hz↦(dk z hz).trans_lt o
      rcases Finset.mem_insert.mp hu with E|hu<;>
      rcases Finset.mem_insert.mp hv with G|hv<;>
      rcases Finset.mem_insert.mp hw with dh|hw
      ·rw [E,G] at d; linarith
      ·rw [E,G] at d; linarith
      ·rw [E] at d; linarith [dy v hv]
      ·rw [E] at d; linarith [dy v hv]
      ·rw [G,dh] at h; linarith
      ·rw [G] at h; linarith [dy w hw]
      ·
       rw [dh] at h ⊢
       have dA:slope v s< slope u v:=by
        rcases eq_or_lt_of_le (dk v hv) with i|i
        ·have dz:v=p:=hdx v (k hv) p (k D) i
         rw [dz] at d h ⊢
         have X:slope p s< slope r p:=
          (ar q o).mp dB
         rcases eq_or_lt_of_le (dC u (Finset.mem_erase.mpr ⟨fun e↦(lt_irrefl _) (e ▸ d),hu⟩)) with dn|dn
         ·have d4:u=r:=hdx u (k hu) r (k K) dn
          rw [d4]; exact X
         ·have P:=a9 dn q
           (di u hu r K p D dn q)
          linarith
        ·have eb:slope v p< slope u v:=
          (ar d i).mp (di u hu v hv p D d i)
         have X:slope p s< slope r p:=
          (ar q o).mp dB
         have Y:slope r p≤ slope v p:=by
          rcases eq_or_lt_of_le (dC v (Finset.mem_erase.mpr ⟨fun e↦(lt_irrefl _) (e ▸ i),hv⟩)) with dp|dp
          ·have d5:v=r:=hdx v (k hv) r (k K) dp
           rw [d5]
          ·have P:=a9 dp q
            (di v hv r K p D dp q)
           linarith
         have dY:slope p s< slope v p:=lt_of_lt_of_le X Y
         have P:=a9 i o
          ((ar i o).mpr dY)
         linarith
       exact (ar d h).mpr dA
      ·exact di u hu v hv w hw d h
     have:=N (insert s C1) d3 dR
     rw [card_insert_of_notMem d0,dI] at this
     omega
    ·
     have dZ:r ∉ C2:=fun hm↦by have:=dl r hm; linarith
     have d2:insert r C2⊆ S:=insert_subset (k K) (g.trans (O.trans (filter_subset _ _)))
     have dT:aq (insert r C2):=by
      intro u hu v hv w hw d h
      have dx: ∀ z∈ C2,r 0< z 0:=fun z hz↦q.trans_le (dl z hz)
      rcases Finset.mem_insert.mp hu with E|hu<;>
      rcases Finset.mem_insert.mp hv with G|hv<;>
      rcases Finset.mem_insert.mp hw with dh|hw
      ·rw [E,G] at d; linarith
      ·rw [E,G] at d; linarith
      ·rw [E] at d; rw [dh] at h; linarith
      ·
       rw [E] at d ⊢
       have d6:slope r v< slope v w:=by
        rcases eq_or_lt_of_le (dl v hv) with i|i
        ·have dz:v=p:=hdx v (Finset.mem_filter.mp (O (g hv))).1 p (k D) i.symm
         rw [dz] at d h ⊢
         have Y:slope r p< slope p s:=
          (aU q o).mp I
         rcases eq_or_lt_of_le (dE w (Finset.mem_erase.mpr ⟨fun e↦(lt_irrefl _) (e ▸ h),hw⟩)) with dr|dr
         ·have d7:w=s:=hdx w (Finset.mem_filter.mp (O (g hw))).1 s W dr.symm
          rw [d7]; exact Y
         ·have P:=bn o dr
           (J p (g hp) s (g dm) w (g hw) o dr)
          linarith
        ·have ea:slope p v< slope v w:=
          (aU i h).mp (J p (g hp) v (g hv) w (g hw) i h)
         have Y:slope r p< slope p s:=
          (aU q o).mp I
         have X:slope p s≤ slope p v:=by
          rcases eq_or_lt_of_le (dE v (Finset.mem_erase.mpr ⟨fun e↦(lt_irrefl _) (e ▸ i),hv⟩)) with dq|dq
          ·have dA:v=s:=hdx v (Finset.mem_filter.mp (O (g hv))).1 s W dq.symm
           rw [dA]
          ·have P:=bn o dq
            (J p (g hp) s (g dm) v (g hv) o dq)
           exact P.1.le
         have P:=bn q i
          ((aU q i).mpr (lt_of_lt_of_le Y X))
         linarith
       exact (aU d h).mpr d6
      ·rw [G] at d; linarith [dx u hu]
      ·rw [G] at d; linarith [dx u hu]
      ·rw [dh] at h; linarith [dx v hv]
      ·exact J u (g hu) v (g hv) w (g hw) d h
     have:=dj (insert r C2) d2 dT
     rw [card_insert_of_notMem dZ,dK] at this
     omega
   have dO:T.card≤(kCap+(kCup- 1)).choose kCap:=by
    rw [show kCap+(kCup- 1)=m by omega]
    exact ih kCap (kCup- 1) (by omega)
     (fun a ha b hb↦hdx a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
     (fun x hx y hy z hz↦hnt (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1)
     (fun C hC↦N C (hC.trans (filter_subset _ _)))
     (fun C hC hc↦by have:=dP C hC hc; omega)
   have d1:S.card=T.card+(S \ T).card:=by
    have:=card_sdiff_add_card_eq_card (s:=T) (t:=S) (filter_subset _ S)
    linarith
   have dS:(kCap+kCup).choose kCap=
     (kCap+(kCup- 1)).choose kCap+((kCap- 1)+kCup).choose (kCap- 1):=by
    have h1:kCap+kCup=m+1:=dG
    have h2:kCap+(kCup- 1)=m:=by omega
    have h3:(kCap- 1)+kCup=m:=by omega
    rw [h1,h2,h3]
    conv_lhs=> arg 2; rw [show kCap=(kCap- 1)+1 by omega]
    rw [Nat.choose_succ_succ,add_comm]
    rw [Nat.succ_eq_add_one,show (kCap- 1)+1=kCap by omega]
   calc S.card=T.card+(S \ T).card:=d1
     _≤(kCap+(kCup- 1)).choose kCap+((kCap- 1)+kCup).choose (kCap- 1):=
         Nat.add_le_add dO dN
     _=(kCap+kCup).choose kCap:=dS.symm
     _=(m+1).choose kCap:=by rw [dG]
lemma br {j:ℕ} (hj:1≤ j):g (2*j)≤(j+2)^2*g j:=by
 classical
 by_cases ed:j=1
 ·subst ed
  have h1:1≤ g 1:=aS (by norm_num)
  have h2:g 2≤ af (au 2)*ag (au 2):=
   ba (a0 2) (bm 2) (bt 2)
  have eG:af (au 2)≤3:=by
   unfold af
   have dD:(∅ :Finset ℝ²)∈(au 2).powerset:=by simp
   have dE:(∅ :Finset ℝ²) ∉ (au 2).powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧ao S):=by
    simp
   have I:((au 2).powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧ao S)).card<
     (au 2).powerset.card:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨filter_subset _ _,fun e↦dE (by rw [e]; exact dD)⟩)
   simp [a0] at I; omega
  have eN:ag (au 2)≤3:=by
   unfold ag
   have dD:(∅ :Finset ℝ²)∈(au 2).powerset:=by simp
   have dE:(∅ :Finset ℝ²) ∉ (au 2).powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧aq S):=by
    simp
   have I:((au 2).powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧aq S)).card<
     (au 2).powerset.card:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨filter_subset _ _,fun e↦dE (by rw [e]; exact dD)⟩)
   simp [a0] at I; omega
  have:g 2≤9:=h2.trans (by nlinarith)
  nlinarith
 have ee:2≤ j:=by omega
 obtain ⟨P,dp,hnt,hdx,hm⟩:=Nat.sInf_mem (bf j)
 have dk:P.Nonempty:=card_pos.mp (by omega)
 obtain ⟨pmin,ek,dG⟩:=exists_min_image P (fun z↦z 0) dk
 obtain ⟨pmax,eK,dq⟩:=exists_max_image P (fun z↦z 0) dk
 obtain ⟨pymin,eM,es⟩:=exists_min_image P (fun z↦z 1) dk
 obtain ⟨pymax,eL,er⟩:=exists_max_image P (fun z↦z 1) dk
 have dO:P.offDiag.Nonempty:=by
  obtain ⟨Q,dJ,dX⟩:=exists_subset_card_eq (dp ▸ ee)
  obtain ⟨a,b,d,dK⟩:=card_eq_two.mp dX
  have ha:a∈ P:=dJ (dK ▸ by simp)
  have hb:b∈ P:=dJ (dK ▸ by simp)
  exact ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,d⟩⟩
 let Mslope:ℝ:=P.offDiag.sup' dO (fun pq↦ |slope pq.1 pq.2|)
 have eD:0≤ Mslope:=by
  obtain ⟨pq,em⟩:=dO
  exact (abs_nonneg _).trans (le_sup' (fun pq:ℝ²×ℝ² ↦ |slope pq.1 pq.2|) em)
 let W:ℝ:=pmax 0- pmin 0+1
 have eE:0< W:=by linarith [dq pmin ek]
 let H:ℝ:=(pymax 1- pymin 1)+2*W*(Mslope+1)+1
 let shift (z:ℝ²):ℝ²:=aW (z 0+W) (z 1+H)
 let P2:Finset ℝ²:=P.image shift
 let Q:Finset ℝ²:=P∪P2
 have et:Function.Injective shift:=by
  intro a b h
  have h0:=congrArg (fun z:ℝ² ↦z 0) h
  have h1:=congrArg (fun z:ℝ² ↦z 1) h
  simp only [shift,aH,aQ] at h0 h1
  exact aw (by linarith) (by linarith)
 have hsep: ∀ u∈ P, ∀ v∈ P2,u 0< v 0:=by
  intro u hu v hv
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
  simp only [shift,aH,W]
  linarith [dq u hu,dG w hw]
 have ea:Disjoint P P2:=by
  rw [disjoint_left]
  intro u ev ew
  exact (lt_irrefl _) (hsep u ev u ew)
 have dY:Q.card=2*j:=by
  rw [card_union_of_disjoint ea,card_image_of_injective _ et,dp]
  omega
 have dl:ak Q:=by
  intro a ha b hb d
  rcases Finset.mem_union.mp ha with ha|ha<;> rcases Finset.mem_union.mp hb with hb|hb
  ·exact hdx a ha b hb d
  ·linarith [hsep a ha b hb]
  ·linarith [hsep b hb a ha]
  ·obtain ⟨a',dt,rfl⟩:=Finset.mem_image.mp ha
   obtain ⟨b',O,rfl⟩:=Finset.mem_image.mp hb
   simp only [shift,aH] at d
   rw [hdx a' dt b' O (by linarith)]
 have R: ∀ u∈ P, ∀ v∈ P2,Mslope< slope u v:=by
  intro u hu v hv
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
  have eb:0< w 0+W- u 0:=by linarith [dq u hu,dG w hw]
  have eH:w 0+W- u 0≤2*W:=by linarith [dq w hw,dG u hu]
  have eI:2*W*(Mslope+1)+1≤ w 1+H- u 1:=by
   dsimp [H]; linarith [er u hu,es w hw]
  unfold slope
  simp only [shift,aH,aQ]
  rw [lt_div_iff₀ eb]
  nlinarith
 have dH: ∀ a b:ℝ²,slope (shift a) (shift b)=slope a b:=by
  intro a b; unfold slope shift; simp only [aH,aQ]; ring_nf
 have dZ:NonTrilinear (Q:Set ℝ²):=by
  intro x hx y hy z hz ez eB eA hc
  have D:=Finset.mem_coe.mp hx
  have E:=Finset.mem_coe.mp hy
  have G:=Finset.mem_coe.mp hz
  have ei:=aO hc
  have eu: ∃ a b c:ℝ²,a∈ Q∧b∈ Q∧c∈ Q∧
    a 0< b 0∧b 0< c 0∧ad a b c=0:=by
   have J:x 0≠y 0:=fun e↦ez (dl x D y E e)
   have K:y 0≠z 0:=fun e↦eB (dl y E z G e)
   have eg:x 0≠z 0:=fun e↦eA (dl x D z G e)
   rcases lt_or_gt_of_ne J with dR|dT<;>
   rcases lt_or_gt_of_ne K with dU|dW<;>
   rcases lt_or_gt_of_ne eg with dS|dV
   ·exact ⟨x,y,z,D,E,G,dR,dU,ei⟩
   ·linarith
   ·exact ⟨x,z,y,D,G,E,dS,dW,
     aO (by rwa [show ({x,z,y}:Set ℝ²)= {x,y,z} by ext w; simp [or_comm,or_left_comm]])⟩
   ·exact ⟨z,x,y,G,D,E,dV,dR,
     aO (by rwa [show ({z,x,y}:Set ℝ²)= {x,y,z} by ext w; simp [or_comm,or_left_comm]])⟩
   ·exact ⟨y,x,z,E,D,G,dT,dS,
     aO (by rwa [show ({y,x,z}:Set ℝ²)= {x,y,z} by ext w; simp [or_comm,or_left_comm]])⟩
   ·exact ⟨y,z,x,E,G,D,dU,dV,
     aO (by rwa [show ({y,z,x}:Set ℝ²)= {x,y,z} by ext w; simp [or_comm,or_left_comm]])⟩
   ·linarith
   ·exact ⟨z,y,x,G,E,D,dW,dT,
     aO (by rwa [show ({z,y,x}:Set ℝ²)= {x,y,z} by ext w; simp [or_comm,or_left_comm]])⟩
  obtain ⟨a,b,c,d5,d6,d7,d,C,V⟩:=eu
  have eJ:slope a b=slope b c:=by
   rw [bb d C] at V
   have el:(b 0- a 0)*(c 0- b 0)≠0:=
    mul_ne_zero (sub_ne_zero.mpr d.ne') (sub_ne_zero.mpr C.ne')
   linarith [eq_zero_of_ne_zero_of_mul_left_eq_zero el V]
  rcases Finset.mem_union.mp d5 with du|dn<;>
  rcases Finset.mem_union.mp d6 with dh|dw<;>
  rcases Finset.mem_union.mp d7 with dy|dz
  ·exact hnt du dh dy (fun e↦(lt_irrefl _) (e ▸ d))
    (fun e↦(lt_irrefl _) (e ▸ C)) (fun e↦(lt_irrefl _) (e ▸ (d.trans C)))
    (aD V)
  ·have h1: |slope a b| ≤ Mslope:=le_sup' (f:=fun pq:ℝ²×ℝ² ↦ |slope pq.1 pq.2|)
    (b:=(a,b)) (mem_offDiag.mpr ⟨du,dh,fun e↦d.ne (congrArg (fun z:ℝ² ↦z 0) e)⟩)
   linarith [R b dh c dz,le_abs_self (slope a b)]
  ·linarith [hsep c dy b dw]
  ·obtain ⟨b',O,rfl⟩:=Finset.mem_image.mp dw
   obtain ⟨c',dx,rfl⟩:=Finset.mem_image.mp dz
   have eF:slope (shift b') (shift c')=slope b' c':=dH b' c'
   have h1: |slope b' c'| ≤ Mslope:=le_sup' (f:=fun pq:ℝ²×ℝ² ↦ |slope pq.1 pq.2|)
    (b:=(b',c')) (mem_offDiag.mpr ⟨O,dx,fun e↦C.ne (congrArg (fun z:ℝ² ↦(shift z) 0) e)⟩)
   linarith [R a du (shift b') (mem_image_of_mem shift O),le_abs_self (slope b' c')]
  ·linarith [hsep b dh a dn]
  ·linarith [hsep b dh a dn]
  ·linarith [hsep c dy a dn]
  ·obtain ⟨a',dt,rfl⟩:=Finset.mem_image.mp dn
   obtain ⟨b',O,rfl⟩:=Finset.mem_image.mp dw
   obtain ⟨c',dx,rfl⟩:=Finset.mem_image.mp dz
   have ej:ad a' b' c'=0:=by
    dsimp only [shift] at V
    unfold ad at V ⊢
    simp only [aH,aQ] at V
    linarith
   exact hnt dt O dx (fun e↦(lt_irrefl _) (e ▸ d))
    (fun e↦(lt_irrefl _) (e ▸ C)) (fun e↦(lt_irrefl _) (e ▸ (d.trans C)))
    (aD ej)
 have d8:af Q≤(j+2)*af P:=by
  let capsQ:=Q.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧ao S)
  let capsP:=P.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧ao S)
  let optP:=insert (none:Option ℝ²) (P.image some)
  have dF:optP.card≤ j+1:=by
   calc (insert none (P.image some)).card≤(P.image some).card+1:=card_insert_le _ _
     _≤ P.card+1:=Nat.add_le_add_right card_image_le 1
     _=j+1:=by rw [dp]
  let pureP:=capsQ.filter (fun S↦ ¬(S∩P2).Nonempty)
  let U:=capsQ.filter (fun S↦(S∩P2).Nonempty)
  have dI:capsQ.card=pureP.card+U.card:=by
   have h:=card_filter_add_card_filter_not (s:=capsQ) (p:=fun S↦(S∩P2).Nonempty)
   change U.card+pureP.card=capsQ.card at h
   omega
  have eo:pureP.card≤ capsP.card:=by
   refine card_le_card fun S hS↦ ?_
   simp only [pureP,capsQ,capsP,Finset.mem_filter,Finset.mem_powerset] at hS ⊢
   refine ⟨?_,hS.1.2⟩
   intro z hz
   rcases Finset.mem_union.mp (hS.1.1 hz) with eC|dj
   ·exact eC
   ·exact absurd ⟨z,Finset.mem_inter.mpr ⟨hz,dj⟩⟩ hS.2
  let enc:Finset ℝ² → Finset ℝ²×Option ℝ²:=fun S↦
   let sp1:=S∩P
   (P.filter (fun z↦shift z∈ S),if h1:sp1.Nonempty then some h1.choose else none)
  have dB:U.card≤(capsP×ˢ optP).card:=by
   refine card_le_card_of_injOn enc ?_ ?_
   ·intro S hS
    simp only [U,capsQ,Finset.mem_coe,Finset.mem_filter,Finset.mem_powerset] at hS
    obtain ⟨⟨_,_,dm⟩,K⟩:=hS
    simp only [enc,Finset.mem_coe,Finset.mem_product,capsP,optP,
     Finset.mem_filter,Finset.mem_powerset,Finset.mem_insert,Finset.mem_image]
    refine ⟨⟨filter_subset _ _, ?_, ?_⟩, ?_⟩
    ·obtain ⟨v,hv⟩:=K
     obtain ⟨w,k,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp hv).2
     exact ⟨w,Finset.mem_filter.mpr ⟨k,(Finset.mem_inter.mp hv).1⟩⟩
    ·intro a ha b hb c hc d C
     have h:=dm (shift a) (Finset.mem_filter.mp ha).2 (shift b) (Finset.mem_filter.mp hb).2
      (shift c) (Finset.mem_filter.mp hc).2 (by simp [shift]; linarith) (by simp [shift]; linarith)
     dsimp only [shift] at h
     unfold ad at h ⊢
     simp only [aH,aQ] at h; linarith
    ·split_ifs with h1
     ·right; exact ⟨h1.choose,(Finset.mem_inter.mp h1.choose_spec).2,rfl⟩
     ·left; rfl
   ·intro S1 o S2 q i
    simp only [U,capsQ,Finset.mem_coe,Finset.mem_filter,Finset.mem_powerset] at o q
    obtain ⟨⟨dr,_,d0⟩,J⟩:=o
    obtain ⟨⟨ds,_,d2⟩,K⟩:=q
    simp only [enc,Prod.mk.injEq] at i
    have dM: ∀ S:Finset ℝ²,(S∩P2).Nonempty→ ao S→(S∩P).card≤1:=by
     intro S ⟨v,hv⟩ dm
     refine card_le_one.mpr fun a ha b hb↦ ?_
     by_contra d
     have dg:a∈ S:=(Finset.mem_inter.mp ha).1
     have l:a∈ P:=(Finset.mem_inter.mp ha).2
     have di:b∈ S:=(Finset.mem_inter.mp hb).1
     have m:b∈ P:=(Finset.mem_inter.mp hb).2
     have dQ:v∈ S:=(Finset.mem_inter.mp hv).1
     have Y:v∈ P2:=(Finset.mem_inter.mp hv).2
     have dv:a 0≠b 0:=fun e↦d (hdx a l b m e)
     rcases lt_or_gt_of_ne dv with I|dA
     ·have h1:=(ar I (hsep b m v Y)).mp
       (dm a dg b di v dQ I (hsep b m v Y))
      have h2: |slope a b| ≤ Mslope:=
       le_sup' (f:=fun pq:ℝ²×ℝ² ↦ |slope pq.1 pq.2|)
        (b:=(a,b)) (mem_offDiag.mpr ⟨l,m,d⟩)
      linarith [R b m v Y,le_abs_self (slope a b)]
     ·have h1:=(ar dA (hsep a l v Y)).mp
       (dm b di a dg v dQ dA (hsep a l v Y))
      have h2: |slope b a| ≤ Mslope:=
       le_sup' (f:=fun pq:ℝ²×ℝ² ↦ |slope pq.1 pq.2|)
        (b:=(b,a)) (mem_offDiag.mpr ⟨m,l,Ne.symm d⟩)
      linarith [R a l v Y,le_abs_self (slope b a)]
    have ec:S1∩P=S2∩P:=by
     by_cases h1:(S1∩P).Nonempty<;> by_cases h2:(S2∩P).Nonempty
     ·simp only [h1,h2,dite_true,Option.some.injEq] at i
      have e1:S1∩P= {h1.choose}:=
       eq_singleton_iff_unique_mem.mpr ⟨h1.choose_spec,fun z hz↦
        card_le_one.mp (dM S1 J d0) z hz h1.choose h1.choose_spec⟩
      have e2:S2∩P= {h2.choose}:=
       eq_singleton_iff_unique_mem.mpr ⟨h2.choose_spec,fun z hz↦
        card_le_one.mp (dM S2 K d2) z hz h2.choose h2.choose_spec⟩
      rw [e1,e2,i.2]
     ·simp [h1,h2] at i
     ·simp [h1,h2] at i
     ·rw [not_nonempty_iff_eq_empty.mp h1,not_nonempty_iff_eq_empty.mp h2]
    have dC:S1∩P2=S2∩P2:=by
     ext z; constructor
     ·intro hz
      obtain ⟨w,k,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp hz).2
      have hw:w∈ P.filter (fun u↦shift u∈ S1):=Finset.mem_filter.mpr ⟨k,(Finset.mem_inter.mp hz).1⟩
      rw [i.1] at hw
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2,mem_image_of_mem shift k⟩
     ·intro hz
      obtain ⟨w,k,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp hz).2
      have hw:w∈ P.filter (fun u↦shift u∈ S2):=Finset.mem_filter.mpr ⟨k,(Finset.mem_inter.mp hz).1⟩
      rw [← i.1] at hw
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2,mem_image_of_mem shift k⟩
    calc S1=(S1∩P)∪(S1∩P2):=by
          rw [← inter_union_distrib_left]; exact (inter_eq_left.mpr dr).symm
      _=(S2∩P)∪(S2∩P2):=by rw [ec,dC]
      _=S2:=by
          rw [← inter_union_distrib_left]; exact inter_eq_left.mpr ds
  calc af Q=pureP.card+U.card:=dI
    _≤ capsP.card+(capsP×ˢ optP).card:=Nat.add_le_add eo dB
    _=capsP.card+capsP.card*optP.card:=by rw [card_product]
    _≤ capsP.card+capsP.card*(j+1):=Nat.add_le_add_left (Nat.mul_le_mul_left _ dF) _
    _=(j+2)*af P:=by change capsP.card+capsP.card*(j+1)=(j+2)*capsP.card; ring
 have d9:ag Q≤(j+2)*ag P:=by
  let cupsQ:=Q.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧aq S)
  let cupsP:=P.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧aq S)
  let optP:=insert (none:Option ℝ²) (P.image some)
  have dF:optP.card≤ j+1:=by
   calc (insert none (P.image some)).card≤(P.image some).card+1:=card_insert_le _ _
     _≤ P.card+1:=Nat.add_le_add_right card_image_le 1
     _=j+1:=by rw [dp]
  let pureP2:=cupsQ.filter (fun S↦ ¬(S∩P).Nonempty)
  let T:=cupsQ.filter (fun S↦(S∩P).Nonempty)
  have dI:cupsQ.card=pureP2.card+T.card:=by
   have h:=card_filter_add_card_filter_not (s:=cupsQ) (p:=fun S↦(S∩P).Nonempty)
   change T.card+pureP2.card=cupsQ.card at h
   omega
  have en:pureP2.card≤ cupsP.card:=by
   refine card_le_card_of_injOn (fun S↦P.filter (fun z↦shift z∈ S)) ?_ ?_
   ·intro S hS
    simp only [pureP2,cupsQ,cupsP,Finset.mem_coe,Finset.mem_filter,Finset.mem_powerset] at hS ⊢
    obtain ⟨⟨d4,⟨v,hv⟩,N⟩,eh⟩:=hS
    have ey:v∈ P2:=by
     rcases Finset.mem_union.mp (d4 hv) with h1|h2
     ·exact absurd ⟨v,Finset.mem_inter.mpr ⟨hv,h1⟩⟩ eh
     ·exact h2
    obtain ⟨w,k,rfl⟩:=Finset.mem_image.mp ey
    refine ⟨filter_subset _ _,⟨w,Finset.mem_filter.mpr ⟨k,hv⟩⟩, ?_⟩
    intro a ha b hb c hc d C
    have h:=N (shift a) (Finset.mem_filter.mp ha).2 (shift b) (Finset.mem_filter.mp hb).2
     (shift c) (Finset.mem_filter.mp hc).2 (by simp [shift]; linarith) (by simp [shift]; linarith)
    dsimp only [shift] at h
    unfold ad at h ⊢
    simp only [aH,aQ] at h; linarith
   ·intro S1 o S2 q i
    simp only [pureP2,cupsQ,Finset.mem_coe,Finset.mem_filter,Finset.mem_powerset] at o q
    ext z; constructor
    ·intro hz
     have dj:z∈ P2:=by
      rcases Finset.mem_union.mp (o.1.1 hz) with h1|h2
      ·exact absurd ⟨z,Finset.mem_inter.mpr ⟨hz,h1⟩⟩ o.2
      ·exact h2
     obtain ⟨w,k,rfl⟩:=Finset.mem_image.mp dj
     have hw:w∈ P.filter (fun u↦shift u∈ S1):=Finset.mem_filter.mpr ⟨k,hz⟩
     dsimp only at i
     rw [i] at hw
     exact (Finset.mem_filter.mp hw).2
    ·intro hz
     have dj:z∈ P2:=by
      rcases Finset.mem_union.mp (q.1.1 hz) with h1|h2
      ·exact absurd ⟨z,Finset.mem_inter.mpr ⟨hz,h1⟩⟩ q.2
      ·exact h2
     obtain ⟨w,k,rfl⟩:=Finset.mem_image.mp dj
     have hw:w∈ P.filter (fun u↦shift u∈ S2):=Finset.mem_filter.mpr ⟨k,hz⟩
     dsimp only at i
     rw [← i] at hw
     exact (Finset.mem_filter.mp hw).2
  let enc2:Finset ℝ² → Finset ℝ²×Option ℝ²:=fun S↦
   let sp2:=P.filter (fun z↦shift z∈ S)
   (S∩P,if h2:sp2.Nonempty then some h2.choose else none)
  have dB:T.card≤(cupsP×ˢ optP).card:=by
   refine card_le_card_of_injOn enc2 ?_ ?_
   ·intro S hS
    simp only [T,cupsQ,Finset.mem_coe,Finset.mem_filter,Finset.mem_powerset] at hS
    obtain ⟨⟨_,_,N⟩,J⟩:=hS
    simp only [enc2,Finset.mem_coe,Finset.mem_product,cupsP,optP,Finset.mem_filter,
     Finset.mem_powerset,Finset.mem_insert,Finset.mem_image]
    refine ⟨⟨inter_subset_right,J,
     fun a ha b hb c hc↦N a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 c (Finset.mem_inter.mp hc).1⟩, ?_⟩
    split_ifs with h2
    ·right; exact ⟨h2.choose,(Finset.mem_filter.mp h2.choose_spec).1,rfl⟩
    ·left; rfl
   ·intro S1 o S2 q i
    simp only [T,cupsQ,Finset.mem_coe,Finset.mem_filter,Finset.mem_powerset] at o q
    obtain ⟨⟨dr,_,d1⟩,J⟩:=o
    obtain ⟨⟨ds,_,d3⟩,K⟩:=q
    simp only [enc2,Prod.mk.injEq] at i
    have dL: ∀ S:Finset ℝ²,(S∩P).Nonempty→ aq S→
      (P.filter (fun z↦shift z∈ S)).card≤1:=by
     intro S ⟨u,hu⟩ N
     refine card_le_one.mpr fun a ha b hb↦ ?_
     by_contra d
     have l:a∈ P:=(Finset.mem_filter.mp ha).1
     have dg:shift a∈ S:=(Finset.mem_filter.mp ha).2
     have m:b∈ P:=(Finset.mem_filter.mp hb).1
     have di:shift b∈ S:=(Finset.mem_filter.mp hb).2
     have dP:u∈ S:=(Finset.mem_inter.mp hu).1
     have X:u∈ P:=(Finset.mem_inter.mp hu).2
     have dv:a 0≠b 0:=fun e↦d (hdx a l b m e)
     rcases lt_or_gt_of_ne dv with I|dA
     ·have h1:=(aU (hsep u X (shift a) (mem_image_of_mem shift l))
       (by simp [shift]; linarith)).mp
       (N u dP (shift a) dg (shift b) di (hsep u X (shift a) (mem_image_of_mem shift l))
        (by simp [shift]; linarith))
      rw [dH] at h1
      have h2: |slope a b| ≤ Mslope:=
       le_sup' (f:=fun pq:ℝ²×ℝ² ↦ |slope pq.1 pq.2|)
        (b:=(a,b)) (mem_offDiag.mpr ⟨l,m,d⟩)
      linarith [R u X (shift a) (mem_image_of_mem shift l),le_abs_self (slope a b)]
     ·have h1:=(aU (hsep u X (shift b) (mem_image_of_mem shift m))
       (by simp [shift]; linarith)).mp
       (N u dP (shift b) di (shift a) dg (hsep u X (shift b) (mem_image_of_mem shift m))
        (by simp [shift]; linarith))
      rw [dH] at h1
      have h2: |slope b a| ≤ Mslope:=
       le_sup' (f:=fun pq:ℝ²×ℝ² ↦ |slope pq.1 pq.2|)
        (b:=(b,a)) (mem_offDiag.mpr ⟨m,l,Ne.symm d⟩)
      linarith [R u X (shift b) (mem_image_of_mem shift m),le_abs_self (slope b a)]
    have dC:S1∩P2=S2∩P2:=by
     have dN:P.filter (fun z↦shift z∈ S1)=P.filter (fun z↦shift z∈ S2):=by
      by_cases h1:(P.filter (fun z↦shift z∈ S1)).Nonempty<;>
      by_cases h2:(P.filter (fun z↦shift z∈ S2)).Nonempty
      ·simp only [h1,h2,dite_true,Option.some.injEq] at i
       have e1:P.filter (fun z↦shift z∈ S1)= {h1.choose}:=
        eq_singleton_iff_unique_mem.mpr ⟨h1.choose_spec,fun z hz↦
         card_le_one.mp (dL S1 J d1) z hz h1.choose h1.choose_spec⟩
       have e2:P.filter (fun z↦shift z∈ S2)= {h2.choose}:=
        eq_singleton_iff_unique_mem.mpr ⟨h2.choose_spec,fun z hz↦
         card_le_one.mp (dL S2 K d3) z hz h2.choose h2.choose_spec⟩
       rw [e1,e2,i.2]
      ·simp [h1,h2] at i
      ·simp [h1,h2] at i
      ·rw [not_nonempty_iff_eq_empty.mp h1,not_nonempty_iff_eq_empty.mp h2]
     ext z; constructor
     ·intro hz
      obtain ⟨w,k,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp hz).2
      have hw:w∈ P.filter (fun u↦shift u∈ S1):=Finset.mem_filter.mpr ⟨k,(Finset.mem_inter.mp hz).1⟩
      rw [dN] at hw
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2,mem_image_of_mem shift k⟩
     ·intro hz
      obtain ⟨w,k,rfl⟩:=Finset.mem_image.mp (Finset.mem_inter.mp hz).2
      have hw:w∈ P.filter (fun u↦shift u∈ S2):=Finset.mem_filter.mpr ⟨k,(Finset.mem_inter.mp hz).1⟩
      rw [← dN] at hw
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2,mem_image_of_mem shift k⟩
    calc S1=(S1∩P)∪(S1∩P2):=by
          rw [← inter_union_distrib_left]; exact (inter_eq_left.mpr dr).symm
      _=(S2∩P)∪(S2∩P2):=by rw [i.1,dC]
      _=S2:=by
          rw [← inter_union_distrib_left]; exact inter_eq_left.mpr ds
  calc ag Q=pureP2.card+T.card:=dI
    _≤ cupsP.card+(cupsP×ˢ optP).card:=Nat.add_le_add en dB
    _=cupsP.card+cupsP.card*optP.card:=by rw [card_product]
    _≤ cupsP.card+cupsP.card*(j+1):=Nat.add_le_add_left (Nat.mul_le_mul_left _ dF) _
    _=(j+2)*ag P:=by change cupsP.card+cupsP.card*(j+1)=(j+2)*cupsP.card; ring
 calc g (2*j)≤ af Q*ag Q:=ba dY dZ dl
   _≤((j+2)*af P)*((j+2)*ag P):=Nat.mul_le_mul d8 d9
   _=(j+2)^2*(af P*ag P):=by ring
   _=(j+2)^2*g j:=by rw [g, ← hm]
lemma cW (S:Finset ℝ²) (k:ℕ)
  (a b c:Fin k→ℝ)
  (C: ∀ i:Fin k, ∀ z∈ S,a i*z 0+b i*z 1+c i≠0):
  (S.image (fun z (i:Fin k)↦decide (0< a i*z 0+b i*z 1+c i))).card≤
   1+k*(k+1)/2:=by
 classical
 induction k with
 |zero=>
   calc (S.image _).card≤ Fintype.card (Fin 0→ Bool):=card_le_univ _
     _=1:=by simp
     _=1+0*(0+1)/2:=by norm_num
 |succ k ih=>
   let prevSig (z:ℝ²):Fin k→ Bool:=
    fun i↦decide (0< a i.castSucc*z 0+b i.castSucc*z 1+c i.castSucc)
   let lastBit (z:ℝ²):Bool:=
    decide (0< a (Fin.last k)*z 0+b (Fin.last k)*z 1+c (Fin.last k))
   let fullSig (z:ℝ²):Fin (k+1)→ Bool:=
    fun i↦decide (0< a i*z 0+b i*z 1+c i)
   let oldSigs:=S.image prevSig
   have dD:oldSigs.card≤1+k*(k+1)/2:=
    ih (fun i↦a i.castSucc) (fun i↦b i.castSucc) (fun i↦c i.castSucc)
     (fun i z hz↦C i.castSucc z hz)
   let splitSigs:=oldSigs.filter fun s↦
    (∃ z∈ S,prevSig z=s∧lastBit z=true)∧
    (∃ z∈ S,prevSig z=s∧lastBit z=false)
   have ds:(S.image fullSig).card≤ oldSigs.card+splitSigs.card:=by
    let pairs:=oldSigs.biUnion fun s↦
     if s∈ splitSigs then {(s,true),(s,false)}
     else if ∃ z∈ S,prevSig z=s∧lastBit z=true then {(s,true)}
     else {(s,false)}
    have dK:S.image (fun z↦(prevSig z,lastBit z))⊆ pairs:=by
     intro p hp
     obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
     refine mem_biUnion.mpr ⟨prevSig z,mem_image_of_mem prevSig hz, ?_⟩
     split_ifs with dI ht
     ·cases lastBit z<;> simp
     ·cases hb:lastBit z
      ·exfalso
       obtain ⟨w,hw,dO,dP⟩:=ht
       exact dI (Finset.mem_filter.mpr
        ⟨mem_image_of_mem prevSig hz,⟨w,hw,dO,dP⟩,⟨z,hz,rfl,hb⟩⟩)
      ·simp
     ·cases hb:lastBit z
      ·simp
      ·exact absurd ⟨z,hz,rfl,hb⟩ ht
    have dG:pairs.card≤ oldSigs.card+splitSigs.card:=by
     let fPair (s:Fin k→ Bool):Finset ((Fin k→ Bool)×Bool):=
      if s∈ splitSigs then {(s,true),(s,false)}
      else if ∃ z∈ S,prevSig z=s∧lastBit z=true then {(s,true)}
      else {(s,false)}
     calc pairs.card
         ≤ ∑ s∈ oldSigs,(fPair s).card:=card_biUnion_le
       _≤ ∑ s∈ oldSigs,(if s∈ splitSigs then 2 else 1):=by
             refine sum_le_sum fun s _↦ ?_
             dsimp only [fPair]
             split_ifs
             · exact (card_insert_le _ _).trans (by simp)
             · simp
             · simp
       _=oldSigs.card+splitSigs.card:=by
             have: ∀ s∈ oldSigs,(if s∈ splitSigs then (2:ℕ) else 1)=
                 1+(if s∈ splitSigs then 1 else 0):=fun s _↦by split_ifs<;> rfl
             rw [sum_congr rfl this,sum_add_distrib,sum_const,
               smul_eq_mul,mul_one, ← sum_filter]
             have dx:oldSigs.filter (fun s↦s∈ splitSigs)=splitSigs:=by
               ext s; simp only [Finset.mem_filter,and_iff_right_iff_imp]
               intro h; exact (Finset.mem_filter.mp h).1
             simp [dx]
    have I:(S.image fullSig).card≤(S.image (fun z↦(prevSig z,lastBit z))).card:=by
     let toFull:(Fin k→ Bool)×Bool→(Fin (k+1)→ Bool):=
      fun p i↦Fin.lastCases p.2 p.1 i
     have dz:S.image fullSig⊆(S.image (fun z↦(prevSig z,lastBit z))).image toFull:=by
      intro fs dy
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp dy
      refine Finset.mem_image.mpr ⟨(prevSig z,lastBit z),
       mem_image_of_mem _ hz, ?_⟩
      funext i
      refine Fin.lastCases ?_ ?_ i
      ·simp [toFull,lastBit,fullSig]
      ·intro j; simp [toFull,prevSig,fullSig]
     exact (card_le_card dz).trans card_image_le
    exact I.trans ((card_le_card dK).trans dG)
   have dJ:splitSigs.card≤ k+1:=by
    let al:=a (Fin.last k)
    let bl:=b (Fin.last k)
    let cl:=c (Fin.last k)
    let ℓ:Fin (k+1)→ℝ² →ℝ:=fun i z↦a i*z 0+b i*z 1+c i
    by_cases O:al=0∧bl=0
    ·have dw:splitSigs= ∅ :=by
      rw [eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨_,⟨z1,_,_,K⟩,⟨z2,_,_,N⟩⟩:=Finset.mem_filter.mp hs
      dsimp [lastBit] at K N
      have:a (Fin.last k)*z1 0+b (Fin.last k)*z1 1+c (Fin.last k)=
        a (Fin.last k)*z2 0+b (Fin.last k)*z2 1+c (Fin.last k):=by
       change al*z1 0+bl*z1 1+cl=al*z2 0+bl*z2 1+cl
       rw [O.1,O.2]; ring
      rw [this] at K; rw [K] at N; cases N
     simp [dw]
    ·have J:0< al^2+bl^2:=by
      by_contra h; push Not at h
      exact O ⟨by nlinarith,by nlinarith⟩
     let p0:ℝ²:=aW (-cl*al/(al^2+bl^2)) (-cl*bl/(al^2+bl^2))
     let dir:ℝ²:=aW (-bl) al
     let onLine (t:ℝ):ℝ²:=p0+t • dir
     have dN: ∀ t:ℝ,ℓ (Fin.last k) (onLine t)=0:=by
      intro t
      dsimp [ℓ,onLine,p0,dir]
      change al*(-cl*al/(al^2+bl^2)+t*(-bl))+
       bl*(-cl*bl/(al^2+bl^2)+t*al)+cl=0
      field_simp [J.ne']; ring
     have d: ∀ s∈ splitSigs, ∃ t:ℝ, ∀ i:Fin k,
       (s i=true→0<ℓ i.castSucc (onLine t))∧
       (s i=false→ℓ i.castSucc (onLine t)<0):=by
      intro s hs
      obtain ⟨_,⟨z1,dQ,dR,dk⟩,⟨z2,dl,dS,dm⟩⟩:=Finset.mem_filter.mp hs
      dsimp [lastBit] at dk dm
      have dU:0<ℓ (Fin.last k) z1:=of_decide_eq_true dk
      have dV:ℓ (Fin.last k) z2<0:=by
       have g:ℓ (Fin.last k) z2≤0:=by
        by_contra h; push Not at h
        have ht:decide (0< a (Fin.last k)*z2 0+b (Fin.last k)*z2 1+c (Fin.last k))=true:=
         decide_eq_true h
        rw [dm] at ht; cases ht
       exact lt_of_le_of_ne g (C (Fin.last k) z2 dl)
      let denom:ℝ:=ℓ (Fin.last k) z1- ℓ (Fin.last k) z2
      have E:0< denom:=by linarith
      let w:ℝ:= -ℓ (Fin.last k) z2/denom
      have d2:0< w:=div_pos (by linarith) E
      have d3:w<1:=(div_lt_one E).mpr (by linarith)
      let p:ℝ²:=w • z1+(1- w) • z2
      have dF:ℓ (Fin.last k) p=0:=by
       change a (Fin.last k)*(w*z1 0+(1- w)*z2 0)+
        b (Fin.last k)*(w*z1 1+(1- w)*z2 1)+c (Fin.last k)=0
       have h1:ℓ (Fin.last k) z1=a (Fin.last k)*z1 0+b (Fin.last k)*z1 1+c (Fin.last k):=rfl
       have h2:ℓ (Fin.last k) z2=a (Fin.last k)*z2 0+b (Fin.last k)*z2 1+c (Fin.last k):=rfl
       have dA:a (Fin.last k)*(w*z1 0+(1- w)*z2 0)+
         b (Fin.last k)*(w*z1 1+(1- w)*z2 1)+c (Fin.last k)=
         w*ℓ (Fin.last k) z1+(1- w)*ℓ (Fin.last k) z2:=by rw [h1,h2]; ring
       rw [dA]
       dsimp only [w,denom]
       have dt:ℓ (Fin.last k) z1- ℓ (Fin.last k) z2≠0:=E.ne'
       have du: -ℓ (Fin.last k) z2+ℓ (Fin.last k) z1≠0:=by linarith
       calc-ℓ (Fin.last k) z2/(ℓ (Fin.last k) z1- ℓ (Fin.last k) z2)*ℓ (Fin.last k) z1+
             (1- -ℓ (Fin.last k) z2/(ℓ (Fin.last k) z1- ℓ (Fin.last k) z2))*ℓ (Fin.last k) z2
           =(-ℓ (Fin.last k) z2*ℓ (Fin.last k) z1+
               ((ℓ (Fin.last k) z1- ℓ (Fin.last k) z2)- (-ℓ (Fin.last k) z2))*ℓ (Fin.last k) z2)/
             (ℓ (Fin.last k) z1- ℓ (Fin.last k) z2):=by
             field_simp [dt,du]
         _=0:=by
             have hz: -ℓ (Fin.last k) z2*ℓ (Fin.last k) z1+
                 (ℓ (Fin.last k) z1- ℓ (Fin.last k) z2- -ℓ (Fin.last k) z2)*ℓ (Fin.last k) z2=0:=by ring
             rw [hz,zero_div]
      let t:ℝ:=((p 0- p0 0)*(-bl)+(p 1- p0 1)*al)/(al^2+bl^2)
      have dE:p=onLine t:=by
       have x:al*(p 0- p0 0)+bl*(p 1- p0 1)=0:=by
        have:=dN 0
        change al*(p0 0+0*(-bl))+bl*(p0 1+0*al)+cl=0 at this
        change al*p 0+bl*p 1+cl=0 at dF
        linarith
       apply aw
       ·change p 0=p0 0+t*(-bl)
        dsimp only [t]; field_simp [J.ne']
        have dr:bl*(al*(p 0- p0 0)+bl*(p 1- p0 1))=0:=by rw [x,mul_zero]
        have dp:al*(al*(p 0- p0 0)+bl*(p 1- p0 1))=0:=by rw [x,mul_zero]
        linarith
       ·change p 1=p0 1+t*al
        dsimp only [t]; field_simp [J.ne']
        have dr:bl*(al*(p 0- p0 0)+bl*(p 1- p0 1))=0:=by rw [x,mul_zero]
        have dp:al*(al*(p 0- p0 0)+bl*(p 1- p0 1))=0:=by rw [x,mul_zero]
        linarith
      refine ⟨t,fun i↦ ?_⟩
      rw [← dE]
      have T:prevSig z1 i=s i:=congrFun dR i
      have U:prevSig z2 i=s i:=congrFun dS i
      have W:ℓ i.castSucc p=w*ℓ i.castSucc z1+(1- w)*ℓ i.castSucc z2:=by
       change a i.castSucc*(w*z1 0+(1- w)*z2 0)+
        b i.castSucc*(w*z1 1+(1- w)*z2 1)+c i.castSucc=
        w*(a i.castSucc*z1 0+b i.castSucc*z1 1+c i.castSucc)+
        (1- w)*(a i.castSucc*z2 0+b i.castSucc*z2 1+c i.castSucc)
       ring
      constructor
      ·intro di
       have p1:0<ℓ i.castSucc z1:=of_decide_eq_true (T.trans di)
       have p2:0<ℓ i.castSucc z2:=of_decide_eq_true (U.trans di)
       rw [W]; nlinarith
      ·intro dg
       have n1:ℓ i.castSucc z1<0:=by
        have g:ℓ i.castSucc z1≤0:=by
         by_contra h; push Not at h
         have:prevSig z1 i=true:=decide_eq_true h
         rw [T,dg] at this; cases this
        exact lt_of_le_of_ne g (C i.castSucc z1 dQ)
       have n2:ℓ i.castSucc z2<0:=by
        have g:ℓ i.castSucc z2≤0:=by
         by_contra h; push Not at h
         have:prevSig z2 i=true:=decide_eq_true h
         rw [U,dg] at this; cases this
        exact lt_of_le_of_ne g (C i.castSucc z2 dl)
       rw [W]; nlinarith
     let τ:(Fin k→ Bool)→ℝ:=fun s↦
      if hs:s∈ splitSigs then (d s hs).choose else 0
     have dT:Set.InjOn τ (splitSigs:Set (Fin k→ Bool)):=by
      intro s1 l s2 q y
      have h1:=(d s1 (Finset.mem_coe.mp l)).choose_spec
      have h2:=(d s2 (Finset.mem_coe.mp q)).choose_spec
      have dj:(d s1 (Finset.mem_coe.mp l)).choose=
        (d s2 (Finset.mem_coe.mp q)).choose:=by
       simpa [τ,Finset.mem_coe.mp l,Finset.mem_coe.mp q] using y
      funext i
      cases o:s1 i<;> cases v:s2 i
      ·rfl
      ·exfalso
       have n1:=(h1 i).2 o
       have p2:=(h2 i).1 v
       rw [dj] at n1; linarith
      ·exfalso
       have p1:=(h1 i).1 o
       have n2:=(h2 i).2 v
       rw [dj] at p1; linarith
      ·rfl
     let params:=splitSigs.image τ
     have d1:params.card=splitSigs.card:=card_image_of_injOn dT
     let m:=params.card
     by_cases dZ:m≤1
     ·omega
     let sorted:Fin m→ℝ:=fun r↦(params.orderEmbOfFin rfl) r
     have D:StrictMono sorted:=(params.orderEmbOfFin rfl).strictMono
     have dh: ∀ r:Fin m, ∃ s∈ splitSigs,τ s=sorted r:=by
      intro r
      have:sorted r∈ params:=orderEmbOfFin_mem params rfl r
      exact Finset.mem_image.mp this
     let rootOf (i:Fin k):ℝ:=
      let α:=a i.castSucc*(-bl)+b i.castSucc*al
      let β:=ℓ i.castSucc p0
      if α=0 then 0 else-β/α
     have X: ∀ (i:Fin k) (t:ℝ),
       ℓ i.castSucc (onLine t)=
        (a i.castSucc*(-bl)+b i.castSucc*al)*t+ℓ i.castSucc p0:=by
      intro i t
      change a i.castSucc*(p0 0+t*(-bl))+b i.castSucc*(p0 1+t*al)+c i.castSucc=
       (a i.castSucc*(-bl)+b i.castSucc*al)*t+
       (a i.castSucc*p0 0+b i.castSucc*p0 1+c i.castSucc)
      ring
     have G: ∀ r:Fin (m- 1), ∃ i:Fin k,
       sorted ⟨r.val,by omega⟩< rootOf i∧rootOf i< sorted ⟨r.val+1,by omega⟩:=by
      intro r
      obtain ⟨s1,l,R⟩:=dh ⟨r.val,by omega⟩
      obtain ⟨s2,q,dn⟩:=dh ⟨r.val+1,by omega⟩
      have dH:s1≠s2:=by
       intro e; rw [e,dn] at R
       have dB:(⟨r.val,by omega⟩:Fin m)<⟨r.val+1,by omega⟩:=by
        change r.val< r.val+1; omega
       have Y:=D dB
       rw [← R] at Y; exact (lt_irrefl _) Y
      have dv: ∃ i:Fin k,s1 i≠s2 i:=by
       by_contra V; push Not at V; exact dH (funext V)
      obtain ⟨i,hi⟩:=dv
      have h1:=(d s1 l).choose_spec i
      have h2:=(d s2 q).choose_spec i
      have dL:(d s1 l).choose=sorted ⟨r.val,by omega⟩:=by simpa [τ,l] using R
      have dM:(d s2 q).choose=sorted ⟨r.val+1,by omega⟩:=by simpa [τ,q] using dn
      rw [dL] at h1; rw [dM] at h2
      let α:=a i.castSucc*(-bl)+b i.castSucc*al
      let β:=ℓ i.castSucc p0
      have dY:sorted ⟨r.val,by omega⟩< sorted ⟨r.val+1,by omega⟩:=
       D (show (⟨r.val,by omega⟩:Fin m)<⟨r.val+1,by omega⟩ by simp [Fin.lt_def])
      refine ⟨i, ?_⟩
      dsimp [rootOf]
      cases o:s1 i<;> cases v:s2 i
      ·exact absurd (o.trans v.symm) hi
      ·have n1:=h1.2 o; have p2:=h2.1 v
       rw [X] at n1 p2
       have Q:0<α:=by nlinarith
       change sorted ⟨r.val,by omega⟩<(if α=0 then 0 else-β/α)∧
        (if α=0 then 0 else-β/α)< sorted ⟨r.val+1,by omega⟩
       rw [if_neg Q.ne']
       exact ⟨by rw [lt_div_iff₀ Q]; linarith,by rw [div_lt_iff₀ Q]; linarith⟩
      ·have p1:=h1.1 o; have n2:=h2.2 v
       rw [X] at p1 n2
       have P:α<0:=by nlinarith
       change sorted ⟨r.val,by omega⟩<(if α=0 then 0 else-β/α)∧
        (if α=0 then 0 else-β/α)< sorted ⟨r.val+1,by omega⟩
       rw [if_neg P.ne]
       exact ⟨by rw [lt_div_iff_of_neg P]; linarith,by rw [div_lt_iff_of_neg P]; linarith⟩
      ·exact absurd (o.trans v.symm) hi
     have I:Function.Injective (fun r:Fin (m- 1)↦(G r).choose):=by
      intro r1 r2 y
      have h1:=(G r1).choose_spec
      have h2:=(G r2).choose_spec
      dsimp only at y
      rw [y] at h1
      by_contra dC
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne dC) with dX|dW
      ·have g:sorted ⟨r1.val+1,by omega⟩≤ sorted ⟨r2.val,by omega⟩:=
        D.monotone (by simp [Fin.le_def]; omega)
       linarith
      ·have g:sorted ⟨r2.val+1,by omega⟩≤ sorted ⟨r1.val,by omega⟩:=
        D.monotone (by simp [Fin.le_def]; omega)
       linarith
     have d0:m- 1≤ k:=by
      simpa using Fintype.card_le_of_injective _ I
     omega
   have dq:1+k*(k+1)/2+(k+1)=1+(k+1)*(k+1+1)/2:=by
    have h1:(k+1)*(k+1+1)=k*(k+1)+2*(k+1):=by ring
    rw [h1,Nat.add_mul_div_left _ _ (by norm_num:0<2)]
    omega
   calc (S.image fullSig).card≤ oldSigs.card+splitSigs.card:=ds
     _≤(1+k*(k+1)/2)+(k+1):=Nat.add_le_add dD dJ
     _=1+(k+1)*(k+1+1)/2:=dq
end Erdos838
end
section
open Real Finset
open scoped BigOperators EuclideanGeometry
open Filter Asymptotics EuclideanGeometry
namespace Erdos838
lemma bP:g 1=1:=by
 classical
 have m:1≤ g 1:=aS (by norm_num)
 have h:g 1≤ af (au 1)*ag (au 1):=
  ba (a0 1) (bm 1) (bt 1)
 have k:af (au 1)≤1:=by
  unfold af
  have d:(au 1).powerset.card=2:=by simp [a0]
  have a:(∅ :Finset ℝ²)∈(au 1).powerset:=by simp
  have c:(∅ :Finset ℝ²) ∉ (au 1).powerset.filter
    (fun S:Finset ℝ² ↦S.Nonempty∧ao S):=by simp
  have i:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr
   ⟨filter_subset _ _,fun e↦c (by rw [e]; exact a)⟩)
  omega
 have l:ag (au 1)≤1:=by
  unfold ag
  have d:(au 1).powerset.card=2:=by simp [a0]
  have a:(∅ :Finset ℝ²)∈(au 1).powerset:=by simp
  have c:(∅ :Finset ℝ²) ∉ (au 1).powerset.filter
    (fun S:Finset ℝ² ↦S.Nonempty∧aq S):=by simp
  have i:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr
   ⟨filter_subset _ _,fun e↦c (by rw [e]; exact a)⟩)
  omega
 have:g 1≤1:=h.trans (by nlinarith)
 omega
lemma cI (k:ℕ):
  logb 2 (g (2^k):ℝ)≤(k:ℝ)^2+3*(k:ℝ):=by
 have h1:g 2≤9:=by
  have:=br (j:=1) le_rfl
  rw [bP] at this; norm_num at this; exact this
 have i:logb 2 (9:ℝ)≤4:=by
  calc logb 2 (9:ℝ)
      ≤ logb 2 ((2:ℝ)^(4:ℕ)):=
        logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    _=4:=by rw [logb_pow,logb_self_eq_one (by norm_num)]; norm_num
 induction k with
 |zero=> simp [bP]
 |succ k ih=>
   by_cases hk:k=0
   ·subst hk
    have l:(0:ℝ)<(g 2:ℝ):=Nat.cast_pos.mpr (aS (by norm_num))
    calc logb 2 (g (2^(0+1)):ℝ)
        =logb 2 (g 2:ℝ):=by norm_num
      _≤ logb 2 (9:ℝ):=logb_le_logb_of_le (by norm_num) l (by exact_mod_cast h1)
      _≤4:=i
      _=((0+1:ℕ):ℝ)^2+3*((0+1:ℕ):ℝ):=by norm_num
   ·have a:1≤2^k:=Nat.one_le_two_pow
    have m:g (2^(k+1))≤(2^k+2)^2*g (2^k):=by
     rw [show 2^(k+1)=2*2^k by ring]
     exact br a
    have c:(2^k+2:ℕ)≤2^(k+1):=by
     have:2≤2^k:=by
      have:=Nat.pow_le_pow_right (by norm_num:0<2) (by omega:1≤ k)
      simpa using this
     rw [show 2^(k+1)=2^k+2^k by ring]; omega
    have o:g (2^(k+1))≤(2^(k+1))^2*g (2^k):=
     m.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left c 2))
    have e:(0:ℝ)<(g (2^k):ℝ):=Nat.cast_pos.mpr (aS a)
    have h:(0:ℝ)<(g (2^(k+1)):ℝ):=Nat.cast_pos.mpr (aS Nat.one_le_two_pow)
    have q:logb 2 (g (2^(k+1)):ℝ)≤
      2*((k:ℝ)+1)+logb 2 (g (2^k):ℝ):=by
     calc logb 2 (g (2^(k+1)):ℝ)
         ≤ logb 2 (((2^(k+1):ℕ)^2*g (2^k):ℕ):ℝ):=
           logb_le_logb_of_le (by norm_num) h (Nat.cast_le.mpr o)
       _=logb 2 ((2:ℝ)^(2*(k+1))*(g (2^k):ℝ)):=by
           congr 1; push_cast; ring
       _=logb 2 ((2:ℝ)^(2*(k+1)))+logb 2 (g (2^k):ℝ):=
           logb_mul (by positivity) e.ne'
       _=2*((k:ℝ)+1)+logb 2 (g (2^k):ℝ):=by
           rw [logb_pow,logb_self_eq_one (by norm_num)]; push_cast; ring
    have d:((k+1:ℕ):ℝ)=(k:ℝ)+1:=Nat.cast_succ k
    rw [d]; nlinarith
lemma cG {n:ℕ} (hn:1≤ n):
  logb 2 (g n:ℝ)≤(logb 2 (n:ℝ))^2+5*logb 2 (n:ℝ)+4:=by
 let k:ℕ:=Nat.log 2 n+1
 have c:n≤2^k:=(Nat.lt_pow_succ_log_self (by norm_num) n).le
 have h:(k:ℝ)≤ logb 2 (n:ℝ)+1:=by
  have d:(2:ℝ)^(Nat.log 2 n)≤(n:ℝ):=by
   exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have l:(Nat.log 2 n:ℝ)≤ logb 2 (n:ℝ):=by
   have:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) (by positivity) d
   rwa [logb_pow,logb_self_eq_one (by norm_num),mul_one] at this
  have e:(k:ℝ)=(Nat.log 2 n:ℝ)+1:=Nat.cast_succ _
  linarith
 have m:0≤ logb 2 (n:ℝ):=
  logb_nonneg (by norm_num) (by exact_mod_cast hn)
 have a:(0:ℝ)<(g n:ℝ):=Nat.cast_pos.mpr (aS hn)
 calc logb 2 (g n:ℝ)
     ≤ logb 2 (g (2^k):ℝ):=
       logb_le_logb_of_le (by norm_num) a (Nat.cast_le.mpr (bO c))
   _≤(k:ℝ)^2+3*(k:ℝ):=cI k
   _≤(logb 2 (n:ℝ)+1)^2+3*(logb 2 (n:ℝ)+1):=by
       have i:(0:ℝ)≤ k:=Nat.cast_nonneg k
       nlinarith
   _=(logb 2 (n:ℝ))^2+5*logb 2 (n:ℝ)+4:=by ring
lemma bk {ε:ℝ} (hε:0<ε):
  ∀ᶠ n:ℕ in atTop,logb 2 (g n:ℝ)/(logb 2 (n:ℝ))^2≤1+ε:=by
 have a:Tendsto (fun n:ℕ↦logb 2 (n:ℝ)) atTop atTop:=
  Real.tendsto_logb_atTop (by norm_num)|>.comp tendsto_natCast_atTop_atTop
 filter_upwards [Filter.eventually_ge_atTop (2:ℕ),a.eventually_ge_atTop (10/ε)] with n hn hL
 have hL_pos:0< logb 2 (n:ℝ):=lt_of_lt_of_le (div_pos (by norm_num) hε) hL
 have c:=cG (by omega:1≤ n)
 rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
 have h1:5*logb 2 (n:ℝ)+4≤9*logb 2 (n:ℝ):=by
  have:1≤ logb 2 (n:ℝ):=by
   calc (1:ℝ)=logb 2 (2:ℝ):=(logb_self_eq_one (by norm_num)).symm
     _≤ logb 2 (n:ℝ):=logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  linarith
 have h2:10≤ logb 2 (n:ℝ)*ε:=(div_le_iff₀ hε).mp hL
 nlinarith
def ae (X:Finset ℝ²) (v:ℝ²) (t:ℝ):Finset (Finset ℝ²):=
 open scoped Classical in
 X.powerset.filter fun S↦
  ao S∧v∈ S∧(∀ w∈ S,w 0≤ v 0)∧(∀ w∈ S,w≠v→ t≤ slope w v)
def an (X:Finset ℝ²) (v:ℝ²) (t:ℝ):Finset (Finset ℝ²):=
 open scoped Classical in
 X.powerset.filter fun S↦
  aq S∧v∈ S∧(∀ w∈ S,w 0≤ v 0)∧(∀ w∈ S,w≠v→ slope w v≤ t)
lemma cX {X:Finset ℝ²} {v:ℝ²} (hv:v∈ X) (t:ℝ):
  ({v}:Finset ℝ²)∈ ae X v t:=by
 classical
 unfold ae
 simp only [Finset.mem_filter,Finset.mem_powerset,Finset.singleton_subset_iff]
 refine ⟨hv, ?_,Finset.mem_singleton_self v,fun w hw↦by rw [Finset.mem_singleton.mp hw],
  fun w hw e↦absurd (Finset.mem_singleton.mp hw) e⟩
 intro a ha b hb c hc d _
 simp only [Finset.mem_singleton] at ha hb hc
 subst ha; subst hb; exact absurd d (lt_irrefl _)
lemma cY {X:Finset ℝ²} {v:ℝ²} (hv:v∈ X) (t:ℝ):
  ({v}:Finset ℝ²)∈ an X v t:=by
 classical
 unfold an
 simp only [Finset.mem_filter,Finset.mem_powerset,Finset.singleton_subset_iff]
 refine ⟨hv, ?_,Finset.mem_singleton_self v,fun w hw↦by rw [Finset.mem_singleton.mp hw],
  fun w hw e↦absurd (Finset.mem_singleton.mp hw) e⟩
 intro a ha b hb c hc d _
 simp only [Finset.mem_singleton] at ha hb hc
 subst ha; subst hb; exact absurd d (lt_irrefl _)
lemma aI {X:Finset ℝ²} {v:ℝ²} (hv:v∈ X) (t:ℝ):
  1≤(ae X v t).card:=
 card_pos.mpr ⟨{v},cX hv t⟩
lemma aY {X:Finset ℝ²} {v:ℝ²} (hv:v∈ X) (t:ℝ):
  1≤(an X v t).card:=
 card_pos.mpr ⟨{v},cY hv t⟩
lemma bj (X:Finset ℝ²) (v:ℝ²) (t:ℝ):
  (ae X v t).card≤ af X:=by
 classical
 unfold ae af
 refine card_le_card fun S hS↦ ?_
 simp only [Finset.mem_filter,Finset.mem_powerset] at hS ⊢
 exact ⟨hS.1,⟨v,hS.2.2.1⟩,hS.2.1⟩
lemma bK (X:Finset ℝ²) (v:ℝ²) (t:ℝ):
  (an X v t).card≤ ag X:=by
 classical
 unfold an ag
 refine card_le_card fun S hS↦ ?_
 simp only [Finset.mem_filter,Finset.mem_powerset] at hS ⊢
 exact ⟨hS.1,⟨v,hS.2.2.1⟩,hS.2.1⟩
lemma bH (X:Finset ℝ²) (v:ℝ²) {t₁ t₂:ℝ} (h:t₁≤ t₂):
  ae X v t₂⊆ ae X v t₁:=by
 classical
 intro S hS
 simp only [ae,Finset.mem_filter] at hS ⊢
 exact ⟨hS.1,hS.2.1,hS.2.2.1,hS.2.2.2.1,fun w hw a↦h.trans (hS.2.2.2.2 w hw a)⟩
lemma cq (X:Finset ℝ²) (v:ℝ²) {t₁ t₂:ℝ} (h:t₁≤ t₂):
  an X v t₁⊆ an X v t₂:=by
 classical
 intro S hS
 simp only [an,Finset.mem_filter] at hS ⊢
 exact ⟨hS.1,hS.2.1,hS.2.2.1,hS.2.2.2.1,fun w hw a↦(hS.2.2.2.2 w hw a).trans h⟩
def ah (X:Finset ℝ²) (v:ℝ²) (t:ℝ):ℝ:=
 logb 2 ((ae X v t).card:ℝ)
def ai (X:Finset ℝ²) (v:ℝ²) (t:ℝ):ℝ:=
 logb 2 ((an X v t).card:ℝ)
lemma bd {X:Finset ℝ²} {v:ℝ²} (hv:v∈ X) (t:ℝ):0≤ ah X v t:=
 logb_nonneg (by norm_num) (by exact_mod_cast aI hv t)
lemma bh {X:Finset ℝ²} {v:ℝ²} (hv:v∈ X) (t:ℝ):0≤ ai X v t:=
 logb_nonneg (by norm_num) (by exact_mod_cast aY hv t)
lemma bo {X:Finset ℝ²} {v:ℝ²} (hv:v∈ X) (t:ℝ):
  ah X v t≤ logb 2 (af X:ℝ):=
 logb_le_logb_of_le (by norm_num)
  (Nat.cast_pos.mpr (aI hv t))
  (Nat.cast_le.mpr (bj X v t))
lemma bp {X:Finset ℝ²} {v:ℝ²} (hv:v∈ X) (t:ℝ):
  ai X v t≤ logb 2 (ag X:ℝ):=
 logb_le_logb_of_le (by norm_num)
  (Nat.cast_pos.mpr (aY hv t))
  (Nat.cast_le.mpr (bK X v t))
lemma bc {X:Finset ℝ²} {v:ℝ²} (hv:v∈ X) {t₁ t₂:ℝ} (h:t₁≤ t₂):
  ah X v t₂≤ ah X v t₁:=
 logb_le_logb_of_le (by norm_num)
  (Nat.cast_pos.mpr (aI hv t₂))
  (Nat.cast_le.mpr (card_le_card (bH X v h)))
lemma be {X:Finset ℝ²} {v:ℝ²} (hv:v∈ X) {t₁ t₂:ℝ} (h:t₁≤ t₂):
  ai X v t₁≤ ai X v t₂:=
 logb_le_logb_of_le (by norm_num)
  (Nat.cast_pos.mpr (aY hv t₁))
  (Nat.cast_le.mpr (card_le_card (cq X v h)))
lemma b2 {X:Finset ℝ²} (hdx:ak X)
  (hnt:NonTrilinear (X:Set ℝ²))
  {e f:ℝ²} (he:e∈ X) (hf:f∈ X) (g:e 0< f 0):
  2*(ae X e (slope e f)).card≤(ae X f (slope e f)).card:=by
 classical
 set θ:=slope e f
 let src:=ae X e θ
 let dst:=ae X f θ
 let keep (S:Finset ℝ²):Finset ℝ²:=insert f S
 let drop (S:Finset ℝ²):Finset ℝ²:=insert f (S.erase e)
 have K: ∀ w∈ X,w 0< e 0→θ≤ slope w e→θ< slope w e:=by
  intro w hw N dr
  refine lt_of_le_of_ne dr fun dn↦ ?_
  have dt:ad w e f=0:=by
   rw [bb N g]
   change (e 0- w 0)*(f 0- e 0)*(θ- slope w e)=0
   rw [dn]; ring
  exact hnt hw he hf
   (fun e1↦N.ne (congrArg (fun z:ℝ² ↦z 0) e1))
   (fun e2↦g.ne (congrArg (fun z:ℝ² ↦z 0) e2))
   (fun e3↦(N.trans g).ne (congrArg (fun z:ℝ² ↦z 0) e3))
   (aD dt)
 have V: ∀ S∈ src,keep S∈ dst:=by
  intro S hS
  simp only [src,dst,keep,ae,Finset.mem_filter,Finset.mem_powerset] at hS ⊢
  obtain ⟨k,Q,dm,y,C⟩:=hS
  have I: ∀ w∈ S,w 0< f 0:=fun w hw↦(y w hw).trans_lt g
  refine ⟨insert_subset hf k, ?_,mem_insert_self f S, ?_, ?_⟩
  ·intro a ha b hb c hc d l
   rcases Finset.mem_insert.mp ha with v|ha<;>
   rcases Finset.mem_insert.mp hb with x|hb<;>
   rcases Finset.mem_insert.mp hc with D|hc
   ·rw [v,x] at d; linarith
   ·rw [v,x] at d; linarith
   ·rw [v] at d; rw [D] at l; linarith
   ·rw [v] at d; linarith [I b hb]
   ·rw [x,D] at l; linarith
   ·rw [x] at l; linarith [I c hc]
   ·rw [D] at l ⊢
    apply (ar d l).mpr
    rcases eq_or_lt_of_le (y b hb) with i|i
    ·have di:b=e:=hdx b (k hb) e he i
     subst di
     exact K a (k ha) d (C a ha (fun e1↦d.ne (congrArg (fun z:ℝ² ↦z 0) e1)))
    ·have dh:θ< slope b e:=K b (k hb) i
      (C b hb (fun e1↦i.ne (congrArg (fun z:ℝ² ↦z 0) e1)))
     have R:=a9 i g
      ((ar i g).mpr dh)
     have dw:=(ar d i).mp (Q a ha b hb e dm d i)
     linarith
   ·exact Q a ha b hb c hc d l
  ·intro w hw
   rcases Finset.mem_insert.mp hw with rfl|hw
   ·exact le_rfl
   ·exact (I w hw).le
  ·intro w hw J
   rcases Finset.mem_insert.mp hw with rfl|hw
   ·exact absurd rfl J
   ·rcases eq_or_lt_of_le (y w hw) with o|o
    ·rw [hdx w (k hw) e he o]
    ·have dv:=K w (k hw) o
      (C w hw (fun e1↦o.ne (congrArg (fun z:ℝ² ↦z 0) e1)))
     have R:=a9 o g
      ((ar o g).mpr dv)
     exact R.1.le
 have dl: ∀ S∈ src,drop S∈ dst:=by
  intro S hS
  have hk:=V S hS
  simp only [dst,keep,drop,ae,Finset.mem_filter,Finset.mem_powerset] at hk ⊢
  have m:insert f (S.erase e)⊆ insert f S:=
   insert_subset_insert f (erase_subset e S)
  exact ⟨m.trans hk.1,
   fun a ha b hb c hc↦hk.2.1 a (m ha) b (m hb) c (m hc),
   mem_insert_self f _,
   fun w hw↦hk.2.2.2.1 w (m hw),
   fun w hw J↦hk.2.2.2.2 w (m hw) J⟩
 have dq:Set.InjOn keep (src:Set (Finset ℝ²)):=by
  intro S1 h1 S2 h2 q
  have E:f ∉ S1:=fun hm↦by
   have:=(Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.2.2.1 f hm; linarith
  have G:f ∉ S2:=fun hm↦by
   have:=(Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.2.2.1 f hm; linarith
  have:=congrArg (fun T:Finset ℝ² ↦T.erase f) q
  simpa [keep,E,G] using this
 have dk:Set.InjOn drop (src:Set (Finset ℝ²)):=by
  intro S1 h1 S2 h2 q
  have O:=(Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
  have P:=(Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
  have E:f ∉ S1.erase e:=fun hm↦by
   have:=O.2.2.1 f (Finset.mem_erase.mp hm).2; linarith
  have G:f ∉ S2.erase e:=fun hm↦by
   have:=P.2.2.1 f (Finset.mem_erase.mp hm).2; linarith
  have dp:S1.erase e=S2.erase e:=by
   have:=congrArg (fun T:Finset ℝ² ↦T.erase f) q
   simpa [drop,E,G] using this
  calc S1=insert e (S1.erase e):=(insert_erase O.2.1).symm
    _=insert e (S2.erase e):=by rw [dp]
    _=S2:=insert_erase P.2.1
 have dj:Disjoint (src.image keep) (src.image drop):=by
  rw [disjoint_left]
  intro T Y dg
  obtain ⟨S1,W,rfl⟩:=Finset.mem_image.mp Y
  obtain ⟨S2,_,q⟩:=Finset.mem_image.mp dg
  have U:e∈ keep S1:=mem_insert_of_mem (Finset.mem_filter.mp W).2.2.1
  rw [← q] at U
  have ds:e≠f:=fun eq↦g.ne (congrArg (fun z:ℝ² ↦z 0) eq)
  rcases Finset.mem_insert.mp U with h|h
  ·exact ds h
  ·exact (Finset.mem_erase.mp h).1 rfl
 have du:src.image keep∪src.image drop⊆ dst:=by
  intro T hT
  rcases Finset.mem_union.mp hT with h1|h2
  ·obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp h1; exact V S hS
  ·obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp h2; exact dl S hS
 calc 2*src.card=src.card+src.card:=by omega
   _=(src.image keep).card+(src.image drop).card:=by
       rw [card_image_of_injOn dq,card_image_of_injOn dk]
   _=(src.image keep∪src.image drop).card:=(card_union_of_disjoint dj).symm
   _≤ dst.card:=card_le_card du
lemma de {X:Finset ℝ²} (hdx:ak X) (hnt:NonTrilinear (X:Set ℝ²))
  {e f:ℝ²} (he:e∈ X) (hf:f∈ X) (d:e 0< f 0):
  1≤ ah X f (slope e f)- ah X e (slope e f):=by
 have h2:=b2 hdx hnt he hf d
 have a:(0:ℝ)<(ae X e (slope e f)).card:=
  Nat.cast_pos.mpr (aI he _)
 have h:(0:ℝ)<(ae X f (slope e f)).card:=
  Nat.cast_pos.mpr (aI hf _)
 unfold ah
 have c:(2:ℝ)*((ae X e (slope e f)).card:ℝ)≤
   ((ae X f (slope e f)).card:ℝ):=by
  exact_mod_cast h2
 have g:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2)
  (mul_pos (by norm_num) a) c
 rw [logb_mul (by norm_num) a.ne',logb_self_eq_one (by norm_num)] at g
 linarith
lemma dd {X:Finset ℝ²} (hdx:ak X)
  (hnt:NonTrilinear (X:Set ℝ²))
  {e f:ℝ²} (he:e∈ X) (hf:f∈ X) (o:e 0< f 0):
  2*(an X e (slope e f)).card≤(an X f (slope e f)).card:=by
 classical
 have h: ∀ p q:ℝ²,slope (aa p) (aa q)= -slope p q:=by
  intro p q
  unfold slope aa
  simp only [LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,aH,aQ]
  ring
 have i: ∀ v t,(an X v t).card=
   (ae (X.image aa) (aa v) (-t)).card:=by
  intro v t
  refine card_bij (fun S _↦S.image aa) ?_ ?_ ?_
  ·intro S hS
   simp only [an,ae,Finset.mem_filter,Finset.mem_powerset] at hS ⊢
   refine ⟨image_subset_image hS.1,aP hS.2.1,
    mem_image_of_mem aa hS.2.2.1, ?_, ?_⟩
   ·intro w hw; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw
    exact hS.2.2.2.1 u hu
   ·intro w hw d; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw
    rw [h]
    have g:u≠v:=fun eq↦d (by rw [eq])
    linarith [hS.2.2.2.2 u hu g]
  ·intro S1 _ S2 _ k
   exact image_injective aa.injective k
  ·intro T hT
   simp only [ae,Finset.mem_filter,Finset.mem_powerset] at hT
   refine ⟨T.image aa, ?_, ?_⟩
   ·simp only [an,Finset.mem_filter,Finset.mem_powerset]
    have D:T.image aa⊆ X:=by
     intro u hu; obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
     obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (hT.1 hw)
     have:aa (aa x)=x:=aa.left_inv x
     rw [this]; exact hx
    refine ⟨D,aR hT.2.1, ?_, ?_, ?_⟩
    ·have hv:=mem_image_of_mem aa hT.2.2.1
     have c: ∀ p:ℝ²,aa (aa p)=p:=fun p↦by apply aw<;> simp [aa]
     change aa (aa v)∈ T.image aa at hv
     rwa [c v] at hv
    ·intro u hu; obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
     have:=hT.2.2.2.1 w hw
     have P:(aa v) 0=v 0:=rfl
     have Q:(aa w) 0=w 0:=rfl
     linarith
    ·intro u hu d; obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
     have c: ∀ p:ℝ²,aa (aa p)=p:=fun p↦by apply aw<;> simp [aa]
     have g:w≠aa v:=fun eq↦d (by rw [eq,c v])
     have O:=hT.2.2.2.2 w hw g
     have:slope (aa w) v= -slope w (aa v):=by
      have:=h w (aa v)
      rwa [c v] at this
     linarith
   ·have c: ∀ p:ℝ²,aa (aa p)=p:=fun p↦by apply aw<;> simp [aa]
    ext z; constructor
    ·intro hz; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
     rwa [c w]
    ·intro hz
     exact Finset.mem_image.mpr ⟨aa z,mem_image_of_mem aa hz,c z⟩
 have m:ak (X.image aa):=by
  intro a ha b hb l
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hb
  rw [hdx p hp q hq l]
 have C:NonTrilinear ((X.image aa:Finset ℝ²):Set ℝ²):=by
  intro x hx y hy z hz G K I hc
  obtain ⟨x',E,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨y',J,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨z',N,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
  apply hnt E J N (fun e1↦G (by rw [e1])) (fun e2↦K (by rw [e2]))
   (fun e3↦I (by rw [e3]))
  exact aD (by
   have:=aO hc; rw [aV] at this; linarith)
 rw [i e (slope e f),i f (slope e f), ← h e f]
 exact b2 m C (mem_image_of_mem aa he)
  (mem_image_of_mem aa hf) o
lemma b6 {X:Finset ℝ²} (hdx:ak X) (hnt:NonTrilinear (X:Set ℝ²))
  {e f:ℝ²} (he:e∈ X) (hf:f∈ X) (d:e 0< f 0):
  1≤ ai X f (slope e f)- ai X e (slope e f):=by
 have h2:=dd hdx hnt he hf d
 have a:(0:ℝ)<(an X e (slope e f)).card:=
  Nat.cast_pos.mpr (aY he _)
 unfold ai
 have c:(2:ℝ)*((an X e (slope e f)).card:ℝ)≤
   ((an X f (slope e f)).card:ℝ):=by
  exact_mod_cast h2
 have g:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2)
  (mul_pos (by norm_num) a) c
 rw [logb_mul (by norm_num) a.ne',logb_self_eq_one (by norm_num)] at g
 linarith
def aT (X:Finset ℝ²) (s:ℝ) (mA mB:ℕ) (v:ℝ²):
  Fin mA→ Fin (mB+1):=
 open scoped Classical in
 fun i↦
  let P (b:ℕ):Prop:=
   b=mB∨ ∃ t:ℝ,(i:ℕ)+1≤ ⌊ah X v t/s⌋₊ ∧mB- ⌊ai X v t⌋₊ =b
  have a: ∃ b:ℕ,P b:=⟨mB,Or.inl rfl⟩
  let bmin:=Nat.find a
  have c:bmin≤ mB:=Nat.find_min' a (Or.inl rfl)
  ⟨bmin,Nat.lt_succ_of_le c⟩
lemma cx {X:Finset ℝ²} (hdx:ak X) (hnt:NonTrilinear (X:Set ℝ²))
  {s:ℝ} (hs:1≤ s):
  let A:=logb 2 (af X:ℝ)
  let B:=logb 2 (ag X:ℝ)
  let Z:=A+B
  ∃ T:Finset ℝ²,T⊆ X∧
   (X.card:ℝ)≤(T.card:ℝ)*(2+Z)^(Z/s)∧
   ∀ e∈ T, ∀ f∈ T,e 0< f 0→
    1≤ ah X f (slope e f)- ah X e (slope e f)∧
    ah X f (slope e f)- ah X e (slope e f)< s∧
    1≤ ai X f (slope e f)- ai X e (slope e f)∧
    ai X f (slope e f)- ai X e (slope e f)< s:=by
 classical
 intro A B Z
 by_cases J:X= ∅
 ·subst J; exact ⟨∅,Subset.refl _,by simp,fun e he↦by simp at he⟩
 have C:X.Nonempty:=nonempty_iff_ne_empty.mpr J
 have G:0≤ A:=by
  obtain ⟨v,hv⟩:=C
  exact (bd hv 0).trans (bo hv 0)
 have I:0≤ B:=by
  obtain ⟨v,hv⟩:=C
  exact (bh hv 0).trans (bp hv 0)
 let mA:ℕ:= ⌊A/s⌋₊
 let mB:ℕ:= ⌊B⌋₊
 let mA':ℕ:= ⌊A⌋₊
 let mB':ℕ:= ⌊B/s⌋₊
 let Xf:=X.image aa
 have dk:af Xf=ag X:=by
  unfold af ag
  refine card_bij (fun S _↦S.image aa) ?_ ?_ ?_
  ·intro S hS
   simp only [Finset.mem_filter,Finset.mem_powerset] at hS ⊢
   have d: ∀ p:ℝ²,aa (aa p)=p:=fun p↦by apply aw<;> simp [aa]
   refine ⟨fun x hx↦ ?_,hS.2.1.image aa,aR hS.2.2⟩
   obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp (hS.1 hw)
   rwa [d z]
  ·intro S1 _ S2 _ l; exact image_injective aa.injective l
  ·intro T hT
   simp only [Finset.mem_filter,Finset.mem_powerset] at hT
   have d: ∀ p:ℝ²,aa (aa p)=p:=fun p↦by apply aw<;> simp [aa]
   refine ⟨T.image aa, ?_, ?_⟩
   ·simp only [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨image_subset_image hT.1,hT.2.1.image aa,aP hT.2.2⟩
   ·ext z; constructor
    ·intro hz; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; rwa [d w]
    ·intro hz; exact Finset.mem_image.mpr ⟨aa z,mem_image_of_mem aa hz,d z⟩
 have ds:ag Xf=af X:=by
  unfold af ag
  refine card_bij (fun S _↦S.image aa) ?_ ?_ ?_
  ·intro S hS
   simp only [Finset.mem_filter,Finset.mem_powerset] at hS ⊢
   have d: ∀ p:ℝ²,aa (aa p)=p:=fun p↦by apply aw<;> simp [aa]
   refine ⟨fun x hx↦ ?_,hS.2.1.image aa,aP hS.2.2⟩
   obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp (hS.1 hw)
   rwa [d z]
  ·intro S1 _ S2 _ l; exact image_injective aa.injective l
  ·intro T hT
   simp only [Finset.mem_filter,Finset.mem_powerset] at hT
   have d: ∀ p:ℝ²,aa (aa p)=p:=fun p↦by apply aw<;> simp [aa]
   refine ⟨T.image aa, ?_, ?_⟩
   ·simp only [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨image_subset_image hT.1,hT.2.1.image aa,aR hT.2.2⟩
   ·ext z; constructor
    ·intro hz; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; rwa [d w]
    ·intro hz; exact Finset.mem_image.mpr ⟨aa z,mem_image_of_mem aa hz,d z⟩
 let code (v:ℝ²):(Fin mA→ Fin (mB+1))×(Fin mB'→ Fin (mA'+1)):=
  (aT X s mA mB v,aT Xf s mB' mA' (aa v))
 let codes:=X.image code
 have dq:codes.Nonempty:=C.image code
 obtain ⟨c,_,dj⟩:=exists_max_image codes
  (fun c'↦(X.filter fun v↦code v=c').card) dq
 let T:=X.filter fun v↦code v=c
 have dC:X.card= ∑ c'∈ codes,(X.filter fun v↦code v=c').card:=by
  have:=card_eq_sum_card_fiberwise (f:=code) (s:=X) (t:=codes)
   (fun v hv↦mem_image_of_mem code hv)
  exact this
 have dx:X.card≤ codes.card*T.card:=by
  rw [dC]
  calc ∑ c'∈ codes,(X.filter fun v↦code v=c').card
      ≤ ∑ _c'∈ codes,T.card:=sum_le_sum fun c' di↦dj c' di
    _=codes.card*T.card:=by rw [sum_const,smul_eq_mul]
 have dp:codes.card≤(mB+1)^mA*(mA'+1)^mB':=by
  calc codes.card
      ≤ Fintype.card ((Fin mA→ Fin (mB+1))×(Fin mB'→ Fin (mA'+1))):=
        card_le_univ _
    _=(mB+1)^mA*(mA'+1)^mB':=by
        simp [Fintype.card_prod,Fintype.card_fin]
 have dr:(codes.card:ℝ)≤(2+Z)^(Z/s):=by
  have h1:(mB+1:ℝ)≤2+Z:=by
   have d1:(mB:ℝ)≤ B:=Nat.floor_le I
   linarith
  have h2:(mA'+1:ℝ)≤2+Z:=by
   have d0:(mA':ℝ)≤ A:=Nat.floor_le G
   linarith
  have V:(1:ℝ)≤2+Z:=by linarith
  have dy:(mA:ℝ)+(mB':ℝ)≤ Z/s:=by
   have dZ:(mA:ℝ)≤ A/s:=Nat.floor_le (div_nonneg G (by linarith))
   have d2:(mB':ℝ)≤ B/s:=Nat.floor_le (div_nonneg I (by linarith))
   rw [show Z/s=A/s+B/s by ring]; linarith
  calc (codes.card:ℝ)
      ≤((mB+1)^mA*(mA'+1)^mB':ℝ):=by exact_mod_cast dp
    _≤(2+Z)^mA*(2+Z)^mB':=by
        gcongr
    _=(2+Z)^((mA:ℝ)+(mB':ℝ)):=by
        rw [← rpow_natCast (2+Z) mA, ← rpow_natCast (2+Z) mB',
          ← rpow_add (by linarith)]
    _≤(2+Z)^(Z/s):=rpow_le_rpow_of_exponent_le V dy
 have W:(X.card:ℝ)≤(T.card:ℝ)*(2+Z)^(Z/s):=by
  calc (X.card:ℝ)
      ≤(codes.card:ℝ)*(T.card:ℝ):=by exact_mod_cast dx
    _≤(2+Z)^(Z/s)*(T.card:ℝ):=mul_le_mul_of_nonneg_right dr (Nat.cast_nonneg _)
    _=(T.card:ℝ)*(2+Z)^(Z/s):=mul_comm _ _
 have R: ∀ (Y:Finset ℝ²) (K:ak Y) (N:NonTrilinear (Y:Set ℝ²))
   {e f:ℝ²} (he:e∈ Y) (hf:f∈ Y) (h:e 0< f 0),
   let AY:=logb 2 (af Y:ℝ)
   let BY:=logb 2 (ag Y:ℝ)
   aT Y s ⌊AY/s⌋₊ ⌊BY⌋₊ e=aT Y s ⌊AY/s⌋₊ ⌊BY⌋₊ f→
   ah Y f (slope e f)- ah Y e (slope e f)< s:=by
  intro Y K N e f he hf h AY BY dn
  by_contra P; push Not at P
  set θ:=slope e f
  have dJ:0≤ ah Y e θ:=bd he θ
  have dK:ah Y f θ≤ AY:=bo hf θ
  have dI:0≤ ah Y e θ/s:=div_nonneg dJ (by linarith)
  set iNat:= ⌊ah Y e θ/s⌋₊
  have dv:(iNat+1:ℝ)≤ ah Y f θ/s:=by
   have dY:(iNat:ℝ)≤ ah Y e θ/s:=Nat.floor_le dI
   have dT:1≤ ah Y f θ/s- ah Y e θ/s:=by
    rw [← sub_div]; exact (one_le_div (by linarith)).mpr P
   linarith
  have dw:iNat< ⌊AY/s⌋₊ :=by
   have h1:(iNat+1:ℕ)≤ ⌊AY/s⌋₊ :=
    Nat.le_floor (by push_cast; linarith [div_le_div_of_nonneg_right dK (by linarith:0≤ s)])
   omega
  let i:Fin ⌊AY/s⌋₊ :=⟨iNat,dw⟩
  have d7:1≤ ai Y f θ- ai Y e θ:=b6 K N he hf h
  have dP:0≤ ai Y e θ:=bh he θ
  have dQ:ai Y f θ≤ BY:=bp hf θ
  have d6: ⌊ai Y e θ⌋₊ < ⌊ai Y f θ⌋₊ :=by
   have h1: ⌊ai Y e θ⌋₊ +1≤ ⌊ai Y f θ⌋₊ :=by
    apply Nat.le_floor; push_cast
    linarith [Nat.floor_le dP]
   omega
  have d8: ⌊ai Y f θ⌋₊ ≤ ⌊BY⌋₊ :=Nat.floor_mono dQ
  have dV:(aT Y s ⌊AY/s⌋₊ ⌊BY⌋₊ f i).val≤ ⌊BY⌋₊ - ⌊ai Y f θ⌋₊ :=by
   unfold aT
   simp only
   apply Nat.find_min'
   right
   refine ⟨θ, ?_,rfl⟩
   apply Nat.le_floor; push_cast; exact dv
  have dU: ⌊BY⌋₊ - ⌊ai Y e θ⌋₊ ≤(aT Y s ⌊AY/s⌋₊ ⌊BY⌋₊ e i).val:=by
   unfold aT
   simp only
   have du: ∃ b:ℕ,b= ⌊BY⌋₊ ∨ ∃ t:ℝ,(i:ℕ)+1≤ ⌊ah Y e t/s⌋₊ ∧
     ⌊BY⌋₊ - ⌊ai Y e t⌋₊ =b:=⟨⌊BY⌋₊,Or.inl rfl⟩
   rcases Nat.find_spec du with dh|⟨t,dF,dD⟩
   ·rw [dh]; omega
   ·rw [← dD]
    have dE:t<θ:=by
     by_contra Q; push Not at Q
     have dH:ah Y e t≤ ah Y e θ:=bc he Q
     have dW: ⌊ah Y e t/s⌋₊ ≤ iNat:=
      Nat.floor_mono (div_le_div_of_nonneg_right dH (by linarith))
     change iNat+1≤ ⌊ah Y e t/s⌋₊ at dF
     omega
    have dO:ai Y e t≤ ai Y e θ:=be he dE.le
    have dX: ⌊ai Y e t⌋₊ ≤ ⌊ai Y e θ⌋₊ :=Nat.floor_mono dO
    omega
  have d4:(aT Y s ⌊AY/s⌋₊ ⌊BY⌋₊ e i).val=
    (aT Y s ⌊AY/s⌋₊ ⌊BY⌋₊ f i).val:=
   congrArg (fun g↦(g i).val) dn
  omega
 refine ⟨T,filter_subset _ _,W,fun e he f hf h↦ ?_⟩
 have m:e∈ X:=(Finset.mem_filter.mp he).1
 have o:f∈ X:=(Finset.mem_filter.mp hf).1
 have O:code e=code f:=
  (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
 have h1:ah X f (slope e f)- ah X e (slope e f)< s:=
  R X hdx hnt m o h (congrArg Prod.fst O)
 have h2:ai X f (slope e f)- ai X e (slope e f)< s:=by
  have dt:ak Xf:=by
   intro a ha b hb dg
   obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
   obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hb
   rw [hdx p hp q hq dg]
  have dA:NonTrilinear ((Xf:Finset ℝ²):Set ℝ²):=by
   intro x hx y hy z hz dL dR dM hc
   obtain ⟨x',dG,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hx)
   obtain ⟨y',dN,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
   obtain ⟨z',dS,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
   exact hnt dG dN dS (fun e1↦dL (by rw [e1])) (fun e2↦dR (by rw [e2]))
    (fun e3↦dM (by rw [e3]))
    (aD (by have:=aO hc; rw [aV] at this; linarith))
  have dm:aT Xf s ⌊logb 2 (af Xf:ℝ)/s⌋₊
    ⌊logb 2 (ag Xf:ℝ)⌋₊ (aa e)=
    aT Xf s ⌊logb 2 (af Xf:ℝ)/s⌋₊
    ⌊logb 2 (ag Xf:ℝ)⌋₊ (aa f):=by
   have dB:=congrArg Prod.snd O
   rw [dk,ds]
   exact dB
  have d5:=R Xf dt dA
   (mem_image_of_mem aa m) (mem_image_of_mem aa o) h dm
  have E: ∀ p q:ℝ²,slope (aa p) (aa q)= -slope p q:=by
   intro p q; unfold slope aa
   simp only [LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,aH,aQ]; ring
  have dl: ∀ v t,(an X v t).card=(ae Xf (aa v) (-t)).card:=by
   intro v t
   have d: ∀ p:ℝ²,aa (aa p)=p:=fun p↦by apply aw<;> simp [aa]
   refine card_bij (fun S _↦S.image aa) ?_ ?_ ?_
   ·intro S hS
    simp only [an,ae,Finset.mem_filter,Finset.mem_powerset] at hS ⊢
    refine ⟨image_subset_image hS.1,aP hS.2.1,
     mem_image_of_mem aa hS.2.2.1, ?_, ?_⟩
    ·intro w hw; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw; exact hS.2.2.2.1 u hu
    ·intro w hw D; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw
     rw [E]
     linarith [hS.2.2.2.2 u hu (fun eq↦D (by rw [eq]))]
   ·intro S1 _ S2 _ l; exact image_injective aa.injective l
   ·intro T' k
    simp only [ae,Finset.mem_filter,Finset.mem_powerset] at k
    refine ⟨T'.image aa, ?_, ?_⟩
    ·simp only [an,Finset.mem_filter,Finset.mem_powerset]
     refine ⟨fun u hu↦by
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (k.1 hw)
      rwa [d x],
      aR k.2.1,
      by have hv:=mem_image_of_mem aa k.2.2.1
         change aa (aa v)∈ T'.image aa at hv; rwa [d v] at hv,
      fun u hu↦by
       obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
       exact k.2.2.2.1 w hw,
      fun u hu D↦by
       obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
       have dz:w≠aa v:=fun eq↦D (by rw [eq,d v])
       have d3:=k.2.2.2.2 w hw dz
       have:slope (aa w) v= -slope w (aa v):=by
        have:=E w (aa v); rwa [d v] at this
       linarith⟩
    ·ext z; constructor
     ·intro hz; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; rwa [d w]
     ·intro hz; exact Finset.mem_image.mpr ⟨aa z,mem_image_of_mem aa hz,d z⟩
  have U: ∀ v,ai X v (slope e f)=ah Xf (aa v) (slope (aa e) (aa f)):=by
   intro v; unfold ai ah; rw [E e f,dl v (slope e f)]
  rwa [U f,U e]
 exact ⟨de hdx hnt m o h,h1,b6 hdx hnt m o h,h2⟩
lemma bC {C U:Finset ℝ²} {p q a:ℝ²}
  (m:p∈ C) (o:q∈ C) (S:p∈ U) (V:q∈ U) (dR:p 0< q 0)
  (w:ao C) (di:aq U)
  (K: ∀ z∈ C,p 0≤ z 0∧z 0≤ q 0)
  (h: ∀ z∈ U,p 0≤ z 0∧z 0≤ q 0)
  (hdx:ak (C∪U))
  (ha:a∈ C) (D:a≠p) (E:a≠q):
  a ∉ convexHull ℝ (((C∪U:Finset ℝ²):Set ℝ²) \ {a}):=by
 classical
 have dh: ∀ u∈ U,u≠p→ u≠q→ ad p q u<0:=by
  intro u hu dy dz
  have T:p 0< u 0:=lt_of_le_of_ne (h u hu).1 fun e↦
   dy (hdx u (mem_union_right _ hu) p (mem_union_right _ S) e.symm)
  have X:u 0< q 0:=lt_of_le_of_ne (h u hu).2 fun e↦
   dz (hdx u (mem_union_right _ hu) q (mem_union_right _ V) e)
  have l:=di p S u hu q V T X
  have dK:=(aU T X).mp l
  have dS:slope p q*(q 0- p 0)=slope p u*(u 0- p 0)+slope u q*(q 0- u 0):=by
   unfold slope
   have h1:q 0- p 0≠0:=by linarith
   have h2:u 0- p 0≠0:=by linarith
   have h3:q 0- u 0≠0:=by linarith
   field_simp [h1,h2,h3]; ring
  have dL:slope p u< slope p q:=by nlinarith
  have ds:ad p q u=(q 0- p 0)*(u 1- p 1)- (q 1- p 1)*(u 0- p 0):=by
   unfold ad; ring
  have dv:slope p q*(q 0- p 0)=q 1- p 1:=by
   unfold slope; field_simp [show q 0- p 0≠0 by linarith]
  have dw:slope p u*(u 0- p 0)=u 1- p 1:=by
   unfold slope; field_simp [show u 0- p 0≠0 by linarith]
  have:ad p q u=(q 0- p 0)*(u 0- p 0)*(slope p u- slope p q):=by
   rw [ds, ← dv, ← dw]; ring
  have dN:0<(q 0- p 0)*(u 0- p 0):=mul_pos (by linarith) (by linarith)
  nlinarith
 have du:p 0< a 0:=lt_of_le_of_ne (K a ha).1 fun e↦
  D (hdx a (mem_union_left _ ha) p (mem_union_left _ m) e.symm)
 have dj:a 0< q 0:=lt_of_le_of_ne (K a ha).2 fun e↦
  E (hdx a (mem_union_left _ ha) q (mem_union_left _ o) e)
 let Cl:=C.filter fun z↦z 0< a 0
 let Cr:=C.filter fun z↦a 0< z 0
 obtain ⟨b,O,dk⟩:=exists_max_image Cl (fun z↦z 0) ⟨p,Finset.mem_filter.mpr ⟨m,du⟩⟩
 obtain ⟨d,R,dn⟩:=exists_min_image Cr (fun z↦z 0) ⟨q,Finset.mem_filter.mpr ⟨o,dj⟩⟩
 have i:b∈ C:=(Finset.mem_filter.mp O).1
 have P:b 0< a 0:=(Finset.mem_filter.mp O).2
 have k:d∈ C:=(Finset.mem_filter.mp R).1
 have N:a 0< d 0:=(Finset.mem_filter.mp R).2
 have Q:b 0< d 0:=P.trans N
 let Laf:ℝ² →ₗ[ℝ] ℝ:=
  {toFun:=fun z↦(d 0- b 0)*z 1- (d 1- b 1)*z 0
   map_add':=fun x y↦by simp; ring
   map_smul':=fun r x↦by simp; ring}
 let c0:ℝ:=(d 0- b 0)*b 1- (d 1- b 1)*b 0
 have g: ∀ z:ℝ²,Laf z- c0=ad b d z:=fun z↦by
  change ((d 0- b 0)*z 1- (d 1- b 1)*z 0)- ((d 0- b 0)*b 1- (d 1- b 1)*b 0)=ad b d z
  unfold ad; ring
 have c: ∀ z∈ C,z≠a→ ad b d z≤0:=by
  intro z hz J
  rcases lt_trichotomy (z 0) (a 0) with dJ|dH|dI
  ·have dE:z 0≤ b 0:=dk z (Finset.mem_filter.mpr ⟨hz,dJ⟩)
   rcases eq_or_lt_of_le dE with dF|dG
   ·have G:z=b:=hdx z (mem_union_left _ hz) b (mem_union_left _ i) dF
    rw [G]; unfold ad; linarith
   ·have l:=w z hz b i d k dG Q
    have:ad b d z=ad z b d:=by unfold ad; ring
    linarith
  ·exact absurd (hdx z (mem_union_left _ hz) a (mem_union_left _ ha) dH) J
  ·have dp:d 0≤ z 0:=dn z (Finset.mem_filter.mpr ⟨hz,dI⟩)
   rcases eq_or_lt_of_le dp with dq|dr
   ·have G:z=d:=hdx z (mem_union_left _ hz) d (mem_union_left _ k) dq.symm
    rw [G]; unfold ad; linarith
   ·have l:=w b i d k z hz Q dr
    linarith
 have dQ:0< ad b d a:=by
  have l:=w b i a ha d k P N
  have:ad b d a= -ad b a d:=by unfold ad; ring
  linarith
 intro dt
 have dm:Convex ℝ {z:ℝ²|Laf z≤ c0}:=by
  intro x hx y hy u v hu hv dA
  change Laf (u • x+v • y)≤ c0
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change Laf x≤ c0 at hx; change Laf y≤ c0 at hy
  calc u*Laf x+v*Laf y≤ u*c0+v*c0:=
        add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _=(u+v)*c0:=by ring
    _=c0:=by rw [dA,one_mul]
 have dx:(((C∪U:Finset ℝ²):Set ℝ²) \ {a})⊆ {z:ℝ²|Laf z≤ c0}:=by
  intro z ⟨dD,J⟩
  have dU:ad b d z≤0:=by
   rcases Finset.mem_union.mp (Finset.mem_coe.mp dD) with dC|I
   ·exact c z dC J
   ·by_cases Y:z=p
    ·rw [Y]; exact c p m (Ne.symm D)
    by_cases dg:z=q
    ·rw [dg]; exact c q o (Ne.symm E)
    have dO:ad b d p≤0:=c p m (Ne.symm D)
    have hq_le:ad b d q≤0:=c q o (Ne.symm E)
    have dl:=dh z I Y dg
    let α:=(q 0- z 0)/(q 0- p 0)
    have dV:0≤α:=div_nonneg (by linarith [(h z I).2]) (by linarith)
    have dW:0≤1- α:=by
     have:α≤1:=(div_le_one (by linarith)).mpr (by linarith [(h z I).1])
     linarith
    have W:q 0- p 0≠0:=by linarith
    have dB:z 0=α*p 0+(1- α)*q 0:=by
     simp only [α]; field_simp [W]; ring
    have dT:z 1<α*p 1+(1- α)*q 1:=by
     have h1:(q 0- p 0)*(z 1- p 1)- (q 1- p 1)*(z 0- p 0)<0:=by
      unfold ad at dl; linarith
     have h2:z 1- p 1<(q 1- p 1)*(z 0- p 0)/(q 0- p 0):=
      (lt_div_iff₀ (by linarith)).mpr (by linarith)
     have h3:α*p 1+(1- α)*q 1- p 1=(q 1- p 1)*(z 0- p 0)/(q 0- p 0):=by
      simp only [α]; field_simp [W]; ring
     linarith
    have dM:ad b d z<α*ad b d p+(1- α)*ad b d q:=by
     have dP:0< d 0- b 0:=by linarith
     rw [← g z, ← g p, ← g q]
     change ((d 0- b 0)*z 1- (d 1- b 1)*z 0)- c0<
      α*(((d 0- b 0)*p 1- (d 1- b 1)*p 0)- c0)+
      (1- α)*(((d 0- b 0)*q 1- (d 1- b 1)*q 0)- c0)
     rw [dB]; nlinarith
    nlinarith
  change Laf z≤ c0
  linarith [g z]
 have:Laf a≤ c0:=convexHull_min dx dm dt
 linarith [g a]
lemma cb {C U:Finset ℝ²} {p q:ℝ²}
  (N:p∈ C) (O:q∈ C) (V:p∈ U) (X:q∈ U) (W:p 0< q 0)
  (P:ao C) (Q:aq U)
  (o: ∀ z∈ C,p 0≤ z 0∧z 0≤ q 0)
  (D: ∀ z∈ U,p 0≤ z 0∧z 0≤ q 0)
  (hdx:ak (C∪U)):
  ConvexIndep ((C∪U:Finset ℝ²):Set ℝ²):=by
 classical
 have dg: ∀ (a:ℝ²) (S:Set ℝ²) (L:ℝ² →ₗ[ℝ] ℝ) (c:ℝ),
   L a> c→(∀ z∈ S,L z≤ c)→ a ∉ convexHull ℝ S:=by
  intro a S L c ha hS d
  have dm:Convex ℝ {z:ℝ²|L z≤ c}:=by
   intro x hx y hy u v hu hv dv
   change L (u • x+v • y)≤ c
   rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
   change L x≤ c at hx; change L y≤ c at hy
   calc u*L x+v*L y≤ u*c+v*c:=
       add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
   _=(u+v)*c:=by ring
   _=c:=by rw [dv,one_mul]
  have:L a≤ c:=convexHull_min hS dm d
  linarith
 intro a ha d
 have dk:a∈ C∪U:=Finset.mem_coe.mp ha
 by_cases E:a=p
 ·rw [E] at d
  let S:=(C∪U).erase p
  by_cases i:S= ∅
  ·have I:((C∪U:Finset ℝ²):Set ℝ²) \ {p}= ∅ :=by
    ext z; simp only [Set.mem_sdiff,Finset.mem_coe,Set.mem_singleton_iff,Set.mem_empty_iff_false,
     iff_false,not_and,not_not]
    intro hz
    by_contra J
    have:z∈ S:=Finset.mem_erase.mpr ⟨J,hz⟩
    rw [i] at this; exact absurd this (notMem_empty z)
   rw [I,convexHull_empty] at d; exact d
  ·obtain ⟨m,hm,ds⟩:=exists_min_image S (fun z↦z 0)
    (nonempty_iff_ne_empty.mpr i)
   obtain ⟨K,k⟩:=Finset.mem_erase.mp hm
   have dz:p 0< m 0:=lt_of_le_of_ne
    ((Finset.mem_union.mp k).elim (fun h↦(o m h).1) (fun h↦(D m h).1))
    (fun e↦K (hdx m k p (mem_union_left _ N) e.symm))
   let Lx:ℝ² →ₗ[ℝ] ℝ:=
    {toFun:=fun z↦ -z 0
     map_add':=fun x y↦by simp; ring
     map_smul':=fun r x↦by simp}
   exact dg p _ Lx (-m 0) (by change-p 0> -m 0; linarith)
    (fun z l↦by
     have:=ds z (Finset.mem_erase.mpr ⟨l.2,Finset.mem_coe.mp l.1⟩)
     change-z 0≤ -m 0; linarith) d
 by_cases G:a=q
 ·rw [G] at d
  let S:=(C∪U).erase q
  by_cases i:S= ∅
  ·have I:((C∪U:Finset ℝ²):Set ℝ²) \ {q}= ∅ :=by
    ext z; simp only [Set.mem_sdiff,Finset.mem_coe,Set.mem_singleton_iff,Set.mem_empty_iff_false,
     iff_false,not_and,not_not]
    intro hz
    by_contra J
    have:z∈ S:=Finset.mem_erase.mpr ⟨J,hz⟩
    rw [i] at this; exact absurd this (notMem_empty z)
   rw [I,convexHull_empty] at d; exact d
  ·obtain ⟨m,hm,dr⟩:=exists_max_image S (fun z↦z 0)
    (nonempty_iff_ne_empty.mpr i)
   obtain ⟨K,k⟩:=Finset.mem_erase.mp hm
   have du:m 0< q 0:=lt_of_le_of_ne
    ((Finset.mem_union.mp k).elim (fun h↦(o m h).2) (fun h↦(D m h).2))
    (fun e↦K (hdx m k q (mem_union_left _ O) e))
   let Lx:ℝ² →ₗ[ℝ] ℝ:=
    {toFun:=fun z↦z 0
     map_add':=fun x y↦by simp
     map_smul':=fun r x↦by simp}
   exact dg q _ Lx (m 0) du
    (fun z l↦dr z (Finset.mem_erase.mpr ⟨l.2,Finset.mem_coe.mp l.1⟩)) d
 rcases Finset.mem_union.mp dk with dj|dl
 ·exact bC N O V X W P Q o D hdx dj E G d
 ·have g: ∀ x:ℝ²,aa (aa x)=x:=fun x↦by apply aw<;> simp [aa]
  have dh:ao (U.image aa):=aP Q
  have di:aq (C.image aa):=aR P
  have dp:ak (U.image aa∪C.image aa):=by
   intro x hx y hy dx
   have R: ∀ z∈ U.image aa∪C.image aa,aa z∈ C∪U:=by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
     rw [g w]; exact mem_union_right _ hw
    ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
     rw [g w]; exact mem_union_left _ hw
   have:=hdx (aa x) (R x hx) (aa y) (R y hy) dx
   have:=congrArg aa this; simpa [g] using this
  have Y: ∀ (T:Finset ℝ²),(∀ z∈ T,p 0≤ z 0∧z 0≤ q 0)→
    ∀ z∈ T.image aa,(aa p) 0≤ z 0∧z 0≤(aa q) 0:=by
   intro T hT z hz
   obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
   exact hT w hw
  have dt:aa a∈
    convexHull ℝ (((U.image aa∪C.image aa:Finset ℝ²):Set ℝ²) \ {aa a}):=by
   have dq:aa '' (((C∪U:Finset ℝ²):Set ℝ²) \ {a})=
     (((U.image aa∪C.image aa:Finset ℝ²):Set ℝ²) \ {aa a}):=by
    ext z; constructor
    ·rintro ⟨w,⟨hw,dw⟩,rfl⟩
     refine ⟨?_,fun eq↦dw (aa.injective eq)⟩
     rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with h|h
     ·exact Finset.mem_coe.mpr (mem_union_right _ (mem_image_of_mem aa h))
     ·exact Finset.mem_coe.mpr (mem_union_left _ (mem_image_of_mem aa h))
    ·intro ⟨hz,dy⟩
     refine ⟨aa z,⟨?_,fun eq↦dy (by
      have eq':aa z=a:=eq
      rw [Set.mem_singleton_iff, ← eq',g z])⟩,g z⟩
     rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h|h
     ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
      rw [g w]; exact Finset.mem_coe.mpr (mem_union_right _ hw)
     ·obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
      rw [g w]; exact Finset.mem_coe.mpr (mem_union_left _ hw)
   rw [← dq]
   have dn:=aa.toLinearMap.image_convexHull (((C∪U:Finset ℝ²):Set ℝ²) \ {a})
   rw [show (aa:ℝ² →ℝ²)=aa.toLinearMap from rfl, ← dn]
   exact ⟨a,d,rfl⟩
  exact bC
   (mem_image_of_mem aa V) (mem_image_of_mem aa X)
   (mem_image_of_mem aa N) (mem_image_of_mem aa O)
   W dh di (Y U D) (Y C o) dp
   (mem_image_of_mem aa dl)
   (fun eq↦E (aa.injective eq))
   (fun eq↦G (aa.injective eq))
   dt
end Erdos838
end
section
open Real Finset
open scoped BigOperators EuclideanGeometry
open Filter Asymptotics EuclideanGeometry
namespace Erdos838
def az (X:Finset ℝ²) (p:ℝ²):Finset (Finset ℝ²):=
 open scoped Classical in
 X.powerset.filter fun S↦ao S∧p∈ S∧ ∀ w∈ S,p 0≤ w 0
def aJ (X:Finset ℝ²) (p:ℝ²):Finset (Finset ℝ²):=
 open scoped Classical in
 X.powerset.filter fun S↦aq S∧p∈ S∧ ∀ w∈ S,p 0≤ w 0
def ay (X:Finset ℝ²) (q:ℝ²):Finset (Finset ℝ²):=
 open scoped Classical in
 X.powerset.filter fun S↦ao S∧q∈ S∧ ∀ w∈ S,w 0≤ q 0
def aF (X:Finset ℝ²) (q:ℝ²):Finset (Finset ℝ²):=
 open scoped Classical in
 X.powerset.filter fun S↦aq S∧q∈ S∧ ∀ w∈ S,w 0≤ q 0
lemma bT {X:Finset ℝ²} {p:ℝ²} (hp:p∈ X):
  1≤(az X p).card:=by
 classical
 refine card_pos.mpr ⟨{p}, ?_⟩
 simp only [az,Finset.mem_filter,Finset.mem_powerset,Finset.singleton_subset_iff]
 refine ⟨hp, ?_,Finset.mem_singleton_self p,fun w hw↦by rw [Finset.mem_singleton.mp hw]⟩
 intro a ha b hb _ c _
 simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; linarith
lemma bU {X:Finset ℝ²} {p:ℝ²} (hp:p∈ X):
  1≤(aJ X p).card:=by
 classical
 refine card_pos.mpr ⟨{p}, ?_⟩
 simp only [aJ,Finset.mem_filter,Finset.mem_powerset,Finset.singleton_subset_iff]
 refine ⟨hp, ?_,Finset.mem_singleton_self p,fun w hw↦by rw [Finset.mem_singleton.mp hw]⟩
 intro a ha b hb _ c _
 simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; linarith
lemma bQ {X:Finset ℝ²} {q:ℝ²} (hq:q∈ X):
  1≤(ay X q).card:=by
 classical
 refine card_pos.mpr ⟨{q}, ?_⟩
 simp only [ay,Finset.mem_filter,Finset.mem_powerset,Finset.singleton_subset_iff]
 refine ⟨hq, ?_,Finset.mem_singleton_self q,fun w hw↦by rw [Finset.mem_singleton.mp hw]⟩
 intro a ha b hb _ c _
 simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; linarith
lemma bR {X:Finset ℝ²} {q:ℝ²} (hq:q∈ X):
  1≤(aF X q).card:=by
 classical
 refine card_pos.mpr ⟨{q}, ?_⟩
 simp only [aF,Finset.mem_filter,Finset.mem_powerset,Finset.singleton_subset_iff]
 refine ⟨hq, ?_,Finset.mem_singleton_self q,fun w hw↦by rw [Finset.mem_singleton.mp hw]⟩
 intro a ha b hb _ c _
 simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; linarith
def aN (X:Finset ℝ²) (e:ℝ²) (θ:ℝ):Finset (Finset ℝ²):=
 open scoped Classical in
 X.powerset.filter fun S↦
  ao S∧e∈ S∧(∀ w∈ S,e 0≤ w 0)∧(∀ w∈ S,w≠e→ slope e w<θ)
lemma co {X:Finset ℝ²} (hdx:ak X)
  (e:ℝ²) (θ:ℝ):
  (ae X e θ).card*(aN X e θ).card≤ af X:=by
 classical
 let dom:=ae X e θ×ˢ aN X e θ
 let dst:=X.powerset.filter fun S:Finset ℝ² ↦S.Nonempty∧ao S
 have dB: ∀ p∈ dom,p.1∪p.2∈ dst:=by
  intro ⟨S₁,S₂⟩ hp
  obtain ⟨h1,h2⟩:=Finset.mem_product.mp hp
  simp only [ae,aN,Finset.mem_filter,Finset.mem_powerset] at h1 h2
  obtain ⟨h,O,G,C,P⟩:=h1
  obtain ⟨i,Q,J,D,R⟩:=h2
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (union_subset h i),
   ⟨e,mem_union_left _ G⟩, ?_⟩
  intro a ha b hb c hc d g
  rcases Finset.mem_union.mp ha with m|T<;>
  rcases Finset.mem_union.mp hb with k|l<;>
  rcases Finset.mem_union.mp hc with V|o
  ·exact O a m b k c V d g
  ·
   have dj:b 0≤ e 0∧e 0≤ c 0:=⟨C b k,D c o⟩
   apply (ar d g).mpr
   by_cases W:c=e
   ·rw [W] at g ⊢; exact (ar d g).mp (O a m b k e G d g)
   have dM:slope e c<θ:=R c o W
   rcases eq_or_lt_of_le dj.1 with E|E
   ·rw [hdx b (h k) e (h G) E]
    have dr:a≠e:=fun eq↦by rw [eq] at d; linarith
    linarith [P a m dr]
   ·have ds:θ≤ slope b e:=P b k (fun eq↦by rw [eq] at E; linarith)
    have dH:slope b e< slope a b:=(ar d E).mp
     (O a m b k e G d E)
    have dK:e 0< c 0:=lt_of_le_of_ne dj.2 (fun eq↦W (hdx c (i o) e (i J) eq.symm))
    have dC:slope b c*(c 0- b 0)=slope b e*(e 0- b 0)+slope e c*(c 0- e 0):=by
     unfold slope
     field_simp [show c 0- b 0≠0 by linarith,show e 0- b 0≠0 by linarith,
      show c 0- e 0≠0 by linarith]
     ring
    have dI:slope b c< slope b e:=by nlinarith
    linarith
  ·exfalso; linarith [D b l,C c V]
  ·
   have di:a 0≤ e 0∧e 0≤ b 0:=⟨C a m,D b l⟩
   apply (ar d g).mpr
   by_cases U:a=e
   ·rw [U] at d ⊢; exact (ar d g).mp (Q e J b l c o d g)
   have dL:θ≤ slope a e:=P a m U
   rcases eq_or_lt_of_le di.2 with I|I
   ·rw [hdx b (i l) e (i J) I.symm]
    have dt:c≠e:=fun eq↦by rw [eq] at g; linarith
    linarith [R c o dt]
   ·have ds:slope e b<θ:=R b l (fun eq↦by rw [eq] at I; linarith)
    have dJ:slope b c< slope e b:=(ar I g).mp
     (Q e J b l c o I g)
    have dG:a 0< e 0:=lt_of_le_of_ne di.1 (fun eq↦U (hdx a (h m) e (h G) eq))
    have dC:slope a b*(b 0- a 0)=slope a e*(e 0- a 0)+slope e b*(b 0- e 0):=by
     unfold slope
     field_simp [show b 0- a 0≠0 by linarith,show e 0- a 0≠0 by linarith,
      show b 0- e 0≠0 by linarith]
     ring
    have dF:slope e b< slope a b:=by nlinarith
    linarith
  ·exfalso; linarith [D a T,C b k]
  ·exfalso; linarith [D a T,C b k]
  ·exfalso; linarith [D b l,C c V]
  ·exact Q a T b l c o d g
 have dA:Set.InjOn (fun p:Finset ℝ²×Finset ℝ² ↦p.1∪p.2) (dom:Set (Finset ℝ²×Finset ℝ²)):=by
  intro ⟨S1,S2⟩ h1 ⟨T1,T2⟩ h2 Y
  have x:=Finset.mem_product.mp (Finset.mem_coe.mp h1)
  have y:=Finset.mem_product.mp (Finset.mem_coe.mp h2)
  have dp: ∀ w∈ S1,w 0≤ e 0:=(Finset.mem_filter.mp x.1).2.2.2.1
  have dm: ∀ w∈ S2,e 0≤ w 0:=(Finset.mem_filter.mp x.2).2.2.2.1
  have dq: ∀ w∈ T1,w 0≤ e 0:=(Finset.mem_filter.mp y.1).2.2.2.1
  have dn: ∀ w∈ T2,e 0≤ w 0:=(Finset.mem_filter.mp y.2).2.2.2.1
  have du:e∈ S1:=(Finset.mem_filter.mp x.1).2.2.1
  have dw:e∈ S2:=(Finset.mem_filter.mp x.2).2.2.1
  have dv:e∈ T1:=(Finset.mem_filter.mp y.1).2.2.1
  have dx:e∈ T2:=(Finset.mem_filter.mp y.2).2.2.1
  have h:S1⊆ X:=Finset.mem_powerset.mp (Finset.mem_filter.mp x.1).1
  have i:S2⊆ X:=Finset.mem_powerset.mp (Finset.mem_filter.mp x.2).1
  have dg:T1⊆ X:=Finset.mem_powerset.mp (Finset.mem_filter.mp y.1).1
  have dh:T2⊆ X:=Finset.mem_powerset.mp (Finset.mem_filter.mp y.2).1
  have dl: ∀ (A B:Finset ℝ²),A⊆ X→ B⊆ X→ e∈ A→
    (∀ w∈ A,w 0≤ e 0)→(∀ w∈ B,e 0≤ w 0)→(A∪B).filter (fun w↦w 0≤ e 0)=A:=by
   intro A B K N dy hA hB
   ext w; simp only [Finset.mem_filter,Finset.mem_union]
   constructor
   ·rintro ⟨q|v,dE⟩
    ·exact q
    ·have:w=e:=hdx w (N v) e (K dy) (le_antisymm dE (hB w v))
     rwa [this]
   ·intro q; exact ⟨Or.inl q,hA w q⟩
  have dk: ∀ (A B:Finset ℝ²),A⊆ X→ B⊆ X→ e∈ B→
    (∀ w∈ A,w 0≤ e 0)→(∀ w∈ B,e 0≤ w 0)→(A∪B).filter (fun w↦e 0≤ w 0)=B:=by
   intro A B K N dz hA hB
   ext w; simp only [Finset.mem_filter,Finset.mem_union]
   constructor
   ·rintro ⟨q|v,dD⟩
    ·have:w=e:=hdx w (K q) e (N dz) (le_antisymm (hA w q) dD)
     rwa [this]
    ·exact v
   ·intro v; exact ⟨Or.inr v,hB w v⟩
  ext w
  ·have:=congrArg (fun S:Finset ℝ² ↦S.filter fun z↦z 0≤ e 0) Y
   rw [dl S1 S2 h i du dp dm,dl T1 T2 dg dh dv dq dn] at this
   exact iff_of_eq (congrArg (w∈ ·) this)
  ·have:=congrArg (fun S:Finset ℝ² ↦S.filter fun z↦e 0≤ z 0) Y
   rw [dk S1 S2 h i dw dp dm,dk T1 T2 dg dh dx dq dn] at this
   exact iff_of_eq (congrArg (w∈ ·) this)
 calc (ae X e θ).card*(aN X e θ).card
     =dom.card:=(card_product _ _).symm
   _=(dom.image fun p↦p.1∪p.2).card:=(card_image_of_injOn dA).symm
   _≤ dst.card:=card_le_card fun S hS↦by
       obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hS
       exact dB p hp
lemma c4 {X L R:Finset ℝ²}
  (o:L⊆ X) (C:R⊆ X)
  (hsep: ∀ u∈ L, ∀ v∈ R,u 0< v 0)
  (hdx:ak X) (hnt:NonTrilinear (X:Set ℝ²))
  {p q:ℝ²} (d3:p∈ L) (d4:q∈ R)
  {C₁ C₂:Finset ℝ²} (h1:C₁∈ az L p) (h2:C₂∈ ay R q):
  ∃ (e f:ℝ²),
   e∈ C₁∧f∈ C₂∧
   let C_out:=C₁.filter (fun z↦z 0≤ e 0)∪C₂.filter (fun z↦f 0≤ z 0)
   ao C_out∧p∈ C_out∧q∈ C_out∧
   (∀ z∈ C_out,p 0≤ z 0∧z 0≤ q 0)∧
   C_out⊆ X∧
   C₁.filter (fun z↦e 0≤ z 0)∈ aN X e (slope e f)∧
   C₂.filter (fun z↦z 0≤ f 0)∈ ae X f (slope e f)∧
   C₁=C_out.filter (fun z↦z 0≤ e 0)∪C₁.filter (fun z↦e 0≤ z 0)∧
   C₂=C_out.filter (fun z↦f 0≤ z 0)∪C₂.filter (fun z↦z 0≤ f 0)∧
   (∀ z∈ C_out,z∈ L↔z 0≤ e 0)∧
   (∀ z∈ C_out,z∈ R↔f 0≤ z 0):=by
 classical
 simp only [az,ay,Finset.mem_filter,Finset.mem_powerset] at h1 h2
 obtain ⟨k,dg,dp,ds⟩:=h1
 obtain ⟨l,dh,dq,dt⟩:=h2
 have P: ∀ u∈ C₁, ∀ v∈ C₂,u 0< v 0:=fun u hu v hv↦hsep u (k hu) v (l hv)
 have V:C₁∪C₂⊆ X:=union_subset (k.trans o) (l.trans C)
 have dM:NonTrilinear ((C₁∪C₂:Finset ℝ²):Set ℝ²):=
  fun x hx y hy z hz↦hnt (Finset.mem_coe.mpr (V (Finset.mem_coe.mp hx)))
   (Finset.mem_coe.mpr (V (Finset.mem_coe.mp hy)))
   (Finset.mem_coe.mpr (V (Finset.mem_coe.mp hz)))
 have dK:ak (C₁∪C₂):=fun a ha b hb↦hdx a (V ha) b (V hb)
 obtain ⟨e,f,D,G,K⟩:=cA ⟨p,dp⟩ ⟨q,dq⟩ P dM dK
 have m:e 0< f 0:=P e D f G
 let C_out:=C₁.filter (fun z↦z 0≤ e 0)∪C₂.filter (fun z↦f 0≤ z 0)
 have g:C₁.filter (fun z↦z 0≤ e 0)⊆ C₁:=filter_subset _ _
 have i:C₂.filter (fun z↦f 0≤ z 0)⊆ C₂:=filter_subset _ _
 have dC:C_out⊆ X:=
  union_subset (g.trans (k.trans o)) (i.trans (l.trans C))
 have dA:ao C_out:=by
  intro a ha b hb c hc I J
  rcases Finset.mem_union.mp ha with N|dj<;>
  rcases Finset.mem_union.mp hb with Q|S<;>
  rcases Finset.mem_union.mp hc with dm|O
  ·exact dg a (g N) b (g Q) c (g dm) I J
  ·
   have dl:b 0≤ e 0∧f 0≤ c 0:=⟨(Finset.mem_filter.mp Q).2,(Finset.mem_filter.mp O).2⟩
   apply (ar I J).mpr
   rcases eq_or_lt_of_le dl.1 with T|T
   ·have dH:b=e:=hdx b (k.trans o (g Q)) e (k.trans o D) T
    rw [dH] at I ⊢
    have dv:=K a (mem_union_left _ (g N))
     (fun eq↦by rw [eq] at I; linarith)
     (fun eq↦by rw [eq] at I; linarith)
    have dF:slope e f< slope a e:=by
     have:=(ar I m).mp (by
      have:ad a e f=ad e f a:=by unfold ad; ring
      linarith)
     exact this
    rcases eq_or_lt_of_le dl.2 with d|d
    ·rw [hdx c (l.trans C (i O)) f (l.trans C G) d.symm]; exact dF
    ·have Y:=K c (mem_union_right _ (i O))
      (fun eq↦by rw [eq] at d; linarith)
      (fun eq↦by rw [eq] at d; linarith)
     have di:slope f c< slope e f:=(ar m d).mp Y
     have dZ:slope e c< slope e f:=by
      have U:slope e c*(c 0- e 0)=slope e f*(f 0- e 0)+slope f c*(c 0- f 0):=by
       unfold slope
       field_simp [show c 0- e 0≠0 by linarith,show f 0- e 0≠0 by linarith,
        show c 0- f 0≠0 by linarith]; ring
      nlinarith
     linarith
   ·have dw:=K b (mem_union_left _ (g Q))
     (fun eq↦by rw [eq] at T; linarith)
     (fun eq↦by rw [eq] at T; linarith)
    have dV:slope e f< slope b e:=
     (ar T m).mp (by
      have:ad b e f=ad e f b:=by unfold ad; ring
      linarith)
    have dD:slope b e< slope a b:=
     (ar I T).mp (dg a (g N) b (g Q) e D I T)
    have dW:slope b f< slope b e:=by
     have U:slope b f*(f 0- b 0)=slope b e*(e 0- b 0)+slope e f*(f 0- e 0):=by
      unfold slope
      field_simp [show f 0- b 0≠0 by linarith,show e 0- b 0≠0 by linarith,
       show f 0- e 0≠0 by linarith]; ring
     nlinarith
    rcases eq_or_lt_of_le dl.2 with d|d
    ·rw [hdx c (l.trans C (i O)) f (l.trans C G) d.symm]; linarith
    ·have Y:=K c (mem_union_right _ (i O))
      (fun eq↦by rw [eq] at d; linarith)
      (fun eq↦by rw [eq] at d; linarith)
     have di:slope f c< slope e f:=(ar m d).mp Y
     have dG:slope b c< slope b f:=by
      have U:slope b c*(c 0- b 0)=slope b f*(f 0- b 0)+slope f c*(c 0- f 0):=by
       unfold slope
       field_simp [show c 0- b 0≠0 by linarith,show f 0- b 0≠0 by linarith,
        show c 0- f 0≠0 by linarith]; ring
      have d2:slope f c< slope b f:=by
       have dQ:slope b f*(f 0- b 0)=slope b e*(e 0- b 0)+slope e f*(f 0- e 0):=by
        unfold slope
        field_simp [show f 0- b 0≠0 by linarith,show e 0- b 0≠0 by linarith,
         show f 0- e 0≠0 by linarith]; ring
       nlinarith
      nlinarith
     linarith
  ·exfalso; linarith [(Finset.mem_filter.mp S).2,(Finset.mem_filter.mp dm).2,m]
  ·
   have dk:a 0≤ e 0∧f 0≤ b 0:=⟨(Finset.mem_filter.mp N).2,(Finset.mem_filter.mp S).2⟩
   apply (ar I J).mpr
   rcases eq_or_lt_of_le dk.2 with d|d
   ·have dI:b=f:=hdx b (l.trans C (i S)) f (l.trans C G) d.symm
    rw [dI] at J ⊢
    have Y:=K c (mem_union_right _ (i O))
     (fun eq↦by rw [eq] at J; linarith)
     (fun eq↦by rw [eq] at J; linarith)
    have di:slope f c< slope e f:=(ar m J).mp Y
    rcases eq_or_lt_of_le dk.1 with E|E
    ·rw [hdx a (k.trans o (g N)) e (k.trans o D) E]; exact di
    ·have dv:=K a (mem_union_left _ (g N))
      (fun eq↦by rw [eq] at E; linarith)
      (fun eq↦by rw [eq] at E; linarith)
     have dE:slope e f< slope a e:=
      (ar E m).mp (by
       have:ad a e f=ad e f a:=by unfold ad; ring
       linarith)
     have dU:slope e f< slope a f:=by
      have U:slope a f*(f 0- a 0)=slope a e*(e 0- a 0)+slope e f*(f 0- e 0):=by
       unfold slope
       field_simp [show f 0- a 0≠0 by linarith,show e 0- a 0≠0 by linarith,
        show f 0- e 0≠0 by linarith]; ring
      nlinarith
     linarith
   ·have dw:=K b (mem_union_right _ (i S))
     (fun eq↦by rw [eq] at d; linarith)
     (fun eq↦by rw [eq] at d; linarith)
    have d1:slope f b< slope e f:=(ar m d).mp dw
    have dG:slope b c< slope f b:=
     (ar d J).mp (dh f G b (i S) c (i O) d J)
    have dX:slope f b< slope e b:=by
     have U:slope e b*(b 0- e 0)=slope e f*(f 0- e 0)+slope f b*(b 0- f 0):=by
      unfold slope
      field_simp [show b 0- e 0≠0 by linarith,show f 0- e 0≠0 by linarith,
       show b 0- f 0≠0 by linarith]; ring
     nlinarith
    rcases eq_or_lt_of_le dk.1 with E|E
    ·rw [hdx a (k.trans o (g N)) e (k.trans o D) E]; linarith
    ·have dv:=K a (mem_union_left _ (g N))
      (fun eq↦by rw [eq] at E; linarith)
      (fun eq↦by rw [eq] at E; linarith)
     have dE:slope e f< slope a e:=
      (ar E m).mp (by
       have:ad a e f=ad e f a:=by unfold ad; ring
       linarith)
     have dD:slope e b< slope a b:=by
      have U:slope a b*(b 0- a 0)=slope a e*(e 0- a 0)+slope e b*(b 0- e 0):=by
       unfold slope
       field_simp [show b 0- a 0≠0 by linarith,show e 0- a 0≠0 by linarith,
        show b 0- e 0≠0 by linarith]; ring
      have dY:slope e b< slope a e:=by
       have dQ:slope e b*(b 0- e 0)=slope e f*(f 0- e 0)+slope f b*(b 0- f 0):=by
        unfold slope
        field_simp [show b 0- e 0≠0 by linarith,show f 0- e 0≠0 by linarith,
         show b 0- f 0≠0 by linarith]; ring
       nlinarith
      nlinarith
     linarith
  ·exfalso; linarith [(Finset.mem_filter.mp dj).2,(Finset.mem_filter.mp Q).2,m]
  ·exfalso; linarith [(Finset.mem_filter.mp dj).2,(Finset.mem_filter.mp Q).2,m]
  ·exfalso; linarith [(Finset.mem_filter.mp S).2,(Finset.mem_filter.mp dm).2,m]
  ·exact dh a (i dj) b (i S) c (i O) I J
 have dO:p∈ C_out:=mem_union_left _ (Finset.mem_filter.mpr ⟨dp,ds e D⟩)
 have dP:q∈ C_out:=mem_union_right _ (Finset.mem_filter.mpr ⟨dq,dt f G⟩)
 have dB: ∀ z∈ C_out,p 0≤ z 0∧z 0≤ q 0:=fun z hz↦by
  rcases Finset.mem_union.mp hz with h|h
  ·have dx:=g h
   exact ⟨ds z dx,(P z dx q dq).le⟩
  ·have dy:=i h
   exact ⟨(P p dp z dy).le,dt z dy⟩
 have dR:C₁.filter (fun z↦e 0≤ z 0)∈ aN X e (slope e f):=by
  rw [aN,Finset.mem_filter,Finset.mem_powerset]
  refine ⟨(filter_subset _ C₁).trans (k.trans o),
   fun a ha b hb c hc↦dg a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    c (Finset.mem_filter.mp hc).1,
   Finset.mem_filter.mpr ⟨D,le_rfl⟩,
   fun w hw↦(Finset.mem_filter.mp hw).2,
   fun w hw W↦ ?_⟩
  have dn:e 0< w 0:=lt_of_le_of_ne (Finset.mem_filter.mp hw).2 fun eq↦
   W (hdx w (k.trans o (Finset.mem_filter.mp hw).1) e (k.trans o D) eq.symm)
  have dN:=K w (mem_union_left _ (Finset.mem_filter.mp hw).1) W
   (fun eq↦by
    have:=P w (Finset.mem_filter.mp hw).1 f G
    rw [eq] at this; exact lt_irrefl _ this)
  have:ad e w f= -ad e f w:=by unfold ad; ring
  have dr:w 0< f 0:=P w (Finset.mem_filter.mp hw).1 f G
  have dJ:=bn dn dr (by linarith)
  exact dJ.1
 have dL:C₂.filter (fun z↦z 0≤ f 0)∈ ae X f (slope e f):=by
  rw [ae,Finset.mem_filter,Finset.mem_powerset]
  refine ⟨(filter_subset _ C₂).trans (l.trans C),
   fun a ha b hb c hc↦dh a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    c (Finset.mem_filter.mp hc).1,
   Finset.mem_filter.mpr ⟨G,le_rfl⟩,
   fun w hw↦(Finset.mem_filter.mp hw).2,
   fun w hw W↦ ?_⟩
  have dr:w 0< f 0:=lt_of_le_of_ne (Finset.mem_filter.mp hw).2 fun eq↦
   W (hdx w (l.trans C (Finset.mem_filter.mp hw).1) f (l.trans C G) eq)
  have dN:=K w (mem_union_right _ (Finset.mem_filter.mp hw).1)
   (fun eq↦by
    have:=P e D w (Finset.mem_filter.mp hw).1
    rw [eq] at this; exact lt_irrefl _ this) W
  have dn:e 0< w 0:=P e D w (Finset.mem_filter.mp hw).1
  have d0:slope e w< slope w f:=(aU dn dr).mp (by
   have:ad e w f= -ad e f w:=by unfold ad; ring
   linarith)
  have U:slope e f*(f 0- e 0)=slope e w*(w 0- e 0)+slope w f*(f 0- w 0):=by
   unfold slope
   field_simp [show f 0- e 0≠0 by linarith,show w 0- e 0≠0 by linarith,
    show f 0- w 0≠0 by linarith]
   ring
  nlinarith
 refine ⟨e,f,D,G,dA,dO,dP,dB,dC,
  dR,dL, ?_, ?_, ?_, ?_⟩
 ·ext z; simp only [Finset.mem_union,Finset.mem_filter]
  constructor
  ·intro hz; rcases le_total (z 0) (e 0) with h|h
   ·exact Or.inl ⟨Or.inl ⟨hz,h⟩,h⟩
   ·exact Or.inr ⟨hz,h⟩
  ·rintro (⟨⟨hz,_⟩|⟨hz,du⟩,dz⟩|⟨hz,_⟩)
   ·exact hz
   ·exfalso; linarith
   ·exact hz
 ·ext z; simp only [Finset.mem_union,Finset.mem_filter]
  constructor
  ·intro hz; rcases le_total (f 0) (z 0) with h|h
   ·exact Or.inl ⟨Or.inr ⟨hz,h⟩,h⟩
   ·exact Or.inr ⟨hz,h⟩
  ·rintro (⟨⟨hz,dz⟩|⟨hz,_⟩,du⟩|⟨hz,_⟩)
   ·exfalso; linarith
   ·exact hz
   ·exact hz
 ·intro z hz; constructor
  ·intro dS; rcases Finset.mem_union.mp hz with h|h
   ·exact (Finset.mem_filter.mp h).2
   ·exfalso; exact absurd (hsep z dS z (l (i h))) (lt_irrefl _)
  ·intro dz; rcases Finset.mem_union.mp hz with h|h
   ·exact k (g h)
   ·exfalso; linarith [(Finset.mem_filter.mp h).2]
 ·intro z hz; constructor
  ·intro dT; rcases Finset.mem_union.mp hz with h|h
   ·exfalso; exact absurd (hsep z (k (g h)) z dT) (lt_irrefl _)
   ·exact (Finset.mem_filter.mp h).2
  ·intro du; rcases Finset.mem_union.mp hz with h|h
   ·exfalso; linarith [(Finset.mem_filter.mp h).2]
   ·exact l (i h)
def aA (X:Finset ℝ²) (p q:ℝ²):Finset (Finset ℝ²):=
 open scoped Classical in
 X.powerset.filter fun S↦ao S∧p∈ S∧q∈ S∧ ∀ w∈ S,p 0≤ w 0∧w 0≤ q 0
def aE (X:Finset ℝ²) (p q:ℝ²):Finset (Finset ℝ²):=
 open scoped Classical in
 X.powerset.filter fun S↦aq S∧p∈ S∧q∈ S∧ ∀ w∈ S,p 0≤ w 0∧w 0≤ q 0
lemma bY {X L R:Finset ℝ²}
  (m:L⊆ X) (o:R⊆ X)
  (hsep: ∀ u∈ L, ∀ v∈ R,u 0< v 0)
  (hdx:ak X) (hnt:NonTrilinear (X:Set ℝ²))
  {p q:ℝ²} (dH:p∈ L) (dI:q∈ R)
  {s:ℝ}
  (dC: ∀ e∈ L, ∀ f∈ R,ah X f (slope e f)- ah X e (slope e f)< s):
  ((az L p).card:ℝ)*((ay R q).card:ℝ)≤
   ((aA X p q).card:ℝ)*(af X:ℝ)*(2:ℝ)^s:=by
 classical
 let dom:=az L p×ˢ ay R q
 let dst:=aA X p q
 let ds (pr:Finset ℝ²×Finset ℝ²):Prop:=
  pr∈ dom→
  ∃ ef:ℝ²×ℝ²,
   ef.1∈ pr.1∧ef.2∈ pr.2∧
   let C_out:=pr.1.filter (fun z↦z 0≤ ef.1 0)∪pr.2.filter (fun z↦ef.2 0≤ z 0)
   ao C_out∧p∈ C_out∧q∈ C_out∧
   (∀ z∈ C_out,p 0≤ z 0∧z 0≤ q 0)∧
   C_out⊆ X∧
   pr.1.filter (fun z↦ef.1 0≤ z 0)∈ aN X ef.1 (slope ef.1 ef.2)∧
   pr.2.filter (fun z↦z 0≤ ef.2 0)∈ ae X ef.2 (slope ef.1 ef.2)∧
   pr.1=C_out.filter (fun z↦z 0≤ ef.1 0)∪pr.1.filter (fun z↦ef.1 0≤ z 0)∧
   pr.2=C_out.filter (fun z↦ef.2 0≤ z 0)∪pr.2.filter (fun z↦z 0≤ ef.2 0)∧
   (∀ z∈ C_out,z∈ L↔z 0≤ ef.1 0)∧
   (∀ z∈ C_out,z∈ R↔ef.2 0≤ z 0)
 have dP: ∀ pr, ∃ ef:ℝ²×ℝ²,ds pr→ True:=fun _↦⟨(p,q),fun _↦trivial⟩
 have du: ∀ pr, ∃ ef:ℝ²×ℝ²,
   pr∈ dom→
   ef.1∈ pr.1∧ef.2∈ pr.2∧
   let C_out:=pr.1.filter (fun z↦z 0≤ ef.1 0)∪pr.2.filter (fun z↦ef.2 0≤ z 0)
   ao C_out∧p∈ C_out∧q∈ C_out∧
   (∀ z∈ C_out,p 0≤ z 0∧z 0≤ q 0)∧
   C_out⊆ X∧
   pr.1.filter (fun z↦ef.1 0≤ z 0)∈ aN X ef.1 (slope ef.1 ef.2)∧
   pr.2.filter (fun z↦z 0≤ ef.2 0)∈ ae X ef.2 (slope ef.1 ef.2)∧
   pr.1=C_out.filter (fun z↦z 0≤ ef.1 0)∪pr.1.filter (fun z↦ef.1 0≤ z 0)∧
   pr.2=C_out.filter (fun z↦ef.2 0≤ z 0)∪pr.2.filter (fun z↦z 0≤ ef.2 0)∧
   (∀ z∈ C_out,z∈ L↔z 0≤ ef.1 0)∧
   (∀ z∈ C_out,z∈ R↔ef.2 0≤ z 0):=by
  intro pr
  by_cases a:pr∈ dom
  ·obtain ⟨e,f,c⟩:=c4 m o hsep hdx hnt dH dI
    (Finset.mem_product.mp a).1 (Finset.mem_product.mp a).2
   exact ⟨(e,f),fun _↦c⟩
  ·exact ⟨(p,q),fun h↦absurd h a⟩
 choose bridgeOf d using du
 let φ (pr:Finset ℝ²×Finset ℝ²):Finset ℝ²:=
  let ef:=bridgeOf pr
  pr.1.filter (fun z↦z 0≤ ef.1 0)∪pr.2.filter (fun z↦ef.2 0≤ z 0)
 have dO: ∀ pr∈ dom,φ pr∈ dst:=by
  intro pr a
  have c:=d pr a
  simp only [dst,aA,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨c.2.2.2.2.2.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2.1,c.2.2.2.2.2.1⟩
 have dB: ∀ C_out∈ dst,
   ((dom.filter fun pr↦φ pr=C_out).card:ℝ)≤(af X:ℝ)*(2:ℝ)^s:=by
  intro C_out _
  let fib:=dom.filter fun pr↦φ pr=C_out
  by_cases Q:fib.Nonempty
  ·obtain ⟨pr0,T⟩:=Q
   have D:pr0∈ dom:=(Finset.mem_filter.mp T).1
   have E:φ pr0=C_out:=(Finset.mem_filter.mp T).2
   set e:=(bridgeOf pr0).1
   set f:=(bridgeOf pr0).2
   have di:=d pr0 D
   have w:e∈ L:=
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp D).1).1 di.1
   have C:f∈ R:=
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp D).2).1 di.2.1
   have i: ∀ pr∈ fib,bridgeOf pr=(e,f):=by
    intro pr a
    have g:pr∈ dom:=(Finset.mem_filter.mp a).1
    have G:φ pr=C_out:=(Finset.mem_filter.mp a).2
    obtain ⟨dx,dy,_,_,_,_,_,_,_,_,_,dl,dn⟩:=d pr0 D
    obtain ⟨N,P,_,_,_,_,_,_,_,_,_,dm,dp⟩:=d pr g
    set e':=(bridgeOf pr).1
    set f':=(bridgeOf pr).2
    have dR:e∈ C_out:=by
     rw [← E]; exact mem_union_left _ (Finset.mem_filter.mpr ⟨dx,le_rfl⟩)
    have dQ:e'∈ C_out:=by
     rw [← G]; exact mem_union_left _ (Finset.mem_filter.mpr ⟨N,le_rfl⟩)
    have dT:f∈ C_out:=by
     rw [← E]; exact mem_union_right _ (Finset.mem_filter.mpr ⟨dy,le_rfl⟩)
    have dS:f'∈ C_out:=by
     rw [← G]; exact mem_union_right _ (Finset.mem_filter.mpr ⟨P,le_rfl⟩)
    have K:e'∈ L:=
     Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp g).1).1 N
    have O:f'∈ R:=
     Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp g).2).1 P
    have dq:e'=e:=by
     have h1:e' 0≤ e 0:=(dl e' (by change e'∈φ pr0; rwa [E])).mp K
     have h2:e 0≤ e' 0:=(dm e (by change e∈φ pr; rwa [G])).mp w
     exact hdx e' (m K) e (m w) (le_antisymm h1 h2)
    have dr:f'=f:=by
     have h1:f 0≤ f' 0:=(dn f' (by change f'∈φ pr0; rwa [E])).mp O
     have h2:f' 0≤ f 0:=(dp f (by change f∈φ pr; rwa [G])).mp C
     exact hdx f' (o O) f (o C) (le_antisymm h2 h1)
    exact Prod.ext dq dr
   let θ:=slope e f
   let lostMap (pr:Finset ℝ²×Finset ℝ²):Finset ℝ²×Finset ℝ²:=
    (pr.1.filter fun z↦e 0≤ z 0,pr.2.filter fun z↦z 0≤ f 0)
   have dF: ∀ pr∈ fib,lostMap pr∈ aN X e θ×ˢ ae X f θ:=by
    intro pr a
    have g:=(Finset.mem_filter.mp a).1
    have dt:=i pr a
    have c:=d pr g
    rw [dt] at c
    obtain ⟨_,_,_,_,_,_,_,dK,dD,_,_,_,_⟩:=c
    exact Finset.mem_product.mpr ⟨dK,dD⟩
   have dE:Set.InjOn lostMap (fib:Set (Finset ℝ²×Finset ℝ²)):=by
    intro pr1 h1 pr2 h2 J
    have k:=Finset.mem_coe.mp h1
    have l:=Finset.mem_coe.mp h2
    have dj:=(Finset.mem_filter.mp k).1
    have dk:=(Finset.mem_filter.mp l).1
    have dg:=d pr1 dj; rw [i pr1 k] at dg
    have dh:=d pr2 dk; rw [i pr2 l] at dh
    obtain ⟨_,_,_,_,_,_,_,_,_,U,V,_,_⟩:=dg
    obtain ⟨_,_,_,_,_,_,_,_,_,W,Y,_,_⟩:=dh
    have dM:pr1.1.filter (fun z↦z 0≤ e 0)∪pr1.2.filter (fun z↦f 0≤ z 0)=C_out:=by
     have h:=(Finset.mem_filter.mp k).2; simpa [φ,i pr1 k] using h
    have dN:pr2.1.filter (fun z↦z 0≤ e 0)∪pr2.2.filter (fun z↦f 0≤ z 0)=C_out:=by
     have h:=(Finset.mem_filter.mp l).2; simpa [φ,i pr2 l] using h
    rw [dM] at U V
    rw [dN] at W Y
    exact Prod.ext (by rw [U,W]; congr 1; exact congrArg Prod.fst J)
            (by rw [V,Y]; congr 1; exact congrArg Prod.snd J)
   have dA:fib.card≤(aN X e θ).card*(ae X f θ).card:=by
    calc fib.card
        =(fib.image lostMap).card:=(card_image_of_injOn dE).symm
      _≤(aN X e θ×ˢ ae X f θ).card:=
          card_le_card fun x hx↦by
            obtain ⟨pr,a,rfl⟩:=Finset.mem_image.mp hx
            exact dF pr a
      _=_:=card_product _ _
   have y:(0:ℝ)<(ae X e θ).card:=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (aI (m w) θ))
   have I:(0:ℝ)<(ae X f θ).card:=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (aI (o C) θ))
   have dv:((ae X e θ).card:ℝ)*((aN X e θ).card:ℝ)≤(af X:ℝ):=by
    exact_mod_cast co hdx e θ
   have dz:((ae X f θ).card:ℝ)≤(2:ℝ)^s*((ae X e θ).card:ℝ):=by
    have hg:=dC e w f C
    unfold ah at hg
    have dw:logb 2 (((ae X f θ).card:ℝ)/((ae X e θ).card:ℝ))< s:=by
     rw [logb_div I.ne' y.ne']; linarith
    have S:=rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) dw.le
    rw [rpow_logb (by norm_num) (by norm_num) (div_pos I y)] at S
    exact (div_le_iff₀ y).mp S
   have dG:(fib.card:ℝ)*((ae X e θ).card:ℝ)≤
     (af X:ℝ)*(2:ℝ)^s*((ae X e θ).card:ℝ):=by
    calc (fib.card:ℝ)*((ae X e θ).card:ℝ)
        ≤((aN X e θ).card:ℝ)*((ae X f θ).card:ℝ)*
            ((ae X e θ).card:ℝ):=by
          exact_mod_cast Nat.mul_le_mul_right _ dA
      _=(((ae X e θ).card:ℝ)*((aN X e θ).card:ℝ))*
            ((ae X f θ).card:ℝ):=by ring
      _≤(af X:ℝ)*((2:ℝ)^s*((ae X e θ).card:ℝ)):=
          mul_le_mul dv dz I.le (Nat.cast_nonneg _)
      _=(af X:ℝ)*(2:ℝ)^s*((ae X e θ).card:ℝ):=by ring
   exact le_of_mul_le_mul_right dG y
  ·have dL:fib.card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp Q)
   rw [dL]; simp only [Nat.cast_zero]; positivity
 have dJ:=card_eq_sum_card_fiberwise (f:=φ) (s:=dom) (t:=dst) dO
 calc ((az L p).card:ℝ)*((ay R q).card:ℝ)
     =(dom.card:ℝ):=by
         rw [show dom.card=(az L p).card*(ay R q).card from
           card_product _ _]; push_cast; rfl
   _= ∑ C_out∈ dst,((dom.filter fun pr↦φ pr=C_out).card:ℝ):=by exact_mod_cast dJ
   _≤ ∑ _C_out∈ dst,(af X:ℝ)*(2:ℝ)^s:=sum_le_sum dB
   _=(dst.card:ℝ)*(af X:ℝ)*(2:ℝ)^s:=by
       rw [sum_const,nsmul_eq_mul]; ring
lemma c5 {X L R:Finset ℝ²}
  (k:L⊆ X) (l:R⊆ X)
  (hsep: ∀ u∈ L, ∀ v∈ R,u 0< v 0)
  (hdx:ak X) (hnt:NonTrilinear (X:Set ℝ²))
  {p q:ℝ²} (Q:p∈ L) (U:q∈ R)
  {s:ℝ}
  (J: ∀ e∈ L, ∀ f∈ R,ai X f (slope e f)- ai X e (slope e f)< s):
  ((aJ L p).card:ℝ)*((aF R q).card:ℝ)≤
   ((aE X p q).card:ℝ)*(ag X:ℝ)*(2:ℝ)^s:=by
 classical
 have c: ∀ x:ℝ²,aa (aa x)=x:=fun x↦by apply aw<;> simp [aa]
 have h: ∀ a b:ℝ²,slope (aa a) (aa b)= -slope a b:=by
  intro a b; unfold slope aa
  simp only [LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,aH,aQ]; ring
 let Xf:=X.image aa
 let Lf:=L.image aa
 let Rf:=R.image aa
 have D:ak Xf:=by
  intro a ha b hb m
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hb
  rw [hdx u hu v hv m]
 have P:NonTrilinear ((Xf:Finset ℝ²):Set ℝ²):=by
  intro x hx y hy z hz di dl dj hc
  obtain ⟨x',dh,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨y',dk,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨z',dm,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
  exact hnt dh dk dm (fun e1↦di (by rw [e1])) (fun e2↦dl (by rw [e2]))
   (fun e3↦dj (by rw [e3]))
   (aD (by have:=aO hc; rw [aV] at this; linarith))
 have V: ∀ u∈ Lf, ∀ v∈ Rf,u 0< v 0:=by
  intro u hu v hv
  obtain ⟨u',Y,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨v',dg,rfl⟩:=Finset.mem_image.mp hv
  exact hsep u' Y v' dg
 have i: ∀ v t,(an X v t).card=(ae Xf (aa v) (-t)).card:=by
  intro v t
  refine card_bij (fun S _↦S.image aa) ?_ ?_ ?_
  ·intro S hS
   simp only [an,ae,Finset.mem_filter,Finset.mem_powerset] at hS ⊢
   refine ⟨image_subset_image hS.1,aP hS.2.1,
    mem_image_of_mem aa hS.2.2.1,
    fun w hw↦by obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw; exact hS.2.2.2.1 u hu,
    fun w hw g↦by
     obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw
     rw [h]; linarith [hS.2.2.2.2 u hu (fun eq↦g (by rw [eq]))]⟩
  ·intro S1 _ S2 _ d; exact image_injective aa.injective d
  ·intro T hT
   simp only [ae,Finset.mem_filter,Finset.mem_powerset] at hT
   refine ⟨T.image aa, ?_, ?_⟩
   ·simp only [an,Finset.mem_filter,Finset.mem_powerset]
    refine ⟨fun u hu↦by
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
     obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (hT.1 hw); rwa [c x],
     aR hT.2.1,
     by have hv:=mem_image_of_mem aa hT.2.2.1
        change aa (aa v)∈ T.image aa at hv; rwa [c v] at hv,
     fun u hu↦by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; exact hT.2.2.2.1 w hw,
     fun u hu g↦by
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
      have O:w≠aa v:=fun eq↦g (by rw [eq,c v])
      have dn:=hT.2.2.2.2 w hw O
      have:slope (aa w) v= -slope w (aa v):=by
       have:=h w (aa v); rwa [c v] at this
      linarith⟩
   ·ext z; constructor
    ·intro hz; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; rwa [c w]
    ·intro hz; exact Finset.mem_image.mpr ⟨aa z,mem_image_of_mem aa hz,c z⟩
 have K: ∀ e∈ Lf, ∀ f∈ Rf,ah Xf f (slope e f)- ah Xf e (slope e f)< s:=by
  intro e he f hf
  obtain ⟨e',E,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨f',I,rfl⟩:=Finset.mem_image.mp hf
  have:=J e' E f' I
  unfold ai ah at*
  rwa [h e' f', ← i f' (slope e' f'), ← i e' (slope e' f')]
 have N:=bY (image_subset_image k) (image_subset_image l)
  V D P (mem_image_of_mem aa Q) (mem_image_of_mem aa U) K
 have W:(aJ L p).card=(az Lf (aa p)).card:=by
  refine card_bij (fun S _↦S.image aa) ?_ ?_ ?_
  ·intro S hS; simp only [aJ,az,Finset.mem_filter,Finset.mem_powerset] at hS ⊢
   exact ⟨image_subset_image hS.1,aP hS.2.1,
    mem_image_of_mem aa hS.2.2.1,
    fun w hw↦by obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw; exact hS.2.2.2 u hu⟩
  ·intro _ _ _ _ d; exact image_injective aa.injective d
  ·intro T hT; simp only [az,Finset.mem_filter,Finset.mem_powerset] at hT
   refine ⟨T.image aa, ?_, ?_⟩
   ·simp only [aJ,Finset.mem_filter,Finset.mem_powerset]
    exact ⟨fun u hu↦by
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
     obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (hT.1 hw); rwa [c x],
     aR hT.2.1,
     by have hv:=mem_image_of_mem aa hT.2.2.1
        change aa (aa p)∈ T.image aa at hv; rwa [c p] at hv,
     fun u hu↦by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; exact hT.2.2.2 w hw⟩
   ·ext z; constructor
    ·intro hz; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; rwa [c w]
    ·intro hz; exact Finset.mem_image.mpr ⟨aa z,mem_image_of_mem aa hz,c z⟩
 have G:(aF R q).card=(ay Rf (aa q)).card:=by
  refine card_bij (fun S _↦S.image aa) ?_ ?_ ?_
  ·intro S hS; simp only [aF,ay,Finset.mem_filter,Finset.mem_powerset] at hS ⊢
   exact ⟨image_subset_image hS.1,aP hS.2.1,
    mem_image_of_mem aa hS.2.2.1,
    fun w hw↦by obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw; exact hS.2.2.2 u hu⟩
  ·intro _ _ _ _ d; exact image_injective aa.injective d
  ·intro T hT; simp only [ay,Finset.mem_filter,Finset.mem_powerset] at hT
   refine ⟨T.image aa, ?_, ?_⟩
   ·simp only [aF,Finset.mem_filter,Finset.mem_powerset]
    exact ⟨fun u hu↦by
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
     obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (hT.1 hw); rwa [c x],
     aR hT.2.1,
     by have hv:=mem_image_of_mem aa hT.2.2.1
        change aa (aa q)∈ T.image aa at hv; rwa [c q] at hv,
     fun u hu↦by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; exact hT.2.2.2 w hw⟩
   ·ext z; constructor
    ·intro hz; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; rwa [c w]
    ·intro hz; exact Finset.mem_image.mpr ⟨aa z,mem_image_of_mem aa hz,c z⟩
 have o:(aE X p q).card=(aA Xf (aa p) (aa q)).card:=by
  refine card_bij (fun S _↦S.image aa) ?_ ?_ ?_
  ·intro S hS; simp only [aE,aA,Finset.mem_filter,Finset.mem_powerset] at hS ⊢
   exact ⟨image_subset_image hS.1,aP hS.2.1,
    mem_image_of_mem aa hS.2.2.1,mem_image_of_mem aa hS.2.2.2.1,
    fun w hw↦by obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw; exact hS.2.2.2.2 u hu⟩
  ·intro _ _ _ _ d; exact image_injective aa.injective d
  ·intro T hT; simp only [aA,Finset.mem_filter,Finset.mem_powerset] at hT
   refine ⟨T.image aa, ?_, ?_⟩
   ·simp only [aE,Finset.mem_filter,Finset.mem_powerset]
    exact ⟨fun u hu↦by
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
     obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (hT.1 hw); rwa [c x],
     aR hT.2.1,
     by have hv:=mem_image_of_mem aa hT.2.2.1
        change aa (aa p)∈ T.image aa at hv; rwa [c p] at hv,
     by have hv:=mem_image_of_mem aa hT.2.2.2.1
        change aa (aa q)∈ T.image aa at hv; rwa [c q] at hv,
     fun u hu↦by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; exact hT.2.2.2.2 w hw⟩
   ·ext z; constructor
    ·intro hz; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; rwa [c w]
    ·intro hz; exact Finset.mem_image.mpr ⟨aa z,mem_image_of_mem aa hz,c z⟩
 have C:ag X=af Xf:=by
  unfold ag af
  refine card_bij (fun S _↦S.image aa) ?_ ?_ ?_
  ·intro S hS; simp only [Finset.mem_filter,Finset.mem_powerset] at hS ⊢
   exact ⟨image_subset_image hS.1,hS.2.1.image aa,aP hS.2.2⟩
  ·intro _ _ _ _ d; exact image_injective aa.injective d
  ·intro T hT; simp only [Finset.mem_filter,Finset.mem_powerset] at hT
   refine ⟨T.image aa, ?_, ?_⟩
   ·simp only [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨fun u hu↦by
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
     obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (hT.1 hw); rwa [c x],
     hT.2.1.image aa,aR hT.2.2⟩
   ·ext z; constructor
    ·intro hz; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; rwa [c w]
    ·intro hz; exact Finset.mem_image.mpr ⟨aa z,mem_image_of_mem aa hz,c z⟩
 rw [W,G,o,C]
 exact N
lemma cc {X:Finset ℝ²}
  (hdx:ak X) {p q:ℝ²} (dp:p 0< q 0):
  (aA X p q).card*(aE X p q).card≤ numConvexSubsets X:=by
 classical
 have E: ∀ C∈ aA X p q, ∀ c∈ C,c≠p→ c≠q→0< ad p q c:=by
  intro C hC c hc di dj
  simp only [aA,Finset.mem_filter,Finset.mem_powerset] at hC
  have Q:p 0< c 0:=lt_of_le_of_ne (hC.2.2.2.2 c hc).1 fun e↦
   di (hdx c (hC.1 hc) p (hC.1 hC.2.2.1) e.symm)
  have P:c 0< q 0:=lt_of_le_of_ne (hC.2.2.2.2 c hc).2 fun e↦
   dj (hdx c (hC.1 hc) q (hC.1 hC.2.2.2.1) e)
  have o:=hC.2.1 p hC.2.2.1 c hc q hC.2.2.2.1 Q P
  have dl:=(ar Q P).mp o
  have ds:slope p q*(q 0- p 0)=slope p c*(c 0- p 0)+slope c q*(q 0- c 0):=by
   unfold slope
   field_simp [show q 0- p 0≠0 by linarith,show c 0- p 0≠0 by linarith,
    show q 0- c 0≠0 by linarith]; ring
  have Y:slope p q< slope p c:=by nlinarith
  have m:ad p q c=(q 0- p 0)*(c 1- p 1)- (q 1- p 1)*(c 0- p 0):=by
   unfold ad; ring
  have w:slope p q*(q 0- p 0)=q 1- p 1:=by
   unfold slope; field_simp [show q 0- p 0≠0 by linarith]
  have dq:slope p c*(c 0- p 0)=c 1- p 1:=by
   unfold slope; field_simp [show c 0- p 0≠0 by linarith]
  have:ad p q c=(q 0- p 0)*(c 0- p 0)*(slope p c- slope p q):=by
   rw [m, ← w, ← dq]; ring
  have dn:0<(q 0- p 0)*(c 0- p 0):=mul_pos (by linarith) (by linarith)
  nlinarith
 have N: ∀ U∈ aE X p q, ∀ u∈ U,u≠p→ u≠q→ ad p q u<0:=by
  intro U hU u hu dt du
  simp only [aE,Finset.mem_filter,Finset.mem_powerset] at hU
  have R:p 0< u 0:=lt_of_le_of_ne (hU.2.2.2.2 u hu).1 fun e↦
   dt (hdx u (hU.1 hu) p (hU.1 hU.2.2.1) e.symm)
  have T:u 0< q 0:=lt_of_le_of_ne (hU.2.2.2.2 u hu).2 fun e↦
   du (hdx u (hU.1 hu) q (hU.1 hU.2.2.2.1) e)
  have o:=hU.2.1 p hU.2.2.1 u hu q hU.2.2.2.1 R T
  have dl:=(aU R T).mp o
  have ds:slope p q*(q 0- p 0)=slope p u*(u 0- p 0)+slope u q*(q 0- u 0):=by
   unfold slope
   field_simp [show q 0- p 0≠0 by linarith,show u 0- p 0≠0 by linarith,
    show q 0- u 0≠0 by linarith]; ring
  have Y:slope p u< slope p q:=by nlinarith
  have m:ad p q u=(q 0- p 0)*(u 1- p 1)- (q 1- p 1)*(u 0- p 0):=by
   unfold ad; ring
  have w:slope p q*(q 0- p 0)=q 1- p 1:=by
   unfold slope; field_simp [show q 0- p 0≠0 by linarith]
  have dr:slope p u*(u 0- p 0)=u 1- p 1:=by
   unfold slope; field_simp [show u 0- p 0≠0 by linarith]
  have:ad p q u=(q 0- p 0)*(u 0- p 0)*(slope p u- slope p q):=by
   rw [m, ← w, ← dr]; ring
  have dn:0<(q 0- p 0)*(u 0- p 0):=mul_pos (by linarith) (by linarith)
  nlinarith
 let dom:=aA X p q×ˢ aE X p q
 let convs:=X.powerset.filter fun S:Finset ℝ² ↦ConvexIndep (S:Set ℝ²)
 have dm: ∀ pr∈ dom,pr.1∪pr.2∈ convs:=by
  intro ⟨C,U⟩ v
  obtain ⟨hC,hU⟩:=Finset.mem_product.mp v
  have k:=Finset.mem_filter.mp hC
  have l:=Finset.mem_filter.mp hU
  have x:C∪U⊆ X:=union_subset (Finset.mem_powerset.mp k.1) (Finset.mem_powerset.mp l.1)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr x,
   cb k.2.2.1 k.2.2.2.1 l.2.2.1 l.2.2.2.1 dp
    k.2.1 l.2.1 k.2.2.2.2 l.2.2.2.2 (fun a ha b hb↦hdx a (x ha) b (x hb))⟩
 have dk:Set.InjOn (fun pr:Finset ℝ²×Finset ℝ² ↦pr.1∪pr.2) (dom:Set _):=by
  intro ⟨C1,U1⟩ h1 ⟨C2,U2⟩ h2 I
  obtain ⟨y,J⟩:=Finset.mem_product.mp (Finset.mem_coe.mp h1)
  obtain ⟨D,K⟩:=Finset.mem_product.mp (Finset.mem_coe.mp h2)
  have G: ∀ C U,C∈ aA X p q→ U∈ aE X p q→
    (C∪U).filter (fun z↦0≤ ad p q z)=C:=by
   intro C U hC hU
   have dx:=(Finset.mem_filter.mp hC).2.2.1
   have dz:=(Finset.mem_filter.mp hC).2.2.2.1
   ext z; simp only [Finset.mem_filter,Finset.mem_union]
   constructor
   ·rintro ⟨h|i,dv⟩
    ·exact h
    ·by_cases d:z=p; · rwa [d]
     by_cases g:z=q; · rwa [g]
     linarith [N U hU z i d g]
   ·intro h; refine ⟨Or.inl h, ?_⟩
    by_cases d:z=p; · rw [d]; unfold ad; ring_nf; linarith
    by_cases g:z=q; · rw [g]; unfold ad; ring_nf; linarith
    exact (E C hC z h d g).le
  have O: ∀ C U,C∈ aA X p q→ U∈ aE X p q→
    (C∪U).filter (fun z↦ad p q z≤0)=U:=by
   intro C U hC hU
   have dy:=(Finset.mem_filter.mp hU).2.2.1
   have dA:=(Finset.mem_filter.mp hU).2.2.2.1
   ext z; simp only [Finset.mem_filter,Finset.mem_union]
   constructor
   ·rintro ⟨h|i,dw⟩
    ·by_cases d:z=p; · rwa [d]
     by_cases g:z=q; · rwa [g]
     linarith [E C hC z h d g]
    ·exact i
   ·intro i; refine ⟨Or.inr i, ?_⟩
    by_cases d:z=p; · rw [d]; unfold ad; ring_nf; linarith
    by_cases g:z=q; · rw [g]; unfold ad; ring_nf; linarith
    exact (N U hU z i d g).le
  have V:C1=C2:=by
   have:=congrArg (fun S:Finset ℝ² ↦S.filter fun z↦0≤ ad p q z) I
   rwa [G C1 U1 y J,G C2 U2 D K] at this
  have W:U1=U2:=by
   have:=congrArg (fun S:Finset ℝ² ↦S.filter fun z↦ad p q z≤0) I
   rwa [O C1 U1 y J,O C2 U2 D K] at this
  exact Prod.ext V W
 have dg:dom.card≤ convs.card:=
  calc dom.card=(dom.image fun pr↦pr.1∪pr.2).card:=(card_image_of_injOn dk).symm
    _≤ convs.card:=card_le_card fun S hS↦by
        obtain ⟨pr,v,rfl⟩:=Finset.mem_image.mp hS; exact dm pr v
 have dh:convs.card=numConvexSubsets X:=(aX X).symm
 rw [← dh, ← card_product]; exact dg
lemma cZ {X L R:Finset ℝ²}
  (h:L⊆ X) (k:R⊆ X)
  (hsep: ∀ u∈ L, ∀ v∈ R,u 0< v 0)
  (hdx:ak X) (hnt:NonTrilinear (X:Set ℝ²))
  {p q:ℝ²} (d:p∈ L) (g:q∈ R)
  {s:ℝ}
  (o: ∀ e∈ L, ∀ f∈ R,
   ah X f (slope e f)- ah X e (slope e f)< s∧
   ai X f (slope e f)- ai X e (slope e f)< s):
  logb 2 ((az L p).card:ℝ)+
  logb 2 ((aJ L p).card:ℝ)+
  logb 2 ((ay R q).card:ℝ)+
  logb 2 ((aF R q).card:ℝ)≤
   logb 2 (numConvexSubsets X:ℝ)+
   (logb 2 (af X:ℝ)+logb 2 (ag X:ℝ))+2*s:=by
 have h1:=bY h k hsep hdx hnt d g (fun e he f hf↦(o e he f hf).1)
 have h2:=c5 h k hsep hdx hnt d g (fun e he f hf↦(o e he f hf).2)
 have i:p 0< q 0:=hsep p d q g
 have h3:((aA X p q).card:ℝ)*((aE X p q).card:ℝ)≤
   (numConvexSubsets X:ℝ):=by
  exact_mod_cast cc hdx i
 have E:(0:ℝ)<(az L p).card:=Nat.cast_pos.mpr (bT d)
 have G:(0:ℝ)<(aJ L p).card:=Nat.cast_pos.mpr (bU d)
 have J:(0:ℝ)<(ay R q).card:=Nat.cast_pos.mpr (bQ g)
 have K:(0:ℝ)<(aF R q).card:=Nat.cast_pos.mpr (bR g)
 have y:(0:ℝ)<(af X:ℝ):=
  Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
   ((aI (h d) 0).trans (bj X p 0)))
 have C:(0:ℝ)<(ag X:ℝ):=
  Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
   ((aY (h d) 0).trans (bK X p 0)))
 have x:(0:ℝ)<(numConvexSubsets X:ℝ):=
  lt_of_lt_of_le (by positivity:(0:ℝ)<1)
   (by
    have hc:1≤(aA X p q).card:=by
     classical
     refine card_pos.mpr ⟨{p,q}, ?_⟩
     simp only [aA,Finset.mem_filter,Finset.mem_powerset]
     refine ⟨fun z hz↦by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      ·exact h d
      ·exact k g, ?_,by simp,by simp,fun w hw↦by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl
      ·exact ⟨le_rfl,i.le⟩
      ·exact ⟨i.le,le_rfl⟩⟩
     intro a ha b hb c hc l m
     simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
     rcases ha with ha|ha<;> rcases hb with hb|hb<;> rcases hc with hc|hc<;>
      simp only [ha,hb,hc] at l m<;> linarith
    have hu:1≤(aE X p q).card:=by
     classical
     refine card_pos.mpr ⟨{p,q}, ?_⟩
     simp only [aE,Finset.mem_filter,Finset.mem_powerset]
     refine ⟨fun z hz↦by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      ·exact h d
      ·exact k g, ?_,by simp,by simp,fun w hw↦by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl
      ·exact ⟨le_rfl,i.le⟩
      ·exact ⟨i.le,le_rfl⟩⟩
     intro a ha b hb c hc l m
     simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
     rcases ha with ha|ha<;> rcases hb with hb|hb<;> rcases hc with hc|hc<;>
      simp only [ha,hb,hc] at l m<;> linarith
    exact (show (1:ℝ)≤((aA X p q).card:ℝ)*((aE X p q).card:ℝ) by
     exact_mod_cast (show 1≤(aA X p q).card*(aE X p q).card by nlinarith)).trans h3)
 have I:
   ((az L p).card:ℝ)*((aJ L p).card:ℝ)*
   ((ay R q).card:ℝ)*((aF R q).card:ℝ)≤
   (numConvexSubsets X:ℝ)*((af X:ℝ)*(ag X:ℝ))*
   (2:ℝ)^(2*s):=by
  calc ((az L p).card:ℝ)*((aJ L p).card:ℝ)*
        ((ay R q).card:ℝ)*((aF R q).card:ℝ)
      =(((az L p).card:ℝ)*((ay R q).card:ℝ))*
        (((aJ L p).card:ℝ)*((aF R q).card:ℝ)):=by ring
    _≤(((aA X p q).card:ℝ)*(af X:ℝ)*(2:ℝ)^s)*
        (((aE X p q).card:ℝ)*(ag X:ℝ)*(2:ℝ)^s):=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _=(((aA X p q).card:ℝ)*((aE X p q).card:ℝ))*
        ((af X:ℝ)*(ag X:ℝ))*((2:ℝ)^s*(2:ℝ)^s):=by ring
    _≤(numConvexSubsets X:ℝ)*((af X:ℝ)*(ag X:ℝ))*
        (2:ℝ)^(2*s):=by
        rw [← rpow_add (by norm_num:(0:ℝ)<2),show s+s=2*s by ring]
        gcongr
 have D:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) (by positivity) I
 rw [logb_mul (by positivity) K.ne',
   logb_mul (by positivity) J.ne',
   logb_mul E.ne' G.ne',
   logb_mul (by positivity) (by positivity),
   logb_mul x.ne' (by positivity),
   logb_mul y.ne' C.ne',
   logb_rpow (by norm_num) (by norm_num)] at D
 linarith
end Erdos838
end
section
open Real Finset
open scoped BigOperators EuclideanGeometry
open Filter Asymptotics EuclideanGeometry
namespace Erdos838
lemma bi {P:Finset ℝ²} (hdx:ak P):
  af P≤ numConvexSubsets P:=by
 classical
 rw [aX]
 unfold af
 refine card_le_card fun S hS↦ ?_
 obtain ⟨c,_,e⟩:=Finset.mem_filter.mp hS
 have d:S⊆ P:=Finset.mem_powerset.mp c
 have g:ak S:=fun a ha b hb↦hdx a (d ha) b (d hb)
 exact Finset.mem_filter.mpr ⟨c,bB g e⟩
lemma ci {P:Finset ℝ²} (hdx:ak P):
  ag P≤ numConvexSubsets P:=by
 classical
 rw [aX]
 unfold ag
 refine card_le_card fun S hS↦ ?_
 obtain ⟨c,_,e⟩:=Finset.mem_filter.mp hS
 have d:S⊆ P:=Finset.mem_powerset.mp c
 have g:ak S:=fun a ha b hb↦hdx a (d ha) b (d hb)
 exact Finset.mem_filter.mpr ⟨c,cm g e⟩
lemma cM {Q P:Finset ℝ²} (a:Q⊆ P):
  numConvexSubsets Q≤ numConvexSubsets P:=by
 classical
 rw [aX,aX]
 refine card_le_card fun S hS↦ ?_
 obtain ⟨c,d⟩:=Finset.mem_filter.mp hS
 exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp c).trans a),d⟩
lemma cL (t:ℝ) (P:Finset ℝ²):
  numConvexSubsets (P.image (av t))=numConvexSubsets P:=by
 classical
 rw [aX,aX]
 refine card_bij (fun S _↦S.image (av (-t))) ?_ ?_ ?_
 ·intro S hS
  obtain ⟨g,c⟩:=Finset.mem_filter.mp hS
  have a: ∀ p:ℝ²,av (-t) (av t p)=p:=fun p↦by
   apply aw<;> simp [av]
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
  ·intro p hp
   obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
   obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_powerset.mp g hq)
   rwa [a x]
  ·have d:((S.image (av (-t)):Finset ℝ²):Set ℝ²)=
     av (-t) '' (S:Set ℝ²):=by
    ext p; simp
   rw [d]
   exact (bW (-t) (S:Set ℝ²)).mpr c
 ·intro S₁ _ S₂ _ e
  exact image_injective (av (-t)).injective e
 ·intro T hT
  obtain ⟨h,c⟩:=Finset.mem_filter.mp hT
  have a: ∀ p:ℝ²,av (-t) (av t p)=p:=fun p↦by
   apply aw<;> simp [av]
  refine ⟨T.image (av t),Finset.mem_filter.mpr
   ⟨Finset.mem_powerset.mpr (image_subset_image (Finset.mem_powerset.mp h)), ?_⟩, ?_⟩
  ·have d:((T.image (av t):Finset ℝ²):Set ℝ²)=
     av t '' (T:Set ℝ²):=by ext p; simp
   rw [d]
   exact (bW t (T:Set ℝ²)).mpr c
  ·ext p; simp only [Finset.mem_image]
   constructor
   ·rintro ⟨q,⟨x,hx,rfl⟩,rfl⟩; rwa [a x]
   ·intro hp; exact ⟨av t p,⟨p,hp,rfl⟩,a p⟩
lemma ca {X' L:Finset ℝ²} (g:X'⊆ L):
  af X'≤ ∑ p∈ X',(az L p).card:=by
 classical
 unfold af
 have i:X'.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧ao S)⊆
   X'.biUnion (az L):=by
  intro S hS
  obtain ⟨a,e,d⟩:=Finset.mem_filter.mp hS
  obtain ⟨p,c,h⟩:=exists_min_image S (fun z↦z 0) e
  refine mem_biUnion.mpr ⟨p,Finset.mem_powerset.mp a c, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp a).trans g),
   d,c,h⟩
 exact (card_le_card i).trans card_biUnion_le
lemma ck {X' L:Finset ℝ²} (g:X'⊆ L):
  ag X'≤ ∑ p∈ X',(aJ L p).card:=by
 classical
 unfold ag
 have i:X'.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧aq S)⊆
   X'.biUnion (aJ L):=by
  intro S hS
  obtain ⟨a,e,d⟩:=Finset.mem_filter.mp hS
  obtain ⟨p,c,h⟩:=exists_min_image S (fun z↦z 0) e
  refine mem_biUnion.mpr ⟨p,Finset.mem_powerset.mp a c, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp a).trans g),
   d,c,h⟩
 exact (card_le_card i).trans card_biUnion_le
lemma b9 {X' R:Finset ℝ²} (g:X'⊆ R):
  af X'≤ ∑ q∈ X',(ay R q).card:=by
 classical
 unfold af
 have i:X'.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧ao S)⊆
   X'.biUnion (ay R):=by
  intro S hS
  obtain ⟨a,e,d⟩:=Finset.mem_filter.mp hS
  obtain ⟨q,c,h⟩:=exists_max_image S (fun z↦z 0) e
  refine mem_biUnion.mpr ⟨q,Finset.mem_powerset.mp a c, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp a).trans g),
   d,c,h⟩
 exact (card_le_card i).trans card_biUnion_le
lemma cj {X' R:Finset ℝ²} (g:X'⊆ R):
  ag X'≤ ∑ q∈ X',(aF R q).card:=by
 classical
 unfold ag
 have i:X'.powerset.filter (fun S:Finset ℝ² ↦S.Nonempty∧aq S)⊆
   X'.biUnion (aF R):=by
  intro S hS
  obtain ⟨a,e,d⟩:=Finset.mem_filter.mp hS
  obtain ⟨q,c,h⟩:=exists_max_image S (fun z↦z 0) e
  refine mem_biUnion.mpr ⟨q,Finset.mem_powerset.mp a c, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp a).trans g),
   d,c,h⟩
 exact (card_le_card i).trans card_biUnion_le
lemma bz {H X:Finset ℝ²} (a:H.Nonempty) (Y:H⊆ X)
  (capFn cupFn:ℝ² →ℕ)
  (y: ∀ p∈ H,1≤ capFn p) (g: ∀ p∈ H,1≤ cupFn p)
  (m: ∀ p∈ H,cupFn p≤ ag X)
  {K:ℝ} (U: ∀ p∈ H,logb 2 (capFn p:ℝ)+logb 2 (cupFn p:ℝ)≤ K)
  (w: ∀ X':Finset ℝ²,X'⊆ H→ af X'≤ ∑ p∈ X',capFn p)
  (C: ∀ X':Finset ℝ²,X'⊆ H→ ag X'≤ ∑ p∈ X',cupFn p):
  ∃ X':Finset ℝ²,X'⊆ H∧X'.Nonempty∧
   (H.card:ℝ)≤(1+logb 2 (ag X:ℝ))*(X'.card:ℝ)∧
   logb 2 (af X':ℝ)+logb 2 (ag X':ℝ)≤
    K+1+2*logb 2 (X'.card:ℝ):=by
 classical
 let B:=logb 2 (ag X:ℝ)
 have o:0≤ B:=by
  have h1:1≤ ag X:=
   (g a.choose a.choose_spec).trans (m a.choose a.choose_spec)
  exact logb_nonneg (by norm_num) (by exact_mod_cast h1)
 let bkt (p:ℝ²):ℕ:= ⌊logb 2 (cupFn p:ℝ)⌋₊
 let bkts:=H.image bkt
 obtain ⟨j,_,I⟩:=exists_max_image bkts
  (fun j'↦(H.filter fun p↦bkt p=j').card) (a.image bkt)
 let X':=H.filter fun p↦bkt p=j
 have c:X'⊆ H:=filter_subset _ _
 have T:H.card= ∑ j'∈ bkts,(H.filter fun p↦bkt p=j').card:=
  card_eq_sum_card_fiberwise fun p hp↦mem_image_of_mem bkt hp
 have q:bkts.card≤ ⌊B⌋₊ +1:=by
  have S:bkts⊆ Finset.range (⌊B⌋₊ +1):=by
   intro j' h
   obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
   rw [Finset.mem_range]
   have Q:logb 2 (cupFn p:ℝ)≤ B:=
    logb_le_logb_of_le (by norm_num)
     (Nat.cast_pos.mpr (g p hp)) (Nat.cast_le.mpr (m p hp))
   have G:=Nat.floor_mono Q
   exact Nat.lt_succ_of_le G
  exact (card_le_card S).trans_eq (card_range _)
 have l:(H.card:ℝ)≤(1+B)*(X'.card:ℝ):=by
  have R:H.card≤ bkts.card*X'.card:=by
   rw [T]
   calc ∑ j'∈ bkts,(H.filter fun p↦bkt p=j').card
       ≤ ∑ _j'∈ bkts,X'.card:=sum_le_sum fun j' h↦I j' h
     _=bkts.card*X'.card:=by rw [sum_const,smul_eq_mul]
  have E:(⌊B⌋₊ :ℝ)+1≤1+B:=by linarith [Nat.floor_le o]
  calc (H.card:ℝ)≤(bkts.card:ℝ)*(X'.card:ℝ):=by exact_mod_cast R
    _≤((⌊B⌋₊ +1:ℕ):ℝ)*(X'.card:ℝ):=
        mul_le_mul_of_nonneg_right (by exact_mod_cast q) (Nat.cast_nonneg _)
    _≤(1+B)*(X'.card:ℝ):=by
        push_cast; exact mul_le_mul_of_nonneg_right E (Nat.cast_nonneg _)
 have e:X'.Nonempty:=by
  by_contra he
  rw [not_nonempty_iff_eq_empty] at he
  have:(H.card:ℝ)≤0:=by simpa [he] using l
  have:0< H.card:=a.card_pos
  linarith [Nat.cast_pos (α:=ℝ).mpr this]
 have x:(af X':ℝ)≤(X'.card:ℝ)*(2:ℝ)^(K- (j:ℝ)):=by
  calc (af X':ℝ)
      ≤ ∑ p∈ X',(capFn p:ℝ):=by exact_mod_cast w X' c
    _≤ ∑ _p∈ X',(2:ℝ)^(K- (j:ℝ)):=by
        refine sum_le_sum fun p hp↦ ?_
        have d:p∈ H:=c hp
        have i: ⌊logb 2 (cupFn p:ℝ)⌋₊ =j:=(Finset.mem_filter.mp hp).2
        have dg:(j:ℝ)≤ logb 2 (cupFn p:ℝ):=by
          rw [← i]
          exact Nat.floor_le (logb_nonneg (by norm_num) (by exact_mod_cast g p d))
        have O:logb 2 (capFn p:ℝ)≤ K- (j:ℝ):=by linarith [U p d]
        have k:(0:ℝ)<(capFn p:ℝ):=Nat.cast_pos.mpr (y p d)
        calc (capFn p:ℝ)=(2:ℝ)^(logb 2 (capFn p:ℝ)):=
              (rpow_logb (by norm_num) (by norm_num) k).symm
          _≤(2:ℝ)^(K- (j:ℝ)):=rpow_le_rpow_of_exponent_le (by norm_num) O
    _=(X'.card:ℝ)*(2:ℝ)^(K- (j:ℝ)):=by rw [sum_const,nsmul_eq_mul]
 have D:(ag X':ℝ)≤(X'.card:ℝ)*(2:ℝ)^((j:ℝ)+1):=by
  calc (ag X':ℝ)
      ≤ ∑ p∈ X',(cupFn p:ℝ):=by exact_mod_cast C X' c
    _≤ ∑ _p∈ X',(2:ℝ)^((j:ℝ)+1):=by
        refine sum_le_sum fun p hp↦ ?_
        have d:p∈ H:=c hp
        have i: ⌊logb 2 (cupFn p:ℝ)⌋₊ =j:=(Finset.mem_filter.mp hp).2
        have P:logb 2 (cupFn p:ℝ)≤(j:ℝ)+1:=by
          have:=Nat.lt_floor_add_one (logb 2 (cupFn p:ℝ))
          rw [i] at this; exact this.le
        have k:(0:ℝ)<(cupFn p:ℝ):=Nat.cast_pos.mpr (g p d)
        calc (cupFn p:ℝ)=(2:ℝ)^(logb 2 (cupFn p:ℝ)):=
              (rpow_logb (by norm_num) (by norm_num) k).symm
          _≤(2:ℝ)^((j:ℝ)+1):=rpow_le_rpow_of_exponent_le (by norm_num) P
    _=(X'.card:ℝ)*(2:ℝ)^((j:ℝ)+1):=by rw [sum_const,nsmul_eq_mul]
 have v:(0:ℝ)<(af X':ℝ):=Nat.cast_pos.mpr (aB e)
 have V:(0:ℝ)<(ag X':ℝ):=Nat.cast_pos.mpr (aM e)
 have W:(0:ℝ)<(X'.card:ℝ):=Nat.cast_pos.mpr e.card_pos
 have J:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) v x
 have N:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) V D
 rw [logb_mul W.ne' (by positivity),logb_rpow (by norm_num) (by norm_num)] at J N
 refine ⟨X',c,e,l,by linarith⟩
lemma cf {X:Finset ℝ²} (hdx:ak X) (hnt:NonTrilinear (X:Set ℝ²))
  (G:X.Nonempty) {s:ℝ} (hs:1≤ s)
  (dB:(2:ℝ)*(2+(logb 2 (af X:ℝ)+logb 2 (ag X:ℝ)))^
   ((logb 2 (af X:ℝ)+logb 2 (ag X:ℝ))/s)≤(X.card:ℝ)):
  let A:=logb 2 (af X:ℝ)
  let B:=logb 2 (ag X:ℝ)
  let Z:=A+B
  ∃ X':Finset ℝ²,X'⊆ X∧X'.Nonempty∧
   logb 2 (af X':ℝ)+logb 2 (ag X':ℝ)≤
    (logb 2 (numConvexSubsets X:ℝ)+Z)/2+s+1+2*logb 2 (X.card:ℝ)∧
   logb 2 (X.card:ℝ)- logb 2 (X'.card:ℝ)≤
    (Z/s)*logb 2 (2+Z)+logb 2 (3*(1+B)):=by
 classical
 intro A B Z
 obtain ⟨T,x,V,dA⟩:=cx hdx hnt hs
 have dm:0≤ A:=logb_nonneg (by norm_num) (by exact_mod_cast aB G)
 have dn:0≤ B:=logb_nonneg (by norm_num) (by exact_mod_cast aM G)
 have d3:0≤ Z:=add_nonneg dm dn
 have y:0<(2+Z)^(Z/s):=rpow_pos_of_pos (by linarith) _
 have d2:2≤ T.card:=by
  have:(2:ℝ)≤(T.card:ℝ):=by
   have h1:=dB.trans V
   exact (le_of_mul_le_mul_right (by linarith:(2:ℝ)*(2+Z)^(Z/s)≤(T.card:ℝ)*(2+Z)^(Z/s)) y)
  exact_mod_cast this
 let xs:=T.image (fun p:ℝ² ↦p 0)
 have dl:xs.card=T.card:=by
  apply card_image_of_injOn
  intro a ha b hb C
  exact hdx a (x (Finset.mem_coe.mp ha)) b (x (Finset.mem_coe.mp hb)) C
 let e:=xs.orderEmbOfFin dl
 let mid:=T.card/2
 have J:mid< T.card:=by omega
 let piv:=e ⟨mid,J⟩
 let L:=T.filter fun p↦p 0< piv
 let R:=T.filter fun p↦piv≤ p 0
 have d:L⊆ T:=filter_subset _ _
 have Q:R⊆ T:=filter_subset _ _
 have l:L⊆ X:=d.trans x
 have w:R⊆ X:=Q.trans x
 have hsep: ∀ u∈ L, ∀ v∈ R,u 0< v 0:=fun u hu v hv↦
  lt_of_lt_of_le (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
 have d0:L.card=mid:=by
  have dF:L.card=(Finset.univ.filter fun i:Fin T.card↦i.val< mid).card:=by
   refine card_bij (fun p hp↦(show ∃ i:Fin T.card,e i=p 0 from by
    have:p 0∈ Set.range e:=by
     rw [range_orderEmbOfFin]; exact mem_image_of_mem _ (d hp)
    exact this).choose) ?_ ?_ ?_
   ·intro p hp
    have dY:=(show ∃ i:Fin T.card,e i=p 0 from by
     have:p 0∈ Set.range e:=by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem _ (d hp)
     exact this).choose_spec
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have dK:e (show ∃ i:Fin T.card,e i=p 0 from by
     have:p 0∈ Set.range e:=by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem _ (d hp)
     exact this).choose< e ⟨mid,J⟩:=by rw [dY]; exact (Finset.mem_filter.mp hp).2
    exact e.lt_iff_lt.mp dK
   ·intro p1 h1 p2 h2 C
    have dW:=(show ∃ i:Fin T.card,e i=p1 0 from by
     have:p1 0∈ Set.range e:=by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem _ (d h1)
     exact this).choose_spec
    have dX:=(show ∃ i:Fin T.card,e i=p2 0 from by
     have:p2 0∈ Set.range e:=by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem _ (d h2)
     exact this).choose_spec
    have:p1 0=p2 0:=by rw [← dW, ← dX,C]
    exact hdx p1 (l h1) p2 (l h2) this
   ·intro i hi
    have dL:e i∈ xs:=orderEmbOfFin_mem xs dl i
    obtain ⟨p,dk,dj⟩:=Finset.mem_image.mp dL
    have dM:p∈ L:=Finset.mem_filter.mpr ⟨dk,by
     rw [dj]; exact e.strictMono (show i<⟨mid,J⟩ from (Finset.mem_filter.mp hi).2)⟩
    refine ⟨p,dM,e.injective ?_⟩
    have hs:=(show ∃ j:Fin T.card,e j=p 0 from by
     have:p 0∈ Set.range e:=by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem _ dk
     exact this).choose_spec
    rw [hs,dj]
  rw [dF]
  have dG:(Finset.univ.filter fun i:Fin T.card↦i.val< mid).card=mid:=by
   calc (Finset.univ.filter fun i:Fin T.card↦i.val< mid).card
       =(Finset.range mid).card:=by
         refine card_bij (fun i _↦i.val)
           (fun i hi↦Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
           (fun _ _ _ _ h↦Fin.ext h)
           (fun k hk↦⟨⟨k,by have:=Finset.mem_range.mp hk; omega⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_range.mp hk⟩,rfl⟩)
     _=mid:=card_range mid
  exact dG
 have d1:R.card=T.card- mid:=by
  have dP:=card_filter_add_card_filter_not (s:=T) (p:=fun p↦p 0< piv)
  have dH:R=T.filter (fun p↦ ¬ p 0< piv):=by
   ext p; simp only [R,Finset.mem_filter,not_lt]
  change L.card+(T.filter (fun p↦ ¬ p 0< piv)).card=T.card at dP
  rw [dH]; omega
 have dq:T.card≤3*L.card:=by omega
 have dt:T.card≤3*R.card:=by omega
 have P:L.Nonempty:=card_pos.mp (by omega)
 have U:R.Nonempty:=card_pos.mp (by omega)
 let sumL (p:ℝ²):ℝ:=
  logb 2 ((az L p).card:ℝ)+logb 2 ((aJ L p).card:ℝ)
 let sumR (q:ℝ²):ℝ:=
  logb 2 ((ay R q).card:ℝ)+logb 2 ((aF R q).card:ℝ)
 obtain ⟨pmax,dQ,dO⟩:=exists_max_image L sumL P
 obtain ⟨qmax,dV,dU⟩:=exists_max_image R sumR U
 have dZ:=cZ l w hsep hdx hnt dQ dV
  (fun e he f hf↦let h:=dA e (d he) f (Q hf) (hsep e he f hf); ⟨h.2.1,h.2.2.2⟩)
 set K:=(logb 2 (numConvexSubsets X:ℝ)+Z)/2+s
 have dI:(∀ p∈ L,sumL p≤ K)∨(∀ q∈ R,sumR q≤ K):=by
  by_cases di:sumL pmax≤ K
  ·exact Or.inl fun p hp↦(dO p hp).trans di
  ·exact Or.inr fun q hq↦(dU q hq).trans (by dsimp only [sumL,sumR,K,Z,A,B] at dZ di ⊢; linarith)
 have dh: ∀ {Y:Finset ℝ²},Y⊆ X→ ∀ (f:ℝ² → Finset (Finset ℝ²)),
   (∀ p∈ Y, ∀ S∈ f p,S⊆ Y∧S.Nonempty∧aq S)→
   ∀ p∈ Y,(f p).card≤ ag X:=by
  intro Y I f hf p hp
  unfold ag
  refine card_le_card fun S hS↦ ?_
  obtain ⟨D,E,m⟩:=hf p hp S hS
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (D.trans I),E,m⟩
 have d4: ∀ {Y:Finset ℝ²},Y⊆ X→ ∀ (f:ℝ² → Finset (Finset ℝ²)),
   (∀ p∈ Y, ∀ S∈ f p,S⊆ Y∧S.Nonempty∧ao S)→
   ∀ p∈ Y,(f p).card≤ af X:=by
  intro Y I f hf p hp
  unfold af
  refine card_le_card fun S hS↦ ?_
  obtain ⟨D,E,dy⟩:=hf p hp S hS
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (D.trans I),E,dy⟩
 have finish: ∀ {H:Finset ℝ²} (N:H⊆ X) (O:T.card≤3*H.card)
   (X':Finset ℝ²) (W:X'⊆ H) (c:X'.Nonempty)
   (dp:(H.card:ℝ)≤(1+B)*(X'.card:ℝ))
   (o:logb 2 (af X':ℝ)+logb 2 (ag X':ℝ)≤
    K+1+2*logb 2 (X'.card:ℝ)),
   ∃ X'':Finset ℝ²,X''⊆ X∧X''.Nonempty∧
    logb 2 (af X'':ℝ)+logb 2 (ag X'':ℝ)≤
     K+1+2*logb 2 (X.card:ℝ)∧
    logb 2 (X.card:ℝ)- logb 2 (X''.card:ℝ)≤
     (Z/s)*logb 2 (2+Z)+logb 2 (3*(1+B)):=by
  intro H N O X' W c dp o
  have dg:X'⊆ X:=W.trans N
  have d5:logb 2 (X'.card:ℝ)≤ logb 2 (X.card:ℝ):=
   logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr c.card_pos)
    (Nat.cast_le.mpr (card_le_card dg))
  have dE:(X.card:ℝ)≤(X'.card:ℝ)*((2+Z)^(Z/s)*(3*(1+B))):=by
   have dz:(T.card:ℝ)≤3*(H.card:ℝ):=by exact_mod_cast O
   calc (X.card:ℝ)≤(T.card:ℝ)*(2+Z)^(Z/s):=V
     _≤(3*(H.card:ℝ))*(2+Z)^(Z/s):=
         mul_le_mul_of_nonneg_right dz y.le
     _≤(3*((1+B)*(X'.card:ℝ)))*(2+Z)^(Z/s):=
         mul_le_mul_of_nonneg_right (by linarith) y.le
     _=(X'.card:ℝ)*((2+Z)^(Z/s)*(3*(1+B))):=by ring
  have dR:(0:ℝ)<(X.card:ℝ):=Nat.cast_pos.mpr G.card_pos
  have dS:(0:ℝ)<(X'.card:ℝ):=Nat.cast_pos.mpr c.card_pos
  have dJ:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) dR dE
  rw [logb_mul dS.ne' (by positivity),
    logb_mul y.ne' (by positivity),
    logb_rpow_eq_mul_logb_of_pos (by linarith)] at dJ
  exact ⟨X',dg,c,by linarith,by linarith⟩
 rcases dI with ds|dv
 ·obtain ⟨X',dC,c,dr,o⟩:=bz P l
   (fun p↦(az L p).card) (fun p↦(aJ L p).card)
   (fun p hp↦bT hp)
   (fun p hp↦bU hp)
   (dh l (aJ L) fun p _ S hS↦by
    obtain ⟨dw,m,dN,_⟩:=Finset.mem_filter.mp hS
    exact ⟨Finset.mem_powerset.mp dw,⟨p,dN⟩,m⟩)
   ds
   (fun X' g↦ca g)
   (fun X' g↦ck g)
  exact finish l dq X' dC c dr o
 ·obtain ⟨X',dD,c,du,o⟩:=bz U w
   (fun q↦(ay R q).card) (fun q↦(aF R q).card)
   (fun q hq↦bQ hq)
   (fun q hq↦bR hq)
   (dh w (aF R) fun q _ S hS↦by
    obtain ⟨dx,m,dT,_⟩:=Finset.mem_filter.mp hS
    exact ⟨Finset.mem_powerset.mp dx,⟨q,dT⟩,m⟩)
   dv
   (fun X' g↦b9 g)
   (fun X' g↦cj g)
  exact finish w dt X' dD c du o
/- 在非空子集中最小化规模损失与两种链的对数计数之和。对极小元使用一次拼接不等式即可比较两个极限。 -/
set_option maxHeartbeats 900000 in
lemma compactSub {P:Finset ℝ²} (h:ak P) (d:NonTrilinear (P:Set ℝ²)) (p:P.Nonempty)
 {L e:ℝ} (l:logb 2 (P.card:ℝ)=L) (a:0<e) (b:e≤1/16)
 (m:16≤L) (r:4≤e*L) (t:(12/e+4)*logb 2 L≤e^2*L)
 (k:logb 2 (numConvexSubsets P:ℝ)≤2*L^2):
 ∃ X⊆P,X.Nonempty ∧ L-4*e*L≤logb 2 (X.card:ℝ) ∧
 logb 2 (af X:ℝ)+logb 2 (ag X:ℝ)≤logb 2 (numConvexSubsets P:ℝ)+8*e*L^2:=by
 classical
 let Z (X:Finset ℝ²):=logb 2 (af X:ℝ)+logb 2 (ag X:ℝ)
 let W (X:Finset ℝ²):=L*(L-logb 2 (X.card:ℝ))+e*Z X
 let S:=P.powerset.filter Finset.Nonempty
 have u:P∈S:=by simp [S,p]
 obtain ⟨X,j,o⟩:=exists_min_image S W ⟨_,u⟩
 have x:=mem_powerset.mp (mem_filter.mp j).1
 have y:=(mem_filter.mp j).2
 have q:(1:ℝ)<2:=by norm_num
 have f:0<L:=by linarith
 have n:0≤logb 2 (af X:ℝ):=logb_nonneg q (by exact_mod_cast aB y)
 have g:0≤logb 2 (ag X:ℝ):=logb_nonneg q (by exact_mod_cast aM y)
 have v:logb 2 (X.card:ℝ)≤L:=l ▸ logb_le_logb_of_le q (Nat.cast_pos.mpr y.card_pos) (Nat.cast_le.mpr (card_le_card x))
 have H:Z P≤4*L^2:=by
  have h1:=logb_le_logb_of_le q (Nat.cast_pos.mpr (aB p)) (Nat.cast_le.mpr (bi h))
  have h2:=logb_le_logb_of_le q (Nat.cast_pos.mpr (aM p)) (Nat.cast_le.mpr (ci h))
  unfold Z; linarith
 have T:=o P u
 unfold W at T
 rw [l] at T
 have nn:0≤Z X:=add_nonneg n g
 have z:Z X≤4*L^2:=by
  apply le_of_mul_le_mul_left _ a
  nlinarith only [T,mul_le_mul_of_nonneg_left H a.le,mul_nonneg f.le (sub_nonneg.mpr v)]
 have s:L-4*e*L≤logb 2 (X.card:ℝ):=by
  apply le_of_mul_le_mul_left _ f
  nlinarith only [T,mul_le_mul_of_nonneg_left H a.le,mul_nonneg a.le nn]
 have U:0≤logb 2 L:=logb_nonneg q (by linarith)
 have i:1≤logb 2 L:=by
  simpa [logb_self_eq_one q] using logb_le_logb_of_le q (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤L by linarith)
 have A:logb 2 (2+Z X)≤3*logb 2 L:=by
  have h:2+Z X≤L^3:=by nlinarith [mul_le_mul_of_nonneg_right m (sq_nonneg L)]
  simpa [logb_pow] using logb_le_logb_of_le q (by positivity) h
 have B:logb 2 (3*(1+logb 2 (ag X:ℝ)))≤4*logb 2 L:=by
  have h:3*(1+logb 2 (ag X:ℝ))≤L^4:=by
   have w:logb 2 (ag X:ℝ)≤4*L^2:=by unfold Z at z; linarith
   nlinarith [mul_le_mul_of_nonneg_right (show 16≤L^2 by nlinarith) (sq_nonneg L)]
  simpa [logb_pow] using logb_le_logb_of_le q (by positivity) h
 have J:Z X/(e*L^2)≤4/e:=by
  rw [div_le_div_iff₀ (by positivity) a]
  nlinarith [mul_le_mul_of_nonneg_right z a.le]
 have G:Z X/(e*L^2)*logb 2 (2+Z X)≤12/e*logb 2 L:=by
  rw [show 12/e*logb 2 L=4/e*(3*logb 2 L) by ring]
  exact mul_le_mul J A (logb_nonneg q (by linarith)) (by positivity)
 have w:2*(2+Z X)^(Z X/(e*L^2))≤(X.card:ℝ):=by
  have N:0<(X.card:ℝ):=by exact_mod_cast card_pos.mpr y
  apply (logb_le_logb q (by positivity) N).mp
  rw [logb_mul (by norm_num) (by positivity),logb_self_eq_one (by norm_num),logb_rpow_eq_mul_logb_of_pos (by positivity)]
  have :e^2≤1/8:=by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this f.le,mul_le_mul_of_nonneg_right b f.le]
 have hX:ak X:=fun i c j z↦h _ (x c) _ (x z)
 have dX:NonTrilinear (X:Set ℝ²):=fun i c j z l v↦d (x c) (x z) (x v)
 obtain ⟨Y,C,D,F,I⟩:=cf hX dX y (s:=e*L^2) (by nlinarith [mul_le_mul_of_nonneg_right r f.le]) w
 have O:=o Y (mem_filter.mpr ⟨mem_powerset.mpr (C.trans x),D⟩)
 have E:logb 2 (X.card:ℝ)-logb 2 (Y.card:ℝ)≤e^2*L:=by
  change _≤Z X/(e*L^2)*logb 2 (2+Z X)+_ at I
  linarith
 have V:Z X≤Z Y+e*L^2:=by
  unfold W at O
  apply le_of_mul_le_mul_left _ a
  nlinarith only [O,mul_le_mul_of_nonneg_left E f.le]
 have M:=logb_le_logb_of_le q (Nat.cast_pos.mpr ((aB y).trans (bi hX))) (Nat.cast_le.mpr (cM x))
 refine ⟨X,x,y,s,?_⟩
 unfold Z at V
 nlinarith only [V,M,F,v,m,mul_le_mul_of_nonneg_right r f.le]
set_option maxHeartbeats 600000 in
lemma cH {c:ℝ} (c0:0≤c) (c1:c≤1)
 (a:Tendsto (fun n:ℕ↦logb 2 (g n:ℝ)/(logb 2 (n:ℝ))^2) atTop (nhds c)):
 Tendsto (fun n:ℕ↦logb 2 (f n:ℝ)/(logb 2 (n:ℝ))^2) atTop (nhds c):=by
 classical
 rw [tendsto_order]
 have q:(1:ℝ)<2:=by norm_num
 constructor
 · intro r h
   let e:=min (1/16:ℝ) ((c-r)/20)
   have z:0<e:=lt_min (by norm_num) (by linarith)
   have b:e≤1/16:=min_le_left _ _
   obtain ⟨N,j⟩:=eventually_atTop.mp (a.eventually (lt_mem_nhds (show c-e<c by linarith)))
   have U:Tendsto (fun n:ℕ↦logb 2 (n:ℝ)) atTop atTop:=
    (Real.tendsto_logb_atTop q).comp tendsto_natCast_atTop_atTop
   have dm:Tendsto (fun x:ℝ↦logb 2 x/x) atTop (nhds 0):=by
    have dg:Tendsto (fun x:ℝ↦log x/x) atTop (nhds 0):=by
     simpa [rpow_one] using isLittleO_log_rpow_atTop (r:=(1:ℝ)) one_pos|>.tendsto_div_nhds_zero
    have:(fun x:ℝ↦logb 2 x/x)=fun x:ℝ↦(log 2)⁻¹*(log x/x):=by
     ext x; rw [logb]; ring
    rw [this]; simpa using dg.const_mul (log 2)⁻¹
   filter_upwards [U.eventually_ge_atTop 16,U.eventually_ge_atTop (4/e),
    U.eventually_ge_atTop (2*logb 2 ((N:ℝ)+1)),eventually_ge_atTop 2,
    (dm.comp U).eventually (gt_mem_nhds (by positivity : 0<e^2/(12/e+4))),
    bk (ε:=1) (by norm_num)] with n m l u dK t0 T
   set L:=logb 2 (n:ℝ)
   have hL_pos:0<L:=by linarith
   obtain ⟨P0,G,di,V⟩:=Nat.sInf_mem (bM n)
   obtain ⟨t,hdx⟩:=cv P0
   let P:=P0.image (av t)
   have he:P.card=n:=by
    rw [card_image_of_injective _ (av t).injective,G]
   have hnt:NonTrilinear (P:Set ℝ²):=by
    have I:(P:Set ℝ²)=av t '' (P0:Set ℝ²):=by ext p; simp [P]
    rw [I]; exact (cV t _).mpr di
   have h:numConvexSubsets P=f n:=by
    rw [cL,V]; rfl
   have dy:logb 2 (numConvexSubsets P:ℝ)≤2*L^2:=by
    rw [h]
    have R:(0:ℝ)<(f n:ℝ):=Nat.cast_pos.mpr (bS n)
    have O:(f n:ℝ)≤(g n:ℝ):=by exact_mod_cast bN (n:=n) (by omega)
    have h1:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) R O
    have h2:=(div_le_iff₀ (sq_pos_of_pos hL_pos)).mp T
    linarith
   have p:P.Nonempty:=card_pos.mp (by omega)
   have i:logb 2 L / L < e^2/(12/e+4):=t0
   rw [div_lt_div_iff₀ hL_pos (by positivity)] at i
   obtain ⟨X,v,Y,k,D⟩:=compactSub hdx hnt p (L:=L) (by rw [he]) z b m
    (by linarith [(div_le_iff₀ z).mp l]) (by linarith) dy
   let W:=logb 2 (X.card:ℝ)
   have M:W≤L:=logb_le_logb_of_le q (Nat.cast_pos.mpr Y.card_pos)
    (Nat.cast_le.mpr ((card_le_card v).trans_eq he))
   have A:L/2≤W:=by unfold W; nlinarith [mul_le_mul_of_nonneg_right b hL_pos.le]
   have B:0<W:=by linarith
   have C:N≤X.card:=by
    have g:logb 2 ((N:ℝ)+1)≤logb 2 (X.card:ℝ):=by change _≤W; linarith
    have f:=(logb_le_logb q (by positivity) (Nat.cast_pos.mpr Y.card_pos)).mp g
    exact_mod_cast (by linarith : (N:ℝ)≤X.card)
   have H:ak X:=fun i c j z↦hdx _ (v c) _ (v z)
   have I:NonTrilinear (X:Set ℝ²):=fun i x j y k t↦hnt (v x) (v y) (v t)
   have R:=logb_le_logb_of_le q (Nat.cast_pos.mpr (aS Y.card_pos)) (Nat.cast_le.mpr (ba rfl I H))
   rw [Nat.cast_mul,logb_mul (Nat.cast_pos.mpr (aB Y)).ne' (Nat.cast_pos.mpr (aM Y)).ne'] at R
   have J:=(lt_div_iff₀ (sq_pos_of_pos B)).mp (j _ C)
   have F:W^2≤L^2:=by gcongr
   have G:L^2-W^2≤8*e*L^2:=by
    have E:L-W≤4*e*L:=by unfold W; linarith
    nlinarith only [mul_le_mul E (show L+W≤2*L by linarith) (by positivity) (by positivity)]
   rw [h] at D
   apply (lt_div_iff₀ (sq_pos_of_pos hL_pos)).mpr
   have V:e≤(c-r)/20:=min_le_right _ _
   nlinarith only [J,R,D,G,mul_le_mul_of_nonneg_right c1 (sub_nonneg.mpr F),
    mul_le_mul_of_nonneg_left F z.le,mul_le_mul_of_nonneg_right V (sq_nonneg L),
    mul_pos z (sq_pos_of_pos hL_pos)]
 intro r h
 filter_upwards [a.eventually (gt_mem_nhds h),eventually_ge_atTop 2] with n k i
 exact lt_of_le_of_lt (div_le_div_of_nonneg_right
  (logb_le_logb_of_le q (Nat.cast_pos.mpr (bS n)) (Nat.cast_le.mpr (bN i))) (sq_nonneg _)) k
end Erdos838
end
section
open Real Finset
open scoped BigOperators EuclideanGeometry
open EuclideanGeometry
namespace Erdos838
def ac (i j:ℝ²):ℝ:= -slope i j
def aj (p:ℝ²) (t:ℝ):ℝ:=p 1+t*p 0
lemma ax {i j:ℝ²} (c:i 0< j 0) (t:ℝ):
  aj j t< aj i t↔t< ac i j:=by
 unfold aj ac slope
 have a:0< j 0- i 0:=by linarith
 constructor
 ·intro h
  have h1:t*(j 0- i 0)< -(j 1- i 1):=by linarith
  have h2:t< -(j 1- i 1)/(j 0- i 0):=(lt_div_iff₀ a).mpr h1
  rwa [neg_div] at h2
 ·intro h
  rw [← neg_div] at h
  have h1:t*(j 0- i 0)< -(j 1- i 1):=(lt_div_iff₀ a).mp h
  linarith
lemma aK {i j:ℝ²} (c:i 0< j 0) (t:ℝ):
  aj i t< aj j t↔ac i j< t:=by
 unfold aj ac slope
 have a:0< j 0- i 0:=by linarith
 constructor
 ·intro h
  have h1: -(j 1- i 1)< t*(j 0- i 0):=by linarith
  have h2: -(j 1- i 1)/(j 0- i 0)< t:=(div_lt_iff₀ a).mpr h1
  rwa [neg_div] at h2
 ·intro h
  rw [← neg_div] at h
  have h1: -(j 1- i 1)< t*(j 0- i 0):=(div_lt_iff₀ a).mp h
  linarith
lemma cs {a b c:ℝ²} (d:a 0< b 0) (e:b 0< c 0)
  (h:ad a b c≠0):
  (ac a b< ac a c∧ac a c< ac b c)∨
  (ac b c< ac a c∧ac a c< ac a b):=by
 have i:a 0< c 0:=d.trans e
 have m:slope a c*(c 0- a 0)=slope a b*(b 0- a 0)+slope b c*(c 0- b 0):=by
  unfold slope
  field_simp [show c 0- a 0≠0 by linarith,show b 0- a 0≠0 by linarith,
   show c 0- b 0≠0 by linarith]
  ring
 have g:slope a b≠slope b c:=by
  intro eq
  apply h
  rw [bb d e,eq]; ring
 rcases lt_or_gt_of_ne g with l|k
 ·right
  have h1:slope a b< slope a c:=by nlinarith
  have h2:slope a c< slope b c:=by nlinarith
  unfold ac; exact ⟨by linarith,by linarith⟩
 ·left
  have h1:slope b c< slope a c:=by nlinarith
  have h2:slope a c< slope a b:=by nlinarith
  unfold ac; exact ⟨by linarith,by linarith⟩
def dCost (P:Finset ℝ²) (i j:ℝ²):ℝ:=
 min (ah P j (slope i j)- ah P i (slope i j))
   (ai P j (slope i j)- ai P i (slope i j))
lemma db {m:ℕ} (N:Fin (m+1)→ℝ) (Δ:Fin m→ℝ)
  (c: ∀ k,0< N k) (l: ∀ k,0≤Δ k)
  (g: ∀ k:Fin m,N k.castSucc+Δ k≤ N k.succ):
  ∑ k:Fin m,Δ k/N k.succ≤ log (N (Fin.last m))- log (N 0):=by
 have i: ∀ k:Fin m,Δ k/N k.succ≤ log (N k.succ)- log (N k.castSucc):=by
  intro k
  have d:0< N k.castSucc:=c k.castSucc
  have a:0< N k.succ:=c k.succ
  have h1:Δ k/N k.succ≤1- N k.castSucc/N k.succ:=by
   have:(N k.castSucc+Δ k)/N k.succ≤1:=(div_le_one a).mpr (g k)
   rw [add_div] at this; linarith
  have h2:1- N k.castSucc/N k.succ≤ -log (N k.castSucc/N k.succ):=by
   have:=log_le_sub_one_of_pos (div_pos d a)
   linarith
  rw [log_div d.ne' a.ne'] at h2
  linarith
 have h: ∀ {r:ℕ} (s:Fin (r+1)→ℝ),
   ∑ k:Fin r,(s k.succ- s k.castSucc)=s (Fin.last r)- s 0:=by
  intro r
  induction r with
  |zero=> intro s; simp
  |succ r ihr=>
    intro s
    rw [Fin.sum_univ_castSucc]
    have h1:=ihr (fun j↦s j.castSucc)
    change (∑ k:Fin r,(s k.castSucc.succ- s k.castSucc.castSucc))=
     s (Fin.last r).castSucc- s 0 at h1
    have e:(Fin.last r).succ=Fin.last (r+1):=rfl
    rw [e]; linarith
 calc ∑ k:Fin m,Δ k/N k.succ
     ≤ ∑ k:Fin m,(log (N k.succ)- log (N k.castSucc)):=
       sum_le_sum fun k _↦i k
   _=log (N (Fin.last m))- log (N 0):=h (fun k↦log (N k))
lemma bJ {P:Finset ℝ²}
  (hdx:ak P) (hnt:NonTrilinear (P:Set ℝ²))
  {i j:ℝ²} (hi:i∈ P) (hj:j∈ P) (e:i 0< j 0)
  {t:ℝ} (ht:slope i j< t):
  (ae P j t).card+(ae P i (slope i j)).card≤
   (ae P j (slope i j)).card:=by
 classical
 set θ:=slope i j
 let newCaps:=(ae P i θ).image (insert j)
 have dg:ae P j t⊆ ae P j θ:=bH P j ht.le
 have dh:newCaps⊆ ae P j θ:=by
  intro T hT
  obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hT
  simp only [ae,Finset.mem_filter,Finset.mem_powerset] at hS ⊢
  obtain ⟨h,I,y,q,v⟩:=hS
  have C: ∀ w∈ S,w 0< j 0:=fun w hw↦(q w hw).trans_lt e
  have E: ∀ w∈ P,w 0< i 0→θ≤ slope w i→θ< slope w i:=by
   intro w hw G X
   refine lt_of_le_of_ne X fun eq↦ ?_
   have Y:ad w i j=0:=by
    rw [bb G e]
    change (i 0- w 0)*(j 0- i 0)*(θ- slope w i)=0
    rw [eq]; ring
   exact hnt hw hi hj
    (fun e1↦G.ne (congrArg (fun z:ℝ² ↦z 0) e1))
    (fun e2↦e.ne (congrArg (fun z:ℝ² ↦z 0) e2))
    (fun e3↦(G.trans e).ne (congrArg (fun z:ℝ² ↦z 0) e3))
    (aD Y)
  refine ⟨insert_subset hj h, ?_,mem_insert_self j S, ?_, ?_⟩
  ·intro a ha b hb c hc g k
   rcases Finset.mem_insert.mp ha with m|ha<;>
   rcases Finset.mem_insert.mp hb with o|hb<;>
   rcases Finset.mem_insert.mp hc with x|hc
   ·rw [m,o] at g; linarith
   ·rw [m,o] at g; linarith
   ·rw [m] at g; rw [x] at k; linarith
   ·rw [m] at g; linarith [C b hb]
   ·rw [o,x] at k; linarith
   ·rw [o] at k; linarith [C c hc]
   ·rw [x] at k ⊢
    apply (ar g k).mpr
    rcases eq_or_lt_of_le (q b hb) with d|d
    ·rw [hdx b (h hb) i hi d]
     exact E a (h ha) (by rwa [← hdx b (h hb) i hi d])
      (v a ha (fun e1↦by
       have:=congrArg (fun z:ℝ² ↦z 0) e1
       linarith))
    ·have O:=E b (h hb) d (v b hb (fun e1↦d.ne (congrArg (fun z:ℝ² ↦z 0) e1)))
     have dj:=a9 d e
      ((ar d e).mpr O)
     have dk:=(ar g d).mp (I a ha b hb i y g d)
     linarith
   ·exact I a ha b hb c hc g k
  ·intro w hw
   rcases Finset.mem_insert.mp hw with rfl|hw
   ·exact le_rfl
   ·exact (C w hw).le
  ·intro w hw D
   rcases Finset.mem_insert.mp hw with rfl|hw
   ·exact absurd rfl D
   ·rcases eq_or_lt_of_le (q w hw) with l|l
    ·rw [hdx w (h hw) i hi l]
    ·have di:=E w (h hw) l (v w hw (fun e1↦l.ne (congrArg (fun z:ℝ² ↦z 0) e1)))
     exact (a9 l e
      ((ar l e).mpr di)).1.le
 have Q:Disjoint (ae P j t) newCaps:=by
  rw [disjoint_left]
  intro T K N
  obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp N
  have y:i∈ S:=(Finset.mem_filter.mp hS).2.2.1
  have R:i∈ insert j S:=mem_insert_of_mem y
  have D:i≠j:=fun eq↦e.ne (congrArg (fun z:ℝ² ↦z 0) eq)
  have dl:=(Finset.mem_filter.mp K).2.2.2.2 i R D
  linarith
 have U:Set.InjOn (insert j) ((ae P i θ:Finset (Finset ℝ²)):Set (Finset ℝ²)):=by
  intro S1 h1 S2 h2 J
  have V:j ∉ S1:=fun hm↦by
   have:=(Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.2.2.1 j hm; linarith
  have W:j ∉ S2:=fun hm↦by
   have:=(Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.2.2.1 j hm; linarith
  have:=congrArg (fun T:Finset ℝ² ↦T.erase j) J
  simpa [V,W] using this
 calc (ae P j t).card+(ae P i θ).card
     =(ae P j t).card+newCaps.card:=by
       rw [card_image_of_injOn U]
   _=(ae P j t∪newCaps).card:=(card_union_of_disjoint Q).symm
   _≤(ae P j θ).card:=card_le_card (union_subset dg dh)
lemma b0 {P:Finset ℝ²} (hdx:ak P) (hnt:NonTrilinear (P:Set ℝ²))
  {j:ℝ²} (hj:j∈ P):
  ∑ i∈ P.filter (fun i↦i 0< j 0),
   (2:ℝ)^(-(ah P j (slope i j)- ah P i (slope i j)))≤
   logb 2 (af P:ℝ)*log 2:=by
 classical
 let preds:=P.filter (fun i↦i 0< j 0)
 by_cases he:preds.card=0
 ·have dl:preds= ∅ :=card_eq_zero.mp he
  change ∑ i∈ preds,_≤_
  rw [dl,sum_empty]
  have h1:1≤ af P:=(aI hj 0).trans (bj P j 0)
  exact mul_nonneg (logb_nonneg (by norm_num) (by exact_mod_cast h1)) (log_pos (by norm_num)).le
 have x: ∀ a∈ preds, ∀ b∈ preds,a≠b→ slope a j≠slope b j:=by
  intro a ha b hb K d
  have J:a∈ P:=(Finset.mem_filter.mp ha).1
  have R:b∈ P:=(Finset.mem_filter.mp hb).1
  have O:a 0< j 0:=(Finset.mem_filter.mp ha).2
  have S:b 0< j 0:=(Finset.mem_filter.mp hb).2
  have dk:ad a b j=0:=by
   have I:j 1- a 1=slope a j*(j 0- a 0):=by
    unfold slope; field_simp [show j 0- a 0≠0 by linarith]
   have Q:j 1- b 1=slope b j*(j 0- b 0):=by
    unfold slope; field_simp [show j 0- b 0≠0 by linarith]
   have dn:(b 0- a 0)*(j 1- a 1)- (b 1- a 1)*(j 0- a 0)=
     (j 0- a 0)*(j 1- b 1)- (j 0- b 0)*(j 1- a 1):=by ring
   unfold ad; rw [dn,I,Q,d]; ring
  exact hnt J R hj K
   (fun e↦S.ne (congrArg (fun z:ℝ² ↦z 0) e))
   (fun e↦O.ne (congrArg (fun z:ℝ² ↦z 0) e))
   (aD dk)
 let evs:=preds.image (fun i↦ac i j)
 have v:evs.card=preds.card:=
  card_image_of_injOn fun a ha b hb d↦by
   by_contra q
   exact x a ha b hb q (by unfold ac at d; linarith)
 set m:=preds.card
 let e:=evs.orderEmbOfFin v
 have l: ∀ k:Fin m, ∃ i∈ preds,ac i j=e k:=fun k↦
  Finset.mem_image.mp (orderEmbOfFin_mem evs v k)
 let idx (k:Fin m):ℝ²:=(l k).choose
 have c: ∀ k:Fin m,idx k∈ preds:=fun k↦(l k).choose_spec.1
 have g: ∀ k:Fin m,ac (idx k) j=e k:=fun k↦(l k).choose_spec.2
 have w: ∀ k:Fin m,slope (idx k) j= -e k:=fun k↦by
  have:=g k; unfold ac at this; linarith
 let N (k:Fin (m+1)):ℝ:=
  Fin.cases (1:ℝ) (fun i↦((ae P j (slope (idx i) j)).card:ℝ)) k
 let Δ (k:Fin m):ℝ:=((ae P (idx k) (slope (idx k) j)).card:ℝ)
 have h: ∀ k,0< N k:=fun k↦
  Fin.cases (by norm_num:(0:ℝ)<1)
   (fun i↦Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (aI hj _))) k
 have ds: ∀ k,0≤Δ k:=fun k↦Nat.cast_nonneg _
 have dp: ∀ k:Fin m,N k.castSucc+Δ k≤ N k.succ:=by
  intro k
  by_cases Y:k.val=0
  ·have T:k.castSucc=0:=by ext; exact Y
   rw [T]
   have h0:=bJ hdx hnt
    (Finset.mem_filter.mp (c k)).1 hj (Finset.mem_filter.mp (c k)).2
    (t:=slope (idx k) j+1) (by linarith)
   have h1:=aI hj (slope (idx k) j+1)
   have o:1+(ae P (idx k) (slope (idx k) j)).card≤
     (ae P j (slope (idx k) j)).card:=by omega
   change (1:ℝ)+((ae P (idx k) (slope (idx k) j)).card:ℝ)≤
    ((ae P j (slope (idx k) j)).card:ℝ)
   exact_mod_cast o
  ·let kp:Fin m:=⟨k.val- 1,by omega⟩
   have V:k.castSucc=kp.succ:=by ext; simp [kp]; omega
   rw [V]
   have dt:e kp< e k:=e.strictMono (by show kp.val< k.val; simp [kp]; omega)
   have dj:slope (idx k) j< slope (idx kp) j:=by
    rw [w k,w kp]; linarith
   have o:=bJ hdx hnt
    (Finset.mem_filter.mp (c k)).1 hj (Finset.mem_filter.mp (c k)).2
    dj
   change ((ae P j (slope (idx kp) j)).card:ℝ)+
     ((ae P (idx k) (slope (idx k) j)).card:ℝ)≤
    ((ae P j (slope (idx k) j)).card:ℝ)
   exact_mod_cast o
 have dr:=db N Δ h ds dp
 have dm: ∀ k:Fin m,
   (2:ℝ)^(-(ah P j (slope (idx k) j)- ah P (idx k) (slope (idx k) j)))=
   Δ k/N k.succ:=by
  intro k
  have y:0<Δ k:=Nat.cast_pos.mpr (aI (Finset.mem_filter.mp (c k)).1 _)
  have C:0< N k.succ:=h k.succ
  unfold ah
  have W: -(logb 2 (N k.succ)- logb 2 (Δ k))=logb 2 (Δ k/N k.succ):=by
   rw [logb_div y.ne' C.ne']; ring
  have E:((ae P j (slope (idx k) j)).card:ℝ)=N k.succ:=rfl
  have D:((ae P (idx k) (slope (idx k) j)).card:ℝ)=Δ k:=rfl
  rw [E,D,W,rpow_logb (by norm_num) (by norm_num) (div_pos y C)]
 have dq: ∑ i∈ preds,(2:ℝ)^(-(ah P j (slope i j)- ah P i (slope i j)))=
   ∑ k:Fin m,Δ k/N k.succ:=by
  rw [← sum_congr rfl (fun k _↦dm k)]
  symm
  refine sum_bij (fun k _↦idx k) (fun k _↦c k) ?_ ?_ (fun _ _↦rfl)
  ·intro k1 _ k2 _ d
   exact e.injective (by rw [← g k1, ← g k2,d])
  ·intro i hi
   have X:ac i j∈ Set.range e:=by
    rw [range_orderEmbOfFin]; exact mem_image_of_mem _ hi
   obtain ⟨k,hk⟩:=X
   refine ⟨k,Finset.mem_univ k, ?_⟩
   by_contra q
   exact x (idx k) (c k) i hi q (by
   have:=(g k).trans hk; unfold ac at this; linarith)
 rw [dq]
 have di:log (N (Fin.last m))- log (N 0)≤
   logb 2 (af P:ℝ)*log 2:=by
  have G:N 0=1:=rfl
  have dh:0< log 2:=log_pos (by norm_num)
  have U:N (Fin.last m)≤(af P:ℝ):=by
   have du:0< m:=Nat.pos_of_ne_zero he
   let kl:Fin m:=⟨m- 1,by omega⟩
   have dg:(Fin.last m:Fin (m+1))=kl.succ:=by ext; simp [kl]; omega
   rw [dg]
   change ((ae P j (slope (idx kl) j)).card:ℝ)≤(af P:ℝ)
   exact_mod_cast bj P j (slope (idx kl) j)
  rw [G,log_one,sub_zero,logb,div_mul_cancel₀ _ dh.ne']
  exact log_le_log (h (Fin.last m)) U
 exact dr.trans di
lemma da {P:Finset ℝ²} (hdx:ak P) (hnt:NonTrilinear (P:Set ℝ²))
  {j:ℝ²} (hj:j∈ P):
  ∑ i∈ P.filter (fun i↦i 0< j 0),
   (2:ℝ)^(-(ai P j (slope i j)- ai P i (slope i j)))≤
   logb 2 (ag P:ℝ)*log 2:=by
 classical
 let Pf:=P.image aa
 have c: ∀ p:ℝ²,aa (aa p)=p:=fun p↦by apply aw<;> simp [aa]
 have g: ∀ p q:ℝ²,slope (aa p) (aa q)= -slope p q:=by
  intro p q; unfold slope aa
  simp only [LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,aH,aQ]; ring
 have o:af Pf=ag P:=by
  unfold af ag
  refine card_bij (fun S _↦S.image aa) ?_ ?_ ?_
  ·intro S hS
   simp only [Finset.mem_filter,Finset.mem_powerset] at hS ⊢
   refine ⟨fun u hu↦by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp (hS.1 hw); rwa [c z],
    hS.2.1.image aa,aR hS.2.2⟩
  ·intro S1 _ S2 _ d; exact image_injective aa.injective d
  ·intro T hT
   simp only [Finset.mem_filter,Finset.mem_powerset] at hT
   refine ⟨T.image aa, ?_, ?_⟩
   ·simp only [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨image_subset_image hT.1,hT.2.1.image aa,aP hT.2.2⟩
   ·ext z; constructor
    ·intro hz; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; rwa [c w]
    ·intro hz; exact Finset.mem_image.mpr ⟨aa z,mem_image_of_mem aa hz,c z⟩
 have k: ∀ v t,(an P v t).card=(ae Pf (aa v) (-t)).card:=by
  intro v t
  refine card_bij (fun S _↦S.image aa) ?_ ?_ ?_
  ·intro S hS
   simp only [an,ae,Finset.mem_filter,Finset.mem_powerset] at hS ⊢
   refine ⟨image_subset_image hS.1,aP hS.2.1,
    mem_image_of_mem aa hS.2.2.1,
    fun w hw↦by obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw; exact hS.2.2.2.1 u hu,
    fun w hw e↦by
     obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw
     rw [g]; linarith [hS.2.2.2.2 u hu (fun eq↦e (by rw [eq]))]⟩
  ·intro S1 _ S2 _ d; exact image_injective aa.injective d
  ·intro T hT
   simp only [ae,Finset.mem_filter,Finset.mem_powerset] at hT
   refine ⟨T.image aa, ?_, ?_⟩
   ·simp only [an,Finset.mem_filter,Finset.mem_powerset]
    refine ⟨fun u hu↦by
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
     obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (hT.1 hw); rwa [c x],
     aR hT.2.1,
     by have hv:=mem_image_of_mem aa hT.2.2.1
        change aa (aa v)∈ T.image aa at hv; rwa [c v] at hv,
     fun u hu↦by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; exact hT.2.2.2.1 w hw,
     fun u hu e↦by
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
      have D:w≠aa v:=fun eq↦e (by rw [eq,c v])
      have Q:=hT.2.2.2.2 w hw D
      have:slope (aa w) v= -slope w (aa v):=by
       have:=g w (aa v); rwa [c v] at this
      linarith⟩
   ·ext z; constructor
    ·intro hz; obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
     obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu; rwa [c w]
    ·intro hz; exact Finset.mem_image.mpr ⟨aa z,mem_image_of_mem aa hz,c z⟩
 have C:ak Pf:=by
  intro a ha b hb m
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hb
  rw [hdx p hp q hq m]
 have E:NonTrilinear ((Pf:Finset ℝ²):Set ℝ²):=by
  intro x hx y hy z hz I N J hc
  obtain ⟨x',G,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨y',K,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨z',O,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
  exact hnt G K O (fun e1↦I (by rw [e1])) (fun e2↦N (by rw [e2]))
   (fun e3↦J (by rw [e3]))
   (aD (by have:=aO hc; rw [aV] at this; linarith))
 have l:=b0 C E (mem_image_of_mem aa hj)
 rw [o] at l
 convert l using 1
 refine sum_bij (fun i _↦aa i)
  (fun i hi↦by
   simp only [Finset.mem_filter] at hi ⊢
   exact ⟨mem_image_of_mem aa hi.1,hi.2⟩)
  (fun _ _ _ _ h↦aa.injective h)
  (fun w hw↦by
   simp only [Finset.mem_filter] at hw
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hw.1
   exact ⟨i,Finset.mem_filter.mpr ⟨hi,hw.2⟩,rfl⟩)
  (fun i _↦by
   congr 1; unfold ai ah
   rw [g i j,k j (slope i j),k i (slope i j)])
lemma b1 {P:Finset ℝ²} (hdx:ak P) (hnt:NonTrilinear (P:Set ℝ²))
  {j:ℝ²} (hj:j∈ P):
  ∑ i∈ P.filter (fun i↦i 0< j 0),(2:ℝ)^(-dCost P i j)≤
   (logb 2 (af P:ℝ)+logb 2 (ag P:ℝ))*log 2:=by
 have h1:=b0 hdx hnt hj
 have h2:=da hdx hnt hj
 have c: ∀ i∈ P.filter (fun i↦i 0< j 0),
   (2:ℝ)^(-dCost P i j)≤
    (2:ℝ)^(-(ah P j (slope i j)- ah P i (slope i j)))+
    (2:ℝ)^(-(ai P j (slope i j)- ai P i (slope i j))):=by
  intro i _
  unfold dCost
  rcases min_cases (ah P j (slope i j)- ah P i (slope i j))
    (ai P j (slope i j)- ai P i (slope i j)) with ⟨a,_⟩|⟨a,_⟩
  ·rw [a]; linarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2)
    (-(ai P j (slope i j)- ai P i (slope i j)))]
  ·rw [a]; linarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2)
    (-(ah P j (slope i j)- ah P i (slope i j)))]
 calc ∑ i∈ P.filter (fun i↦i 0< j 0),(2:ℝ)^(-dCost P i j)
     ≤ ∑ i∈ P.filter (fun i↦i 0< j 0),
         ((2:ℝ)^(-(ah P j (slope i j)- ah P i (slope i j)))+
          (2:ℝ)^(-(ai P j (slope i j)- ai P i (slope i j)))):=
       sum_le_sum c
   _=_+_:=sum_add_distrib
   _≤_:=by linarith
def ap {α:Type*} (s:Finset α) (p:ℝ) (S:Finset α):ℝ:=
 p^S.card*(1- p)^(s.card- S.card)
lemma bq {α:Type*} (s:Finset α) {p:ℝ} (a:0≤ p) (c:p≤1)
  (S:Finset α):0≤ ap s p S:=
 mul_nonneg (pow_nonneg a _) (pow_nonneg (by linarith) _)
lemma bu {α:Type*} [DecidableEq α] (s:Finset α) (p:ℝ):
  ∑ S∈ s.powerset,ap s p S=1:=by
 induction s using Finset.induction_on with
 |empty=> simp [ap]
 |insert a s ha ih=>
   rw [powerset_insert,sum_union]
   ·have h1: ∑ S∈ s.powerset,ap (insert a s) p S=(1- p)* ∑ S∈ s.powerset,ap s p S:=by
     rw [mul_sum]
     refine sum_congr rfl fun S hS↦ ?_
     have k:S.card≤ s.card:=card_le_card (Finset.mem_powerset.mp hS)
     unfold ap
     rw [card_insert_of_notMem ha,show s.card+1- S.card=(s.card- S.card)+1 by omega,pow_succ]
     ring
    have h2: ∑ S∈ s.powerset.image (insert a),ap (insert a s) p S=
      p* ∑ S∈ s.powerset,ap s p S:=by
     rw [sum_image (fun S1 h1 S2 h2 c↦by
      have g:a ∉ S1:=fun hm↦ha (Finset.mem_powerset.mp h1 hm)
      have h:a ∉ S2:=fun hm↦ha (Finset.mem_powerset.mp h2 hm)
      simpa [g,h] using congrArg (fun T:Finset α↦T.erase a) c)]
     rw [mul_sum]
     refine sum_congr rfl fun S hS↦ ?_
     have i:a ∉ S:=fun hm↦ha (Finset.mem_powerset.mp hS hm)
     unfold ap
     rw [card_insert_of_notMem ha,card_insert_of_notMem i,
      show s.card+1- (S.card+1)=s.card- S.card by omega,pow_succ]
     ring
    rw [h1,h2,ih]; ring
   ·rw [disjoint_left]
    intro T d e
    obtain ⟨S,_,rfl⟩:=Finset.mem_image.mp e
    exact ha (Finset.mem_powerset.mp d (mem_insert_self a S))
lemma bZ {α:Type*} [DecidableEq α] (s:Finset α) (p:ℝ)
  {j:α} (hj:j∈ s):
  ∑ S∈ s.powerset,(if j∈ S then ap s p S else 0)=p:=by
 have i:s=insert j (s.erase j):=(insert_erase hj).symm
 rw [i,powerset_insert,sum_union]
 ·have h0: ∑ S∈(s.erase j).powerset,(if j∈ S then ap (insert j (s.erase j)) p S else 0)=0:=
   sum_eq_zero fun S hS↦by
    rw [if_neg (fun hm↦notMem_erase j s (Finset.mem_powerset.mp hS hm))]
  have h1: ∑ S∈(s.erase j).powerset.image (insert j),
    (if j∈ S then ap (insert j (s.erase j)) p S else 0)=
    p* ∑ S∈(s.erase j).powerset,ap (s.erase j) p S:=by
   rw [sum_image (fun S1 h1 S2 h2 a↦by
    have e:j ∉ S1:=fun hm↦notMem_erase j s (Finset.mem_powerset.mp h1 hm)
    have g:j ∉ S2:=fun hm↦notMem_erase j s (Finset.mem_powerset.mp h2 hm)
    simpa [e,g] using congrArg (fun T:Finset α↦T.erase j) a)]
   rw [mul_sum]
   refine sum_congr rfl fun S hS↦ ?_
   have h:j ∉ S:=fun hm↦notMem_erase j s (Finset.mem_powerset.mp hS hm)
   rw [if_pos (mem_insert_self j S)]
   unfold ap
   rw [card_insert_of_notMem (notMem_erase j s),card_insert_of_notMem h,
    show (s.erase j).card+1- (S.card+1)=(s.erase j).card- S.card by omega,pow_succ]
   ring
  rw [h0,zero_add,h1,bu]; ring
 ·rw [disjoint_left]
  intro T c d
  obtain ⟨S,_,rfl⟩:=Finset.mem_image.mp d
  exact notMem_erase j s (Finset.mem_powerset.mp c (mem_insert_self j S))
lemma c9 {α:Type*} [DecidableEq α] (s:Finset α) (p:ℝ)
  {i j:α} (hi:i∈ s) (hj:j∈ s) (c:i≠j):
  ∑ S∈ s.powerset,(if i∈ S∧j∈ S then ap s p S else 0)=p^2:=by
 have q:s=insert j (s.erase j):=(insert_erase hj).symm
 have l:i∈ s.erase j:=Finset.mem_erase.mpr ⟨c,hi⟩
 rw [q,powerset_insert,sum_union]
 ·have h0: ∑ S∈(s.erase j).powerset,
    (if i∈ S∧j∈ S then ap (insert j (s.erase j)) p S else 0)=0:=
   sum_eq_zero fun S hS↦by
    rw [if_neg (fun hm↦notMem_erase j s (Finset.mem_powerset.mp hS hm.2))]
  have h1: ∑ S∈(s.erase j).powerset.image (insert j),
    (if i∈ S∧j∈ S then ap (insert j (s.erase j)) p S else 0)=
    p* ∑ S∈(s.erase j).powerset,(if i∈ S then ap (s.erase j) p S else 0):=by
   rw [sum_image (fun S1 h1 S2 h2 d↦by
    have h:j ∉ S1:=fun hm↦notMem_erase j s (Finset.mem_powerset.mp h1 hm)
    have k:j ∉ S2:=fun hm↦notMem_erase j s (Finset.mem_powerset.mp h2 hm)
    simpa [h,k] using congrArg (fun T:Finset α↦T.erase j) d)]
   rw [mul_sum]
   refine sum_congr rfl fun S hS↦ ?_
   have m:j ∉ S:=fun hm↦notMem_erase j s (Finset.mem_powerset.mp hS hm)
   by_cases a:i∈ S
   ·rw [if_pos ⟨mem_insert_of_mem a,mem_insert_self j S⟩,if_pos a]
    unfold ap
    rw [card_insert_of_notMem (notMem_erase j s),card_insert_of_notMem m,
     show (s.erase j).card+1- (S.card+1)=(s.erase j).card- S.card by omega,pow_succ]
    ring
   ·have o: ¬ (i∈ insert j S∧j∈ insert j S):=fun hm↦
     (Finset.mem_insert.mp hm.1).elim c a
    rw [if_neg o,if_neg a,mul_zero]
  rw [h0,zero_add,h1,bZ (s.erase j) p l]; ring
 ·rw [disjoint_left]
  intro T e g
  obtain ⟨S,_,rfl⟩:=Finset.mem_image.mp g
  exact notMem_erase j s (Finset.mem_powerset.mp e (mem_insert_self j S))
lemma ct {α:Type*} [DecidableEq α]
  (s:Finset α) (w:α→α→ℝ) (y: ∀ i j,0≤ w i j)
  {p θ K:ℝ} (l:0≤ p) (m:p≤1) (hθ:0<θ) (hK:0< K)
  (N:p=θ/(100*K))
  (T: ∀ j∈ s, ∑ i∈ s.erase j,w i j≤ K):
  ∃ S₀:Finset α,S₀⊆ s∧
   0.99*(s.card:ℝ)*p≤(S₀.card:ℝ)∧
   ∀ j∈ S₀, ∑ i∈ S₀.erase j,w i j<θ:=by
 let surv (S:Finset α):Finset α:=
  S.filter fun j↦ ∑ i∈ S.erase j,w i j<θ
 have C: ∀ j∈ s,
   ∑ S∈ s.powerset,(if j∈ S∧θ≤ ∑ i∈ S.erase j,w i j then ap s p S else 0)≤
    p/100:=by
  intro j hj
  have Q: ∀ S∈ s.powerset,
    (if j∈ S∧θ≤ ∑ i∈ S.erase j,w i j then ap s p S else 0)≤
     (1/θ)* ∑ i∈ s.erase j,
      (if i∈ S∧j∈ S then ap s p S*w i j else 0):=by
   intro S hS
   have D:=bq s l m S
   by_cases e:j∈ S∧θ≤ ∑ i∈ S.erase j,w i j
   ·rw [if_pos e]
    have d:S.erase j⊆ s.erase j:=erase_subset_erase j (Finset.mem_powerset.mp hS)
    have R: ∑ i∈ s.erase j,(if i∈ S∧j∈ S then ap s p S*w i j else 0)=
      ap s p S* ∑ i∈ S.erase j,w i j:=by
     rw [mul_sum]
     calc ∑ i∈ s.erase j,(if i∈ S∧j∈ S then ap s p S*w i j else 0)
         = ∑ i∈ s.erase j,(if i∈ S.erase j then ap s p S*w i j else 0):=
           sum_congr rfl fun i hi↦by
             have J:i≠j:=(Finset.mem_erase.mp hi).1
             by_cases g:i∈ S
             · rw [if_pos ⟨g,e.1⟩,if_pos (Finset.mem_erase.mpr ⟨J,g⟩)]
             · rw [if_neg (fun h↦g h.1),if_neg (fun h↦g (Finset.mem_erase.mp h).2)]
       _= ∑ i∈ S.erase j,ap s p S*w i j:=by
           rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr d]
    rw [R]
    have:1≤(1/θ)* ∑ i∈ S.erase j,w i j:=by
     rw [one_div_mul_eq_div]; exact (one_le_div hθ).mpr e.2
    nlinarith
   ·rw [if_neg e]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _↦by
     split_ifs
     ·exact mul_nonneg D (y i j)
     ·exact le_rfl)
  calc ∑ S∈ s.powerset,(if j∈ S∧θ≤ ∑ i∈ S.erase j,w i j then ap s p S else 0)
      ≤ ∑ S∈ s.powerset,(1/θ)* ∑ i∈ s.erase j,
          (if i∈ S∧j∈ S then ap s p S*w i j else 0):=sum_le_sum Q
    _=(1/θ)* ∑ i∈ s.erase j,w i j*
          ∑ S∈ s.powerset,(if i∈ S∧j∈ S then ap s p S else 0):=by
        rw [← mul_sum,sum_comm]
        congr 1; refine sum_congr rfl fun i _↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun S _↦by split_ifs<;> ring
    _=(1/θ)* ∑ i∈ s.erase j,w i j*p^2:=by
        congr 1; refine sum_congr rfl fun i hi↦ ?_
        rw [c9 s p (Finset.mem_erase.mp hi).2 hj (Finset.mem_erase.mp hi).1]
    _=(p^2/θ)* ∑ i∈ s.erase j,w i j:=by
        rw [← sum_mul]; ring
    _≤(p^2/θ)*K:=mul_le_mul_of_nonneg_left (T j hj) (by positivity)
    _=p/100:=by
        rw [N]; field_simp [hθ.ne',hK.ne']
 have V:0.99*(s.card:ℝ)*p≤
   ∑ S∈ s.powerset,ap s p S*((surv S).card:ℝ):=by
  have E: ∀ S∈ s.powerset,((surv S).card:ℝ)=
    ∑ j∈ s,((if j∈ S then (1:ℝ) else 0)-
     (if j∈ S∧θ≤ ∑ i∈ S.erase j,w i j then (1:ℝ) else 0)):=by
   intro S hS
   have d:S⊆ s:=Finset.mem_powerset.mp hS
   have U: ∑ j∈ s,((if j∈ S then (1:ℝ) else 0)-
     (if j∈ S∧θ≤ ∑ i∈ S.erase j,w i j then (1:ℝ) else 0))=
     ∑ j∈ s,(if j∈ surv S then (1:ℝ) else 0):=
    sum_congr rfl fun j _↦by
     by_cases a:j∈ S
     ·by_cases c: ∑ i∈ S.erase j,w i j<θ
      ·rw [if_pos a,if_neg (fun h↦not_le.mpr c h.2)]
       have:j∈ surv S:=Finset.mem_filter.mpr ⟨a,c⟩
       rw [if_pos this]; ring
      ·rw [if_pos a,if_pos ⟨a,not_lt.mp c⟩]
       have:j ∉ surv S:=fun h↦c (Finset.mem_filter.mp h).2
       rw [if_neg this]; ring
     ·simp [surv,a]
   rw [U, ← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr ((filter_subset _ S).trans d)]
   simp; rfl
  calc ∑ S∈ s.powerset,ap s p S*((surv S).card:ℝ)
      = ∑ S∈ s.powerset, ∑ j∈ s,
          ((if j∈ S then ap s p S else 0)-
           (if j∈ S∧θ≤ ∑ i∈ S.erase j,w i j then ap s p S else 0)):=by
        refine sum_congr rfl fun S hS↦ ?_
        rw [E S hS,mul_sum]
        refine sum_congr rfl fun j _↦by split_ifs<;> ring
    _= ∑ j∈ s,((∑ S∈ s.powerset,if j∈ S then ap s p S else 0)-
          (∑ S∈ s.powerset,if j∈ S∧θ≤ ∑ i∈ S.erase j,w i j then ap s p S else 0)):=by
        rw [sum_comm]
        exact sum_congr rfl fun j _↦sum_sub_distrib _ _
    _≥ ∑ j∈ s,(p- p/100):=by
        refine sum_le_sum fun j hj↦ ?_
        rw [bZ s p hj]; linarith [C j hj]
    _=0.99*(s.card:ℝ)*p:=by rw [sum_const,nsmul_eq_mul]; ring
 by_contra x; push Not at x
 have k: ∀ S∈ s.powerset,((surv S).card:ℝ)<0.99*(s.card:ℝ)*p:=by
  intro S hS
  by_contra q; push Not at q
  have d:surv S⊆ s:=(filter_subset _ S).trans (Finset.mem_powerset.mp hS)
  obtain ⟨j,hj,W⟩:=x (surv S) d q
  have c:=(Finset.mem_filter.mp hj).2
  have X: ∑ i∈(surv S).erase j,w i j≤ ∑ i∈ S.erase j,w i j:=
   sum_le_sum_of_subset_of_nonneg
    (erase_subset_erase j (filter_subset _ S))
    (fun i _ _↦y i j)
  linarith
 have dh: ∑ S∈ s.powerset,ap s p S*((surv S).card:ℝ)≤
   ∑ S∈ s.powerset,ap s p S*(0.99*(s.card:ℝ)*p):=
  sum_le_sum fun S hS↦
   mul_le_mul_of_nonneg_left (k S hS).le (bq s l m S)
 have dg: ∑ S∈ s.powerset,ap s p S*((surv S).card:ℝ)<
   0.99*(s.card:ℝ)*p:=by
  by_cases O:p=0
  ·subst O
   have h0:=k ∅ (by simp)
   simp only [surv,filter_empty,card_empty,Nat.cast_zero,mul_zero] at h0
   exact absurd h0 (lt_irrefl 0)
  ·have Y:0< ∑ S∈ s.powerset,ap s p S:=by rw [bu]; norm_num
   have G: ∃ S∈ s.powerset,0< ap s p S:=by
    by_contra h; push Not at h
    have:=sum_nonpos h; linarith
   obtain ⟨S1,o,P⟩:=G
   have I:=mul_lt_mul_of_pos_left (k S1 o) P
   have v:=sum_lt_sum (fun S hS↦
    mul_le_mul_of_nonneg_left (k S hS).le (bq s l m S)) ⟨S1,o,I⟩
   rw [← sum_mul,bu,one_mul] at v
   exact v
 linarith
lemma cn {A B:Finset ℝ²} (s:ℝ² →ℝ)
  (hdx: ∀ i∈ A, ∀ j∈ B,i 0≠j 0)
  (d: ∀ i∈ A, ∀ j∈ B,
   aj j (s i)< aj i (s i)∧aj j (s j)< aj i (s j)):
  ∃ t:ℝ, ∀ i∈ A, ∀ j∈ B,aj j t< aj i t:=by
 by_cases O:A= ∅
 ·subst O; exact ⟨0,fun i hi↦by simp at hi⟩
 by_cases P:B= ∅
 ·subst P; exact ⟨0,fun _ _ j hj↦by simp at hj⟩
 let lowers:=(A×ˢ B).filter (fun p↦p.2 0< p.1 0)|>.image (fun p↦ac p.2 p.1)
 let uppers:=(A×ˢ B).filter (fun p↦p.1 0< p.2 0)|>.image (fun p↦ac p.1 p.2)
 have X: ∀ lo∈ lowers, ∀ hi∈ uppers,lo< hi:=by
  intro lo c hi a
  obtain ⟨⟨i,j⟩,T,rfl⟩:=Finset.mem_image.mp c
  obtain ⟨⟨k,l⟩,V,rfl⟩:=Finset.mem_image.mp a
  obtain ⟨S,K⟩:=Finset.mem_filter.mp T
  obtain ⟨U,C⟩:=Finset.mem_filter.mp V
  obtain ⟨e,g⟩:=Finset.mem_product.mp S
  obtain ⟨w,x⟩:=Finset.mem_product.mp U
  by_contra v; push Not at v
  set t:=ac j i
  have dm:aj i t=aj j t:=by
   have E:i 0- j 0≠0:=by linarith
   simp only [t,aj,ac,slope]; field_simp [E]; ring
  have dq:aj k t≤ aj l t:=by
   rcases eq_or_lt_of_le v with Q|m
   ·have E:l 0- k 0≠0:=by linarith
    have R:t= -(l 1- k 1)/(l 0- k 0):=by
     rw [← Q]; simp only [ac,slope,neg_div]
    exact le_of_eq (by rw [R]; unfold aj; field_simp [E]; ring)
   ·exact ((aK C t).mpr m).le
  have Y:t< s i:=(aK K (s i)).mp (d i e j g).1
  have dg:t< s j:=(aK K (s j)).mp (d i e j g).2
  have dh:s k< t:=
   lt_of_lt_of_le ((ax C (s k)).mp (d k w l x).1) v
  have di:s l< t:=
   lt_of_lt_of_le ((ax C (s l)).mp (d k w l x).2) v
  have G: ∀ (p q:ℝ²) (t₁ t₂:ℝ),t₁< t→ t< t₂→
    aj q t₁< aj p t₁→ aj q t₂< aj p t₂→
    aj q t< aj p t:=by
   intro p q t₁ t₂ h1 h2 ds dt
   let α:=(t₂- t)/(t₂- t₁)
   have du:0≤α:=div_nonneg (by linarith) (by linarith)
   have dv:0≤1- α:=by
    have:α≤1:=(div_le_one (by linarith)).mpr (by linarith)
    linarith
   have dj:t=α*t₁+(1- α)*t₂:=by
    simp only [α]; field_simp [show t₂- t₁≠0 by linarith]; ring
   have dr:aj p t- aj q t=
     α*(aj p t₁- aj q t₁)+(1- α)*(aj p t₂- aj q t₂):=by
    unfold aj; rw [dj]; ring
   nlinarith
  have dn:aj l t< aj i t:=
   G i l (s l) (s i) di Y (d i e l x).2 (d i e l x).1
  have dp:aj j t< aj k t:=
   G k j (s k) (s j) dh dg (d k w j g).1 (d k w j g).2
  linarith
 obtain ⟨t,dl,dk⟩: ∃ t:ℝ,(∀ lo∈ lowers,lo< t)∧(∀ hi∈ uppers,t< hi):=by
  by_cases D:lowers.Nonempty
  ·obtain ⟨lmax,W,N⟩:=exists_max_image lowers id D
   by_cases o:uppers.Nonempty
   ·obtain ⟨h,J,y⟩:=exists_min_image uppers id o
    have m:=X lmax W h J
    exact ⟨(lmax+h)/2,
     fun lo c↦by
      have:=N lo c; change lo≤ lmax at this; linarith,
     fun hi a↦by
      have:=y hi a; change h≤ hi at this; linarith⟩
   ·exact ⟨lmax+1,
     fun lo c↦by
      have:=N lo c; change lo≤ lmax at this; linarith,
     fun hi a↦absurd ⟨hi,a⟩ o⟩
  ·by_cases o:uppers.Nonempty
   ·obtain ⟨h,J,y⟩:=exists_min_image uppers id o
    exact ⟨h- 1,fun lo c↦absurd ⟨lo,c⟩ D,
     fun hi a↦by
      have:=y hi a; change h≤ hi at this; linarith⟩
   ·exact ⟨0,fun lo c↦absurd ⟨lo,c⟩ D,fun hi a↦absurd ⟨hi,a⟩ o⟩
 refine ⟨t,fun i e j g↦ ?_⟩
 rcases lt_or_gt_of_ne (hdx i e j g) with m|I
 ·apply (ax m t).mpr
  exact dk (ac i j) (Finset.mem_image.mpr ⟨(i,j),
   Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨e,g⟩,m⟩,rfl⟩)
 ·apply (aK I t).mpr
  exact dl (ac j i) (Finset.mem_image.mpr ⟨(i,j),
   Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨e,g⟩,I⟩,rfl⟩)
lemma df (S:Finset ℝ²) (k:ℕ)
  (a b c:Fin k→ℝ)
  (d: ∀ i:Fin k, ∀ z∈ S,a i*z 0+b i*z 1+c i≠0):
  (S.image (fun z (i:Fin k)↦decide (0< a i*z 0+b i*z 1+c i))).card≤
   1+k*(k+1)/2:=
 cW S k a b c d
end Erdos838
end
section
open Real Finset
open scoped BigOperators EuclideanGeometry
open EuclideanGeometry Erdos838
namespace J.RefProcess
structure RestrictionData (ι:Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] where
 pos:ι→ℝ²
 hpos_inj:Function.Injective pos
 hdx: ∀ i j,i≠j→(pos i) 0≠(pos j) 0
 hnt:NonTrilinear (Set.range pos)
 L:ℝ
 hL_pos:0< L
 γ:ℝ
 hγ_pos:0<γ
 hγ_le:γ≤1
 n_lo:(2:ℝ)^(γ*L)≤(Fintype.card ι:ℝ)
 n_hi:(Fintype.card ι:ℝ)≤(2:ℝ)^L
 δ:ℝ
 hδ_pos:0<δ
 b₀:ℝ
 hb₀_pos:0< b₀
 Q₀:ℝ
 hQ₀_pos:0< Q₀
 H:ℕ
 hH:2≤ H
 q:ℕ
 hq_pos:0< q
 hq_le:(q:ℝ)≤ Q₀*L
 ord:Fin (q+1)→ι ≃ Fin (Fintype.card ι)
 hord_start: ∀ i j,ord 0 i< ord 0 j↔(pos i) 0<(pos j) 0
 hord_end: ∀ i j,ord (Fin.last q) i< ord (Fin.last q) j↔(pos j) 0<(pos i) 0
 band:ι→ι→ Fin q
 hband_symm: ∀ i j,band i j=band j i
 hband_spec: ∀ i j,i≠j→
  ∀ r:Fin (q+1),
   (pos i) 0<(pos j) 0→
   (ord r i< ord r j↔(r:ℕ)≤(band i j:ℕ))
 hband_height: ∀ (r:Fin q) (C:Finset ι),
  (∀ i∈ C, ∀ j∈ C,i≠j→ band i j=r)→ C.card≤ H
 dCost:ι→ι→ℝ
 hdCost_symm: ∀ i j,dCost i j=dCost j i
 hdCost_ge: ∀ i j,i≠j→δ*L≤ dCost i j
 hdCost_count: ∀ j h,
  ((Finset.univ.filter (fun i:ι↦(pos i) 0<(pos j) 0∧dCost i j< h)).card:ℝ)≤
   Q₀*(1+L)^Q₀*(2:ℝ)^h
 aBud:Fin q→ℝ
 cBud:Fin q→ℝ
 ha_nn: ∀ r,0≤ aBud r
 hc_nn: ∀ r,0≤ cBud r
 hbud_le: ∀ r,aBud r+cBud r≤ b₀*L
 hcap_bud: ∀ (r:Fin q) (S:Finset ι),
  ao (S.image pos)→
  ∑ p∈(S×ˢ S).filter (fun p↦(pos p.1) 0<(pos p.2) 0∧band p.1 p.2=r∧
   ∀ w∈ S, ¬ ((pos p.1) 0<(pos w) 0∧(pos w) 0<(pos p.2) 0)),
   dCost p.1 p.2≤ aBud r
 hcup_bud: ∀ (r:Fin q) (S:Finset ι),
  aq (S.image pos)→
  ∑ p∈(S×ˢ S).filter (fun p↦(pos p.1) 0<(pos p.2) 0∧band p.1 p.2=r∧
   ∀ w∈ S, ¬ ((pos p.1) 0<(pos w) 0∧(pos w) 0<(pos p.2) 0)),
   dCost p.1 p.2≤ cBud r
 hsep: ∀ (r:Fin (q+1)) (A B:Finset ι),
  (∀ i∈ A, ∀ j∈ B,ord r i< ord r j)→
  ∃ a b c:ℝ,(∀ i∈ A,0< a*(pos i) 0+b*(pos i) 1+c)∧
         (∀ j∈ B,a*(pos j) 0+b*(pos j) 1+c<0)
def RestrictionData.totalBudget {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (RD:RestrictionData ι):ℝ:=
 ∑ r:Fin RD.q,(RD.aBud r+RD.cBud r)
lemma RestrictionData.totalBudget_le {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (RD:RestrictionData ι):RD.totalBudget≤ RD.Q₀*RD.b₀*RD.L^2:=by
 unfold totalBudget
 calc ∑ r:Fin RD.q,(RD.aBud r+RD.cBud r)
     ≤ ∑ _r:Fin RD.q,RD.b₀*RD.L:=sum_le_sum fun r _↦RD.hbud_le r
   _=(RD.q:ℝ)*(RD.b₀*RD.L):=by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   _≤(RD.Q₀*RD.L)*(RD.b₀*RD.L):=mul_le_mul_of_nonneg_right RD.hq_le (mul_nonneg RD.hb₀_pos.le RD.hL_pos.le)
   _=RD.Q₀*RD.b₀*RD.L^2:=by ring
end J.RefProcess
end
section
open Real Finset
open scoped BigOperators EuclideanGeometry
open EuclideanGeometry J.RefProcess
namespace Erdos838
lemma ce {S:Finset ℝ²}
  (hdx:ak S) (hnt:NonTrilinear (S:Set ℝ²))
  (s:ℝ² →ℝ)
  (T: ∀ a∈ S, ∀ b∈ S,a≠b→ aj a (s a)≠aj b (s a))
  (Q: ∀ a∈ S, ∀ b∈ S,a≠b→
   (aj b (s a)< aj a (s a)↔aj b (s b)< aj a (s b)))
  {a b c:ℝ²} (ha:a∈ S) (hb:b∈ S) (hc:c∈ S)
  (O:a≠b) (P:b≠c) (N:a≠c)
  (h1:aj b (s a)< aj a (s a))
  (h2:aj c (s b)< aj b (s b)):
  aj c (s a)< aj a (s a):=by
 by_contra R; push Not at R
 have C:aj a (s a)< aj c (s a):=
  lt_of_le_of_ne R (T a ha c hc N)
 have D:aj b (s b)< aj a (s b):=(Q a ha b hb O).mp h1
 have E:aj c (s c)< aj b (s c):=(Q b hb c hc P).mp h2
 have G:aj a (s c)< aj c (s c):=(Q c hc a ha N.symm).mpr C
 have K:ad a b c≠0:=fun e↦
  hnt ha hb hc O P N (aD e)
 have V:a 0≠b 0:=fun e↦O (hdx a ha b hb e)
 have W:b 0≠c 0:=fun e↦P (hdx b hb c hc e)
 have X:a 0≠c 0:=fun e↦N (hdx a ha c hc e)
 have I: ∀ (x y z:ℝ²),x 0< y 0→ y 0< z 0→ ad x y z≠0→
   ¬ ((s x< ac x y∧s y< ac x y∧
     s y< ac y z∧s z< ac y z∧
     ac x z< s x∧ac x z< s z)∨
     (ac x y< s x∧ac x y< s y∧
     ac y z< s y∧ac y z< s z∧
     s x< ac x z∧s z< ac x z)):=by
  intro x y z Y dg ho U
  rcases cs Y dg ho with ⟨h1,h2⟩|⟨h1,h2⟩<;>
  rcases U with ⟨a1,a2,a3,a4,a5,a6⟩|⟨a1,a2,a3,a4,a5,a6⟩<;> linarith
 have d: ∀ t,(a 0< b 0→(aj b t< aj a t↔t< ac a b))∧
          (b 0< a 0→(aj b t< aj a t↔ac b a< t)):=fun t↦
  ⟨fun h↦ax h t,fun h↦aK h t⟩
 have g: ∀ t,(b 0< c 0→(aj c t< aj b t↔t< ac b c))∧
          (c 0< b 0→(aj c t< aj b t↔ac c b< t)):=fun t↦
  ⟨fun h↦ax h t,fun h↦aK h t⟩
 have i: ∀ t,(c 0< a 0→(aj a t< aj c t↔t< ac c a))∧
          (a 0< c 0→(aj a t< aj c t↔ac a c< t)):=fun t↦
  ⟨fun h↦ax h t,fun h↦aK h t⟩
 rcases lt_or_gt_of_ne V with l|o<;>
 rcases lt_or_gt_of_ne W with q|w<;>
 rcases lt_or_gt_of_ne X with m|v
 ·
  exact I a b c l q K (Or.inl
   ⟨(d _).1 l|>.mp h1,(d _).1 l|>.mp D,
    (g _).1 q|>.mp h2,(g _).1 q|>.mp E,
    (i _).2 m|>.mp C,(i _).2 m|>.mp G⟩)
 ·linarith
 ·
  have k:ad a c b≠0:=by
   have:ad a c b= -ad a b c:=by unfold ad; ring
   intro e; exact K (by linarith)
  exact I a c b m w k (Or.inr
   ⟨(i _).2 m|>.mp C,(i _).2 m|>.mp G,
    (g _).2 w|>.mp E,(g _).2 w|>.mp h2,
    (d _).1 l|>.mp h1,(d _).1 l|>.mp D⟩)
 ·
  have k:ad c a b≠0:=by
   have:ad c a b=ad a b c:=by unfold ad; ring
   intro e; exact K (by linarith)
  exact I c a b v l k (Or.inl
   ⟨(i _).1 v|>.mp G,(i _).1 v|>.mp C,
    (d _).1 l|>.mp h1,(d _).1 l|>.mp D,
    (g _).2 w|>.mp E,(g _).2 w|>.mp h2⟩)
 ·
  have k:ad b a c≠0:=by
   have:ad b a c= -ad a b c:=by unfold ad; ring
   intro e; exact K (by linarith)
  exact I b a c o m k (Or.inr
   ⟨(d _).2 o|>.mp D,(d _).2 o|>.mp h1,
    (i _).2 m|>.mp C,(i _).2 m|>.mp G,
    (g _).1 q|>.mp h2,(g _).1 q|>.mp E⟩)
 ·
  have k:ad b c a≠0:=by
   have:ad b c a=ad a b c:=by unfold ad; ring
   intro e; exact K (by linarith)
  exact I b c a q v k (Or.inl
   ⟨(g _).1 q|>.mp h2,(g _).1 q|>.mp E,
    (i _).1 v|>.mp G,(i _).1 v|>.mp C,
    (d _).2 o|>.mp D,(d _).2 o|>.mp h1⟩)
 ·linarith
 ·
  have k:ad c b a≠0:=by
   have:ad c b a= -ad a b c:=by unfold ad; ring
   intro e; exact K (by linarith)
  exact I c b a w o k (Or.inr
   ⟨(g _).2 w|>.mp E,(g _).2 w|>.mp h2,
    (d _).2 o|>.mp D,(d _).2 o|>.mp h1,
    (i _).1 v|>.mp G,(i _).1 v|>.mp C⟩)
end Erdos838
end
section
open Real Finset
open scoped BigOperators EuclideanGeometry
open EuclideanGeometry J.RefProcess
namespace FilterRank
/- 对每个事件的坐标 (x,y) 取 min x (u-y)，再对所有事件和两个端点取最大值。这个函数单调且满足 Lipschitz 常数 1。 -/
lemma frame (E : Finset ℝ) (x y : ℝ → ℝ) {A B : ℝ} (a : 0 ≤ A) (b : 0 ≤ B)
    (xb : ∀ t, 0 ≤ x t ∧ x t ≤ A) (yb : ∀ t, 0 ≤ y t ∧ y t ≤ B)
    (xm : Monotone x) (ym : Monotone y)
    {q : ℕ} (hq : 1 ≤ q) (u : Fin (q+1) → ℝ) (z : u 0 = 0)
    (w : u (Fin.last q) = A+B) (m : Monotone u) :
    ∃ s X : Fin (q+1) → ℝ, (∀ t ∈ E, ∀ r, s r ≠ t) ∧
      (∀ t ∈ E, s 0 < t) ∧ (∀ t ∈ E, t < s (Fin.last q)) ∧ Monotone s ∧
      (∀ r, 0 ≤ X r ∧ X r ≤ A ∧ 0 ≤ u r - X r ∧ u r - X r ≤ B) ∧
      (X 0 = 0 ∧ X (Fin.last q) = A) ∧
      (∀ r j, r ≤ j → 0 ≤ X j - X r ∧ X j - X r ≤ u j - u r) ∧
      (∀ t ∈ E, ∀ r, (t < s r → x t ≤ X r+1 ∧ y t ≤ u r - X r+1) ∧
        (s r < t → X r-1 ≤ x t ∧ u r-X r-1 ≤ y t)) := by
  classical
  let F := insert ((0,0) : ℝ × ℝ) (insert (A,B) (E.image fun t ↦ (x t,y t)))
  have d : F.Nonempty := insert_nonempty _ _
  choose v h k using fun r ↦ exists_max_image F (fun p ↦ min p.1 (u r-p.2)) d
  let X r := min (v r).1 (u r-(v r).2)
  have l (r) : 0 ≤ u r := z.symm.le.trans (m (Fin.zero_le r))
  have j (r) : u r ≤ A+B := (m (Fin.le_last r)).trans w.le
  have g r : 0 ≤ (v r).1 ∧ (v r).1 ≤ A ∧ 0 ≤ (v r).2 ∧ (v r).2 ≤ B := by
    have e := h r
    simp only [F,mem_insert,mem_image] at e
    rcases e with d|d|⟨t,_,d⟩
    · simp [d,a,b]
    · simp [d,a,b]
    rw [← d]
    exact ⟨(xb t).1,(xb t).2,yb t⟩
  have K r : 0 ≤ X r ∧ X r ≤ A ∧ 0 ≤ u r-X r ∧ u r-X r ≤ B := by
    have c : min 0 (u r-0) ≤ X r := k r (0,0) (by simp [F])
    have e : min A (u r-B) ≤ X r := k r (A,B) (by simp [F])
    have C : X r ≤ (v r).1 := min_le_left _ _
    have D : X r ≤ u r-(v r).2 := min_le_right _ _
    rw [min_eq_left (by linarith [l r])] at c
    rw [min_eq_right (by linarith [j r])] at e
    exact ⟨c,C.trans (g r).2.1,by linarith [(g r).2.2.1],by linarith⟩
  let L (r : Fin (q+1)) (t : ℝ) := r = Fin.last q ∨ r ≠ 0 ∧ x t+y t ≤ u r
  obtain ⟨o,ho⟩ := (E.finite_toSet.bddBelow)
  obtain ⟨p,hp⟩ := (E.finite_toSet.bddAbove)
  let D r := insert (min o p-1) (E.filter (L r))
  let G r := insert (max o p+1) (E.filter fun t ↦ ¬L r t)
  choose lo H I using fun r ↦ exists_max_image (D r) id (insert_nonempty _ _)
  choose hi J T using fun r ↦ exists_min_image (G r) id (insert_nonempty _ _)
  let s r := (lo r+hi r)/2
  have Q r : lo r < hi r := by
    have f := H r
    have g := J r
    simp only [D,G,mem_insert,mem_filter] at f g
    rcases f with f|⟨f,e⟩ <;> rcases g with g|⟨g,d⟩
    · linarith [min_le_left o p,le_max_left o p]
    · linarith [show o ≤ hi r from ho g,min_le_left o p]
    · linarith [show lo r ≤ p from hp f,le_max_right o p]
    by_contra! h
    apply d
    exact e.imp_right fun c ↦ ⟨c.1, (add_le_add (xm h) (ym h)).trans c.2⟩
  have R t (e : t ∈ E) r : (L r t → t < s r) ∧ (¬ L r t → s r < t) := by
    unfold s
    constructor
    · intro f
      have : t ≤ lo r := I r t (mem_insert_of_mem (mem_filter.mpr ⟨e,f⟩))
      linarith [Q r]
    · intro f
      have : hi r ≤ t := T r t (mem_insert_of_mem (mem_filter.mpr ⟨e,f⟩))
      linarith [Q r]
  refine ⟨s,X,?_,?_,fun t e ↦ (R t e _).1 (.inl rfl),?_,K,⟨?_,?_⟩,?_,?_⟩
  · intro t e r
    by_cases h : L r t
    · exact ((R t e r).1 h).ne'
    exact ((R t e r).2 h).ne
  · exact fun t e ↦ (R t e _).2 (by simp [L,Nat.ne_of_gt hq])
  · intro r j e
    have c t (h : L r t) : L j t := by
      rcases h with f|⟨f,g⟩
      · left; exact le_antisymm (Fin.le_last _) (f.symm.le.trans e)
      exact .inr ⟨fun i ↦ f (le_antisymm (e.trans_eq i) (Fin.zero_le _)),g.trans (m e)⟩
    have i : lo r ≤ lo j := I _ _ (by
      have b := H r
      simp only [D,mem_insert,mem_filter] at b ⊢
      exact b.imp_right fun a ↦ ⟨a.1,c _ a.2⟩)
    have f : hi r ≤ hi j := T _ _ (by
      have b := J j
      simp only [G,mem_insert,mem_filter] at b ⊢
      exact b.imp_right fun a ↦ ⟨a.1,mt (c _) a.2⟩)
    unfold s; linarith
  · linarith [(K 0).1,(K 0).2.2.1]
  · linarith [(K (Fin.last q)).2.1,(K (Fin.last q)).2.2.2]
  · intro r j e
    have i := m e
    have C := k j _ (h r)
    have D := k r _ (h j)
    dsimp only [X]
    grind
  · intro t e r
    have c : min (x t) (u r-y t) ≤ X r :=
      k r (x t,y t) (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ e)))
    have d : X r ≤ x t ∨ X r ≤ u r-y t := by
      have f := h r
      simp only [F,mem_insert,mem_image] at f
      unfold X
      rcases f with d|d|⟨j,_,d⟩
      · left; rw [d]; exact (min_le_left _ _).trans (xb t).1
      · right; rw [d]; exact (min_le_right _ _).trans (sub_le_sub_left (yb t).2 _)
      rw [← d]
      rcases le_total j t with l|l
      · left; exact (min_le_left _ _).trans (xm l)
      right; exact (min_le_right _ _).trans (sub_le_sub_left (ym l) _)
    constructor
    · intro v
      have f : x t + y t ≤ u r := by
        rcases of_not_not (mt (R t e r).2 v.not_gt) with f|f
        · rw [f,w]; exact add_le_add (xb t).2 (yb t).2
        exact f.2
      grind
    intro v
    have f : u r ≤ x t + y t := by
      by_cases b : r = 0
      · rw [b,z]; exact add_nonneg (xb t).1 (yb t).1
      exact le_of_not_ge fun j ↦ v.not_gt ((R t e r).1 (.inr ⟨b,j⟩))
    grind
end FilterRank
namespace Erdos838
lemma cz {P:Finset ℝ²} (hdx:ak P) (hnt:NonTrilinear (P:Set ℝ²))
  (eJ:P.Nonempty) {q:ℕ} (hq:1≤ q) (u:Fin (q+1)→ℝ)
  (ds:u 0=0)
  (dt:u (Fin.last q)=logb 2 (af P:ℝ)+logb 2 (ag P:ℝ))
  (dv:Monotone u):
  let A:=logb 2 (af P:ℝ)
  let B:=logb 2 (ag P:ℝ)
  ∃ (s:ℝ² → Fin (q+1)→ℝ) (X:ℝ² → Fin (q+1)→ℝ),
   (∀ i∈ P, ∀ a∈ P, ∀ b∈ P,a≠b→ ∀ r,s i r≠ac a b)∧
   (∀ i∈ P, ∀ a∈ P, ∀ b∈ P,a≠b→ s i 0< ac a b)∧
   (∀ i∈ P, ∀ a∈ P, ∀ b∈ P,a≠b→ ac a b< s i (Fin.last q))∧
   (∀ i∈ P,Monotone (s i))∧
   (∀ i∈ P, ∀ r,0≤ X i r∧X i r≤ A∧0≤ u r- X i r∧u r- X i r≤ B)∧
   (∀ i∈ P,X i 0=0∧X i (Fin.last q)=A)∧
   (∀ i∈ P, ∀ r₁ r₂:Fin (q+1),r₁≤ r₂→
    0≤ X i r₂- X i r₁∧X i r₂- X i r₁≤ u r₂- u r₁)∧
   (∀ i∈ P, ∀ t:ℝ,(∃ a∈ P, ∃ b∈ P,a≠b∧t=ac a b)→ ∀ r,
    (t< s i r→
     ah P i (-t)≤ X i r+1∧B- ai P i (-t)≤ u r- X i r+1)∧
    (s i r< t→
     X i r- 1≤ ah P i (-t)∧u r- X i r- 1≤ B- ai P i (-t))):=by
 classical
 intro A B
 set D:=A+B
 have d0:0≤ A:=logb_nonneg (by norm_num) (by exact_mod_cast aB eJ)
 have d1:0≤ B:=logb_nonneg (by norm_num) (by exact_mod_cast aM eJ)
 let allEvs:Finset ℝ:=(P.offDiag).image fun ab↦ac ab.1 ab.2
 have h t (e:∃ a∈ P, ∃ b∈ P,a≠b∧t=ac a b):t∈ allEvs:=by
  obtain ⟨a,i,b,j,k,rfl⟩:=e
  exact mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨i,j,k⟩,rfl⟩
 have fA: ∀ i∈ P,
   ∃ (si:Fin (q+1)→ℝ) (Xi:Fin (q+1)→ℝ),
    (∀ a∈ P, ∀ b∈ P,a≠b→ ∀ r,si r≠ac a b)∧
    (∀ a∈ P, ∀ b∈ P,a≠b→ si 0< ac a b)∧
    (∀ a∈ P, ∀ b∈ P,a≠b→ ac a b< si (Fin.last q))∧
    Monotone si∧
    (∀ r,0≤ Xi r∧Xi r≤ A∧0≤ u r- Xi r∧u r- Xi r≤ B)∧
    (Xi 0=0∧Xi (Fin.last q)=A)∧
    (∀ r₁ r₂:Fin (q+1),r₁≤ r₂→0≤ Xi r₂- Xi r₁∧Xi r₂- Xi r₁≤ u r₂- u r₁)∧
    (∀ t:ℝ,(∃ a∈ P, ∃ b∈ P,a≠b∧t=ac a b)→ ∀ r,
     (t< si r→
      ah P i (-t)≤ Xi r+1∧B- ai P i (-t)≤ u r- Xi r+1)∧
     (si r< t→
      Xi r- 1≤ ah P i (-t)∧u r- Xi r- 1≤ B- ai P i (-t))):=by
  intro i hi
  obtain ⟨s,X,d,e,f,g,k,j,a,b⟩:=FilterRank.frame allEvs
   (fun t↦ah P i (-t)) (fun t↦B-ai P i (-t)) d0 d1
   (fun _↦⟨bd hi _,bo hi _⟩)
   (fun _↦⟨sub_nonneg.mpr (bp hi _),sub_le_self _ (bh hi _)⟩)
   (fun _ _ e↦bc hi (neg_le_neg e))
   (fun _ _ e↦sub_le_sub_left (be hi (neg_le_neg e)) _) hq u ds dt dv
  exact ⟨s,X,fun a u b v j↦d _ (h _ ⟨a,u,b,v,j,rfl⟩),
   fun a u b v j↦e _ (h _ ⟨a,u,b,v,j,rfl⟩),
   fun a u b v j↦f _ (h _ ⟨a,u,b,v,j,rfl⟩),g,k,j,a,fun t l↦b t (h _ l)⟩
 choose s hs using fA
 exact ⟨fun i↦if h:i∈ P then s i h else fun _↦0,
  fun i↦if h:i∈ P then (hs i h).choose else fun _↦0,
  fun i hi↦by simp only [dif_pos hi]; exact (hs i hi).choose_spec.1,
  fun i hi↦by simp only [dif_pos hi]; exact (hs i hi).choose_spec.2.1,
  fun i hi↦by simp only [dif_pos hi]; exact (hs i hi).choose_spec.2.2.1,
  fun i hi↦by simp only [dif_pos hi]; exact (hs i hi).choose_spec.2.2.2.1,
  fun i hi↦by simp only [dif_pos hi]; exact (hs i hi).choose_spec.2.2.2.2.1,
  fun i hi↦by simp only [dif_pos hi]; exact (hs i hi).choose_spec.2.2.2.2.2.1,
  fun i hi↦by simp only [dif_pos hi]; exact (hs i hi).choose_spec.2.2.2.2.2.2.1,
  fun i hi↦by simp only [dif_pos hi]; exact (hs i hi).choose_spec.2.2.2.2.2.2.2⟩
end Erdos838
end
section
open Real Finset
open scoped BigOperators EuclideanGeometry
open EuclideanGeometry J.RefProcess
namespace Erdos838
lemma cw {ι:Type*} [Fintype ι] [DecidableEq ι]
  (lt:ι→ι→ Prop)
  (l: ∀ a, ¬ lt a a)
  (C: ∀ a b c,lt a b→ lt b c→ lt a c)
  (o: ∀ a b,a≠b→ lt a b∨lt b a):
  ∃ e:ι ≃ Fin (Fintype.card ι), ∀ a b,e a< e b↔lt a b:=by
 classical
 let rank (a:ι):ℕ:=(Finset.univ.filter fun x:ι↦lt x a).card
 have k: ∀ a b,lt a b→ rank a< rank b:=fun a b d↦by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx↦ ?_,fun g↦ ?_⟩
  ·simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
   exact C x a b hx d
  ·have ha:a∈ Finset.univ.filter fun x:ι↦lt x b:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a,d⟩
   rw [← g] at ha
   exact l a (Finset.mem_filter.mp ha).2
 have y: ∀ a:ι,rank a< Fintype.card ι:=fun a↦by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun g↦ ?_⟩
  have ha:a∈ Finset.univ.filter fun x:ι↦lt x a:=by rw [g]; exact Finset.mem_univ a
  exact l a (Finset.mem_filter.mp ha).2
 let f:ι→ Fin (Fintype.card ι):=fun a↦⟨rank a,y a⟩
 have q:Function.Injective f:=fun a b g↦by
  by_contra v
  have m:rank a=rank b:=congrArg Fin.val g
  rcases o a b v with h|h
  ·exact absurd m (ne_of_lt (k a b h))
  ·exact absurd m.symm (ne_of_lt (k b a h))
 let e:ι ≃ Fin (Fintype.card ι):=Equiv.ofBijective f
  ((Fintype.bijective_iff_injective_and_card f).mpr ⟨q,(Fintype.card_fin _).symm⟩)
 refine ⟨e,fun a b↦⟨fun i↦ ?_,fun i↦k a b i⟩⟩
 by_contra w
 by_cases d:a=b
 ·subst d; exact lt_irrefl _ i
 ·rcases o a b d with h|h
  ·exact w h
  ·exact lt_asymm i (k b a h)
lemma cu {P S₀:Finset ℝ²} {q:ℕ}
  {X:ℝ² → Fin (q+1)→ℝ}
  {b δ L:ℝ} (hb:0≤ b) (hδ:0<δ) (hL:0< L)
  (c:S₀⊆ P)
  (l: ∀ i∈ P,X i 0=0)
  (o: ∀ i∈ P, ∀ r:Fin q,
   0≤ X i r.succ- X i r.castSucc∧X i r.succ- X i r.castSucc≤ b*L):
  let K:ℕ:= ⌈2*b/δ⌉₊ +3
  ∃ S:Finset ℝ²,S⊆ S₀∧
   (S₀.card:ℝ)≤(K:ℝ)^q*(S.card:ℝ)∧
   ∀ r:Fin (q+1), ∀ i∈ S, ∀ j∈ S, |X i r- X j r| ≤δ*L/2:=by
 intro K
 have a:0<δ*L/2:=by positivity
 have Y: ∀ m:ℕ,(hm:m≤ q)→
   ∃ S:Finset ℝ²,S⊆ S₀∧
    (S₀.card:ℝ)≤(K:ℝ)^m*(S.card:ℝ)∧
    ∀ r:Fin (q+1),r.val≤ m→ ∀ i∈ S, ∀ j∈ S,
     ⌊X i r/(δ*L/2)⌋ = ⌊X j r/(δ*L/2)⌋ :=by
  intro m hm
  induction m with
  |zero=>
   refine ⟨S₀,Subset.rfl,by simp,fun r hr i hi j hj↦ ?_⟩
   have dl:r=0:=Fin.ext (by change r.val=0; omega)
   rw [dl,l i (c hi),l j (c hj)]
  |succ m ih=>
   obtain ⟨Sm,e,g,v⟩:=ih (by omega)
   by_cases d:Sm.Nonempty
   ·let rPrev:Fin (q+1):=⟨m,by omega⟩
    let rCurr:Fin (q+1):=⟨m+1,by omega⟩
    let binOf (i:ℝ²):ℤ:= ⌊X i rCurr/(δ*L/2)⌋
    let bins:=Sm.image binOf
    have G:bins.Nonempty:=d.image binOf
    obtain ⟨iMin,w,W⟩:=exists_min_image Sm (fun i↦X i rCurr) d
    have I:bins⊆(Finset.range K).image (fun k:ℕ↦binOf iMin+(k:ℤ)):=by
     intro z hz
     obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
     have dq:binOf iMin≤ binOf i:=
      Int.floor_mono (div_le_div_of_nonneg_right (W i hi) a.le)
     have dk: ⌊X i rPrev/(δ*L/2)⌋ = ⌊X iMin rPrev/(δ*L/2)⌋ :=
      v rPrev le_rfl i hi iMin w
     have dj:X i rPrev- X iMin rPrev≤δ*L/2:=by
      have h2:=Int.lt_floor_add_one (X i rPrev/(δ*L/2))
      have h3:=Int.floor_le (X iMin rPrev/(δ*L/2))
      rw [dk] at h2
      have:(X i rPrev- X iMin rPrev)/(δ*L/2)≤1:=by
       rw [sub_div]; linarith only [h2,h3]
      linarith only [(div_le_iff₀ a).mp this]
     have y:=o i (c (e hi)) ⟨m,by omega⟩
     have x:=o iMin (c (e w)) ⟨m,by omega⟩
     change 0≤ X i rCurr- X i rPrev∧X i rCurr- X i rPrev≤ b*L at y
     change 0≤ X iMin rCurr- X iMin rPrev∧X iMin rCurr- X iMin rPrev≤ b*L at x
     have T:(X i rCurr- X iMin rCurr)/(δ*L/2)≤(⌈2*b/δ⌉₊ :ℝ)+1:=by
      rw [div_le_iff₀ a]
      have dh:2*b/δ*(δ*L/2)=b*L:=by field_simp [hδ.ne']
      have O:2*b/δ≤(⌈2*b/δ⌉₊ :ℝ):=Nat.le_ceil _
      have Q:=mul_le_mul_of_nonneg_right O a.le
      linarith only [y.2,x.1,dj,dh,Q]
     have V:=Int.floor_le (X i rCurr/(δ*L/2))
     have U:=Int.lt_floor_add_one (X iMin rCurr/(δ*L/2))
     have dg:(binOf i:ℝ)<(binOf iMin+(K:ℤ):ℝ):=by
      dsimp only [binOf,K]; push_cast
      have:X i rCurr/(δ*L/2)- X iMin rCurr/(δ*L/2)=
        (X i rCurr- X iMin rCurr)/(δ*L/2):=(sub_div _ _ _).symm
      linarith only [V,U,this,T]
     have ds:binOf i< binOf iMin+(K:ℤ):=by exact_mod_cast dg
     refine Finset.mem_image.mpr ⟨(binOf i- binOf iMin).toNat,Finset.mem_range.mpr ?_, ?_⟩<;> omega
    have E:bins.card≤ K:=by
     calc bins.card≤((Finset.range K).image (fun k:ℕ↦binOf iMin+(k:ℤ))).card:=
           card_le_card I
       _≤(Finset.range K).card:=card_image_le
       _=K:=card_range K
    let fib (z:ℤ):Finset ℝ²:=Sm.filter fun i↦binOf i=z
    obtain ⟨zMax,dt,dp⟩:=exists_max_image bins (fun z↦(fib z).card) G
    have dn:Sm.card= ∑ z∈ bins,(fib z).card:=by
     rw [← card_biUnion]
     ·congr 1; ext i; simp only [mem_biUnion,fib,Finset.mem_filter,bins,Finset.mem_image]
      exact ⟨fun hi↦⟨binOf i,⟨i,hi,rfl⟩,hi,rfl⟩,fun ⟨_,_,hi,_⟩↦hi⟩
     ·intro z1 _ z2 _ di
      change Disjoint (fib z1) (fib z2)
      rw [disjoint_left]; intro i h1 h2
      exact di ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have N:Sm.card≤ K*(fib zMax).card:=by
     calc Sm.card= ∑ z∈ bins,(fib z).card:=dn
       _≤ ∑ _z∈ bins,(fib zMax).card:=sum_le_sum fun z hz↦dp z hz
       _=bins.card*(fib zMax).card:=by simp
       _≤ K*(fib zMax).card:=Nat.mul_le_mul_right _ E
    refine ⟨fib zMax,(filter_subset _ _).trans e, ?_,fun r hr i hi j hj↦ ?_⟩
    ·have R:(Sm.card:ℝ)≤(K:ℝ)*((fib zMax).card:ℝ):=by exact_mod_cast N
     calc (S₀.card:ℝ)≤(K:ℝ)^m*(Sm.card:ℝ):=g
       _≤(K:ℝ)^m*((K:ℝ)*((fib zMax).card:ℝ)):=
           mul_le_mul_of_nonneg_left R (by positivity)
       _=(K:ℝ)^(m+1)*((fib zMax).card:ℝ):=by ring
    ·rcases eq_or_lt_of_le hr with h|dr
     ·have dm:r=rCurr:=Fin.ext h
      rw [dm]
      exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
     ·exact v r (by omega) i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
   ·rw [not_nonempty_iff_eq_empty] at d
    refine ⟨∅,empty_subset _,by simp [d] at g ⊢; exact g,
     fun _ _ i hi↦by simp at hi⟩
 obtain ⟨S,C,J,D⟩:=Y q le_rfl
 refine ⟨S,C,J,fun r i hi j hj↦ ?_⟩
 have h:=D r (Nat.lt_succ_iff.mp r.isLt) i hi j hj
 have h1:=Int.floor_le (X i r/(δ*L/2))
 have h2:=Int.lt_floor_add_one (X i r/(δ*L/2))
 have h3:=Int.floor_le (X j r/(δ*L/2))
 have h4:=Int.lt_floor_add_one (X j r/(δ*L/2))
 rw [h] at h1 h2
 rw [abs_le]; constructor
 ·have: -1≤(X i r- X j r)/(δ*L/2):=by rw [sub_div]; linarith only [h1,h4]
  linarith only [(le_div_iff₀ a).mp this]
 ·have:(X i r- X j r)/(δ*L/2)≤1:=by rw [sub_div]; linarith only [h2,h3]
  linarith only [(div_le_iff₀ a).mp this]
lemma bD {P C:Finset ℝ²} {δ L aBud:ℝ}
  (hdx:ak P) (h:C⊆ P)
  (g:0<δ*L)
  (d: ∀ a∈ C, ∀ b∈ C,a 0< b 0→δ*L≤ dCost P a b)
  (v: ∑ p∈(C×ˢ C).filter (fun p↦p.1 0< p.2 0∧
    ∀ w∈ C, ¬ (p.1 0< w 0∧w 0< p.2 0)),dCost P p.1 p.2≤ aBud):
  C.card≤ ⌊aBud/(δ*L)⌋₊ +1:=by
 classical
 have N:0≤ aBud:=le_trans
  (sum_nonneg fun p hp↦by
   obtain ⟨h1,h2⟩:=Finset.mem_product.mp (Finset.mem_filter.mp hp).1
   exact g.le.trans (d p.1 h1 p.2 h2 (Finset.mem_filter.mp hp).2.1))
  v
 by_cases O:C.card≤1
 ·omega
 let e:=(C.image (fun p:ℝ² ↦p 0)).orderEmbOfFin rfl
 have Q:(C.image (fun p:ℝ² ↦p 0)).card=C.card:=
  card_image_of_injOn fun a ha b hb eq↦hdx a (h ha) b (h hb) eq
 let pt (i:Fin C.card):ℝ²:=
  let x:=e ⟨i.val,by omega⟩
  have hx:x∈ C.image (fun p:ℝ² ↦p 0):=orderEmbOfFin_mem _ rfl _
  (Finset.mem_image.mp hx).choose
 have q: ∀ i:Fin C.card,pt i∈ C:=fun i↦
  (Finset.mem_image.mp (orderEmbOfFin_mem (C.image (fun p:ℝ² ↦p 0)) rfl ⟨i.val,by omega⟩)).choose_spec.1
 have c: ∀ i:Fin C.card,(pt i) 0=e ⟨i.val,by omega⟩:=fun i↦
  (Finset.mem_image.mp (orderEmbOfFin_mem (C.image (fun p:ℝ² ↦p 0)) rfl ⟨i.val,by omega⟩)).choose_spec.2
 have J: ∀ i j:Fin C.card,i< j→(pt i) 0<(pt j) 0:=fun i j E↦by
  rw [c i,c j]; exact e.strictMono (by exact E)
 let edges:=(Finset.range (C.card- 1)).attach.image fun k↦
  (pt ⟨k.val,by have:=Finset.mem_range.mp k.property; omega⟩,
   pt ⟨k.val+1,by have:=Finset.mem_range.mp k.property; omega⟩)
 have l:edges⊆(C×ˢ C).filter (fun p↦p.1 0< p.2 0∧
   ∀ w∈ C, ¬ (p.1 0< w 0∧w 0< p.2 0)):=by
  intro p hp
  obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hp
  have R:k.val< C.card- 1:=Finset.mem_range.mp k.property
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q _,q _⟩,
   J ⟨k.val,by omega⟩ ⟨k.val+1,by omega⟩ (by show k.val< k.val+1; omega), ?_⟩
  intro w hw ⟨h1,h2⟩
  have K:w 0∈ Set.range e:=by
   rw [range_orderEmbOfFin]; exact mem_image_of_mem _ hw
  obtain ⟨m,hm⟩:=K
  rw [c] at h1 h2
  have V:k< m.val:=by
   have:e ⟨k,by omega⟩< e m:=hm.symm ▸ h1
   exact e.lt_iff_lt.mp this
  have W:m.val< k+1:=by
   have:e m< e ⟨k+1,by omega⟩:=hm.symm ▸ h2
   exact e.lt_iff_lt.mp this
  omega
 have y:edges.card=C.card- 1:=by
  rw [card_image_of_injOn]
  ·rw [card_attach,card_range]
  ·intro k₁ S k₂ T D
   have h1:(pt ⟨k₁.val,by have:=Finset.mem_range.mp k₁.property; omega⟩) 0=
        (pt ⟨k₂.val,by have:=Finset.mem_range.mp k₂.property; omega⟩) 0:=
    congrArg (fun p:ℝ²×ℝ² ↦p.1 0) D
   rw [c,c] at h1
   exact Subtype.ext (congrArg Fin.val (e.injective h1))
 have I:((C.card- 1:ℕ):ℝ)*(δ*L)≤ aBud:=by
  calc ((C.card- 1:ℕ):ℝ)*(δ*L)
      =(edges.card:ℝ)*(δ*L):=by rw [y]
    _= ∑ _p∈ edges,(δ*L):=by rw [sum_const,nsmul_eq_mul]
    _≤ ∑ p∈ edges,dCost P p.1 p.2:=sum_le_sum fun p hp↦by
        obtain ⟨o,G,_⟩:=Finset.mem_filter.mp (l hp)
        exact d p.1 (Finset.mem_product.mp o).1 p.2 (Finset.mem_product.mp o).2 G
    _≤ ∑ p∈(C×ˢ C).filter (fun p↦p.1 0< p.2 0∧
          ∀ w∈ C, ¬ (p.1 0< w 0∧w 0< p.2 0)),dCost P p.1 p.2:=
        sum_le_sum_of_subset_of_nonneg l fun p hp _↦by
          obtain ⟨h1,h2⟩:=Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          exact g.le.trans (d p.1 h1 p.2 h2 (Finset.mem_filter.mp hp).2.1)
    _≤ aBud:=v
 have U:C.card- 1≤ ⌊aBud/(δ*L)⌋₊ :=
  Nat.le_floor ((le_div_iff₀ g).mpr I)
 omega
lemma cC {P S:Finset ℝ²} (d:S⊆ P)
  (hdx:ak P) (hnt:NonTrilinear (P:Set ℝ²))
  {M₀ L D₀ Q₀:ℝ} (hL_pos:0< L) (l:0≤ D₀) (k:D₀≤ M₀*L^2)
  (g:D₀=logb 2 (af P:ℝ)+logb 2 (ag P:ℝ))
  (m:M₀≤ Q₀) (c:(2:ℝ)≤ Q₀)
  (j: {p//p∈ S}) (h:ℝ):
  ((Finset.univ.filter (fun i: {p//p∈ S}↦i.val 0< j.val 0∧
    (if i.val 0< j.val 0 then dCost P i.val j.val else dCost P j.val i.val)< h)).card:ℝ)≤
  Q₀*(1+L)^Q₀*(2:ℝ)^h:=by
 have C: ∑ i∈ P.filter (fun i↦i 0< j.val 0),(2:ℝ)^(-dCost P i j.val)≤ D₀*log 2:=by
  rw [g]; exact b1 hdx hnt (d j.property)
 have D:(Finset.univ.filter (fun i: {p//p∈ S}↦i.val 0< j.val 0∧
    (if i.val 0< j.val 0 then dCost P i.val j.val else dCost P j.val i.val)< h)).image Subtype.val⊆
   P.filter (fun i↦i 0< j.val 0∧dCost P i j.val< h):=by
  intro p hp
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
  have hf:=(Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨d i.property,hf.1,by simpa [hf.1] using hf.2⟩
 have q:(Finset.univ.filter (fun i: {p//p∈ S}↦i.val 0< j.val 0∧
    (if i.val 0< j.val 0 then dCost P i.val j.val else dCost P j.val i.val)< h)).card≤
   (P.filter (fun i↦i 0< j.val 0∧dCost P i j.val< h)).card:=by
  rw [← card_image_of_injective _ Subtype.val_injective]
  exact card_le_card D
 have x:((P.filter (fun i↦i 0< j.val 0∧dCost P i j.val< h)).card:ℝ)*(2:ℝ)^(-h)≤
   D₀*log 2:=by
  calc _= ∑ _i∈ P.filter (fun i↦i 0< j.val 0∧dCost P i j.val< h),(2:ℝ)^(-h):=by
        rw [sum_const,nsmul_eq_mul]
    _≤ ∑ i∈ P.filter (fun i↦i 0< j.val 0∧dCost P i j.val< h),(2:ℝ)^(-dCost P i j.val):=
        sum_le_sum fun i hi↦rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [(Finset.mem_filter.mp hi).2.2])
    _≤ ∑ i∈ P.filter (fun i↦i 0< j.val 0),(2:ℝ)^(-dCost P i j.val):=
        sum_le_sum_of_subset_of_nonneg (fun i hi↦Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.1⟩)
          (fun i _ _↦(rpow_pos_of_pos (by norm_num) _).le)
    _≤ D₀*log 2:=C
 have a:(0:ℝ)<(2:ℝ)^h:=rpow_pos_of_pos (by norm_num) _
 have w:log 2≤1:=by linarith only [log_two_lt_d9]
 have o:((P.filter (fun i↦i 0< j.val 0∧dCost P i j.val< h)).card:ℝ)≤ D₀*(2:ℝ)^h:=by
  have hm:=mul_le_mul_of_nonneg_right x a.le
  have v:(2:ℝ)^(-h)*(2:ℝ)^h=1:=by rw [← rpow_add (by norm_num)]; simp
  rw [mul_assoc,v,mul_one] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right l w) a.le)
 have e:D₀≤ Q₀*(1+L)^Q₀:=by
  have y:L^2≤(1+L)^Q₀:=by
   calc L^2≤(1+L)^(2:ℝ):=by
         rw [rpow_two]; nlinarith only [hL_pos]
     _≤(1+L)^Q₀:=rpow_le_rpow_of_exponent_le (by linarith only [hL_pos]) c
  exact k.trans (mul_le_mul m y (sq_nonneg L) (by linarith only [c]))
 exact (by exact_mod_cast q:_≤_).trans (o.trans (mul_le_mul_of_nonneg_right e a.le))
lemma cD {S:Finset ℝ²} {q:ℕ}
  (v:ak S)
  (s:ℝ² → Fin (q+1)→ℝ)
  (ord:Fin (q+1)→ {p//p∈ S} ≃ Fin (Fintype.card {p//p∈ S}))
  (E: ∀ r a b,ord r a< ord r b↔aj b.val (s a.val r)< aj a.val (s a.val r))
  (w: ∀ r:Fin (q+1), ∀ a∈ S, ∀ b∈ S,a 0< b 0→
   (s a r< ac a b↔s b r< ac a b)∧
   (ac a b< s a r↔ac a b< s b r))
  (r:Fin (q+1)) (A B:Finset {p//p∈ S})
  (o: ∀ i∈ A, ∀ j∈ B,ord r i< ord r j):
  ∃ a b c:ℝ,(∀ i∈ A,0< a*i.val 0+b*i.val 1+c)∧
         (∀ j∈ B,a*j.val 0+b*j.val 1+c<0):=by
 by_cases h:A.Nonempty
 ·by_cases g:B.Nonempty
  ·obtain ⟨t,ht⟩:=cn (A:=A.image Subtype.val) (B:=B.image Subtype.val)
    (fun p↦s p r)
    (fun i hi j hj eq↦by
     obtain ⟨xi,l,rfl⟩:=Finset.mem_image.mp hi
     obtain ⟨xj,m,rfl⟩:=Finset.mem_image.mp hj
     have:xi=xj:=Subtype.ext (v _ xi.property _ xj.property eq)
     subst this; exact lt_irrefl _ (o xi l xi m))
    (fun i hi j hj↦by
     obtain ⟨xi,l,rfl⟩:=Finset.mem_image.mp hi
     obtain ⟨xj,m,rfl⟩:=Finset.mem_image.mp hj
     have k:=(E r xi xj).mp (o xi l xj m)
     have D:xi.val≠xj.val:=fun e↦lt_irrefl _ (by rw [Subtype.ext e] at k; exact k)
     refine ⟨k, ?_⟩
     rcases lt_or_gt_of_ne (fun e↦D (v _ xi.property _ xj.property e)) with hx|hx
     ·exact (ax hx _).mpr
       ((w r xi.val xi.property xj.val xj.property hx).1.mp ((ax hx _).mp k))
     ·exact (aK hx _).mpr
       ((w r xj.val xj.property xi.val xi.property hx).2.mpr
        ((aK hx _).mp k)))
   let lo:=(B.image fun j↦aj j.val t).max' (g.image _)
   let hi:=(A.image fun i↦aj i.val t).min' (h.image _)
   have x:lo< hi:=by
    obtain ⟨j,hj,C⟩:=Finset.mem_image.mp (max'_mem (B.image fun j↦aj j.val t) (g.image _))
    obtain ⟨i,d,y⟩:=Finset.mem_image.mp (min'_mem (A.image fun i↦aj i.val t) (h.image _))
    change (B.image fun j↦aj j.val t).max' (g.image _)<(A.image fun i↦aj i.val t).min' (h.image _)
    rw [← C, ← y]
    exact ht i.val (mem_image_of_mem _ d) j.val (mem_image_of_mem _ hj)
   refine ⟨t,1, -(lo+hi)/2,fun i d↦ ?_,fun j hj↦ ?_⟩
   ·have hm:hi≤ aj i.val t:=
     min'_le (A.image fun i↦aj i.val t) (aj i.val t) (mem_image_of_mem _ d)
    unfold aj at hm; linarith only [hm,x]
   ·have hm:aj j.val t≤ lo:=
     le_max' (B.image fun j↦aj j.val t) (aj j.val t) (mem_image_of_mem _ hj)
    unfold aj at hm; linarith only [hm,x]
  ·rw [not_nonempty_iff_eq_empty.mp g]
   let c:= -(A.image fun i↦i.val 1).min' (h.image _)+1
   exact ⟨0,1,c,fun i d↦by
    have:=min'_le _ _ (mem_image_of_mem (fun i↦i.val 1) d)
    linarith only [this],fun _ hj↦by simp at hj⟩
 ·rw [not_nonempty_iff_eq_empty.mp h]
  by_cases g:B.Nonempty
  ·let c:= -(B.image fun j↦j.val 1).max' (g.image _)- 1
   exact ⟨0,1,c,fun _ d↦by simp at d,fun j hj↦by
    have:=le_max' _ _ (mem_image_of_mem (fun j↦j.val 1) hj)
    linarith only [this]⟩
  ·exact ⟨0,0,0,fun _ d↦by simp at d,fun _ hj↦by simp [not_nonempty_iff_eq_empty.mp g] at hj⟩
lemma cB {P S:Finset ℝ²} {q H:ℕ} {δ L b₀:ℝ}
  (Q:S⊆ P) (hdx:ak P) (hnt:NonTrilinear (P:Set ℝ²))
  (hδ_pos:0<δ) (m:0<δ*L)
  (O:2^(⌈b₀/δ⌉₊ +1)≤ H)
  (band: {p//p∈ S}→ {p//p∈ S}→ Fin q)
  (aBud cBud:Fin q→ℝ)
  (ha_nn: ∀ r,0≤ aBud r) (hc_nn: ∀ r,0≤ cBud r)
  (hbud_le: ∀ r,aBud r+cBud r≤ b₀*L)
  (E: ∀ a∈ S, ∀ b∈ S,a 0< b 0→δ*L< dCost P a b)
  (hcap_bud: ∀ (r:Fin q) (T:Finset {p//p∈ S}),
   ao (T.image Subtype.val)→
   ∑ p∈(T×ˢ T).filter (fun p↦p.1.val 0< p.2.val 0∧band p.1 p.2=r∧
    ∀ w∈ T, ¬ (p.1.val 0< w.val 0∧w.val 0< p.2.val 0)),
    dCost P p.1.val p.2.val≤ aBud r)
  (hcup_bud: ∀ (r:Fin q) (T:Finset {p//p∈ S}),
   aq (T.image Subtype.val)→
   ∑ p∈(T×ˢ T).filter (fun p↦p.1.val 0< p.2.val 0∧band p.1 p.2=r∧
    ∀ w∈ T, ¬ (p.1.val 0< w.val 0∧w.val 0< p.2.val 0)),
    dCost P p.1.val p.2.val≤ cBud r)
  (r:Fin q) (C:Finset {p//p∈ S})
  (hC: ∀ i∈ C, ∀ j∈ C,i≠j→ band i j=r):C.card≤ H:=by
 let Cp:Finset ℝ²:=C.image Subtype.val
 have N:Cp.card=C.card:=card_image_of_injective _ Subtype.val_injective
 have h:Cp⊆ P:=fun p hp↦let ⟨x,_,he⟩:=Finset.mem_image.mp hp; he ▸ Q x.property
 let kCap:= ⌊aBud r/(δ*L)⌋₊
 let kCup:= ⌊cBud r/(δ*L)⌋₊
 have D: ∀ (K:Finset ℝ²) (d:K⊆ Cp),
   let Ks:Finset {p//p∈ S}:=C.filter fun x↦x.val∈ K
   ∑ p∈(K×ˢ K).filter (fun p↦p.1 0< p.2 0∧
    ∀ w∈ K, ¬ (p.1 0< w 0∧w 0< p.2 0)),dCost P p.1 p.2=
   ∑ p∈(Ks×ˢ Ks).filter (fun p↦p.1.val 0< p.2.val 0∧band p.1 p.2=r∧
    ∀ w∈ Ks, ¬ (p.1.val 0< w.val 0∧w.val 0< p.2.val 0)),dCost P p.1.val p.2.val:=fun K d↦by
  intro Ks
  exact (sum_bij (fun p _↦(p.1.val,p.2.val))
   (fun p hp↦by
    obtain ⟨v,g,_,o⟩:=Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp v
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩,
     g,fun w hw↦by
      obtain ⟨xw,dg,rfl⟩:=Finset.mem_image.mp (d hw)
      exact o xw (Finset.mem_filter.mpr ⟨dg,hw⟩)⟩)
   (fun p1 _ p2 _ G↦Prod.ext (Subtype.ext (congrArg Prod.fst G)) (Subtype.ext (congrArg Prod.snd G)))
   (fun p hp↦by
    obtain ⟨v,g,o⟩:=Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp v
    obtain ⟨x1,I,k⟩:=Finset.mem_image.mp (d h1)
    obtain ⟨x2,J,l⟩:=Finset.mem_image.mp (d h2)
    have W:x1≠x2:=fun e↦by rw [e] at k; rw [← k, ← l] at g; exact lt_irrefl _ g
    refine ⟨(x1,x2),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
     ⟨Finset.mem_filter.mpr ⟨I,k ▸ h1⟩,Finset.mem_filter.mpr ⟨J,l ▸ h2⟩⟩,
     ?_,hC x1 I x2 J W,fun w hw↦ ?_⟩,Prod.ext k l⟩
    ·simpa [k,l] using g
    ·simpa [k,l] using o w.val (Finset.mem_filter.mp hw).2)
   (fun _ _↦rfl)).symm
 have y: ∀ (K:Finset ℝ²) (d:K⊆ Cp),(C.filter fun x↦x.val∈ K).image Subtype.val=K:=fun K d↦by
  ext p; simp only [Finset.mem_image,Finset.mem_filter]
  exact ⟨fun ⟨x,⟨_,hp⟩,he⟩↦he ▸ hp,fun hp↦by
   obtain ⟨x,Y,he⟩:=Finset.mem_image.mp (d hp)
   exact ⟨x,⟨Y,he ▸ hp⟩,he⟩⟩
 have R: ∀ K⊆ Cp,ao K→ K.card≤ kCap+1:=fun K d dh↦
  bD hdx (fun p hp↦h (d hp)) m
   (fun a ha b hb g↦by
    obtain ⟨xa,_,rfl⟩:=Finset.mem_image.mp (d ha)
    obtain ⟨xb,_,rfl⟩:=Finset.mem_image.mp (d hb)
    exact (E xa.val xa.property xb.val xb.property g).le)
   ((D K d).le.trans (hcap_bud r (C.filter fun x↦x.val∈ K) (by rwa [y K d])))
 have U: ∀ K⊆ Cp,aq K→ K.card≤ kCup+1:=fun K d di↦
  bD hdx (fun p hp↦h (d hp)) m
   (fun a ha b hb g↦by
    obtain ⟨xa,_,rfl⟩:=Finset.mem_image.mp (d ha)
    obtain ⟨xb,_,rfl⟩:=Finset.mem_image.mp (d hb)
    exact (E xa.val xa.property xb.val xb.property g).le)
   ((D K d).le.trans (hcup_bud r (C.filter fun x↦x.val∈ K) (by rwa [y K d])))
 have V:=cr kCap kCup (fun a ha b hb eq↦hdx a (h ha) b (h hb) eq)
  (fun a ha b hb c hc h1 h2 h3↦hnt (h ha) (h hb) (h hc) h1 h2 h3) R U
 have X:kCap+kCup≤ ⌈b₀/δ⌉₊ +1:=by
  have h1:(kCap:ℝ)≤ aBud r/(δ*L):=Nat.floor_le (div_nonneg (ha_nn r) m.le)
  have h2:(kCup:ℝ)≤ cBud r/(δ*L):=Nat.floor_le (div_nonneg (hc_nn r) m.le)
  have h3:(aBud r+cBud r)/(δ*L)≤ b₀/δ:=by
   rw [div_le_div_iff₀ m hδ_pos]; nlinarith only [hbud_le r,hδ_pos]
  have h4:(kCap:ℝ)+(kCup:ℝ)≤(⌈b₀/δ⌉₊ :ℝ):=by
   calc (kCap:ℝ)+(kCup:ℝ)≤(aBud r+cBud r)/(δ*L):=by rw [add_div]; linarith only [h1,h2]
     _≤ b₀/δ:=h3
     _≤(⌈b₀/δ⌉₊ :ℝ):=Nat.le_ceil _
  have:kCap+kCup≤ ⌈b₀/δ⌉₊ :=by exact_mod_cast h4
  omega
 exact N.symm ▸ V.trans ((Nat.choose_le_two_pow _ _).trans ((Nat.pow_le_pow_right (by norm_num) X).trans O))
set_option maxHeartbeats 800000 in
lemma cy {M₀ δ b γ:ℝ}
  (W:1≤ M₀) (hδ_pos:0<δ) (g4:δ≤1/4) (hb:16≤ b)
  (hγ_pos:0<γ)
  (fk:γ<1- δ- (M₀/b)*logb 2 (2*b/δ+4)):
  ∃ L₀:ℝ,4≤ L₀∧
   ∀ (P:Finset ℝ²),ak P→ NonTrilinear (P:Set ℝ²)→
    let L:=logb 2 (P.card:ℝ)
    L₀≤ L→
    logb 2 (af P:ℝ)+logb 2 (ag P:ℝ)≤ M₀*L^2→
    ∃ (S:Finset ℝ²) (_:S⊆ P) (K:S.Nonempty),
     letI:Nonempty {p//p∈ S}:=⟨⟨K.choose,K.choose_spec⟩⟩
     ∃ (RD:RestrictionData {p//p∈ S}),
      RD.pos=Subtype.val∧
      RD.L=L∧
      RD.γ=γ∧
      RD.δ=δ∧
      RD.b₀=b+δ+1∧
      RD.Q₀=max (M₀/b+2) (max M₀ 2)∧
      RD.H=max 2 (2^(⌈(b+δ+1)/δ⌉₊ +1))∧
      RD.totalBudget≤(logb 2 (af P:ℝ)+logb 2 (ag P:ℝ))+
       (RD.q:ℝ)*(δ*L+4):=by
 classical
 set Kbin:ℕ:= ⌈2*b/δ⌉₊ +3
 set b₀:ℝ:=b+δ+1
 set Q₀:ℝ:=max (M₀/b+2) (max M₀ 2)
 set H:ℕ:=max 2 (2^(⌈b₀/δ⌉₊ +1))
 set gap:ℝ:=(1- δ- (M₀/b)*logb 2 (2*b/δ+4))- γ
 have ds:0< gap:=by dsimp only [gap]; linarith only [fk]
 have gi:logb 2 (Kbin:ℝ)≤ logb 2 (2*b/δ+4):=by
  apply logb_le_logb_of_le (by norm_num) (by dsimp only [Kbin]; positivity)
  dsimp only [Kbin]; push_cast
  have hc:=(Nat.ceil_lt_add_one (by positivity:(0:ℝ)≤2*b/δ)).le
  linarith only [hc]
 have e7:0< logb 2 (2*b/δ+4):=by
  apply logb_pos (by norm_num)
  have:0≤2*b/δ:=by positivity
  linarith only [this]
 let L₀:ℝ:=max 16 (max (5/δ) (max (4/b) (max (1600*M₀/gap)
  (max ((32/gap)^2) (16*(logb 2 (2*b/δ+4)+10)/gap)))))
 refine ⟨L₀,by dsimp only [L₀]; exact le_trans (by norm_num) (le_max_left _ _), ?_⟩
 intro P hdx hnt L dC dT
 have dB:16≤ L:=le_trans (le_max_left _ _) dC
 have fz:5/δ≤ L:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) dC
 have g1:4/b≤ L:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
  (le_trans (le_max_right _ _) dC)
 have fA:1600*M₀/gap≤ L:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
  (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) dC))
 have fC:(32/gap)^2≤ L:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
  (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) dC)))
 have fB:16*(logb 2 (2*b/δ+4)+10)/gap≤ L:=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
   (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) dC))))
 have hL_pos:0< L:=by linarith only [dB]
 have eP:4<δ*L:=by
  have h1:5≤δ*L:=by
   have:=(div_le_iff₀ hδ_pos).mp fz
   linarith only [this]
  linarith only [h1]
 have fl:0<δ*L:=by linarith only [eP]
 have dE:(P.card:ℝ)=(2:ℝ)^L:=by
  dsimp only [L]
  have fF:0<(P.card:ℝ):=by
   by_contra h; push Not at h
   have h0:P.card=0:=by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
   have:logb 2 (P.card:ℝ)=0:=by simp [h0]
   linarith only [dB,this]
  exact (rpow_logb (by norm_num) (by norm_num) fF).symm
 have d1:P.Nonempty:=card_pos.mp (by
  have h1:(1:ℝ)<(P.card:ℝ):=by
   rw [dE]; exact Real.one_lt_rpow (by norm_num) hL_pos
  have:1< P.card:=by exact_mod_cast h1
  omega)
 set A:ℝ:=logb 2 (af P:ℝ)
 set B:ℝ:=logb 2 (ag P:ℝ)
 set D₀:ℝ:=A+B
 have fr:0≤ A:=logb_nonneg (by norm_num) (by exact_mod_cast aB d1)
 have ft:0≤ B:=logb_nonneg (by norm_num) (by exact_mod_cast aM d1)
 have d0:0≤ D₀:=add_nonneg fr ft
 let w (i j:ℝ²):ℝ:=if i 0< j 0 then (2:ℝ)^(-dCost P i j) else 0
 have fj: ∀ i j,0≤ w i j:=fun i j↦by
  dsimp only [w]; split_ifs; exact (rpow_pos_of_pos (by norm_num) _).le; norm_num
 set Kthin:ℝ:=M₀*L^2+1
 have fy:0< Kthin:=by dsimp only [Kthin]; positivity
 set θ:ℝ:=(2:ℝ)^(-(δ*L))
 have gZ:0<θ:=rpow_pos_of_pos (by norm_num) _
 set p:ℝ:=θ/(100*Kthin)
 have gz:0≤ p:=by dsimp only [p]; positivity
 have gA:p≤1:=by
  dsimp only [p]; rw [div_le_one (by positivity)]
  have gY:θ≤1:=rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [fl])
  have fu:1≤ Kthin:=by dsimp only [Kthin]; nlinarith only [W,hL_pos]
  linarith only [gY,fu]
 have gO: ∀ j∈ P, ∑ i∈ P.erase j,w i j≤ Kthin:=fun j hj↦by
  have v: ∑ i∈ P.erase j,w i j= ∑ i∈ P.filter (fun i↦i 0< j 0),(2:ℝ)^(-dCost P i j):=by
   dsimp only [w]; rw [← sum_filter]
   refine sum_congr (Finset.ext fun i↦ ?_) fun _ _↦rfl
   simp only [Finset.mem_filter,Finset.mem_erase]
   exact ⟨fun ⟨⟨_,en⟩,g⟩↦⟨en,g⟩,fun ⟨en,g⟩↦⟨⟨fun eq↦by rw [eq] at g; exact lt_irrefl _ g,en⟩,g⟩⟩
  rw [v]
  have gE:=b1 hdx hnt hj
  have gd:log 2≤1:=by linarith only [log_two_lt_d9]
  have ff:D₀*log 2≤ D₀:=mul_le_of_le_one_right d0 gd
  dsimp only [Kthin,D₀,A,B] at ff dT ⊢
  linarith only [gE,ff,dT]
 obtain ⟨S₀,eT,d3,fI⟩:=
  ct P w fj gz gA gZ fy rfl gO
 have dV: ∀ i∈ S₀, ∀ j∈ S₀,i 0< j 0→δ*L< dCost P i j:=fun i hi j hj eo↦by
  have D:i≠j:=fun eq↦by rw [eq] at eo; exact lt_irrefl _ eo
  have h1:(2:ℝ)^(-dCost P i j)≤ ∑ a∈ S₀.erase j,w a j:=by
   have hm:i∈ S₀.erase j:=Finset.mem_erase.mpr ⟨D,hi⟩
   calc (2:ℝ)^(-dCost P i j)=w i j:=by simp [w,eo]
     _≤ ∑ a∈ S₀.erase j,w a j:=single_le_sum (fun a _↦fj a j) hm
  have g:(2:ℝ)^(-dCost P i j)<(2:ℝ)^(-(δ*L)):=
   lt_of_le_of_lt h1 (fI j hj)
  have:=(rpow_lt_rpow_left_iff (by norm_num:(1:ℝ)<2)).mp g
  linarith only [this]
 let q:ℕ:=max 1 ⌈D₀/(b*L)⌉₊
 have hq_pos:0< q:=lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
 have hq_le:(q:ℝ)≤ M₀/b*L+1:=by
  dsimp only [q]
  have h1:(⌈D₀/(b*L)⌉₊ :ℝ)≤ D₀/(b*L)+1:=
   (Nat.ceil_lt_add_one (by positivity)).le
  have h2:D₀/(b*L)≤ M₀/b*L:=by
   have:=div_le_div_of_nonneg_right dT (by positivity:(0:ℝ)≤ b*L)
   have v:M₀*L^2/(b*L)=M₀/b*L:=by field_simp [hL_pos.ne',(show (0:ℝ)< b by linarith only [hb]).ne']
   linarith only [this,v]
  rcases le_max_iff.mp (le_rfl:max 1 ⌈D₀/(b*L)⌉₊ ≤ max 1 ⌈D₀/(b*L)⌉₊) with _|_
  ·push_cast; exact max_le (by linarith only [show 0≤ M₀/b*L by positivity]) (by linarith only [h1,h2])
  ·push_cast; exact max_le (by linarith only [show 0≤ M₀/b*L by positivity]) (by linarith only [h1,h2])
 have gD:(q:ℝ)≤ Q₀*L:=by
  have hQ:M₀/b+2≤ Q₀:=le_max_left _ _
  have h1:M₀/b*L+1≤(M₀/b+2)*L:=by nlinarith only [dB]
  exact hq_le.trans (h1.trans (mul_le_mul_of_nonneg_right hQ hL_pos.le))
 let u (r:Fin (q+1)):ℝ:=(r.val:ℝ)*(D₀/(q:ℝ))
 have fg:u 0=0:=by simp [u]
 have fi:u (Fin.last q)=D₀:=by
  dsimp only [u]; change (q:ℝ)*(D₀/(q:ℝ))=D₀
  exact mul_div_cancel₀ D₀ (Nat.cast_ne_zero.mpr hq_pos.ne')
 have gR:Monotone u:=fun r₁ r₂ hr↦
  mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (div_nonneg d0 (Nat.cast_nonneg q))
 have fh: ∀ r:Fin q,u r.succ- u r.castSucc≤ b*L:=fun r↦by
  have v:u r.succ- u r.castSucc=D₀/(q:ℝ):=by
   dsimp only [u]; change ((r.val+1:ℕ):ℝ)*(D₀/(q:ℝ))- (r.val:ℝ)*(D₀/(q:ℝ))=D₀/(q:ℝ)
   push_cast; ring
  rw [v,div_le_iff₀ (Nat.cast_pos.mpr hq_pos)]
  have gC:D₀/(b*L)≤(q:ℝ):=
   (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈D₀/(b*L)⌉₊)
  have e9:=mul_le_mul_of_nonneg_right gC (by positivity:(0:ℝ)≤ b*L)
  have fX:b*L≠0:=by positivity
  rw [div_mul_cancel₀ D₀ fX] at e9
  linarith only [e9]
 obtain ⟨s,X,dR,eF,eG,gH,g2,fL,d4,dm⟩:=
  cz hdx hnt d1 hq_pos u fg fi gR
 obtain ⟨S,di,eR,d2⟩:=
  cu (b:=b) (δ:=δ) (L:=L) (by linarith only [hb]) hδ_pos hL_pos
   eT (fun i hi↦(fL i hi).1)
   (fun i hi r↦by
    have hm:=d4 i hi r.castSucc r.succ (by exact Nat.le_succ _)
    exact ⟨hm.1,hm.2.trans (fh r)⟩)
 have o:S⊆ P:=di.trans eT
 have eS:(2:ℝ)^(γ*L)≤(S.card:ℝ):=by
  have gh:γ*L≤ logb 2 (S.card:ℝ)→(2:ℝ)^(γ*L)≤(S.card:ℝ):=fun h↦by
   have gB:0<(S.card:ℝ):=by
    by_contra hc; push Not at hc
    have:S.card=0:=by exact_mod_cast le_antisymm hc (Nat.cast_nonneg _)
    have gg:logb 2 (S.card:ℝ)=0:=by simp [this]
    linarith only [h,gg,mul_pos hγ_pos hL_pos]
   calc (2:ℝ)^(γ*L)≤(2:ℝ)^logb 2 (S.card:ℝ):=
         rpow_le_rpow_of_exponent_le (by norm_num) h
     _=(S.card:ℝ):=rpow_logb (by norm_num) (by norm_num) gB
  have fH:(0:ℝ)<(S.card:ℝ):=by
   have fw:(0:ℝ)<(Kbin:ℝ)^q:=by dsimp only [Kbin]; positivity
   have dD:0< M₀:=by linarith only [W]
   have dG:0< p:=by dsimp only [p]; exact div_pos (rpow_pos_of_pos (by norm_num) _) (by dsimp only [Kthin]; linarith only [W,sq_nonneg L,mul_pos dD (pow_pos hL_pos 2)])
   have dK:(0:ℝ)<(P.card:ℝ):=by rw [dE]; exact rpow_pos_of_pos (by norm_num) _
   have fn:(0:ℝ)<(S₀.card:ℝ):=lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) dK) dG) d3
   nlinarith only [eR,fw,fn]
  apply gh
  have gl:L- δ*L- logb 2 (100*Kthin)- 1≤ logb 2 (S₀.card:ℝ):=by
   have dD:0< M₀:=by linarith only [W]
   have dG:0< p:=by dsimp only [p]; exact div_pos (rpow_pos_of_pos (by norm_num) _) (by dsimp only [Kthin]; linarith only [W,sq_nonneg L,mul_pos dD (pow_pos hL_pos 2)])
   have dK:(0:ℝ)<(P.card:ℝ):=by rw [dE]; exact rpow_pos_of_pos (by norm_num) _
   have h1:logb 2 (0.99*(P.card:ℝ)*p)≤ logb 2 (S₀.card:ℝ):=
    logb_le_logb_of_le (by norm_num) (mul_pos (mul_pos (by norm_num) dK) dG) d3
   have h2:logb 2 (0.99*(P.card:ℝ)*p)=
     logb 2 0.99+L+(-(δ*L)- logb 2 (100*Kthin)):=by
    dsimp only [p,θ]
    rw [dE,logb_mul (mul_pos (by norm_num) (rpow_pos_of_pos (by norm_num) _)).ne' dG.ne',
      logb_mul (by norm_num) (rpow_pos_of_pos (by norm_num) _).ne',
      logb_div (rpow_pos_of_pos (by norm_num) _).ne' (by dsimp only [Kthin]; nlinarith only [W,sq_nonneg L,mul_pos dD (pow_pos hL_pos 2)]),
      logb_rpow (by norm_num) (by norm_num),
      logb_rpow (by norm_num) (by norm_num)]
   have fq: -1≤ logb 2 0.99:=by
    have:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) (by norm_num:(0:ℝ)<1/2) (by norm_num:(1/2:ℝ)≤0.99)
    have f6:logb 2 (1/2:ℝ)= -1:=by
     rw [one_div,logb_inv,logb_self_eq_one (by norm_num)]
    linarith only [this,f6]
   linarith only [h1,h2,fq]
  have gk:(q:ℝ)*logb 2 (Kbin:ℝ)≤
    (M₀/b)*L*logb 2 (2*b/δ+4)+logb 2 (2*b/δ+4):=by
   have h1:=mul_le_mul_of_nonneg_left gi (Nat.cast_nonneg q)
   have h2:=mul_le_mul_of_nonneg_right hq_le e7.le
   linarith only [h1,h2]
  have gm:logb 2 (S₀.card:ℝ)- (q:ℝ)*logb 2 (Kbin:ℝ)≤
    logb 2 (S.card:ℝ):=by
   have dD:0< M₀:=by linarith only [W]
   have dG:0< p:=by dsimp only [p]; exact div_pos (rpow_pos_of_pos (by norm_num) _) (by dsimp only [Kthin]; linarith only [W,sq_nonneg L,mul_pos dD (pow_pos hL_pos 2)])
   have dK:(0:ℝ)<(P.card:ℝ):=by rw [dE]; exact rpow_pos_of_pos (by norm_num) _
   have h1:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2)
    (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) dK) dG) d3) eR
   have fx:(0:ℝ)<(Kbin:ℝ):=Nat.cast_pos.mpr (by dsimp only [Kbin]; omega)
   rw [logb_mul (pow_pos fx _).ne' fH.ne',
     logb_pow] at h1
   linarith only [h1]
  have gj:logb 2 (100*Kthin)≤ gap/2*L- logb 2 (2*b/δ+4)- 1:=by
   have fv:100*Kthin≤200*M₀*L^2:=by
    dsimp only [Kthin]; nlinarith only [W,dB]
   have h1:logb 2 (100*Kthin)≤ logb 2 (200*M₀)+2*logb 2 L:=by
    calc logb 2 (100*Kthin)
        ≤ logb 2 (200*M₀*L^2):=
          logb_le_logb_of_le (by norm_num) (by positivity) fv
      _=logb 2 (200*M₀)+logb 2 (L^2):=
          logb_mul (by positivity) (by positivity)
      _=logb 2 (200*M₀)+2*logb 2 L:=by rw [logb_pow]; push_cast; ring
   have e8: ∀ x:ℝ,1≤ x→ logb 2 x≤ x:=fun x hx↦by
    have g0:log x≤ x- 1:=log_le_sub_one_of_pos (by linarith only [hx])
    have e5:(0.69:ℝ)< log 2:=by linarith only [log_two_gt_d9]
    have gS:0≤ log x:=log_nonneg hx
    rw [logb,div_le_iff₀ (by linarith only [e5])]
    have eI:log x≤ x/2:=by
     have:=log_le_sub_one_of_pos (by linarith only [hx]:0< x/2)
     rw [log_div (by linarith only [hx]) (by norm_num)] at this
     linarith only [this,log_two_lt_d9]
    nlinarith only [eI,e5,gS]
   have fo:logb 2 (200*M₀)≤200*M₀:=e8 _ (by linarith only [W])
   have fD:2*logb 2 L≤ gap/4*L:=by
    have gN:32/gap≤ Real.sqrt L:=by
     calc 32/gap=Real.sqrt ((32/gap)^2):=(Real.sqrt_sq (by positivity)).symm
       _≤ Real.sqrt L:=Real.sqrt_le_sqrt fC
    have gn:logb 2 L≤2*Real.sqrt L:=by
     have eI:L=(Real.sqrt L)^2:=(Real.sq_sqrt hL_pos.le).symm
     calc logb 2 L=logb 2 ((Real.sqrt L)^2):=by rw [← eI]
       _=2*logb 2 (Real.sqrt L):=by rw [logb_pow]; push_cast; ring
       _≤2*Real.sqrt L:=by
         have dY:1≤ Real.sqrt L:=by
           calc (1:ℝ)=Real.sqrt 1:=by norm_num
             _≤ Real.sqrt L:=Real.sqrt_le_sqrt (by linarith only [dB])
         linarith only [e8 (Real.sqrt L) dY]
    have gx:4*Real.sqrt L≤ gap/8*L:=by
     have dY:32≤ gap*Real.sqrt L:=by
      have:=mul_le_mul_of_nonneg_left gN ds.le
      rwa [mul_div_cancel₀ _ ds.ne'] at this
     have eQ:=mul_le_mul_of_nonneg_right dY (Real.sqrt_nonneg L)
     have gM:Real.sqrt L*Real.sqrt L=L:=Real.mul_self_sqrt hL_pos.le
     rw [mul_assoc,gM] at eQ
     linarith only [eQ]
    linarith only [gn,gx,mul_pos ds hL_pos]
   have fp:200*M₀≤ gap/8*L:=by
    have h1:1600*M₀≤ L*gap:=(div_le_iff₀ ds).mp fA
    linarith only [h1]
   have f0:logb 2 (2*b/δ+4)+1≤ gap/16*L:=by
    have h1:16*(logb 2 (2*b/δ+4)+10)≤ L*gap:=(div_le_iff₀ ds).mp fB
    linarith only [h1]
   linarith only [h1,fo,fD,fp,f0,mul_pos ds hL_pos]
  have f1:gap*L=L- δ*L- (M₀/b)*L*logb 2 (2*b/δ+4)- γ*L:=by
   dsimp only [gap]; ring
  linarith only [gl,gk,gm,gj,f1,mul_pos ds hL_pos]
 have fG:0< S.card:=by
  have h1:(1:ℝ)<(S.card:ℝ):=lt_of_lt_of_le (Real.one_lt_rpow (by norm_num) (mul_pos hγ_pos hL_pos)) eS
  have h2:1< S.card:=by exact_mod_cast h1
  omega
 have K:S.Nonempty:=card_pos.mp fG
 have dr: ∀ r:Fin (q+1), ∀ a∈ S, ∀ b∈ S,a 0< b 0→
   (s a r< ac a b↔s b r< ac a b)∧
   (ac a b< s a r↔ac a b< s b r):=by
  intro r a ha b hb l
  have D:a≠b:=fun eq↦by rw [eq] at l; exact lt_irrefl _ l
  have e0:δ*L< dCost P a b:=dV a (di ha) b (di hb) l
  have fM: |X a r- X b r| ≤δ*L/2:=d2 r a ha b hb
  have eU:=abs_le.mp fM
  have dl: ∃ x∈ P, ∃ y∈ P,x≠y∧ac a b=ac x y:=
   ⟨a,o ha,b,o hb,D,rfl⟩
  have fb: ¬ (s b r< ac a b∧ac a b< s a r):=fun ⟨fW,fP⟩↦by
   have gT:=(dm a (o ha) _ dl r).1 fP
   have gU:=(dm b (o hb) _ dl r).2 fW
   have f3:ai P b (-ac a b)- ai P a (-ac a b)≤δ*L/2+2:=by
    linarith only [gT.2,gU.2,eU.1]
   have ek:dCost P a b≤ ai P b (-ac a b)- ai P a (-ac a b):=by
    unfold dCost ac; rw [neg_neg]; exact min_le_right _ _
   linarith only [e0,ek,f3,eP]
  have fc: ¬ (s a r< ac a b∧ac a b< s b r):=fun ⟨fS,fT⟩↦by
   have gW:=(dm a (o ha) _ dl r).2 fS
   have gX:=(dm b (o hb) _ dl r).1 fT
   have f2:ah P b (-ac a b)- ah P a (-ac a b)≤δ*L/2+2:=by
    linarith only [gW.1,gX.1,eU.1]
   have ek:dCost P a b≤ ah P b (-ac a b)- ah P a (-ac a b):=by
    unfold dCost ac; rw [neg_neg]; exact min_le_left _ _
   linarith only [e0,ek,f2,eP]
  have dF:s a r≠ac a b:=dR a (o ha) a (o ha) b (o hb) D r
  have fa:s b r≠ac a b:=dR b (o hb) a (o ha) b (o hb) D r
  constructor
  ·constructor<;> intro h
   ·rcases lt_or_gt_of_ne fa with h1|h1; exact h1; exact absurd ⟨h,h1⟩ fc
   ·rcases lt_or_gt_of_ne dF with h1|h1; exact h1; exact absurd ⟨h,h1⟩ fb
  ·constructor<;> intro h
   ·rcases lt_or_gt_of_ne fa with h1|h1; exact absurd ⟨h1,h⟩ fb; exact h1
   ·rcases lt_or_gt_of_ne dF with h1|h1; exact absurd ⟨h1,h⟩ fc; exact h1
 have Q:ak S:=fun a ha b hb eq↦hdx a (o ha) b (o hb) eq
 have fd:NonTrilinear (S:Set ℝ²):=fun a ha b hb c hc h1 h2 h3↦
  hnt (o ha) (o hb) (o hc) h1 h2 h3
 have gy: ∀ r:Fin (q+1),
   ∃ e: {p//p∈ S} ≃ Fin (Fintype.card {p//p∈ S}),
    ∀ a b: {p//p∈ S},e a< e b↔aj b.val (s a.val r)< aj a.val (s a.val r):=by
  intro r
  have em: ∀ a∈ S, ∀ b∈ S,a≠b→ aj b (s a r)≠aj a (s a r):=by
   intro a ha b hb D v
   rcases lt_or_gt_of_ne (fun e↦D (Q a ha b hb e)) with g|U
   ·have dF:=dR a (o ha) a (o ha) b (o hb) D r
    rcases lt_or_gt_of_ne dF with h1|h1
    ·exact absurd ((ax g (s a r)).mpr h1) (by rw [v]; exact lt_irrefl _)
    ·exact absurd ((aK g (s a r)).mpr h1) (by rw [v]; exact lt_irrefl _)
   ·have dF:=dR a (o ha) b (o hb) a (o ha) D.symm r
    rcases lt_or_gt_of_ne dF with h1|h1
    ·exact absurd ((ax U (s a r)).mpr h1) (by rw [v]; exact lt_irrefl _)
    ·exact absurd ((aK U (s a r)).mpr h1) (by rw [v]; exact lt_irrefl _)
  have ee: ∀ a∈ S, ∀ b∈ S,a≠b→
    (aj b (s a r)< aj a (s a r)↔aj b (s b r)< aj a (s b r)):=by
   intro a ha b hb D
   rcases lt_or_gt_of_ne (fun e↦D (Q a ha b hb e)) with g|U
   ·rw [ax g,ax g]
    exact (dr r a ha b hb g).1
   ·rw [aK U,aK U]
    exact (dr r b hb a ha U).2.symm
  exact cw (fun a b: {p//p∈ S}↦aj b.val (s a.val r)< aj a.val (s a.val r))
   (fun a↦lt_irrefl _)
   (fun a b c l I↦by
    by_cases eX:a=c
    ·subst eX
     have h1:=(ee a.val a.property b.val b.property (fun e↦lt_irrefl _ (by rw [Subtype.ext e] at l; exact l))).mp l
     exact absurd (h1.trans I) (lt_irrefl _)
    ·exact ce Q fd (fun p↦s p r)
      (fun x hx y hy D↦(em x hx y hy D).symm) ee
      a.property b.property c.property
      (fun e↦lt_irrefl _ (by rw [Subtype.ext e] at l; exact l))
      (fun e↦lt_irrefl _ (by rw [Subtype.ext e] at I; exact I))
      (fun e↦eX (Subtype.ext e)) l I)
   (fun a b D↦by
    have dn:a.val≠b.val:=fun e↦D (Subtype.ext e)
    rcases lt_or_gt_of_ne (em a.val a.property b.val b.property dn) with g|U
    ·exact Or.inl g
    ·right
     rcases lt_or_gt_of_ne (em b.val b.property a.val a.property dn.symm) with gp|f4
     ·exact gp
     ·exact absurd ((ee a.val a.property b.val b.property dn).mpr f4) (not_lt_of_gt U))
 choose ord dh using gy
 have d6: ∀ i j: {p//p∈ S},
   ∃ r:Fin q, ∀ k:Fin (q+1),i≠j→
     ((i.val 0< j.val 0)→(ord k i< ord k j↔k.val≤ r.val))∧
     ((j.val 0< i.val 0)→(ord k j< ord k i↔k.val≤ r.val)):=by
  intro i j
  by_cases D:i=j
  ·exact ⟨⟨0,hq_pos⟩,fun _ h↦absurd D h⟩
  ·have dn:i.val≠j.val:=fun e↦D (Subtype.ext e)
   have fe: ∀ a b: {p//p∈ S},a.val 0< b.val 0→
     ∃ r:Fin q, ∀ k:Fin (q+1),ord k a< ord k b↔k.val≤ r.val:=by
    intro a b l
    let before:=Finset.univ.filter fun k:Fin (q+1)↦s a.val k< ac a.val b.val
    have fm:(0:Fin (q+1))∈ before:=
     Finset.mem_filter.mpr ⟨Finset.mem_univ _,eF a.val (o a.property) a.val (o a.property) b.val (o b.property) (fun e↦by rw [e] at l; exact lt_irrefl _ l)⟩
    obtain ⟨rmax,eE,gF⟩:=exists_max_image before id ⟨0,fm⟩
    have gG:rmax.val< q:=by
     by_contra g3
     have gc:rmax=Fin.last q:=Fin.ext (by have:=rmax.isLt; simp [Fin.last]; omega)
     rw [gc] at eE
     have h1:=(Finset.mem_filter.mp eE).2
     have h2:=eG a.val (o a.property) a.val (o a.property) b.val (o b.property) (fun e↦by rw [e] at l; exact lt_irrefl _ l)
     linarith only [h1,h2]
    refine ⟨⟨rmax.val,gG⟩,fun k↦ ?_⟩
    rw [dh k a b,ax l]
    constructor
    ·intro hk
     exact gF k (Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩)
    ·intro hk
     exact lt_of_le_of_lt (gH a.val (o a.property) hk) (Finset.mem_filter.mp eE).2
   rcases lt_or_gt_of_ne (fun e↦dn (Q i.val i.property j.val j.property e)) with g|U
   ·obtain ⟨r,hr⟩:=fe i j g
    exact ⟨r,fun k _↦⟨fun _↦hr k,fun h↦absurd (lt_trans g h) (lt_irrefl _)⟩⟩
   ·obtain ⟨r,hr⟩:=fe j i U
    exact ⟨r,fun k _↦⟨fun h↦absurd (lt_trans U h) (lt_irrefl _),fun _↦hr k⟩⟩
 let band (i j: {p//p∈ S}):Fin q:=
  if h:i.val 0< j.val 0 then (d6 i j).choose
  else if h':j.val 0< i.val 0 then (d6 j i).choose
  else ⟨0,hq_pos⟩
 have hband_symm: ∀ i j: {p//p∈ S},band i j=band j i:=fun i j↦by
  dsimp only [band]
  by_cases h1:i.val 0< j.val 0
  ·simp only [h1,not_lt_of_gt h1, ↓reduceDIte]
  ·by_cases h2:j.val 0< i.val 0
   ·simp only [h1,h2, ↓reduceDIte]
   ·simp only [h1,h2, ↓reduceDIte]
 have hband_spec: ∀ i j: {p//p∈ S},i≠j→ ∀ k:Fin (q+1),
   i.val 0< j.val 0→(ord k i< ord k j↔k.val≤(band i j).val):=fun i j D k g↦by
  dsimp only [band]; rw [dif_pos g]
  exact ((d6 i j).choose_spec k D).1 g
 let aBud (r:Fin q):ℝ:=
  (S.image (fun i↦X i r.succ)).max' (K.image _)-
  (S.image (fun i↦X i r.castSucc)).min' (K.image _)+2
 let cBud (r:Fin q):ℝ:=
  (S.image (fun i↦u r.succ- X i r.succ)).max' (K.image _)-
  (S.image (fun i↦u r.castSucc- X i r.castSucc)).min' (K.image _)+2
 have ha_nn: ∀ r:Fin q,0≤ aBud r:=fun r↦by
  obtain ⟨i0,dt⟩:=K
  have h1:=min'_le _ _ (mem_image_of_mem (fun i↦X i r.castSucc) dt)
  have h2:=le_max' _ _ (mem_image_of_mem (fun i↦X i r.succ) dt)
  have h3:=(d4 i0 (o dt) r.castSucc r.succ (Nat.le_succ _)).1
  dsimp only [aBud]; linarith only [h1,h2,h3]
 have hc_nn: ∀ r:Fin q,0≤ cBud r:=fun r↦by
  obtain ⟨i0,dt⟩:=K
  have h1:=min'_le _ _ (mem_image_of_mem (fun i↦u r.castSucc- X i r.castSucc) dt)
  have h2:=le_max' _ _ (mem_image_of_mem (fun i↦u r.succ- X i r.succ) dt)
  have h3:=(d4 i0 (o dt) r.castSucc r.succ (Nat.le_succ _)).2
  dsimp only [cBud]; linarith only [h1,h2,h3]
 have eW: ∀ r:Fin q,aBud r+cBud r≤(u r.succ- u r.castSucc)+δ*L+4:=fun r↦by
  obtain ⟨i1,f8,fJ⟩:=Finset.mem_image.mp (max'_mem (S.image fun i↦X i r.succ) (K.image _))
  obtain ⟨i2,f9,fK⟩:=Finset.mem_image.mp (min'_mem (S.image fun i↦X i r.castSucc) (K.image _))
  obtain ⟨i3,ga,fN⟩:=Finset.mem_image.mp (max'_mem (S.image fun i↦u r.succ- X i r.succ) (K.image _))
  obtain ⟨i4,gb,fO⟩:=Finset.mem_image.mp (min'_mem (S.image fun i↦u r.castSucc- X i r.castSucc) (K.image _))
  have dM:=(abs_le.mp (d2 r.succ i1 f8 i3 ga)).2
  have dN:=(abs_le.mp (d2 r.castSucc i4 gb i2 f9)).2
  dsimp only [aBud,cBud]; linarith only [fJ,fK,fN,fO,dM,dN]
 have hbud_le: ∀ r:Fin q,aBud r+cBud r≤ b₀*L:=fun r↦by
  have h1:=eW r
  have h2:=fh r
  have h3:4≤ L:=by linarith only [dB]
  dsimp only [b₀]; linarith only [h1,h2,h3]
 have gQ: ∑ r:Fin q,(aBud r+cBud r)≤ D₀+(q:ℝ)*(δ*L+4):=by
  calc ∑ r:Fin q,(aBud r+cBud r)
      ≤ ∑ r:Fin q,((u r.succ- u r.castSucc)+(δ*L+4)):=
        sum_le_sum fun r _↦by linarith only [eW r]
    _=(∑ r:Fin q,(u r.succ- u r.castSucc))+(q:ℝ)*(δ*L+4):=by
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _=(u (Fin.last q)- u 0)+(q:ℝ)*(δ*L+4):=by
        congr 1
        have gP: ∀ m (hm:m≤ q),
            ∑ r∈ Finset.univ.filter (fun r:Fin q↦r.val< m),(u r.succ- u r.castSucc)=
              u ⟨m,by omega⟩- u 0:=by
          intro m hm
          induction m with
          |zero=> simp
          |succ m ih=>
            have hf:Finset.univ.filter (fun r:Fin q↦r.val< m+1)=
                insert ⟨m,by omega⟩ (Finset.univ.filter (fun r:Fin q↦r.val< m)):=by
              ext r; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]; omega
            have dQ:(⟨m,by omega⟩:Fin q) ∉ Finset.univ.filter (fun r:Fin q↦r.val< m):=by simp
            rw [hf,sum_insert dQ,ih (by omega)]
            change (u ⟨m+1,by omega⟩- u ⟨m,by omega⟩)+(u ⟨m,by omega⟩- u 0)=u ⟨m+1,by omega⟩- u 0
            ring
        have dO:Finset.univ.filter (fun r:Fin q↦r.val< q)=Finset.univ:=by
          ext r; simp [r.isLt]
        have:=gP q le_rfl
        rw [dO] at this
        simpa [Fin.last] using this
    _=D₀+(q:ℝ)*(δ*L+4):=by rw [fi,fg,sub_zero]
 have dU: ∀ (r:Fin q) (a b: {p//p∈ S}),
   a.val 0< b.val 0→ band a b=r→
   ((S.image fun i↦X i r.castSucc).min' (K.image _)- 1≤ ah P a.val (-ac a.val b.val)∧
    ah P b.val (-ac a.val b.val)≤(S.image fun i↦X i r.succ).max' (K.image _)+1)∧
   ((S.image fun i↦u r.castSucc- X i r.castSucc).min' (K.image _)- 1≤ B- ai P b.val (-ac a.val b.val)∧
    B- ai P a.val (-ac a.val b.val)≤(S.image fun i↦u r.succ- X i r.succ).max' (K.image _)+1):=by
  intro r a b l eV
  have D:a≠b:=fun e↦by rw [e] at l; exact lt_irrefl _ l
  have dn:a.val≠b.val:=fun e↦D (Subtype.ext e)
  have dl: ∃ x∈ P, ∃ y∈ P,x≠y∧ac a.val b.val=ac x y:=
   ⟨a.val,o a.property,b.val,o b.property,dn,rfl⟩
  have e6:s a.val r.castSucc< ac a.val b.val:=by
   have h1:=(hband_spec a b D r.castSucc l).mpr (by rw [eV]; exact le_rfl)
   exact (ax l _).mp ((dh r.castSucc a b).mp h1)
  have gf:s b.val r.castSucc< ac a.val b.val:=(dr r.castSucc a.val a.property b.val b.property l).1.mp e6
  have e4:ac a.val b.val< s a.val r.succ:=by
   have h1: ¬ (ord r.succ a< ord r.succ b):=by
    rw [hband_spec a b D r.succ l,eV]; change ¬ (r.val+1≤ r.val); omega
   have h2: ¬ (s a.val r.succ< ac a.val b.val):=fun g↦
    h1 ((dh r.succ a b).mpr ((ax l _).mpr g))
   exact lt_of_le_of_ne (not_lt.mp h2) (dR a.val (o a.property) a.val (o a.property) b.val (o b.property) dn r.succ).symm
  have f7:ac a.val b.val< s b.val r.succ:=(dr r.succ a.val a.property b.val b.property l).2.mp e4
  have fR:=(dm a.val (o a.property) _ dl r.castSucc).2 e6
  have fU:=(dm b.val (o b.property) _ dl r.succ).1 f7
  have fV:=(dm b.val (o b.property) _ dl r.castSucc).2 gf
  have fQ:=(dm a.val (o a.property) _ dl r.succ).1 e4
  have gv:=min'_le _ _ (mem_image_of_mem (fun i↦X i r.castSucc) a.property)
  have gs:=le_max' _ _ (mem_image_of_mem (fun i↦X i r.succ) b.property)
  have gw:=min'_le _ _ (mem_image_of_mem (fun i↦u r.castSucc- X i r.castSucc) b.property)
  have gu:=le_max' _ _ (mem_image_of_mem (fun i↦u r.succ- X i r.succ) a.property)
  exact ⟨⟨by linarith only [fR.1,gv],by linarith only [fU.1,gs]⟩,
      ⟨by linarith only [fV.2,gw],by linarith only [fQ.2,gu]⟩⟩
 have d8: ∀ (a b c: {p//p∈ S}),
   a.val 0< b.val 0→ b.val 0< c.val 0→
   ac a.val b.val< ac b.val c.val→ band a b≤ band b c:=by
  intro a b c l I el
  have ev:a≠b:=fun e↦by rw [e] at l; exact lt_irrefl _ l
  have ew:b≠c:=fun e↦by rw [e] at I; exact lt_irrefl _ I
  let k:Fin (q+1):=(band a b).castSucc
  have ey:ord k a< ord k b:=(hband_spec a b ev k l).mpr le_rfl
  have gJ:s a.val k< ac a.val b.val:=(ax l _).mp ((dh k a b).mp ey)
  have eH:s b.val k< ac a.val b.val:=(dr k a.val a.property b.val b.property l).1.mp gJ
  have gL:s b.val k< ac b.val c.val:=eH.trans el
  have ez:ord k b< ord k c:=(dh k b c).mpr ((ax I _).mpr gL)
  exact (hband_spec b c ew k I).mp ez
 have d7: ∀ (a b c: {p//p∈ S}),
   a.val 0< b.val 0→ b.val 0< c.val 0→
   ac b.val c.val< ac a.val b.val→ band b c≤ band a b:=by
  intro a b c l I el
  have ev:a≠b:=fun e↦by rw [e] at l; exact lt_irrefl _ l
  have ew:b≠c:=fun e↦by rw [e] at I; exact lt_irrefl _ I
  let k:Fin (q+1):=(band b c).castSucc
  have ez:ord k b< ord k c:=(hband_spec b c ew k I).mpr le_rfl
  have eH:s b.val k< ac b.val c.val:=(ax I _).mp ((dh k b c).mp ez)
  have gK:s b.val k< ac a.val b.val:=eH.trans el
  have gI:s a.val k< ac a.val b.val:=(dr k a.val a.property b.val b.property l).1.mpr gK
  have ey:ord k a< ord k b:=(dh k a b).mpr ((ax l _).mpr gI)
  exact (hband_spec a b ev k l).mp ey
 have eY: ∀ (T:Finset {p//p∈ S}),ao (T.image Subtype.val)→
   ∀ a∈ T, ∀ b∈ T, ∀ c∈ T, ∀ d∈ T,
   a.val 0< b.val 0→ b.val 0≤ c.val 0→ c.val 0< d.val 0→
   band a b≤ band c d:=by
  intro T dj
  have eb: ∀ {p₁ p₂ p₃:ℝ²},p₁ 0< p₂ 0→ p₂ 0< p₃ 0→ ad p₁ p₂ p₃<0→
    slope p₂ p₃< slope p₁ p₂:=fun {p₁ p₂ p₃} dX dZ dg↦by
   unfold ad at dg; unfold slope
   have dz:0< p₂ 0- p₁ 0:=sub_pos.mpr dX
   have dA:0< p₃ 0- p₂ 0:=sub_pos.mpr dZ
   rw [div_lt_div_iff₀ dA dz]; linarith only [dg]
  have er: ∀ (n:ℕ) (a b c d: {p//p∈ S}),
    a∈ T→ b∈ T→ c∈ T→ d∈ T→
    a.val 0< b.val 0→ b.val 0≤ c.val 0→ c.val 0< d.val 0→
    (T.filter fun z↦b.val 0< z.val 0∧z.val 0< c.val 0).card≤ n→
    band a b≤ band c d:=by
   intro n
   induction n with
   |zero=>
    intro a b c d ha hb hc hd l I N _
    rcases eq_or_lt_of_le I with v|g
    ·have d9:b=c:=Subtype.ext (Q _ b.property _ c.property v)
     subst d9
     have dw:=eb l N (dj a.val (mem_image_of_mem _ ha) b.val (mem_image_of_mem _ hb)
      d.val (mem_image_of_mem _ hd) l N)
     exact d8 a b d l N (by unfold ac; linarith only [dw])
    ·have h1:=eb l g (dj a.val (mem_image_of_mem _ ha) b.val (mem_image_of_mem _ hb)
      c.val (mem_image_of_mem _ hc) l g)
     have h2:=eb g N (dj b.val (mem_image_of_mem _ hb) c.val (mem_image_of_mem _ hc)
      d.val (mem_image_of_mem _ hd) g N)
     exact (d8 a b c l g (by unfold ac; linarith only [h1])).trans
      (d8 b c d g N (by unfold ac; linarith only [h2]))
   |succ n ih=>
    intro a b c d ha hb hc hd l I N ec
    let mid:=T.filter fun z↦b.val 0< z.val 0∧z.val 0< c.val 0
    by_cases du:mid.Nonempty
    ·obtain ⟨m,hm⟩:=du
     have ⟨dP,dp,et⟩:=Finset.mem_filter.mp hm
     have eJ:(T.filter fun z↦m.val 0< z.val 0∧z.val 0< c.val 0).card≤ n:=by
      have hs:(T.filter fun z↦m.val 0< z.val 0∧z.val 0< c.val 0) ⊂ mid:=
       Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz↦by
         have hf:=Finset.mem_filter.mp hz
         exact Finset.mem_filter.mpr ⟨hf.1,dp.trans hf.2.1,hf.2.2⟩,
         fun he↦by rw [← he] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2.1⟩
      have gq:=card_lt_card hs
      change mid.card≤ n+1 at ec; omega
     have ed:(T.filter fun z↦b.val 0< z.val 0∧z.val 0< b.val 0).card≤ n:=by
      rw [show (T.filter fun z↦b.val 0< z.val 0∧z.val 0< b.val 0)= ∅ by
       ext z; simp only [Finset.mem_filter,notMem_empty,iff_false,not_and]
       intro _ h1 h2; exact lt_irrefl _ (h1.trans h2),card_empty]
      omega
     exact (ih a b b m ha hb hb dP l le_rfl dp ed).trans
      (ih b m c d hb dP hc hd dp et.le N eJ)
    ·rw [not_nonempty_iff_eq_empty] at du
     have fY:(T.filter fun z↦b.val 0< z.val 0∧z.val 0< c.val 0).card=0:=by
      rw [show (T.filter fun z↦b.val 0< z.val 0∧z.val 0< c.val 0)=mid from rfl,du,card_empty]
     exact ih a b c d ha hb hc hd l I N (by omega)
  exact fun a ha b hb c hc d hd l I N↦
   er _ a b c d ha hb hc hd l I N le_rfl
 have eZ: ∀ (T:Finset {p//p∈ S}),aq (T.image Subtype.val)→
   ∀ a∈ T, ∀ b∈ T, ∀ c∈ T, ∀ d∈ T,
   a.val 0< b.val 0→ b.val 0≤ c.val 0→ c.val 0< d.val 0→
   band c d≤ band a b:=by
  intro T dk
  have ej: ∀ {p₁ p₂ p₃:ℝ²},p₁ 0< p₂ 0→ p₂ 0< p₃ 0→0< ad p₁ p₂ p₃→
    slope p₁ p₂< slope p₂ p₃:=fun {p₁ p₂ p₃} dX dZ dg↦by
   unfold ad at dg; unfold slope
   have dz:0< p₂ 0- p₁ 0:=sub_pos.mpr dX
   have dA:0< p₃ 0- p₂ 0:=sub_pos.mpr dZ
   rw [div_lt_div_iff₀ dz dA]; linarith only [dg]
  have er: ∀ (n:ℕ) (a b c d: {p//p∈ S}),
    a∈ T→ b∈ T→ c∈ T→ d∈ T→
    a.val 0< b.val 0→ b.val 0≤ c.val 0→ c.val 0< d.val 0→
    (T.filter fun z↦b.val 0< z.val 0∧z.val 0< c.val 0).card≤ n→
    band c d≤ band a b:=by
   intro n
   induction n with
   |zero=>
    intro a b c d ha hb hc hd l I N _
    rcases eq_or_lt_of_le I with v|g
    ·have d9:b=c:=Subtype.ext (Q _ b.property _ c.property v)
     subst d9
     have dw:=ej l N (dk a.val (mem_image_of_mem _ ha) b.val (mem_image_of_mem _ hb)
      d.val (mem_image_of_mem _ hd) l N)
     exact d7 a b d l N (by unfold ac; linarith only [dw])
    ·have h1:=ej l g (dk a.val (mem_image_of_mem _ ha) b.val (mem_image_of_mem _ hb)
      c.val (mem_image_of_mem _ hc) l g)
     have h2:=ej g N (dk b.val (mem_image_of_mem _ hb) c.val (mem_image_of_mem _ hc)
      d.val (mem_image_of_mem _ hd) g N)
     exact (d7 b c d g N (by unfold ac; linarith only [h2])).trans
      (d7 a b c l g (by unfold ac; linarith only [h1]))
   |succ n ih=>
    intro a b c d ha hb hc hd l I N ec
    let mid:=T.filter fun z↦b.val 0< z.val 0∧z.val 0< c.val 0
    by_cases du:mid.Nonempty
    ·obtain ⟨m,hm⟩:=du
     have ⟨dP,dp,et⟩:=Finset.mem_filter.mp hm
     have eJ:(T.filter fun z↦m.val 0< z.val 0∧z.val 0< c.val 0).card≤ n:=by
      have hs:(T.filter fun z↦m.val 0< z.val 0∧z.val 0< c.val 0) ⊂ mid:=
       Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz↦by
         have hf:=Finset.mem_filter.mp hz
         exact Finset.mem_filter.mpr ⟨hf.1,dp.trans hf.2.1,hf.2.2⟩,
         fun he↦by rw [← he] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2.1⟩
      have gq:=card_lt_card hs
      change mid.card≤ n+1 at ec; omega
     have ed:(T.filter fun z↦b.val 0< z.val 0∧z.val 0< b.val 0).card≤ n:=by
      rw [show (T.filter fun z↦b.val 0< z.val 0∧z.val 0< b.val 0)= ∅ by
       ext z; simp only [Finset.mem_filter,notMem_empty,iff_false,not_and]
       intro _ h1 h2; exact lt_irrefl _ (h1.trans h2),card_empty]
      omega
     exact (ih b m c d hb dP hc hd dp et.le N eJ).trans
      (ih a b b m ha hb hb dP l le_rfl dp ed)
    ·rw [not_nonempty_iff_eq_empty] at du
     have fY:(T.filter fun z↦b.val 0< z.val 0∧z.val 0< c.val 0).card=0:=by
      rw [show (T.filter fun z↦b.val 0< z.val 0∧z.val 0< c.val 0)=mid from rfl,du,card_empty]
     exact ih a b c d ha hb hc hd l I N (by omega)
  exact fun a ha b hb c hc d hd l I N↦
   er _ a b c d ha hb hc hd l I N le_rfl
 have hcap_bud: ∀ (r:Fin q) (T:Finset {p//p∈ S}),
   ao (T.image Subtype.val)→
   ∑ p∈(T×ˢ T).filter (fun p↦p.1.val 0< p.2.val 0∧band p.1 p.2=r∧
    ∀ w∈ T, ¬ (p.1.val 0< w.val 0∧w.val 0< p.2.val 0)),
    dCost P p.1.val p.2.val≤ aBud r:=by
  intro r T dj
  let E:=(T×ˢ T).filter (fun p↦p.1.val 0< p.2.val 0∧band p.1 p.2=r∧
   ∀ w∈ T, ¬ (p.1.val 0< w.val 0∧w.val 0< p.2.val 0))
  by_cases dJ:E.Nonempty
  ·
   let xs:=E.image (fun p↦p.1.val 0)
   have es: ∀ p₁∈ E, ∀ p₂∈ E,p₁.1.val 0=p₂.1.val 0→ p₁=p₂:=by
    intro p₁ h1 p₂ h2 hx
    have dv:p₁.1=p₂.1:=Subtype.ext (Q _ p₁.1.property _ p₂.1.property hx)
    have eg:=(Finset.mem_filter.mp h1).2.2.2
    have eh:=(Finset.mem_filter.mp h2).2.2.2
    have dH:=(Finset.mem_filter.mp h1).2.1
    have dI:=(Finset.mem_filter.mp h2).2.1
    have eB:p₁.2=p₂.2:=by
     rcases lt_trichotomy (p₁.2.val 0) (p₂.2.val 0) with hl|he|hg
     ·exact absurd ⟨by rw [dv] at dH; exact dH,hl⟩ (eh p₁.2 (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2)
     ·exact Subtype.ext (Q _ p₁.2.property _ p₂.2.property he)
     ·exact absurd ⟨by rw [← dv] at dI; exact dI,hg⟩ (eg p₂.2 (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2)
    exact Prod.ext dv eB
   let e:=xs.orderEmbOfFin (rfl:xs.card=xs.card)
   let ep (k:Fin xs.card): {p//p∈ S}× {p//p∈ S}:=
    (Finset.mem_image.mp (orderEmbOfFin_mem xs rfl k)).choose
   have R: ∀ k,ep k∈ E:=fun k↦
    (Finset.mem_image.mp (orderEmbOfFin_mem xs rfl k)).choose_spec.1
   have V: ∀ k,(ep k).1.val 0=e k:=fun k↦
    (Finset.mem_image.mp (orderEmbOfFin_mem xs rfl k)).choose_spec.2
   have eK: ∑ p∈ E,dCost P p.1.val p.2.val=
     ∑ k:Fin xs.card,dCost P (ep k).1.val (ep k).2.val:=
    (sum_bij (fun k _↦ep k) (fun k _↦R k)
     (fun k₁ _ k₂ _ v↦e.injective (by rw [← V k₁, ← V k₂,v]))
     (fun p hp↦by
      obtain ⟨k,hk⟩:p.1.val 0∈ Set.range e:=by
       rw [range_orderEmbOfFin]; exact mem_image_of_mem _ hp
      exact ⟨k,Finset.mem_univ k,es _ (R k) _ hp (by rw [V k,hk])⟩)
     (fun _ _↦rfl)).symm
   rw [eK]
   let lo:=(S.image fun i↦X i r.castSucc).min' (K.image _)- 1
   let hi:=(S.image fun i↦X i r.succ).max' (K.image _)+1
   have dW: ∀ k:ℕ,(hk:k+1< xs.card)→
     ah P (ep ⟨k,by omega⟩).2.val (-ac (ep ⟨k,by omega⟩).1.val (ep ⟨k,by omega⟩).2.val)≤
     ah P (ep ⟨k+1,hk⟩).1.val (-ac (ep ⟨k+1,hk⟩).1.val (ep ⟨k+1,hk⟩).2.val):=by
    intro k hk
    let p₁:=ep ⟨k,by omega⟩
    let p₂:=ep ⟨k+1,hk⟩
    have G:=Finset.mem_filter.mp (R ⟨k,by omega⟩)
    have O:=Finset.mem_filter.mp (R ⟨k+1,hk⟩)
    have eO:p₁.1.val 0< p₂.1.val 0:=by rw [V,V]; exact e.strictMono (by show k< k+1; omega)
    have eA:p₁.2.val 0≤ p₂.1.val 0:=by
     by_contra U; push Not at U
     exact G.2.2.2 p₂.1 (Finset.mem_product.mp O.1).1 ⟨eO,U⟩
    rcases eq_or_lt_of_le eA with v|g
    ·have Y:p₁.2.val=p₂.1.val:=Q _ p₁.2.property _ p₂.1.property v
     have dw:slope p₁.2.val p₂.2.val< slope p₁.1.val p₁.2.val:=by
      have dg:=dj p₁.1.val (mem_image_of_mem Subtype.val (Finset.mem_product.mp G.1).1)
       p₁.2.val (mem_image_of_mem Subtype.val (Finset.mem_product.mp G.1).2)
       p₂.2.val (mem_image_of_mem Subtype.val (Finset.mem_product.mp O.1).2)
       G.2.1 (by rw [Y]; exact O.2.1)
      unfold ad at dg; unfold slope
      have dz:0< p₁.2.val 0- p₁.1.val 0:=sub_pos.mpr G.2.1
      have dA:0< p₂.2.val 0- p₁.2.val 0:=sub_pos.mpr (by rw [Y]; exact O.2.1)
      rw [div_lt_div_iff₀ dA dz]
      linarith only [dg]
     have eD: -ac p₂.1.val p₂.2.val≤ -ac p₁.1.val p₁.2.val:=by
      unfold ac; rw [neg_neg,neg_neg, ← Y]; exact dw.le
     have h:=bc (o p₂.1.property) eD
     rw [Y] at h
     change ah P p₁.2.val (-ac p₁.1.val p₁.2.val)≤ ah P p₂.1.val (-ac p₂.1.val p₂.2.val)
     rw [Y]; exact h
    ·exfalso
     let after:=T.filter fun z↦p₁.2.val 0< z.val 0
     have d5:after.Nonempty:=⟨p₂.1,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp O.1).1,g⟩⟩
     obtain ⟨w,eM,dS⟩:=exists_min_image after (fun z↦z.val 0) d5
     have ⟨dx,dy⟩:=Finset.mem_filter.mp eM
     have eL:w.val 0≤ p₂.1.val 0:=dS p₂.1 (Finset.mem_filter.mpr ⟨(Finset.mem_product.mp O.1).1,g⟩)
     have dM:=eY T dj p₁.1 (Finset.mem_product.mp G.1).1
      p₁.2 (Finset.mem_product.mp G.1).2 p₁.2 (Finset.mem_product.mp G.1).2 w dx G.2.1 le_rfl dy
     have dN:=eY T dj p₁.2 (Finset.mem_product.mp G.1).2
      w dx p₂.1 (Finset.mem_product.mp O.1).1 p₂.2 (Finset.mem_product.mp O.1).2 dy eL O.2.1
     have ea:band p₁.2 w=r:=le_antisymm (dN.trans O.2.2.1.le) (G.2.2.1.symm.le.trans dM)
     have ei: ∀ z∈ T, ¬ (p₁.2.val 0< z.val 0∧z.val 0< w.val 0):=fun z hz ⟨h1,h2⟩↦
      not_lt_of_ge (dS z (Finset.mem_filter.mpr ⟨hz,h1⟩)) h2
     have eu:(p₁.2,w)∈ E:=Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp G.1).2,dx⟩,dy,ea,ei⟩
     have eN:p₁.2.val 0∈ Set.range e:=by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem _ eu
     obtain ⟨m,hm⟩:=eN
     have f5:k< m.val:=by
      have:e ⟨k,by omega⟩< e m:=by rw [← V ⟨k,by omega⟩,hm]; exact G.2.1
      exact e.lt_iff_lt.mp this
     have gr:m.val< k+1:=by
      have:e m< e ⟨k+1,hk⟩:=by rw [hm, ← V ⟨k+1,hk⟩]; exact g
      exact e.lt_iff_lt.mp this
     omega
   have gV:0< xs.card:=(dJ.image _).card_pos
   have _:=dW
   calc ∑ k:Fin xs.card,dCost P (ep k).1.val (ep k).2.val
       ≤ ∑ k:Fin xs.card,(ah P (ep k).2.val (-ac (ep k).1.val (ep k).2.val)-
           ah P (ep k).1.val (-ac (ep k).1.val (ep k).2.val)):=
         sum_le_sum fun k _↦by unfold dCost ac; rw [neg_neg]; exact min_le_left _ _
     _≤ hi- lo:=by
         have eC: ∀ (n:ℕ) (hn:n< xs.card),
             ∑ k∈ Finset.univ.filter (fun k:Fin xs.card↦k.val≤ n),
               (ah P (ep k).2.val (-ac (ep k).1.val (ep k).2.val)-
                ah P (ep k).1.val (-ac (ep k).1.val (ep k).2.val))≤
             ah P (ep ⟨n,hn⟩).2.val (-ac (ep ⟨n,hn⟩).1.val (ep ⟨n,hn⟩).2.val)- lo:=by
           intro n hn
           induction n with
           |zero=>
             have hf:Finset.univ.filter (fun k:Fin xs.card↦k.val≤0)= {⟨0,hn⟩}:=by
               ext k; simp [Fin.ext_iff]
             rw [hf,sum_singleton]
             have dq:=(dU r (ep ⟨0,hn⟩).1 (ep ⟨0,hn⟩).2
               (Finset.mem_filter.mp (R ⟨0,hn⟩)).2.1
               (Finset.mem_filter.mp (R ⟨0,hn⟩)).2.2.1).1
             linarith only [dq.1]
           |succ n ih=>
             have hf:Finset.univ.filter (fun k:Fin xs.card↦k.val≤ n+1)=
                 insert ⟨n+1,hn⟩ (Finset.univ.filter (fun k:Fin xs.card↦k.val≤ n)):=by
               ext k; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]; omega
             have dQ:(⟨n+1,hn⟩:Fin xs.card) ∉ Finset.univ.filter (fun k:Fin xs.card↦k.val≤ n):=by simp
             rw [hf,sum_insert dQ]
             have h1:=ih (by omega)
             have h2:=dW n hn
             linarith only [h1,h2]
         have dL:=eC (xs.card- 1) (by omega)
         have dO:Finset.univ.filter (fun k:Fin xs.card↦k.val≤ xs.card- 1)=Finset.univ:=by
           ext k; simp; omega
         rw [dO] at dL
         have dq:=(dU r (ep ⟨xs.card- 1,by omega⟩).1 (ep ⟨xs.card- 1,by omega⟩).2
           (Finset.mem_filter.mp (R ⟨xs.card- 1,by omega⟩)).2.1
           (Finset.mem_filter.mp (R ⟨xs.card- 1,by omega⟩)).2.2.1).1
         linarith only [dL,dq.2]
     _=aBud r:=by dsimp only [lo,hi,aBud]; ring
  ·change ∑ p∈ E,dCost P p.1.val p.2.val≤ aBud r
   rw [not_nonempty_iff_eq_empty.mp dJ,sum_empty]; exact ha_nn r
 have hcup_bud: ∀ (r:Fin q) (T:Finset {p//p∈ S}),
   aq (T.image Subtype.val)→
   ∑ p∈(T×ˢ T).filter (fun p↦p.1.val 0< p.2.val 0∧band p.1 p.2=r∧
    ∀ w∈ T, ¬ (p.1.val 0< w.val 0∧w.val 0< p.2.val 0)),
    dCost P p.1.val p.2.val≤ cBud r:=by
  intro r T dk
  let E:=(T×ˢ T).filter (fun p↦p.1.val 0< p.2.val 0∧band p.1 p.2=r∧
   ∀ w∈ T, ¬ (p.1.val 0< w.val 0∧w.val 0< p.2.val 0))
  by_cases dJ:E.Nonempty
  ·let xs:=E.image (fun p↦p.1.val 0)
   have es: ∀ p₁∈ E, ∀ p₂∈ E,p₁.1.val 0=p₂.1.val 0→ p₁=p₂:=by
    intro p₁ h1 p₂ h2 hx
    have dv:p₁.1=p₂.1:=Subtype.ext (Q _ p₁.1.property _ p₂.1.property hx)
    have eg:=(Finset.mem_filter.mp h1).2.2.2
    have eh:=(Finset.mem_filter.mp h2).2.2.2
    have dH:=(Finset.mem_filter.mp h1).2.1
    have dI:=(Finset.mem_filter.mp h2).2.1
    have eB:p₁.2=p₂.2:=by
     rcases lt_trichotomy (p₁.2.val 0) (p₂.2.val 0) with hl|he|hg
     ·exact absurd ⟨by rw [dv] at dH; exact dH,hl⟩ (eh p₁.2 (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2)
     ·exact Subtype.ext (Q _ p₁.2.property _ p₂.2.property he)
     ·exact absurd ⟨by rw [← dv] at dI; exact dI,hg⟩ (eg p₂.2 (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2)
    exact Prod.ext dv eB
   let e:=xs.orderEmbOfFin (rfl:xs.card=xs.card)
   let ep (k:Fin xs.card): {p//p∈ S}× {p//p∈ S}:=
    (Finset.mem_image.mp (orderEmbOfFin_mem xs rfl k)).choose
   have R: ∀ k,ep k∈ E:=fun k↦
    (Finset.mem_image.mp (orderEmbOfFin_mem xs rfl k)).choose_spec.1
   have V: ∀ k,(ep k).1.val 0=e k:=fun k↦
    (Finset.mem_image.mp (orderEmbOfFin_mem xs rfl k)).choose_spec.2
   have eK: ∑ p∈ E,dCost P p.1.val p.2.val=
     ∑ k:Fin xs.card,dCost P (ep k).1.val (ep k).2.val:=
    (sum_bij (fun k _↦ep k) (fun k _↦R k)
     (fun k₁ _ k₂ _ v↦e.injective (by rw [← V k₁, ← V k₂,v]))
     (fun p hp↦by
      obtain ⟨k,hk⟩:p.1.val 0∈ Set.range e:=by
       rw [range_orderEmbOfFin]; exact mem_image_of_mem _ hp
      exact ⟨k,Finset.mem_univ k,es _ (R k) _ hp (by rw [V k,hk])⟩)
     (fun _ _↦rfl)).symm
   rw [eK]
   let lo:=(S.image fun i↦u r.castSucc- X i r.castSucc).min' (K.image _)- 1
   let hi:=(S.image fun i↦u r.succ- X i r.succ).max' (K.image _)+1
   have dW: ∀ k:ℕ,(hk:k+1< xs.card)→
     (B- ai P (ep ⟨k+1,hk⟩).1.val (-ac (ep ⟨k+1,hk⟩).1.val (ep ⟨k+1,hk⟩).2.val))≤
     (B- ai P (ep ⟨k,by omega⟩).2.val (-ac (ep ⟨k,by omega⟩).1.val (ep ⟨k,by omega⟩).2.val)):=by
    intro k hk
    let p₁:=ep ⟨k,by omega⟩
    let p₂:=ep ⟨k+1,hk⟩
    have G:=Finset.mem_filter.mp (R ⟨k,by omega⟩)
    have O:=Finset.mem_filter.mp (R ⟨k+1,hk⟩)
    have eO:p₁.1.val 0< p₂.1.val 0:=by rw [V,V]; exact e.strictMono (by show k< k+1; omega)
    have eA:p₁.2.val 0≤ p₂.1.val 0:=by
     by_contra U; push Not at U
     exact G.2.2.2 p₂.1 (Finset.mem_product.mp O.1).1 ⟨eO,U⟩
    rcases eq_or_lt_of_le eA with v|g
    ·have Y:p₁.2.val=p₂.1.val:=Q _ p₁.2.property _ p₂.1.property v
     have dw:slope p₁.1.val p₁.2.val< slope p₁.2.val p₂.2.val:=by
      have dg:=dk p₁.1.val (mem_image_of_mem Subtype.val (Finset.mem_product.mp G.1).1)
       p₁.2.val (mem_image_of_mem Subtype.val (Finset.mem_product.mp G.1).2)
       p₂.2.val (mem_image_of_mem Subtype.val (Finset.mem_product.mp O.1).2)
       G.2.1 (by rw [Y]; exact O.2.1)
      unfold ad at dg; unfold slope
      have dz:0< p₁.2.val 0- p₁.1.val 0:=sub_pos.mpr G.2.1
      have dA:0< p₂.2.val 0- p₁.2.val 0:=sub_pos.mpr (by rw [Y]; exact O.2.1)
      rw [div_lt_div_iff₀ dz dA]
      linarith only [dg]
     have eD: -ac p₁.1.val p₁.2.val≤ -ac p₂.1.val p₂.2.val:=by
      unfold ac; rw [neg_neg,neg_neg, ← Y]; exact dw.le
     have h:=be (o p₂.1.property) eD
     rw [Y] at h
     change B- ai P p₂.1.val (-ac p₂.1.val p₂.2.val)≤ B- ai P p₁.2.val (-ac p₁.1.val p₁.2.val)
     rw [Y]; linarith only [h]
    ·exfalso
     let after:=T.filter fun z↦p₁.2.val 0< z.val 0
     have d5:after.Nonempty:=⟨p₂.1,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp O.1).1,g⟩⟩
     obtain ⟨w,eM,dS⟩:=exists_min_image after (fun z↦z.val 0) d5
     have ⟨dx,dy⟩:=Finset.mem_filter.mp eM
     have eL:w.val 0≤ p₂.1.val 0:=dS p₂.1 (Finset.mem_filter.mpr ⟨(Finset.mem_product.mp O.1).1,g⟩)
     have dM:=eZ T dk p₁.1 (Finset.mem_product.mp G.1).1
      p₁.2 (Finset.mem_product.mp G.1).2 p₁.2 (Finset.mem_product.mp G.1).2 w dx G.2.1 le_rfl dy
     have dN:=eZ T dk p₁.2 (Finset.mem_product.mp G.1).2
      w dx p₂.1 (Finset.mem_product.mp O.1).1 p₂.2 (Finset.mem_product.mp O.1).2 dy eL O.2.1
     have ea:band p₁.2 w=r:=le_antisymm (dM.trans G.2.2.1.le) (O.2.2.1.symm.le.trans dN)
     have ei: ∀ z∈ T, ¬ (p₁.2.val 0< z.val 0∧z.val 0< w.val 0):=fun z hz ⟨h1,h2⟩↦
      not_lt_of_ge (dS z (Finset.mem_filter.mpr ⟨hz,h1⟩)) h2
     have eu:(p₁.2,w)∈ E:=Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp G.1).2,dx⟩,dy,ea,ei⟩
     have eN:p₁.2.val 0∈ Set.range e:=by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem _ eu
     obtain ⟨m,hm⟩:=eN
     have f5:k< m.val:=by
      have:e ⟨k,by omega⟩< e m:=by rw [← V ⟨k,by omega⟩,hm]; exact G.2.1
      exact e.lt_iff_lt.mp this
     have gr:m.val< k+1:=by
      have:e m< e ⟨k+1,hk⟩:=by rw [hm, ← V ⟨k+1,hk⟩]; exact g
      exact e.lt_iff_lt.mp this
     omega
   have gV:0< xs.card:=(dJ.image _).card_pos
   calc ∑ k:Fin xs.card,dCost P (ep k).1.val (ep k).2.val
       ≤ ∑ k:Fin xs.card,((B- ai P (ep k).1.val (-ac (ep k).1.val (ep k).2.val))-
           (B- ai P (ep k).2.val (-ac (ep k).1.val (ep k).2.val))):=
         sum_le_sum fun k _↦by
           unfold dCost ac; rw [neg_neg]
           have:=min_le_right (ah P (ep k).2.val (slope (ep k).1.val (ep k).2.val)-
             ah P (ep k).1.val (slope (ep k).1.val (ep k).2.val))
             (ai P (ep k).2.val (slope (ep k).1.val (ep k).2.val)-
             ai P (ep k).1.val (slope (ep k).1.val (ep k).2.val))
           linarith only [this]
     _≤ hi- lo:=by
         have eC: ∀ (n:ℕ) (hn:n< xs.card),
             ∑ k∈ Finset.univ.filter (fun k:Fin xs.card↦k.val≤ n),
               ((B- ai P (ep k).1.val (-ac (ep k).1.val (ep k).2.val))-
                (B- ai P (ep k).2.val (-ac (ep k).1.val (ep k).2.val)))≤
             hi- (B- ai P (ep ⟨n,hn⟩).2.val (-ac (ep ⟨n,hn⟩).1.val (ep ⟨n,hn⟩).2.val)):=by
           intro n hn
           induction n with
           |zero=>
             have hf:Finset.univ.filter (fun k:Fin xs.card↦k.val≤0)= {⟨0,hn⟩}:=by
               ext k; simp [Fin.ext_iff]
             rw [hf,sum_singleton]
             have dq:=(dU r (ep ⟨0,hn⟩).1 (ep ⟨0,hn⟩).2
               (Finset.mem_filter.mp (R ⟨0,hn⟩)).2.1
               (Finset.mem_filter.mp (R ⟨0,hn⟩)).2.2.1).2
             linarith only [dq.2]
           |succ n ih=>
             have hf:Finset.univ.filter (fun k:Fin xs.card↦k.val≤ n+1)=
                 insert ⟨n+1,hn⟩ (Finset.univ.filter (fun k:Fin xs.card↦k.val≤ n)):=by
               ext k; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]; omega
             have dQ:(⟨n+1,hn⟩:Fin xs.card) ∉ Finset.univ.filter (fun k:Fin xs.card↦k.val≤ n):=by simp
             rw [hf,sum_insert dQ]
             have h1:=ih (by omega)
             have h2:=dW n hn
             linarith only [h1,h2]
         have dL:=eC (xs.card- 1) (by omega)
         have dO:Finset.univ.filter (fun k:Fin xs.card↦k.val≤ xs.card- 1)=Finset.univ:=by
           ext k; simp; omega
         rw [dO] at dL
         have dq:=(dU r (ep ⟨xs.card- 1,by omega⟩).1 (ep ⟨xs.card- 1,by omega⟩).2
           (Finset.mem_filter.mp (R ⟨xs.card- 1,by omega⟩)).2.1
           (Finset.mem_filter.mp (R ⟨xs.card- 1,by omega⟩)).2.2.1).2
         linarith only [dL,dq.1]
     _=cBud r:=by dsimp only [lo,hi,cBud]; ring
  ·change ∑ p∈ E,dCost P p.1.val p.2.val≤ cBud r
   rw [not_nonempty_iff_eq_empty.mp dJ,sum_empty]; exact hc_nn r
 have hband_height: ∀ (r:Fin q) (C:Finset {p//p∈ S}),
   (∀ i∈ C, ∀ j∈ C,i≠j→ band i j=r)→ C.card≤ H:=
  cB o hdx hnt hδ_pos fl (le_max_right _ _) band aBud cBud
   ha_nn hc_nn hbud_le (fun a ha b hb g↦dV a (di ha) b (di hb) g)
   hcap_bud hcup_bud
 have fZ: ∀ (j: {p//p∈ S}) (h:ℝ),
   ((Finset.univ.filter (fun i: {p//p∈ S}↦i.val 0< j.val 0∧
     (if i.val 0< j.val 0 then dCost P i.val j.val else dCost P j.val i.val)< h)).card:ℝ)≤
   Q₀*(1+L)^Q₀*(2:ℝ)^h:=
  cC o hdx hnt hL_pos d0 dT rfl
   (le_trans (le_max_left _ _) (le_max_right _ _))
   (le_trans (le_max_right _ _) (le_max_right _ _))
 letI:Nonempty {p//p∈ S}:=K.to_subtype
 refine ⟨S,o,K, {
  pos:=Subtype.val
  hpos_inj:=Subtype.val_injective
  hdx:=fun i j D eq↦D (Subtype.ext (Q i.val i.property j.val j.property eq))
  hnt:=fun a ha b hb c hc h1 h2 h3↦by
   obtain ⟨x,rfl⟩:=ha; obtain ⟨y,rfl⟩:=hb; obtain ⟨z,rfl⟩:=hc
   exact fd x.property y.property z.property h1 h2 h3
  L:=L
  hL_pos:=hL_pos
  γ:=γ
  hγ_pos:=hγ_pos
  hγ_le:=by
   have fE:0≤ M₀/b*logb 2 (2*b/δ+4):=
    mul_nonneg (div_nonneg (by linarith only [W]) (by linarith only [hb])) e7.le
   linarith only [fk,hδ_pos,fE]
  n_lo:=by rw [Fintype.card_coe]; exact eS
  n_hi:=by
   rw [Fintype.card_coe, ← dE]
   exact_mod_cast card_le_card o
  δ:=δ
  hδ_pos:=hδ_pos
  b₀:=b₀
  hb₀_pos:=by dsimp only [b₀]; linarith only [hb,hδ_pos]
  Q₀:=Q₀
  hQ₀_pos:=by dsimp only [Q₀]; linarith only [le_max_right M₀ 2,le_max_right (M₀/b+2) (max M₀ 2)]
  H:=H
  hH:=le_max_left _ _
  q:=q
  hq_pos:=hq_pos
  hq_le:=gD
  ord:=ord
  hord_start:=fun i j↦by
   rw [dh 0 i j]
   constructor
   ·intro g
    rcases lt_trichotomy (i.val 0) (j.val 0) with h|h|h
    ·exact h
    ·have v:i=j:=Subtype.ext (Q _ i.property _ j.property h)
     rw [v] at g; exact absurd g (lt_irrefl _)
    ·have h1:=eF i.val (o i.property) j.val (o j.property) i.val (o i.property)
      (fun e↦by rw [e] at h; exact lt_irrefl _ h)
     have h2:=(ax h (s i.val 0)).mpr h1
     linarith only [g,h2]
   ·intro g
    have h1:=eF i.val (o i.property) i.val (o i.property) j.val (o j.property)
     (fun e↦by rw [e] at g; exact lt_irrefl _ g)
    exact (ax g (s i.val 0)).mpr h1
  hord_end:=fun i j↦by
   rw [dh (Fin.last q) i j]
   constructor
   ·intro g
    rcases lt_trichotomy (j.val 0) (i.val 0) with h|h|h
    ·exact h
    ·have v:i=j:=Subtype.ext (Q _ i.property _ j.property h.symm)
     rw [v] at g; exact absurd g (lt_irrefl _)
    ·have h1:=eG i.val (o i.property) i.val (o i.property) j.val (o j.property)
      (fun e↦by rw [e] at h; exact lt_irrefl _ h)
     have h2:=(aK h (s i.val (Fin.last q))).mpr h1
     linarith only [g,h2]
   ·intro g
    have h1:=eG i.val (o i.property) j.val (o j.property) i.val (o i.property)
     (fun e↦by rw [e] at g; exact lt_irrefl _ g)
    exact (aK g (s i.val (Fin.last q))).mpr h1
  band:=band
  hband_symm:=hband_symm
  hband_spec:=hband_spec
  hband_height:=hband_height
  dCost:=fun i j↦if i.val 0< j.val 0 then dCost P i.val j.val else dCost P j.val i.val
  hdCost_symm:=fun i j↦by
   by_cases h1:i.val 0< j.val 0
   ·simp [h1,not_lt_of_gt h1]
   ·by_cases h2:j.val 0< i.val 0
    ·simp [h1,h2]
    ·have v:i=j:=Subtype.ext (Q _ i.property _ j.property (le_antisymm (not_lt.mp h2) (not_lt.mp h1)))
     subst v; simp
  hdCost_ge:=fun i j D↦by
   by_cases h1:i.val 0< j.val 0
   ·simp only [h1, ↓reduceIte]; exact (dV i.val (di i.property) j.val (di j.property) h1).le
   ·have h2:j.val 0< i.val 0:=lt_of_le_of_ne (not_lt.mp h1) (fun e↦D (Subtype.ext (Q _ i.property _ j.property e.symm)))
    simp only [h1, ↓reduceIte]; exact (dV j.val (di j.property) i.val (di i.property) h2).le
  hdCost_count:=fZ
  aBud:=aBud
  cBud:=cBud
  ha_nn:=ha_nn
  hc_nn:=hc_nn
  hbud_le:=hbud_le
  hcap_bud:=fun r T dj↦by
   rw [sum_congr rfl fun p hp↦if_pos (Finset.mem_filter.mp hp).2.1]
   exact hcap_bud r T dj
  hcup_bud:=fun r T dk↦by
   rw [sum_congr rfl fun p hp↦if_pos (Finset.mem_filter.mp hp).2.1]
   exact hcup_bud r T dk
  hsep:=cD Q s ord dh dr
 },rfl,rfl,rfl,rfl,rfl,rfl,rfl,gQ⟩
end Erdos838
end
section
open Real Finset
open scoped BigOperators EuclideanGeometry
open EuclideanGeometry Erdos838 Filter
open J.RefProcess
namespace J.RandomTreeMain
lemma cd {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (RD:RestrictionData ι) (P:Finset ι) {M ε:ℝ}
  (h: ∀ x∈ P, ∀ d:ℝ,
   ((P.filter fun y↦(RD.pos x) 0<(RD.pos y) 0∧RD.dCost x y≤ d).card:ℝ)≤
    (2:ℝ)^((M/RD.L)*d+18*ε*M))
  (k:ℕ) (q:Fin k→ℕ):
  let valid (c:Fin (k+1)→ι):Prop:=
   (∀ i,c i∈ P)∧
   (∀ i:Fin k,(RD.pos (c i.castSucc)) 0<(RD.pos (c i.succ)) 0∧
    RD.dCost (c i.castSucc) (c i.succ)≤(q i:ℝ)*ε*RD.L)
  ((Finset.univ.filter (by classical exact valid)).card:ℝ)≤
   (P.card:ℝ)*(2:ℝ)^(∑ i:Fin k,((M/RD.L)*((q i:ℝ)*ε*RD.L)+18*ε*M)):=by
 classical
 induction k with
 |zero=>
  intro valid
  simp only [univ_eq_empty,sum_empty,rpow_zero,mul_one]
  have l:(Finset.univ.filter valid).card≤ P.card:=by
   refine card_le_card_of_injOn (fun c↦c 0)
    (fun c hc↦(Finset.mem_filter.mp hc).2.1 0)
    (fun c₁ _ c₂ _ a↦funext fun i↦by fin_cases i; exact a)
  exact_mod_cast l
 |succ k ih=>
  intro valid
  let q':Fin k→ℕ:=fun i↦q i.castSucc
  let valid' (c:Fin (k+1)→ι):Prop:=
   (∀ i,c i∈ P)∧
   (∀ i:Fin k,(RD.pos (c i.castSucc)) 0<(RD.pos (c i.succ)) 0∧
    RD.dCost (c i.castSucc) (c i.succ)≤(q' i:ℝ)*ε*RD.L)
  let extSet (c:Fin (k+1)→ι):Finset ι:=
   P.filter fun y↦(RD.pos (c (Fin.last k))) 0<(RD.pos y) 0∧
    RD.dCost (c (Fin.last k)) y≤(q (Fin.last k):ℝ)*ε*RD.L
  have m:(Finset.univ.filter valid).card≤
    ∑ c∈ Finset.univ.filter valid',(extSet c).card:=by
   rw [← card_sigma]
   refine card_le_card_of_injOn
    (fun c↦⟨fun i↦c i.castSucc,c (Fin.last (k+1))⟩)
    (fun c hc↦by
     obtain ⟨e,g⟩:=(Finset.mem_filter.mp hc).2
     refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun i↦e i.castSucc,fun i↦g i.castSucc⟩⟩,
      Finset.mem_filter.mpr ⟨e _,g (Fin.last k)⟩⟩)
    (fun c₁ _ c₂ _ a↦by
     have h1:(fun i:Fin (k+1)↦c₁ i.castSucc)=(fun i↦c₂ i.castSucc):=
      congrArg Sigma.fst a
     have h2:c₁ (Fin.last (k+1))=c₂ (Fin.last (k+1)):=by
      have:=congrArg Sigma.snd a; simpa using this
     funext i
     refine Fin.lastCases h2 (fun j↦congrFun h1 j) i)
  have o:((∑ c∈ Finset.univ.filter valid',(extSet c).card:ℕ):ℝ)≤
    ((Finset.univ.filter valid').card:ℝ)*
     (2:ℝ)^((M/RD.L)*((q (Fin.last k):ℝ)*ε*RD.L)+18*ε*M):=by
   push_cast
   calc ∑ c∈ Finset.univ.filter valid',((extSet c).card:ℝ)
       ≤ ∑ _c∈ Finset.univ.filter valid',
           (2:ℝ)^((M/RD.L)*((q (Fin.last k):ℝ)*ε*RD.L)+18*ε*M):=
         sum_le_sum fun c hc↦h (c (Fin.last k)) ((Finset.mem_filter.mp hc).2.1 _) _
     _=_:=by rw [sum_const,nsmul_eq_mul]
  calc ((Finset.univ.filter valid).card:ℝ)
      ≤((∑ c∈ Finset.univ.filter valid',(extSet c).card:ℕ):ℝ):=by exact_mod_cast m
    _≤((Finset.univ.filter valid').card:ℝ)*
          (2:ℝ)^((M/RD.L)*((q (Fin.last k):ℝ)*ε*RD.L)+18*ε*M):=o
    _≤((P.card:ℝ)*(2:ℝ)^(∑ i:Fin k,((M/RD.L)*((q' i:ℝ)*ε*RD.L)+18*ε*M)))*
          (2:ℝ)^((M/RD.L)*((q (Fin.last k):ℝ)*ε*RD.L)+18*ε*M):=
        mul_le_mul_of_nonneg_right (ih q') (by positivity)
    _=(P.card:ℝ)*(2:ℝ)^(∑ i:Fin (k+1),((M/RD.L)*((q i:ℝ)*ε*RD.L)+18*ε*M)):=by
        rw [mul_assoc, ← rpow_add (by norm_num:(0:ℝ)<2),Fin.sum_univ_castSucc]
lemma bF {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (RD:RestrictionData ι) (P:Finset ι) {M ε B_sel:ℝ}
  (I:0< M) (g:0<ε) (dz:0≤ B_sel)
  (W: ∀ x∈ P, ∀ K:ℝ,
   ((P.filter fun y↦(RD.pos x) 0<(RD.pos y) 0∧RD.dCost x y≤ K).card:ℝ)≤
    (2:ℝ)^((M/RD.L)*K+18*ε*M))
  (pred:Finset ℝ² → Prop)
  (dr: ∀ S:Finset ι,S⊆ P→ pred (S.image RD.pos)→
   ∑ p∈(S×ˢ S).filter (fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧
    ∀ w∈ S, ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)),
    RD.dCost p.1 p.2≤ B_sel)
  (U: ∀ S:Finset ι,S⊆ P→ pred (S.image RD.pos)→
   ∀ p∈(S×ˢ S).filter (fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧
    ∀ w∈ S, ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)),
    RD.dCost p.1 p.2≤ RD.b₀*RD.L):
  let k_max:ℕ:= ⌊B_sel/(RD.δ*RD.L)⌋₊
  let Q_max:ℕ:= ⌈RD.b₀/ε⌉₊
  open scoped Classical in
  (((P.image RD.pos).powerset.filter (fun T↦T.Nonempty∧pred T)).card:ℝ)≤
   (k_max+1:ℝ)*(Q_max:ℝ)^k_max*(P.card:ℝ)*
    (2:ℝ)^((M/RD.L)*B_sel+19*(k_max:ℝ)*ε*M):=by
 classical
 intro k_max Q_max
 set target:=(P.image RD.pos).powerset.filter fun T:Finset ℝ² ↦T.Nonempty∧pred T
 let profSet (k:ℕ):Finset (Fin k→ℕ):=
  (Fintype.piFinset fun _:Fin k↦Icc 1 Q_max).filter
   fun q↦ ∑ i:Fin k,((q i:ℝ)- 1)*ε*RD.L≤ B_sel
 let chainSet (k:ℕ) (q:Fin k→ℕ):Finset (Fin (k+1)→ι):=
  Finset.univ.filter fun c↦
   (∀ i,c i∈ P)∧
   (∀ i:Fin k,(RD.pos (c i.castSucc)) 0<(RD.pos (c i.succ)) 0∧
    RD.dCost (c i.castSucc) (c i.succ)≤(q i:ℝ)*ε*RD.L)
 let totalSet:=(Finset.range (k_max+1)).sigma fun k↦(profSet k).sigma fun q↦chainSet k q
 have dh:target.card≤ totalSet.card:=by
  rw [← card_attach]
  let encode (Th: {T//T∈ target}):Σ k:ℕ,Σ _q:Fin k→ℕ,Fin (k+1)→ι:=
   let T:=Th.1
   let hT:=Th.2
   let S:Finset ι:=P.filter fun x↦RD.pos x∈ T
   have D:S.Nonempty:=by
    obtain ⟨z,hz⟩:=(Finset.mem_filter.mp hT).2.1
    obtain ⟨x,h,rfl⟩:=Finset.mem_image.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hz)
    exact ⟨x,Finset.mem_filter.mpr ⟨h,hz⟩⟩
   let xs:Finset ℝ:=S.image fun x↦(RD.pos x) 0
   have dy:0< xs.card:=(D.image _).card_pos
   let k:ℕ:=xs.card- 1
   let c:Fin (k+1)→ι:=fun i↦
    Classical.choose (Finset.mem_image.mp (xs.orderEmbOfFin_mem rfl ⟨i.val,by omega⟩))
   let q:Fin k→ℕ:=fun i↦ ⌈RD.dCost (c i.castSucc) (c i.succ)/(ε*RD.L)⌉₊
   ⟨k,q,c⟩
  refine card_le_card_of_injOn encode ?_ ?_
  ·rintro ⟨T,hT⟩ _
   dsimp only [encode]
   set S:Finset ι:=P.filter fun x↦RD.pos x∈ T
   have C:S⊆ P:=filter_subset _ _
   have J:S.image RD.pos=T:=by
    ext z; simp only [Finset.mem_image,S,Finset.mem_filter]
    constructor
    ·rintro ⟨x,⟨_,dw⟩,rfl⟩; exact dw
    ·intro Q
     obtain ⟨x,h,rfl⟩:=Finset.mem_image.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 Q)
     exact ⟨x,⟨h,Q⟩,rfl⟩
   have D:S.Nonempty:=by
    obtain ⟨z,hz⟩:=(Finset.mem_filter.mp hT).2.1
    obtain ⟨x,h,rfl⟩:=Finset.mem_image.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hz)
    exact ⟨x,Finset.mem_filter.mpr ⟨h,hz⟩⟩
   set xs:Finset ℝ:=S.image fun x↦(RD.pos x) 0
   set e:Fin xs.card ↪o ℝ:=xs.orderEmbOfFin rfl
   set k:ℕ:=xs.card- 1
   have dF:k+1=xs.card:=by
    have:0< xs.card:=(D.image _).card_pos; omega
   set c:Fin (k+1)→ι:=fun i↦
    Classical.choose (Finset.mem_image.mp (xs.orderEmbOfFin_mem rfl ⟨i.val,by omega⟩))
   have E: ∀ i,c i∈ S:=fun i↦
    (Classical.choose_spec (Finset.mem_image.mp (xs.orderEmbOfFin_mem rfl ⟨i.val,by omega⟩))).1
   have l: ∀ i,(RD.pos (c i)) 0=e ⟨i.val,by omega⟩:=fun i↦
    (Classical.choose_spec (Finset.mem_image.mp (xs.orderEmbOfFin_mem rfl ⟨i.val,by omega⟩))).2
   have v: ∀ i:Fin k,(c i.castSucc,c i.succ)∈
     (S×ˢ S).filter (fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧
      ∀ w∈ S, ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)):=by
    intro i
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨E _,E _⟩, ?_, ?_⟩
    ·have h1:=l i.castSucc
     have h2:=l i.succ
     rw [h1,h2]
     exact e.strictMono (show (⟨i.val,by omega⟩:Fin xs.card)<⟨i.val+1,by omega⟩ by
      change i.val< i.val+1; omega)
    ·intro w hw ⟨h1,h2⟩
     have du:(RD.pos w) 0∈ Set.range e:=by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem _ hw
     obtain ⟨m,hm⟩:=du
     have dC:i.val< m.val:=e.lt_iff_lt.mp<|
      calc e ⟨i.val,by omega⟩=(RD.pos (c i.castSucc)) 0:=(l i.castSucc).symm
        _<(RD.pos w) 0:=h1
        _=e m:=hm.symm
     have dD:m.val< i.val+1:=e.lt_iff_lt.mp<|
      calc e m=(RD.pos w) 0:=hm
        _<(RD.pos (c i.succ)) 0:=h2
        _=e ⟨i.val+1,by omega⟩:=l i.succ
     omega
   have O: ∑ i:Fin k,RD.dCost (c i.castSucc) (c i.succ)≤ B_sel:=by
    calc ∑ i:Fin k,RD.dCost (c i.castSucc) (c i.succ)
        = ∑ p∈ Finset.univ.image (fun i:Fin k↦(c i.castSucc,c i.succ)),RD.dCost p.1 p.2:=by
          rw [sum_image]
          intro i _ j _ d
          have h1:c i.castSucc=c j.castSucc:=congrArg Prod.fst d
          have dv:e ⟨i.val,by omega⟩=e ⟨j.val,by omega⟩:=by
            have hi:(RD.pos (c i.castSucc)) 0=e ⟨i.val,by omega⟩:=l i.castSucc
            have hj:(RD.pos (c j.castSucc)) 0=e ⟨j.val,by omega⟩:=l j.castSucc
            calc e ⟨i.val,by omega⟩=(RD.pos (c i.castSucc)) 0:=hi.symm
              _=(RD.pos (c j.castSucc)) 0:=by rw [h1]
              _=e ⟨j.val,by omega⟩:=hj
          exact Fin.ext (by simpa using congrArg Fin.val (e.injective dv))
      _≤ ∑ p∈(S×ˢ S).filter (fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧
            ∀ w∈ S, ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)),
            RD.dCost p.1 p.2:=by
          refine sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro p hp
            obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
            exact v i
          · intro p hp _
            have G:p.1≠p.2:=fun e↦by
              have:=(Finset.mem_filter.mp hp).2.1; rw [e] at this; exact lt_irrefl _ this
            exact (mul_pos RD.hδ_pos RD.hL_pos).le.trans (RD.hdCost_ge _ _ G)
      _≤ B_sel:=dr S C (J.symm ▸ (Finset.mem_filter.mp hT).2.2)
   have dt:(k:ℝ)*(RD.δ*RD.L)≤ ∑ i:Fin k,RD.dCost (c i.castSucc) (c i.succ):=by
    calc (k:ℝ)*(RD.δ*RD.L)= ∑ _i:Fin k,RD.δ*RD.L:=by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _≤ ∑ i:Fin k,RD.dCost (c i.castSucc) (c i.succ):=
          sum_le_sum fun i _↦RD.hdCost_ge _ _ fun d↦by
            have:=(Finset.mem_filter.mp (v i)).2.1
            rw [d] at this; exact lt_irrefl _ this
   have dn:k≤ k_max:=Nat.le_floor ((le_div_iff₀ (mul_pos RD.hδ_pos RD.hL_pos)).mpr
    (dt.trans O))
   set q:Fin k→ℕ:=fun i↦ ⌈RD.dCost (c i.castSucc) (c i.succ)/(ε*RD.L)⌉₊
   refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le dn),
    Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i↦
     mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i↦C (E i),fun i↦⟨?_, ?_⟩⟩⟩⟩
   ·have dm:0< RD.dCost (c i.castSucc) (c i.succ):=
     lt_of_lt_of_le (mul_pos RD.hδ_pos RD.hL_pos) (RD.hdCost_ge _ _ fun d↦by
      have:=(Finset.mem_filter.mp (v i)).2.1; rw [d] at this; exact lt_irrefl _ this)
    exact Nat.ceil_pos.mpr (div_pos dm (mul_pos g RD.hL_pos))
   ·have dB:=U S C (J.symm ▸ (Finset.mem_filter.mp hT).2.2) _ (v i)
    refine Nat.ceil_mono ?_
    rw [div_le_div_iff₀ (mul_pos g RD.hL_pos) g]
    nlinarith [RD.hL_pos]
   · calc ∑ i:Fin k,((q i:ℝ)- 1)*ε*RD.L
         ≤ ∑ i:Fin k,RD.dCost (c i.castSucc) (c i.succ):=by
           refine sum_le_sum fun i _↦ ?_
           have dl:0≤ RD.dCost (c i.castSucc) (c i.succ):=
             (mul_pos RD.hδ_pos RD.hL_pos).le.trans (RD.hdCost_ge _ _ fun d↦by
               have:=(Finset.mem_filter.mp (v i)).2.1; rw [d] at this; exact lt_irrefl _ this)
           have hc:=(Nat.ceil_lt_add_one (div_nonneg dl (mul_pos g RD.hL_pos).le)).le
           have:=mul_le_mul_of_nonneg_right (show (q i:ℝ)- 1≤ RD.dCost (c i.castSucc) (c i.succ)/(ε*RD.L) by linarith)
             (mul_pos g RD.hL_pos).le
           rw [div_mul_cancel₀ _ (mul_pos g RD.hL_pos).ne'] at this
           linarith
       _≤ B_sel:=O
   ·exact (Finset.mem_filter.mp (v i)).2.1
   ·have:=(mul_le_mul_of_nonneg_right (Nat.le_ceil (RD.dCost (c i.castSucc) (c i.succ)/(ε*RD.L)))
     (mul_pos g RD.hL_pos).le)
    rw [div_mul_cancel₀ _ (mul_pos g RD.hL_pos).ne'] at this
    linarith
  ·rintro ⟨T₁,Y⟩ _ ⟨T₂,dg⟩ _ d
   have N: ∀ (Th: {T//T∈ target}),(Finset.univ.image (encode Th).2.2).image RD.pos=Th.1:=by
    rintro ⟨T,hT⟩
    dsimp only [encode]
    set S:Finset ι:=P.filter fun x↦RD.pos x∈ T
    set xs:Finset ℝ:=S.image fun x↦(RD.pos x) 0
    have dy:0< xs.card:=by
     obtain ⟨z,hz⟩:=(Finset.mem_filter.mp hT).2.1
     obtain ⟨x,h,rfl⟩:=Finset.mem_image.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hz)
     exact (Finset.Nonempty.image ⟨x,Finset.mem_filter.mpr ⟨h,hz⟩⟩ _).card_pos
    ext z; simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    ·rintro ⟨x,⟨i,rfl⟩,rfl⟩
     exact (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_image.mp
      (xs.orderEmbOfFin_mem rfl ⟨i.val,by have:=i.isLt; change i.val< xs.card- 1+1 at this; omega⟩))).1).2
    ·intro hz
     obtain ⟨x,h,rfl⟩:=Finset.mem_image.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hz)
     have dx:(RD.pos x) 0∈ Set.range (xs.orderEmbOfFin rfl):=by
      rw [range_orderEmbOfFin]
      exact mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h,hz⟩)
     obtain ⟨m,hm⟩:=dx
     have dp:m.val< xs.card- 1+1:=by have:=m.isLt; omega
     have dk:=(Classical.choose_spec (Finset.mem_image.mp
      (xs.orderEmbOfFin_mem rfl m))).2
     have dj:Classical.choose (Finset.mem_image.mp
       (xs.orderEmbOfFin_mem rfl m))=x:=by
      by_contra G
      exact RD.hdx _ _ G (dk.trans hm)
     exact ⟨x,⟨⟨m.val,dp⟩,dj⟩,rfl⟩
   have V: ∀ {a b:Σ k:ℕ,Σ _q:Fin k→ℕ,Fin (k+1)→ι},
     a=b→ Finset.univ.image a.2.2=Finset.univ.image b.2.2:=by
    rintro a _ rfl; rfl
   exact Subtype.ext (by rw [← N ⟨T₁,Y⟩, ← N ⟨T₂,dg⟩,V d])
 calc (target.card:ℝ)
     ≤(totalSet.card:ℝ):=by exact_mod_cast dh
   _= ∑ k∈ Finset.range (k_max+1), ∑ q∈ profSet k,((chainSet k q).card:ℝ):=by
       simp only [totalSet,card_sigma,Nat.cast_sum]
   _≤ ∑ k∈ Finset.range (k_max+1), ∑ _q∈ profSet k,
         (P.card:ℝ)*(2:ℝ)^((M/RD.L)*B_sel+19*(k_max:ℝ)*ε*M):=by
       refine sum_le_sum fun k hk↦sum_le_sum fun q hq↦ ?_
       have di:=cd RD P W k q
       refine di.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity))
       have ds:=(Finset.mem_filter.mp hq).2
       have dE: ∑ i:Fin k,(M/RD.L)*((q i:ℝ)*ε*RD.L)≤
           (M/RD.L)*B_sel+(k:ℝ)*ε*M:=by
         have d: ∑ i:Fin k,(M/RD.L)*((q i:ℝ)*ε*RD.L)=
             (M/RD.L)*(∑ i:Fin k,((q i:ℝ)- 1)*ε*RD.L)+(k:ℝ)*ε*M:=by
           have h1: ∀ i:Fin k,(M/RD.L)*((q i:ℝ)*ε*RD.L)=
               (M/RD.L)*(((q i:ℝ)- 1)*ε*RD.L)+ε*M:=fun i↦by
             field_simp [RD.hL_pos.ne']; ring
           simp_rw [h1,sum_add_distrib, ← mul_sum,sum_const,
             card_univ,Fintype.card_fin,nsmul_eq_mul]
           ring
         rw [d]
         exact add_le_add_left (mul_le_mul_of_nonneg_left ds (div_nonneg I.le RD.hL_pos.le)) _
       have R: ∑ _i:Fin k,(18:ℝ)*ε*M=18*(k:ℝ)*ε*M:=by
         rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
       have dA:(k:ℝ)≤(k_max:ℝ):=by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
       rw [sum_add_distrib,R]
       nlinarith [mul_nonneg g.le I.le]
   _≤ ∑ _k∈ Finset.range (k_max+1),(Q_max:ℝ)^k_max*
         ((P.card:ℝ)*(2:ℝ)^((M/RD.L)*B_sel+19*(k_max:ℝ)*ε*M)):=by
       refine sum_le_sum fun k hk↦ ?_
       rw [sum_const,nsmul_eq_mul]
       refine mul_le_mul_of_nonneg_right ?_ (by positivity)
       have X:1≤ Q_max:=Nat.ceil_pos.mpr (div_pos RD.hb₀_pos g)
       have dq:(profSet k).card≤ Q_max^k:=by
         calc (profSet k).card
             ≤(Fintype.piFinset fun _:Fin k↦Icc 1 Q_max).card:=card_filter_le _ _
           _=Q_max^k:=by simp [Fintype.card_piFinset]
       exact_mod_cast dq.trans (Nat.pow_le_pow_right X (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
   _=(k_max+1:ℝ)*(Q_max:ℝ)^k_max*(P.card:ℝ)*
         (2:ℝ)^((M/RD.L)*B_sel+19*(k_max:ℝ)*ε*M):=by
       rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring
lemma bs {x:ℝ} (hx:1≤ x):logb 2 x≤ x:=by
 have a:(0.69:ℝ)< log 2:=by linarith only [log_two_gt_d9]
 have h1:log (x/2)≤ x/2- 1:=log_le_sub_one_of_pos (by linarith only [hx])
 have h2:log x=log (x/2)+log 2:=by
  rw [log_div (by linarith only [hx]) (by norm_num)]; ring
 have h3:log x≤ x/2:=by linarith only [h1,h2,log_two_lt_d9]
 rw [logb,div_le_iff₀ (by linarith only [a])]
 nlinarith only [h3,a,log_nonneg hx]
lemma cJ {x:ℝ} (hx:1≤ x):logb 2 x≤2*Real.sqrt x:=by
 have a:1≤ Real.sqrt x:=by
  calc (1:ℝ)=Real.sqrt 1:=by norm_num
    _≤ Real.sqrt x:=Real.sqrt_le_sqrt hx
 calc logb 2 x=logb 2 ((Real.sqrt x)^2):=by rw [Real.sq_sqrt (by linarith only [hx])]
   _=2*logb 2 (Real.sqrt x):=by rw [logb_pow]; push_cast; ring
   _≤2*Real.sqrt x:=by linarith only [bs a]
def Select:Prop:= ∀
  {γ δ b₀ Q₀ ε:ℝ} {H:ℕ}
  (hγ_pos:0<γ) (hγ_le:γ≤1)
  (hδ_pos:0<δ) (hb₀_pos:0< b₀) (hQ₀_pos:0< Q₀)
  (hH:2≤ H) (d:0<ε) (c:ε≤1),
  ∃ M_min:ℝ,1≤ M_min∧
   ∃ L_min:ℝ→ℝ,
    ∀ (ι:Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
     (RD:RestrictionData ι) (M:ℝ),
     M_min≤ M→ L_min M≤ RD.L→
     RD.γ=γ→ RD.δ=δ→ RD.b₀=b₀→ RD.Q₀=Q₀→ RD.H=H→
     ∃ (P:Finset ι) (B:Fin RD.q→ Bool),
      (∑ r:Fin RD.q,(if B r=true then (1:ℝ) else 0)*(RD.aBud r+RD.cBud r)≤
       (M/RD.L)*RD.totalBudget+ε*M*RD.L)∧
      (1/2)*(2:ℝ)^((γ- 4*ε)*M)≤(P.card:ℝ)∧
      (P.card:ℝ)≤(2:ℝ)^((1+4*ε)*M)∧
      (∀ x∈ P, ∀ y∈ P,x≠y→ B (RD.band x y)=true)∧
      (∀ x∈ P, ∀ a:ℝ,
       ((P.filter fun y↦(RD.pos x) 0<(RD.pos y) 0∧RD.dCost x y≤ a).card:ℝ)≤
        (2:ℝ)^((M/RD.L)*a+18*ε*M))
variable (hh:Select)
include hh
lemma cU
  {γ δ b₀ Q₀ ε:ℝ} {H:ℕ}
  (hγ_pos:0<γ) (hγ_le:γ≤1)
  (hδ_pos:0<δ) (hb₀_pos:0< b₀) (hQ₀_pos:0< Q₀)
  (hH:2≤ H) (d:0<ε) (dg:ε≤1):
  ∃ M_min:ℝ,1≤ M_min∧
   ∃ L_min:ℝ→ℝ,
    ∀ (ι:Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
     (RD:RestrictionData ι) (M:ℝ),
     M_min≤ M→ L_min M≤ RD.L→
     RD.γ=γ→ RD.δ=δ→ RD.b₀=b₀→ RD.Q₀=Q₀→ RD.H=H→
     ∃ P:Finset ι,
      (1/2:ℝ)*(2:ℝ)^((γ- 4*ε)*M)≤(P.card:ℝ)∧
      logb 2 (af (P.image RD.pos):ℝ)+
       logb 2 (ag (P.image RD.pos):ℝ)≤
       (M/RD.L)^2*RD.totalBudget+
        (2+38*(Q₀*b₀+1)/δ)*ε*M^2:=by
 obtain ⟨M₀,m,L_min,dG⟩:=hh hγ_pos hγ_le hδ_pos hb₀_pos hQ₀_pos hH d dg
 let K_k:ℝ:=(Q₀*b₀+1)/δ
 let Q_max:ℕ:= ⌈b₀/ε⌉₊
 let C_lin:ℝ:=2+8*ε+2*K_k*(logb 2 (Q_max:ℝ)+1)+2*(K_k+1)
 let M_min:ℝ:=max M₀ (C_lin/ε)
 refine ⟨M_min,m.trans (le_max_left _ _),L_min, ?_⟩
 intro ι _ _ _ RD M k ds hγ hδ hb₀ T G
 have c:0< M:=lt_of_lt_of_le (by norm_num) (m.trans ((le_max_left _ _).trans k))
 obtain ⟨P,B,dS,Q,O,dm,N⟩:=
  dG ι RD M ((le_max_left _ _).trans k) ds hγ hδ hb₀ T G
 subst hγ; subst hδ; subst hb₀; subst T; subst G
 have hL_pos:0< RD.L:=RD.hL_pos
 have dT:0< RD.δ:=RD.hδ_pos
 set B_cap:ℝ:= ∑ r:Fin RD.q,(if B r=true then (1:ℝ) else 0)*RD.aBud r
 set B_cup:ℝ:= ∑ r:Fin RD.q,(if B r=true then (1:ℝ) else 0)*RD.cBud r
 have dk:0≤ B_cap:=sum_nonneg fun r _↦mul_nonneg (by split_ifs<;> norm_num) (RD.ha_nn r)
 have dl:0≤ B_cup:=sum_nonneg fun r _↦mul_nonneg (by split_ifs<;> norm_num) (RD.hc_nn r)
 have D:B_cap+B_cup≤(M/RD.L)*RD.totalBudget+ε*M*RD.L:=by
  have dC:B_cap+B_cup= ∑ r:Fin RD.q,(if B r=true then (1:ℝ) else 0)*(RD.aBud r+RD.cBud r):=by
   rw [← sum_add_distrib]
   exact sum_congr rfl fun r _↦by ring
  rwa [dC]
 have dn:B_cap+B_cup≤(RD.Q₀*RD.b₀+1)*M*RD.L:=by
  have h1:(M/RD.L)*RD.totalBudget≤(M/RD.L)*(RD.Q₀*RD.b₀*RD.L^2):=
   mul_le_mul_of_nonneg_left RD.totalBudget_le (div_nonneg c.le RD.hL_pos.le)
  have h2:(M/RD.L)*(RD.Q₀*RD.b₀*RD.L^2)=RD.Q₀*RD.b₀*M*RD.L:=by
   field_simp [RD.hL_pos.ne']
  have dQ:ε*M*RD.L≤ M*RD.L:=by
   have dt:0≤ M*RD.L:=mul_nonneg c.le RD.hL_pos.le
   nlinarith only [dt,dg]
  linarith only [D,h1,h2,dQ]
 have Y: ∀ (pred:Finset ℝ² → Prop) (S:Finset ι) (f:Fin RD.q→ℝ)
   (dD: ∀ r,0≤ f r)
   (g: ∀ r (S':Finset ι),S'⊆ P→ pred (S'.image RD.pos)→
    ∑ p∈(S'×ˢ S').filter (fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧RD.band p.1 p.2=r∧
     ∀ w∈ S', ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)),
     RD.dCost p.1 p.2≤ f r),
   S⊆ P→ pred (S.image RD.pos)→
   ∑ p∈(S×ˢ S).filter (fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧
    ∀ w∈ S, ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)),
    RD.dCost p.1 p.2≤ ∑ r:Fin RD.q,(if B r=true then (1:ℝ) else 0)*f r:=by
  intro pred S f dD g a C
  set E:=(S×ˢ S).filter fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧
   ∀ w∈ S, ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)
  calc ∑ p∈ E,RD.dCost p.1 p.2
      = ∑ r:Fin RD.q, ∑ p∈ E.filter (fun p↦RD.band p.1 p.2=r),RD.dCost p.1 p.2:=by
        rw [← sum_biUnion]
        · congr 1; ext p; simp
        · intro r₁ _ r₂ _ i; exact disjoint_filter.mpr fun _ _ h1 h2↦i (h1.symm.trans h2)
    _≤ ∑ r:Fin RD.q,(if B r=true then (1:ℝ) else 0)*f r:=by
        refine sum_le_sum fun r _↦ ?_
        by_cases l:B r=true
        · rw [if_pos l,one_mul]
          have dE:E.filter (fun p↦RD.band p.1 p.2=r)=
              (S×ˢ S).filter (fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧RD.band p.1 p.2=r∧
                ∀ w∈ S, ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)):=by
            ext p; simp only [E,Finset.mem_filter]; tauto
          rw [dE]; exact g r S a C
        · rw [if_neg l,zero_mul]
          have dB:E.filter (fun p↦RD.band p.1 p.2=r)= ∅ :=by
            ext p; simp only [Finset.mem_filter,notMem_empty,iff_false]
            rintro ⟨W,dv⟩
            have X:=Finset.mem_product.mp (Finset.mem_filter.mp W).1
            have i:p.1≠p.2:=fun e↦by
              have:=(Finset.mem_filter.mp W).2.1; rw [e] at this; exact lt_irrefl _ this
            exact l (dv ▸ dm p.1 (a X.1) p.2 (a X.2) i)
          rw [dB,sum_empty]
 have V: ∀ (pred:Finset ℝ² → Prop) (S:Finset ι) (f:Fin RD.q→ℝ)
   (g: ∀ r (S':Finset ι),S'⊆ P→ pred (S'.image RD.pos)→
    ∑ p∈(S'×ˢ S').filter (fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧RD.band p.1 p.2=r∧
     ∀ w∈ S', ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)),
     RD.dCost p.1 p.2≤ f r)
   (U: ∀ r,f r≤ RD.b₀*RD.L),
   S⊆ P→ pred (S.image RD.pos)→
   ∀ p∈(S×ˢ S).filter (fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧
    ∀ w∈ S, ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)),
    RD.dCost p.1 p.2≤ RD.b₀*RD.L:=by
  intro pred S f g U a C p hp
  have y:=Finset.mem_filter.mp hp
  set r:=RD.band p.1 p.2
  have dN:p∈(S×ˢ S).filter (fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧RD.band p.1 p.2=r∧
    ∀ w∈ S, ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)):=
   Finset.mem_filter.mpr ⟨y.1,y.2.1,rfl,y.2.2⟩
  have dO: ∀ q∈(S×ˢ S).filter (fun p↦(RD.pos p.1) 0<(RD.pos p.2) 0∧RD.band p.1 p.2=r∧
    ∀ w∈ S, ¬ ((RD.pos p.1) 0<(RD.pos w) 0∧(RD.pos w) 0<(RD.pos p.2) 0)),
    0≤ RD.dCost q.1 q.2:=fun q hq↦by
   have i:q.1≠q.2:=fun e↦by
    have:=(Finset.mem_filter.mp hq).2.1; rw [e] at this; exact lt_irrefl _ this
   exact (mul_pos RD.hδ_pos RD.hL_pos).le.trans (RD.hdCost_ge _ _ i)
  exact (single_le_sum dO dN).trans ((g r S a C).trans (U r))
 have dx:=bF RD P c d dk N ao
  (fun S a hcap↦Y ao S RD.aBud RD.ha_nn (fun r S' _ h↦RD.hcap_bud r S' h) a hcap)
  (fun S a hcap↦V ao S RD.aBud (fun r S' _ h↦RD.hcap_bud r S' h)
   (fun r↦by linarith only [RD.hbud_le r,RD.hc_nn r]) a hcap)
 have dz:=bF RD P c d dl N aq
  (fun S a hcup↦Y aq S RD.cBud RD.hc_nn (fun r S' _ h↦RD.hcup_bud r S' h) a hcup)
  (fun S a hcup↦V aq S RD.cBud (fun r S' _ h↦RD.hcup_bud r S' h)
   (fun r↦by linarith only [RD.hbud_le r,RD.ha_nn r]) a hcup)
 have v:P.Nonempty:=card_pos.mp (by
  have dP:(0:ℝ)<(P.card:ℝ):=lt_of_lt_of_le (by positivity) Q
  exact_mod_cast dP)
 have K:(0:ℝ)<(P.card:ℝ):=by exact_mod_cast v.card_pos
 have dy:(0:ℝ)<(af (P.image RD.pos):ℝ):=by
  exact_mod_cast aB (v.image RD.pos)
 have dA:(0:ℝ)<(ag (P.image RD.pos):ℝ):=by
  exact_mod_cast aM (v.image RD.pos)
 set k_cap:ℕ:= ⌊B_cap/(RD.δ*RD.L)⌋₊
 set k_cup:ℕ:= ⌊B_cup/(RD.δ*RD.L)⌋₊
 have x:(k_cap:ℝ)+(k_cup:ℝ)≤ K_k*M:=by
  have h1:(k_cap:ℝ)≤ B_cap/(RD.δ*RD.L):=Nat.floor_le (by positivity)
  have h2:(k_cup:ℝ)≤ B_cup/(RD.δ*RD.L):=Nat.floor_le (by positivity)
  calc (k_cap:ℝ)+(k_cup:ℝ)
      ≤(B_cap+B_cup)/(RD.δ*RD.L):=by linarith only [h1,h2,add_div B_cap B_cup (RD.δ*RD.L)]
    _≤((RD.Q₀*RD.b₀+1)*M*RD.L)/(RD.δ*RD.L):=div_le_div_of_nonneg_right dn (by positivity)
    _=K_k*M:=by dsimp only [K_k]; field_simp [RD.hδ_pos.ne',RD.hL_pos.ne']
 have dR:(0:ℝ)<(Q_max:ℝ):=by exact_mod_cast Nat.ceil_pos.mpr (div_pos RD.hb₀_pos d)
 have dJ:logb 2 (af (P.image RD.pos):ℝ)≤
   logb 2 (k_cap+1:ℝ)+(k_cap:ℝ)*logb 2 (Q_max:ℝ)+
   (1+4*ε)*M+(M/RD.L)*B_cap+19*(k_cap:ℝ)*ε*M:=by
  have h1:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) dy dx
  rw [logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),
    logb_pow,logb_rpow (by norm_num) (by norm_num)] at h1
  have o:logb 2 (P.card:ℝ)≤(1+4*ε)*M:=by
   have:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) K O
   rwa [logb_rpow (by norm_num) (by norm_num)] at this
  linarith only [h1,o]
 have dK:logb 2 (ag (P.image RD.pos):ℝ)≤
   logb 2 (k_cup+1:ℝ)+(k_cup:ℝ)*logb 2 (Q_max:ℝ)+
   (1+4*ε)*M+(M/RD.L)*B_cup+19*(k_cup:ℝ)*ε*M:=by
  have h1:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) dA dz
  rw [logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),
    logb_pow,logb_rpow (by norm_num) (by norm_num)] at h1
  have o:logb 2 (P.card:ℝ)≤(1+4*ε)*M:=by
   have:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) K O
   rwa [logb_rpow (by norm_num) (by norm_num)] at this
  linarith only [h1,o]
 have dI:C_lin*M≤ε*M^2:=by
  have du:C_lin/ε≤ M:=(le_max_right _ _).trans k
  have:=(div_le_iff₀ d).mp du
  nlinarith [c]
 have dL:logb 2 (k_cap+1:ℝ)≤(k_cap:ℝ)+1:=
  bs (by linarith only [Nat.cast_nonneg (α:=ℝ) k_cap])
 have dM:logb 2 (k_cup+1:ℝ)≤(k_cup:ℝ)+1:=
  bs (by linarith only [Nat.cast_nonneg (α:=ℝ) k_cup])
 have dw:(M/RD.L)*(B_cap+B_cup)≤(M/RD.L)^2*RD.totalBudget+ε*M^2:=by
  have h1:=mul_le_mul_of_nonneg_left D (div_nonneg c.le RD.hL_pos.le)
  have h2:(M/RD.L)*((M/RD.L)*RD.totalBudget+ε*M*RD.L)=
    (M/RD.L)^2*RD.totalBudget+ε*M^2:=by
   field_simp [RD.hL_pos.ne']
  linarith only [h1,h2]
 have dh:19*((k_cap:ℝ)+(k_cup:ℝ))*ε*M≤38*K_k*ε*M^2:=by
  have h1:=mul_le_mul_of_nonneg_right x (mul_nonneg d.le c.le)
  have h2:0≤ K_k*ε*M^2:=by positivity
  linarith only [h1,h2]
 have R:0≤ logb 2 (Q_max:ℝ):=logb_nonneg (by norm_num) (by
  exact_mod_cast Nat.ceil_pos.mpr (div_pos RD.hb₀_pos d))
 refine ⟨P,Q, ?_⟩
 have dp:C_lin*M=(2+8*ε)*M+2*K_k*logb 2 (Q_max:ℝ)*M+
   2*K_k*M+2*K_k*M+2*M:=by dsimp only [C_lin]; ring
 have I:0≤ K_k:=by positivity
 have di:1≤ M:=m.trans ((le_max_left _ _).trans k)
 have dH:((k_cap:ℝ)+(k_cup:ℝ))*logb 2 (Q_max:ℝ)≤ K_k*logb 2 (Q_max:ℝ)*M:=by
  have:=mul_le_mul_of_nonneg_right x R
  linarith only [this]
 have dr:0≤ K_k*M:=mul_nonneg I c.le
 have dq:0≤ K_k*logb 2 (Q_max:ℝ)*M:=mul_nonneg (mul_nonneg I R) c.le
 have dj:(2:ℝ)≤2*M:=by linarith only [di]
 have dF:(M/RD.L)^2*RD.totalBudget+(2+38*(RD.Q₀*RD.b₀+1)/RD.δ)*ε*M^2=
   (M/RD.L)^2*RD.totalBudget+2*ε*M^2+38*K_k*ε*M^2:=by
  dsimp only [K_k]; ring
 rw [dF]
 linarith only [dJ,dK,dL,dM,dw,dh,dI,
  dH,x,dj,dp,dr,dq]
end J.RandomTreeMain
end
section
open Real Finset
open scoped BigOperators EuclideanGeometry
open Filter Asymptotics EuclideanGeometry
open Erdos838 J.RefProcess J.RandomTreeMain
namespace J.Main
def aC (n:ℕ):ℝ:=
 logb 2 (g n:ℝ)/(logb 2 (n:ℝ))^2
def cBin:ℝ:=Filter.liminf aC atTop
lemma bx: ∀ᶠ n:ℕ in atTop,0≤ aC n:=by
 filter_upwards [Filter.eventually_ge_atTop 2] with n hn
 unfold aC
 exact div_nonneg (logb_nonneg (by norm_num) (by exact_mod_cast aS (by omega)))
  (sq_nonneg _)
lemma bv:Filter.IsBoundedUnder (· ≥ ·) atTop aC:=
 ⟨0,bx⟩
lemma bw:Filter.IsBoundedUnder (· ≤ ·) atTop aC:=
 ⟨2,Filter.eventually_map.mpr<|by
  filter_upwards [bk (ε:=1) (by norm_num)] with n hn
  simpa [aC,one_add_one_eq_two] using hn⟩
lemma b8:cBin≤1:=by
 unfold cBin
 refine le_of_forall_pos_lt_add fun ε hε↦ ?_
 have a: ∀ᶠ n:ℕ in atTop,aC n≤1+ε/2:=by
  filter_upwards [bk (ε:=ε/2) (by linarith)] with n hn
  exact hn
 have c:Filter.liminf aC atTop≤1+ε/2:=
  Filter.liminf_le_of_frequently_le a.frequently bv
 linarith
variable (hh:Select)
include hh
lemma b7 {η:ℝ} (hη:0<η):
  ∀ᶠ N:ℕ in atTop,aC N≤ cBin+η:=by
 set η':ℝ:=min η 1
 have c:0<η':=lt_min hη (by norm_num)
 have D:η'≤1:=min_le_right _ _
 have eN:η'≤η:=min_le_left _ _
 let M₀:ℝ:=4
 let δ:ℝ:=min (1/4) (η'/256)
 have hδ_pos:0<δ:=lt_min (by norm_num) (by linarith)
 have dn:δ≤1/4:=min_le_left _ _
 have R:δ≤η'/256:=min_le_right _ _
 let b:ℝ:=max 16 (4096/δ^3)
 have dj:16≤ b:=le_max_left _ _
 have w:0< b:=by linarith
 have dV:4096/δ^3≤ b:=le_max_right _ _
 have ey:(M₀/b)*logb 2 (2*b/δ+4)<δ:=by
  have dU:2*b/δ+4≤3*b/δ:=by
   have h4:4≤ b/δ:=by
    rw [le_div_iff₀ hδ_pos]; nlinarith [dj,dn]
   have eJ:2*b/δ+b/δ=3*b/δ:=by ring
   linarith
  have eD:1≤2*b/δ+4:=by
   have eI:0≤2*b/δ:=by positivity
   linarith
  have eG:logb 2 (2*b/δ+4)≤2*Real.sqrt (3*b/δ):=
   (logb_le_logb_of_le (by norm_num) (by linarith) dU).trans
    (cJ (by linarith))
  have eh:(8*Real.sqrt (3*b/δ))^2<(b*δ)^2:=by
   rw [mul_pow,Real.sq_sqrt (by positivity)]
   have I:4096≤ b*δ^3:=(div_le_iff₀ (pow_pos hδ_pos 3)).mp dV
   have h1:192*(b/δ)< b^2*δ^2:=by
    have:192*b< b^2*δ^3:=by
     calc 192*b<4096*b:=by linarith
       _≤(b*δ^3)*b:=mul_le_mul_of_nonneg_right I w.le
       _=b^2*δ^3:=by ring
    rw [show 192*(b/δ)=(192*b)/δ by ring,div_lt_iff₀ hδ_pos]
    have:b^2*δ^2*δ=b^2*δ^3:=by ring
    linarith
   have eo:(8:ℝ)^2*(3*b/δ)=192*(b/δ):=by ring
   have dh:(b*δ)^2=b^2*δ^2:=by ring
   linarith
  have eF:8*Real.sqrt (3*b/δ)< b*δ:=by
   nlinarith [Real.sqrt_nonneg (3*b/δ),mul_pos w hδ_pos,eh]
  have dk:M₀*logb 2 (2*b/δ+4)< b*δ:=by
   dsimp only [M₀]; linarith
  rw [show (M₀/b)*logb 2 (2*b/δ+4)=(M₀*logb 2 (2*b/δ+4))/b by ring,
    div_lt_iff₀ w]
  linarith
 let γ:ℝ:=1- 2*δ
 have hγ_pos:0<γ:=by linarith
 have ej:γ≤1:=by linarith
 have ek:γ<1- δ- (M₀/b)*logb 2 (2*b/δ+4):=by
  dsimp only [γ]; linarith
 let b₀:ℝ:=b+δ+1
 let Q₀:ℝ:=max (M₀/b+2) (max M₀ 2)
 have X:Q₀=4:=by
  have h1:M₀/b+2≤4:=by
   dsimp only [M₀]
   have:4/b≤2:=by rw [div_le_iff₀ w]; linarith
   linarith
  dsimp only [Q₀,M₀]
  rw [max_eq_left (by norm_num:(2:ℝ)≤4),max_eq_right h1]
 have hb₀_pos:0< b₀:=by positivity
 have hQ₀_pos:0< Q₀:=by rw [X]; norm_num
 let H:ℕ:=max 2 (2^(⌈b₀/δ⌉₊ +1))
 have ds:2≤ H:=le_max_left _ _
 let C_err:ℝ:=2+38*(Q₀*b₀+1)/δ
 have T:0< C_err:=by positivity
 let ε:ℝ:=min (min (γ/8) (δ/4)) (min 1 (η'/(64*C_err)))
 have en:0<ε:=by positivity
 have el:ε≤1:=(min_le_right _ _).trans (min_le_left _ _)
 have eL:ε≤γ/8:=(min_le_left _ _).trans (min_le_left _ _)
 have eM:ε≤δ/4:=(min_le_left _ _).trans (min_le_right _ _)
 have em:ε≤η'/(64*C_err):=(min_le_right _ _).trans (min_le_right _ _)
 have C:0<γ- 4*ε:=by linarith
 have ei:1- 3*δ≤γ- 4*ε:=by dsimp only [γ]; linarith
 have dr:C_err*ε≤η'/64:=by
  have:=mul_le_mul_of_nonneg_left em T.le
  have dl:C_err*(η'/(64*C_err))=η'/64:=by field_simp [T.ne']
  linarith
 obtain ⟨L_bd,et,I⟩:=cy (M₀:=M₀) (δ:=δ) (b:=b) (γ:=γ)
  (by dsimp only [M₀]; norm_num) hδ_pos dn dj hγ_pos ek
 obtain ⟨M_min,ew,L_min,ee⟩:=
  cU hh (γ:=γ) (δ:=δ) (b₀:=b₀) (Q₀:=Q₀) (H:=H) (ε:=ε)
   hγ_pos ej hδ_pos hb₀_pos hQ₀_pos ds en el
 let L_lg:ℝ:=16
 have dt:Tendsto (fun N:ℕ↦logb 2 (N:ℝ)) atTop atTop:=
  Real.tendsto_logb_atTop (by norm_num)|>.comp tendsto_natCast_atTop_atTop
 filter_upwards [Filter.eventually_ge_atTop 16,
  dt.eventually_ge_atTop (max M_min (max (256/η') 4))] with N ez E
 set LN:ℝ:=logb 2 (N:ℝ)
 have es:M_min≤ LN:=(le_max_left _ _).trans E
 have du:256/η'≤ LN:=(le_max_left _ _).trans ((le_max_right _ _).trans E)
 have er:4≤ LN:=(le_max_right _ _).trans ((le_max_right _ _).trans E)
 have l:0< LN:=by linarith
 let M:ℝ:=(LN+1)/(γ- 4*ε)
 have dz:M_min≤ M:=by
  have eK:γ- 4*ε≤1:=by linarith
  have:LN≤ M:=by
   dsimp only [M]; rw [le_div_iff₀ C]; nlinarith
  linarith
 have dB:M^2≤(1+η'/8)*LN^2:=by
  have h1:(LN+1)/LN≤1+η'/256:=by
   have:1/LN≤η'/256:=by
    rw [div_le_div_iff₀ l (by norm_num)]
    have:=(div_le_iff₀ c).mp du; linarith
   calc (LN+1)/LN=1+1/LN:=by field_simp [l.ne']
     _≤1+η'/256:=by linarith
  have h2:1/(γ- 4*ε)≤1+η'/32:=by
   have dq:3*δ≤η'/64:=by linarith only [R,c]
   rw [div_le_iff₀ C]
   have dp:1≤(1+η'/32)*(1- 3*δ):=by
    nlinarith only [D,R,c,hδ_pos,dq]
   nlinarith only [ei,c,dp]
  have ed:M/LN≤1+η'/20:=by
   dsimp only [M]
   rw [div_div,show (LN+1)/((γ- 4*ε)*LN)=((LN+1)/LN)*(1/(γ- 4*ε)) by
    field_simp [l.ne',C.ne']]
   have O:=mul_le_mul h1 h2 (by positivity) (by positivity)
   nlinarith only [O,D,c]
  have dA:M≤(1+η'/20)*LN:=(div_le_iff₀ l).mp ed
  have dm:=pow_le_pow_left₀ (by positivity:0≤ M) dA 2
  rw [mul_pow] at dm
  have d0:(1+η'/20)^2≤1+η'/8:=by nlinarith only [D,c]
  exact dm.trans (mul_le_mul_of_nonneg_right d0 (sq_nonneg LN))
 have d4: ∃ᶠ n:ℕ in atTop,aC n< cBin+η'/32:=
  Filter.frequently_lt_of_liminf_lt bw.isCoboundedUnder_ge (by dsimp only [cBin]; linarith)
 have dw:Tendsto (fun n:ℕ↦logb 2 (n:ℝ)) atTop atTop:=
  Real.tendsto_logb_atTop (by norm_num)|>.comp tendsto_natCast_atTop_atTop
 have d3: ∀ᶠ n:ℕ in atTop,
   2≤ n∧
   max L_bd (max L_lg (max (L_min M) (1024/η')))≤ logb 2 (n:ℝ)∧
   aC n≤4:=by
  filter_upwards [Filter.eventually_ge_atTop 2,
   dw.eventually_ge_atTop (max L_bd (max L_lg (max (L_min M) (1024/η')))),
   bk (ε:=3) (by norm_num)] with n hn dv eE
  exact ⟨hn,dv,by dsimp only [aC]; linarith⟩
 obtain ⟨n,dS,eH,q,dR⟩:=(d4.and_eventually d3).exists
 set Ln:ℝ:=logb 2 (n:ℝ)
 have eu:L_bd≤ Ln:=(le_max_left _ _).trans q
 have ev:L_lg≤ Ln:=(le_max_left _ _).trans ((le_max_right _ _).trans q)
 have dx:L_min M≤ Ln:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans q))
 have dy:1024/η'≤ Ln:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans q))
 have m:0< Ln:=by linarith
 obtain ⟨P,dE,dG,dF,V⟩:=Nat.sInf_mem (bf n)
 have d:logb 2 (P.card:ℝ)=Ln:=by rw [dE]
 have eA:logb 2 (af P:ℝ)+logb 2 (ag P:ℝ)≤
   M₀*Ln^2:=by
  have o:P.Nonempty:=card_pos.mp (by omega)
  have J:(0:ℝ)<(af P:ℝ):=by exact_mod_cast aB o
  have K:(0:ℝ)<(ag P:ℝ):=by exact_mod_cast aM o
  have Q:logb 2 (af P:ℝ)+logb 2 (ag P:ℝ)=
    logb 2 (g n:ℝ):=by
   rw [← logb_mul J.ne' K.ne', ← Nat.cast_mul,V]; rfl
  rw [Q]
  have:=(div_le_iff₀ (sq_pos_of_pos m)).mp dR
  dsimp only [M₀]; linarith
 obtain ⟨S,_,di,eg⟩:=
  I P dF dG (by rwa [d]) (by rwa [d])
 letI:Nonempty {p//p∈ S}:=⟨⟨di.choose,di.choose_spec⟩⟩
 obtain ⟨RD,eC,G,dP,dQ,dO,dg,Y,dN⟩:=eg
 have dM:RD.L=Ln:=G.trans d
 have eB:RD.H=H:=Y
 obtain ⟨P',U,dD⟩:=
  ee {p//p∈ S} RD M dz (dx.trans_eq dM.symm) dP dQ dO dg Y
 have dC:N≤ P'.card:=by
  have d2:(1/2:ℝ)*(2:ℝ)^((γ- 4*ε)*M)=(N:ℝ):=by
   have dk:(γ- 4*ε)*M=LN+1:=mul_div_cancel₀ _ C.ne'
   rw [dk,rpow_add (by norm_num:(0:ℝ)<2),rpow_one,
     rpow_logb (by norm_num:(0:ℝ)<2) (by norm_num) (by exact_mod_cast (by omega:0< N))]
   ring
  rw [d2] at U
  exact_mod_cast U
 obtain ⟨Q',dH,dI⟩:=exists_subset_card_eq dC
 let Q_pts:Finset ℝ²:=Q'.image RD.pos
 have dJ:Q_pts.card=N:=by
  rw [card_image_of_injective _ RD.hpos_inj,dI]
 have dK:ak Q_pts:=by
  intro a ha b hb dT
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb
  by_contra ea
  exact RD.hdx i j (fun e↦ea (by rw [e])) dT
 have dL:NonTrilinear (Q_pts:Set ℝ²):=by
  intro x hx y hy z hz
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
  exact RD.hnt ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩
 have v:Q_pts⊆ P'.image RD.pos:=image_subset_image dH
 have W:Q_pts.Nonempty:=card_pos.mp (by omega)
 have d6:logb 2 (g N:ℝ)≤
   logb 2 (af (P'.image RD.pos):ℝ)+
   logb 2 (ag (P'.image RD.pos):ℝ):=by
  have d7:g N≤ af (P'.image RD.pos)*ag (P'.image RD.pos):=
   (ba dJ dL dK).trans
    (Nat.mul_le_mul (bA v) (bG v))
  have d9:(0:ℝ)<(g N:ℝ):=Nat.cast_pos.mpr (aS (by omega:1≤ N))
  have h1:=logb_le_logb_of_le (by norm_num:(1:ℝ)<2) d9 (Nat.cast_le.mpr d7)
  have dZ:(0:ℝ)<(af (P'.image RD.pos):ℝ):=by
   exact_mod_cast aB (W.mono v)
  have d1:(0:ℝ)<(ag (P'.image RD.pos):ℝ):=by
   exact_mod_cast aM (W.mono v)
  rwa [Nat.cast_mul,logb_mul dZ.ne' d1.ne'] at h1
 have dW:RD.totalBudget≤(cBin+η'/16)*Ln^2:=by
  have o:P.Nonempty:=card_pos.mp (by omega)
  have J:(0:ℝ)<(af P:ℝ):=by exact_mod_cast aB o
  have K:(0:ℝ)<(ag P:ℝ):=by exact_mod_cast aM o
  have Q:logb 2 (af P:ℝ)+logb 2 (ag P:ℝ)=
    logb 2 (g n:ℝ):=by
   rw [← logb_mul J.ne' K.ne', ← Nat.cast_mul,V]; rfl
  have d8:logb 2 (g n:ℝ)≤(cBin+η'/32)*Ln^2:=by
   have:=(div_lt_iff₀ (sq_pos_of_pos m)).mp dS; linarith
  have ec:(RD.q:ℝ)*(δ*Ln+4)≤(η'/32)*Ln^2:=by
   have eb:(RD.q:ℝ)≤4*Ln:=by
    have hq:=RD.hq_le
    rw [dg,G,d] at hq
    change (RD.q:ℝ)≤ Q₀*Ln at hq
    rwa [X] at hq
   have h1:4*(δ*Ln)≤(η'/64)*Ln:=by nlinarith only [R,m]
   have h2:16≤(η'/64)*Ln:=by
    have:=(div_le_iff₀ c).mp dy; linarith only [this]
   have h3:(RD.q:ℝ)*(δ*Ln+4)≤(4*Ln)*(δ*Ln+4):=
    mul_le_mul_of_nonneg_right eb (by positivity)
   nlinarith only [h1,h2,h3,m]
  have dh:logb 2 (af P:ℝ)+logb 2 (ag P:ℝ)+
    (RD.q:ℝ)*(δ*logb 2 (P.card:ℝ)+4)≤(cBin+η'/16)*Ln^2:=by
   rw [d,Q]
   linarith only [d8,ec]
  exact le_trans dN dh
 have d5:logb 2 (g N:ℝ)≤(cBin+5*η'/64)*M^2:=by
  have h1:(M/RD.L)^2*RD.totalBudget≤(cBin+η'/16)*M^2:=by
   have h:=mul_le_mul_of_nonneg_left dW (sq_nonneg (M/RD.L))
   rw [G,d] at h ⊢
   have dl:(M/Ln)^2*((cBin+η'/16)*Ln^2)=(cBin+η'/16)*M^2:=by
    field_simp [m.ne']
   linarith only [h,dl]
  have h2:(2+38*(Q₀*b₀+1)/δ)*ε*M^2≤(η'/64)*M^2:=
   mul_le_mul_of_nonneg_right dr (sq_nonneg M)
  linarith [d6,dD,h1,h2]
 have dX:cBin≤1:=b8
 have dY:0≤ cBin:=Filter.le_liminf_of_le bw.isCoboundedUnder_ge bx
 unfold aC
 rw [div_le_iff₀ (sq_pos_of_pos l)]
 have O:(cBin+5*η'/64)*M^2≤(cBin+η')*LN^2:=by
  have h1:=mul_le_mul_of_nonneg_left dB (by linarith:0≤ cBin+5*η'/64)
  have h2:(cBin+5*η'/64)*(1+η'/8)≤ cBin+η':=by
   nlinarith only [dX,dY,D,c]
  exact h1.trans (by
   rw [show (cBin+5*η'/64)*((1+η'/8)*LN^2)=
    ((cBin+5*η'/64)*(1+η'/8))*LN^2 by ring]
   exact mul_le_mul_of_nonneg_right h2 (sq_nonneg LN))
 exact d5.trans (O.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg LN)))
lemma dc:Tendsto aC atTop (nhds cBin):=by
 rw [Metric.tendsto_atTop]
 intro ε hε
 have c: ∀ᶠ N:ℕ in atTop,aC N< cBin+ε:=by
  filter_upwards [b7 hh (η:=ε/2) (by linarith)] with N hN
  linarith
 have d: ∀ᶠ N:ℕ in atTop,cBin- ε< aC N:=
  Filter.eventually_lt_of_lt_liminf (by dsimp only [cBin]; linarith) bv
 obtain ⟨N₀,a⟩:=eventually_atTop.mp (d.and c)
 refine ⟨N₀,fun N hN↦ ?_⟩
 rw [Real.dist_eq,abs_lt]
 have ⟨h1,h2⟩:=a N hN
 exact ⟨by linarith,by linarith⟩
lemma tendsto_log_f_div_sq:
  Tendsto (fun n:ℕ↦log (f n)/log n^2)
   atTop (nhds (cBin/log 2)):=by
 have d:Tendsto (fun n:ℕ↦logb 2 (f n:ℝ)/(logb 2 (n:ℝ))^2)
   atTop (nhds cBin):=by
  exact cH (Filter.le_liminf_of_le bw.isCoboundedUnder_ge bx) b8 (dc hh)
 have h:=d.div_const (log 2)
 refine h.congr' ?_
 filter_upwards [Filter.eventually_ge_atTop 2] with n hn
 have e:log 2≠0:=(log_pos (by norm_num:(1:ℝ)<2)).ne'
 have g:log (n:ℝ)≠0:=(log_pos (by exact_mod_cast (by omega:1< n))).ne'
 simp only [logb]
 field_simp [e,g]
end J.Main
end
end
noncomputable section
open Finset Real
/- 以下为本文件的选点论证。每组为一次相邻排列间发生反转的所有点对。选择若干组后，在点集上考察满足成本约束的最大子集。 -/
namespace FilterRank
variable {A B R : Type*}
def mass (w : A → ℝ) (S : Finset A) := ∑ i ∈ S, w i
def cost (P : Finset B) (w : B → ℝ) (c : B → ℝ) :=
  ∑ i ∈ P, w i * log (c i)
lemma logWeight (S : Finset B) (w f : B → ℝ)
    (h : ∀ i ∈ S, 0 ≤ w i) (hw : mass w S = 1)
    (p : ∀ i ∈ S, 0 < f i) :
    exp (cost S w f) ≤ ∑ i ∈ S, w i * f i := by
  rw [cost, exp_sum]
  convert geom_mean_le_arith_mean_weighted S w f h hw (fun i hi ↦ (p i hi).le) using 1
  apply prod_congr rfl
  intro i hi
  rw [mul_comm, rpow_def_of_pos (p i hi)]
lemma weightedSum (S : Finset B) (w : B → ℝ) (F : A → B → ℝ)
    (T : Finset A) (h : ∀ i ∈ S, 0 ≤ w i) (hw : mass w S = 1)
    (p : ∀ j ∈ T, ∀ i ∈ S, 0 < F j i)
    (b : ∀ i ∈ S, (∑ j ∈ T, F j i) ≤ 1) :
    (∑ j ∈ T, exp (cost S w (F j))) ≤ 1 := by
  refine le_trans (sum_le_sum (fun i hi ↦ logWeight S w _ h hw (p i hi))) ?_
  rw [sum_comm]
  conv_rhs => rw [← hw]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (h i hi) (b i hi)
lemma overlap (U : Finset R) (S : Finset B) (w f : B → ℝ)
    (a : R → B → Prop) [∀ r, DecidablePred (a r)]
    (h : ∀ i ∈ S, 0 ≤ w i) (p : ∀ i ∈ S, 0 ≤ f i)
    {m d : ℝ} (b : ∀ i ∈ S, f i ≤ m) (hm : 0 ≤ m)
    (hd : 0 ≤ d)
    (hh : ∀ r ∈ U, ∀ t ∈ U, r ≠ t →
        (∑ i ∈ S, if a r i ∧ a t i then w i else 0) ≤ d) :
    (∑ r ∈ U, ∑ i ∈ S, if a r i then w i * f i else 0) ≤
      ∑ i ∈ S, w i * f i + (U.card : ℝ)^2 * (m*d) := by
  classical
  let D (r t : R) i := if r ≠ t ∧ a r i ∧ a t i then w i else 0
  have e (i) (hi : i ∈ S) :
      (∑ r ∈ U, if a r i then w i * f i else 0) ≤
       w i * f i + ∑ r ∈ U, ∑ t ∈ U, m * D r t i := by
    have hn (r t) : 0 ≤ m * D r t i :=
      mul_nonneg hm (by unfold D; split; exact h i hi; exact le_rfl)
    by_cases k : ∃ r ∈ U, a r i
    · obtain ⟨r,hr,ha⟩ := k
      refine le_trans ?_ (add_le_add_right (single_le_sum
        (fun t _ ↦ sum_nonneg (fun x _ ↦ hn t x)) hr) _)
      rw [← add_sum_erase _ _ hr, if_pos ha]
      gcongr
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
        (erase_subset r U) (fun x _ _ ↦ hn r x))
      intro t ht
      by_cases j : a t i
      · rw [if_pos j]
        unfold D
        rw [if_pos ⟨(mem_erase.mp ht).1.symm, ha, j⟩, mul_comm m]
        exact mul_le_mul_of_nonneg_left (b i hi) (h i hi)
      · rw [if_neg j]; exact hn r t
    · push Not at k
      exact (sum_nonpos fun r hr ↦ (if_neg (k r hr)).le).trans
        (add_nonneg (mul_nonneg (h i hi) (p i hi)) (sum_nonneg fun r _ ↦ sum_nonneg fun t _ ↦ hn r t))
  rw [sum_comm]
  refine le_trans (sum_le_sum e) ?_
  rw [sum_add_distrib]
  gcongr
  rw [sum_comm]
  have q : (∑ _r ∈ U, ∑ _t ∈ U, m*d) = (U.card:ℝ)^2 * (m*d) := by
    simp [sq,mul_assoc]
  rw [← q]
  refine sum_le_sum fun r hr ↦ ?_
  rw [sum_comm]
  refine sum_le_sum fun t ht ↦ ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hm
  by_cases y : r = t
  · simpa [D,y] using hd
  · simpa [D,y] using hh r hr t ht y
end FilterRank

namespace FilterRank
variable {A B R : Type*}
lemma logLoss (s : Finset B) (w a b : B → ℝ)
    (p : ∀ i ∈ s, 0 < a i) (q : ∀ i ∈ s, 0 < b i)
    (hw : ∀ i ∈ s, 0 ≤ w i) {t : ℝ}
    {Z W : ℝ} (z : 0 < Z)
    (hs : (∑ i ∈ s, w i * exp (-t * log (a i))) = Z)
    (hr : (∑ i ∈ s, w i * exp (-t * log (b i))) = W) :
    t * (∑ i ∈ s, (w i * exp (-t * log (a i)) / Z) * (log (a i) - log (b i))) ≤ log W - log Z := by
  let v i := w i * exp (-t * log (a i)) / Z
  have hl i (hi : i ∈ s) : 0 ≤ v i := div_nonneg (mul_nonneg (hw i hi) (exp_pos _).le) z.le
  have hv : mass v s = 1 := by rw [mass]; dsimp [v]; rw [← sum_div,hs,div_self z.ne']
  let f i := exp (t * (log (a i) - log (b i)))
  have h := logWeight s v f hl hv (fun i _ ↦ exp_pos _)
  have e : cost s v f = t * (∑ i ∈ s, v i * (log (a i) - log (b i))) := by
    rw [cost,mul_sum]
    exact sum_congr rfl fun i _ ↦ by simp [f]; ring
  have d : (∑ i ∈ s, v i * f i) = W / Z := by
    rw [← hr,sum_div]; refine sum_congr rfl fun i _ ↦ ?_
    dsimp [v,f]
    rw [div_mul_eq_mul_div,mul_assoc,← exp_add]
    ring_nf
  rw [d,e] at h
  have pos := (exp_pos _).trans_le h
  have hw' : 0 < W := by simpa using (div_pos_iff_of_pos_right z).mp pos
  rw [← log_div hw'.ne' z.ne',le_log_iff_exp_le pos]
  exact h
lemma windows [DecidableEq A] (S : Finset A) (u : A → ℝ) (r : A → A → Prop)
    (t : ∀ a b c, r a b → r b c → r a c)
    (l : ∀ a ∈ S, ¬ r a a)
    (c : ∀ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → r a b ∨ r b a) → mass u T ≤ 1) :
    ∃ b : A → ℝ, (∀ i ∈ S, 0 ≤ b i ∧ b i + u i ≤ 1) ∧
    (∀ i ∈ S, ∀ j ∈ S, r i j → b i + u i ≤ b j) := by
  classical
  let F i := S.powerset.filter fun T ↦
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → r a b ∨ r b a) ∧ ∀ a ∈ T, r a i
  have h i : ∅ ∈ F i := by simp [F]
  choose g hg hg' using fun i ↦ exists_max_image (F i) (mass u) ⟨∅, h i⟩
  have H i := (mem_filter.mp (hg i)).2
  have U i := mem_powerset.mp (mem_filter.mp (hg i)).1
  have I i hi : i ∉ g i := fun k ↦ l i hi ((H i).2 i k)
  have K i hi : insert i (g i) ⊆ S := insert_subset hi (U i)
  have C i : ∀ a ∈ insert i (g i), ∀ b ∈ insert i (g i), a ≠ b → r a b ∨ r b a := by
    simp only [mem_insert]
    rintro a (rfl|ha) b (rfl|hb) d
    · contradiction
    · exact .inr ((H _).2 b hb)
    · exact .inl ((H _).2 a ha)
    · exact (H _).1 a ha b hb d
  refine ⟨fun i ↦ mass u (g i),fun i hi ↦ ⟨?_,?_⟩,fun i hi j hj e ↦ ?_⟩
  · simpa [mass] using hg' i ∅ (h i)
  · simpa [mass,sum_insert (I i hi),add_comm] using c _ (K i hi) (C i)
  · have k : insert i (g i) ∈ F j := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (K i hi), C i,?_⟩
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact e
      exact t _ _ _ ((H _).2 a ha) e
    simpa [mass,sum_insert (I i hi),add_comm] using hg' j _ k
end FilterRank
namespace FilterRank
variable {A R : Type*} [DecidableEq A] [DecidableEq R]
/- valid 同时限制点对所属的组、总点数和每个成本阈值下的邻居数。rate 是满足这些条件的最大点数。 -/
structure Chart (A R : Type*) where
  col : A → A → R
  sym : ∀ x y, col x y = col y x
  d : A → A → ℝ
  ds : ∀ x y, d x y = d y x
  cap : ℝ → ℝ
  nn : ∀ t, 0 ≤ cap t
  inc : Monotone cap
  Z : ℝ
  z : 1 ≤ Z
namespace Chart
variable (c : Chart A R)
def valid (B : Finset R) (P : Finset A) : Prop :=
  P.card ≤ c.Z ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → c.col x y ∈ B) ∧
    ∀ x ∈ P, ∀ t : ℝ, ((P.filter fun y ↦ x ≠ y ∧ c.d x y ≤ t).card : ℝ) ≤ c.cap t
open scoped Classical in
def rate (B : Finset R) (X : Finset A) : ℕ :=
  (X.powerset.filter (c.valid B)).sup card
lemma exists_rate (B : Finset R) (X : Finset A) :
    ∃ P ⊆ X, c.valid B P ∧ P.card = c.rate B X := by
  classical
  have h : ∅ ∈ X.powerset.filter (c.valid B) := by
    have := c.z
    simp [valid,show 0 ≤ c.Z by linarith]
  obtain ⟨P,hp,hQ⟩ := exists_max_image _ card ⟨_,h⟩
  exact ⟨P,mem_powerset.mp (mem_filter.mp hp).1,(mem_filter.mp hp).2,
    le_antisymm (le_sup (f := card) hp) (Finset.sup_le hQ)⟩
lemma bound {B : Finset R} {X P : Finset A} (h : P ⊆ X) (g : c.valid B P) :
    P.card ≤ c.rate B X := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr h,g⟩)
lemma lower (B : Finset R) {X : Finset A} (h : X.Nonempty) : 1 ≤ c.rate B X := by
  obtain ⟨x,hx⟩ := h
  rw [← card_singleton x]
  exact c.bound (singleton_subset_iff.mpr hx) (by simp [valid,c.z,filter_singleton,c.nn])
lemma upper (B : Finset R) (X : Finset A) : (c.rate B X : ℝ) ≤ c.Z := by
  obtain ⟨P,_,g,e⟩ := c.exists_rate B X
  rw [← e]; exact g.1
lemma mono {B D : Finset R} {X Y : Finset A} (j : B ⊆ D) (k : X ⊆ Y) :
    c.rate B X ≤ c.rate D Y := by
  obtain ⟨P,h,g,e⟩ := c.exists_rate B X
  rw [← e]
  exact c.bound (h.trans k) ⟨g.1,fun x a y b d ↦ j (g.2.1 x a y b d),g.2.2⟩
lemma sub {B D : Finset R} {P Q : Finset A}
    (g : c.valid D Q) (k : P ⊆ Q) (h : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → c.col x y ∈ B) :
    c.valid B P :=
  ⟨(Nat.cast_le.mpr (card_le_card k)).trans g.1,h,
    fun x e t ↦ (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ k))).trans (g.2.2 x (k e) t)⟩
lemma merge {B : Finset R} {P Q : Finset A} {u : ℝ}
    (g : c.valid B P) (h : c.valid B Q)
    (l : ∀ x ∈ P, ∀ y ∈ Q, x ≠ y ∧ c.col x y ∈ B ∧ u ≤ c.d x y)
    (m : ((P ∪ Q).card : ℝ) ≤ min c.Z (c.cap u)) : c.valid B (P ∪ Q) := by
  refine ⟨m.trans (min_le_left _ _),?_,?_⟩
  · intro x a y b d
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact g.2.1 x a y b d
    · exact (l x a y b).2.1
    · rw [c.sym]; exact (l y b x a).2.1
    · exact h.2.1 x a y b d
  intro x a t
  rcases le_or_gt u t with k|k
  · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans ((m.trans (min_le_right _ _)).trans (c.inc k))
  rcases mem_union.mp a with a|a
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (g.2.2 x a t)
    intro y b
    obtain ⟨b,j⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨(mem_union.mp b).resolve_right fun e ↦ (not_lt.mpr (l x a y e).2.2) (j.2.trans_lt k),j⟩
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.2.2 x a t)
    intro y b
    obtain ⟨b,j⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨(mem_union.mp b).resolve_left fun e ↦
      (not_lt.mpr (l y e x a).2.2) ((c.ds y x).trans_le j.2 |>.trans_lt k),j⟩
end Chart
end FilterRank
namespace FilterRank.Chart
variable {A R : Type*} [DecidableEq A] [DecidableEq R] (c : Chart A R)
def ht (X : Finset A) (r : R) : ℕ :=
  (X.powerset.filter fun P ↦ ∀ i ∈ P, ∀ j ∈ P, i ≠ j → c.col i j = r).sup card
lemma htBound (X : Finset A) (r : R) {n : ℕ}
    (h : ∀ T : Finset A, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → c.col i j = r) → T.card ≤ n) :
    c.ht X r ≤ n := by
  apply Finset.sup_le
  exact fun T k ↦ h T (mem_filter.mp k).2
lemma hmono {X Y : Finset A} (k : X ⊆ Y) (r : R) : c.ht X r ≤ c.ht Y r := by
  apply Finset.sup_le
  intro P a
  have ⟨b,d⟩ := mem_filter.mp a
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp b).trans k),d⟩)
lemma hstep {X Y : Finset A} {x : A} {r : R} (k : X ⊆ Y) (a : x ∈ Y)
    (g : ∀ i ∈ X, i ≠ x ∧ c.col i x = r) : c.ht X r < c.ht Y r := by
  let s := X.powerset.filter fun P ↦ ∀ i ∈ P, ∀ j ∈ P, i ≠ j → c.col i j = r
  have he : ∅ ∈ s := by simp [s]
  obtain ⟨P,b,h⟩ := exists_max_image s card ⟨_,he⟩
  have d := mem_powerset.mp (mem_filter.mp b).1
  have u : c.ht X r ≤ P.card := Finset.sup_le h
  have v : x ∉ P := fun i ↦ (g x (d i)).1 rfl
  refine lt_of_le_of_lt u ((card_lt_card (ssubset_insert v)).trans_le ?_)
  apply le_sup (f := card)
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset a (d.trans k)),?_⟩
  simp only [mem_insert]
  rintro i (rfl|hi) j (rfl|hj) e
  · contradiction
  · rw [c.sym]; exact (g _ (d hj)).2
  · exact (g _ (d hi)).2
  · exact (mem_filter.mp b).2 _ hi _ hj e
lemma rateInsert (B : Finset R) (X : Finset A) (r : R) (o : A → ℕ)
    (oi : Function.Injective o)
    (tr : ∀ x y z, o x < o y → o y < o z → c.col x y = r → c.col y z = r → c.col x z = r) :
    c.rate (insert r B) X ≤ c.ht X r * c.rate B X := by
  obtain ⟨P,k,h,he⟩ := c.exists_rate (insert r B) X
  rw [← he]
  let F y := X.filter fun x ↦ o x < o y ∧ c.col x y = r
  let f y := c.ht (F y) r
  have g x y (a : x ∈ P) (e : o x < o y) (b : c.col x y = r) : f x < f y := by
    refine c.hstep ?_ (mem_filter.mpr ⟨k a,e,b⟩) ?_
    · intro i j
      obtain ⟨w,l,m⟩ := mem_filter.mp j
      exact mem_filter.mpr ⟨w,l.trans e,tr _ _ _ l e m b⟩
    · intro i j
      obtain ⟨_,l,m⟩ := mem_filter.mp j
      exact ⟨ne_of_apply_ne o l.ne,m⟩
  have l : ∀ x ∈ P, f x ∈ Finset.range (c.ht X r) := by
    intro x a
    refine mem_range.mpr (c.hstep (filter_subset _ _) (k a) ?_)
    intro i j
    obtain ⟨_,e,b⟩ := mem_filter.mp j
    exact ⟨ne_of_apply_ne o e.ne,b⟩
  by_contra! e
  rw [← card_range (c.ht X r)] at e
  obtain ⟨n,_,w⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to l e
  apply w.not_ge
  refine c.bound ((filter_subset _ _).trans k) (c.sub h (filter_subset _ _) ?_)
  intro x a y b d
  obtain ⟨i,hi⟩ := mem_filter.mp a
  obtain ⟨j,hj⟩ := mem_filter.mp b
  rcases mem_insert.mp (h.2.1 _ i _ j d) with z|z
  · rcases lt_or_gt_of_ne (oi.ne d) with t|t
    · exact ((g x y i t z).ne (hi.trans hj.symm)).elim
    exact ((g y x j t ((c.sym y x).trans z)).ne (hj.trans hi.symm)).elim
  exact z
end FilterRank.Chart
namespace FilterRank
variable {R : Type*} [Fintype R] [DecidableEq R]
def coin (p : ℝ) (B : Finset R) :=
  ∏ r : R, if r ∈ B then p else 1-p
lemma coin_nn {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (B : Finset R) : 0 ≤ coin p B :=
  prod_nonneg fun _ _ ↦ ite_nonneg a (sub_nonneg.mpr b)
lemma coin_sum (p : ℝ) : (∑ B : Finset R, coin p B) = 1 := by
  have g (B : Finset R) : coin p B = (∏ _r ∈ B, p) * ∏ _r ∈ Bᶜ, (1-p) := by
    unfold coin
    rw [← prod_mul_prod_compl B]
    congr 1
    · exact prod_congr rfl fun i hi ↦ if_pos hi
    · exact prod_congr rfl fun i hi ↦ if_neg (mem_compl.mp hi)
  simp_rw [g]
  rw [← Fintype.prod_add (fun _ : R ↦ p) (fun _ ↦ 1-p)]
  simp
lemma coin_add (p : ℝ) (r : R) (f : Finset R → ℝ) :
    (∑ B : Finset R, if r ∈ B then coin p B * f B else 0) =
      p * ∑ B : Finset R, coin p B * f (insert r B) := by
  let S := (univ : Finset R).erase r
  have e : (univ : Finset (Finset R)) = (insert r S).powerset := by
    simp [S,insert_erase]
  have a : r ∉ S := notMem_erase _ _
  rw [e,sum_powerset_insert a,sum_powerset_insert a,← sum_add_distrib,
    ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun B h ↦ ?_
  have j : r ∉ B := fun k ↦ a ((mem_powerset.mp h) k)
  have d : coin p (insert r B) = p *
      ∏ i ∈ S, if i ∈ B then p else 1-p := by
    unfold coin
    rw [show (univ : Finset R) = insert r S by simp [S,insert_erase],prod_insert a,if_pos (mem_insert_self _ _)]
    congr 1
    exact prod_congr rfl fun i hi ↦ by simp [(mem_erase.mp hi).1]
  have c : coin p B = (1-p) * ∏ i ∈ S, if i ∈ B then p else 1-p := by
    unfold coin
    rw [show (univ : Finset R) = insert r S by simp [S,insert_erase],prod_insert a,if_neg j]
  rw [if_neg j,if_pos (mem_insert_self _ _),insert_idem,c,d]
  ring
lemma coin_cost (p : ℝ) (b : R → ℝ) :
    (∑ B : Finset R, coin p B * ∑ r ∈ B, b r) = p * ∑ r, b r := by
  have h (B : Finset R) : (∑ r ∈ B, b r) = ∑ r, if r ∈ B then b r else 0 := by
    simp [← sum_filter]
  simp_rw [h,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [coin_add p i (fun _ ↦ b i),← sum_mul,coin_sum,one_mul,if_pos (mem_univ i)]
lemma coin_pair (p : ℝ) (r t : R) (d : r ≠ t) :
    (∑ B : Finset R, if r ∈ B ∧ t ∈ B then coin p B else 0) = p^2 := by
  have h := coin_add p r (fun B ↦ if t ∈ B then (1:ℝ) else 0)
  have k := coin_add p t (fun _ ↦ 1)
  simp only [mul_one, coin_sum] at k
  simp only [mem_insert,d.symm,false_or,mul_ite,mul_one,mul_zero,k,← ite_and] at h
  simpa [sq] using h
end FilterRank
namespace FilterRank
variable {R : Type*} [Fintype R] [DecidableEq R]
lemma tails {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (r : R) (K : ℕ) :
    (∑ B : Finset R, if r ∈ B ∧ K < B.card then coin p B else 0) * K ≤
      p * (p * Fintype.card R + 1) := by
  have g := coin_cost p (fun _ : R ↦ 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at g
  calc
    _ ≤ ∑ B : Finset R, if r ∈ B then coin p B * B.card else 0 := by
      rw [sum_mul]
      refine sum_le_sum fun B _ ↦ ?_
      have := coin_nn hp hp' B
      by_cases k : r ∈ B
      · rw [if_pos k]
        split
        · rename_i h; exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.2.le) this
        · rw [zero_mul]; positivity
      · simp [k]
    _ ≤ _ := by
      rw [coin_add p r (fun B ↦ B.card)]
      have t : (∑ B : Finset R, coin p B * ((B.card:ℝ) + 1)) = p * Fintype.card R + 1 := by
        simp only [mul_add, mul_one, sum_add_distrib, coin_sum, g]
      rw [← t]
      apply mul_le_mul_of_nonneg_left _ hp
      refine sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left ?_ (coin_nn hp hp' _)
      exact_mod_cast card_insert_le _ _
lemma few (K : ℕ) :
    ((univ : Finset (Finset R)).filter fun B ↦ B.card ≤ K).card ≤
      (K+1) * (Fintype.card R + 1)^K := by
  let s := (univ : Finset R)
  have l : ((univ : Finset (Finset R)).filter fun B ↦ B.card ≤ K) ⊆
      (range (K+1)).biUnion (fun i ↦ s.powersetCard i) := by
    intro B h
    exact mem_biUnion.mpr ⟨B.card,mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  refine (card_le_card l).trans (card_biUnion_le.trans ?_)
  rw [show (K+1) * (Fintype.card R + 1)^K = ∑ _i ∈ range (K+1), (Fintype.card R+1)^K by simp]
  refine sum_le_sum fun i hi ↦ ?_
  rw [card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by simp [s] :
    s.card ≤ Fintype.card R + 1) i).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hi))))
end FilterRank
namespace FilterRank.Chart
variable {A R I : Type*} [DecidableEq A] [DecidableEq R] [LinearOrder I]
variable (c : Chart A R)
/- 允许先删至多 n 个点，再取 rate 的最小可能值。按反序合并各块时，用这部分删点额度排除低成本前驱。 -/
def robust (B : Finset R) (X : Finset A) (n : ℕ) :=
  (X.powerset.filter fun D ↦ D.card ≤ n).inf' (by exact ⟨∅, by simp⟩) fun D ↦ c.rate B (X \ D)
lemma trim (B : Finset R) (X : Finset A) (n : ℕ) :
    ∃ D, D.card ≤ n ∧ c.rate B (X \ D) = c.robust B X n := by
  classical
  let s := X.powerset.filter fun D ↦ D.card ≤ n
  have h : ∅ ∈ s := by simp [s]
  obtain ⟨D,a,d⟩ := exists_min_image s (fun D ↦ c.rate B (X \ D)) ⟨_,h⟩
  exact ⟨D,(mem_filter.mp a).2,le_antisymm (le_inf' _ _ d) (inf'_le _ a)⟩
lemma robust_le {X Y : Finset A} (B : Finset R) {n : ℕ} (k : X ⊆ Y)
    {D : Finset A} (h : D.card ≤ n) : c.robust B X n ≤ c.rate B (Y \ D) := by
  have e : X ∩ D ∈ X.powerset.filter fun S ↦ S.card ≤ n :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,
      (card_le_card inter_subset_right).trans h⟩
  refine le_trans (inf'_le _ e) (c.mono (Subset.rfl) ?_)
  simp only [subset_iff,mem_sdiff,mem_inter]
  grind
lemma pack (B : Finset R) (X : Finset A) (F : I → Finset A) (t : Finset I)
    (sub : ∀ i ∈ t, F i ⊆ X) (d : ∀ i ∈ t, ∀ j ∈ t, i < j →
      ∀ x ∈ F i, ∀ y ∈ F j, x ≠ y ∧ c.col x y ∈ B)
    (u : ℝ) (n : ℕ)
    (few : ∀ i ∈ t, ∀ Q : Finset A, Q.card ≤ c.rate B X →
      (∀ y ∈ Q, ∃ j ∈ t, i < j ∧ y ∈ F j) →
      ((F i).filter fun x ↦ ∃ y ∈ Q, c.d x y < u).card ≤ n)
    (b : (2:ℝ)*c.rate B X ≤ min c.Z (c.cap u)) :
    ∑ i ∈ t, c.robust B (F i) n ≤ c.rate B X := by
  classical
  suffices ∃ P, P ⊆ X ∧ c.valid B P ∧ (∀ x ∈ P, ∃ i ∈ t, x ∈ F i) ∧
      ∑ i ∈ t, c.robust B (F i) n ≤ P.card by
    obtain ⟨P,h,g,_,q⟩ := this
    exact q.trans (c.bound h g)
  induction t using Finset.induction_on_min with
  | empty =>
    have := c.z
    exact ⟨∅,empty_subset _,by simp [valid,show 0 ≤ c.Z by linarith],by simp,by simp⟩
  | @insert i t k ih =>
    have e : i ∉ t := fun a ↦ (k i a).false
    have l : t ⊆ insert i t := subset_insert _ _
    have h := mem_insert_self i t
    obtain ⟨Q,a,g,w,f⟩ := ih (fun j y ↦ sub _ (l y))
      (fun j y m z ↦ d _ (l y) _ (l z))
      (fun j y U v r ↦ few j (l y) U v (fun x q ↦ by
        obtain ⟨m,jm,jl,mx⟩ := r x q
        exact ⟨m,l jm,jl,mx⟩))
    let D := (F i).filter fun x ↦ ∃ y ∈ Q, c.d x y < u
    have hd : D.card ≤ n := few i h Q (c.bound a g) fun y z ↦ by
      obtain ⟨j,jt,jy⟩ := w y z
      exact ⟨j,l jt,k j jt,jy⟩
    obtain ⟨P,p,v,eq⟩ := c.exists_rate B (F i \ D)
    have j := p.trans sdiff_subset
    have r : ∀ x ∈ P, ∀ y ∈ Q, x ≠ y ∧ c.col x y ∈ B ∧ u ≤ c.d x y := by
      intro x y z m
      obtain ⟨o,t',zz⟩ := w z m
      have s := d i h o (l t') (k o t') x (j y) z zz
      exact ⟨s.1,s.2,not_lt.mp fun b ↦
        (mem_sdiff.mp (p y)).2 (mem_filter.mpr ⟨j y,z,m,b⟩)⟩
    have y := j.trans (sub i h)
    have m : ((P ∪ Q).card : ℝ) ≤ min c.Z (c.cap u) := by
      refine le_trans ?_ b
      rw [two_mul]
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add (c.bound y v) (c.bound a g))
    refine ⟨P ∪ Q,union_subset y a,c.merge v g r m,?_,?_⟩
    · intro x u
      rcases mem_union.mp u with u|u
      · exact ⟨i,h,j u⟩
      obtain ⟨j,k,q⟩ := w x u
      exact ⟨j,l k,q⟩
    · have dd : Disjoint P Q := disjoint_left.mpr fun x q m ↦ (r x q x m).1 rfl
      rw [sum_insert e,card_union_of_disjoint dd,eq]
      exact Nat.add_le_add (c.robust_le _ Subset.rfl hd) f
end FilterRank.Chart
namespace FilterRank.Chart
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
variable (c : Chart A R)
def height (X : Finset A) : ℝ := ∑ r, (c.ht X r : ℝ)
def val (B : Finset R) (X : Finset A) := log (c.rate B X)
/- 按 rate 的负幂重新加权独立抽样分布。目标函数的极大性给出任意子集上的平均对数损失上界。 -/
def part (p t : ℝ) (X : Finset A) := ∑ B, coin p B * exp (-t*c.val B X)
def prob (p t : ℝ) (X : Finset A) (B : Finset R) :=
  coin p B * exp (-t*c.val B X) / c.part p t X
def obj (p t C k : ℝ) (X : Finset A) :=
  log X.card + C/(p*t) * log (c.part p t X) - k*c.height X
lemma hl {X : Finset A} (h : X.Nonempty) (B : Finset R) :
    0 ≤ c.val B X := log_nonneg (by exact_mod_cast c.lower B h)
lemma hu (X : Finset A) (B : Finset R) : c.val B X ≤ log c.Z :=
  by
  by_cases h : c.rate B X = 0
  · simpa [val,h] using log_nonneg c.z
  exact log_le_log (by positivity) (c.upper B X)
lemma vm {X Y : Finset A} (h : X.Nonempty) (k : X ⊆ Y) (B : Finset R) :
    c.val B X ≤ c.val B Y :=
  log_le_log (by exact_mod_cast c.lower B h) (by exact_mod_cast c.mono Subset.rfl k (B:=B))
variable {p t C k : ℝ} (hp : 0 < p) (hh : p ≤ 1) (ht : 0 < t)
include hp hh ht
lemma bounds {X : Finset A} (x : X.Nonempty) :
    exp (-t*log c.Z) ≤ c.part p t X ∧ c.part p t X ≤ 1 := by
  have h := coin_sum (R:=R) p
  constructor
  · calc
      _ = ∑ B : Finset R, coin p B * exp (-t * log c.Z) := by rw [← sum_mul,h,one_mul]
      _ ≤ _ := sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (c.hu X B) (neg_nonpos.mpr ht.le))) (coin_nn hp.le hh B)
  · exact le_trans (sum_le_sum fun B _ ↦ mul_le_of_le_one_right (coin_nn hp.le hh B)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (c.hl x B)))) h.le
lemma positive {X : Finset A} (x : X.Nonempty) : 0 < c.part p t X :=
  (exp_pos _).trans_le (c.bounds hp hh ht x).1
lemma loss {X Y : Finset A} (x : X.Nonempty) (y : Y.Nonempty) (hc : 0 < C)
    (h : c.obj p t C k Y ≤ c.obj p t C k X) :
    C / p * ∑ B, c.prob p t X B * (c.val B X - c.val B Y) ≤
      log X.card - log Y.card - k * (c.height X - c.height Y) := by
  have d (D : Finset A) (a : D.Nonempty) (B : Finset R) : 0 < (c.rate B D:ℝ) :=
    by exact_mod_cast c.lower B a
  have z := logLoss univ (coin p) (fun B ↦ c.rate B X) (fun B ↦ c.rate B Y)
    (fun i _ ↦ d _ x i) (fun i _ ↦ d _ y i) (fun i _ ↦ coin_nn hp.le hh i)
    (t:=t) (W:=c.part p t Y) (c.positive hp hh ht x) rfl rfl
  unfold obj at h
  refine le_trans (b := C/(p*t) * (log (c.part p t Y) - log (c.part p t X))) ?_ (by linarith)
  rw [show C/p = C/(p*t)*t by field_simp, mul_assoc]
  exact mul_le_mul_of_nonneg_left z (by positivity)
lemma good {X : Finset A} (x : X.Nonempty) (r : R) (K : ℕ) (hk : 0 < K) (U H : ℝ)
    (h : ∀ B, c.val (insert r B) X ≤ log H + c.val B X) :
    p * exp (-t*log H) - (p*exp (-t*U) + p*(p*Fintype.card R+1)/K) / c.part p t X ≤
      ∑ B, if r ∈ B ∧ c.val B X ≤ U ∧ B.card ≤ K then c.prob p t X B else 0 := by
  have m := c.positive hp hh ht x
  let z (B : Finset R) := coin p B * exp (-t*c.val B X)
  have lo : p * exp (-t*log H) * c.part p t X ≤
      ∑ B, if r ∈ B then z B else 0 := by
    unfold z
    rw [coin_add p r (fun B ↦ exp (-t*c.val B X)),part,mul_assoc,mul_sum _ _ (exp _)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) hp.le
    intro B _
    rw [mul_left_comm,← exp_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (h _) (by linarith))) (coin_nn hp.le hh _)
  have big := coin_add p r (fun _ ↦ exp (-t*U))
  rw [← sum_mul,coin_sum,one_mul] at big
  have u := (le_div_iff₀ (show (0:ℝ) < K by positivity)).mpr (tails hp.le hh r K)
  have gg :
      (∑ B, if r ∈ B then z B else 0) ≤
      (∑ B, if r ∈ B ∧ c.val B X ≤ U ∧ B.card ≤ K then z B else 0) +
      ((∑ B, if r ∈ B then coin p B * exp (-t*U) else 0) +
      ∑ B, if r ∈ B ∧ K < B.card then coin p B else 0) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun B _ ↦ ?_
    have a := coin_nn hp.le hh B
    have b := mul_nonneg a (exp_pos (-t*U)).le
    have d : z B ≤ coin p B :=
      mul_le_of_le_one_right a (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (c.hl x B)))
    by_cases e : c.val B X ≤ U
    · split_ifs <;> first | linarith | grind
    · have := mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge e) (neg_nonpos.mpr ht.le))) a
      unfold z
      split_ifs <;> first | linarith | grind
  rw [big] at gg
  have cv (B : Finset R) (D : Prop) [Decidable D] :
      (if D then c.prob p t X B else 0) = (if D then z B else 0) / c.part p t X := by
    split <;> simp [prob,z]
  simp only [cv,← sum_div]
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ m]
  exact (lo.trans gg).trans (add_le_add le_rfl (add_le_add le_rfl u))
end FilterRank.Chart
namespace FilterRank
open Filter Topology
/- 逐个移去概率较小的组。利用可求和的上界，可从总反转概率得到一个与组数无关的正下界。 -/
lemma density {D : ℝ} (d : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ ∀ {R : Type} [DecidableEq R] [Fintype R] (P : R → ℝ),
      1/2 ≤ ∑ r, P r →
      (∀ S : Finset R, S.Nonempty → ∃ r ∈ S, P r ≤ D / (S.card : ℝ) ^ (1.5:ℝ)) →
      ∃ r, η ≤ P r := by
  let f (j : ℕ) := D / ((j:ℝ)+1) ^ (1.5:ℝ)
  have hf (i) : 0 < f i := by unfold f; positivity
  have hs : Summable f := by
    have h := ((Real.summable_one_div_nat_add_rpow 1 1.5).mpr (by norm_num)).mul_left D
    have e (i : ℕ) : |(i:ℝ) + 1| = (i:ℝ) + 1 := abs_of_pos (by positivity)
    simpa [f,e,div_eq_mul_inv] using h
  have g : Tendsto (fun y : ℝ ↦ ∑' j, min y (f j)) (𝓝[>] 0) (𝓝 (∑' _j : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
    · intro i
      simpa [min_eq_left (hf i).le] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0)
          (tendsto_id.min (tendsto_const_nhds (x:=f i)) : Tendsto _ (𝓝 (0:ℝ)) _))
    filter_upwards [self_mem_nhdsWithin] with y hy i
    have a : 0 < y := hy
    rw [Real.norm_of_nonneg (le_min a.le (hf i).le)]
    exact min_le_right _ _
  simp only [tsum_zero] at g
  obtain ⟨η,h,b⟩ := ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=(0:ℝ))).and (g.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2)))).exists
  have e : 0 < η := h
  refine ⟨η,e,?_⟩
  intro R _ _ P k H
  by_contra! y
  have u (S : Finset R) : ∑ r ∈ S, P r ≤ ∑ j ∈ range S.card, min η (f j) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with h|h
      · simp [h]
      obtain ⟨r,m,t⟩ := H S h
      have a := ih _ (erase_ssubset m)
      have v : S.card = (S.erase r).card + 1 := (card_erase_add_one m).symm
      rw [← sum_erase_add _ _ m,v,sum_range_succ]
      apply add_le_add a
      exact le_min (y r).le (by simpa [f,v] using t)
  have z (i) : 0 ≤ min η (f i) := le_min e.le (hf _).le
  exact b.not_ge (k.trans ((u univ).trans (Summable.sum_le_tsum _
    (fun i _ ↦ z i) (Summable.of_nonneg_of_le z (fun _ ↦ min_le_right _ _) hs))))
end FilterRank
namespace FilterRank
variable {A R Z : Type} [DecidableEq A] [DecidableEq R] [DecidableEq Z]
def fiber (Y : Finset A) (f : A → Z) (x : A) := Y.filter fun i ↦ f i = f x
lemma push (Y : Finset A) (f : A → Z) (μ : A → ℝ) (g : A → ℝ) (b : ℝ) (nn : ∀ i ∈ Y, 0 ≤ μ i)
    (y : ∀ x ∈ Y, mass μ (fiber Y f x) * exp (g x) ≤ b) :
    ∑ i ∈ Y, μ i * exp (g i) ≤ (Y.image f).card * b := by
  rw [← sum_fiberwise_of_maps_to (fun i h ↦ mem_image_of_mem f h)]
  refine sum_le_card_nsmul _ _ b ?_ |>.trans_eq (nsmul_eq_mul _ _)
  intro z hz
  let D := Y.filter fun i ↦ f i = z
  obtain ⟨x,k,q⟩ := mem_image.mp hz
  obtain ⟨j,e,t⟩ := exists_max_image D g ⟨x,mem_filter.mpr ⟨k,q⟩⟩
  obtain ⟨m,n⟩ := mem_filter.mp e
  have h := y j m
  rw [fiber,n,mass,sum_mul] at h
  exact (sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (exp_le_exp.mpr (t i hi)) (nn i (mem_filter.mp hi).1)).trans h
lemma sparse_bound (Y : Finset A) (f : A → Z) (μ : A → ℝ) (S : Finset R)
    (h : S.Nonempty) (u : ∀ i ∈ Y, 0 ≤ μ i) (w : mass μ Y = 1)
    (m : (Y.image f).card ≤ 64*S.card^6) (I : R → A → Prop) [∀ r, DecidablePred (I r)]
    {k : ℝ} (a : 0 < k)
    (d : ∀ i ∈ Y, mass μ (fiber Y f i) * exp (k * (S.filter fun r ↦ I r i).card) ≤ 2) :
    ∃ r ∈ S, mass μ (Y.filter (I r)) ≤ (32/k) * (S.card : ℝ) ^ (1/4:ℝ) / S.card := by
  let g i := k * (S.filter fun r ↦ I r i).card
  have b := push Y f μ g 2 u d
  have c := logWeight Y μ (fun i ↦ exp (g i)) u w (fun _ _ ↦ exp_pos _)
  have l : cost Y μ (fun i ↦ exp (g i)) = k * ∑ r ∈ S, mass μ (Y.filter (I r)) := by
    simp only [cost,log_exp,mass,sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    dsimp [g]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    ring
  have v : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr h
  have e : exp (k * ∑ r ∈ S, mass μ (Y.filter (I r))) ≤ 128 * (S.card:ℝ)^6 := by
    rw [← l]
    refine (c.trans b).trans ?_
    have p : ((Y.image f).card:ℝ) ≤ 64*(S.card:ℝ)^6 := by exact_mod_cast m
    linarith
  rw [← le_log_iff_exp_le (by positivity),log_mul (by norm_num) (by positivity),log_pow] at e
  have j := log_le_rpow_div v.le (by norm_num : (0:ℝ)<1/4)
  have x : (1:ℝ) ≤ (S.card:ℝ) ^ (1/4:ℝ) :=
    one_le_rpow (by exact_mod_cast card_pos.mpr h) (by norm_num)
  have z : log 128 ≤ 7 := by
    rw [show (128:ℝ) = 2^7 by norm_num,log_pow]
    have := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num; linarith
  by_contra! q
  have i := sum_lt_sum_of_nonempty h q
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_div_cancel_left₀ _ v.ne'] at i
  have o := mul_lt_mul_of_pos_left i a
  rw [← mul_assoc,mul_div_cancel₀ _ a.ne'] at o
  norm_num at e
  linarith
end FilterRank
namespace FilterRank
variable {A : Type} [DecidableEq A] {Y : Finset A} {μ : A → ℝ} {o : A → ℕ}
lemma mm (h : ∀ i ∈ Y, 0 ≤ μ i) {X Z : Finset A} (a : X ⊆ Z) (b : Z ⊆ Y) :
  mass μ X ≤ mass μ Z := sum_le_sum_of_subset_of_nonneg a fun i x _ ↦ h i (b x)
lemma mp (h : ∀ i ∈ Y, 0 ≤ μ i) {X : Finset A} (a : X ⊆ Y) :
  0 ≤ mass μ X := sum_nonneg fun i x ↦ h i (a x)
def rank (Y : Finset A) (μ : A → ℝ) (o : A → ℕ) (x : A) :=
  mass μ (Y.filter fun j ↦ o j < o x)
def bin (Y : Finset A) (μ : A → ℝ) (o : A → ℕ) (m : ℕ) (x : A) :=
  ⌊(m:ℝ)*rank Y μ o x⌋₊
lemma bmono (h : ∀ i ∈ Y, 0 ≤ μ i) {x y : A} (m : ℕ) (l : o x ≤ o y) :
    bin Y μ o m x ≤ bin Y μ o m y := by
  apply Nat.floor_mono
  refine mul_le_mul_of_nonneg_left (mm h ?_ (filter_subset _ _)) (by positivity)
  intro i a
  exact mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.trans_le l⟩
lemma ble (h : ∀ i ∈ Y, 0 ≤ μ i) (b : mass μ Y = 1) (x : A) (m : ℕ) :
    bin Y μ o m x ≤ m := by
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_right (by positivity) ((mm h (filter_subset _ _) Subset.rfl).trans b.le)
lemma bs (h : ∀ i ∈ Y, 0 ≤ μ i) (j : Function.Injective o)
    {m : ℕ} (d : 0 < m) (b : ∀ i ∈ Y, μ i ≤ 1/(m:ℝ)) (x : A) :
    mass μ (fiber Y (bin Y μ o m) x) ≤ 2/(m:ℝ) := by
  let F := fiber Y (bin Y μ o m) x
  rcases F.eq_empty_or_nonempty with u|u
  · change mass μ F ≤ _
    rw [u]; simp [mass]; positivity
  obtain ⟨l,a,c⟩ := exists_min_image F o u
  obtain ⟨r,e,f⟩ := exists_max_image F o u
  let B i := Y.filter fun y ↦ o y < o i
  have k : Disjoint (B l) F := disjoint_left.mpr fun i x y ↦ ((mem_filter.mp x).2).not_ge (c i y)
  have t : B l ∪ F ⊆ insert r (B r) := by
    intro i g
    have s : i ∈ Y ∧ o i ≤ o r := by
      rcases mem_union.mp g with q|q
      · exact ⟨(mem_filter.mp q).1,((mem_filter.mp q).2.trans_le (c r e)).le⟩
      exact ⟨(mem_filter.mp q).1,f _ q⟩
    exact mem_insert.mpr (s.2.eq_or_lt.imp (fun v ↦ j v) (fun w ↦ mem_filter.mpr ⟨s.1,w⟩))
  have y := (mem_filter.mp e).1
  have w := mm h t (insert_subset y (filter_subset _ _))
  have z : r ∉ B r := by simp [B]
  unfold mass at w
  rw [sum_union k,sum_insert z] at w
  change rank Y μ o l + mass μ F ≤ μ r + rank Y μ o r at w
  have A : 0 ≤ rank Y μ o l := mp h (filter_subset _ _)
  have p := Nat.floor_le (show 0 ≤ (m:ℝ)*rank Y μ o l by positivity)
  have q := Nat.lt_floor_add_one ((m:ℝ)*rank Y μ o r)
  have g := (mem_filter.mp e).2.trans (mem_filter.mp a).2.symm
  change ⌊(m:ℝ)*rank Y μ o r⌋₊ = ⌊(m:ℝ)*rank Y μ o l⌋₊ at g
  rw [g] at q
  have M : (0:ℝ) < m := by positivity
  have P : rank Y μ o r - rank Y μ o l ≤ 1/(m:ℝ) := by
    rw [le_div_iff₀ M]; linarith
  change mass μ F ≤ _
  linarith [b r y,show (2:ℝ)/m=2*(1/m) by ring]
lemma stepBin (h : ∀ i ∈ Y, 0 ≤ μ i) {n m : ℕ} (d : 0 < n)
    {x y : A} (k : bin Y μ o (m*n) x = bin Y μ o (m*n) y) :
    bin Y μ o m x = bin Y μ o m y := by
  have q (i : A) : bin Y μ o (m*n) i / n = bin Y μ o m i := by
    unfold bin
    rw [← Nat.floor_div_natCast, Nat.cast_mul,mul_right_comm,mul_div_cancel_right₀ _ (by positivity)]
  rw [← q x,← q y,k]
end FilterRank
namespace FilterRank
open scoped Classical
variable {A R : Type} [DecidableEq A] [DecidableEq R]
def pattern (K : Finset (A → Bool)) (x : A) := K.filter fun g ↦ g x = true
lemma same {K : Finset (A → Bool)} {x y : A} (h : pattern K x = pattern K y)
    (g) (j : g ∈ K) : g x = g y := by
  have i : g ∈ pattern K x ↔ g ∈ pattern K y := by rw [h]
  simp [pattern,j] at i; exact i
structure Plane (c : Chart A R) where
  o : R → Bool → A → ℕ
  inj : ∀ r b, Function.Injective (o r b)
  edge : ∀ r x y, x ≠ y →
    (c.col x y = r ↔ (∀ b, o r b x < o r b y) ∨ (∀ b, o r b y < o r b x))
  family : (A → Bool) → Prop
  cut : ∀ r b g, (∀ x y, o r b x ≤ o r b y → g x = true → g y = true) → family g
  count : ∀ (Y : Finset A) (K : Finset (A → Bool)), (∀ f ∈ K, family f) →
    (Y.image (pattern K)).card ≤ (K.card + 1)^2
namespace Plane
variable {c : Chart A R} (U : Plane c)
def cells (Y : Finset A) (μ : A → ℝ) (r : R) (m : ℕ) (x : A) (b : Bool) :=
  bin Y μ (U.o r b) m x
def cuts (Y : Finset A) (μ : A → ℝ) (r : R) (m : ℕ) :=
  ((univ : Finset Bool) ×ˢ range m).image fun p ↦
    fun i ↦ decide (p.2 < U.cells Y μ r m i p.1)
lemma cardCuts (Y : Finset A) (μ : A → ℝ) (r : R) (m : ℕ) :
    (U.cuts Y μ r m).card ≤ 2*m := card_image_le.trans (by simp)
lemma ok {Y : Finset A} {μ : A → ℝ} (h : ∀ i ∈ Y, 0 ≤ μ i) (r : R) (m : ℕ) :
    ∀ g ∈ U.cuts Y μ r m, U.family g := by
  intro g e
  obtain ⟨⟨b,n⟩,_,rfl⟩ := mem_image.mp e
  apply U.cut r b
  intro i j k
  dsimp only [cells]
  exact fun t ↦ decide_eq_true ((of_decide_eq_true t).trans_le (bmono h m k))
lemma label {Y : Finset A} {μ : A → ℝ} (h : ∀ i ∈ Y, 0 ≤ μ i) (v : mass μ Y = 1)
    (r : R) (m : ℕ) {x y : A} (a : ∀ g ∈ U.cuts Y μ r m, g x = g y) :
    U.cells Y μ r m x = U.cells Y μ r m y := by
  funext b
  have d (n) (e : n < m) :
      n < U.cells Y μ r m x b ↔ n < U.cells Y μ r m y b := by
    have k := a _ (mem_image_of_mem (fun p : Bool × ℕ ↦
      fun i ↦ decide (p.2 < U.cells Y μ r m i p.1))
      (show (b,n) ∈ univ ×ˢ range m from mem_product.mpr ⟨mem_univ _,mem_range.mpr e⟩))
    exact decide_eq_decide.mp k
  have l (i : A) : U.cells Y μ r m i b ≤ m := ble h v _ _
  by_contra! e
  rcases lt_or_gt_of_ne e with k|k
  · exact lt_irrefl _ ((d _ (k.trans_le (l y))).mpr k)
  exact lt_irrefl _ ((d _ (k.trans_le (l x))).mp k)
include U in
lemma rate (r : R) (X : Finset A) (B : Finset R) :
    c.rate (insert r B) X ≤ c.ht X r * c.rate B X := by
  apply c.rateInsert _ _ _ _ (U.inj r false)
  intro x y z f g h j
  have v {i j} (a : U.o r false i < U.o r false j) (b : c.col i j = r) :
      ∀ m, U.o r m i < U.o r m j :=
    ((U.edge r i j (ne_of_apply_ne _ a.ne)).mp b).resolve_right fun t ↦ a.not_gt (t false)
  exact (U.edge r x z (ne_of_apply_ne _ (f.trans g).ne)).mpr (.inl fun m ↦ (v f h m).trans (v g j m))
end Plane
end FilterRank
namespace FilterRank
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
open scoped Classical
def pairs (Y : Finset A) (μ : A → ℝ) (p : A → A → Prop) :=
  ∑ i ∈ Y, μ i * mass μ (Y.filter (p i))
def probEdge (c : Chart A R) (Y : Finset A) (μ : A → ℝ) (r : R) :=
  pairs Y μ fun i j ↦ i ≠ j ∧ c.col i j = r
lemma many (c : Chart A R) (Y : Finset A) (μ : A → ℝ)
    (h : ∀ i ∈ Y, 0 ≤ μ i) (v : mass μ Y = 1) (a : ∀ i ∈ Y, μ i ≤ 1/2) :
    1/2 ≤ ∑ r, probEdge c Y μ r := by
  unfold probEdge pairs
  rw [sum_comm]
  calc
    _ = ∑ i ∈ Y, μ i * (1/2) := by unfold mass at v; rw [← sum_mul,v,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (h i hi)
      simp only [mass,sum_filter]
      rw [sum_comm]
      have t : ∑ j ∈ Y, (if i ≠ j then μ j else 0) = 1 - μ i := by
        rw [← sum_filter, show Y.filter (fun j ↦ i ≠ j) = Y.erase i by ext; simp [ne_comm,and_comm]]
        exact eq_sub_of_add_eq ((sum_erase_add _ _ hi).trans v)
      have e j : (∑ r : R, if i ≠ j ∧ c.col i j = r then μ j else 0) =
          if i ≠ j then μ j else 0 := by
        by_cases b : i = j <;> simp [b]
      simp_rw [e,t]
      linarith [a i hi]
lemma close (Y : Finset A) (μ : A → ℝ) (h : ∀ i ∈ Y, 0 ≤ μ i)
    (v : mass μ Y = 1) (p : A → A → Prop) (I : A → Prop) [DecidablePred I]
    (f : Bool → A → ℕ) (u : ℝ) (b : ∀ t x, mass μ (fiber Y (f t) x) ≤ u)
    (g : ∀ i ∈ Y, ∀ j ∈ Y, p i j → (∀ t, f t i ≠ f t j) → I i ∧ I j) :
    pairs Y μ p ≤ mass μ (Y.filter I)^2 + 2*u := by
  let M := Y.filter I
  have q (i) (hi : i ∈ Y) :
      mass μ (Y.filter (p i)) ≤ (if I i then mass μ M else 0) + (u+u) := by
    let D := Y.filter fun j ↦ I i ∧ I j
    have e : (if I i then mass μ M else 0) = mass μ D := by
      by_cases k : I i <;> simp [D,k,M,mass]
    rw [e]
    refine le_trans ?_ (add_le_add le_rfl (add_le_add (b false i) (b true i)))
    simp only [mass,D,fiber,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun j hj ↦ ?_
    have := h j hj
    have z := g i hi j hj
    simp only [Bool.forall_bool] at z
    split_ifs <;> grind
  refine le_trans (sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (q i hi) (h _ hi)) ?_
  simp_rw [mul_add,mul_ite,mul_zero]
  rw [sum_add_distrib,← sum_filter,← sum_mul]
  unfold mass at v
  rw [sum_add_distrib,← sum_mul,v]
  simp only [M,mass]
  exact le_of_eq (by ring)
lemma promote {B : ℝ} (b : 0 < B) {P : ℝ} {n : ℕ} (g : 0 < n)
    (a : P ≤ (B*(n:ℝ)^(1/4:ℝ)/n)^2+2*(2/(n^2:ℕ))) :
    P ≤ (B^2+4)/(n:ℝ)^(1.5:ℝ) := by
  have v : (0:ℝ) < n := by positivity
  have i : (1:ℝ) ≤ n := by exact_mod_cast g
  have t : (n:ℝ)^(1.5:ℝ) ≤ (n:ℝ)^2 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le i (by norm_num)
  have e : ((n:ℝ)^(1/4:ℝ))^2*(n:ℝ)^(1.5:ℝ) = (n:ℝ)^2 := by
    rw [sq,← rpow_add v,← rpow_add v,show (1/4:ℝ)+1/4+1.5 = (↑(2:ℕ):ℝ) by norm_num,rpow_natCast]
  refine a.trans ?_
  push_cast
  rw [div_pow,mul_pow]
  field_simp
  nlinarith [congrArg (fun x : ℝ ↦ B^2*x) e]
end FilterRank
namespace FilterRank
open scoped Classical
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
lemma dense {c : Chart A R} (U : Plane c) (Y : Finset A) (μ : A → ℝ)
    (h : ∀ i ∈ Y, 0 ≤ μ i) (v : mass μ Y = 1)
    (l : ∀ i ∈ Y, μ i ≤ 1/2) (b : ∀ i ∈ Y, μ i ≤ 1/(Fintype.card R ^ 2:ℕ))
    {k : ℝ} (a : 0 < k)
    (H : ∀ X ⊆ Y, mass μ X * exp (k * (c.height Y - c.height X)) ≤ 2)
    {η : ℝ}
    (p : ∀ P : R → ℝ, 1/2 ≤ ∑ r, P r →
      (∀ S : Finset R, S.Nonempty →
        ∃ r ∈ S, P r ≤ ((32/k)^2+4) / (S.card:ℝ)^(1.5:ℝ)) → ∃ r, η ≤ P r) :
    ∃ r, η ≤ probEdge c Y μ r := by
  apply p _ (many c _ _ h v l)
  intro S e
  let m := S.card^2
  have q : 0 < S.card := card_pos.mpr e
  have d : 0 < m := by unfold m; positivity
  have g : ∀ i ∈ Y, μ i ≤ 1/(m:ℝ) := fun i j ↦
    (b i j).trans (one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le.mpr (Nat.pow_le_pow_left (card_le_univ S) 2)))
  let K := S.biUnion fun r ↦ U.cuts Y μ r m
  let f := pattern K
  have M : (Y.image f).card ≤ 64*S.card^6 := by
    have n : K.card ≤ S.card * (2*m) := by
      refine card_biUnion_le.trans ?_
      simpa using sum_le_card_nsmul S (fun r ↦ (U.cuts Y μ r m).card) (2*m)
        (fun i _ ↦ U.cardCuts _ _ _ _)
    have w : K.card+1 ≤ 8*S.card^3 := by
      unfold m at n
      nlinarith [show 0<S.card^3 by positivity]
    refine (U.count Y K ?_).trans ((Nat.pow_le_pow_left w 2).trans_eq (by ring))
    intro i j
    obtain ⟨r,_,z⟩ := mem_biUnion.mp j
    exact U.ok h _ _ _ z
  let F i := fiber Y f i
  let I r i := c.ht (F i) r < c.ht Y r
  have C i (j : i ∈ Y) :
      mass μ (F i) * exp (k*(S.filter fun r ↦ I r i).card) ≤ 2 := by
    have t : F i ⊆ Y := filter_subset _ _
    refine le_trans ?_ (H _ t)
    apply mul_le_mul_of_nonneg_left _ (mp h t)
    rw [exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ a.le
    rw [Chart.height,Chart.height,← sum_sub_distrib]
    let z r := (c.ht Y r:ℝ) - c.ht (F i) r
    have nn r : 0 ≤ z r := sub_nonneg.mpr (Nat.cast_le.mpr (c.hmono t r))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.filter fun r ↦ I r i))
      (fun r _ _ ↦ nn r))
    rw [show ((S.filter fun r ↦ I r i).card : ℝ) =
      ∑ _r ∈ S.filter (fun r ↦ I r i), (1:ℝ) by simp]
    refine sum_le_sum fun r w ↦ ?_
    have m : c.ht (F i) r + 1 ≤ c.ht Y r := (mem_filter.mp w).2
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast m
  obtain ⟨r,z,u⟩ := sparse_bound Y f μ S e h v M I a C
  have inc i (y : i ∈ Y) j (w : j ∈ Y) (t : i ≠ j) (n : c.col i j = r)
      (a : ∀ b, U.cells Y μ r m i b ≠ U.cells Y μ r m j b) : I r i := by
    apply c.hstep (filter_subset _ _) w
    intro x y
    have E := U.label h v r m fun g j ↦ same (mem_filter.mp y).2 g (mem_biUnion.mpr ⟨r,z,j⟩)
    have W (b) : U.cells Y μ r m x b = U.cells Y μ r m i b := congrFun E b
    have X : x ≠ j := fun e ↦ a false ((W false).symm.trans (congrArg (fun x ↦ U.cells Y μ r m x false) e))
    refine ⟨X,(U.edge _ _ _ X).mpr ?_⟩
    rcases (U.edge r i j t).mp n with o|o
    · left; intro b
      have q := bmono h m (o b).le
      exact lt_of_not_ge fun k ↦ a b (le_antisymm q ((bmono h m k).trans_eq (W b)))
    right; intro b
    have q := bmono h m (o b).le
    exact lt_of_not_ge fun k ↦ a b (le_antisymm ((W b).symm.le.trans (bmono h m k)) q)
  refine ⟨r,z,promote (by positivity : 0 < 32/k) q ?_⟩
  refine le_trans (close Y μ h v (fun i j ↦ i ≠ j ∧ c.col i j = r) (I r)
    (fun b i ↦ U.cells Y μ r m i b) (2/m) (fun i x ↦ bs h (U.inj r i) d g _) ?_)
    (add_le_add (pow_le_pow_left₀ (mp h (filter_subset _ _)) u 2) le_rfl)
  exact fun i a j b q t ↦ ⟨inc i a j b q.1 q.2 t,
    inc j b i a q.1.symm ((c.sym j i).trans q.2) (fun k ↦ (t k).symm)⟩
end FilterRank
namespace FilterRank
variable {A : Type} [DecidableEq A]
open MeasureTheory
lemma sample (Y : Finset A) (a u w : A → ℝ)
    (k : ∀ i ∈ Y, 0 ≤ a i ∧ a i + u i ≤ 1)
    (d : ∀ i ∈ Y, 0 ≤ u i) {M : ℝ}
    (b : ∀ t : ℝ, mass w (Y.filter fun i ↦ a i < t ∧ t ≤ a i + u i) ≤ M) :
    ∑ i ∈ Y, u i * w i ≤ M := by
  let S i := Set.Ioc (a i) (a i + u i)
  let I := Set.Ioc (0:ℝ) 1
  let ν := volume.restrict I
  haveI : IsFiniteMeasure ν := by unfold ν I; infer_instance
  let F (i : A) := (S i).indicator (fun _ ↦ w i)
  have g i : Integrable (F i) ν := (integrable_const _).indicator measurableSet_Ioc
  have v i (h : i ∈ Y) : ∫ t, F i t ∂ν = u i * w i := by
    have e : S i ⊆ I := Set.Ioc_subset_Ioc (k _ h).1 (k _ h).2
    unfold F ν
    rw [integral_indicator_const _ measurableSet_Ioc,measureReal_restrict_apply measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left e,volume_real_Ioc_of_le (by linarith [d _ h]),smul_eq_mul]
    ring
  have q t : (∑ i ∈ Y, F i t) ≤ M := by
    simpa only [mass,sum_filter,F,S,Set.indicator,Set.mem_Ioc] using b t
  have e := integral_mono (integrable_finsetSum _ (fun i _ ↦ g i))
    (integrable_const M) q
  rw [integral_finsetSum _ (fun i _ ↦ g i),sum_congr rfl v] at e
  simpa [ν,I,integral_const,Real.volume_real_Ioc_of_le] using e
lemma avoid (Y : Finset A) (w : A → ℝ) (r : A → A → Prop)
    (t : ∀ a b c, r a b → r b c → r a c)
    (l : ∀ a ∈ Y, ¬ r a a) (g : A → ℝ)
    (c : ∀ T ⊆ Y, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → r a b ∨ r b a) →
      mass (fun i ↦ exp (-g i)) T ≤ 1)
    {M : ℝ} (k : ∀ S ⊆ Y, (∀ i ∈ S, ∀ j ∈ S, ¬r i j) → mass w S ≤ M) :
    (∑ i ∈ Y, exp (-g i) * w i) ≤ M ∧
    ∀ i ∈ Y, ∀ j ∈ Y, r i j → 1 ≤ g i + g j := by
  obtain ⟨a,b,d⟩ := windows Y (fun i ↦ exp (-g i)) r t l c
  constructor
  · refine sample Y a _ w b (fun i _ ↦ (exp_pos _).le) ?_
    intro z
    refine k _ (filter_subset _ _) ?_
    intro i hi j hj e
    have p := mem_filter.mp hi
    have q := mem_filter.mp hj
    exact (d _ p.1 _ q.1 e).not_gt (q.2.1.trans_le p.2.2)
  · intro i h j m n
    linarith [(b i h).1,(b j m).2,d i h j m n,add_one_le_exp (-g i),add_one_le_exp (-g j)]
lemma charged (Y : Finset A) (μ : A → ℝ) (h : ∀ i ∈ Y, 0 ≤ μ i)
    (v : mass μ Y = 1) (p : A → A → Prop)
    (f : Bool → A → ℕ) (u : ℝ) (b : ∀ t x, mass μ (fiber Y (f t) x) ≤ u)
    (g : A → ℝ) (a : ∀ i ∈ Y, 0 ≤ g i)
    (e : ∀ i ∈ Y, ∀ j ∈ Y, p i j → (∀ t, f t i ≠ f t j) → 1 ≤ g i + g j) :
    pairs Y μ p ≤ 2*(∑ i ∈ Y, μ i*g i)+2*u := by
  classical
  let G := ∑ i ∈ Y, μ i*g i
  have L (i) (x : i ∈ Y) : mass μ (Y.filter (p i)) ≤ (g i + G) + (u+u) := by
    have H : g i + G = ∑ j ∈ Y, μ j*(g i+g j) := by
      unfold mass at v
      simp only [mul_add,sum_add_distrib,← sum_mul,v,one_mul,G]
    rw [H]
    refine le_trans ?_ (add_le_add le_rfl (add_le_add (b false i) (b true i)))
    simp only [mass,fiber,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun j hj ↦ ?_
    have n := h j hj
    have q := mul_nonneg n (add_nonneg (a _ x) (a _ hj))
    by_cases k : p i j
    · rw [if_pos k]
      by_cases z : ∀ t, f t i ≠ f t j
      · have m := mul_le_mul_of_nonneg_left (e i x j hj k z) n
        split_ifs <;> linarith
      simp only [Bool.forall_bool] at z
      split_ifs <;> grind
    rw [if_neg k]; split_ifs <;> linarith
  refine le_trans (sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (L i hi) (h i hi)) ?_
  unfold mass at v
  simp only [mul_add,sum_add_distrib,← sum_mul,v,one_mul,G]
  linarith
end FilterRank
namespace FilterRank
variable {A R : Type} [DecidableEq A] [DecidableEq R]
open scoped Classical
lemma light {Y : Finset A} {μ : A → ℝ} (h : ∀ i ∈ Y, 0 ≤ μ i)
    {S : Finset A} (d : S ⊆ Y) (f g : A → ℕ) (m : ℕ) (b : ∀ i, f i ≤ m)
    (p : ∀ i ∈ S, ∀ j ∈ S, f i = f j → g i = g j)
    {u : ℝ} (v : 0 ≤ u) (k : ∀ i, mass μ (fiber Y g i) ≤ u) :
    mass μ S ≤ ((m:ℝ)+1)*u := by
  have a : ∀ i ∈ S, f i ∈ range (m+1) := fun i _ ↦ mem_range.mpr (Nat.lt_succ_of_le (b _))
  unfold mass
  rw [← sum_fiberwise_of_maps_to a]
  refine (sum_le_card_nsmul _ _ u ?_).trans_eq (by simp)
  intro n e
  rcases (S.filter fun i ↦ f i = n).eq_empty_or_nonempty with l|⟨x,l⟩
  · simpa [l] using v
  refine le_trans (mm h ?_ (filter_subset _ _)) (k x)
  intro i t
  obtain ⟨t,j⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨d t,p i t x (mem_filter.mp l).1 (j.trans (mem_filter.mp l).2.symm)⟩
/- 选出没有严格反转的细格后，在每个粗格边界至多删掉一个同坐标的细格。余下的反转都在同一粗格内。 -/
lemma prune {c : Chart A R} (U : Plane c) (r : R) {Y : Finset A} {μ : A → ℝ}
    (h : ∀ i ∈ Y, 0 ≤ μ i) (v : mass μ Y = 1)
    {m n : ℕ} (a : 0 < m) (p : 0 < n)
    (w : ∀ i ∈ Y, μ i ≤ 1/((m*n:ℕ):ℝ)) {S : Finset A} (k : S ⊆ Y)
    (e : ∀ i ∈ S, ∀ j ∈ S, ¬ (∀ b, U.cells Y μ r (m*n) i b < U.cells Y μ r (m*n) j b)) :
    ∃ T ⊆ S, mass μ (S \ T) ≤ 8/(n:ℝ) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → c.col i j = r →
        U.cells Y μ r m i = U.cells Y μ r m j) := by
  let C := U.cells Y μ r m
  let F := U.cells Y μ r (m*n)
  have t i j b (l : C i b < C j b) : F i b < F j b := by
    have z : U.o r b i < U.o r b j := lt_of_not_ge fun u ↦ l.not_ge (bmono h m u)
    exact lt_of_le_of_ne (bmono h _ z.le) fun u ↦ l.ne (stepBin h p u)
  have o i (x : i ∈ S) j (y : j ∈ S) b (l : C i b < C j b) : F j (!b) ≤ F i (!b) := by
    by_contra! f
    apply e _ x _ y
    intro u
    have := t i j b l
    change F i u < F j u
    cases b <;> cases u <;> assumption
  let D b := S.filter fun j ↦ ∃ i ∈ S, C i b < C j b ∧ F i (!b) ≤ F j (!b)
  have z b : mass μ (D b) ≤ 4/(n:ℝ) := by
    refine le_trans (light h ((filter_subset _ _).trans k) (fun x ↦ C x b)
      (fun x ↦ F x (!b)) m (fun _ ↦ ble h v _ _) ?_
      (by positivity : 0 ≤ 2/((m*n:ℕ):ℝ)) (fun _ ↦ bs h (U.inj _ _) (Nat.mul_pos a p) w _)) ?_
    · intro i x j y q
      obtain ⟨x,i',d,l,u⟩ := mem_filter.mp x
      obtain ⟨y,j',g,t,s⟩ := mem_filter.mp y
      exact le_antisymm ((o _ g _ x b (t.trans_eq q.symm)).trans s)
        ((o _ d _ y b (l.trans_eq q)).trans u)
    · push_cast
      field_simp
      have : (1:ℝ) ≤ m := by exact_mod_cast a
      linarith
  let T := S \ (D true ∪ D false)
  have L (i) (x : i ∈ T) (j) (y : j ∈ T) (b : Bool) (l : U.o r b i < U.o r b j)
      (u : U.o r (!b) i < U.o r (!b) j) : C i b = C j b := by
    refine le_antisymm (bmono h _ l.le) (le_of_not_gt fun f ↦ ?_)
    have d : j ∈ D b := mem_filter.mpr ⟨(mem_sdiff.mp y).1,i,(mem_sdiff.mp x).1,f,bmono h _ u.le⟩
    apply (mem_sdiff.mp y).2
    cases b <;> simp [d]
  refine ⟨T,sdiff_subset,?_,?_⟩
  · have j b : D b ⊆ Y := (filter_subset _ _).trans k
    have q : S \ T ⊆ D true ∪ D false := by simp only [T,subset_iff,mem_sdiff]; grind
    refine le_trans (mm h q (union_subset (j _) (j _))) ?_
    have u : 0 ≤ mass μ (D true ∩ D false) := mp h (inter_subset_left.trans (j true))
    have f := z true
    have b := z false
    unfold mass at *
    linarith [sum_union_inter (s₁:=D true) (s₂:=D false) (f:=μ),show (8:ℝ)/n=4/n+4/n by ring]
  intro i x j y d q
  funext b
  rcases (U.edge _ _ _ d).mp q with l|l
  · exact L _ x _ y _ (l _) (l _)
  exact (L _ y _ x _ (l _) (l _)).symm
end FilterRank
namespace FilterRank
open scoped Classical
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
structure Law {c : Chart A R} (U : Plane c) where
  X : Finset A
  x : X.Nonempty
  S : R → Finset (Finset R)
  w : R → Finset R → ℝ
  nn : ∀ r B, 0 ≤ w r B
  sum : ∀ r, mass (w r) (S r) = 1
  sub : ∀ r B, B ∈ S r → r ∈ B
  n : ℕ
  u : ℝ
  b : ∀ r B, B ∈ S r → 2*(c.rate B X:ℝ) ≤ min c.Z (c.cap u)
  few : ∀ r B, B ∈ S r → ∀ P Q : Finset A, Q.card ≤ c.rate B X →
    (∀ x ∈ P, ∀ y ∈ Q, U.o r false x < U.o r false y ∧ c.col x y = r) →
    (P.filter fun x ↦ ∃ y ∈ Q, c.d x y < u).card ≤ n
  L : ℝ
  l : 1 ≤ L
  ub : log c.Z ≤ L
namespace Law
variable {c : Chart A R} {U : Plane c} (D : Law U)
def avg (r : R) (P : Finset A) :=
  ∑ B ∈ D.S r, D.w r B * c.val B P
def loss (r : R) (P : Finset A) := D.avg r D.X - D.avg r P
lemma mono (r : R) {P Q : Finset A} (a : P.Nonempty) (b : P ⊆ Q) :
    D.avg r P ≤ D.avg r Q :=
  sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left (c.vm a b B) (D.nn r B)
lemma bound (r : R) {P : Finset A} (h : P.Nonempty) :
    0 ≤ D.avg r P ∧ D.avg r P ≤ D.L := by
  refine ⟨sum_nonneg fun B _ ↦ mul_nonneg (D.nn r B) (c.hl h B),?_⟩
  refine (sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left ((c.hu P B).trans D.ub) (D.nn r B)).trans_eq ?_
  rw [← sum_mul,show ∑ i ∈ D.S r, D.w r i = 1 from D.sum r,one_mul]
lemma chain (r : R) (P : Finset A) (F E : A → Finset A) (T : Finset A)
    (p : P ⊆ D.X) (a : ∀ i ∈ T, (F i).Nonempty) (k : ∀ i ∈ T, E i ⊆ P) (sub : ∀ i ∈ T, F i ⊆ E i)
    (b : ∀ i ∈ T, ∀ B ∈ D.S r, c.rate B (F i) ≤ c.robust B (E i) D.n)
    (d : ∀ i ∈ T, ∀ j ∈ T, U.o r false i < U.o r false j →
      ∀ x ∈ E i, ∀ y ∈ E j, U.o r false x < U.o r false y ∧ c.col x y = r) :
    ∑ i ∈ T, exp (D.avg r (F i)-D.avg r P) ≤ 1 := by
  rcases T.eq_empty_or_nonempty with h|⟨x,h⟩
  · simp [h]
  have z := (a x h).mono ((sub x h).trans (k x h))
  let v i B := (c.rate B (F i):ℝ) / c.rate B P
  have H B (l : B ∈ D.S r) : ∑ i ∈ T, v i B ≤ 1 := by
    unfold v
    rw [← sum_div,div_le_iff₀ (by exact_mod_cast c.lower B z : (0:ℝ)<c.rate B P),one_mul]
    have e := D.b r B l
    have y : 2*(c.rate B P:ℝ) ≤ min c.Z (c.cap D.u) := by
      refine le_trans ?_ e
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (c.mono Subset.rfl p)) (by norm_num)
    letI : LinearOrder A := LinearOrder.lift' _ (U.inj r false)
    have m : ∑ i ∈ T, c.rate B (F i) ≤ c.rate B P := by
      refine (sum_le_sum fun i w ↦ b i w B l).trans (c.pack B P E T k ?_ D.u D.n ?_ y)
      · intro i w j u t x a y f
        have g := d _ w _ u t x a y f
        exact ⟨ne_of_apply_ne _ g.1.ne,by rw [g.2];exact D.sub r B l⟩
      intro i w Q q h
      refine D.few r B l (E i) Q (q.trans (c.mono Subset.rfl p)) ?_
      intro x o y j
      obtain ⟨k,b,f,s⟩ := h y j
      exact d _ w _ b f _ o _ s
    exact_mod_cast m
  have y B : (0:ℝ) < c.rate B P := by exact_mod_cast c.lower B z
  have o i (u : i ∈ T) B : (0:ℝ) < c.rate B (F i) := by exact_mod_cast c.lower B (a i u)
  refine le_trans ?_ (weightedSum _ _ v T (fun B _ ↦ D.nn r B) (D.sum r)
    (fun i h B _ ↦ div_pos (o i h B) (y B)) H)
  refine (sum_congr rfl ?_).le
  intro i j
  congr 1
  rw [avg,avg,← sum_sub_distrib,cost]
  exact sum_congr rfl fun B _ ↦ by simp only [v,Chart.val,log_div (o i j B).ne' (y B).ne',mul_sub]
end Law
end FilterRank
namespace FilterRank
open scoped Classical
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
namespace Law
variable {c : Chart A R} {U : Plane c} (D : Law U)
def box (Y : Finset A) (W : A → Finset A) (f : A → Bool → ℕ) (i : A) :=
  fiber Y (fun j ↦ (W j,f j)) i
def inc (f : A → Bool → ℕ) (i j : A) := ∀ b, f i b < f j b
/- 每个细分层只保留删点后的集合。对一条严格反转链，合并引理和加权几何平均给出区间长度和的上界。 -/
structure Layer (r : R) (Y : Finset A) (W : A → Finset A) (f : A → Bool → ℕ) where
  Z : Finset A
  sub : Z ⊆ Y
  trim : ∀ i ∈ Z, ∀ B ∈ D.S r, c.rate B (box Z W f i) ≤ c.robust B (box Y W f i) D.n
  count : (Y \ Z).card ≤ (Y.image (fun i ↦ (W i,f i))).card * ((D.S r).card * D.n)
lemma layer (r : R) (Y : Finset A) (W : A → Finset A) (f : A → Bool → ℕ) :
    Nonempty (D.Layer r Y W f) := by
  let a i := (W i,f i)
  let C z := Y.filter fun j ↦ a j = z
  choose g h b using fun z B ↦ c.trim B (C z) D.n
  let G z := (D.S r).biUnion (g z)
  let V := (Y.image a).biUnion G
  refine ⟨Y \ V,sdiff_subset,?_,?_⟩
  · intro i j B e
    change _ ≤ c.robust B (C (a i)) D.n
    rw [← b]
    refine c.mono Subset.rfl ?_
    intro x y
    obtain ⟨d,m⟩ := mem_filter.mp y
    obtain ⟨x',n⟩ := mem_sdiff.mp d
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨x',m⟩,fun l ↦ n ?_⟩
    exact mem_biUnion.mpr ⟨a i,mem_image_of_mem a (mem_sdiff.mp j).1,
      mem_biUnion.mpr ⟨B,e,l⟩⟩
  refine (card_le_card (show Y \ (Y \ V) ⊆ V by simp only [subset_iff,mem_sdiff]; grind)).trans ?_
  have t z : (G z).card ≤ (D.S r).card * D.n := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_card_nsmul _ (fun B ↦ (g z B).card) D.n (fun B _ ↦ h z B)
  refine card_biUnion_le.trans ?_
  simpa using sum_le_card_nsmul (Y.image a) (fun z ↦ (G z).card) _ (fun z _ ↦ t z)
variable {D} {r : R} {Y : Finset A} {W : A → Finset A} {f : A → Bool → ℕ}
namespace Layer
variable (M : D.Layer r Y W f)
def delta (i : A) :=
  if i ∈ M.Z then D.avg r (W i) - D.avg r (box M.Z W f i) else D.L
def rel (i j : A) := i ∈ M.Z ∧ j ∈ M.Z ∧ inc f i j
lemma arg {i : A} (x : i ∈ M.Z) : i ∈ box M.Z W f i :=
  mem_filter.mpr ⟨x,rfl⟩
lemma nest {i : A} : box M.Z W f i ⊆ box Y W f i :=
  filter_subset_filter _ M.sub
variable (w : ∀ i ∈ Y, i ∈ W i ∧ W i ⊆ D.X)
include w
lemma subBox (i : A) : box Y W f i ⊆ W i := by
  intro j h
  have k := mem_filter.mp h
  have e : W j = W i := congrArg Prod.fst k.2
  rw [← e]
  exact (w j k.1).1
lemma nonneg i (x : i ∈ Y) : 0 ≤ M.delta i ∧ M.delta i ≤ D.L := by
  unfold delta
  split
  · rename_i h
    have j := show (box M.Z W f i).Nonempty from ⟨i,M.arg h⟩
    exact ⟨sub_nonneg.mpr (D.mono r j (M.nest.trans (subBox w _))),
      sub_le_iff_le_add.mpr ((D.bound r ⟨_,(w i x).1⟩).2.trans (le_add_of_nonneg_right (D.bound r j).1))⟩
  exact ⟨zero_le_one.trans D.l,le_rfl⟩
lemma cap (e : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → c.col i j = r → W i = W j)
    (l : ∀ b i j, f i b < f j b → U.o r b i < U.o r b j)
    (T : Finset A) (k : T ⊆ Y)
    (a : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → M.rel i j ∨ M.rel j i) :
    mass (fun i ↦ exp (-M.delta i)) T ≤ 1 := by
  rcases T.eq_empty_or_nonempty with t|⟨x,t⟩
  · simp [t,mass]
  by_cases m : ∃ i ∈ T, i ≠ x
  case neg =>
    have y : T = {x} := eq_singleton_iff_unique_mem.mpr ⟨t,fun i j ↦ by_contra fun n ↦ m ⟨_,j,n⟩⟩
    rw [y,mass,sum_singleton]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (M.nonneg w _ (k t)).1)
  have b i (y : i ∈ T) : i ∈ M.Z := by
    by_cases g : i = x
    · subst i
      obtain ⟨j,h,n⟩ := m
      exact (a _ h _ t n).elim (fun d ↦ d.2.1) And.left
    exact (a _ y _ t g).elim And.left fun d ↦ d.2.1
  have E {i j} (d : inc f i j) : U.o r false i < U.o r false j ∧ c.col i j = r := by
    have u b := l b _ _ (d b)
    exact ⟨u false,(U.edge _ _ _ (ne_of_apply_ne _ (u false).ne)).mpr (.inl u)⟩
  have H i (y : i ∈ T) : W i = W x := by
    by_cases g : i = x
    · rw [g]
    apply e _ (k y) _ (k t) g
    rcases a _ y _ t g with n|n
    · exact (E n.2.2).2
    rw [c.sym]; exact (E n.2.2).2
  unfold mass
  refine le_trans (b := ∑ i ∈ T, exp (D.avg r (box M.Z W f i)-D.avg r (W x))) ?_ ?_
  · refine (sum_congr rfl ?_).le
    intro i y
    simp only [delta,if_pos (b i y),H i y,neg_sub]
  refine D.chain r _ _ (box Y W f) _ (w _ (k t)).2
    (fun i y ↦ ⟨i,M.arg (b i y)⟩)
    (fun i y ↦ (subBox w i).trans (H i y).subset) (fun _ _ ↦ M.nest) (fun i y ↦ M.trim i (b i y)) ?_
  intro i h j k d s p t z
  have u : inc f i j := ((a _ h _ k (ne_of_apply_ne _ d.ne)).resolve_right
    (fun v ↦ d.not_gt (E v.2.2).1)).2.2
  have X : f s = f i := congrArg Prod.snd (mem_filter.mp p).2
  have V : f t = f j := congrArg Prod.snd (mem_filter.mp z).2
  exact E (by unfold inc;rw [X,V];exact u)
end Layer
end Law
end FilterRank
namespace FilterRank
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
open scoped Classical
lemma remCost {Y S : Finset A} {μ g : A → ℝ} {E : ℝ}
    (h : ∀ i ∈ Y, 0 ≤ μ i) (b : ∀ i ∈ Y, g i ≤ E)
    (k : S ⊆ Y) (T : Finset A) :
    mass (fun i ↦ μ i*g i) S ≤ mass (fun i ↦ μ i*g i) (S ∩ T) + mass μ (S \ T)*E := by
  unfold mass
  rw [sum_mul,← sum_inter_add_sum_sdiff S T (fun i ↦ μ i * g i)]
  exact add_le_add le_rfl (sum_le_sum fun i e ↦
    mul_le_mul_of_nonneg_left (b i (k (mem_sdiff.mp e).1)) (h i (k (mem_sdiff.mp e).1)))
namespace Law.Layer
variable {c : Chart A R} {U : Plane c} {D : Law U} {r : R} {Y : Finset A} {W : A → Finset A}
    {μ : A → ℝ} (h : ∀ i ∈ Y, 0 ≤ μ i) (v : mass μ Y = 1)
    (w : ∀ i ∈ Y, i ∈ W i ∧ W i ⊆ D.X)
    (e : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → c.col i j = r → W i = W j)
include h w e
lemma test {m : ℕ} (M : D.Layer r Y W (U.cells Y μ r m)) (a : A → ℝ) {b : ℝ}
    (k : ∀ S ⊆ Y, (∀ i ∈ S, ∀ j ∈ S, ¬ M.rel i j) → mass a S ≤ b) :
    (∑ i ∈ Y, exp (-M.delta i) * a i) ≤ b ∧
    ∀ i ∈ Y, ∀ j ∈ Y, M.rel i j → 1 ≤ M.delta i + M.delta j := by
  refine avoid Y a M.rel ?_ ?_ M.delta (M.cap w e ?_) k
  · intro x y z a b
    exact ⟨a.1,b.2.1,fun i ↦ (a.2.2 i).trans (b.2.2 i)⟩
  · exact fun i _ t ↦ (t.2.2 false).false
  exact fun b i j p ↦ lt_of_not_ge fun f ↦ p.not_ge (bmono h m f)
def mean {f : A → Bool → ℕ} (M : D.Layer r Y W f) (μ : A → ℝ) :=
  ∑ i ∈ Y, μ i * M.delta i
include v
lemma charge {m : ℕ} (a : 0 < m) (M : D.Layer r Y W (U.cells Y μ r m))
    (b : ∀ i ∈ Y, μ i ≤ 1/(m:ℝ)) :
    probEdge c Y μ r ≤ 2*M.mean μ + 2*(2/m) := by
  have o := (M.test h w e (fun _ ↦ 0) (b:=0) (by intros; simp [mass])).2
  refine charged Y μ h v _ (fun b i ↦ U.cells Y μ r m i b) _
    (fun k _ ↦ bs h (U.inj _ _) a b _) _ (fun i j ↦ (M.nonneg w i j).1) ?_
  intro i y j z p q
  change i ≠ j ∧ c.col i j = r at p
  by_cases l : i ∈ M.Z
  · by_cases t : j ∈ M.Z
    · rcases (U.edge r _ _ p.1).mp p.2 with d|d
      · exact o _ y _ z ⟨l,t,fun b ↦ lt_of_le_of_ne (bmono h m (d b).le) (q b)⟩
      rw [add_comm]
      exact o _ z _ y ⟨t,l,fun b ↦ lt_of_le_of_ne (bmono h m (d b).le) (q b).symm⟩
    rw [show M.delta j = D.L by simp [delta,t]]
    exact D.l.trans (le_add_of_nonneg_left (M.nonneg w _ y).1)
  rw [show M.delta i = D.L by simp [delta,l]]
  exact D.l.trans (le_add_of_nonneg_right (M.nonneg w _ z).1)
lemma move {m n : ℕ} (a : 0 < m) (p : 0 < n)
    (i : ∀ x ∈ Y, μ x ≤ 1/((m*n:ℕ):ℝ))
    (M : D.Layer r Y W (U.cells Y μ r m)) (N : D.Layer r Y W (U.cells Y μ r (m*n)))
    {β ρ : ℝ} (s : 0 < ρ) (t : ρ ≤ 1)
    (b : 8/(n:ℝ)*exp (2*D.L) ≤ β)
    (j : mass μ (Y \ M.Z) * exp (2*D.L) ≤ β)
    (l : mass μ (Y \ N.Z) * exp (2*D.L) ≤ β)
    (u : ∀ T ⊆ M.Z, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → c.col x y = r →
      U.cells Y μ r m x = U.cells Y μ r m y) →
      mass (fun x ↦ μ x * exp ((1+ρ)*M.delta x)) T ≤ 1+β) :
    (1+ρ)*M.mean μ ≤ N.mean μ + 4*β := by
  let G x := exp ((1+ρ)*M.delta x)
  let z x := μ x*G x
  have e0 (x) (y : x ∈ Y) : G x ≤ exp (2*D.L) := by
    obtain ⟨o,d⟩ := M.nonneg w x y
    exact exp_le_exp.mpr (by nlinarith)
  have C (S : Finset A) (d : S ⊆ Y) (B : Finset A)
      (k : mass μ (Y \ B) * exp (2*D.L) ≤ β) :
      mass z S ≤ mass z (S ∩ B) + β :=
    (remCost h e0 d B).trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right (mm h (sdiff_subset_sdiff_left B d) sdiff_subset) (exp_pos _).le).trans k))
  have A (S : Finset A) (d : S ⊆ Y) (q : ∀ i ∈ S, ∀ j ∈ S, ¬N.rel i j) :
      mass z S ≤ 1+4*β := by
    let H := S ∩ N.Z
    have k : H ⊆ Y := inter_subset_left.trans d
    obtain ⟨T,o,f,g⟩ := prune U r h v a p i k (by
      intro x y a b l
      exact q x (mem_inter.mp y).1 a (mem_inter.mp b).1
        ⟨(mem_inter.mp y).2,(mem_inter.mp b).2,l⟩)
    have E : mass z H ≤ mass z T + β := by
      have R := remCost h e0 k T
      rw [inter_eq_right.mpr o] at R
      exact R.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right f (exp_pos _).le).trans b))
    have W : mass z (T ∩ M.Z) ≤ 1+β :=
      u _ inter_subset_right (fun x y r t ↦ g x (mem_inter.mp y).1 r (mem_inter.mp t).1)
    have c := C S d _ l
    change _ ≤ mass z H + β at c
    linarith [C T (o.trans k) _ j]
  have B := (N.test h w e z A).1
  have P : 1 + (1+ρ)*M.mean μ - N.mean μ ≤ ∑ x ∈ Y, exp (-N.delta x)*z x := by
    unfold mean
    conv_lhs => lhs; lhs; rw [← v,mass]
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_le_sum fun x y ↦ ?_
    have F := mul_le_mul_of_nonneg_left (add_one_le_exp (-N.delta x+(1+ρ)*M.delta x)) (h _ y)
    rw [exp_add] at F
    unfold z G
    linarith
  linarith
end Law.Layer
end FilterRank
namespace FilterRank.Law
open scoped Classical
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
    {c : Chart A R} {U : Plane c} (D : Law U) {r : R} {Y : Finset A} {W : A → Finset A}
set_option maxHeartbeats 850000 in
lemma climb {μ : A → ℝ} (h : ∀ i ∈ Y, 0 ≤ μ i) (v : mass μ Y = 1)
    (w : ∀ i ∈ Y, i ∈ W i ∧ W i ⊆ D.X)
    (e : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → c.col i j = r → W i = W j)
    {n J : ℕ} (p : 0 < n) {β ρ η : ℝ} (s : 0 < ρ) (t : ρ ≤ 1)
    (a : 0 < β) (o : 64*β ≤ ρ*η) (d : η ≤ probEdge c Y μ r)
    (b : 8/(n:ℝ)*exp (2*D.L) ≤ β) (j : D.L < J*β)
    (i : ∀ x ∈ Y, μ x ≤ 1/((n^(J+1):ℕ):ℝ))
    (f : ∀ m ≤ n^(J+1), ∀ T : D.Layer r Y W (U.cells Y μ r m),
      mass μ (Y \ T.Z)*exp (2*D.L) ≤ β) :
    ∃ m ≤ n^(J+1), ∃ Z ⊆ Y,
      (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → c.col x y = r → U.cells Y μ r m x = U.cells Y μ r m y) ∧
      1+β < mass (fun x ↦ μ x * exp ((1+ρ)*(D.avg r (W x) -
        D.avg r (box Z W (U.cells Y μ r m) x)))) Z := by
  let M m := Classical.choice (D.layer r Y W (U.cells Y μ r m))
  have q {m : ℕ} (g : m ≤ J) : n^(m+1) ≤ n^(J+1) := Nat.pow_le_pow_right p (by omega)
  have u {m : ℕ} (k : m ≤ n^(J+1)) (g : 0 < m) : ∀ x ∈ Y, μ x ≤ 1/(m:ℝ) :=
    fun x y ↦ (i x y).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast k))
  by_contra! z
  have B (m : ℕ) (g : m ≤ J) : m*β ≤ (M (n^(m+1))).mean μ := by
    induction m with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact sum_nonneg fun x y ↦ mul_nonneg (h _ y) ((M _).nonneg w x y).1
    | succ m ih =>
      have l : m ≤ J := by omega
      have y := q g
      rw [pow_succ n (m+1)] at y ⊢
      let V := M (n^(m+1))
      have I : ∀ Z ⊆ V.Z, (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → c.col x y = r →
          U.cells Y μ r (n^(m+1)) x = U.cells Y μ r (n^(m+1)) y) →
          mass (fun x ↦ μ x * exp ((1+ρ)*V.delta x)) Z ≤ 1+β := by
        intro Z k E
        have R := z (n^(m+1)) (q l) Z (k.trans V.sub) E
        refine le_trans ?_ R
        apply sum_le_sum
        intro x A
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (h _ (V.sub (k A)))
        simp only [Layer.delta, if_pos (k A)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sub_le_sub_left
        apply D.mono
        · exact ⟨x,mem_filter.mpr ⟨A,rfl⟩⟩
        exact filter_subset_filter _ k
      have A := Layer.move h v w e (m:=n^(m+1)) (by positivity) p (u y (by positivity)) V
        (M (n^(m+1)*n)) s t b (f _ (q l) V) (f _ y (M (n^(m+1)*n))) I
      have E := V.charge h v w e (by positivity) (u (q l) (by positivity))
      have R : 2*(2/((n^(m+1):ℕ):ℝ)) ≤ β := by
        have L := one_div_le_one_div_of_le (show (0:ℝ)<n by positivity)
          (show (n:ℝ) ≤ ((n^(m+1):ℕ):ℝ) by exact_mod_cast Nat.le_self_pow (by omega : m+1 ≠ 0) n)
        have t : 1 ≤ exp (2*D.L) := one_le_exp_iff.mpr (by linarith [D.l])
        linarith [le_mul_of_one_le_right (show (0:ℝ)≤8/n by positivity) t,
          show (8:ℝ)/n=8*(1/n) by ring, show (2:ℝ)/((n^(m+1):ℕ):ℝ)=2*(1/((n^(m+1):ℕ):ℝ)) by ring]
      have C : ρ*η ≤ ρ*(2*V.mean μ+β) :=
        mul_le_mul_of_nonneg_left (d.trans (E.trans (add_le_add le_rfl R))) s.le
      push_cast
      have H : (m:ℝ)*β ≤ V.mean μ := ih l
      nlinarith only [C,H,A,o,a,mul_le_mul_of_nonneg_right t a.le]
  have L : (M (n^(J+1))).mean μ ≤ D.L := by
    refine (sum_le_sum fun x y ↦ mul_le_mul_of_nonneg_left
      (((M (n^(J+1))).nonneg w x y).2) (h x y)).trans_eq ?_
    unfold mass at v; rw [← sum_mul,v,one_mul]
  exact j.not_ge ((B J le_rfl).trans L)
end FilterRank.Law
namespace FilterRank.Law
open scoped Classical
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
    {c : Chart A R} {U : Plane c} (D : Law U)
structure State (a t : ℕ) where
  Y : Finset A
  y : Y.Nonempty
  W : R → A → Finset A
  sub : Y ⊆ D.X
  ok : ∀ r i, i ∈ Y → i ∈ W r i ∧ W r i ⊆ D.X
  edge : ∀ r, ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → c.col i j = r → W r i = W r j
  I : Finset R
  ic : I.card ≤ t
  still : ∀ r, r ∉ I → ∀ i ∈ Y, W r i = D.X
  K : Finset (A → Bool)
  kc : K.card ≤ 2*a*t
  good : ∀ f ∈ K, U.family f
  refines : ∀ i ∈ Y, ∀ j ∈ Y, (∀ g ∈ K, g i = g j) → ∀ r, W r i = W r j
variable {D} {a t : ℕ}
namespace State
variable (S : D.State a t)
def wt (ρ : ℝ) (i : A) := exp ((1+ρ)*∑ r, D.loss r (S.W r i))
def value (ρ k : ℝ) :=
  exp (k*(c.height D.X-c.height S.Y)) * mass (S.wt ρ) S.Y
def μ (ρ : ℝ) i := S.wt ρ i / mass (S.wt ρ) S.Y
lemma pos (ρ : ℝ) : 0 < mass (S.wt ρ) S.Y :=
  sum_pos (fun _ _ ↦ exp_pos _) S.y
lemma nn (ρ : ℝ) : ∀ i ∈ S.Y, 0 ≤ S.μ ρ i :=
  fun _ _ ↦ div_nonneg (exp_pos _).le (S.pos ρ).le
lemma norm (ρ : ℝ) : mass (S.μ ρ) S.Y = 1 := by
  unfold μ mass
  rw [← sum_div]; exact div_self (S.pos ρ).ne'
lemma wtI (ρ : ℝ) (i) (h : i ∈ S.Y) :
    S.wt ρ i = exp ((1+ρ)*∑ r ∈ S.I, D.loss r (S.W r i)) := by
  unfold wt
  rw [sum_subset (subset_univ S.I) (fun r _ j ↦ by rw [S.still r j _ h,loss,sub_self])]
lemma thin {ρ k : ℝ} (d : 0 < ρ) (b : ρ ≤ 1) (o : 0 < k)
    (q : (D.X.card:ℝ) ≤ S.value ρ k)
    {T : ℕ} (g : t ≤ T) (i : A) (h : i ∈ S.Y) :
    S.μ ρ i ≤ exp (2*T*D.L + k*c.height D.X) / D.X.card := by
  have v : S.wt ρ i ≤ exp (2*T*D.L) := by
    rw [S.wtI ρ _ h,exp_le_exp]
    have x : ∑ r ∈ S.I, D.loss r (S.W r i) ≤ (T:ℝ)*D.L := by
      have l r : D.loss r (S.W r i) ≤ D.L :=
        (sub_le_self _ (D.bound _ ⟨_,(S.ok r i h).1⟩).1).trans (D.bound _ D.x).2
      refine (sum_le_card_nsmul _ _ _ (fun r _ ↦ l r)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.ic.trans g) (zero_le_one.trans D.l)
    have y : 0 ≤ (T:ℝ)*D.L := mul_nonneg (by positivity) (zero_le_one.trans D.l)
    nlinarith only [mul_le_mul_of_nonneg_left x (show 0 ≤ 1+ρ by linarith),mul_le_mul_of_nonneg_right b y]
  have j : 0 ≤ c.height S.Y := sum_nonneg fun _ _ ↦ by positivity
  rw [μ,div_le_div_iff₀ (S.pos _) (Nat.cast_pos.mpr D.x.card_pos),exp_add,mul_assoc]
  refine mul_le_mul v (q.trans ?_) (by positivity) (exp_pos _).le
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ j) o.le)) (S.pos _).le
def restrict (Z : Finset A) (s : Z ⊆ S.Y) (z : Z.Nonempty) : D.State a (t+1) where
  Y := Z
  y := z
  W := S.W
  sub := s.trans S.sub
  ok r i j := S.ok r i (s j)
  edge r i h j k := S.edge r i (s h) j (s k)
  I := S.I
  ic := S.ic.trans (by omega)
  still r k i h := S.still r k i (s h)
  K := S.K
  kc := S.kc.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  good := S.good
  refines i h j k := S.refines i (s h) j (s k)
def update (r : R) (ρ : ℝ) (m : ℕ) (b : m ≤ a)
    (Z : Finset A) (sub : Z ⊆ S.Y) (z : Z.Nonempty)
    (e : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → c.col i j = r →
      U.cells S.Y (S.μ ρ) r m i = U.cells S.Y (S.μ ρ) r m j) :
    D.State a (t+1) where
  Y := Z
  y := z
  W u i := if u = r then box Z (S.W r) (U.cells S.Y (S.μ ρ) r m) i else S.W u i
  sub := sub.trans S.sub
  ok u i h := by
    split
    · exact ⟨mem_filter.mpr ⟨h,rfl⟩, (filter_subset _ _).trans (sub.trans S.sub)⟩
    exact S.ok u i (sub h)
  edge u i h j k g d := by
    by_cases q : u = r
    · subst q
      simp [box,fiber,S.edge u _ (sub h) _ (sub k) g d,e _ h _ k g d]
    simpa [q] using S.edge _ _ (sub h) _ (sub k) g d
  I := insert r S.I
  ic := (card_insert_le _ _).trans (Nat.add_le_add S.ic le_rfl)
  still u h i j := by
    obtain ⟨f,g⟩ := not_or.mp (mt mem_insert.mpr h)
    simp [f,S.still u g i (sub j)]
  K := S.K ∪ U.cuts S.Y (S.μ ρ) r m
  kc := (card_union_le _ _).trans ((Nat.add_le_add S.kc (U.cardCuts _ _ _ _)).trans
    (by rw [Nat.mul_succ];gcongr))
  good g h := (mem_union.mp h).elim (S.good _) (U.ok (S.nn ρ) _ _ _)
  refines i h j k v u := by
    have d := S.refines i (sub h) j (sub k) (fun g f ↦ v g (mem_union_left _ f))
    have l := U.label (S.nn ρ) (S.norm ρ) r m (x:=i) (y:=j) (fun g f ↦ v g (mem_union_right _ f))
    by_cases q : u = r
    · subst q; simp [box,fiber,d,l]
    simp [q,d]
end State
end FilterRank.Law
namespace FilterRank.Law
open scoped Classical
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
    {c : Chart A R} {U : Plane c} (D : Law U)
def entropy (ρ k : ℝ) (T : ℕ) : Prop :=
  ∀ P ⊆ D.X, P.Nonempty → ∀ I : Finset R, I.card ≤ T →
    k*(c.height D.X-c.height P)+(1+ρ)*(∑ r ∈ I,D.loss r P) ≤ log D.X.card-log P.card+1
lemma hmono {P Q : Finset A} (h : P ⊆ Q) : c.height P ≤ c.height Q :=
  sum_le_sum fun i _ ↦ Nat.cast_le.mpr (c.hmono h i)
variable {D} {a t T : ℕ} {ρ k : ℝ}
namespace State
variable (S : D.State a t)
lemma sameK {i j} (h : i ∈ S.Y) (g : j ∈ S.Y)
    (p : pattern S.K i = pattern S.K j) : ∀ r, S.W r i = S.W r j :=
  S.refines _ h _ g (same p)
lemma upper (d : 0 < ρ) (o : 0 < k) (q : D.entropy ρ k T) (u : t ≤ T) :
    S.value ρ k ≤ (((2*a*t+1)^2:ℕ):ℝ)*((D.X.card:ℝ)*exp 1) := by
  have g : ((S.Y.image (pattern S.K)).card:ℝ) ≤ (((2*a*t+1)^2:ℕ):ℝ) := by
    exact_mod_cast (U.count S.Y S.K S.good).trans (Nat.pow_le_pow_left (Nat.add_le_add S.kc le_rfl) 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right g (by positivity))
  let f := pattern S.K
  unfold value mass
  rw [← sum_fiberwise_of_maps_to (fun i hi ↦ mem_image_of_mem f hi),mul_sum]
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul _ _)
  intro y z
  obtain ⟨i,h,rfl⟩ := mem_image.mp z
  let P := fiber S.Y f i
  have v : P ⊆ S.Y := filter_subset _ _
  have n : P.Nonempty := ⟨i,mem_filter.mpr ⟨h,rfl⟩⟩
  let b := (1+ρ)*∑ r ∈ S.I, D.loss r P
  have l (j) (e : j ∈ P) : S.wt ρ j ≤ exp b := by
    rw [S.wtI _ _ (v e),exp_le_exp]
    refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
    intro r _
    apply sub_le_sub_left
    refine D.mono _ n ?_
    intro m g
    have E : S.W r m = S.W r j := S.sameK (v g) (v e)
      ((mem_filter.mp g).2.trans (mem_filter.mp e).2.symm) r
    rw [← E]
    exact (S.ok _ _ (v g)).1
  have H : (∑ j ∈ P, S.wt ρ j) ≤ (P.card:ℝ)*exp b :=
    (sum_le_card_nsmul _ _ _ l).trans_eq (nsmul_eq_mul _ _)
  refine (mul_le_mul_of_nonneg_left H (exp_pos _).le).trans ?_
  have E := q _ (v.trans S.sub) n S.I (S.ic.trans u)
  have t : k*(c.height D.X-c.height S.Y)+b ≤ log D.X.card-log P.card+1 :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left (hmono v) _) o.le) le_rfl) E
  have x : (0:ℝ)<D.X.card := by exact_mod_cast D.x.card_pos
  have y : (0:ℝ)<P.card := by exact_mod_cast n.card_pos
  have G := exp_le_exp.mpr t
  rw [exp_add,exp_add,exp_sub,exp_log x,exp_log y,div_mul_eq_mul_div,le_div_iff₀ y] at G
  linarith
lemma factor {Z : Finset A} (s : Z ⊆ S.Y) (z : Z.Nonempty) (ρ k : ℝ) :
    (S.restrict Z s z).value ρ k = S.value ρ k *
      (mass (S.μ ρ) Z * exp (k*(c.height S.Y-c.height Z))) := by
  change exp (k*(c.height D.X-c.height Z)) * mass (S.wt ρ) Z = _
  have E : k*(c.height D.X-c.height Z) =
      k*(c.height D.X-c.height S.Y)+k*(c.height S.Y-c.height Z) := by ring
  unfold value μ mass
  rw [E,exp_add,← sum_div]
  have L : 0 < ∑ i ∈ S.Y,S.wt ρ i := S.pos _
  field_simp
lemma improve {r : R} {m : ℕ} {Z : Finset A} (x : m ≤ a) (s : Z ⊆ S.Y) (z : Z.Nonempty)
    (e : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → c.col i j = r →
      U.cells S.Y (S.μ ρ) r m i = U.cells S.Y (S.μ ρ) r m j)
    (o : 0 < k) :
    S.value ρ k * mass (fun i ↦ S.μ ρ i * exp ((1+ρ)*(D.avg r (S.W r i) -
      D.avg r (box Z (S.W r) (U.cells S.Y (S.μ ρ) r m) i)))) Z ≤
      (S.update r ρ m x Z s z e).value ρ k := by
  let N := S.update r ρ m x Z s z e
  let f i := exp ((1+ρ)*(D.avg r (S.W r i)-D.avg r (box Z (S.W r) (U.cells S.Y (S.μ ρ) r m) i)))
  have W (i : A) : S.wt ρ i * f i = N.wt ρ i := by
    have H : ∑ u, D.loss u (N.W u i) =
        ∑ u, D.loss u (S.W u i) + (D.avg r (S.W r i) - D.avg r (box Z (S.W r) (U.cells S.Y (S.μ ρ) r m) i)) := by
      have b : ∑ u ∈ univ.erase r, D.loss u (N.W u i) = ∑ u ∈ univ.erase r,D.loss u (S.W u i) := by
        exact sum_congr rfl fun u h ↦ by simp [N,update,(mem_erase.mp h).1]
      rw [← sum_erase_add _ _ (mem_univ r),← sum_erase_add _ (fun u ↦ D.loss u (S.W u i)) (mem_univ r),b]
      simp only [N,update,if_true,loss]
      ring
    unfold wt f
    rw [← exp_add,H,mul_add]
  have H : mass (fun i ↦ S.μ ρ i * f i) Z = mass (N.wt ρ) Z / mass (S.wt ρ) S.Y := by
    unfold mass μ
    rw [sum_div]
    exact sum_congr rfl fun i _ ↦ by simp only [div_mul_eq_mul_div,W,mass]
  rw [H,value,mul_assoc,mul_div_cancel₀ _ (S.pos _).ne']
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ ↦ (exp_pos _).le)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left (hmono s) _) o.le)
end State
end FilterRank.Law
namespace FilterRank.Law
open scoped Classical
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
    {c : Chart A R} {U : Plane c} (D : Law U)
def init (a : ℕ) : D.State a 0 where
  Y := D.X
  y := D.x
  W _ _ := D.X
  sub := Subset.rfl
  ok _ _ h := ⟨h,Subset.rfl⟩
  edge := by intros;rfl
  I := ∅
  ic := le_rfl
  still := by intros;rfl
  K := ∅
  kc := by simp
  good := by simp
  refines := by intros;rfl
def Density (k η : ℝ) :=
  ∀ {R : Type} [DecidableEq R] [Fintype R] (P : R → ℝ), 1/2 ≤ ∑ r, P r →
  (∀ S : Finset R, S.Nonempty → ∃ r ∈ S, P r ≤ ((32/k)^2+4) / (S.card:ℝ)^(1.5:ℝ)) →
  ∃ r, η ≤ P r
def size (a T : ℕ) := (2*a*T+2*a+1)^2
def tiny (T : ℕ) (k : ℝ) :=
  exp (2*T*D.L + k*c.height D.X) / D.X.card
lemma cardImg {B C : Type} [DecidableEq B] [DecidableEq C] {f : A → B} {g : A → C}
    {Y : Finset A} (l : ∀ x ∈ Y, ∀ y ∈ Y, g x = g y → f x = f y) :
    (Y.image f).card ≤ (Y.image g).card := by
  rcases Y.eq_empty_or_nonempty with q|⟨a,q⟩
  · simp [q]
  letI : Nonempty A := ⟨a⟩
  choose! w h e using fun y (m : y ∈ Y.image g) ↦ mem_image.mp m
  refine le_trans (b := ((Y.image g).image (fun y ↦ f (w y))).card) (card_le_card ?_) card_image_le
  intro x k
  obtain ⟨j,t,rfl⟩ := mem_image.mp k
  have b := mem_image_of_mem g t
  exact mem_image.mpr ⟨_,b,l _ (h _ b) _ t (e _ b)⟩
/- 每一步或者减小单色团大小之和，或者改变一个组的划分。若始终无法选点，权重按几何级数增长，超过直线排列给出的多项式上界。 -/
set_option maxHeartbeats 600000 in
lemma force {ρ k β η : ℝ} {n J T : ℕ}
    (s : 0 < ρ) (t : ρ ≤ 1) (o : 0 < k) (p : 0 < n)
    (a : 0 < β) (a1 : β ≤ 1) (d : 64*β ≤ ρ*η) (q : Density k η)
    (b : 8/(n:ℝ)*exp (2*D.L) ≤ β) (j : D.L < J*β)
    (u : (size (n^(J+1)) T : ℝ)*exp 1 < (1+β)^T)
    (B : D.tiny T k ≤ 1/2)
    (C : D.tiny T k ≤ 1/(Fintype.card R^2:ℕ))
    (F : D.tiny T k ≤ 1/((n^(J+1):ℕ):ℝ))
    (G : ∀ r, ((size (n^(J+1)) T * ((D.S r).card*D.n):ℕ):ℝ) *
      D.tiny T k * exp (2*D.L) ≤ β)
    (l : D.entropy ρ k T) : False := by
  let m := n^(J+1)
  have x : 0 < (D.X.card:ℝ) := Nat.cast_pos.mpr D.x.card_pos
  have P (i : ℕ) (h : i ≤ T) : ∃ S : D.State m i,
      (D.X.card:ℝ)*(1+β)^i ≤ S.value ρ k := by
    induction i with
    | zero => exact ⟨D.init m,by simp [init,State.value,State.wt,mass,loss]⟩
    | succ i ih =>
      have r : i ≤ T := by omega
      obtain ⟨S,L⟩ := ih r
      have y : (D.X.card:ℝ) ≤ S.value ρ k :=
        (le_mul_of_one_le_right x.le (one_le_pow₀ (by linarith : (1:ℝ) ≤ 1+β))).trans L
      have small z (w : z ∈ S.Y) : S.μ ρ z ≤ D.tiny T k := S.thin s t o y r z w
      rw [pow_succ]
      have Z (E : D.State m (i+1)) (e : S.value ρ k * (1+β) ≤ E.value ρ k) :
          ∃ S : D.State m (i+1), (D.X.card:ℝ)*((1+β)^i*(1+β)) ≤ S.value ρ k :=
        ⟨E,by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right L (by positivity)).trans e⟩
      by_cases K : ∀ W ⊆ S.Y, mass (S.μ ρ) W * exp (k*(c.height S.Y-c.height W)) ≤ 2
      case neg =>
        push Not at K
        obtain ⟨W,g,f⟩ := K
        have H : W.Nonempty := by
          by_contra! z
          norm_num [z,mass] at f
        apply Z (S.restrict W g H)
        rw [S.factor g H]
        exact mul_le_mul_of_nonneg_left (by linarith only [a1,f]) (x.le.trans y)
      obtain ⟨r',w⟩ := dense U S.Y _ (S.nn ρ) (S.norm ρ)
        (fun z e ↦ (small z e).trans B) (fun z e ↦ (small z e).trans C) o K q
      have g (v : ℕ) (f : v ≤ m) (M : D.Layer r' S.Y (S.W r') (U.cells S.Y (S.μ ρ) r' v)) :
          mass (S.μ ρ) (S.Y \ M.Z)*exp (2*D.L) ≤ β := by
        let L := S.K ∪ U.cuts S.Y (S.μ ρ) r' v
        have H : L.card+1 ≤ 2*m*T+2*m+1 := by
          have k := (card_union_le _ _).trans (Nat.add_le_add S.kc (U.cardCuts S.Y (S.μ ρ) r' v))
          exact Nat.add_le_add (k.trans (Nat.add_le_add (Nat.mul_le_mul_left _ r) (Nat.mul_le_mul_left _ f))) le_rfl
        have e : (S.Y.image (fun z ↦ (S.W r' z,U.cells S.Y (S.μ ρ) r' v z))).card ≤ size m T := by
          refine le_trans (b:=(S.Y.image (pattern L)).card) ?_
            ((U.count _ _ (fun i u ↦ (mem_union.mp u).elim (S.good _) (U.ok (S.nn ρ) _ _ _))).trans (Nat.pow_le_pow_left H 2))
          apply cardImg
          intro z j y k t
          exact Prod.ext (S.refines _ j _ k (fun g d ↦ same t g (mem_union_left _ d)) r')
            (U.label (S.nn ρ) (S.norm ρ) r' v (fun g d ↦ same t g (mem_union_right _ d)))
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) (G r')
        refine (sum_le_card_nsmul _ _ _ (fun x u ↦ small x (mem_sdiff.mp u).1)).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (M.count.trans (Nat.mul_le_mul_right _ e))) (div_nonneg (exp_pos _).le x.le)
      obtain ⟨v,f,W,w,s',L'⟩ := D.climb (S.nn ρ) (S.norm ρ) (S.ok r') (S.edge r')
        p s t a d w b j (fun z e ↦ (small z e).trans F) g
      have H : W.Nonempty := by
        by_contra! z
        simp [mass,z] at L'
        linarith
      exact Z (S.update _ _ _ f _ w H s') ((mul_le_mul_of_nonneg_left L'.le
        (x.le.trans y)).trans (S.improve f w H s' o))
  obtain ⟨S,d⟩ := P T le_rfl
  have z : (D.X.card:ℝ)*(1+β)^T ≤ (size m T:ℝ)*(D.X.card*exp 1) :=
    (d.trans (S.upper s o l le_rfl)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.pow_le_pow_left (show 2*m*T+1 ≤ 2*m*T+2*m+1 by omega) 2)) (by positivity))
  exact u.not_ge (le_of_mul_le_mul_left (by dsimp [m] at z;linarith) x)
end FilterRank.Law
namespace FilterRank
open scoped Classical
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
namespace Chart
variable (c : Chart A R)
def chosen (X : Finset A) (U : ℝ) (K : ℕ) (r : R) :=
  univ.filter fun B ↦ r ∈ B ∧ c.val B X ≤ U ∧ B.card ≤ K
variable {p t ρ k : ℝ} {X : Finset A}
lemma joint (hp : 0 < p) (hh : p ≤ 1) (ht : 0 < t) (x : X.Nonempty)
    (u : ℝ) (K : ℕ) {r s : R} (d : r ≠ s) :
    (∑ B, if B ∈ c.chosen X u K r ∧ B ∈ c.chosen X u K s then c.prob p t X B else 0)
      ≤ p^2 / c.part p t X := by
  have h := c.positive hp hh ht x
  rw [← coin_pair p r s d,sum_div]
  apply sum_le_sum
  intro B _
  have g := coin_nn hp.le hh B
  by_cases a : B ∈ c.chosen X u K r ∧ B ∈ c.chosen X u K s
  · rw [if_pos a,if_pos ⟨(mem_filter.mp a.1).2.1,(mem_filter.mp a.2).2.1⟩,prob]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right g
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (c.hl x B)))) h.le
  rw [if_neg a]
  exact div_nonneg (by split <;> first | assumption | exact le_rfl) h.le
lemma control {V : Plane c} (D : Law V) (xx : D.X = X) (x : X.Nonempty)
    (hp : 0 < p) (hh : p ≤ 1) (ht : 0 < t)
    (a : 0 < ρ) (b : ρ ≤ 1/100) (u : ℝ) (K T : ℕ)
    (ss : ∀ r, D.S r = c.chosen X u K r)
    (w : ∀ r B, D.w r B = c.prob p t X B / mass (c.prob p t X) (D.S r))
    (h : ∀ r, (1-3*ρ)*p ≤ mass (c.prob p t X) (D.S r))
    (m : ∀ Y ⊆ X, Y.Nonempty → c.obj p t (1+8*ρ) k Y ≤ c.obj p t (1+8*ρ) k X)
    (l : (1+8*ρ)/p * ((T:ℝ)^2 * (D.L * (p^2 / c.part p t X))) ≤ 1) :
    D.entropy ρ k T := by
  subst X
  intro P y z I j
  let f B := c.val B D.X - c.val B P
  let g := c.prob p t D.X
  let H := (1+8*ρ)/p
  have H0 : 0 < H := by unfold H; positivity
  have e := c.positive hp hh ht x
  have G B : 0 ≤ g B :=
    div_nonneg (mul_nonneg (coin_nn hp.le hh B) (exp_pos _).le) e.le
  have F B : 0 ≤ f B := sub_nonneg.mpr (c.vm z y _)
  have q r : (1+ρ)*D.loss r P ≤ H * ∑ B, if B ∈ D.S r then g B*f B else 0 := by
    have v : ∑ B, (if B ∈ D.S r then g B*f B else 0) = ∑ B ∈ D.S r,g B*f B := by simp
    rw [v,Law.loss,Law.avg,Law.avg,← sum_sub_distrib,mul_sum,mul_sum]
    refine sum_le_sum fun B _ ↦ ?_
    have u : 0 < mass g (D.S r) := (mul_pos (by linarith) hp).trans_le (h r)
    have t : 1+ρ ≤ H * mass g (D.S r) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h r) H0.le)
      unfold H
      rw [mul_comm (1-3*ρ),← mul_assoc,div_mul_cancel₀ _ hp.ne']
      nlinarith
    have i := mul_le_mul_of_nonneg_right ((div_le_iff₀ u).mpr t) (mul_nonneg (G B) (F B))
    rw [← mul_sub,w]
    change _*((g B / mass g (D.S r))*f B) ≤ _
    rw [show (1+ρ)*((g B / mass g (D.S r))*f B) =
      ((1+ρ)/mass g (D.S r))*(g B*f B) by ring]
    exact i
  have Q := overlap I univ g f (fun r B ↦ B ∈ D.S r) (fun i _ ↦ G i)
    (fun i _ ↦ F i) (fun i _ ↦ (sub_le_self _ (c.hl z i)).trans ((c.hu _ _).trans D.ub))
    (zero_le_one.trans D.l) (by positivity : 0 ≤ p^2/c.part p t D.X)
    (fun r _ s _ d ↦ by rw [ss,ss]; exact c.joint hp hh ht x u K d)
  have C := c.loss hp hh ht x z (by positivity : 0 < 1+8*ρ) (m _ y z)
  have R : H * ((I.card:ℝ)^2 * (D.L*(p^2/c.part p t D.X))) ≤ 1 := by
    have q : 0 ≤ D.L := zero_le_one.trans D.l
    have i : (I.card:ℝ) ≤ T := by exact_mod_cast j
    refine le_trans ?_ l
    unfold H;gcongr
  have E := ((sum_le_sum (s:=I) (fun r _ ↦ q r)))
  rw [← mul_sum,← mul_sum] at E
  have J := E.trans (mul_le_mul_of_nonneg_left Q H0.le)
  rw [mul_add] at J
  change H * (∑ B, g B*f B) ≤ _ at C
  linarith only [C,J,R]
end Chart
end FilterRank
namespace FilterRank.Chart
open scoped Classical
variable {A R : Type} [DecidableEq A] [Fintype A] [Nonempty A] [DecidableEq R] [Fintype R]
variable (c : Chart A R) {p t : ℝ}
lemma markov (hp : 0 < p) (hh : p ≤ 1) (ht : 0 < t)
    (b : R → ℝ) (nn : ∀ r, 0 ≤ b r) {s U : ℝ} (hs : 0 < s)
    (f : ∀ B : Finset R, (∑ r ∈ B, b r) ≤ p*(∑ r, b r)+s → c.val B univ ≤ U) :
    s / (p*(∑ r, b r)+s) * exp (-t*U) ≤ c.part p t (univ : Finset A) := by
  let M := p*(∑ r, b r)+s
  have k : 0 < M := add_pos_of_nonneg_of_pos
    (mul_nonneg hp.le (sum_nonneg fun i _ ↦ nn i)) hs
  have v : ∑ B : Finset R, coin p B * (M - ∑ r ∈ B, b r) = s := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,coin_sum,one_mul,coin_cost]
    unfold M; ring
  rw [div_mul_eq_mul_div,div_le_iff₀ k,part,sum_mul]
  conv_lhs => lhs;rw [← v]
  rw [sum_mul]
  apply sum_le_sum
  intro B _
  have q := coin_nn hp.le hh B
  by_cases h : ∑ r ∈ B,b r ≤ M
  · have l : 0 ≤ ∑ r ∈ B,b r := sum_nonneg fun r _ ↦ nn r
    have d := exp_le_exp.mpr (mul_le_mul_of_nonpos_left (f B h) (neg_nonpos.mpr ht.le))
    calc
      _ ≤ coin p B * M * exp (-t*c.val B univ) := mul_le_mul
        (mul_le_mul_of_nonneg_left (sub_le_self _ l) q) d (exp_pos _).le (by positivity)
      _ = _ := by ring
  exact (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos q (sub_nonpos.mpr (le_of_not_ge h))) (exp_pos _).le).trans (by positivity)
lemma maximize {ρ a k L M g : ℝ} (hp : 0 < p) (hh : p ≤ 1) (ht : 0 < t)
    (d : 0 < ρ) (e : ρ ≤ 1/100) (v : 8*ρ*g ≤ a) (x : 0 < a) (l : 0 < L)
    (m : p*L = M) (n : g*L ≤ log (Fintype.card A))
    (q : k*c.height univ ≤ a*L) (o : 0 < k)
    (b : R → ℝ) (nn : ∀ r, 0 ≤ b r) {s : ℝ} (hs : 0 < s)
    (i : exp (-t*a*M) ≤ s/(p*(∑ r,b r)+s))
    (f : ∀ B : Finset R, (∑ r ∈ B, b r) ≤ p*(∑ r, b r)+s → c.val B univ ≤ (g-8*a)*M) :
    ∃ X : Finset A, X.Nonempty ∧ 2*a*L ≤ log X.card ∧
      exp (-t*(p*log X.card)) ≤ exp (-t*a*M)*c.part p t X ∧
      ∀ Y ⊆ X, Y.Nonempty → c.obj p t (1+8*ρ) k Y ≤ c.obj p t (1+8*ρ) k X := by
  have h := (mul_le_mul_of_nonneg_right i (exp_pos _).le).trans (c.markov hp hh ht b nn hs f)
  have y := c.positive hp hh ht (univ_nonempty : (univ : Finset A).Nonempty)
  rw [← exp_add,← le_log_iff_exp_le y] at h
  let C := 1+8*ρ
  have z : 0 < C := by unfold C; positivity
  have u : C*(g-7*a) ≤ g-3*a := by unfold C; nlinarith
  have U : 2*a*L ≤ c.obj p t C k univ := by
    have J : -(g-3*a)*L ≤ C/(p*t)*log (c.part p t univ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have K := mul_le_mul_of_nonneg_left h z.le
      rw [← m] at K
      nlinarith only [K,mul_le_mul_of_nonneg_right u (show 0≤L*p*t by positivity)]
    rw [obj,card_univ];linarith
  let S := (univ : Finset A).powerset.filter Finset.Nonempty
  have j : univ ∈ S := by simp [S]
  obtain ⟨X,y,h⟩ := exists_max_image S (c.obj p t C k) ⟨_,j⟩
  have N := (mem_filter.mp y).2
  have r := U.trans (h _ j)
  have A0 : 0 ≤ c.height X := sum_nonneg fun _ _ ↦ by positivity
  have A1 := (c.bounds hp hh ht N).2
  have A2 := c.positive hp hh ht N
  have A3 : log (c.part p t X) ≤ 0 := log_nonpos A2.le A1
  unfold obj at r
  have E : 2*a*L ≤ log X.card := by
    linarith [mul_nonneg o.le A0,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ C/(p*t) by positivity) A3]
  refine ⟨X,N,E,?_,fun Z _ g ↦ h _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ Z),g⟩)⟩
  rw [← le_log_iff_exp_le (by positivity),log_mul (exp_pos _).ne' A2.ne',log_exp]
  have I : 2*a*L-log X.card ≤ C/(p*t)*log (c.part p t X) := by linarith [mul_nonneg o.le A0]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at I
  rw [← m]
  have R : C * log (c.part p t X) ≤ log (c.part p t X) :=
    by unfold C; nlinarith
  nlinarith only [I,R,show 0<a*L*p*t by positivity]
end FilterRank.Chart
namespace FilterRank.Chart
open scoped Classical
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
variable {c : Chart A R} (V : Plane c) {p t H ρ L k : ℝ} {K T : ℕ} {X : Finset A}
lemma supply (x : X.Nonempty) (hp : 0 < p) (hh : p ≤ 1) (ht : 0 < t)
    (a : 0 < ρ) (b : ρ ≤ 1/100) (m : 0 < H) (y : t*log H ≤ ρ)
    (h : ∀ r, (c.ht X r:ℝ) ≤ H) (l : 1 ≤ L) (z : log c.Z ≤ L)
    (d : 0 < K) (q : (p*Fintype.card R + 1) / K ≤ ρ * exp (-t*L))
    (g : exp (-t*(p*log X.card)) ≤ ρ * c.part p t X)
    (f : ∀ Y ⊆ X, Y.Nonempty → c.obj p t (1+8*ρ) k Y ≤ c.obj p t (1+8*ρ) k X)
    (i : (1+8*ρ) * ((T:ℝ)^2 * (L * p)) ≤ exp (-t*L))
    (n : ℕ) (u : ℝ) (e : 2*exp (p*log X.card) ≤ min c.Z (c.cap u))
    (w : ∀ r, ∀ P Q : Finset A, (Q.card:ℝ) ≤ c.Z →
      (∀ i ∈ P, ∀ j ∈ Q, V.o r false i < V.o r false j ∧ c.col i j = r) →
      (P.filter fun i ↦ ∃ j ∈ Q, c.d i j < u).card ≤ n) :
    ∃ D : Law V, D.X = X ∧ D.L = L ∧ D.n = n ∧ D.entropy ρ k T ∧
      ∀ r, (D.S r).card ≤ (K+1)*(Fintype.card R+1)^K := by
  let S := c.chosen X (p*log X.card) K
  let F := c.part p t X
  let Z r := mass (c.prob p t X) (S r)
  have C : exp (-t*L) ≤ F :=
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left z (neg_nonpos.mpr ht.le))).trans (c.bounds hp hh ht x).1
  have J : 0 < F := (exp_pos _).trans_le C
  have B r : (1-3*ρ)*p ≤ Z r := by
    have W (B) : c.val (insert r B) X ≤ log H + c.val B X := by
      have q : (c.rate (insert r B) X:ℝ) ≤ H*c.rate B X :=
        (Nat.cast_le.mpr (V.rate _ _ _)).trans (by rw [Nat.cast_mul];gcongr;exact h _)
      have z : 0 < (c.rate B X:ℝ) := by exact_mod_cast c.lower B x
      rw [val,val,← log_mul m.ne' z.ne']
      exact log_le_log (by exact_mod_cast c.lower _ x) q
    unfold Z mass S chosen
    simp only [sum_filter]
    refine le_trans ?_ (c.good hp hh ht x r K d _ H W)
    have E : p * exp (-t*(p*log X.card)) + p*(p*Fintype.card R+1)/K ≤ 2*ρ*p*F := by
      have o := mul_le_mul_of_nonneg_left g hp.le
      have r := mul_le_mul_of_nonneg_left (q.trans
        (mul_le_mul_of_nonneg_left C a.le)) hp.le
      rw [← mul_div_assoc] at r
      unfold F at *
      linarith
    have X := (div_le_iff₀ J).mpr E
    have O : 1-ρ ≤ exp (-t*log H) := by linarith [add_one_le_exp (-t*log H)]
    change _ ≤ _ - _/F
    linarith [mul_le_mul_of_nonneg_left O hp.le]
  have Zp r : 0 < Z r := (mul_pos (by linarith) hp).trans_le (B r)
  let D : Law V := {
    X := X
    x := x
    S := S
    w := fun r B ↦ c.prob p t X B / Z r
    nn := fun r B ↦ div_nonneg (div_nonneg (mul_nonneg (coin_nn hp.le hh B) (exp_pos _).le) J.le) (Zp r).le
    sum := fun r ↦ by unfold mass; rw [← sum_div];exact div_self (Zp r).ne'
    sub := fun _ _ h ↦ (mem_filter.mp h).2.1
    n := n
    u := u
    b := fun r B h ↦ by
      have o : 0 < (c.rate B X:ℝ) := by exact_mod_cast c.lower B x
      exact le_trans (mul_le_mul_of_nonneg_left
        ((log_le_iff_le_exp o).mp (mem_filter.mp h).2.2.1) (by norm_num)) e
    few := fun r B _ P Q h ↦ w r P Q ((Nat.cast_le.mpr h).trans (c.upper B X))
    L := L
    l := l
    ub := z }
  refine ⟨D,rfl,rfl,rfl,c.control D rfl x hp hh ht a b (p*log X.card) K T (fun r ↦ rfl) (fun r B ↦ rfl) B f ?_,?_⟩
  · change (1+8*ρ)/p*((T:ℝ)^2*(L*(p^2/F))) ≤ 1
    rw [show (1+8*ρ)/p*((T:ℝ)^2*(L*(p^2/F))) =
      ((1+8*ρ)*((T:ℝ)^2*(L*p)))/F by field_simp]
    exact (div_le_one J).mpr (i.trans C)
  intro r
  refine le_trans (card_le_card ?_) (few K (R:=R))
  exact fun B h ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2.2⟩
end FilterRank.Chart
namespace FilterRank
open Filter Topology
lemma scale (C s B a ε : ℝ) (x : 0 < a) (e : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, C*(1+L)^s * exp (B-a*L) < ε := by
  have h : Tendsto (fun L : ℝ ↦ 1+L) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have y := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s a x).comp h).const_mul (C*exp (B+a))
  rw [mul_zero] at y
  filter_upwards [y.eventually (gt_mem_nhds e)] with L H
  change C*exp (B+a)*((1+L)^s*exp (-a*(1+L))) < _ at H
  rw [show B-a*L=B+a+(-a*(1+L)) by ring,exp_add]
  linarith
lemma biggrid {ρ k L : ℝ} (o : 0 < k) (a : 0 < ρ) :
    ∃ (η β : ℝ) (n J T : ℕ), 0 < β ∧ β ≤ 1 ∧ 64*β ≤ ρ*η ∧ Law.Density k η ∧
      0 < n ∧ 8/(n:ℝ)*exp (2*L) ≤ β ∧ L < J*β ∧
      (Law.size (n^(J+1)) T:ℝ)*exp 1 < (1+β)^T := by
  obtain ⟨η,h,d⟩ := density (D:=(32/k)^2+4) (by positivity)
  let β := min (ρ*η/64) 1
  have b : 0 < β := by unfold β; positivity
  obtain ⟨n,m⟩ := exists_nat_gt (8*exp (2*L)/β)
  have p : 0 < (n:ℝ) := lt_trans (by positivity) m
  obtain ⟨J,j⟩ := exists_nat_gt (L/β)
  let r := n^(J+1)
  let C := ((2:ℝ)*r+1)^2*exp 1
  have x : 0 < log (1+β) := log_pos (by linarith)
  obtain ⟨T,U⟩ := ((tendsto_natCast_atTop_atTop.eventually (scale C 2 0 _ 1 x one_pos))).exists
  refine ⟨η,β,n,J,T,b,min_le_right _ _,?_,d,by exact_mod_cast p,?_,(div_lt_iff₀ b).mp j,?_⟩
  · linarith [show β≤ρ*η/64 from min_le_left _ _]
  · rw [div_mul_eq_mul_div,div_le_iff₀ p]
    linarith [(div_lt_iff₀ b).mp m]
  change C*(1+(T:ℝ))^(2:ℝ) * exp (0-log (1+β)*T) < 1 at U
  rw [zero_sub,exp_neg,mul_inv_lt_iff₀ (exp_pos _),one_mul,mul_comm (log _),exp_nat_mul,exp_log (by positivity),rpow_two] at U
  refine lt_of_le_of_lt ?_ U
  unfold Law.size
  change (((2*r*T+2*r+1)^2:ℕ):ℝ)*exp 1 ≤ _
  unfold C; push_cast
  rw [mul_right_comm _ (exp 1),← mul_pow]
  gcongr
  linarith [Nat.cast_nonneg (α:=ℝ) T]
end FilterRank
namespace FilterRank
open Filter Topology
variable {A R : Type} [DecidableEq A] [DecidableEq R] [Fintype R]
def poly (Q L : ℝ) := Q*(1+L)^Q
def allowance (Q L a D : ℝ) (N : ℕ) :=
  ⌊exp D * poly Q L * exp (log N - 2*a*L)⌋₊
structure Room (Q a k ρ M D : ℝ) (K : ℕ) where
  η : ℝ
  β : ℝ
  n : ℕ
  J : ℕ
  T : ℕ
  b : 0 < β
  b1 : β ≤ 1
  b2 : 64*β ≤ ρ*η
  law : Law.Density k η
  n0 : 0 < n
  gain : 8/(n:ℝ)*exp (2*D) ≤ β
  time : D < J*β
  large : (Law.size (n^(J+1)) T:ℝ)*exp 1 < (1+β)^T
namespace Room
variable {Q a k ρ M D : ℝ} {K : ℕ} (U : Room Q a k ρ M D K)
def fits (t L : ℝ) :=
  M ≤ L ∧ (1+8*ρ) * ((U.T:ℝ)^2 * (D * (M/L))) ≤ exp (-t*D) ∧
  exp (2*U.T*D - a*L) ≤ 1/2 ∧
  Q^2*(1+L)^2 * exp (2*U.T*D - a*L) ≤ 1 ∧
  exp (2*U.T*D - a*L) ≤ 1/((U.n^(U.J+1):ℕ):ℝ) ∧
  ((Law.size (U.n^(U.J+1)) U.T:ℝ) * ((K:ℝ)+1) * (Q+1)^K * exp D * Q) *
    (1+L)^((K:ℝ)+Q) * exp (2*U.T*D+2*D-a*L) ≤ U.β
lemma fitsLarge (t : ℝ) (y : 0<a) : ∀ᶠ L in atTop, U.fits t L := by
  have z := U.n0
  have p : 0 < (1:ℝ)/((U.n^(U.J+1):ℕ):ℝ) := by positivity
  let E := exp (-t*D)
  let C := (1+8*ρ)*(U.T:ℝ)^2 * D * M
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0,eventually_ge_atTop (C/E),
    scale 1 0 (2*U.T*D) a (1/2) y (by norm_num),scale (Q^2) 2 (2*U.T*D) a 1 y one_pos,
    scale 1 0 (2*U.T*D) a _ y p,
    scale ((Law.size (U.n^(U.J+1)) U.T:ℝ) * ((K:ℝ)+1) * (Q+1)^K * exp D * Q)
      (K+Q) (2*U.T*D+2*D) a _ y U.b] with L m h j o b d f
  refine ⟨m,?_,by simpa using o.le,by simpa using b.le,by simpa using d.le,f.le⟩
  have n : 0<E := exp_pos _
  have l : C/L ≤ E := (div_le_iff₀ h).mpr (by rw [mul_comm]; exact (div_le_iff₀ n).mp j)
  convert l using 1
  unfold C; ring
lemma reject [Nonempty R] {c : Chart A R} {V : Plane c} (P : Law V) {t L : ℝ}
    (f : U.fits t L) (q : 0 < Q) (l : 0 < L) (y : 0 < k) (s : 0 < ρ) (s1 : ρ ≤ 1)
    (r : (Fintype.card R:ℝ) ≤ Q*L) (w : k*c.height P.X ≤ a*L)
    (x : 2*a*L ≤ log P.X.card)
    (m : P.L = D) (n : P.n = allowance Q L a D P.X.card)
    (i : P.entropy ρ k U.T) (h : ∀ r, (P.S r).card ≤ (K+1)*(Fintype.card R+1)^K) : False := by
  obtain ⟨_,_,b,B,F,G⟩ := f
  have X : (0:ℝ)<P.X.card := Nat.cast_pos.mpr P.x.card_pos
  have d : 0 < (1:ℝ)+L := by positivity
  have u : P.tiny U.T k ≤ exp (2*U.T*D - a*L) := by
    rw [Law.tiny,m,div_le_iff₀ X]
    conv_rhs => rhs; rw [← exp_log X]
    rw [← exp_add,exp_le_exp]
    linarith
  have t : P.tiny U.T k ≤ 1/(Fintype.card R^2:ℕ) := by
    have j : 0 < Fintype.card R := Fintype.card_pos
    refine le_trans u ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast
    rw [mul_comm]
    refine le_trans ?_ B
    have m : (Fintype.card R:ℝ) ≤ Q*(1+L) := by nlinarith
    rw [← mul_pow]
    gcongr
  apply P.force s s1 y U.n0 U.b U.b1 U.b2 U.law (by rw [m]; exact U.gain)
    (by rw [m];exact U.time) U.large (u.trans b) t (u.trans F) _ i
  intro z
  let A := Law.size (U.n^(U.J+1)) U.T
  have R1 : (Fintype.card R:ℝ) + 1 ≤ (Q+1)*(1+L) := by nlinarith
  have H : ((P.S z).card:ℝ) ≤ ((K:ℝ)+1)*((Q+1)*(1+L))^K := by
    have v : ((P.S z).card:ℝ) ≤ ((K:ℝ)+1)*((Fintype.card R:ℝ)+1)^K := by exact_mod_cast h z
    exact v.trans (by gcongr)
  have N : (P.n:ℝ) ≤ exp D*poly Q L*exp (log P.X.card-2*a*L) := by
    rw [n,allowance]
    exact Nat.floor_le (by unfold poly; positivity)
  have J : (P.n:ℝ) * P.tiny U.T k * exp (2*D) ≤
      exp D*poly Q L*exp (2*U.T*D+2*D-a*L) := by
    unfold Law.tiny
    rw [m]
    calc
      _ ≤ exp D*poly Q L*exp (log P.X.card-2*a*L) *
          (exp (2*U.T*D+k*c.height P.X)/P.X.card) * exp (2*D) := by gcongr
      _ = exp D*poly Q L*exp (-2*a*L + (2*U.T*D+k*c.height P.X)+2*D) := by
        rw [exp_sub,exp_log X,exp_add (_+_) (2*D),exp_add (-2*a*L),show -2*a*L= -(2*a*L) by ring,exp_neg]
        field_simp
        <;> ring
      _ ≤ _ := by
        unfold poly
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  rw [m]
  push_cast
  calc
    _ = (A:ℝ)*(P.S z).card*((P.n:ℝ)*P.tiny U.T k*exp (2*D)) := by unfold A;ring
    _ ≤ (A:ℝ)*(((K:ℝ)+1)*((Q+1)*(1+L))^K)*(exp D*poly Q L*exp (2*U.T*D+2*D-a*L)) := by
      have t0 : 0 ≤ P.tiny U.T k := div_nonneg (exp_pos _).le X.le
      gcongr
    _ ≤ _ := by
      rw [rpow_add d,rpow_natCast] at G
      rw [mul_pow]
      unfold A poly
      linarith only [G]
end Room
end FilterRank
namespace FilterRank
open scoped Classical
open Filter Topology
variable {A R : Type} [DecidableEq A] [Fintype A] [Nonempty A] [DecidableEq R] [Fintype R] [Nonempty R]
def Core (Q H b g baseLog a ε M L : ℝ) :=
  ∀ {A R : Type} [DecidableEq A] [Fintype A] [Nonempty A] [DecidableEq R] [Fintype R] [Nonempty R]
    (c : Chart A R) (V : Plane c) (B : R → ℝ),
    (∀ r, 0 ≤ B r) → (∑ r, B r) ≤ Q*b*L^2 →
    g*L ≤ log (Fintype.card A) → log (Fintype.card A) ≤ baseLog*L →
    (Fintype.card R:ℝ) ≤ Q*L → (∀ r, (c.ht univ r:ℝ) ≤ H) →
    c.Z = exp ((baseLog+8*a)*M) →
    (∀ u, c.cap u = exp (M/L*(baseLog*u)+36*a*M)) →
    (∀ r j u, ((univ.filter fun i ↦ V.o r false i < V.o r false j ∧ c.col i j = r ∧
      c.d i j < u).card:ℝ) ≤ poly Q L*exp (baseLog*u)) →
    ∃ S : Finset R, (∑ r ∈ S, B r) ≤ M/L*(∑ r,B r)+ε*M*L ∧
      (g-8*a)*M ≤ c.val S univ
lemma predecessors {c : Chart A R} (V : Plane c) {Q L baseLog u D a : ℝ} (X : Finset A)
    (h : baseLog*u = log X.card - 2*a*L)
    (b : ∀ r j u, ((univ.filter fun i ↦ V.o r false i < V.o r false j ∧ c.col i j = r ∧
      c.d i j < u).card:ℝ) ≤ poly Q L*exp (baseLog*u))
    (q : 0 < Q) (l : 0 < L) (r : R)
    (P W : Finset A) (m : (W.card:ℝ) ≤ exp D)
    (d : ∀ i ∈ P, ∀ j ∈ W, V.o r false i < V.o r false j ∧ c.col i j = r) :
    (P.filter fun i ↦ ∃ j ∈ W, c.d i j < u).card ≤ allowance Q L a D X.card := by
  let E j := univ.filter fun i ↦ V.o r false i < V.o r false j ∧ c.col i j = r ∧ c.d i j < u
  have y : (P.filter fun i ↦ ∃ j ∈ W, c.d i j < u) ⊆ W.biUnion E := by
    intro i k
    obtain ⟨t,j,e,s⟩ := mem_filter.mp k
    exact mem_biUnion.mpr ⟨j,e,mem_filter.mpr ⟨mem_univ _,(d _ t _ e).1,(d _ t _ e).2,s⟩⟩
  refine (card_le_card y).trans (card_biUnion_le.trans (Nat.le_floor ?_))
  rw [Nat.cast_sum,← h,mul_assoc]
  refine le_trans (sum_le_card_nsmul W _ _ (fun i _ ↦ b r i u)) ?_
  rw [nsmul_eq_mul]
  unfold poly
  gcongr
/- 先固定目标尺度 M，再令原尺度 L 充分大。抽样概率取 M/L，未能选点的假设同时给出极大元的规模下界和加权损失上界。 -/
set_option maxHeartbeats 800000 in
lemma oneScale {Q H b g baseLog a ε k ρ t M L D : ℝ} {K : ℕ}
    (q : 0 < Q) (y : 0 < H) (z : 0 < b) (j : 0 < baseLog) (d : 0 < a)
    (e : 0 < ε) (o : 0 < k) (s : 0 < ρ) (s1 : ρ ≤ 1/100) (w : 0 < t)
    (hk : k*(Q*H) ≤ a) (hg : 8*ρ*g ≤ a) (ht : t*log H ≤ ρ)
    (m : 0 < M) (m1 : log 2 ≤ 8*a*M)
    (m2 : exp (-t*a*M) ≤ ε/(Q*b+ε)) (m3 : exp (-t*a*M) ≤ ρ)
    (Z : (baseLog+8*a)*M = D) (Z1 : 1 ≤ D)
    (pK : 0 < K) (vK : (M*Q+1)/K ≤ ρ*exp (-t*D))
    (U : Room Q a k ρ M D K) (F : U.fits t L) :
    Core Q H b g baseLog a ε M L := by
  intro A R _ _ _ _ _ _ c V B nn tot low high cR count cZ cap cost
  rw [Z] at cZ
  have l := m.trans_le F.1
  let p := M/L
  have p0 : 0 < p := div_pos m l
  have p1 : p ≤ 1 := (div_le_one l).mpr F.1
  have pL : p*L = M := div_mul_cancel₀ _ l.ne'
  have g0 : 0 < ε*M*L := by positivity
  have K1 : p*Fintype.card R ≤ M*Q := by
    nlinarith only [mul_le_mul_of_nonneg_left cR p0.le,congrArg (fun x ↦ x*Q) pL]
  have T : exp (-t*a*M) ≤ ε*M*L/(p*(∑ r,B r)+ε*M*L) := by
    have C : 0 ≤ ∑ r,B r := sum_nonneg fun i _ ↦ nn _
    refine m2.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    have t0 : p * ∑ r,B r ≤ Q*b*M*L := by
      calc
        _ ≤ p*(Q*b*L^2) := mul_le_mul_of_nonneg_left tot p0.le
        _ = Q*b*(p*L)*L := by ring
        _ = _ := by rw [pL]
    nlinarith only [mul_le_mul_of_nonneg_left t0 e.le]
  have S (P : Finset A) : k*c.height P ≤ a*L := by
    have h := sum_le_card_nsmul univ (fun r ↦ (c.ht P r:ℝ)) H (fun i _ ↦
      (Nat.cast_le.mpr (c.hmono (subset_univ P) i)).trans (count i))
    rw [nsmul_eq_mul,card_univ] at h
    unfold Chart.height
    nlinarith only [mul_le_mul_of_nonneg_left h o.le,
      mul_le_mul_of_nonneg_right cR (mul_pos o y).le,mul_le_mul_of_nonneg_right hk l.le]
  by_contra! f
  obtain ⟨X,x,N,G,A0⟩ := c.maximize p0 p1 w s s1 hg d l pL low (S _) o B nn g0 T
    (fun B e ↦ (f B e).le)
  let u := (log X.card-2*a*L)/baseLog
  have E : baseLog*u = log X.card-2*a*L := mul_div_cancel₀ _ j.ne'
  have R : 2*exp (p*log X.card) ≤ min c.Z (c.cap u) := by
    have H : p*log X.card ≤ baseLog*M := by
      have A := log_le_log (Nat.cast_pos.mpr x.card_pos)
        (Nat.cast_le.mpr (card_le_univ X))
      nlinarith only [mul_le_mul_of_nonneg_left (A.trans high) p0.le,
        congrArg (fun x ↦ baseLog*x) pL]
    rw [cap,cZ,← Z,← exp_log (by norm_num : (0:ℝ)<2),← exp_add,le_min_iff,
      exp_le_exp,exp_le_exp,E]
    constructor
    · linarith
    change _ ≤ p*_ + _
    nlinarith only [m1,congrArg (fun x ↦ a*x) pL,mul_pos d m]
  obtain ⟨P,PX,PD,PN,I,H⟩ := Chart.supply V x p0 p1 w s s1 y ht
    (fun r ↦ (Nat.cast_le.mpr (c.hmono (subset_univ X) r)).trans (count r))
    Z1 (by rw [cZ,log_exp]) pK ((div_le_div_of_nonneg_right (add_le_add K1 le_rfl)
      (Nat.cast_nonneg K)).trans vK)
    (G.trans (mul_le_mul_of_nonneg_right m3 (c.positive p0 p1 w x).le)) A0 F.2.1
    (allowance Q L a D X.card) u R (fun r P W h ↦ predecessors V X E cost q l r P W (h.trans_eq cZ))
  exact U.reject P F q l o s (by linarith) cR (S _) (by rw [PX];exact N) PD
    (by rw [PX];exact PN) I H
end FilterRank
namespace FilterRank
open Filter Topology
lemma threshold {Q H b g baseLog a ε : ℝ} (q : 0 < Q) (y : 1 ≤ H) (z : 0 < b)
    (j : 0 < baseLog) (h : 0 < g) (d : 0 < a) (e : 0 < ε) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∃ L₀ : ℝ → ℝ,
      ∀ M L : ℝ, M₀ ≤ M → L₀ M ≤ L → Core Q H b g baseLog a ε M L := by
  let k := a/(Q*H)
  let ρ := min (1/100:ℝ) (a/(8*g))
  have o : 0 < k := by unfold k;positivity
  have s : 0 < ρ := by unfold ρ;positivity
  have s1 : ρ ≤ 1/100 := min_le_left _ _
  let t := ρ/(log H+1)
  have i := log_nonneg y
  have w : 0 < t := by unfold t;positivity
  have ht : t*log H ≤ ρ := by
    calc
      _ ≤ t*(log H+1) := mul_le_mul_of_nonneg_left (by linarith) w.le
      _ = _ := div_mul_cancel₀ _ (by positivity)
  have hk : k*(Q*H) ≤ a := (div_mul_cancel₀ _ (by positivity : Q*H ≠ 0)).le
  have hg : 8*ρ*g ≤ a := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 8*g)).mp (min_le_right (1/100:ℝ) (a/(8*g)))
    unfold ρ; linarith
  have r : ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧ ∀ᶠ L : ℝ in atTop, Core Q H b g baseLog a ε M L := by
    have A := scale 1 0 0 (t*a) (min ρ (ε/(Q*b+ε))) (by positivity) (by positivity)
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (log 2/(8*a)),
      eventually_ge_atTop (1/(baseLog+8*a)),A] with M m l u v
    have hM : 0 < M := by linarith
    let D := (baseLog+8*a)*M
    have H : exp (-t*a*M) ≤ min ρ (ε/(Q*b+ε)) := by simpa [neg_mul] using v.le
    have J : log 2 ≤ 8*a*M := by linarith [(div_le_iff₀ (by positivity)).mp l]
    have W : 1 ≤ D := by unfold D; linarith [(div_le_iff₀ (by positivity)).mp u]
    obtain ⟨K,Y⟩ := exists_nat_gt ((M*Q+1)/(ρ*exp (-t*D)))
    have Z : 0 < (K:ℝ) := lt_trans (by positivity) Y
    have B : (M*Q+1)/K ≤ ρ*exp (-t*D) := by
      rw [div_le_iff₀ Z]
      linarith [(div_lt_iff₀ (by positivity)).mp Y]
    obtain ⟨η,β,n,J',T,n1,n2,n3,n4,n5,n6,n7,n8⟩ := biggrid (L:=D) o s
    let U : Room Q a k ρ M D K := ⟨η,β,n,J',T,n1,n2,n3,n4,n5,n6,n7,n8⟩
    refine ⟨m,?_⟩
    filter_upwards [U.fitsLarge t d] with L f
    exact oneScale q (zero_lt_one.trans_le y) z j d e o s s1 w hk hg ht hM J
      (H.trans (min_le_right _ _)) (H.trans (min_le_left _ _)) rfl W
      (by exact_mod_cast Z) B U f
  obtain ⟨M₀,G⟩ := eventually_atTop.mp r
  have k M : ∃ P : ℝ, ∀ L : ℝ, M₀ ≤ M → P ≤ L → Core Q H b g baseLog a ε M L := by
    by_cases i : M₀ ≤ M
    · obtain ⟨P,F⟩ := eventually_atTop.mp (G _ i).2
      exact ⟨P,fun L _ l ↦ F L l⟩
    exact ⟨0,fun _ a ↦ (i a).elim⟩
  choose P f using k
  exact ⟨M₀,(G _ le_rfl).1,P,f⟩
end FilterRank
namespace FilterRank
open scoped EuclideanGeometry Classical
open EuclideanGeometry Erdos838 J.RefProcess
variable {A : Type} [DecidableEq A] [Fintype A] [Nonempty A] (P : RestrictionData A)
def sep (f : A → Bool) : Prop :=
  ∃ a b c : ℝ, ∀ i, (f i = true → 0 < a*P.pos i 0+b*P.pos i 1+c) ∧
    (f i = false → a*P.pos i 0+b*P.pos i 1+c < 0)
def order (r : Fin P.q) (b : Bool) (x : A) :=
  if b then Fintype.card A - (P.ord r.succ x).val else (P.ord r.castSucc x).val
lemma ordInj (r : Fin P.q) (b : Bool) : Function.Injective (order P r b) := by
  intro i j h
  cases b
  · exact (P.ord r.castSucc).injective (Fin.ext h)
  simp only [order,if_true] at h
  apply (P.ord r.succ).injective
  exact Fin.ext (by omega)
lemma rev (r : Fin P.q) (i j : A) (h : i ≠ j) :
    (∀ b, order P r b i < order P r b j) ↔
      (P.pos i 0 < P.pos j 0 ∧ P.band i j = r) := by
  have E (x y) (n : x ≠ y) (k : P.pos x 0 < P.pos y 0) :
      (order P r false x < order P r false y ↔ r.val ≤ (P.band x y).val) ∧
      (order P r true x < order P r true y ↔ (P.band x y).val ≤ r.val) := by
    refine ⟨P.hband_spec x y n r.castSucc k,?_⟩
    have u := P.hband_spec x y n r.succ k
    have v := (P.ord r.succ).injective.ne n
    simp only [order,if_true]
    rw [Fin.lt_def,Fin.val_succ] at u
    omega
  rcases lt_or_gt_of_ne (P.hdx i j h) with w|w
  · obtain ⟨s,t⟩ := E _ _ h w
    constructor
    · exact fun a ↦ ⟨w,Fin.ext (le_antisymm (t.mp (a true)) (s.mp (a false)))⟩
    rintro ⟨_,q⟩ b
    cases b
    · exact s.mpr (congrArg Fin.val q).ge
    exact t.mpr (congrArg Fin.val q).le
  obtain ⟨s,t⟩ := E _ _ h.symm w
  refine iff_of_false (fun a ↦ ?_) fun b ↦ w.not_gt b.1
  rcases le_total r.val (P.band j i).val with k|k
  · exact (s.mpr k).not_gt (a false)
  exact (t.mpr k).not_gt (a true)
lemma line (r : Fin P.q) (b : Bool) (f : A → Bool)
    (h : ∀ i j, order P r b i ≤ order P r b j → f i = true → f j = true) :
    sep P f := by
  let S k := univ.filter fun x ↦ f x = k
  have K x k (e : f x = k) : x ∈ S k := mem_filter.mpr ⟨mem_univ _,e⟩
  have d x (i : x ∈ S false) y (j : y ∈ S true) :
      order P r b x < order P r b y :=
    lt_of_not_ge fun l ↦ Bool.false_ne_true (((mem_filter.mp i).2).symm.trans (h _ _ l (mem_filter.mp j).2))
  cases b
  · obtain ⟨a,b,c,v,w⟩ := P.hsep r.castSucc (S false) (S true) (fun x i y j ↦ d x i y j)
    exact ⟨-a,-b,-c,fun i ↦ ⟨fun k ↦ by linarith [w i (K _ _ k)],fun k ↦ by linarith [v i (K _ _ k)]⟩⟩
  have e : ∀ i ∈ S true, ∀ j ∈ S false, P.ord r.succ i < P.ord r.succ j := by
    intro i a j k
    have := d j k i a
    simp only [order,if_true] at this
    omega
  obtain ⟨a,b,c,v,w⟩ := P.hsep r.succ (S true) (S false) e
  exact ⟨a,b,c,fun i ↦ ⟨fun k ↦ v i (K _ _ k),fun k ↦ w i (K _ _ k)⟩⟩
lemma signs (Y : Finset A) (K : Finset (A → Bool)) (h : ∀ f ∈ K, sep P f) :
    (Y.image (pattern K)).card ≤ (K.card + 1)^2 := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  choose a b c T using fun j : Fin K.card ↦ h (e j).1 (e j).2
  have t j i : (e j).1 i = decide (0 < a j*P.pos i 0+b j*P.pos i 1+c j) := by
    cases x : (e j).1 i
    · exact (decide_eq_false ((T j i).2 x).not_gt).symm
    exact (decide_eq_true ((T j i).1 x)).symm
  let G (z : ℝ²) (j : Fin K.card) := decide (0 < a j*z 0+b j*z 1+c j)
  have m : ((Y.image P.pos).image G).card ≤ 1+K.card*(K.card+1)/2 := by
    apply Erdos838.df
    intro j z k
    obtain ⟨i,_,rfl⟩ := mem_image.mp k
    cases x : (e j).1 i
    · exact ((T j i).2 x).ne
    exact ((T j i).1 x).ne'
  rw [image_image] at m
  refine le_trans (Law.cardImg ?_) (m.trans (by nlinarith [Nat.div_le_self (K.card*(K.card+1)) 2]))
  intro i u j w q
  ext f
  simp only [pattern,mem_filter]
  by_cases l : f ∈ K
  · obtain ⟨z,x⟩ := e.surjective ⟨f,l⟩
    have g := congrFun q z
    change G (P.pos i) z = G (P.pos j) z at g
    have a : (e z).1 i = (e z).1 j := (t z i).trans (g.trans (t z j).symm)
    rw [x] at a
    exact and_congr_right fun _ ↦ by rw [show f i = f j from a]
  simp [l]
def chart (M ε : ℝ) (m : 0 < M) : Chart A (Fin P.q) where
  col := P.band
  sym := P.hband_symm
  d := P.dCost
  ds := P.hdCost_symm
  cap x := (2:ℝ)^(M/P.L*x+18*ε*M)
  nn _ := by positivity
  inc := by
    have := P.hL_pos
    intro a b h
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  Z := max 1 ((2:ℝ)^((1+4*ε)*M))
  z := le_max_left _ _
lemma imageBound {X Y : Type} {d e : DecidableEq Y} {f : X → Y} {Z : Finset X} {n : ℕ}
    (h : (@Finset.image X Y d f Z).card ≤ n) :
    (@Finset.image X Y e f Z).card ≤ n := by
  cases Subsingleton.elim d e
  exact h
set_option maxHeartbeats 800000 in
def plane (M ε : ℝ) (m : 0 < M) : Plane (chart P M ε m) where
  o := order P
  inj := ordInj P
  edge r i j h := by
    rw [rev P r i j h,rev P r j i h.symm,P.hband_symm j i]
    change P.band i j = r ↔ _
    rcases lt_or_gt_of_ne (P.hdx i j h) with d|d
    · simp [d,d.not_gt]
    simp [d,d.not_gt]
  family := sep P
  cut := line P
  count Y K h := imageBound (signs P Y K h)
end FilterRank
namespace FilterRank
open scoped EuclideanGeometry Classical
open EuclideanGeometry Erdos838 J.RefProcess J.RandomTreeMain
set_option maxHeartbeats 650000 in
lemma select : J.RandomTreeMain.Select := by
  intro γ δ b Q ε H g _ _ z q y e _
  have j : 0 < log 2 := log_pos (by norm_num)
  let a := ε*log 2/2
  have x : 0 < a := by unfold a; positivity
  obtain ⟨M₀,m0,L₀,u⟩ := threshold q
    (show (1:ℝ) ≤ H by exact_mod_cast (show 1 ≤ H by omega)) z j (mul_pos g j) x e
  refine ⟨M₀,m0,L₀,?_⟩
  intro A _ _ _ P M v w g0 d0 b0 q0 y0
  have m : 0 < M := lt_of_lt_of_le one_pos (m0.trans v)
  letI : Nonempty (Fin P.q) := ⟨⟨0,P.hq_pos⟩⟩
  let c := chart P M ε m
  let V := plane P M ε m
  let B r := P.aBud r+P.cBud r
  have hB : ∀ r, 0 ≤ B r := fun r ↦ add_nonneg (P.ha_nn r) (P.hc_nn r)
  have tot : (∑ r,B r) ≤ Q*b*P.L^2 := by rw [← b0,← q0];exact P.totalBudget_le
  have low : γ*log 2*P.L ≤ log (Fintype.card A) := by
    have i := log_le_log (by positivity) P.n_lo
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),log_exp,g0] at i
    linarith
  have high : log (Fintype.card A) ≤ log 2*P.L := by
    have i := log_le_log (by positivity) P.n_hi
    rwa [rpow_def_of_pos (by norm_num : (0:ℝ)<2),log_exp] at i
  have card : (Fintype.card (Fin P.q):ℝ) ≤ Q*P.L := by rw [Fintype.card_fin,← q0];exact P.hq_le
  have ht r : (c.ht univ r:ℝ) ≤ H := by
    apply Nat.cast_le.mpr
    rw [← y0]
    exact c.htBound _ _ (P.hband_height r)
  have Z : c.Z = (2:ℝ)^((1+4*ε)*M) :=
    max_eq_right (one_le_rpow (by norm_num) (by positivity))
  have ZZ : c.Z = exp ((log 2+8*a)*M) := by
    rw [Z,rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    unfold a;congr 1;ring
  have cap (t) : c.cap t = exp (M/P.L*(log 2*t)+36*a*M) := by
    change (2:ℝ)^(M/P.L*t+18*ε*M) = _
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    unfold a;congr 1;ring
  have cost (r j t) : ((univ.filter fun i ↦ V.o r false i < V.o r false j ∧
      c.col i j = r ∧ c.d i j < t).card:ℝ) ≤ poly Q P.L * exp (log 2*t) := by
    rw [← q0,← rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (P.hdCost_count j t)
    intro i h
    obtain ⟨i',d,k,l⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨i',?_,l⟩
    have s := (V.edge r i j (ne_of_apply_ne _ d.ne)).mp k
    have M := s.resolve_right (fun f ↦ d.not_gt (f false))
    exact ((rev P r i j (ne_of_apply_ne _ d.ne)).mp M).1
  obtain ⟨S,h,i⟩ := u M _ v w c V B hB tot low high card ht ZZ cap cost
  obtain ⟨T,_,t,k⟩ := c.exists_rate S univ
  refine ⟨T,(fun r ↦ decide (r ∈ S)),?_,?_,?_,?_,?_⟩
  · change (∑ r, (if decide (r ∈ S) = true then (1:ℝ) else 0)*B r) ≤
      M/P.L * (∑ r,B r)+ε*M*P.L
    simpa [ite_mul,← sum_filter] using h
  · have l0 : (0:ℝ) < c.rate S univ := by exact_mod_cast c.lower S (univ_nonempty : (univ:Finset A).Nonempty)
    have h1 := (le_log_iff_exp_le l0).mp i
    rw [k,rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    have E : log 2*((γ-4*ε)*M) = (γ*log 2-8*a)*M := by unfold a;ring
    rw [E]
    exact (mul_le_of_le_one_left (exp_pos _).le (by norm_num)).trans h1
  · exact t.1.trans_eq Z
  · exact fun i a j b d ↦ decide_eq_true (t.2.1 _ a _ b d)
  intro i a l
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (t.2.2 i a l)
  intro j h
  obtain ⟨k,q,d⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨k,ne_of_apply_ne (fun i ↦ P.pos i 0) q.ne,d⟩
end FilterRank
end
theorem OMA.solution : type_of% @Erdos838.erdos_838.parts.ii :=
  ⟨_, J.Main.tendsto_log_f_div_sq FilterRank.select⟩
