import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
# Common factors of two supports in the single-pair case

Remove the two disjoint sevens. A quintic through all but two of
the remaining nodes is nonzero at both if neither support uses
either seven. The common support factors divide this quintic (H1).
Peel off lines with more residual nodes than the remaining degree
allows (H2). H3 asks for the exclusion with the resulting simultaneous
restrictions on every two supports among the fifteen grid nodes.

The degree-seven statement was adapted by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
  let L := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let c := fun x (S : Finset (Finset (ℝ × ℝ))) =>
    S.card = 7 ∧ (∀ l ∈ S, L l) ∧ S.biUnion id = X.erase x
  ∀ K : Finset (Finset (ℝ × ℝ)), K.card = 2 → (K.biUnion id).card = 14 →
  (∀ l ∈ K, L l) →
  ∀ y ∈ X, ∀ z ∈ X, y ≠ z → y ∉ K.biUnion id → z ∉ K.biUnion id →
  ∀ T V, c y T → c z V → Disjoint T K → Disjoint V K →
  let I := T ∩ V
  let N := X \ (K.biUnion id ∪ {y,z})
  let ev := fun p : ℝ × ℝ => MvPolynomial.aeval ![p.1,p.2]
  ∃ F : MvPolynomial (Fin 2) ℝ, F.totalDegree + I.card ≤ 5 ∧
    ev y F ≠ 0 ∧ ev z F ≠ 0 ∧ ∀ p ∈ N \ I.biUnion id, ev p F = 0

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ),
  let L := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  ∀ N ⊆ X, ∀ y z : ℝ × ℝ, ∀ I : Finset (Finset (ℝ × ℝ)),
  (∀ l ∈ I, L l) → y ∉ I.biUnion id → z ∉ I.biUnion id →
  let ev := fun p : ℝ × ℝ => MvPolynomial.aeval ![p.1,p.2]
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree + I.card ≤ d →
  ev y F ≠ 0 → ev z F ≠ 0 → (∀ p ∈ N \ I.biUnion id, ev p F = 0) →
  ∃ J, I ⊆ J ∧ J.card ≤ d ∧ y ∉ J.biUnion id ∧ z ∉ J.biUnion id ∧
    (∀ l ∈ J, L l) ∧ ∀ l, L l → (l ∩ (N \ J.biUnion id)).card + J.card ≤ d

def H3 : Prop :=
  let P:=Finset (ℝ×ℝ)
  let U:=fun D : Finset P=>D.biUnion id
  ∀ X : P,IsGC 7 X→
  let L:=fun l : P=>∃ u : ℝ×ℝ×ℝ,
  (u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
  (∀ l,L l→l.card≤7)→
  (∀ a b c,L a→L b→L c→a.card=7→b.card=7→c.card=7→
  Disjoint a b→Disjoint a c→¬ Disjoint b c)→
  (∀ D : Finset P,(∀ l∈D,L l)→D.card≤4→(D.biUnion id).card≤25)→
  let c:=fun x (S : Finset P)=>
  S.card=7∧(∀ l∈S,L l)∧U S=X.erase x
  let M:=fun R : Finset P=>X\U R
  ∀ G : Finset (Finset P),G.card=3→
  (∀ R,R∈G↔(∀ l∈R,L l)∧R.card=5∧(U R).card=30)→
  (∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀ R∈G,∀ l∈R,5≤(l\(R.erase l).biUnion id).card)→
  (∀ R∈G,IsGC 2 (M R)∧∀ l,L l→(l∩M R).card≤3)→
  let Z:=X\G.biUnion M
  Z.card=18→
  (∀ l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→
  (∀ R∈G,∀ Q∈G,R≠Q→
  (∑ x∈U Q,((R.filter fun l=>x∈l).card - 1))+
  (∑ x∈U R,((Q.filter fun l=>x∈l).card - 1))+
  ((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
  (∑ R∈G,∑ l∈R,l.card)≤93→
  (∀ R∈G,(∑ l∈R,l.card)≤32)→
  (∀ x∈Z,∀ S,c x S→∀ R∈G,∀ l∈S∩R,
  6≤l.card∧(l∩Z).card+l.card=10∧∀ Q∈G,Q≠R→(l∩U Q).card=5)→
  ∀ x∈Z,∀ S,c x S→∀ R∈G,(S∩R).card=2→
  (U (S∩R)).card=14→
  (∀ y∈U R,∀ T,c y T→S∩R⊆T→x=y)→
  (∀ Q∈G,Q≠R→(S∩Q).card≤1)→
  (let K:=S∩R
  let D:=U K
  (∀ v∈R,x∈v→v.card=6∧Disjoint v D∧∀ y∈U R,∀ T,c y T→v∉T)∧
  (∀ v∈R\S,v.card=5+(if x∈v then 1 else 0)+(v∩D).card)∧
  (∀ y∈U R,y∉D→x≠y→∀ T,c y T→
  Disjoint T K∧(∀ m∈T,∀ k∈K,(k∩m).card=1)∧
  ∀ v∈T∩R,v.card=7∧(v∩D).card=2))→
  (∀ Q∈G,∀ r∈Q,∀ l,L l→l∉Q→2≤l.card→
  let A:=r\U (Q.erase r)
  let B:=A.filter fun y=>∀ T,c y T→l∉T
  let t:=(l∩M Q).card+B.card
  4≤t∧
  (t=4→∀ p∈l∩M Q,∀ a b,L a→L b→(M Q).erase p⊆a∪b→B⊆l∪a∪b))→
  (let W:=U R \ (U (S∩R) ∪ {x})
  ∀ y∈W,∀ z∈W,y≠z→∀ T V,c y T→c z V→
  let N:=X\(U (S∩R)∪{y,z})
  ∃ J,T∩V⊆J∧J.card≤5∧y∉U J∧z∉U J∧
  (∀ l∈J,L l)∧∀ l,L l→(l∩(N\U J)).card+J.card≤5)→False

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro shared peel close X gc L cap flat low c M G g fam sep priv small Z zs lim pair total per used x xZ S cover R hr two full uniq others cond bound
  apply close X gc cap flat low G g fam sep priv small zs lim pair total per used x xZ S cover R hr two full uniq others cond bound
  let K := S ∩ R
  let D := K.biUnion id
  let W := R.biUnion id \ (D ∪ {x})
  intro W' y hy z hz yz T V covT covV
  change y ∈ W at hy
  change z ∈ W at hz
  have info (p) (hp : p ∈ W) : p ∈ X ∧ p ∉ D ∧ x ≠ p := by
    obtain ⟨pr,no⟩ := mem_sdiff.mp hp
    obtain ⟨a,ar,pa⟩ := mem_biUnion.mp pr
    obtain ⟨u,_,eq⟩ := ((fam R).mp hr).1 a ar
    change p ∈ a at pa
    rw [eq] at pa
    exact ⟨(mem_filter.mp pa).1,fun h => no (mem_union_left _ h),
      fun e => no (mem_union_right _ (mem_singleton.mpr e.symm))⟩
  obtain ⟨yx,yd,xy⟩ := info y hy
  obtain ⟨zx,zd,xz⟩ := info z hz
  have ct := cond.2.2 y (mem_sdiff.mp hy).1 yd xy T covT
  have cv := cond.2.2 z (mem_sdiff.mp hz).1 zd xz V covV
  obtain ⟨F,deg,ny,nz,van⟩ := shared X gc K two full (fun l hl =>
    cover.2.1 l (mem_inter.mp hl).1)
    y yx z zx yz yd zd T V covT covV ct.1 cv.1
  apply peel X (X \ (D ∪ {y,z})) (sdiff_subset) y z (T ∩ V)
    (fun l hl => covT.2.1 l (mem_inter.mp hl).1) _ _ 5 F deg ny nz van
  · intro h
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp h
    have h' : y ∈ T.biUnion id := mem_biUnion.mpr ⟨l,(mem_inter.mp hl).1,yl⟩
    rw [show T.biUnion id = X.erase y from covT.2.2] at h'
    exact notMem_erase _ _ h'
  · intro h
    obtain ⟨l,hl,zl⟩ := mem_biUnion.mp h
    have h' : z ∈ V.biUnion id := mem_biUnion.mpr ⟨l,(mem_inter.mp hl).2,zl⟩
    rw [show V.biUnion id = X.erase z from covV.2.2] at h'
    exact notMem_erase _ _ h'

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
