import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
# A forced factor in the single-pair case

Off the two sevens, two rows have five nodes each and a third has
six. If one five-node row meets either seven, count the support lines
through a point of intersection. The common-factor restrictions force
at least four of the five nodes in the other row to use the first row
(H1). A cubic interpolation argument extends four users to all five
(H2). H3 asks for the exclusion with this extra restriction.

The degree-seven statement was adapted by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  let P := Finset (ℝ × ℝ)
  let U := fun D : Finset P => D.biUnion id
  ∀ X : P, IsGC 7 X →
  let L := fun l : P => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let c := fun y (T : Finset P) =>
    T.card = 7 ∧ (∀ l ∈ T, L l) ∧ U T = X.erase y
  (∀ l, L l → l.card ≤ 7) →
  ∀ R K : Finset P, (∀ l ∈ R, L l) → K ⊆ R → R.card = 5 → K.card = 2 →
  (U R).card = 30 → (U K).card = 14 →
  ∀ x ∈ U R, (∀ a ∈ U K, (R.filter fun l => a ∈ l).card ≤ 2) →
  (∀ v ∈ R, x ∈ v → v.card = 6 ∧ Disjoint v (U K)) →
  (∀ v ∈ R \ K, x ∉ v → (v \ U K).card = 5) →
  let W := U R \ (U K ∪ {x})
  (∀ y ∈ W, ∀ T, c y T → ∀ m ∈ T, ∀ k ∈ K, (k ∩ m).card = 1) →
  (∀ y ∈ W, ∀ z ∈ W, y ≠ z → ∀ T V, c y T → c z V →
    let N := X \ (U K ∪ {y,z})
    ∃ J, T ∩ V ⊆ J ∧ J.card ≤ 5 ∧ y ∉ U J ∧ z ∉ U J ∧
      (∀ l ∈ J, L l) ∧ ∀ l, L l → (l ∩ (N \ U J)).card + J.card ≤ 5) →
  ∀ C ∈ R \ K, ¬ Disjoint C (U K) →
  ∀ D ∈ R \ K, D ≠ C → x ∉ D →
  ((D \ U K).filter fun y => ∀ T, c y T → C ∉ T).card ≤ 1

def H2 : Prop :=
  let P := Finset (ℝ × ℝ)
  let U := fun D : Finset P => D.biUnion id
  ∀ X : P, IsGC 7 X →
  let L := fun l : P => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let c := fun y (T : Finset P) =>
    T.card = 7 ∧ (∀ l ∈ T, L l) ∧ U T = X.erase y
  ∀ R : Finset P, (∀ l ∈ R, L l) → R.card = 5 → IsGC 2 (X \ U R) →
  ∀ C ∈ R, ∀ D ∈ R, D ≠ C →
  let B := D \ U (R.erase D)
  (B.filter fun y => ∀ T, c y T → C ∉ T).card ≤ 1 →
  ∀ y ∈ B, ∀ T, c y T → C ∈ T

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
  (∀ l∈J,L l)∧∀ l,L l→(l∩(N\U J)).card+J.card≤5)→
  (∀ v∈R\S,¬Disjoint v (U (S∩R))→∀ u∈R\S,u≠v→x∉u→
  ∀ y∈u\U (S∩R),∀ T,c y T→v∈T)→False

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro count extend close X gc L cap flat low c M G g fam sep priv small Z zs lim pair total per used x xZ S cover R hr two full uniq others cond bound cert
  let U := fun R : Finset (Finset (ℝ × ℝ)) => R.biUnion id
  apply close X gc cap flat low G g fam sep priv small zs lim pair total per used x xZ S cover R hr two full uniq others cond bound cert
  intro C cr hit D dr ne xd y yd T cov
  let K := S ∩ R
  obtain ⟨ls,r5,r30⟩ := (fam R).mp hr
  have kr : K ⊆ R := inter_subset_right
  have diff : R \ K = R \ S := by ext; simp [K]
  have xr : x ∈ U R := by
    by_contra h
    exact (mem_sdiff.mp xZ).2 (mem_biUnion.mpr ⟨R,hr,mem_sdiff.mpr ⟨(mem_sdiff.mp xZ).1,h⟩⟩)
  have mult (a) (ha : a ∈ U K) : (R.filter fun l => a ∈ l).card ≤ 2 := by
    obtain ⟨l,lk,al⟩ := mem_biUnion.mp ha
    obtain ⟨v,_,eq⟩ := ls l (kr lk)
    change a∈l at al
    rw [eq] at al
    have ax := (mem_filter.mp al).1
    have qn : (G.erase R).card = 2 := by rw [card_erase_of_mem hr,g]
    obtain ⟨Q,V,n,e⟩ := card_eq_two.mp qn
    have q := mem_erase.mp (show Q ∈ G.erase R by rw [e]; simp)
    have v' := mem_erase.mp (show V ∈ G.erase R by rw [e]; simp)
    obtain ⟨A,ag,nr,aa⟩ : ∃ A ∈ G, A ≠ R ∧ a ∈ U A := by
      by_cases h : a ∈ U Q
      · exact ⟨Q,q.2,q.1,h⟩
      refine ⟨V,v'.2,v'.1,?_⟩
      by_contra b
      exact disjoint_left.mp (sep Q q.2 V v'.2 n).2
        (mem_sdiff.mpr ⟨ax,h⟩) (mem_sdiff.mpr ⟨ax,b⟩)
    have t := pair R hr A ag nr.symm
    have step := single_le_sum (f := fun p => (R.filter fun l => p ∈ l).card - 1)
      (fun p _ => Nat.zero_le _) aa
    have h : (R.filter fun l => a ∈ l).card - 1 ≤ 1 :=
      step.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans t.le))
    omega
  have size (v) (hv : v ∈ R \ K) (n : x ∉ v) : (v \ U K).card = 5 := by
    have h := cond.2.1 v (diff ▸ hv)
    rw [if_neg n] at h
    have t := card_sdiff_add_card_inter v (U K)
    change v.card = 5 + 0 + (v ∩ U K).card at h
    omega
  have ck : C ∈ R \ K := diff.symm ▸ cr
  have dk : D ∈ R \ K := diff.symm ▸ dr
  have step := count X gc cap R K ls kr r5 two r30 full x xr mult
    (fun v hv h => ⟨(cond.1 v hv h).1,(cond.1 v hv h).2.1⟩) size
    (fun y hy T cov => (cond.2.2 y (mem_sdiff.mp hy).1
      (fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h))
      (fun e => (mem_sdiff.mp hy).2 (mem_union_right _ (mem_singleton.mpr e.symm))) T cov).2.1)
    cert C ck hit D dk ne xd
  have dr' := (mem_sdiff.mp dr).1
  have inc : K ⊆ R.erase D := fun l hl => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp dk).2 (e ▸ hl),kr hl⟩
  have sub : D \ U (R.erase D) ⊆ D \ U K :=
    sdiff_subset_sdiff Subset.rfl (biUnion_subset_biUnion_of_subset_left _ inc)
  have eq : D \ U (R.erase D) = D \ U K :=
    eq_of_subset_of_card_le sub ((size D dk xd).le.trans (priv R hr D dr'))
  apply extend X gc R ls r5 (small R hr).1 C (mem_sdiff.mp cr).1 D dr' ne _ y _ T cov
  · rw [eq]
    exact step
  rw [eq]
  exact yd

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
