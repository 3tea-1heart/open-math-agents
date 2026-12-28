import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# A paired support at a common node

A second pair forces two disjoint diagonals. In its absence, the
carrier through the target is an unused six, and the other covers
off the pair induce perfect matchings. H1 and H2 isolate the local
arguments. H3 and H4 ask to exclude the resulting configurations.
The degree-seven statement was adapted by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
  let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  (∀ l, line l → l.card ≤ 7) →
  (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
  (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
  let cover := fun x (S : Finset (Finset (ℝ × ℝ))) =>
    S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  ∀ x, ∀ S, cover x S → ∀ R : Finset (Finset (ℝ × ℝ)), (∀ l ∈ R, line l) →
    R.card = 5 → (R.biUnion id).card = 30 → x ∈ R.biUnion id →
  (S ∩ R).card ≤ 2 ∧
  ((S ∩ R).card = 2 → ((S ∩ R).biUnion id).card = 14 →
   (∀ y ∈ R.biUnion id, ∀ T, cover y T → S ∩ R ⊆ T → x = y) →
   (∀ l ∈ R \ S, ∀ t ∈ S \ R, ∃ y ∈ (l ∩ t) \ (S ∩ R).biUnion id,
     (R.filter fun m => y ∈ m) = {l} ∧ (S.filter fun m => y ∈ m) = {t}) →
  let K := S ∩ R
  let D := K.biUnion id
  (∀ v ∈ R, x ∈ v → v.card = 6 ∧ Disjoint v D ∧ ∀ y ∈ R.biUnion id, ∀ T, cover y T → v ∉ T) ∧
  (∀ v ∈ R \ S, v.card = 5 + (if x ∈ v then 1 else 0) + (v ∩ D).card) ∧
  (∀ y ∈ R.biUnion id, y ∉ D → x ≠ y → ∀ T, cover y T →
    Disjoint T K ∧ (∀ m ∈ T, ∀ k ∈ K, (k ∩ m).card = 1) ∧
    ∀ v ∈ T ∩ R, v.card = 7 ∧ (v ∩ D).card = 2))

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
  let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  (∀ l, line l → l.card ≤ 7) →
  let cover := fun x (S : Finset (Finset (ℝ × ℝ))) =>
    S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  ∀ x ∈ X, ∀ S, cover x S →
  let full := fun R : Finset (Finset (ℝ × ℝ)) =>
    (∀ l ∈ R, line l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30 ∧ IsGC 2 (X \ R.biUnion id)
  ∀ R Q, full R → full Q → Disjoint R Q → Disjoint (X \ R.biUnion id) (X \ Q.biUnion id) →
    (S ∩ R).card = 2 → (S ∩ Q).card = 2 → (∀ r ∈ S ∩ R, (r ∩ Q.biUnion id).card = 5) →
  let D := (S ∩ R).biUnion id ∩ (S ∩ Q).biUnion id
  let n := fun v => (v \ (S.erase v).biUnion id).card
  ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ S \ (R ∪ Q) = {u,v,w} ∧
    n u = 3 ∧ n v = 4 ∧ n w = 4 ∧ (v ∩ D).card = 2 ∧ (w ∩ D).card = 2 ∧
    v.card = 6 ∧ w.card = 6 ∧ Disjoint v w

def H3 : Prop :=
  ∀ X : Finset (ℝ×ℝ), IsGC 7 X→
  let line :=fun l : Finset (ℝ×ℝ) => ∃ u : ℝ×ℝ×ℝ,
  (u.1≠0∨u.2.1≠0)∧l=X.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
  (∀ l, line l→l.card≤7)→
  (∀ a b c, line a→line b→line c→a.card=7→b.card=7→c.card=7→
  Disjoint a b→Disjoint a c→¬ Disjoint b c)→
  (∀ D : Finset (Finset (ℝ×ℝ)), (∀ l ∈ D, line l)→D.card≤4→(D.biUnion id).card≤25)→
  let cover :=fun x (S : Finset (Finset (ℝ×ℝ))) =>
  S.card=7∧(∀ l ∈ S, line l)∧S.biUnion id=X.erase x
  let M :=fun R : Finset (Finset (ℝ×ℝ)) => X \ R.biUnion id
  ∀ G : Finset (Finset (Finset (ℝ×ℝ))), G.card=3→
  (∀ R, R ∈ G↔(∀ l ∈ R, line l)∧R.card=5∧(R.biUnion id).card=30)→
  (∀ R ∈ G, ∀ Q ∈ G, R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀ R ∈ G, ∀ l ∈ R, 5≤(l \ (R.erase l).biUnion id).card)→
  (∀ R ∈ G, IsGC 2 (M R)∧∀ l, line l→(l∩M R).card≤3)→
  let Z :=X \ G.biUnion M
  Z.card=18→
  (∀ l, line l→(l∩Z).card+(G.filter fun R => l ∉ R).card*(l.card - 5)≤l.card)→
  (∀ R ∈ G, ∀ Q ∈ G, R≠Q→
  (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card - 1))+
  (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card - 1))+
  ((R×ˢ Q).filter fun p => Disjoint p.1 p.2).card=1)→
  (∑ R ∈ G, ∑ l ∈ R, l.card)≤93→
  (∀ R ∈ G, (∑ l ∈ R, l.card)≤32)→
  (∀ x ∈ Z, ∀ S, cover x S→∀ R ∈ G, ∀ l ∈ S∩R,
  6≤l.card∧(l∩Z).card+l.card=10∧∀ Q ∈ G, Q≠R→(l∩Q.biUnion id).card=5)→
  ∀ x ∈ Z, ∀ S, cover x S→∀ R ∈ G, (S∩R).card=2→
  ((S∩R).biUnion id).card=14→
  (∀ y ∈ R.biUnion id, ∀ T, cover y T→S∩R ⊆ T→x=y)→
  (∀ Q ∈ G, Q≠R→(S∩Q).card≤1)→
  ( let K :=S∩R
  let D :=K.biUnion id
  (∀ v ∈ R, x ∈ v→v.card=6∧Disjoint v D∧∀ y ∈ R.biUnion id, ∀ T, cover y T→v ∉ T)∧
  (∀ v ∈ R \ S, v.card=5+(if x ∈ v then 1 else 0)+(v∩D).card)∧
  (∀ y ∈ R.biUnion id, y ∉ D→x≠y→∀ T, cover y T→
  Disjoint T K∧(∀ m ∈ T, ∀ k ∈ K, (k∩m).card=1)∧
  ∀ v ∈ T∩R, v.card=7∧(v∩D).card=2))→False

def H4 : Prop :=
  ∀ X : Finset (ℝ×ℝ), IsGC 7 X→
  let line :=fun l : Finset (ℝ×ℝ) => ∃ u : ℝ×ℝ×ℝ,
  (u.1≠0∨u.2.1≠0)∧l=X.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
  (∀ l, line l→l.card≤7)→
  (∀ a b c, line a→line b→line c→a.card=7→b.card=7→c.card=7→
  Disjoint a b→Disjoint a c→¬ Disjoint b c)→
  (∀ D : Finset (Finset (ℝ×ℝ)), (∀ l ∈ D, line l)→D.card≤4→(D.biUnion id).card≤25)→
  let cover :=fun x (S : Finset (Finset (ℝ×ℝ))) =>
  S.card=7∧(∀ l ∈ S, line l)∧S.biUnion id=X.erase x
  let M :=fun R : Finset (Finset (ℝ×ℝ)) => X \ R.biUnion id
  ∀ G : Finset (Finset (Finset (ℝ×ℝ))), G.card=3→
  (∀ R, R ∈ G↔(∀ l ∈ R, line l)∧R.card=5∧(R.biUnion id).card=30)→
  (∀ R ∈ G, ∀ Q ∈ G, R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀ R ∈ G, ∀ l ∈ R, 5≤(l \ (R.erase l).biUnion id).card)→
  (∀ R ∈ G, IsGC 2 (M R)∧∀ l, line l→(l∩M R).card≤3)→
  let Z :=X \ G.biUnion M
  Z.card=18→
  (∀ l, line l→(l∩Z).card+(G.filter fun R => l ∉ R).card*(l.card - 5)≤l.card)→
  (∀ R ∈ G, ∀ Q ∈ G, R≠Q→
  (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card - 1))+
  (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card - 1))+
  ((R×ˢ Q).filter fun p => Disjoint p.1 p.2).card=1)→
  (∑ R ∈ G, ∑ l ∈ R, l.card)≤93→
  (∀ R ∈ G, (∑ l ∈ R, l.card)≤32)→
  (∀ x ∈ Z, ∀ S, cover x S→∀ R ∈ G, ∀ l ∈ S∩R,
  6≤l.card∧(l∩Z).card+l.card=10∧∀ Q ∈ G, Q≠R→(l∩Q.biUnion id).card=5)→
  ∀ x ∈ Z, ∀ S, cover x S→∀ R ∈ G, (S∩R).card=2→
  ∀ Q ∈ G, Q≠R→(S∩Q).card=2→
  ( let D :=(S∩R).biUnion id∩(S∩Q).biUnion id
  let n :=fun v => (v \ (S.erase v).biUnion id).card
  ∃ u v w, u≠v∧u≠w∧v≠w∧S \ (R∪Q)={u,v,w}∧
  n u=3∧n v=4∧n w=4∧(v∩D).card=2∧(w∩D).card=2∧
  v.card=6∧w.card=6∧Disjoint v w)→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro one two single double X gc line cap flat four M G ng all sep priv comp Z nz core cross budget per cover reuse witness
  obtain ⟨x,xz,S,c,R,hr,k,full,uniq,rect⟩ := witness
  obtain ⟨lr,nr,szr⟩ := (all R).mp hr
  have shared (A) (ha : A ∈ G) : x ∈ A.biUnion id := by
    by_contra no
    exact (mem_sdiff.mp xz).2 (mem_biUnion.mpr ⟨A,ha,mem_sdiff.mpr ⟨(mem_sdiff.mp xz).1,no⟩⟩)
  by_cases h : ∀ Q ∈ G, Q ≠ R → (S ∩ Q).card ≤ 1
  · apply single X gc cap flat four G ng all sep priv comp nz core cross budget per reuse x xz S c R hr k full uniq h
    exact (one X gc cap flat four x S c R lr nr szr (shared R hr)).2 k full uniq rect
  push Not at h
  obtain ⟨Q,hq,ne,hi⟩ := h
  obtain ⟨lq,nq,szq⟩ := (all Q).mp hq
  have bound := (one X gc cap flat four x S c Q lq nq szq (shared Q hq)).1
  have m : (S ∩ Q).card = 2 := by omega
  apply double X gc cap flat four G ng all sep priv comp nz core cross budget per reuse x xz S c R hr k Q hq ne m
  obtain ⟨d,e⟩ := sep R hr Q hq ne.symm
  exact two X gc cap x (mem_sdiff.mp xz).1 S c R Q ⟨lr,nr,szr,(comp R hr).1⟩
    ⟨lq,nq,szq,(comp Q hq).1⟩ d e k m (fun r rr => (reuse x xz S c R hr r rr).2.2 Q hq ne)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
