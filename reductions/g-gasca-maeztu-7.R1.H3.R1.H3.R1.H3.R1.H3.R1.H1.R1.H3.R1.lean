import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# Exterior lines in the single-pair configuration

For each row of a maximal five-line family, bound usage of each exterior
line among private nodes of the row. A cubic through the six complementary
nodes, with extra derivative conditions at exterior incidences, forces
the first bound. At equality every complementary separator pair
for a point on the exterior line must cover all private nonusers off it.
H2 asks for exclusion subject to these constraints on all three families.
The degree-seven statement was adapted by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ×ℝ), IsGC 7 X→
  let line :=fun l : Finset (ℝ×ℝ) => ∃ u : ℝ×ℝ×ℝ,
  (u.1≠0∨u.2.1≠0)∧l=X.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
  let cover :=fun x (S : Finset (Finset (ℝ×ℝ))) =>
  S.card=7∧(∀ l ∈ S, line l)∧S.biUnion id=X.erase x
  ∀ R : Finset (Finset (ℝ×ℝ)), (∀ l∈R,line l)→R.card=5→IsGC 2 (X \ R.biUnion id)→
  ∀ r∈R,
  ∀ l,line l→l∉R→2≤l.card→
  let A := r \ (R.erase r).biUnion id
  let B := A.filter fun y=>∀ T,cover y T→l∉T
  let t := (l∩(X \ R.biUnion id)).card+B.card
  4≤t∧
  (t=4→∀ p∈l∩(X \ R.biUnion id),∀ a b,line a→line b→((X \ R.biUnion id)).erase p⊆a∪b→B⊆l∪a∪b)

def H2 : Prop :=
  ∀ X : Finset (ℝ×ℝ),IsGC 7 X→
  let line :=fun l : Finset (ℝ×ℝ)=> ∃ u : ℝ×ℝ×ℝ,
  (u.1≠0∨u.2.1≠0)∧l=X.filter fun p=> u.1*p.1+u.2.1*p.2+u.2.2=0
  (∀ l,line l→l.card≤7)→
  (∀ a b c,line a→line b→line c→a.card=7→b.card=7→c.card=7→
  Disjoint a b→Disjoint a c→¬ Disjoint b c)→
  (∀ D : Finset (Finset (ℝ×ℝ)),(∀ l∈D,line l)→D.card≤4→(D.biUnion id).card≤25)→
  let cover :=fun x (S : Finset (Finset (ℝ×ℝ)))=>
  S.card=7∧(∀ l∈S,line l)∧S.biUnion id=X.erase x
  let M :=fun R : Finset (Finset (ℝ×ℝ))=> X \ R.biUnion id
  ∀ G : Finset (Finset (Finset (ℝ×ℝ))),G.card=3→
  (∀ R,R∈G↔(∀ l∈R,line l)∧R.card=5∧(R.biUnion id).card=30)→
  (∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀ R∈G,∀ l∈R,5≤(l \ (R.erase l).biUnion id).card)→
  (∀ R∈G,IsGC 2 (M R)∧∀ l,line l→(l∩M R).card≤3)→
  let Z :=X \ G.biUnion M
  Z.card=18→
  (∀ l,line l→(l∩Z).card+(G.filter fun R=> l∉R).card*(l.card - 5)≤l.card)→
  (∀ R∈G,∀ Q∈G,R≠Q→
  (∑ x∈Q.biUnion id,((R.filter fun l=> x∈l).card - 1))+
  (∑ x∈R.biUnion id,((Q.filter fun l=> x∈l).card - 1))+
  ((R×ˢ Q).filter fun p=> Disjoint p.1 p.2).card=1)→
  (∑ R∈G,∑ l∈R,l.card)≤93→
  (∀ R∈G,(∑ l∈R,l.card)≤32)→
  (∀ x∈Z,∀ S,cover x S→∀ R∈G,∀ l∈S∩R,
  6≤l.card∧(l∩Z).card+l.card=10∧∀ Q∈G,Q≠R→(l∩Q.biUnion id).card=5)→
  ∀ x∈Z,∀ S,cover x S→∀ R∈G,(S∩R).card=2→
  ((S∩R).biUnion id).card=14→
  (∀ y∈R.biUnion id,∀ T,cover y T→S∩R ⊆ T→x=y)→
  (∀ Q∈G,Q≠R→(S∩Q).card≤1)→
  ( let K :=S∩R
  let D :=K.biUnion id
  (∀ v∈R,x∈v→v.card=6∧Disjoint v D∧∀ y∈R.biUnion id,∀ T,cover y T→v∉T)∧
  (∀ v∈R \ S,v.card=5+(if x∈v then 1 else 0)+(v∩D).card)∧
  (∀ y∈R.biUnion id,y∉D→x≠y→∀ T,cover y T→
  Disjoint T K∧(∀ m∈T,∀ k∈K,(k∩m).card=1)∧
  ∀ v∈T∩R,v.card=7∧(v∩D).card=2))→
  (∀ Q∈G,∀ r∈Q,∀ l,line l→l∉Q→2≤l.card→
  let A := r \ (Q.erase r).biUnion id
  let B := A.filter fun y=>∀ T,cover y T→l∉T
  let t := (l∩M Q).card+B.card
  4≤t∧
  (t=4→∀ p∈l∩M Q,∀ a b,line a→line b→(M Q).erase p⊆a∪b→B⊆l∪a∪b))→False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro bound close X gc line cap flat low cover M G g fam sep priv small Z zs lim pair total per used x xZ S c R hr two full uniq others cond
  apply close X gc cap flat low G g fam sep priv small zs lim pair total per used x xZ S c R hr two full uniq others cond
  intro Q q r qr
  obtain ⟨lines,five,_⟩ := (fam Q).mp q
  exact bound X gc Q lines five (small Q q).1 r qr

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
