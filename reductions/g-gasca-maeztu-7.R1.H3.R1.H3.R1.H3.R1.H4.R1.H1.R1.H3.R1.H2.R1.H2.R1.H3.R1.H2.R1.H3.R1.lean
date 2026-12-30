import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Five exterior sixes covering 27 nodes

Separate at most six core incidences from seven or more. At seven
incidences we use the bound on missed exterior lines in the parent.
At higher counts the total number of missed pairs is already at most two.
Original degree-seven problem by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Exclude at most six core incidences. -/
def H1 : Prop :=
  let P:=Finset (ℝ×ℝ)
  ∀X: P,IsGC 7 X→
  let ln:=fun Y l: P=>∃u: ℝ×ℝ×ℝ,
    (u.1≠0∨u.2.1≠0)∧l=Y.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
  (∀l,ln X l→l.card≤7)→
  (∀a b c,ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7→
    Disjoint a b→Disjoint a c→¬ Disjoint b c)→
  (∀D:Finset P,(∀l∈D,ln X l)→D.card≤4→(D.biUnion id).card≤25)→
  let M:=fun R:Finset P=>X \ R.biUnion id
  ∀G:Finset (Finset P),G.card=4→
  (∀R,R∈G↔(∀l∈R,ln X l)∧R.card=5∧(R.biUnion id).card=30)→
  (∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)→
  (∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀R∈G,IsGC 2 (M R)∧(∀l,ln X l→(l∩M R).card≤3)∧
    (let T:=(M R).powerset.filter fun l=>ln (M R) l∧l.card=3
     3≤ T.card∧T.card≤4)∧
    ∀x∈M R,∀S:Finset P,S.card=7→
      (∀l∈S,ln X l)→S.biUnion id=X.erase x→R⊆S)→
  let Z:=X \ G.biUnion M
  Z.card=12→
  (∀l,ln X l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card-5)≤ l.card)→
  (∀R∈G,∀Q∈G,R≠Q→
    (∑x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1))+
    (∑x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1))+
    ((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
    (∑R∈G,∑l∈R,l.card)≤123→
  (∀R∈G,(∑l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l=>l.card=7
  (∀l,ln X l→l.card=7→l∈L)→
  L.card≤5→
  let S:=fun k=>(X.powerset.filter (ln X)).filter fun l=>l.card=k
  let n:=fun k=>(S k).card
  let E:=fun k=>S k \ G.biUnion id
  let e:=(E 6).card
  (2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
   (E 5).card=0∧(∑R∈G,∑l∈R,l.card)≤120)→
  ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→e=5→
  let u:=((E 6).biUnion id).card
  let q:=∑t∈E 6,(t∩Z).card
  u=27 → q ≤ 6 → False

/-- Exclude seven or more core incidences. -/
def H2 : Prop :=
  let P:=Finset (ℝ×ℝ)
  ∀X: P,IsGC 7 X→
  let ln:=fun Y l: P=>∃u: ℝ×ℝ×ℝ,
    (u.1≠0∨u.2.1≠0)∧l=Y.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
  (∀l,ln X l→l.card≤7)→
  (∀a b c,ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7→
    Disjoint a b→Disjoint a c→¬ Disjoint b c)→
  (∀D:Finset P,(∀l∈D,ln X l)→D.card≤4→(D.biUnion id).card≤25)→
  let M:=fun R:Finset P=>X \ R.biUnion id
  ∀G:Finset (Finset P),G.card=4→
  (∀R,R∈G↔(∀l∈R,ln X l)∧R.card=5∧(R.biUnion id).card=30)→
  (∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)→
  (∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀R∈G,IsGC 2 (M R)∧(∀l,ln X l→(l∩M R).card≤3)∧
    (let T:=(M R).powerset.filter fun l=>ln (M R) l∧l.card=3
     3≤ T.card∧T.card≤4)∧
    ∀x∈M R,∀S:Finset P,S.card=7→
      (∀l∈S,ln X l)→S.biUnion id=X.erase x→R⊆S)→
  let Z:=X \ G.biUnion M
  Z.card=12→
  (∀l,ln X l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card-5)≤ l.card)→
  (∀R∈G,∀Q∈G,R≠Q→
    (∑x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1))+
    (∑x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1))+
    ((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
    (∑R∈G,∑l∈R,l.card)≤123→
  (∀R∈G,(∑l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l=>l.card=7
  (∀l,ln X l→l.card=7→l∈L)→
  L.card≤5→
  let S:=fun k=>(X.powerset.filter (ln X)).filter fun l=>l.card=k
  let n:=fun k=>(S k).card
  let E:=fun k=>S k \ G.biUnion id
  let e:=(E 6).card
  (2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
   (E 5).card=0∧(∑R∈G,∑l∈R,l.card)≤120)→
  ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→e=5→
  let u:=((E 6).biUnion id).card
  let q:=∑t∈E 6,(t∩Z).card
  u=27 → 7≤q →
  (q=7 → 3≤ L.card∧(∃a∈L,∃t∈E 6,Disjoint a t)∧
  ∀a∈L,((E 6).filter fun t=> Disjoint a t).card≤2) → False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro lower higher X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few S n E e base geometry ne u q _many full _profile marked
  by_cases smallQ : q ≤ 6
  · exact lower X gc cap flat low G g fam priv sep small zs lim pair total per all few base geometry ne full smallQ
  exact higher X gc cap flat low G g fam priv sep small zs lim pair total per all few base geometry ne full (show 7 ≤ q by omega) marked

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
