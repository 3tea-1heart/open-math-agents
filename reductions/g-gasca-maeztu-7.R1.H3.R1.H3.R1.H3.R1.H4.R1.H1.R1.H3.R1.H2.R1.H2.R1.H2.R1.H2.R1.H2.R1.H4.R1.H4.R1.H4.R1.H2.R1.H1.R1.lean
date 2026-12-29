import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Incidence bounds and the union of four exterior sixes
Original statement by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Projective bounds, including the restriction on sevens with missed exterior lines. -/
def H1 : Prop :=
 let P:=Finset (ℝ×ℝ)
 ∀X:P,IsGC 7 X→
 let ln:=fun Y l:P=>∃u:ℝ×ℝ×ℝ,
   (u.1≠0∨u.2.1≠0)∧l=Y.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
 let M:=fun R:Finset P=>X \ R.biUnion id
 ∀G:Finset (Finset P),G.card=4→
 (∀R,R∈G↔(∀l∈R,ln X l)∧R.card=5∧(R.biUnion id).card=30)→
 (∀R∈G,∀l∈R,5≤(l \ (R.erase l).biUnion id).card)→
 (∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
 let S:=fun k=>(X.powerset.filter (ln X)).filter fun l=>l.card=k
 let E:=fun k=>S k \ G.biUnion id
 let e:=(E 6).card
 let m:=e+(E 5).card
 let h:=(∑ R∈G,∑ l∈R,l.card)-120+e
 let d:=fun p=>((G.biUnion id∪E 6∪E 5).filter fun l=>p∈l).card
 e≤4→
 m≤13∧(1≤h→m≤12)∧(2≤h→m≤9)∧(3≤h→m≤7)∧(4≤h→m≤6)∧
 ((4≤h∧m=6)∨(5≤h∧m=5)→(X.filter fun p=>d p<4∨5<d p).card≤1)∧
 (1≤h→m=12→∀D∈G,∀a∈D,a.card=7→e=0)∧
 (e=4→(E 5).card=2→(X.filter fun x=>d x<4∨5<d x).card≤1∧
 (∀l∈G.biUnion id,l.card=7→((E 6∪E 5).filter fun t=>Disjoint l t).card≤(l.filter fun x=>d x=3).card))

/-- Charge one extra unit when a core cover uses two lines from a single family. -/
def H2 : Prop :=
 let P:=Finset (ℝ×ℝ)
 ∀X:P,IsGC 7 X→
 let ln:=fun Y l:P=>∃u:ℝ×ℝ×ℝ,
   (u.1≠0∨u.2.1≠0)∧l=Y.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
 (∀l,ln X l→l.card≤7)→
 (∀a b c,ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7→
   Disjoint a b→Disjoint a c→¬Disjoint b c)→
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
   (∑ x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1))+
   (∑ x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1))+
   ((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
   (∑ R∈G,∑ l∈R,l.card)≤123→
 (∀R∈G,(∑ l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l=>l.card=7
 (∀l,ln X l→l.card=7→l∈L)→
 L.card≤5→
 (∀R∈G,(L∩R).card≤2)→
 ∀V:ℝ×ℝ→Finset P,(∀x∈X,(V x).card=7∧(∀l∈V x,ln X l)∧(V x).biUnion id=X.erase x)→
 (∑ x∈Z,(V x∩G.biUnion id).card)+(G.biUnion fun D=>Z.filter fun x=>(V x∩D).card=2).card≤22

/-- Exclude four disjoint sixes with two exterior fives under the two bounds. -/
def H3 : Prop :=
 let P:=Finset (ℝ×ℝ)
 ∀X:P,IsGC 7 X→
 let ln:=fun Y l:P=>∃u:ℝ×ℝ×ℝ,
   (u.1≠0∨u.2.1≠0)∧l=Y.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
 (∀l,ln X l→l.card≤7)→
 (∀a b c,ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7→
   Disjoint a b→Disjoint a c→¬Disjoint b c)→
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
   (∑ x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1))+
   (∑ x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1))+
   ((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
   (∑ R∈G,∑ l∈R,l.card)≤123→
 (∀R∈G,(∑ l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l=>l.card=7
 (∀l,ln X l→l.card=7→l∈L)→
 L.card≤5→
 let S:=fun k=>(X.powerset.filter (ln X)).filter fun l=>l.card=k
 let E:=fun k=>S k \ G.biUnion id
 let e:=(E 6).card
 let d:=fun p=>((G.biUnion id∪E 6∪E 5).filter fun l=>p∈l).card
 e=4→(E 5).card=2→
 ((X.filter fun x=>d x<4∨5<d x).card≤1∧
 (∀l∈G.biUnion id,l.card=7→((E 6∪E 5).filter fun t=>Disjoint l t).card≤(l.filter fun x=>d x=3).card))→
 (∀V:ℝ×ℝ→Finset P,(∀x∈X,(V x).card=7∧(∀l∈V x,ln X l)∧(V x).biUnion id=X.erase x)→
 (∑ x∈Z,(V x∩G.biUnion id).card)+(G.biUnion fun D=>Z.filter fun x=>(V x∩D).card=2).card≤22)→((E 6).biUnion id).card≤23

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro geo weight cover X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few S E e m h d budget geometry ne
  obtain ⟨a,b,c,v,j,k,t,w⟩ := geo X gc G g fam priv sep ne
  refine ⟨a,b,c,v,j,k,t,?_⟩
  intro eq two
  exact cover X gc cap flat low G g fam priv sep small zs lim pair total per all few eq two (w eq two) (weight X gc cap flat low G g fam priv sep small zs lim pair total per all few geometry.2)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
