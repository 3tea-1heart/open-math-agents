import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
# Three disjoint pairs of carrier sevens and exterior sixes

A mark on a seven-node carrier records an exterior six disjoint from it
at the nodes. The first two steps force a distribution of two marks
and one mark. The third step separates the marked exterior lines.
The final step excludes three distinct marked exterior lines.

Original statement by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Exclude three marks on a single carrier. -/
def H1 : Prop :=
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
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) → e=4→(E 5).card=0→((E 6).biUnion id).card≤21→
 let k:=((L×ˢ E 6).filter fun p=>Disjoint p.1 p.2).card
 20≤((E 6).biUnion id).card→k=3→
  let f:=fun a:Finset (ℝ×ℝ)=>((E 6).filter (Disjoint a)).card
(∀a∈L,f a≤2)

/-- Force two marked carriers and at least two core incidences. -/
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
 let S:=fun k=>(X.powerset.filter (ln X)).filter fun l=>l.card=k
 let n:=fun k=>(S k).card
 let E:=fun k=>S k \ G.biUnion id
 let e:=(E 6).card
 let m:=e+(E 5).card
 let h:=(∑ R∈G,∑ l∈R,l.card)-120+e
 let d:=fun p=>((G.biUnion id∪E 6∪E 5).filter fun l=>p∈l).card
 2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
 e≤5∧h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)∧(4≤ h→m≤7)∧(3≤ h→m≤11)∧
 (2≤ h→m≤15)∧(h=2→m=15→∀p∈X,d p=5∨d p=6)∧
 ((h=4∧m=7)∨(h=3∧10≤ m)→(X.filter fun p=>d p<4∨5<d p).card≤1)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) → e=4→(E 5).card=0→((E 6).biUnion id).card≤21→
 let k:=((L×ˢ E 6).filter fun p=>Disjoint p.1 p.2).card
 20≤((E 6).biUnion id).card→k=3→
  let f:=fun a:Finset (ℝ×ℝ)=>((E 6).filter (Disjoint a)).card
(∀a∈L,f a≤2)→2≤(∑ t∈E 6,(t∩Z).card)∧(L.filter fun a=>1≤f a).card=2∧(∃a∈L,f a=2)

/-- Separate the marked exterior sixes. -/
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
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) → e=4→(E 5).card=0→((E 6).biUnion id).card≤21→
 let k:=((L×ˢ E 6).filter fun p=>Disjoint p.1 p.2).card
 20≤((E 6).biUnion id).card→k=3→
  let f:=fun a:Finset (ℝ×ℝ)=>((E 6).filter (Disjoint a)).card
((L.filter fun a=>1≤f a).card=2∧(∃a∈L,f a=2))→(∀t∈E 6,(L.filter fun l=>Disjoint t l).card≤1)

/-- Exclude three distinct marked exterior lines. -/
def H4 : Prop :=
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
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) → e=4→(E 5).card=0→((E 6).biUnion id).card≤21→
 let k:=((L×ˢ E 6).filter fun p=>Disjoint p.1 p.2).card
 20≤((E 6).biUnion id).card→k=3→
  let f:=fun a:Finset (ℝ×ℝ)=>((E 6).filter (Disjoint a)).card
2≤(∑ t∈E 6,(t∩Z).card)→((L.filter fun a=>1≤f a).card=2∧(∃a∈L,f a=2))→(∀t∈E 6,(L.filter fun l=>Disjoint t l).card≤1)→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro bound marks distinct exclude X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few S n E e m h d budget geometry ne empty nu k lowU k3
  obtain ⟨q,shape⟩ := marks X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry ne empty nu lowU k3 (bound X gc cap flat low G g fam priv sep small zs lim pair total per all few geometry ne empty nu lowU k3)
  exact exclude X gc cap flat low G g fam priv sep small zs lim pair total per all few geometry ne empty nu lowU k3 q shape (distinct X gc cap flat low G g fam priv sep small zs lim pair total per all few geometry ne empty nu lowU k3 shape)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
