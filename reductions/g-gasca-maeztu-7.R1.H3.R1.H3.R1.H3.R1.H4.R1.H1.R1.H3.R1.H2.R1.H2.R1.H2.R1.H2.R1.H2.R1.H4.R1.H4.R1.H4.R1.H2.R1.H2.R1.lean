import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Exterior five counts for at most two exterior sixes
Original statement by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Base bounds for exterior fives with at most two exterior sixes. -/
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
 let m:=e+(E 5).card
 let h:=(∑ R∈G,∑ l∈R,l.card)-120+e
 let d:=fun p=>((G.biUnion id∪E 6∪E 5).filter fun l=>p∈l).card
 2≤L.card∧
 e≤5∧h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)∧(4≤ h→m≤7)∧(3≤ h→m≤11)∧
 (2≤ h→m≤15)∧(h=2→m=15→∀p∈X,d p=5∨d p=6)∧
 ((h=4∧m=7)∨(h=3∧10≤ m)→(X.filter fun p=>d p<4∨5<d p).card≤1)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→
 let f:=(E 5).card
 (e=0→8≤ f)∧(e=1→6≤ f)∧(e=2→4≤ f)

/-- Charge the missed lines and bound four carrier sevens. -/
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
 let E:=fun k=>S k \ G.biUnion id
 let e:=(E 6).card
 let m:=e+(E 5).card
 let h:=(∑ R∈G,∑ l∈R,l.card)-120+e
 let d:=fun p=>((G.biUnion id∪E 6∪E 5).filter fun l=>p∈l).card
 2≤L.card∧
 e≤5∧h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)∧(4≤ h→m≤7)∧(3≤ h→m≤11)∧
 (2≤ h→m≤15)∧(h=2→m=15→∀p∈X,d p=5∨d p=6)∧
 ((h=4∧m=7)∨(h=3∧10≤ m)→(X.filter fun p=>d p<4∨5<d p).card≤1)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→
 let f:=(E 5).card
 let D:=(E 6).filter fun t=>¬∃a∈G.biUnion id,a.card=7∧Disjoint a t
 let q:=∑t∈D,(t∩Z).card
 (e≤1∨e≤2∧2*e+f≤8)→
 31+q≤8*e+D.card+4*f∧55+q≤8*e+D.card+4*f+6*L.card∧
 56+q+2*h≤10*e+D.card+4*f+7*L.card∧
 (2*e+f=8→q≤1+D.card∧4≤ L.card∧(L.card=4→e=2∧D.card=2∧q=0∧h≤4))

/-- Exclude eight exterior fives without exterior sixes. -/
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
 let m:=e+(E 5).card
 let h:=(∑ R∈G,∑ l∈R,l.card)-120+e
 let d:=fun p=>((G.biUnion id∪E 6∪E 5).filter fun l=>p∈l).card
 2≤L.card∧
 e≤5∧h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)∧(4≤ h→m≤7)∧(3≤ h→m≤11)∧
 (2≤ h→m≤15)∧(h=2→m=15→∀p∈X,d p=5∨d p=6)∧
 ((h=4∧m=7)∨(h=3∧10≤ m)→(X.filter fun p=>d p<4∨5<d p).card≤1)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→
 let f:=(E 5).card
 e=0→f=8→False

/-- Exclude six exterior fives with one exterior six. -/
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
 let m:=e+(E 5).card
 let h:=(∑ R∈G,∑ l∈R,l.card)-120+e
 let d:=fun p=>((G.biUnion id∪E 6∪E 5).filter fun l=>p∈l).card
 2≤L.card∧
 e≤5∧h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)∧(4≤ h→m≤7)∧(3≤ h→m≤11)∧
 (2≤ h→m≤15)∧(h=2→m=15→∀p∈X,d p=5∨d p=6)∧
 ((h=4∧m=7)∨(h=3∧10≤ m)→(X.filter fun p=>d p<4∨5<d p).card≤1)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→
 let f:=(E 5).card
 e=1→f=6→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro low_sharp low_corner low_eight low_one_six X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S E e m h d budget geometry f D q
  obtain ⟨first,second,third⟩ :=
    low_sharp X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry
  have a : e = 0 → f = 8 → False :=
    low_eight X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry
  have b : e = 1 → f = 6 → False :=
    low_one_six X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry
  change e = 0 → 8 ≤ f at first
  change e = 1 → 6 ≤ f at second
  refine ⟨?_,?_,third,?_,?_⟩
  · intro eq
    have lo := first eq
    have bad : f ≠ 8 := a eq
    change 9 ≤ f
    omega
  · intro eq
    have lo := second eq
    have bad : f ≠ 6 := b eq
    change 7 ≤ f
    omega
  · intro may
    have apply : e ≤ 1 ∨ e ≤ 2 ∧ 2*e+f ≤ 8 := by omega
    obtain ⟨a1,a2,a3,_⟩ :=
      low_corner X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry apply
    exact ⟨a1,a2,a3⟩
  · intro ee ff
    have apply : e ≤ 1 ∨ e ≤ 2 ∧ 2*e+f ≤ 8 := by omega
    have tight : 2*e+f = 8 := by omega
    obtain ⟨a1,a2,a3⟩ := (low_corner X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry apply).2.2.2 tight
    exact ⟨a1,a2,fun h4 => (a3 h4).2⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
