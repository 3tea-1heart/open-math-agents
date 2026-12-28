import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
This reduction uses hypothesis H4 of the reduction in #388884.

# Exterior lines and the existence of a seven

The chamber estimate in H1 bounds the number of exterior fives
and sixes, including sharp valency information at the endpoints.
H2 uses carrier incidences in covers of the twelve core points
to force a seven. H3 excludes a unique seven. H4 is the remaining case
with at least two sevens.
The degree-seven statement was adapted by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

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
 3≤T.card∧T.card≤4)∧
 ∀x∈M R,∀S:Finset P,S.card=7→
 (∀l∈S,ln X l)→S.biUnion id=X.erase x→R⊆S)→
 let Z:=X \ G.biUnion M
 Z.card=12→
 (∀l,ln X l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card-5)≤l.card)→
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
 let v:=(X.filter fun p=>d p<4∨5<d p).card
 h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→e≤4→
 (let f:=(E 5).card
 let U:=(E 6).biUnion id
 let b:=((E 6).filter fun t=>¬∃a∈G.biUnion id,a.card=7∧Disjoint a t).card
 100≤40*e+16*b+19*f∧
 (e=2→2≤f)∧
 (e=4→(f≤1∨5≤ h)→U.card≤23)∧
 (e=4→1≤f))→4 ≤ m →
 m≤13∧(1≤ h→m≤12)∧(2≤ h→m≤9)∧(3≤ h→m≤7)∧(4≤ h→m≤6)∧
 (h=1→m=12→(X.filter fun p=>d p<5∨6<d p).card=0)∧
 (h=2→m=9→v=0)∧
 (h=3→m=7→v≤2)∧
 (h=4→m=6→v≤1)∧
 (h=1→m=12→L.Nonempty→e=0∧L.card≤2∧∃ R ∈ G,L ⊆ R∧(∑ l ∈ R,l.card)=31)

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
 3≤T.card∧T.card≤4)∧
 ∀x∈M R,∀S:Finset P,S.card=7→
 (∀l∈S,ln X l)→S.biUnion id=X.erase x→R⊆S)→
 let Z:=X \ G.biUnion M
 Z.card=12→
 (∀l,ln X l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card-5)≤l.card)→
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
 let v:=(X.filter fun p=>d p<4∨5<d p).card
 h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→e≤4→
 (let f:=(E 5).card
 let U:=(E 6).biUnion id
 let b:=((E 6).filter fun t=>¬∃a∈G.biUnion id,a.card=7∧Disjoint a t).card
 100≤40*e+16*b+19*f∧
 (e=2→2≤f)∧
 (e=4→(f≤1∨5≤ h)→U.card≤23)∧
 (e=4→1≤f))→4 ≤ m →
 ( m≤13∧(1≤ h→m≤12)∧(2≤ h→m≤9)∧(3≤ h→m≤7)∧(4≤ h→m≤6)∧
 (h=1→m=12→(X.filter fun p=>d p<5∨6<d p).card=0)∧
 (h=2→m=9→v=0)∧
 (h=3→m=7→v≤2)∧
 (h=4→m=6→v≤1)∧
 (h=1→m=12→L.Nonempty→e=0∧L.card≤2∧∃ R ∈ G,L ⊆ R∧(∑ l ∈ R,l.card)=31))→L.Nonempty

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
 3≤T.card∧T.card≤4)∧
 ∀x∈M R,∀S:Finset P,S.card=7→
 (∀l∈S,ln X l)→S.biUnion id=X.erase x→R⊆S)→
 let Z:=X \ G.biUnion M
 Z.card=12→
 (∀l,ln X l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card-5)≤l.card)→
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
 let v:=(X.filter fun p=>d p<4∨5<d p).card
 h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→e≤4→
 (let f:=(E 5).card
 let U:=(E 6).biUnion id
 let b:=((E 6).filter fun t=>¬∃a∈G.biUnion id,a.card=7∧Disjoint a t).card
 100≤40*e+16*b+19*f∧
 (e=2→2≤f)∧
 (e=4→(f≤1∨5≤ h)→U.card≤23)∧
 (e=4→1≤f))→4 ≤ m→
 ( m≤13∧(1≤ h→m≤12)∧(2≤ h→m≤9)∧(3≤ h→m≤7)∧(4≤ h→m≤6)∧
 (h=1→m=12→(X.filter fun p=>d p<5∨6<d p).card=0)∧
 (h=2→m=9→v=0)∧
 (h=3→m=7→v≤2)∧
 (h=4→m=6→v≤1)∧
 (h=1→m=12→L.Nonempty→e=0∧L.card≤2∧∃ R∈ G,L⊆ R∧(∑ l∈ R,l.card)=31))→L.card=1→False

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
 3≤T.card∧T.card≤4)∧
 ∀x∈M R,∀S:Finset P,S.card=7→
 (∀l∈S,ln X l)→S.biUnion id=X.erase x→R⊆S)→
 let Z:=X \ G.biUnion M
 Z.card=12→
 (∀l,ln X l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card-5)≤l.card)→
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
 let v:=(X.filter fun p=>d p<4∨5<d p).card
 h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→e≤4→
 (let f:=(E 5).card
 let U:=(E 6).biUnion id
 let b:=((E 6).filter fun t=>¬∃a∈G.biUnion id,a.card=7∧Disjoint a t).card
 100≤40*e+16*b+19*f∧
 (e=2→2≤f)∧
 (e=4→(f≤1∨5≤ h)→U.card≤23)∧
 (e=4→1≤f))→4 ≤ m→
 ( m≤13∧(1≤ h→m≤12)∧(2≤ h→m≤9)∧(3≤ h→m≤7)∧(4≤ h→m≤6)∧
 (h=1→m=12→(X.filter fun p=>d p<5∨6<d p).card=0)∧
 (h=2→m=9→v=0)∧
 (h=3→m=7→v≤2)∧
 (h=4→m=6→v≤1)∧
 (h=1→m=12→L.Nonempty→e=0∧L.card≤2∧∃ R∈ G,L⊆ R∧(∑ l∈ R,l.card)=31))→2≤L.card→False

theorem main : H1→H2→H3→H4→OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
 intro profile seven boundOne close
 unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4
 intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
   S n E e m h d budget geometry ne known many
 have bound : h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5) :=
   ⟨budget.2.2.1,budget.2.2.2.1,budget.2.2.2.2.1⟩
 have info := profile X gc cap flat low G g fam priv sep small zs lim pair total per all few bound geometry ne known many
 have nz : 0 < L.card := card_pos.mpr (seven X gc cap flat low G g fam priv sep small zs lim pair total per all few bound geometry ne known many info)
 have no : L.card ≠ 1 := boundOne X gc cap flat low G g fam priv sep small zs lim pair total per all few bound geometry ne known many info
 have two : 2 ≤ L.card := by omega
 exact close X gc cap flat low G g fam priv sep small zs lim pair total per all few bound geometry ne known many info two
end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
