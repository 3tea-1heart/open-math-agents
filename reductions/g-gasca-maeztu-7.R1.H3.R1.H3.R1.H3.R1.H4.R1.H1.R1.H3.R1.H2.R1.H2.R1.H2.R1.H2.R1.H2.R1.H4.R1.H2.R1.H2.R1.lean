import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
# Four disjoint pairs of seven-node carriers and exterior sixes

A repeated carrier constrains which carriers can occur in a core cover.
The first step gives the constraints and the second excludes a repeat.
Original statement by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Count the marked carriers and restrict covers using one carrier. -/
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
  (∑x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1))+
  (∑x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1))+
  ((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
  (∑R∈G,∑l∈R,l.card)≤123→
(∀R∈G,(∑l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l=>l.card=7
(∀l,ln X l→l.card=7→l∈L)→
L.card≤5→
let S:=fun k=>(X.powerset.filter (ln X)).filter fun l=>l.card=k
let E:=fun k=>S k \ G.biUnion id
let e:=(E 6).card
((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→e=4→(E 5).card=0→((E 6).biUnion id).card≤21→
let k:=((L×ˢ E 6).filter fun p=>Disjoint p.1 p.2).card
20≤((E 6).biUnion id).card→k=4→
 ∀a∈L,2≤((E 6).filter fun t=>Disjoint a t).card→
∀V:ℝ×ℝ→Finset P,(∀x∈X,(V x).card=7∧(∀l∈V x,ln X l)∧(V x).biUnion id=X.erase x)→
let B:=E 6
let C:=G.biUnion id
let H:=∑x∈Z,∑l∈V x∩C.filter (fun l=>l.card≠7),(B.filter fun t=>Disjoint l t).card
2≤(L.filter fun l=>1≤(B.filter fun t=>Disjoint l t).card).card∧
(H≤1∧(¬(B.biUnion id).card≤20→H=0))∧
(Z.filter fun x=>(V x∩C).card≤1)⊆
((Z.filter fun x=>∃t∈B,t∈V x∧∃l∈V x∩C,l.card=7∧Disjoint l t).filter fun x=>(V x∩C).card=1)

/-- Exclude a repeated carrier from the cover constraints. -/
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
  (∑x∈Q.biUnion id,((R.filter fun l=>x∈l).card-1))+
  (∑x∈R.biUnion id,((Q.filter fun l=>x∈l).card-1))+
  ((R×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
  (∑R∈G,∑l∈R,l.card)≤123→
(∀R∈G,(∑l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l=>l.card=7
(∀l,ln X l→l.card=7→l∈L)→
L.card≤5→
let S:=fun k=>(X.powerset.filter (ln X)).filter fun l=>l.card=k
let E:=fun k=>S k \ G.biUnion id
let e:=(E 6).card
((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→e=4→(E 5).card=0→((E 6).biUnion id).card≤21→
let k:=((L×ˢ E 6).filter fun p=>Disjoint p.1 p.2).card
20≤((E 6).biUnion id).card→k=4→
 (∀a∈L,2≤((E 6).filter fun t=>Disjoint a t).card→
∀V:ℝ×ℝ→Finset P,(∀x∈X,(V x).card=7∧(∀l∈V x,ln X l)∧(V x).biUnion id=X.erase x)→
let B:=E 6
let C:=G.biUnion id
let H:=∑x∈Z,∑l∈V x∩C.filter (fun l=>l.card≠7),(B.filter fun t=>Disjoint l t).card
2≤(L.filter fun l=>1≤(B.filter fun t=>Disjoint l t).card).card∧
(H≤1∧(¬(B.biUnion id).card≤20→H=0))∧
(Z.filter fun x=>(V x∩C).card≤1)⊆
((Z.filter fun x=>∃t∈B,t∈V x∧∃l∈V x∩C,l.card=7∧Disjoint l t).filter fun x=>(V x∩C).card=1)) →
 ∀a∈L,((E 6).filter fun t=>Disjoint a t).card≤1

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro first second X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few S n E e m h d budget geometry ne empty nu k lo k4
  exact second X gc cap flat low G g fam priv sep small zs lim pair total per all few geometry ne empty nu lo k4 (first X gc cap flat low G g fam priv sep small zs lim pair total per all few geometry ne empty nu lo k4)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
