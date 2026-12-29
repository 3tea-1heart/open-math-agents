import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Four exterior sixes with no exterior fives

For a union of 22 nodes write D for the number of distinct core points,
q for core incidences and k for disjoint pairs of a seven-node carrier
and an exterior six. Call a carrier seven marked if it occurs in a
disjoint pair. There must be at least three distinct marked sevens,
which the geometry rules out for both remaining values of D.
Original statement by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Bound core incidences, disjoint pairs and the number of sevens. -/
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
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) → e = 4 → (E 5).card = 0 → ((E 6).biUnion id).card = 22 →
 let D:=((E 6).biUnion id∩Z).card
 let q:=∑t∈E 6,(t∩Z).card
 let k:=((L×ˢ E 6).filter fun p=>Disjoint p.1 p.2).card
 let u:=fun a:P=>((E 6).filter fun t=>Disjoint a t).card
 4≤ D∧D≤ q∧q+k≤8∧2≤ k∧2≤ L.card∧((∀a∈L,u a≤1)→q≤5)

/-- At least three disjoint pairs occur, all on distinct sevens. -/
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
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) → e = 4 → (E 5).card = 0 → ((E 6).biUnion id).card = 22 →
 let D:=((E 6).biUnion id∩Z).card
 let q:=∑t∈E 6,(t∩Z).card
 let k:=((L×ˢ E 6).filter fun p=>Disjoint p.1 p.2).card
 let u:=fun a:P=>((E 6).filter fun t=>Disjoint a t).card
 let j:=(L.filter fun a=>1≤ u a).card
 4≤ D→D≤ q→q+k≤8→2≤ k→2≤ L.card→((∀a∈L,u a≤1)→q≤5)→3≤ k∧k=j

/-- Exclude the remaining configurations of marked sevens. -/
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
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) → e = 4 → (E 5).card = 0 → ((E 6).biUnion id).card = 22 →
 let D:=((E 6).biUnion id∩Z).card
 let k:=((L×ˢ E 6).filter fun p=>Disjoint p.1 p.2).card
 let u:=fun a:P=>((E 6).filter fun t=>Disjoint a t).card
 let j:=(L.filter fun a=>1≤ u a).card
 (D=4∨D=5∧k=3)→3≤ k→k=j→False

/-- Keep the earlier bounds and reduce the union limit to 21. -/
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
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) → e ≤ 4 →
    (let f:=(E 5).card
   let U:=(E 6).biUnion id
   let b:=((E 6).filter fun t=>¬∃a∈G.biUnion id,a.card=7∧Disjoint a t).card
   100≤40*e+16*b+19*f∧
   (e=2→2≤ f)∧
   (e=4→(f≤1∨5≤ h)→U.card≤23)∧
   (e=4→f=0→U.card≤21)) → 4 ≤ m → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bounds marks exclude rest X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few S n E e m h d budget geometry le known many
  refine rest X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry le ⟨known.1,known.2.1,known.2.2.1,?_⟩ many
  intro ne empty
  have lim22 := known.2.2.2 ne empty
  by_contra! big
  have nu := Nat.le_antisymm lim22 big
  let D := ((E 6).biUnion id ∩ Z).card
  let q := ∑ t ∈ E 6, (t ∩ Z).card
  let k := ((L ×ˢ E 6).filter fun p => Disjoint p.1 p.2).card
  obtain ⟨lo,dq,both,two,lines,cond⟩ := bounds X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry ne empty nu
  obtain ⟨three,equal⟩ := marks X gc cap flat low G g fam priv sep small zs lim pair total per all few geometry ne empty nu lo dq both two lines cond
  change 4 ≤ D at lo
  change D ≤ q at dq
  change q + k ≤ 8 at both
  change 3 ≤ k at three
  exact exclude X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry ne empty nu (by change D = 4 ∨ D = 5 ∧ k = 3; omega) three equal

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
