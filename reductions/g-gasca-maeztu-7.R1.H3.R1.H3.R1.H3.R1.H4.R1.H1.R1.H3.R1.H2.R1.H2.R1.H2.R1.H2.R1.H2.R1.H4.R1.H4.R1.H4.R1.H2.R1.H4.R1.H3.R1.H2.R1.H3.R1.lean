import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
# Two lower bounds when the four families have no repeated incidences
Original statement by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Exclude ten exterior fives and no exterior six. -/
def H1 : Prop :=
 let P:=Finset (ℝ × ℝ)
 ∀ X : P,IsGC 7 X→
 let ln:=fun Y l : P => ∃ u : ℝ × ℝ × ℝ,
 (u.1≠0 ∨ u.2.1≠0)∧l=Y.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
 (∀ l,ln X l→l.card≤7)→
 (∀ a b c,ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7→
 Disjoint a b→Disjoint a c→¬ Disjoint b c)→
 (∀ D : Finset P,(∀ l∈D,ln X l)→D.card≤4→(D.biUnion id).card≤25)→
 let M:=fun R : Finset P => X \ R.biUnion id
 ∀ G : Finset (Finset P),G.card=4→
 (∀ R,R∈G ↔ (∀ l∈R,ln X l)∧R.card=5∧(R.biUnion id).card=30)→
 (∀ R∈G,∀ l∈R,5≤(l \ (R.erase l).biUnion id).card)→
 (∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
 (∀ R∈G,IsGC 2 (M R)∧(∀ l,ln X l→(l∩M R).card≤3)∧
 (let T:=(M R).powerset.filter fun l => ln (M R) l∧l.card=3
 3≤T.card∧T.card≤4)∧
 ∀ x∈M R,∀ S : Finset P,S.card=7→
 (∀ l∈S,ln X l)→S.biUnion id=X.erase x→R ⊆ S)→
 let Z:=X \ G.biUnion M
 Z.card=12→
 (∀ l,ln X l→(l∩Z).card+(G.filter fun R => l∉R).card * (l.card-5)≤l.card)→
 (∀ R∈G,∀ Q∈G,R≠Q→
 (∑ x∈Q.biUnion id,((R.filter fun l => x∈l).card-1)) +
 (∑ x∈R.biUnion id,((Q.filter fun l => x∈l).card-1)) +
 ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card=1)→
 (∑ R∈G,∑ l∈R,l.card)≤120→
 (∀ R∈G,(∑ l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l => l.card=7
 (∀ l,ln X l→l.card=7→l∈L)→
 L.card≤5→
 let S:=fun k => (X.powerset.filter (ln X)).filter fun l => l.card=k
 let E:=fun k => S k \ G.biUnion id
 let e:=(E 6).card
 ((∀ y∈Z,(L.filter fun t => y∈t).card≤2)∧(∀ R∈G,(L∩R).card≤2))→
 let f := (E 5).card
 e=0→f=10→False

/-- Exclude seven exterior fives and exactly one exterior six. -/
def H2 : Prop :=
 let P:=Finset (ℝ × ℝ)
 ∀ X : P,IsGC 7 X→
 let ln:=fun Y l : P => ∃ u : ℝ × ℝ × ℝ,
 (u.1≠0 ∨ u.2.1≠0)∧l=Y.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
 (∀ l,ln X l→l.card≤7)→
 (∀ a b c,ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7→
 Disjoint a b→Disjoint a c→¬ Disjoint b c)→
 (∀ D : Finset P,(∀ l∈D,ln X l)→D.card≤4→(D.biUnion id).card≤25)→
 let M:=fun R : Finset P => X \ R.biUnion id
 ∀ G : Finset (Finset P),G.card=4→
 (∀ R,R∈G ↔ (∀ l∈R,ln X l)∧R.card=5∧(R.biUnion id).card=30)→
 (∀ R∈G,∀ l∈R,5≤(l \ (R.erase l).biUnion id).card)→
 (∀ R∈G,∀ Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
 (∀ R∈G,IsGC 2 (M R)∧(∀ l,ln X l→(l∩M R).card≤3)∧
 (let T:=(M R).powerset.filter fun l => ln (M R) l∧l.card=3
 3≤T.card∧T.card≤4)∧
 ∀ x∈M R,∀ S : Finset P,S.card=7→
 (∀ l∈S,ln X l)→S.biUnion id=X.erase x→R ⊆ S)→
 let Z:=X \ G.biUnion M
 Z.card=12→
 (∀ l,ln X l→(l∩Z).card+(G.filter fun R => l∉R).card * (l.card-5)≤l.card)→
 (∀ R∈G,∀ Q∈G,R≠Q→
 (∑ x∈Q.biUnion id,((R.filter fun l => x∈l).card-1)) +
 (∑ x∈R.biUnion id,((Q.filter fun l => x∈l).card-1)) +
 ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card=1)→
 (∑ R∈G,∑ l∈R,l.card)≤120→
 (∀ R∈G,(∑ l∈R,l.card)≤31)→let L:=(G.biUnion id).filter fun l => l.card=7
 (∀ l,ln X l→l.card=7→l∈L)→
 L.card≤5→
 let S:=fun k => (X.powerset.filter (ln X)).filter fun l => l.card=k
 let E:=fun k => S k \ G.biUnion id
 let e:=(E 6).card
 ((∀ y∈Z,(L.filter fun t => y∈t).card≤2)∧(∀ R∈G,(L∩R).card≤2))→
 let f := (E 5).card
 e=1→f=7→False

/-- Exclude the residual configurations with these stronger lower bounds. -/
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
 e≤4∧5≤ m∧m≤13∧(1≤h→m+e≤12)∧(1≤h→m≤11)∧8≤e+m∧h≤5∧(5≤h→m≤5)∧(4≤h→m≤6)∧(3≤h→m≤7)∧(2≤h→m≤9)∧
 ((4≤h∧m=6)∨(5≤h∧m=5)→(X.filter fun p=>d p<4∨5<d p).card≤1)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→
 (L.card=2→∀a∈L,∀b∈L,¬Disjoint a b)→(e=4→((E 6).biUnion id).card≤23)→
 let f:=(E 5).card
 (e=0→10≤f)→(e=1→7≤f)→(e=2→5≤f)→(e=3→f=2→4≤L.card∧h≤L.card∧∃b∈G.biUnion id,b.card=5∧4≤(b∩Z).card)→(L.card≤3→h≤e+1∧(e≤2→10≤e+m)∧(e=2→h=2)∧
 (L.card=2→e≤1→11≤e+m∧h≤1))→(h=e→e≤1→11≤3*e+f)→False

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro ten one rest X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S E e m h d budget geometry meet union f lo0 lo1 lo2 triple mini
  refine rest X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry
    meet union lo0 lo1 lo2 triple mini ?_
  change h=e→e≤1→11≤3*e+f
  intro eq smallE
  have net : (∑ R∈G, ∑ l∈R,l.card) ≤ 120 := by
    exact (show ∀ n e : ℕ, n - 120 + e = e → n ≤ 120 by intros; omega) _ e eq
  rcases (show e=0 ∨ e=1 by omega) with zero|sing
  · have lo : 10≤f := lo0 zero
    have ne : f≠10 := ten X gc cap flat low G g fam priv sep small zs lim pair net per all few geometry zero
    omega
  have lo : 7≤f := lo1 sing
  have ne : f≠7 := one X gc cap flat low G g fam priv sep small zs lim pair net per all few geometry sing
  omega

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
