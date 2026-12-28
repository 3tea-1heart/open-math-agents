import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Bounds on the remaining profiles with exactly two meeting carriers. -/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
 let M:=fun R:Finset P=>X\R.biUnion id
 ∀G:Finset (Finset P),G.card=4→
 (∀R,R∈G↔(∀l∈R,ln X l)∧R.card=5∧(R.biUnion id).card=30)→
 (∀R∈G,∀l∈R,5≤(l\(R.erase l).biUnion id).card)→
 (∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
 (∀R∈G,IsGC 2 (M R)∧(∀l,ln X l→(l∩M R).card≤3)∧
 (let T:=(M R).powerset.filter fun l=>ln (M R) l∧l.card=3
 3≤T.card∧T.card≤4)∧
 ∀x∈M R,∀S:Finset P,S.card=7→
 (∀l∈S,ln X l)→S.biUnion id=X.erase x→R⊆S)→
 let Z:=X\G.biUnion M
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
 let E:=fun k=>S k\G.biUnion id
 let e:=(E 6).card
 let m:=e+(E 5).card
 let h:=(∑ R∈G,∑ l∈R,l.card)-120+e
 let d:=fun p=>((G.biUnion id∪E 6∪E 5).filter fun l=>p∈l).card
 let v:=(X.filter fun p=>d p<4∨5<d p).card
 h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2))→e≤4→
 (e=4→1≤(E 5).card)→
 (m≤13∧(1≤ h→m≤12)∧(2≤ h→m≤9)∧(3≤ h→m≤7)∧(4≤ h→m≤6)∧
 (h=1→m=12→(X.filter fun p=>d p<5).card=0∧∃R∈G,L⊆R))→2≤L.card→(L.card=2→∀a∈L,∀b∈L,¬Disjoint a b)→L.card=2→
 ((h=e ∨ h=e+1 ∧ (e=3 ∨ e=4)) ∧
 (e=0→12≤ m)∧(e=1→10≤ m)∧(e=2→8≤ m)∧(e=3→6≤ m))

def H2 : Prop :=
 let P:=Finset (ℝ×ℝ)
 ∀X:P,IsGC 7 X→
 let ln:=fun Y l:P=>∃u:ℝ×ℝ×ℝ,
 (u.1≠0∨u.2.1≠0)∧l=Y.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
 (∀l,ln X l→l.card≤7)→
 (∀a b c,ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7→
 Disjoint a b→Disjoint a c→¬Disjoint b c)→
 (∀D:Finset P,(∀l∈D,ln X l)→D.card≤4→(D.biUnion id).card≤25)→
 let M:=fun R:Finset P=>X\R.biUnion id
 ∀G:Finset (Finset P),G.card=4→
 (∀R,R∈G↔(∀l∈R,ln X l)∧R.card=5∧(R.biUnion id).card=30)→
 (∀R∈G,∀l∈R,5≤(l\(R.erase l).biUnion id).card)→
 (∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
 (∀R∈G,IsGC 2 (M R)∧(∀l,ln X l→(l∩M R).card≤3)∧
 (let T:=(M R).powerset.filter fun l=>ln (M R) l∧l.card=3
 3≤T.card∧T.card≤4)∧
 ∀x∈M R,∀S:Finset P,S.card=7→
 (∀l∈S,ln X l)→S.biUnion id=X.erase x→R⊆S)→
 let Z:=X\G.biUnion M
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
 let E:=fun k=>S k\G.biUnion id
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
 (m≤13∧(1≤ h→m≤12)∧(2≤ h→m≤9)∧(3≤ h→m≤7)∧(4≤ h→m≤6))→2≤L.card→(L.card=2→∀a∈L,∀b∈L,¬Disjoint a b)→(L.card=2→((h=e ∨ h=e+1 ∧ (e=3 ∨ e=4)) ∧
 (e=0→12≤ m)∧(e=1→10≤ m)∧(e=2→8≤ m)∧(e=3→6≤ m)))→False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro profile close
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2
  intro P X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S E e m h d v budget geometry ne known many info atLeast meet
  have bounds : m≤13∧(1≤ h→m≤12)∧(2≤ h→m≤9)∧(3≤ h→m≤7)∧(4≤ h→m≤6) :=
    ⟨info.1,info.2.1,info.2.2.1,info.2.2.2.1,info.2.2.2.2.1⟩
  have strengthened : m≤13∧(1≤ h→m≤12)∧(2≤ h→m≤9)∧(3≤ h→m≤7)∧(4≤ h→m≤6)∧
      (h=1→m=12→(X.filter fun p=>d p<5).card=0∧∃R∈G,L⊆R) := by
    refine ⟨info.1,info.2.1,info.2.2.1,info.2.2.2.1,info.2.2.2.2.1,?_⟩
    intro h1 m12
    refine ⟨?_,?_⟩
    · exact Nat.eq_zero_of_le_zero ((card_le_card (show (X.filter fun p=>d p<5) ⊆
          (X.filter fun p=>d p<5∨6<d p) from fun x hx =>
            mem_filter.mpr ⟨(mem_filter.mp hx).1,Or.inl (mem_filter.mp hx).2⟩)).trans
          (info.2.2.2.2.2.1 h1 m12).le)
    · have nl := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) atLeast)
      obtain ⟨_,_,R,rg,sub,_⟩ := info.2.2.2.2.2.2.2.2.2 h1 m12 nl
      exact ⟨R,rg,sub⟩
  exact close X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry ne known many bounds atLeast meet (profile X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry ne known.2.2.2 strengthened atLeast meet)
end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
