import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# At least two seven-point carriers in four families
This addresses H2 of #393576. Original statement by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Rich line bounds and the union of four exterior sixes. -/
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
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) →
 e≤4→
 m≤13∧(1≤h→m≤12)∧(2≤h→m≤9)∧(3≤h→m≤7)∧(4≤h→m≤6)∧
 ((4≤h∧m=6)∨(5≤h∧m=5)→(X.filter fun p=>d p<4∨5<d p).card≤1)∧
 (1≤h→m=12→∀D∈G,∀a∈D,a.card=7→e=0)∧
 (e=4→(E 5).card=2→((E 6).biUnion id).card≤23)

/-- Exterior fives with at most two exterior sixes. -/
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
 let D:=(E 6).filter (fun t=>¬∃a∈G.biUnion id,a.card=7∧Disjoint a t)
 let q:=∑t∈D,(t∩Z).card
 (e=0→9≤f)∧(e=1→7≤f)∧(e=2→4≤f)∧
 (e≤1∨e=2∧f=4→31+q≤8*e+D.card+4*f∧55+q≤8*e+D.card+4*f+6*L.card∧56+q+2*h≤10*e+D.card+4*f+7*L.card)∧
 (e=2→f=4→q≤1+D.card∧4≤L.card∧(L.card=4→D.card=2∧q=0∧h≤4))

/-- The case of three exterior sixes. -/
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
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) →
 let f:=(E 5).card
 4≤ m→e=3→
 let N:=∑ R∈G,∑ l∈R,l.card
 2≤f∧N≤122∧(122≤N→f=2∧L.card=5)∧
 (f=2→4≤L.card∧∃b∈G.biUnion id,b.card=5∧4≤(b∩Z).card)

/-- Exclude the remaining eighteen counts. -/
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
 e≤4∧5≤ m∧m≤13∧(1≤h→m+e≤12)∧8≤e+m∧h≤5∧(5≤h→m≤5)∧(4≤h→m≤6)∧(3≤h→m≤7)∧(2≤h→m≤9)∧
 ((4≤h∧m=6)∨(5≤h∧m=5)→(X.filter fun p=>d p<4∨5<d p).card≤1)→
 ((∀y∈Z,(L.filter fun t=>y∈t).card≤2)∧(∀R∈G,(L∩R).card≤2)) →
 (L.card=2→∀a∈L,∀b∈L,¬Disjoint a b)→(e=4→((E 6).biUnion id).card≤23)→
 let f:=(E 5).card
 let D:=(E 6).filter fun t=>¬∃a∈G.biUnion id,a.card=7∧Disjoint a t
 let q:=∑t∈D,(t∩Z).card
 (e≤1→9≤2*e+f)→(e=3→f=2→4≤L.card∧h≤L.card∧∃b∈G.biUnion id,b.card=5∧4≤(b∩Z).card)→
 (e=2→f=4→q≤1+D.card∧4≤L.card∧(L.card=4→D.card=2∧q=0))→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro geo lowcount three rest X gc ln cap flat low M G g fam priv sep small Z zs lim pair total per L all few S E e m h d v bound geometry le known many profile twoSevens meet
  have budget : 2≤L.card∧e≤5∧h≤6∧(6≤ h→m≤4)∧(5≤ h→m≤5)∧(4≤ h→m≤7)∧
      (3≤ h→m≤11)∧(2≤ h→m≤15)∧(h=2→m=15→∀p∈X,d p=5∨d p=6)∧
      ((h=4∧m=7)∨(h=3∧10≤ m)→(X.filter fun p=>d p<4∨5<d p).card≤1) := by
    obtain ⟨m13,_,m9,m7,m6,_⟩ := profile
    refine ⟨twoSevens,by omega,bound.1,bound.2.1,bound.2.2,?_,?_,?_,?_,?_⟩
    · intro a; have := m6 a; omega
    · intro a; have := m7 a; omega
    · intro a; have := m9 a; omega
    · intro _ full; omega
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · have := m6 a.ge; omega
      · have := m7 a.ge; omega
  obtain ⟨m13,m12,m9,m7,m6,shape,end12,geo4⟩ := geo X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry le
  obtain ⟨a,b,c,tax,corner⟩ := lowcount X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry
  have tr := three X gc cap flat low G g fam priv sep small zs lim pair total per all few budget geometry many
  let f := (E 5).card
  have mc : m = e + f := rfl
  change (e=0→9≤f) at a
  change (e=1→7≤f) at b
  change (e=2→4≤f) at c
  have four : e=4 → 1≤f := known.2.2.2
  have cnt : 5 ≤ m ∧ 8 ≤ e + m := by
    rcases (show e=0∨e=1∨e=2∨e=3∨e=4 by omega) with he|he|he|he|he
    · have := a he; omega
    · have := b he; omega
    · have := c he; omega
    · have lt : 2≤f := (tr he).1; omega
    · have := four he; omega
  have m12new : 1 ≤ h → m+e ≤ 12 := by
    intro pos
    have bad : e=1 → m=12 → False := by
      intro one full
      have zero : L.card = 0 := by
        by_contra nz
        obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
        obtain ⟨mem,sz⟩ := mem_filter.mp ha
        obtain ⟨R,r,ar⟩ := mem_biUnion.mp mem
        have eq : e=0 := end12 pos full R r a ar sz
        omega
      have step := (tax (Or.inl (le_of_eq one))).2.1
      let D := (E 6).filter (fun t=>¬∃a∈G.biUnion id,a.card=7∧Disjoint a t)
      have size : D.card ≤ e := card_filter_le _ _
      change 55 + (∑ t ∈ D, (t ∩ Z).card) ≤ 8*e + D.card + 4*(E 5).card + 6*L.card at step
      exact (show ∀ x y z w q : ℕ, x=1 → x+y=12 → z≤x → w=0 → 55+q≤8*x+z+4*y+6*w → False by intros; omega)
        e (E 5).card D.card L.card _ one full size zero step
    exact (show ∀ x y z : ℕ, x ≤ 4 → x ≤ z → y ≤ 12 → (2 ≤ z → y ≤ 9) →
      (4 ≤ z → y ≤ 6) → (x=1 → y=12 → False) → y+x ≤ 12 by
        intro x y z l p t b c d
        by_cases a : x = 1
        · have : y ≠ 12 := d a; omega
        omega) e m h le (Nat.le_add_left _ _) (m12 pos) m9 m6 bad
  have limh : 6 ≤ h → m ≤ 4 := budget.2.2.2.1
  refine rest X gc cap flat low G g fam priv sep small zs lim pair total per all few
    ⟨budget.1,le,cnt.1,m13,m12new,cnt.2,by exact Nat.le_of_not_gt (fun hh => (Nat.not_lt.mpr (limh hh)) cnt.1),budget.2.2.2.2.1,m6,m7,m9,shape⟩ geometry meet ?_ ?_ ?_ ?_
  · intro e4
    change e=4 at e4
    have hi : e≤h := Nat.le_add_left _ _
    have lo : m≤6 := m6 (by change 4≤h; omega)
    by_cases smallf : f≤1
    · exact known.2.2.1 e4 (Or.inl smallf)
    exact geo4 e4 (by change f=2; omega)
  · intro one
    change e≤1 at one
    rcases (show e=0∨e=1 by omega) with ee|ee
    · have := a ee; change 9≤2*e+f; omega
    · have := b ee; change 9≤2*e+f; omega
  · intro e3 f2
    obtain ⟨_,bound,eq,aux⟩ := tr e3
    obtain ⟨hi,hit⟩ := aux f2
    refine ⟨hi,?_,hit⟩
    let N := ∑ R∈G,∑ l∈R,l.card
    change e=3 at e3
    change N≤122 at bound
    change N-120+e≤L.card
    exact (show ∀ n l x : ℕ, n≤122 → 4≤l → x=3 → (122≤n → l=5) → n-120+x≤l by
      intro n l x a b c d
      by_cases full : 122≤n
      · have := d full; omega
      omega) N L.card e bound hi e3 (fun h => (eq h).2)
  · intro two eq
    obtain ⟨x,y,z⟩ := corner two eq
    exact ⟨x,y,fun s => ⟨(z s).1,(z s).2.1⟩⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
