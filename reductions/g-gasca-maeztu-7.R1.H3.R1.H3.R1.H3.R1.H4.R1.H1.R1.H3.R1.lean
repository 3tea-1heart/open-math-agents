import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-!
# Strict incidence bounds from the equality case of the face inequality

Write h for the excess of carrier incidences over 120 plus the number
of exterior six-node lines. Let m count all exterior five- and six-node
lines together. At h ≥ 5, choosing six exterior lines would give at least
155 incidences on 26 lines. At h ≥ 3, twelve would give at least 183
incidences on 32 lines. In either case the face bound forces equality,
but equality requires even incidence count.

At h = 2 and m = 15 the same parity argument forces valencies
five and six throughout. Deleting one exterior five rules out
m = 16. At (h,m) = (4,7), (3,10) or (3,11) at most one node has
valency outside four and five.

The degree-seven statement is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Strict bounds and valency constraints on exterior lines. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 4 →
      (∀ R ∈ G, (∀ l ∈ R, line X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (X \ R.biUnion id) (X \ Q.biUnion id)) →
    let S := fun k => (X.powerset.filter (line X)).filter fun l => l.card = k
    let E := fun k => S k \ G.biUnion id
    let e := (E 6).card
    let m := e + (E 5).card
    let h := (∑ R ∈ G, ∑ l ∈ R, l.card) - 120 + e
    let d := fun p => ((G.biUnion id ∪ E 6 ∪ E 5).filter fun l => p ∈ l).card
    e ≤ 5 → (5 ≤ h → m ≤ 5) ∧ (3 ≤ h → m ≤ 11)
      ∧ (2 ≤ h → m ≤ 15)
      ∧ (h = 2 → m = 15 → ∀ p ∈ X, d p = 5 ∨ d p = 6)
      ∧ ((h = 4 ∧ m = 7) ∨ (h = 3 ∧ 10 ≤ m) → (X.filter fun p => d p < 4 ∨ 5 < d p).card ≤ 1)

/-- Exclude the configurations surviving the strict bounds. -/
def H2 : Prop :=
  let P:=Finset (ℝ × ℝ)
  ∀ X : P, IsGC 7 X →
    let ln:=fun Y l : P => ∃ u : ℝ × ℝ × ℝ,
      (u.1≠0 ∨ u.2.1≠0)∧l=Y.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
    (∀ l, ln X l→l.card≤7) →
    (∀ a b c, ln X a→ln X b→ln X c→a.card=7→b.card=7→c.card=7 →
      Disjoint a b→Disjoint a c→¬ Disjoint b c) →
    (∀ D : Finset P, (∀ l∈D, ln X l)→D.card≤4→(D.biUnion id).card≤25) →
    let M:=fun R : Finset P => X \ R.biUnion id
    ∀ G : Finset (Finset P), G.card=4 →
    (∀ R, R∈G ↔ (∀ l∈R, ln X l)∧R.card=5∧(R.biUnion id).card=30) →
    (∀ R∈G, ∀ l∈R, 5≤(l \ (R.erase l).biUnion id).card) →
    (∀ R∈G, ∀ Q∈G, R≠Q→Disjoint R Q∧Disjoint (M R) (M Q)) →
    (∀ R∈G, IsGC 2 (M R)∧(∀ l, ln X l→(l∩M R).card≤3)∧
      (let T:=(M R).powerset.filter fun l => ln (M R) l∧l.card=3
       3≤T.card∧T.card≤4)∧
      ∀ x∈M R, ∀ S : Finset P, S.card=7 →
        (∀ l∈S, ln X l)→S.biUnion id=X.erase x→R ⊆ S) →
    let Z:=X \ G.biUnion M
    Z.card=12 →
    (∀ l, ln X l→(l∩Z).card+(G.filter fun R => l∉R).card * (l.card-5)≤l.card) →
    (∀ R∈G, ∀ Q∈G, R≠Q →
      (∑ x∈Q.biUnion id, ((R.filter fun l => x∈l).card-1)) +
      (∑ x∈R.biUnion id, ((Q.filter fun l => x∈l).card-1)) +
      ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card=1) →
      (∑ R∈G, ∑ l∈R, l.card)≤123 →
    (∀ R∈G, (∑ l∈R, l.card)≤31)→let L:=(G.biUnion id).filter fun l => l.card=7
    (∀ l, ln X l→l.card=7→l∈L) →
    L.card≤5 →
    let S:=fun k => (X.powerset.filter (ln X)).filter fun l => l.card=k
    let n:=fun k => (S k).card
    let E:=fun k => S k \ G.biUnion id
    let e:=(E 6).card
    let m:=e+(E 5).card
    let h:=(∑ R∈G, ∑ l∈R, l.card)-120+e
    let d:=fun p => ((G.biUnion id∪E 6∪E 5).filter fun l => p∈l).card
    2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
    e≤5∧h≤6∧(6≤h→m≤4)∧(5≤h→m≤5)∧(4≤h→m≤7)∧(3≤h→m≤11)∧
    (2≤h→m≤15)∧(h=2→m=15→∀ p∈X,d p=5∨d p=6)∧
    ((h=4∧m=7)∨(h=3∧10 ≤ m)→(X.filter fun p => d p<4∨5<d p).card≤1) →
    ((∀ y∈Z, (L.filter fun t => y∈t).card≤2)∧(∀ R∈G,(L∩R).card≤2))→False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 X gc line cap flat low M G g fam priv sep small Z zs lim pair total per L all few
    S n E e m h budget localBounds
  obtain ⟨cost,six,maxH,b6,_,b4,_⟩ := budget
  obtain ⟨b5,b3,b2,p15,p7⟩ := h1 X gc G g (fun R hR => (fam R).mp hR) priv
    (fun R hR Q hQ ne => (sep R hR Q hQ ne).1)
    (fun R hR Q hQ ne => (sep R hR Q hQ ne).2) six
  exact h2 X gc cap flat low G g fam priv sep small zs lim pair total per all few
    ⟨cost,six,maxH,b6,b5,b4,b3,b2,p15,p7⟩ localBounds

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
