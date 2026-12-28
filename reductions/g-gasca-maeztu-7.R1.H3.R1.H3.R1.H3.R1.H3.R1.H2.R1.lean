import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Incidence and cover tests for three full families

H1 bounds the primal line counts and the dual valencies of rich traces.
H2 counts the surplus over four or three nodes per factor (i = 0 or 1).
The switch r optionally discounts carrier use. In each cover, the
carriers used by a core node meet one another, so after the first we
can charge one less for every carrier. H3 is the residual geometric
exclusion under both bounds.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line l → l.card ≤ 7) →
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 3 →
      (∀ R, R ∈ G ↔ (∀ l ∈ R, line l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      let T := X.powerset.filter line
      let n := fun k : ℕ => (T.filter fun l => l.card = k).card
      2*n 3+7*n 4+13*n 5+20*n 6+28*n 7 ≤ 623 ∧
      (∀ B, G.biUnion id ⊆ B → B ⊆ T.filter (fun l => 5 ≤ l.card) →
        let v := fun x => (B.filter fun l => x ∈ l).card
        (∑ x ∈ X, (3*(v x*v x)+11*v x-50))+50+3*B.card ≤ 3*(B.card*B.card))

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line l → l.card ≤ 7) →
    (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 3 →
      (∀ R, R ∈ G ↔ (∀ l ∈ R, line l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      let Z := X \ G.biUnion M
      Z.card = 18 →
      let cover := fun x (S : Finset (Finset (ℝ × ℝ))) =>
        S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
      (∀ x ∈ Z, ∀ S, cover x S → ∀ R ∈ G, ∀ l ∈ S ∩ R,
        6 ≤ l.card ∧ (l ∩ Z).card + l.card = 10 ∧ ∀ Q ∈ G, Q ≠ R → (l ∩ Q.biUnion id).card = 5) →
      (∀ x ∈ Z, ∀ S, cover x S → ∀ R ∈ G, (S ∩ R).card ≤ 1) →
      let T := X.powerset.filter line
      (∀ i r : ℕ, i ≤ 1 → r ≤ 1 → 126+126*i ≤ 18*r+∑ l ∈ T, if l ∈ G.biUnion id then
        (if l.card = 6 then 1 else if l.card = 7 then 5 else 0)*(l.card+i-4-r)
        else (if l.card = 4 then 3 else if l.card = 5 then 4 else if l.card = 6 then 7 else if l.card = 7 then 11 else 0)*(l.card+i-4))

def H3 : Prop :=
  ∀ X:Finset (ℝ×ℝ), IsGC 7 X→
  let ln := fun l:Finset (ℝ×ℝ)=>∃ u:ℝ×ℝ×ℝ,
  (u.1≠0 ∨ u.2.1≠0)∧l=X.filter fun p=>u.1*p.1 + u.2.1*p.2 + u.2.2=0
  (∀ l, ln l→ l.card≤7)→
  (∀ a b c, ln a→ ln b→ ln c→ a.card=7→ b.card=7→ c.card=7→
  Disjoint a b→ Disjoint a c→ ¬ Disjoint b c)→
  (∀ D:Finset (Finset (ℝ×ℝ)), (∀ l∈D, ln l)→ D.card≤4→ (D.biUnion id).card≤25)→
  let M := fun R:Finset (Finset (ℝ×ℝ))=>X \ R.biUnion id
  ∀ G:Finset (Finset (Finset (ℝ×ℝ))), G.card=3→
  (∀ R, R∈G ↔ (∀ l∈R, ln l)∧R.card=5∧(R.biUnion id).card=30)→
  (∀ R∈G, ∀ Q∈G, R≠Q→ Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀ R∈G, ∀ l∈R, 5≤(l \ (R.erase l).biUnion id).card)→
  (∀ R∈G, IsGC 2 (M R)∧∀ l, ln l→ (l∩M R).card≤3)→
  let Z := X \ G.biUnion M
  Z.card=18→
  (∀ l, ln l→ (l∩Z).card + (G.filter fun R=>l ∉ R).card * (l.card - 5)≤l.card)→
  (∀ R∈G, ∀ Q∈G, R≠Q→
  (∑ x∈Q.biUnion id, ((R.filter fun l=>x∈l).card - 1)) +
  (∑ x∈R.biUnion id, ((Q.filter fun l=>x∈l).card - 1)) +
  ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
  (∑ R∈G, ∑ l∈R, l.card)≤93→
  (∀ R∈G, (∑ l∈R, l.card)≤32)→
  let cover := fun x (S:Finset (Finset (ℝ×ℝ))) =>
  S.card=7∧(∀ l∈S, ln l)∧S.biUnion id=X.erase x
  (∀ x∈Z, ∀ S, cover x S→ ∀ R∈G, ∀ l∈S∩R,
  6≤l.card∧(l∩Z).card + l.card=10∧∀ Q∈G, Q≠R→ (l∩Q.biUnion id).card=5)→
  (∀ x∈Z, ∀ S, cover x S→ ∀ R∈G, (S∩R).card≤1)→
  let T := X.powerset.filter ln
  let n := fun k:ℕ=>(T.filter fun l=>l.card=k).card
  2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623 ∧
  (∀ B, G.biUnion id ⊆ B→ B ⊆ T.filter (fun l=>5≤l.card)→
  let v := fun x=>(B.filter fun l=>x∈l).card
  (∑ x∈X, (3*(v x*v x)+11*v x-50))+50+3*B.card≤3*(B.card*B.card))→
  (∀ i r:ℕ, i≤1→ r≤1→ 126+126*i≤18*r+∑ l∈T, if l∈G.biUnion id then
  (if l.card=6 then 1 else if l.card=7 then 5 else 0)*(l.card+i-4-r)
  else (if l.card=4 then 3 else if l.card=5 then 4 else if l.card=6 then 7 else if l.card=7 then 11 else 0)*(l.card+i-4))→ False

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro inc demand exclude X gc line cap flat low M G ng fam sep priv small Z nz core cross total per cover elig single
  have i := inc X gc cap G ng fam sep priv
  have d := demand X gc cap flat low G ng fam sep priv nz elig single
  exact exclude X gc cap flat low G ng fam sep priv small nz core cross total per elig single i d

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
