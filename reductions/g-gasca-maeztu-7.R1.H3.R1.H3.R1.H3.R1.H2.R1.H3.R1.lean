import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# Private common nodes for a repeated intersection

Every factor of a fundamental cover at an ordinary common node has a
private common node. At most three factors can have only one. Count
at most two nodes per factor so a large factor cannot mask a deficit.
At the doubled node we use a directional derivative along the single
column. Away from both rows and this column the budget improves to two.

The first step proves these restrictions. The second excludes the
remaining configurations. The original statement is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
    let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
    ∀ u : Finset (ℝ × ℝ) → ℝ × ℝ × ℝ, (∀ l, line l →
      ((u l).1 ≠ 0 ∨ (u l).2.1 ≠ 0) ∧ l = X.filter (hit (u l))) →
    (∀ l, line l → l.card ≤ 7) →
    (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ F : Finset (Finset (ℝ × ℝ)), (∀ l ∈ F, line l) → F.card ≤ 4 → (F.biUnion id).card ≤ 25) →
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 2 →
    (∀ F, F ∈ G ↔ (∀ l ∈ F, line l) ∧ F.card = 5 ∧ (F.biUnion id).card = 30) →
    (∀ F ∈ G, IsGC 2 (X \ F.biUnion id)) →
    ∀ D ∈ G, ∀ E ∈ G, D ≠ E → Disjoint D E → Disjoint (X \ D.biUnion id) (X \ E.biUnion id) →
    let Z := D.biUnion id ∩ E.biUnion id
    Z.card = 24 → ∀ a ∈ D, ∀ b ∈ E,
    ∀ c ∈ D, c ≠ a → ∀ z ∈ a, z ∈ c → z ∈ b →
    (∀ x ∈ Z.erase z, ∀ S, cov x S → b ∉ S ∧ (S.filter fun t => z ∈ t).card = 1) →
    ∀ x ∈ Z.erase z, ∀ S, cov x S →
      let Y := fun l => Z.erase x \ (S.erase l).biUnion id
      let n := ∑ l ∈ S, min 2 (Y l).card
      (∀ l ∈ S, 1 ≤ (Y l).card) ∧ 11 ≤ n ∧ (x ∉ a → x ∉ c → x ∉ b → 12 ≤ n)

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
    let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
    ∀ u : Finset (ℝ × ℝ) → ℝ × ℝ × ℝ, (∀ l, line l →
      ((u l).1 ≠ 0 ∨ (u l).2.1 ≠ 0) ∧ l = X.filter (hit (u l))) →
    (∀ l, line l → l.card ≤ 7) →
    (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ F : Finset (Finset (ℝ × ℝ)), (∀ l ∈ F, line l) → F.card ≤ 4 → (F.biUnion id).card ≤ 25) →
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 2 →
    (∀ F, F ∈ G ↔ (∀ l ∈ F, line l) ∧ F.card = 5 ∧ (F.biUnion id).card = 30) →
    (∀ F ∈ G, IsGC 2 (X \ F.biUnion id)) →
    ∀ D ∈ G, ∀ E ∈ G, D ≠ E → Disjoint D E → Disjoint (X \ D.biUnion id) (X \ E.biUnion id) →
    let Z := D.biUnion id ∩ E.biUnion id
    Z.card = 24 → ∀ a ∈ D, ∀ b ∈ E,
    ∀ c ∈ D, c ≠ a → ∀ z ∈ a, z ∈ c → z ∈ b →
    (∀ x ∈ Z.erase z, ∀ S, cov x S → b ∉ S ∧ (S.filter fun t => z ∈ t).card = 1) →
    (∀ x ∈ Z.erase z, ∀ S, cov x S →
      let Y := fun l => Z.erase x \ (S.erase l).biUnion id
      let n := ∑ l ∈ S, min 2 (Y l).card
      (∀ l ∈ S, 1 ≤ (Y l).card) ∧ 11 ≤ n ∧ (x ∉ a → x ∉ c → x ∉ b → 12 ≤ n)) → False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro step rest X gc hit line cov u e cap flat four G size full gc2 D hd E he ne dis apart Z big a ad b be c cd ca z za zc zb unique
  exact rest X gc u e cap flat four G size full gc2 D hd E he ne dis apart big a ad b be c cd ca z za zc zb unique
    (step X gc u e cap flat four G size full gc2 D hd E he ne dis apart big a ad b be c cd ca z za zc zb unique)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
