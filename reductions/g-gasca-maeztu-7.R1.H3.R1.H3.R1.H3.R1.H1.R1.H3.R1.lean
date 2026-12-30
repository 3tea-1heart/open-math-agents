import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# A family with a seven-node carrier and exceptional triples

A covered node is exceptional if six of its seven factors cover 33 nodes.
The first step counts these nodes in triples, limits reuse of short lines
and bounds the number of occurrences of five-node lines in terms of
exceptional nodes and seven-node lines. The second step excludes the
remaining geometric configurations.

The original statement is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  let F := Finset (ℝ × ℝ)
  ∀ X : F, IsGC 7 X →
    let L := fun l : F => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, L l → l.card ≤ 7) →
    (∀ D : Finset (F), (∀ l ∈ D, L l) → D.card = 3 → (D.biUnion id).card ≤ 20) →
    (∀ D : Finset (F), (∀ l ∈ D, L l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    ∀ R : Finset (F), (∀ l ∈ R, L l) → R.card = 5 →
    let A := R.biUnion id
    A.card = 30 →
    (∀ D : Finset (F), (∀ l ∈ D, L l) → D.card = 5 → (D.biUnion id).card = 30 → D = R) →
    (∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
    IsGC 2 (X \ A) →
    ∀ S : ℝ × ℝ → Finset (F),
      (∀ x ∈ X, (S x).card = 7 ∧ (∀ l ∈ S x, L l) ∧ (S x).biUnion id = X.erase x) →
      (∀ l, L l → (X.filter fun x => l ∈ S x).card ≤
        if l.card = 7 then 11 else if l.card = 6 then 7 else if l ∈ R then 6
        else if l.card = 5 then 4 else if l.card = 4 then 3 else if l.card = 3 then 3 else 1) →
      (∀ l ∈ R, (A.filter fun x => l ∈ S x).card ≤
        if l.card = 7 then 5 else if l.card = 6 then 1 else 0) →
      (∀ x ∈ X \ A, R ⊆ S x) →
      (∀ x ∈ A, (S x ∩ R).card ≤ 2) →
      (∀ l, L l → l ∉ R → l.card = 7 → 2 ≤ (l ∩ (X \ A)).card) →
      (∃ l ∈ R, l.card = 7) →
      let K := A.filter fun x => ∃ W ⊆ S x, W.card = 6 ∧ (W.biUnion id).card = 33
      let u := fun l => (A.filter fun x => l ∈ S x).card
      3 ∣ K.card ∧
      (∀ l, L l → l.card = 3 → u l ≤ 1) ∧
      (∀ x ∈ A, x ∉ K → ∀ l ∈ S x, 3 ≤ l.card ∧ (l.card = 4 → u l ≤ 2)) ∧
      869 + 30 * (∑ x ∈ A, ((S x).filter fun l => l.card = 5).card) ≤
        170 * K.card + 24 * (∑ x ∈ A, ((S x).filter fun l => l.card = 7).card) +
        319 * (R.filter fun l => l.card = 5).card + 144 * (R.filter fun l => l.card = 7).card

def H2 : Prop :=
  let F := Finset (ℝ × ℝ)
  ∀ X : F, IsGC 7 X →
    let L := fun l : F => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, L l → l.card ≤ 7) →
    (∀ D : Finset (F), (∀ l ∈ D, L l) → D.card = 3 → (D.biUnion id).card ≤ 20) →
    (∀ D : Finset (F), (∀ l ∈ D, L l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    ∀ R : Finset (F), (∀ l ∈ R, L l) → R.card = 5 →
    let A := R.biUnion id
    A.card = 30 →
    (∀ D : Finset (F), (∀ l ∈ D, L l) → D.card = 5 → (D.biUnion id).card = 30 → D = R) →
    (∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
    IsGC 2 (X \ A) →
    ∀ S : ℝ × ℝ → Finset (F),
      (∀ x ∈ X, (S x).card = 7 ∧ (∀ l ∈ S x, L l) ∧ (S x).biUnion id = X.erase x) →
      (∀ l, L l → (X.filter fun x => l ∈ S x).card ≤
        if l.card = 7 then 11 else if l.card = 6 then 7 else if l ∈ R then 6
        else if l.card = 5 then 4 else if l.card = 4 then 3 else if l.card = 3 then 3 else 1) →
      (∀ l ∈ R, (A.filter fun x => l ∈ S x).card ≤
        if l.card = 7 then 5 else if l.card = 6 then 1 else 0) →
      (∀ x ∈ X \ A, R ⊆ S x) →
      (∀ x ∈ A, (S x ∩ R).card ≤ 2) →
      (∀ l, L l → l ∉ R → l.card = 7 → 2 ≤ (l ∩ (X \ A)).card) →
      (∃ l ∈ R, l.card = 7) →
      (let K := A.filter fun x => ∃ W ⊆ S x, W.card = 6 ∧ (W.biUnion id).card = 33
      let u := fun l => (A.filter fun x => l ∈ S x).card
      3 ∣ K.card ∧
      (∀ l, L l → l.card = 3 → u l ≤ 1) ∧
      (∀ x ∈ A, x ∉ K → ∀ l ∈ S x, 3 ≤ l.card ∧ (l.card = 4 → u l ≤ 2)) ∧
      869 + 30 * (∑ x ∈ A, ((S x).filter fun l => l.card = 5).card) ≤
        170 * K.card + 24 * (∑ x ∈ A, ((S x).filter fun l => l.card = 7).card) +
        319 * (R.filter fun l => l.card = 5).card + 144 * (R.filter fun l => l.card = 7).card) → False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro budget rest X gc L cap three four R lines five A thirty unq priv rem
    S cov lim car cover share sec P T pure each cost kind _
  have b := budget X gc cap three four R lines five thirty unq priv rem S cov lim car cover (fun x hx => (share x hx).1) sec kind
  exact rest X gc cap three four R lines five thirty unq priv rem S cov lim car cover (fun x hx => (share x hx).1) sec kind b

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
