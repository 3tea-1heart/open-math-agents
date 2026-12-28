import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1

/- Split H4.R1.H3 into four Aut(P)-invariant subcases by {0,5,6} ∈ A and 0-incidence of D. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,5},{0,6},{1,2},{3,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    D.card = A.card + 1 → Y.card = 4 - A.card → Z.card = 4 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 2 → ¬ (({1,5,6} ∈ A ∧ {2,5,6} ∈ A) ∨ ({3,5,6} ∈ A ∧ {4,5,6} ∈ A)) →
    ({0,5,6} : Finset (Fin 7)) ∈ A → False

def H2 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,5},{0,6},{1,2},{3,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    D.card = A.card + 1 → Y.card = 4 - A.card → Z.card = 4 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 2 → ¬ (({1,5,6} ∈ A ∧ {2,5,6} ∈ A) ∨ ({3,5,6} ∈ A ∧ {4,5,6} ∈ A)) →
    ({0,5,6} : Finset (Fin 7)) ∉ A ∧ (D.filter (fun t => (0 : Fin 7) ∈ t)).card ≠ 1 ∧ (D.filter (fun t => (0 : Fin 7) ∈ t)).card ≠ 2 → False

def H3 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,5},{0,6},{1,2},{3,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    D.card = A.card + 1 → Y.card = 4 - A.card → Z.card = 4 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 2 → ¬ (({1,5,6} ∈ A ∧ {2,5,6} ∈ A) ∨ ({3,5,6} ∈ A ∧ {4,5,6} ∈ A)) →
    ({0,5,6} : Finset (Fin 7)) ∉ A ∧ (D.filter (fun t => (0 : Fin 7) ∈ t)).card = 1 → False

def H4 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,5},{0,6},{1,2},{3,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    D.card = A.card + 1 → Y.card = 4 - A.card → Z.card = 4 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 2 → ¬ (({1,5,6} ∈ A ∧ {2,5,6} ∈ A) ∨ ({3,5,6} ∈ A ∧ {4,5,6} ∈ A)) →
    ({0,5,6} : Finset (Fin 7)) ∉ A ∧ (D.filter (fun t => (0 : Fin 7) ∈ t)).card = 2 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 A D Y Z
  dsimp only
  intro hA hD hY hZ hDA hYc hZc hTc hdeg hsub hex hA2 hnp
  by_cases h0 : ({0,5,6} : Finset (Fin 7)) ∈ A
  · exact h1 A D Y Z hA hD hY hZ hDA hYc hZc hTc hdeg hsub hex hA2 hnp h0
  · by_cases hd1 : (D.filter (fun t => (0 : Fin 7) ∈ t)).card = 1
    · exact h3 A D Y Z hA hD hY hZ hDA hYc hZc hTc hdeg hsub hex hA2 hnp ⟨h0, hd1⟩
    · by_cases hd2 : (D.filter (fun t => (0 : Fin 7) ∈ t)).card = 2
      · exact h4 A D Y Z hA hD hY hZ hDA hYc hZc hTc hdeg hsub hex hA2 hnp ⟨h0, hd2⟩
      · exact h2 A D Y Z hA hD hY hZ hDA hYc hZc hTc hdeg hsub hex hA2 hnp ⟨h0, hd1, hd2⟩

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1
