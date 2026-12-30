import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1

/- Split the |A| = 2, {0,5,6} ∉ A path branch into the four Aut(P)-orbits of 2-subsets of {1,2,3,4}. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{2,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    A.card = D.card + 1 → Y.card = 5 - A.card → Z.card = 5 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 2 → ({0,5,6} : Finset (Fin 7)) ∉ A →
    ({1,5,6} : Finset (Fin 7)) ∈ A ∧ ({2,5,6} : Finset (Fin 7)) ∈ A → False

def H2 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{2,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    A.card = D.card + 1 → Y.card = 5 - A.card → Z.card = 5 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 2 → ({0,5,6} : Finset (Fin 7)) ∉ A →
    ({3,5,6} : Finset (Fin 7)) ∈ A ∧ ({4,5,6} : Finset (Fin 7)) ∈ A → False

def H3 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{2,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    A.card = D.card + 1 → Y.card = 5 - A.card → Z.card = 5 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 2 → ({0,5,6} : Finset (Fin 7)) ∉ A →
    (({1,5,6} : Finset (Fin 7)) ∈ A ∧ ({3,5,6} : Finset (Fin 7)) ∈ A) ∨ (({2,5,6} : Finset (Fin 7)) ∈ A ∧ ({4,5,6} : Finset (Fin 7)) ∈ A) → False

def H4 : Prop :=
  ∀ (A D Y Z : Finset (Finset (Fin 7))),
    let U : Finset (Fin 7) := {0,1,2,3,4}
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{2,4}}
    let T := A ∪ D ∪ Y ∪ Z
    A ⊆ (U.image fun a => ({a,5,6} : Finset (Fin 7))) →
    D ⊆ U.powersetCard 3 →
    Y ⊆ ((U.powersetCard 2).image fun p => insert 5 p) →
    Z ⊆ ((U.powersetCard 2).image fun p => insert 6 p) →
    A.card = D.card + 1 → Y.card = 5 - A.card → Z.card = 5 - A.card →
    T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    A.card = 2 → ({0,5,6} : Finset (Fin 7)) ∉ A →
    ¬ (({1,5,6} : Finset (Fin 7)) ∈ A ∧ ({2,5,6} : Finset (Fin 7)) ∈ A) ∧ ¬ (({3,5,6} : Finset (Fin 7)) ∈ A ∧ ({4,5,6} : Finset (Fin 7)) ∈ A) ∧ ¬ ((({1,5,6} : Finset (Fin 7)) ∈ A ∧ ({3,5,6} : Finset (Fin 7)) ∈ A) ∨ (({2,5,6} : Finset (Fin 7)) ∈ A ∧ ({4,5,6} : Finset (Fin 7)) ∈ A)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 A D Y Z
  dsimp only
  intro hA hD hY hZ hAD hYc hZc hTc hdeg hsub hex hA2 h0out
  by_cases c1 : ({1,5,6} : Finset (Fin 7)) ∈ A ∧ ({2,5,6} : Finset (Fin 7)) ∈ A
  · exact h1 A D Y Z hA hD hY hZ hAD hYc hZc hTc hdeg hsub hex hA2 h0out c1
  · by_cases c2 : ({3,5,6} : Finset (Fin 7)) ∈ A ∧ ({4,5,6} : Finset (Fin 7)) ∈ A
    · exact h2 A D Y Z hA hD hY hZ hAD hYc hZc hTc hdeg hsub hex hA2 h0out c2
    · by_cases c3 : (({1,5,6} : Finset (Fin 7)) ∈ A ∧ ({3,5,6} : Finset (Fin 7)) ∈ A) ∨ (({2,5,6} : Finset (Fin 7)) ∈ A ∧ ({4,5,6} : Finset (Fin 7)) ∈ A)
      · exact h3 A D Y Z hA hD hY hZ hAD hYc hZc hTc hdeg hsub hex hA2 h0out c3
      · exact h4 A D Y Z hA hD hY hZ hAD hYc hZc hTc hdeg hsub hex hA2 h0out ⟨c1, c2, c3⟩

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
