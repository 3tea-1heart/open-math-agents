import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R3_H2_R1

/-!
Split H2 by G.Adj 0 1 vs ¬ G.Adj 0 1.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R3_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.Adj 0 1 → G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    93 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 123 → (∀ v, G.degree v ≤ 12) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∀ v : Fin 5 → Fin 25, (∀ i,G.Adj (v i) (v (i+1))) → (∀ x,∃ i,G.Adj x (v i)) →
    5 ≤ (univ.filter (fun x => ∃! i, G.Adj x (v i))).card →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], ¬ G.Adj 0 1 → G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    93 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 123 → (∀ v, G.degree v ≤ 12) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∀ v : Fin 5 → Fin 25, (∀ i,G.Adj (v i) (v (i+1))) → (∀ x,∃ i,G.Adj x (v i)) →
    5 ≤ (univ.filter (fun x => ∃! i, G.Adj x (v i))).card →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 G _
  by_cases h : G.Adj 0 1
  · exact h1 G h
  · exact h2 G (h)

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R3_H2_R1_H2_R1
