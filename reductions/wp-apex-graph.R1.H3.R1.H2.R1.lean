import OMAReductions.R_wp_apex_graph_R1_H3_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_wp_apex_graph_R1_H3_R1_H2_R1

open OMA.S_wp_apex_graph OMA.R_wp_apex_graph_R1 SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 11 ≤ Fintype.card V →
    (∀ (W : Type) [Fintype W] (G' : SimpleGraph W), Fintype.card V < Fintype.card W →
      IsKVertexConnected G' 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G' →
      ∃ w : W, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G'.induce ({w}ᶜ : Set W)) ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G'.induce ({w}ᶜ : Set W))) →
    IsKVertexConnected G 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    ∃ v : V, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ({v}ᶜ : Set V)) ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ({v}ᶜ : Set V))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → 11 ≤ Fintype.card V →
    (∀ (W : Type) [Fintype W] (G' : SimpleGraph W), Fintype.card V < Fintype.card W →
      IsKVertexConnected G' 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G' →
      ∃ w : W, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G'.induce ({w}ᶜ : Set W)) ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G'.induce ({w}ᶜ : Set W))) →
    IsKVertexConnected G 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    ∃ v : V, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ({v}ᶜ : Set V)) ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ({v}ᶜ : Set V))

theorem main : H1 → H2 → OMA.R_wp_apex_graph_R1_H3_R1.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_wp_apex_graph_R1_H3_R1_H2_R1
