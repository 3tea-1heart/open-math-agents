import OMAReductions.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R3

/-!
Split H3 by Nat.card V ≤ 10 vs 10 < Nat.card V.
-/

namespace OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R3_H3_R1

open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), Nat.card V ≤ 10 → G.Connected →
    ¬ Embeds (X := EuclideanSpace ℝ (Fin 2)) G →
    HasFinitePlanarCover G → Embeds (X := ProjectivePlane) G

def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), 10 < Nat.card V → G.Connected →
    ¬ Embeds (X := EuclideanSpace ℝ (Fin 2)) G →
    HasFinitePlanarCover G → Embeds (X := ProjectivePlane) G

theorem main : H1 → H2 → OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R3.H3 := by
  intro h1 h2 V _ G
  by_cases h : Nat.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R3_H3_R1
