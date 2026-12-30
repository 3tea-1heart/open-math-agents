import OMAReductions.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1

/-!
# Order Lower Bound (`5 ≤ |V|`) and Bipartite vs. Non-Bipartite Split for Figure-Eight Thrackle Cores (`R1.H2.R1.H1`)

Unconditionally proves that any finite simple graph containing a vertex of degree `4` has at least
`5` vertices (`5 ≤ Nat.card V`), and splits the figure-eight thrackle core branch
`wp-conway-s-thrackle-conjecture-that-thrackles-cannot-have-more-edges-than-vertices.R1.H2.R1.H1`
(a connected bicyclic thrackle with one degree-4 branch vertex and all other vertices of degree 2)
into:
- `H1`: bipartite figure-eight thrackles (`G.Colorable 2`, i.e., two even cycles joined at one vertex);
- `H2`: non-bipartite figure-eight thrackles (`¬ G.Colorable 2`, i.e., containing at least one odd cycle).
-/

open OMA.S_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices

namespace OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H1_R1

private lemma five_le_card_of_deg_four {V : Type} [Finite V] {G : SimpleGraph V}
    (hdeg4 : ∃ v, (G.neighborSet v).ncard = 4 ∧ ∀ w, w ≠ v → (G.neighborSet w).ncard = 2) :
    5 ≤ Nat.card V := by
  obtain ⟨v, hv, _⟩ := hdeg4
  have hv_not : v ∉ G.neighborSet v := by simp [SimpleGraph.mem_neighborSet]
  have hins : (insert v (G.neighborSet v)).ncard = (G.neighborSet v).ncard + 1 :=
    Set.ncard_insert_of_notMem hv_not (Set.toFinite _)
  have hle : (insert v (G.neighborSet v)).ncard ≤ (Set.univ : Set V).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_univ] at hle
  omega

/-- Exclude a bipartite figure-eight thrackle core (`G.Colorable 2`, `5 ≤ |V|`). -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsThrackle G → G.Connected →
    5 ≤ Nat.card V → G.Colorable 2 →
    G.edgeSet.ncard = Nat.card V + 1 → (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    (∃ v, (G.neighborSet v).ncard = 4 ∧
      ∀ w, w ≠ v → (G.neighborSet w).ncard = 2) → False

/-- Exclude a non-bipartite figure-eight thrackle core (`¬ G.Colorable 2`, `5 ≤ |V|`). -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsThrackle G → G.Connected →
    5 ≤ Nat.card V → ¬ G.Colorable 2 →
    G.edgeSet.ncard = Nat.card V + 1 → (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    (∃ v, (G.neighborSet v).ncard = 4 ∧
      ∀ w, w ≠ v → (G.neighborSet w).ncard = 2) → False

theorem main :
    H1 → H2 →
      OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1.H1 := by
  intro h1 h2 V _ G hT hconn he hm hdeg4
  have h5 : 5 ≤ Nat.card V := five_le_card_of_deg_four hdeg4
  by_cases hbip : G.Colorable 2
  · exact h1 V G hT hconn h5 hbip he hm hdeg4
  · exact h2 V G hT hconn h5 hbip he hm hdeg4

end OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H1_R1
