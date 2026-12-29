import OMAReductions.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R2_H2_R1

/-! A single connected component supplies a uniform cover. -/
namespace OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R2_H2_R1_H2_R1
open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

/-- Restricting a planar drawing to an induced subgraph. -/
def H1 : Prop :=
  ∀ (W : Type) [Finite W] (H : SimpleGraph W) (S : Set W),
    Embeds (X := EuclideanSpace ℝ (Fin 2)) H →
    Embeds (X := EuclideanSpace ℝ (Fin 2)) (H.induce S)

/-- Descent from a connected planar graph with a positive constant sheet count. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), 10 < Nat.card V → G.Connected →
    ∀ (W : Type) [Finite W] (H : SimpleGraph W) (p : W → V) (d : ℕ),
      H.Connected → Embeds (X := EuclideanSpace ℝ (Fin 2)) H →
      (∀ w, Set.BijOn p (H.neighborSet w) (G.neighborSet (p w))) →
      0 < d → (∀ v, Nat.card {w // p w = v} = d) → Embeds (X := ProjectivePlane) G

lemma sheets {V W : Type} [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : W → V) (hp : ∀ w, Set.BijOn p (H.neighborSet w) (G.neighborSet (p w)))
    {u v : V} (h : G.Adj u v) :
    Nat.card {w // p w = u} ≤ Nat.card {w // p w = v} := by
  have lift (x : {w // p w = u}) : ∃ y : {w // p w = v}, H.Adj x.val y.val := by
    have hv : G.Adj (p x.val) v := by rw [x.property]; exact h
    obtain ⟨y, hy, ey⟩ := (hp x.val).surjOn (show v ∈ G.neighborSet (p x.val) from hv)
    exact ⟨⟨y, ey⟩, hy⟩
  choose f hf using lift
  apply Nat.card_le_card_of_injective f
  intro x y eq
  have e := hf x
  rw [eq] at e
  exact Subtype.ext ((hp (f y).val).injOn e.symm (hf y).symm (x.property.trans y.property.symm))

theorem main : H1 → H2 → OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R2_H2_R1.H2 := by
  rintro restrictDrawing descend V _ G size conn ⟨W, fin, H, p, planar, onto, bij⟩
  obtain ⟨v⟩ := conn.nonempty
  obtain ⟨w, _⟩ := onto v
  let C := H.connectedComponentMk w
  let K := H.induce C.supp
  let q := fun x : C.supp => p x.val
  have localB (x : C.supp) : Set.BijOn q (K.neighborSet x) (G.neighborSet (q x)) := by
    refine Set.BijOn.mk ?_ ?_ ?_
    · intro y hy
      exact (bij x.val).mapsTo (show y.val ∈ H.neighborSet x.val from hy)
    · intro y hy z hz he
      exact Subtype.ext ((bij x.val).injOn (show y.val ∈ H.neighborSet x.val from hy)
        (show z.val ∈ H.neighborSet x.val from hz) he)
    · intro t ht
      obtain ⟨y, hy, ey⟩ := (bij x.val).surjOn (show t ∈ G.neighborSet (p x.val) from ht)
      exact ⟨⟨y, C.mem_supp_of_adj_mem_supp x.property hy⟩, hy, ey⟩
  let count := fun u => Nat.card {x // q x = u}
  have constant (u t : V) (walk : G.Walk u t) : count u = count t := by
    induction walk with
    | nil => rfl
    | cons h _ ih =>
      exact (le_antisymm (sheets G K q localB h) (sheets G K q localB h.symm)).trans ih
  let root : C.supp := ⟨w, rfl⟩
  refine descend V G size conn C.supp K q (count (q root))
    C.connected_toSimpleGraph (restrictDrawing W H C.supp planar) localB ?_ ?_
  · exact Nat.card_pos_iff.mpr ⟨⟨⟨root, rfl⟩⟩, inferInstance⟩
  · intro u
    obtain ⟨walk⟩ := conn.preconnected u (q root)
    exact constant u (q root) walk

end OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R2_H2_R1_H2_R1
