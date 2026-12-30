import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3_H2_R1
import Mathlib

-- Step WrittenOnTheWallII.GraphConjecture40.conjecture40.R3.H2.R1.H1
-- Credit: @qwe75983 with OpenAI Codex

/-
Delete the two parts of the arc cover, saving one arbitrary cover vertex.
On its side every other surviving vertex can only use the diagonal matching.
A cycle would need two distinct vertices of degree at least two on that side.
-/

open SimpleGraph Finset

namespace CoverForest40

private lemma one_exception {α : Type} (G : SimpleGraph α)
    (side : α → Prop) (special : α → Prop)
    (unique : ∀ x y, special x → special y → x = y)
    (cross : ∀ x y, G.Adj x y → (side x ↔ ¬side y))
    (leaf : ∀ x, side x → ¬special x → ∀ y z, G.Adj x y → G.Adj x z → y = z) :
    G.IsAcyclic := by
  intro u p hp
  have cyc := hp.isCycles_spanningCoe_toSubgraph
  have sub := p.toSubgraph.spanningCoe_le
  have exc {x y : α} (e : p.toSubgraph.spanningCoe.Adj x y) (hx : side x) : special x := by
    by_contra h
    obtain ⟨z, hz, ez⟩ := cyc.other_adj_of_adj e
    exact hz (leaf x hx h y z (sub e) (sub ez))
  have always {x y : α} (e : p.toSubgraph.spanningCoe.Adj x y) : side x := by
    by_contra hx
    obtain ⟨z, hz, ez⟩ := cyc.other_adj_of_adj e
    exact hz (unique y z (exc e.symm ((cross y x (sub e.symm)).mpr hx))
      (exc ez.symm ((cross z x (sub ez.symm)).mpr hx)))
  have e : p.toSubgraph.spanningCoe.Adj u p.snd := p.toSubgraph_adj_snd hp.not_nil
  exact (cross _ _ (sub e)).mp (always e) (always e.symm)

end CoverForest40

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R3_H2_R1.H1 := by
  classical
  intro V _ _ adj r hr h
  obtain ⟨A, B, bound, cover⟩ := h
  let G := SimpleGraph.fromRel (fun x y : V ⊕ V => ∃ u v,
    x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))
  change Fintype.card V + r ≤ G.largestInducedForestSize
  by_cases hv : Fintype.card V = 0
  · omega
  let C := A.disjSum B
  obtain ⟨z, hz⟩ : ∃ z : V ⊕ V, z ∈ C ∨ C = ∅ := by
    by_cases hC : C.Nonempty
    · obtain ⟨w, hw⟩ := hC
      exact ⟨w, Or.inl hw⟩
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
      exact ⟨Sum.inl v, Or.inr (not_nonempty_iff_eq_empty.mp hC)⟩
  let S := (C.erase z)ᶜ
  have size : Fintype.card V + r ≤ S.card := by
    have hc : C.card = A.card + B.card := card_disjSum _ _
    unfold S
    rw [card_compl, Fintype.card_sum]
    by_cases hn : C.Nonempty
    · rw [card_erase_of_mem (hz.resolve_right (nonempty_iff_ne_empty.mp hn))]
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp only [erase_empty, card_empty]
      omega
  have diff (x y : V ⊕ V) (e : G.Adj x y) : x.isLeft ≠ y.isLeft := by
    rcases (fromRel_adj _ _ _).mp e with ⟨_, ⟨u,v,rfl,rfl,_⟩ | ⟨u,v,rfl,rfl,_⟩⟩ <;> simp
  have diag (x y : V ⊕ V) (hx : x ∈ S) (hy : y ∈ S)
      (nx : x ≠ z) (ny : y ≠ z) (e : G.Adj x y) : y = x.swap := by
    have ax : x ∉ C := fun h => mem_compl.mp hx (mem_erase.mpr ⟨nx,h⟩)
    have by' : y ∉ C := fun h => mem_compl.mp hy (mem_erase.mpr ⟨ny,h⟩)
    rcases (fromRel_adj _ _ _).mp e with ⟨_, ⟨u,v,rfl,rfl,h⟩ | ⟨u,v,rfl,rfl,h⟩⟩
    · rcases h with rfl | h
      · rfl
      · simp [C] at ax by'
        exact ((cover u v h).elim ax by').elim
    · rcases h with rfl | h
      · rfl
      · simp [C] at ax by'
        exact ((cover u v h).elim by' ax).elim
  have ac : (G.induce (S : Set (V ⊕ V))).IsAcyclic := by
    apply CoverForest40.one_exception _ (fun x => x.val.isLeft = z.isLeft) (fun x => x.val = z)
    · exact fun _ _ hx hy => Subtype.ext (hx.trans hy.symm)
    · intro x y e
      have h := diff x y e
      change x.val.isLeft = z.isLeft ↔ y.val.isLeft ≠ z.isLeft
      revert h
      cases x.val.isLeft <;> cases y.val.isLeft <;> cases z.isLeft <;> decide
    · intro x hx nx y w ey ew
      have other (t : ↥(S : Set (V ⊕ V))) (et : G.Adj x t) : t.val ≠ z := by
        intro h
        exact diff x t et (hx.trans (congrArg Sum.isLeft h.symm))
      exact Subtype.ext ((diag x y x.property y.property nx (other y ey) ey).trans
        (diag x w x.property w.property nx (other w ew) ew).symm)
  apply size.trans
  unfold SimpleGraph.largestInducedForestSize
  refine le_csSup ?_ ⟨S, ac, rfl⟩
  exact ⟨Fintype.card (V ⊕ V), by rintro n ⟨T, _, rfl⟩; exact card_le_univ T⟩
