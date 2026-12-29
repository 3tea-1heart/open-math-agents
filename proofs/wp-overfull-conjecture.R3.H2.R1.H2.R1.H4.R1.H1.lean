import OMAReductions.R_wp_overfull_conjecture_R3_H2_R1_H2_R1_H4_R1

-- Credit: @yi908478-oss
/-!
In this small equality branch n = 3D is even and at most ten. Only D = 0 and
D = 2 occur. We formalize the standard odd-cut argument for a perfect matching
in a positive regular graph using Tutte's theorem. In degree two the remaining
edges give the second color.
-/

namespace EvenPerfect
open SimpleGraph Finset

/-- The odd-cut condition in a positive regular graph implies Tutte's condition.
Count oriented edges from odd components after deleting a set to the deleted set. -/
theorem exists_factor {W : Type*} [Fintype W] [DecidableEq W] (R : SimpleGraph W)
    [DecidableRel R.Adj] (D : ℕ) (hD : 0 < D) (hr : ∀ v, R.degree v = D)
    (hc : ∀ S : Finset W, Odd S.card →
      D ≤ ((S ×ˢ Sᶜ).filter fun p => R.Adj p.1 p.2).card) :
    ∃ M : R.Subgraph, M.IsPerfectMatching := by
  classical
  apply SimpleGraph.tutte.mpr
  intro X
  let H := (⊤ : R.Subgraph).deleteVerts X
  let C := H.coe.oddComponents.toFinset
  let vs (c : H.coe.ConnectedComponent) : Finset W := (Subtype.val '' c.supp).toFinset
  let cut (c : H.coe.ConnectedComponent) :=
    (vs c ×ˢ (vs c)ᶜ).filter fun p => R.Adj p.1 p.2
  let star (v : W) := R.neighborFinset v ×ˢ ({v} : Finset W)
  have lower (c) (hc' : c ∈ C) : D ≤ (cut c).card := by
    apply hc
    have ho : c ∈ H.coe.oddComponents := Set.mem_toFinset.mp hc'
    change Odd c.supp.ncard at ho
    unfold vs
    rwa [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ Subtype.val_injective]
  have sep : (C : Set H.coe.ConnectedComponent).PairwiseDisjoint cut := by
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hm : p.1 ∈ vs c := (mem_product.mp (mem_filter.mp hp).1).1
    have hn : p.1 ∈ vs d := (mem_product.mp (mem_filter.mp hq).1).1
    obtain ⟨x, hx, ex⟩ := Set.mem_toFinset.mp hm
    obtain ⟨y, hy, ey⟩ := Set.mem_toFinset.mp hn
    have he : x = y := Subtype.ext (ex.trans ey.symm)
    exact hcd (ConnectedComponent.eq_of_common_vertex (he ▸ hx) hy)
  have sub : C.biUnion cut ⊆ X.toFinset.biUnion star := by
    intro p hp
    obtain ⟨c, _, hc'⟩ := mem_biUnion.mp hp
    obtain ⟨hp', hadj⟩ := mem_filter.mp hc'
    obtain ⟨hl, hr'⟩ := mem_product.mp hp'
    have n := mem_compl.mp hr'
    have h : p.1 ∈ Subtype.val '' c.supp := Set.mem_toFinset.mp hl
    have hn : p.1 ∉ X := by
      obtain ⟨x, _, hx⟩ := h
      exact hx ▸ x.property.2
    have hy : p.2 ∈ X := by
      by_contra he
      apply n
      apply Set.mem_toFinset.mpr
      exact ConnectedComponent.mem_coe_supp_of_adj (H := H) (c := c) h ⟨by trivial, he⟩
        (Subgraph.deleteVerts_adj.mpr ⟨by trivial, hn, by trivial, he, hadj⟩)
    exact mem_biUnion.mpr ⟨p.2, Set.mem_toFinset.mpr hy, mem_product.mpr
      ⟨(R.mem_neighborFinset _ _).mpr hadj.symm, mem_singleton_self _⟩⟩
  have bound : C.card * D ≤ X.toFinset.card * D := by
    calc
      C.card * D = ∑ _c ∈ C, D := by simp
      _ ≤ ∑ c ∈ C, (cut c).card := Finset.sum_le_sum lower
      _ = (C.biUnion cut).card := (Finset.card_biUnion sep).symm
      _ ≤ (X.toFinset.biUnion star).card := Finset.card_le_card sub
      _ ≤ ∑ v ∈ X.toFinset, (star v).card := Finset.card_biUnion_le
      _ = X.toFinset.card * D := by simp [star, hr]
  intro hviol
  have ht : X.toFinset.card < C.card := by
    change X.ncard < H.coe.oddComponents.ncard at hviol
    rwa [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card'] at hviol
  exact (not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right ht hD)

end EvenPerfect

namespace EvenColor
open SimpleGraph

theorem zero {W : Type} [IsEmpty W] (R : SimpleGraph W) : R.lineGraph.Colorable 0 :=
  Colorable.of_isEmpty 0

theorem two {W : Type} [Fintype W] [DecidableEq W] (R : SimpleGraph W)
    [DecidableRel R.Adj] (hr : ∀ v, R.degree v = 2) (M : R.Subgraph)
    (hm : M.IsPerfectMatching) : R.lineGraph.Colorable 2 := by
  classical
  have cycles : R.IsCycles := by
    intro v _
    rw [← Set.fintypeCard_eq_ncard, R.card_neighborSet_eq_degree, hr]
  refine ⟨Coloring.mk (fun e => if e.val ∈ M.edgeSet then (0 : Fin 2) else 1) ?_⟩
  intro e f h
  obtain ⟨hne, v, he, hf⟩ := lineGraph_adj_iff_exists.mp h
  obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp he
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hf
  have hxy : x ≠ y := by
    intro eq
    apply hne
    exact Subtype.ext (by rw [hx, hy, eq])
  have h₁ : R.Adj v x := R.mem_edgeSet.mp (hx ▸ e.property)
  have h₂ : R.Adj v y := R.mem_edgeSet.mp (hy ▸ f.property)
  rw [hx, hy, Subgraph.mem_edgeSet, Subgraph.mem_edgeSet]
  by_cases a : M.Adj v x
  · have b : ¬ M.Adj v y := fun h' => hxy (hm.1.eq_of_adj_left a h')
    simp [a, b]
  · have b : M.Adj v y := by
      obtain ⟨w, hw, _⟩ := Subgraph.isPerfectMatching_iff.mp hm v
      have hwx : x ≠ w := by rintro rfl; exact a hw
      have hyw : y = w := (cycles.existsUnique_ne_adj h₁).unique ⟨hxy, h₂⟩ ⟨hwx, hw.adj_sub⟩
      exact hyw.symm ▸ hw
    simp [a, b]

end EvenColor

theorem OMA.solution : OMA.R_wp_overfull_conjecture_R3_H2_R1_H2_R1_H4_R1.H1 := by
  intro W _ _ R _ D hsmall _huge heven hcard hreg hodd
  obtain ⟨q, hq⟩ := heven
  have hd : D = 0 ∨ D = 2 := by omega
  rcases hd with rfl | rfl
  · haveI : IsEmpty W := Fintype.card_eq_zero_iff.mp (by omega)
    exact EvenColor.zero R
  · obtain ⟨M, hm⟩ := EvenPerfect.exists_factor R 2 (by decide) hreg hodd
    exact EvenColor.two R hreg M hm
