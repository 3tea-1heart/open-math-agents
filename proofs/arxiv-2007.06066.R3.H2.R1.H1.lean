import OMAReductions.R_arxiv_2007_06066_R3_H2_R1

/-!
Extend a 2-linear edge coloring of `G.deleteIncidenceSet x` across a pendant edge `{x, y}`
when `G.maxDegree ≤ 4` and `G.degree x = 1`.

In `K := G.deleteIncidenceSet x`, the unique neighbor `y` of `x` has degree at most 3, so by
pigeonhole some color `i0 : Fin 2` appears on at most 1 edge of `K` incident to `y`. Assigning
`i0` to `s(x, y)` leaves the other color class unchanged, keeps every vertex degree in color `i0`
at most 2, and cannot create a cycle in color `i0` because `x` has degree 1 there.
-/

open OMA.S_arxiv_2007_06066 SimpleGraph

theorem OMA.solution : OMA.R_arxiv_2007_06066_R3_H2_R1.H1 := by
  classical
  intro n G _ x hmax hdeg ⟨c, hc⟩
  have hcard : (G.neighborFinset x).card = 1 := by
    rw [G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard
  have hxy : G.Adj x y := by
    have : y ∈ G.neighborFinset x := by rw [hy_eq]; exact Finset.mem_singleton_self y
    exact (G.mem_neighborFinset x y).mp this
  have huniq : ∀ z, G.Adj x z → z = y := by
    intro z hz
    have : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hz
    rw [hy_eq, Finset.mem_singleton] at this
    exact this
  let K : SimpleGraph (Fin n) := G.deleteIncidenceSet x
  have hKy_le : (K.neighborFinset y).card ≤ 3 := by
    have hsub : K.neighborFinset y ⊆ (G.neighborFinset y).erase x := by
      intro z hz
      rw [mem_neighborFinset] at hz
      rw [Finset.mem_erase, mem_neighborFinset]
      have h' := SimpleGraph.deleteIncidenceSet_adj.mp hz
      exact ⟨h'.2.2, h'.1⟩
    have hx_mem : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
    have h1 : ((G.neighborFinset y).erase x).card = (G.neighborFinset y).card - 1 :=
      Finset.card_erase_of_mem hx_mem
    have h2 : (G.neighborFinset y).card ≤ 4 := by
      rw [G.card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree y).trans hmax
    have h3 : 1 ≤ (G.neighborFinset y).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
    have := Finset.card_le_card hsub
    omega
  let S (i : Fin 2) : Finset (Fin n) := (K.neighborFinset y).filter fun z => c s(y, z) = i
  have hsum : (S 0).card + (S 1).card = (K.neighborFinset y).card := by
    have hdisj : Disjoint (S 0) (S 1) := by
      rw [Finset.disjoint_left]
      intro z hz0 hz1
      simp only [S, Finset.mem_filter] at hz0 hz1
      have : (0 : Fin 2) = 1 := hz0.2.symm.trans hz1.2
      exact Fin.zero_ne_one this
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext z
    simp only [S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases Fin.eq_zero_or_eq_succ (c s(y, z)) with h | ⟨j, h⟩
      · exact Or.inl ⟨hz, h⟩
      · fin_cases j; exact Or.inr ⟨hz, h⟩
  have hcol : ∃ i0 : Fin 2, (S i0).card ≤ 1 := by
    by_contra h
    push Not at h
    have h0 := h 0
    have h1 := h 1
    omega
  obtain ⟨i0, hi0⟩ := hcol
  let c' : Sym2 (Fin n) → Fin 2 := fun e => if e = s(x, y) then i0 else c e
  refine ⟨c', fun i => ?_⟩
  have hK_adj : ∀ (i : Fin 2) (u v : Fin n),
      (colorClass K c i).Adj u v ↔ K.Adj u v ∧ c s(u, v) = i := by
    intro i u v
    simp only [colorClass, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h1.ne⟩⟩
  have hG_adj : ∀ (i : Fin 2) (u v : Fin n),
      (colorClass G c' i).Adj u v ↔ G.Adj u v ∧ c' s(u, v) = i := by
    intro i u v
    simp only [colorClass, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h1.ne⟩⟩
  have hK_eq_G : ∀ u v : Fin n, K.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y) := by
    intro u v
    rw [SimpleGraph.deleteIncidenceSet_adj]
    constructor
    · rintro ⟨huv, hu, hv⟩
      refine ⟨huv, ?_⟩
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu rfl
      · exact hv rfl
    · rintro ⟨huv, hne⟩
      refine ⟨huv, ?_, ?_⟩
      · rintro rfl
        have := huniq v huv
        subst this
        exact hne rfl
      · rintro rfl
        have := huniq u huv.symm
        subst this
        exact hne Sym2.eq_swap
  by_cases hi : i = i0
  · subst hi
    let H := colorClass K c i
    let H' := colorClass G c' i
    have hH'_adj : ∀ u v, H'.Adj u v ↔ H.Adj u v ∨ s(u, v) = s(x, y) := by
      intro u v
      rw [hG_adj, hK_adj, hK_eq_G]
      by_cases heq : s(u, v) = s(x, y)
      · have huv : G.Adj u v := by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy
          · exact hxy.symm
        simp [c', heq, huv]
      · simp [c', heq]
    have hH'_x : ∀ z, H'.Adj x z → z = y := by
      intro z hz
      rw [hH'_adj] at hz
      rcases hz with hz | heq
      · rw [hK_adj, SimpleGraph.deleteIncidenceSet_adj] at hz
        exact absurd rfl hz.1.2.1
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rfl
        · exact absurd h1 hxy.ne
    constructor
    · intro v p hp
      by_cases hx_mem : x ∈ p.support
      · let q := p.rotate x hx_mem
        have hq : q.IsCycle := hp.rotate hx_mem
        have hlen : 3 ≤ q.length := hq.three_le_length
        have h1 : H'.Adj x (q.getVert 1) := by
          have := q.adj_getVert_succ (i := 0) (by omega)
          simpa using this
        have h2 : H'.Adj x (q.getVert (q.length - 1)) := by
          have := q.adj_getVert_succ (i := q.length - 1) (by omega)
          have hlast : q.getVert (q.length - 1 + 1) = x := by
            rw [show q.length - 1 + 1 = q.length by omega, q.getVert_length]
          rw [hlast] at this
          exact this.symm
        have heq1 : q.getVert 1 = y := hH'_x _ h1
        have heq2 : q.getVert (q.length - 1) = y := hH'_x _ h2
        have hnodup := hq.support_nodup
        have hi1 : 0 < q.support.tail.length := by
          simp [q.length_support]; omega
        have hi2 : q.length - 2 < q.support.tail.length := by
          simp [q.length_support]; omega
        have hget1 : q.support.tail[0]'hi1 = y := by
          rw [List.getElem_tail]
          rw [← q.getVert_eq_support_getElem (n := 1) (by omega)]
          exact heq1
        have hget2 : q.support.tail[q.length - 2]'hi2 = y := by
          rw [List.getElem_tail]
          have hstep : q.support[q.length - 2 + 1]'(by rw [q.length_support]; omega) =
              q.support[q.length - 1]'(by rw [q.length_support]; omega) := by
            congr 1; omega
          rw [hstep, ← q.getVert_eq_support_getElem (n := q.length - 1) (by omega)]
          exact heq2
        have hinj : (⟨0, hi1⟩ : Fin q.support.tail.length) = ⟨q.length - 2, hi2⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) (hget1.trans hget2.symm)
        have : (0 : ℕ) = q.length - 2 := congrArg Fin.val hinj
        omega
      · have htrans : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
            have hadj : H'.Adj u v := p.adj_of_mem_edges he
            rw [hH'_adj] at hadj
            rcases hadj with hadj | heq
            · exact hadj
            · exfalso
              have hmem : x ∈ s(u, v) := by
                rw [heq]; simp
              exact hx_mem (p.mem_support_of_mem_edges he hmem)
        let q : H.Walk v v := p.transfer H htrans
        exact (hc i).1 q (hp.transfer htrans)
    · intro v
      by_cases hvx : v = x
      · rw [hvx]
        have hsub : H'.neighborSet x ⊆ {y} := fun z hz => hH'_x z hz
        calc (H'.neighborSet x).ncard
            ≤ ({y} : Set (Fin n)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton y
          _ ≤ 2 := by omega
      · by_cases hvy : v = y
        · rw [hvy]
          have hsub : H'.neighborSet y ⊆ insert x (S i : Set (Fin n)) := by
            intro z hz
            rw [SimpleGraph.mem_neighborSet, hH'_adj] at hz
            rcases hz with hz | heq
            · right
              rw [Finset.mem_coe]
              rw [hK_adj] at hz
              simp only [S, Finset.mem_filter, mem_neighborFinset]
              exact hz
            · left
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, rfl⟩
              · exact absurd h1.symm hxy.ne
              · rfl
          calc (H'.neighborSet y).ncard
              ≤ (insert x (S i : Set (Fin n))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ (S i : Set (Fin n)).ncard + 1 := Set.ncard_insert_le _ _
            _ = (S i).card + 1 := by rw [Set.ncard_coe_finset]
            _ ≤ 2 := by omega
        · have hsub : H'.neighborSet v ⊆ H.neighborSet v := by
            intro z hz
            rw [SimpleGraph.mem_neighborSet, hH'_adj] at hz
            rcases hz with hz | heq
            · exact hz
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 hvx
              · exact absurd h1 hvy
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((hc i).2 v)
  · have heq_graph : colorClass G c' i = colorClass K c i := by
      ext u v
      rw [hG_adj, hK_adj, hK_eq_G]
      by_cases heq : s(u, v) = s(x, y)
      · simp [c', heq, Ne.symm hi]
      · simp [c', heq]
    rw [heq_graph]
    exact hc i
