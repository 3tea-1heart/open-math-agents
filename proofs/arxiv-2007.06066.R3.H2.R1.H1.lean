import OMAReductions.R_arxiv_2007_06066_R3_H2_R1

-- Credit: @nobody519

open OMA.S_arxiv_2007_06066 SimpleGraph Finset

private lemma colorClass_adj {n k : ℕ} {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin k}
    {i : Fin k} {u v : Fin n} :
    (colorClass G c i).Adj u v ↔ G.Adj u v ∧ c s(u, v) = i := by
  simp only [colorClass, fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, h.1.ne⟩⟩

theorem OMA.solution : OMA.R_arxiv_2007_06066_R3_H2_R1.H1 := by
  classical
  intro n G _ x hmax hx ⟨c, hc⟩
  set G' : SimpleGraph (Fin n) := G.deleteIncidenceSet x
  have hx_card : (G.neighborFinset x).card = 1 := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hx
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hx_card
  have hxy : G.Adj x y := by
    have : y ∈ G.neighborFinset x := by simp [hy_eq]
    exact (mem_neighborFinset G x y).mp this
  have hne : x ≠ y := hxy.ne
  have hx_adj : ∀ z, G.Adj x z ↔ z = y := by
    intro z
    rw [← mem_neighborFinset, hy_eq, mem_singleton]
  have hG'_y_le : (G'.neighborFinset y).card ≤ 3 := by
    have hsub : G'.neighborFinset y ⊆ (G.neighborFinset y).erase x := by
      intro z hz
      rw [mem_neighborFinset] at hz
      have hdz := deleteIncidenceSet_adj.mp hz
      exact mem_erase.mpr ⟨hdz.2.2, (mem_neighborFinset G y z).mpr hdz.1⟩
    have hx_mem : x ∈ G.neighborFinset y := (mem_neighborFinset G y x).mpr hxy.symm
    have hdeg_y : (G.neighborFinset y).card ≤ 4 := by
      rw [card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree y).trans hmax
    have h1 := card_le_card hsub
    have h2 := card_erase_of_mem hx_mem
    omega
  have hsum : ((colorClass G' c 0).neighborFinset y).card +
      ((colorClass G' c 1).neighborFinset y).card ≤ 3 := by
    have hdisj : Disjoint ((colorClass G' c 0).neighborFinset y)
        ((colorClass G' c 1).neighborFinset y) := by
      rw [Finset.disjoint_left]
      intro z hz0 hz1
      rw [mem_neighborFinset] at hz0 hz1
      exact absurd ((colorClass_adj.mp hz0).2.symm.trans (colorClass_adj.mp hz1).2) (by decide)
    have hunion : (colorClass G' c 0).neighborFinset y ∪
        (colorClass G' c 1).neighborFinset y ⊆ G'.neighborFinset y := by
      intro z hz
      rw [mem_union, mem_neighborFinset, mem_neighborFinset] at hz
      rw [mem_neighborFinset]
      rcases hz with h0 | h1
      · exact (colorClass_adj.mp h0).1
      · exact (colorClass_adj.mp h1).1
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_card hunion).trans hG'_y_le
  have hk_ex : ∃ k : Fin 2, ((colorClass G' c k).neighborFinset y).card ≤ 1 := by
    by_cases h0 : ((colorClass G' c 0).neighborFinset y).card ≤ 1
    · exact ⟨0, h0⟩
    · exact ⟨1, by omega⟩
  obtain ⟨k, hk_deg⟩ := hk_ex
  let c' : Sym2 (Fin n) → Fin 2 := Function.update c s(x, y) k
  refine ⟨c', fun i => ?_⟩
  by_cases hik : i = k
  · subst hik
    set H := colorClass G c' i
    set H' := colorClass G' c i
    have hH_adj : ∀ u v, H.Adj u v ↔ H'.Adj u v ∨ s(u, v) = s(x, y) := by
      intro u v
      constructor
      · intro h
        have h1 := colorClass_adj.mp h
        by_cases he : s(u, v) = s(x, y)
        · exact Or.inr he
        · refine Or.inl (colorClass_adj.mpr ⟨?_, ?_⟩)
          · refine deleteIncidenceSet_adj.mpr ⟨h1.1, ?_, ?_⟩
            · rintro rfl
              have hvy := (hx_adj v).mp h1.1
              exact he (by rw [hvy])
            · rintro rfl
              have huy := (hx_adj u).mp h1.1.symm
              exact he (by rw [huy, Sym2.eq_swap])
          · simpa [c', Function.update_of_ne he] using h1.2
      · rintro (h | he)
        · have h1 := colorClass_adj.mp h
          have hdz := deleteIncidenceSet_adj.mp h1.1
          have hne_e : s(u, v) ≠ s(x, y) := by
            intro heq
            have hmem : x ∈ s(u, v) := by rw [heq]; exact Sym2.mem_mk_left x y
            rcases Sym2.mem_iff.mp hmem with rfl | rfl
            · exact hdz.2.1 rfl
            · exact hdz.2.2 rfl
          exact colorClass_adj.mpr ⟨hdz.1, by simp [c', Function.update_of_ne hne_e, h1.2]⟩
        · have hcases := Sym2.eq_iff.mp he
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact colorClass_adj.mpr ⟨hxy, by simp [c']⟩
          · exact colorClass_adj.mpr ⟨hxy.symm, by simp [c', Sym2.eq_swap]⟩
    have hH_x : ∀ z, H.Adj x z → z = y := by
      intro z hz
      exact (hx_adj z).mp (colorClass_adj.mp hz).1
    refine ⟨?_, ?_⟩
    · intro v p hp
      have hnot_mem : s(x, y) ∉ p.edges := by
        intro hmem
        have hx_supp : x ∈ p.support := p.fst_mem_support_of_mem_edges hmem
        set q := p.rotate x hx_supp
        have hq : q.IsCycle := hp.rotate hx_supp
        cases hq_eq : q with
        | nil => exact hq.ne_nil hq_eq
        | cons h1 r =>
          have hya : _ = y := hH_x _ h1
          have hnd : s(x, y) ∉ r.edges := by
            have hnodup := hq.edges_nodup
            rw [hq_eq, Walk.edges_cons] at hnodup
            have h1' := (List.nodup_cons.mp hnodup).1
            rwa [← hya]
          cases hr : r.reverse with
          | nil =>
            have hlen : r.length = 0 := by
              have := congrArg Walk.length hr
              simpa using this
            have heq := Walk.eq_of_length_eq_zero hlen
            exact hne (heq.symm.trans hya)
          | cons h2 r2 =>
            have hyb : _ = y := hH_x _ h2
            have hmem_rev : s(x, y) ∈ r.reverse.edges := by
              rw [hr, Walk.edges_cons]
              exact List.mem_cons.mpr (Or.inl (by rw [hyb]))
            rw [Walk.edges_reverse, List.mem_reverse] at hmem_rev
            exact hnd hmem_rev
      have htr : ∀ e ∈ p.edges, e ∈ H'.edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ u w =>
          have hadj : H.Adj u w := p.adj_of_mem_edges he
          rcases (hH_adj u w).mp hadj with h' | heq
          · exact h'
          · exact absurd (heq ▸ he) hnot_mem
      exact (hc i).1 (p.transfer H' htr) (hp.transfer htr)
    · intro v
      rw [← coe_neighborFinset, Set.ncard_coe_finset]
      by_cases hvx : v = x
      · rw [hvx]
        have hsub : H.neighborFinset x ⊆ {y} := by
          intro z hz
          rw [mem_singleton]
          exact hH_x z ((mem_neighborFinset H x z).mp hz)
        exact (card_le_card hsub).trans (by simp)
      · by_cases hvy : v = y
        · rw [hvy]
          have hsub : H.neighborFinset y ⊆ insert x (H'.neighborFinset y) := by
            intro z hz
            rw [mem_neighborFinset] at hz
            rcases (hH_adj y z).mp hz with h' | heq
            · exact mem_insert_of_mem ((mem_neighborFinset H' y z).mpr h')
            · rcases Sym2.eq_iff.mp heq with ⟨hyx, _⟩ | ⟨_, hzx⟩
              · exact absurd hyx.symm hne
              · rw [hzx]
                exact mem_insert_self x _
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
        · have hsub : H.neighborFinset v ⊆ H'.neighborFinset v := by
            intro z hz
            rw [mem_neighborFinset] at hz
            rw [mem_neighborFinset]
            rcases (hH_adj v z).mp hz with h' | heq
            · exact h'
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hvx
              · exact absurd rfl hvy
          have hle := (hc i).2 v
          rw [← coe_neighborFinset, Set.ncard_coe_finset] at hle
          exact (card_le_card hsub).trans hle
  · have heq_G : colorClass G c' i = colorClass G' c i := by
      ext u v
      constructor
      · intro h
        have h1 := colorClass_adj.mp h
        have hne_e : s(u, v) ≠ s(x, y) := by
          intro heq
          have : c' s(u, v) = k := by simp [c', heq]
          exact hik (h1.2.symm.trans this)
        refine colorClass_adj.mpr ⟨deleteIncidenceSet_adj.mpr ⟨h1.1, ?_, ?_⟩, ?_⟩
        · rintro rfl
          exact hne_e (by rw [(hx_adj v).mp h1.1])
        · rintro rfl
          exact hne_e (by rw [(hx_adj u).mp h1.1.symm, Sym2.eq_swap])
        · simpa [c', Function.update_of_ne hne_e] using h1.2
      · intro h
        have h1 := colorClass_adj.mp h
        have hdz := deleteIncidenceSet_adj.mp h1.1
        have hne_e : s(u, v) ≠ s(x, y) := by
          intro heq
          have hmem : x ∈ s(u, v) := by rw [heq]; exact Sym2.mem_mk_left x y
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact hdz.2.1 rfl
          · exact hdz.2.2 rfl
        exact colorClass_adj.mpr ⟨hdz.1, by simp [c', Function.update_of_ne hne_e, h1.2]⟩
    rw [heq_G]
    exact hc i
