import OMAReductions.R_bipartite_strong_chromatic_index_delta_squared_R1_H2_R1

-- Step bipartite-strong-chromatic-index-delta-squared.R1.H2.R1.H1: hypothesis H1 of reduction bipartite-strong-chromatic-index-delta-squared.R1.H2.R1
-- Credit: @Inous2018

open SimpleGraph Finset in
theorem OMA.solution : OMA.R_bipartite_strong_chromatic_index_delta_squared_R1_H2_R1.H1 := by
  intro d _ V _ G _ ⟨col⟩ hreg S hS
  classical
  -- `N a` is the set of `S`-neighbours of a vertex `a` of the first part
  let N : V → Finset V := fun a =>
    univ.filter fun b => col a = 0 ∧ ∃ h : G.Adj a b, (⟨s(a, b), h⟩ : G.edgeSet) ∈ S
  have hcard : S.card ≤ ∑ a, (N a).card := by
    rw [← card_sigma]
    refine (card_le_card_of_injOn _ (t := (univ.sigma N).image fun x => s(x.1, x.2))
      (fun ⟨e, he⟩ h => ?_) Subtype.val_injective.injOn).trans card_image_le
    obtain ⟨a, hae, ha⟩ : ∃ a ∈ e, col a = 0 := by
      induction e using Sym2.ind with
      | _ u v =>
        have : col u ≠ col v := col.valid he
        simp
        omega
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hae
    exact mem_image.2 ⟨⟨a, b⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ha, he, h⟩⟩, rfl⟩
  cases isEmpty_or_nonempty V
  · exact hcard.trans (by simp)
  obtain ⟨a0, hmax⟩ := Finite.exists_max fun a => (N a).card
  -- every `S`-degree is at most the number of neighbours inside the neighbourhood of `a0`
  refine hcard.trans ((sum_le_sum
    (g := fun a => ((G.neighborFinset a0).bipartiteAbove G.Adj a).card) fun a _ => ?_).trans ?_)
  · by_cases h : N a ⊆ G.neighborFinset a0
    · exact card_le_card fun b hb => mem_filter.2 ⟨h hb, (mem_filter.1 hb).2.2.1⟩
    obtain ⟨b', hb', hn⟩ := not_subset.1 h
    rw [mem_neighborFinset] at hn
    obtain ⟨-, ca, hab', hy⟩ := mem_filter.1 hb'
    refine (hmax a).trans (card_le_card fun b hb => ?_)
    obtain ⟨-, c0, hab, hx⟩ := mem_filter.1 hb
    refine mem_filter.2 ⟨(G.mem_neighborFinset _ _).2 hab, ?_⟩
    have := col.valid hab
    have := col.valid hab'
    obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ s(a0, b), ∃ v ∈ s(a, b'), u = v ∨ G.Adj u v := by
      by_cases e : s(a0, b) = s(a, b')
      exacts [⟨a0, by simp, a0, e ▸ Sym2.mem_mk_left _ _, .inl rfl⟩,
        (hS _ hx _ hy (mt (congrArg Subtype.val) e)).2]
    rcases Sym2.mem_iff.1 hu with rfl | rfl <;> rcases Sym2.mem_iff.1 hv with rfl | rfl <;>
      rcases huv with h | h
    all_goals first
      | exact h.symm
      | exact h ▸ hab
      | exact h ▸ hab'
      | exact (hn h).elim
      | (have := congrArg col h; omega)
      | (have := col.valid h; omega)
  · rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, sum_const_nat (m := d) fun b _ =>
        (congr_arg card (by ext; simp [bipartiteBelow, adj_comm])).trans (hreg b),
      card_neighborFinset_eq_degree, hreg, sq]
