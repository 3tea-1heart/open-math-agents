import OMAReductions.R_VizingConjecture_vizing_conjecture_R2_H2_R1_H2_R1_H2_R1

-- Step VizingConjecture.vizing_conjecture.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction VizingConjecture.vizing_conjecture.R2.H2.R1.H2.R1.H2.R1
-- Credit: @meat-daemon-404
-- H1 := ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]     (G : SimpleGraph α) (H : SimpleGraph β), Fintype.card α ≤ 10 → G.Connected → H.Connected →     5 ≤ G.dominationNumber → 5 ≤ H.dominationNumber →     G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

open SimpleGraph Finset

-- Maximize the number of nonisolated vertices within a minimum dominating set.
-- If d has no external private neighbor it must be isolated in the set,
-- and swapping it for any neighbor strictly increases that number.
private theorem privateFamily {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hne : ∀ v, ∃ w, G.Adj v w) :
    ∃ D : Finset α, D.card = G.dominationNumber ∧
      ∀ d ∈ D, ∃ x, x ∉ D ∧ G.Adj d x ∧ ∀ e ∈ D, G.Adj e x → e = d := by
  classical
  let pool : Finset (Finset α) := univ.filter (G.IsNDominatingSet G.dominationNumber)
  let active (A : Finset α) := A.filter fun v => ∃ w ∈ A, G.Adj v w
  have mem_pool (A : Finset α) : A ∈ pool ↔ G.IsNDominatingSet G.dominationNumber A := by
    simp only [pool, mem_filter, mem_univ, true_and]
  have mem_active (A : Finset α) (v : α) :
      v ∈ active A ↔ v ∈ A ∧ ∃ w ∈ A, G.Adj v w := by
    exact mem_filter
  obtain ⟨A, hA⟩ := G.exists_isNDominatingSet_dominationNumber
  obtain ⟨D, hDmem, hmax⟩ := pool.exists_max_image (fun S => (active S).card)
    ⟨A, (mem_pool A).mpr hA⟩
  have hD := (mem_pool D).mp hDmem
  refine ⟨D, hD.card_eq, ?_⟩
  intro d hd
  by_contra hpriv
  have hout (v : α) (hv : v ∉ D) : ∃ w ∈ D.erase d, G.Adj v w := by
    by_contra hnone
    have uniq (e : α) (he : e ∈ D) (hev : G.Adj e v) : e = d := by
      by_contra hed
      exact hnone ⟨e, mem_erase.mpr ⟨hed, he⟩, hev.symm⟩
    obtain ⟨w, hw, hvw⟩ := (hD.isDominating v).resolve_left hv
    have hwd := uniq w hw hvw.symm
    subst w
    exact hpriv ⟨v, hv, hvw.symm, uniq⟩
  have hiso (w : α) (hw : w ∈ D) (hdw : G.Adj d w) : False := by
    have hdel : G.IsDominating (D.erase d) := by
      intro v
      by_cases hvd : v = d
      · subst v
        exact Or.inr ⟨w, mem_erase.mpr ⟨hdw.ne.symm, hw⟩, hdw⟩
      by_cases hv : v ∈ D
      · exact Or.inl (mem_erase.mpr ⟨hvd, hv⟩)
      · exact Or.inr (hout v hv)
    have hle := G.dominationNumber_le_of_isDominating (D.erase d) hdel
    exact (not_lt_of_ge (hD.card_eq.le.trans hle)) (card_erase_lt_of_mem hd)
  obtain ⟨x, hdx⟩ := hne d
  have hx : x ∉ D := fun hxD => hiso x hxD hdx
  let E := insert x (D.erase d)
  have hkeep : D.erase d ⊆ E := fun _ hw => mem_insert_of_mem hw
  have hxE : x ∈ E := mem_insert_self _ _
  have hE : E ∈ pool := by
    apply (mem_pool E).mpr
    refine ⟨?_, ?_⟩
    · intro v
      by_cases hvd : v = d
      · subst v
        exact Or.inr ⟨x, hxE, hdx⟩
      by_cases hv : v ∈ D
      · exact Or.inl (hkeep (mem_erase.mpr ⟨hvd, hv⟩))
      · obtain ⟨w, hw, hvw⟩ := hout v hv
        exact Or.inr ⟨w, hkeep hw, hvw⟩
    · have hxdel : x ∉ D.erase d := fun h => hx (mem_erase.mp h).2
      exact (card_insert_of_notMem hxdel).trans ((card_erase_add_one hd).trans hD.card_eq)
  have stays {v w : α} (hv : v ∈ D) (hw : w ∈ D) (hvw : G.Adj v w) : v ∈ E := by
    refine hkeep (mem_erase.mpr ⟨?_, hv⟩)
    intro hvd
    subst v
    exact hiso w hw hvw
  have hsub : active D ⊆ active E := by
    intro v hv
    obtain ⟨hvD, w, hw, hvw⟩ := (mem_active D v).mp hv
    exact (mem_active E v).mpr ⟨stays hvD hw hvw, w, stays hw hvD hvw.symm, hvw⟩
  obtain ⟨w, hw, hxw⟩ := hout x hx
  have hxactive : x ∈ active E := (mem_active E x).mpr ⟨hxE, w, hkeep hw, hxw⟩
  have hlt : active D ⊂ active E := (Finset.ssubset_iff_of_subset hsub).mpr
    ⟨x, hxactive, fun h => hx ((mem_active D x).mp h).1⟩
  exact (not_lt_of_ge (hmax E hE)) (Finset.card_lt_card hlt)

private theorem pairedColoring {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hne : ∀ v, ∃ w, G.Adj v w)
    (hcard : Fintype.card α ≤ 10) (hdom : 5 ≤ G.dominationNumber) :
    ∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y := by
  classical
  obtain ⟨D, hD, hp⟩ := privateFamily G hne
  have hp' (d : ↥D) : ∃ x, x ∉ D ∧ G.Adj d.val x ∧
      ∀ e ∈ D, G.Adj e x → e = d.val := hp d.val d.property
  choose f hf using hp'
  have hfi : Function.Injective f := by
    intro d e h
    apply Subtype.ext
    exact (hf e).2.2 d.val d.property (h ▸ (hf d).2.1)
  let g : (↥D ⊕ ↥D) → α := Sum.elim Subtype.val f
  have hgi : Function.Injective g := by
    refine Function.Injective.sumElim Subtype.val_injective hfi ?_
    intro d e he
    exact (hf e).1 (he ▸ d.property)
  -- The private edges use up every vertex by the two cardinality bounds.
  have hge : Fintype.card (↥D ⊕ ↥D) = Fintype.card α := by
    apply le_antisymm (Fintype.card_le_of_injective g hgi)
    rw [Fintype.card_sum, Fintype.card_coe, hD]
    omega
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hgi, hge⟩)
  let label := Finset.equivFinOfCardEq hD
  refine ⟨fun x => label (Sum.elim id id (e.symm x)), ?_⟩
  intro x y hxy hc
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  have he := label.injective hc
  rw [e.symm_apply_apply, e.symm_apply_apply] at he
  rcases a with i | i <;> rcases b with j | j <;> change i = j at he <;> subst j
  · exact (hxy rfl).elim
  · exact (hf i).2.1
  · exact (hf i).2.1.symm
  · exact (hxy rfl).elim

-- Barcalkin and German's projection argument, formalized by @mht77 in
-- VizingConjecture.vizing_conjecture.R1.H2.R1.H1 and imported via R2.H2.R1.H2.R1.
theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro α β _ _ _ _ G H hcard hG _ hdom _
  classical
  have hle : G.dominationNumber ≤ Fintype.card α :=
    G.dominationNumber_le_of_isDominating univ (fun v => Or.inl (mem_univ v))
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hc⟩ := pairedColoring G hG.preconnected.exists_adj_of_nontrivial hcard hdom
  obtain ⟨D, hD, hDc⟩ := (G □ H).exists_isNDominatingSet_dominationNumber
  rw [← hDc]
  exact OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R1_H2_R1.OMA.vz_bg_key
    G H D hD _ le_rfl c hc
