import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4_H1_R1_H2_R1

-- Proof of opg-non-edges-vs-feedback-edge-sets-in-digraphs.R4.H1.R1.H2.R1.H1
-- Credit: @andreafulcheri

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs Finset
open scoped Classical

theorem OMA.solution :
    OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4_H1_R1_H2_R1.H1 := by
  intro V _ _ G _ hs S r hr B hbest e he
  set u : V := e.1
  set v : V := e.2
  have he_mem : e ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2 ∧ r p.2 < r p.1) := he
  obtain ⟨heS, huv, hvu_lt⟩ := mem_filter.mp he_mem
  change r v < r u at hvu_lt
  obtain ⟨huS, hvS⟩ := mem_product.mp heS
  have huv_ne : u ≠ v := fun h => by
    have : r v = r u := congrArg r h.symm
    omega
  have hnot_vu : ¬ G.Adj v u := by
    intro hvu
    let c : Fin 2 → V := ![u, v]
    have hrot0 : finRotate 2 0 = 1 := by decide
    have hrot1 : finRotate 2 1 = 0 := by decide
    have hc : IsDirectedCycle G c := by
      refine ⟨by decide, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [c] at hij ⊢
        · exact absurd hij huv_ne
        · exact absurd hij.symm huv_ne
      · intro i
        fin_cases i
        · simpa [c, hrot0] using huv
        · simpa [c, hrot1] using hvu
    exact hs 2 c (by decide) hc
  let A₁ : Finset V := S.filter fun z => r v < r z ∧ r z < r u ∧ G.Adj v z
  let C₁ : Finset V := S.filter fun z => r v < r z ∧ r z < r u ∧ G.Adj z v
  let A₂ : Finset V := S.filter fun z => r v < r z ∧ r z < r u ∧ G.Adj z u
  let C₂ : Finset V := S.filter fun z => r v < r z ∧ r z < r u ∧ G.Adj u z
  -- Perturbation 1: move v immediately after u.
  let t₁ : V → ℕ := fun x => if x = v then 2 * r u + 1 else 2 * r x
  have ht₁_inj : Set.InjOn t₁ (S : Set V) := by
    intro x hx y hy heq
    by_cases hxv : x = v <;> by_cases hyv : y = v <;>
      simp only [t₁, hxv, hyv, ↓reduceIte] at heq
    · rw [hxv, hyv]
    · omega
    · omega
    · exact hr hx hy (by omega)
  have hsub1_gain : B t₁ \ B r ⊆ A₁.image (fun z => (v, z)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
    obtain ⟨hpS, hxy, htlt⟩ := mem_filter.mp hp1
    obtain ⟨hxS, hyS⟩ := mem_product.mp hpS
    have hnot_r : ¬ (r p.2 < r p.1) := fun hlt => hp2 (mem_filter.mpr ⟨hpS, hxy, hlt⟩)
    by_cases hxv : p.1 = v <;> by_cases hyv : p.2 = v
    · simp only [t₁, hxv, hyv, ↓reduceIte] at htlt; omega
    · simp only [t₁, hxv, hyv, ↓reduceIte] at htlt
      have hne_u : p.2 ≠ u := fun h => hnot_vu (by rwa [← hxv, ← h])
      have hlt_u : r p.2 < r u := lt_of_le_of_ne (by omega) (fun h => hne_u (hr hyS huS h))
      have hgt_v : r v < r p.2 := by
        rw [hxv] at hnot_r
        exact lt_of_le_of_ne (by omega) (fun h => hyv (hr hyS hvS h.symm))
      refine mem_image.mpr ⟨p.2, mem_filter.mpr ⟨hyS, hgt_v, hlt_u, ?_⟩, ?_⟩
      · rwa [← hxv]
      · exact Prod.ext hxv.symm rfl
    · simp only [t₁, hxv, hyv, ↓reduceIte] at htlt
      rw [hyv] at hnot_r
      omega
    · simp only [t₁, hxv, hyv, ↓reduceIte] at htlt
      omega
  have hsub1_loss : insert (u, v) (C₁.image (fun z => (z, v))) ⊆ B r \ B t₁ := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp'
    · refine mem_sdiff.mpr ⟨he, fun hmem => ?_⟩
      have htlt := (mem_filter.mp hmem).2.2
      simp only [t₁, huv_ne, ↓reduceIte] at htlt
      omega
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hp'
      obtain ⟨hzS, hvz, hzu, hzv⟩ := mem_filter.mp hz
      have hzv_ne : z ≠ v := fun h => by rw [h] at hvz; omega
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hzS, hvS⟩, hzv, hvz⟩, fun hmem => ?_⟩
      have htlt := (mem_filter.mp hmem).2.2
      simp only [t₁, hzv_ne, ↓reduceIte] at htlt
      omega
  have hnot_uv_C1 : (u, v) ∉ C₁.image (fun z => (z, v)) := by
    intro hmem
    obtain ⟨z, hz, heq⟩ := mem_image.mp hmem
    have hzu : z = u := congrArg Prod.fst heq
    have := (mem_filter.mp hz).2.2.1
    rw [hzu] at this
    omega
  have hineq1 : C₁.card + 1 ≤ A₁.card := by
    have hloss : C₁.card + 1 ≤ (B r \ B t₁).card := by
      have h1 : (insert (u, v) (C₁.image (fun z => (z, v)))).card = C₁.card + 1 := by
        rw [card_insert_of_notMem hnot_uv_C1,
          card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
      rw [← h1]
      exact card_le_card hsub1_loss
    have hgain : (B t₁ \ B r).card ≤ A₁.card := by
      calc (B t₁ \ B r).card ≤ (A₁.image (fun z => (v, z))).card := card_le_card hsub1_gain
        _ = A₁.card := card_image_of_injective _ (fun x y h => congrArg Prod.snd h)
    have hs1 := Finset.card_sdiff_add_card_inter (B r) (B t₁)
    have hs2 := Finset.card_sdiff_add_card_inter (B t₁) (B r)
    rw [Finset.inter_comm (B t₁) (B r)] at hs2
    have hmin := hbest t₁ ht₁_inj
    omega
  -- Perturbation 2: move u immediately before v.
  let t₂ : V → ℕ := fun x => if x = u then 2 * r v else 2 * r x + 1
  have ht₂_inj : Set.InjOn t₂ (S : Set V) := by
    intro x hx y hy heq
    by_cases hxu : x = u <;> by_cases hyu : y = u <;>
      simp only [t₂, hxu, hyu, ↓reduceIte] at heq
    · rw [hxu, hyu]
    · omega
    · omega
    · exact hr hx hy (by omega)
  have hsub2_gain : B t₂ \ B r ⊆ A₂.image (fun z => (z, u)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
    obtain ⟨hpS, hxy, htlt⟩ := mem_filter.mp hp1
    obtain ⟨hxS, hyS⟩ := mem_product.mp hpS
    have hnot_r : ¬ (r p.2 < r p.1) := fun hlt => hp2 (mem_filter.mpr ⟨hpS, hxy, hlt⟩)
    by_cases hxu : p.1 = u <;> by_cases hyu : p.2 = u
    · simp only [t₂, hxu, hyu, ↓reduceIte] at htlt; omega
    · simp only [t₂, hxu, hyu, ↓reduceIte] at htlt
      rw [hxu] at hnot_r
      omega
    · simp only [t₂, hxu, hyu, ↓reduceIte] at htlt
      have hne_v : p.1 ≠ v := fun h => hnot_vu (by rwa [← h, ← hyu])
      have hgt_v : r v < r p.1 := lt_of_le_of_ne (by omega) (fun h => hne_v (hr hxS hvS h.symm))
      have hlt_u : r p.1 < r u := by
        rw [hyu] at hnot_r
        exact lt_of_le_of_ne (by omega) (fun h => hxu (hr hxS huS h))
      refine mem_image.mpr ⟨p.1, mem_filter.mpr ⟨hxS, hgt_v, hlt_u, ?_⟩, ?_⟩
      · rwa [← hyu]
      · exact Prod.ext rfl hyu.symm
    · simp only [t₂, hxu, hyu, ↓reduceIte] at htlt
      omega
  have hsub2_loss : insert (u, v) (C₂.image (fun z => (u, z))) ⊆ B r \ B t₂ := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp'
    · refine mem_sdiff.mpr ⟨he, fun hmem => ?_⟩
      have htlt := (mem_filter.mp hmem).2.2
      simp only [t₂, huv_ne.symm, ↓reduceIte] at htlt
      omega
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hp'
      obtain ⟨hzS, hvz, hzu, huz⟩ := mem_filter.mp hz
      have hzu_ne : z ≠ u := fun h => by rw [h] at hzu; omega
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨huS, hzS⟩, huz, hzu⟩, fun hmem => ?_⟩
      have htlt := (mem_filter.mp hmem).2.2
      simp only [t₂, hzu_ne, ↓reduceIte] at htlt
      omega
  have hnot_uv_C2 : (u, v) ∉ C₂.image (fun z => (u, z)) := by
    intro hmem
    obtain ⟨z, hz, heq⟩ := mem_image.mp hmem
    have hzv : z = v := congrArg Prod.snd heq
    have := (mem_filter.mp hz).2.1
    rw [hzv] at this
    omega
  have hineq2 : C₂.card + 1 ≤ A₂.card := by
    have hloss : C₂.card + 1 ≤ (B r \ B t₂).card := by
      have h1 : (insert (u, v) (C₂.image (fun z => (u, z)))).card = C₂.card + 1 := by
        rw [card_insert_of_notMem hnot_uv_C2,
          card_image_of_injective _ (fun x y h => congrArg Prod.snd h)]
      rw [← h1]
      exact card_le_card hsub2_loss
    have hgain : (B t₂ \ B r).card ≤ A₂.card := by
      calc (B t₂ \ B r).card ≤ (A₂.image (fun z => (z, u))).card := card_le_card hsub2_gain
        _ = A₂.card := card_image_of_injective _ (fun x y h => congrArg Prod.fst h)
    have hs1 := Finset.card_sdiff_add_card_inter (B r) (B t₂)
    have hs2 := Finset.card_sdiff_add_card_inter (B t₂) (B r)
    rw [Finset.inter_comm (B t₂) (B r)] at hs2
    have hmin := hbest t₂ ht₂_inj
    omega
  -- Combine disjoint witness sets inside W.
  let W : Finset (V × V) := (S ×ˢ S).filter fun p => r p.1 < r p.2 ∧ ¬ G.Adj p.2 p.1 ∧
    ((p.1 = e.2 ∧ r p.2 < r e.1 ∧ G.Adj p.2 e.1) ∨
     (p.2 = e.1 ∧ r e.2 < r p.1 ∧ G.Adj e.2 p.1))
  let W₁ : Finset (V × V) := (A₁ \ C₂).image (fun z => (z, u))
  let W₂ : Finset (V × V) := (A₂ \ C₁).image (fun z => (v, z))
  have hW₁_sub : W₁ ⊆ W := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    obtain ⟨hzA, hzC⟩ := mem_sdiff.mp hz
    obtain ⟨hzS, hvz, hzu, hvz_adj⟩ := mem_filter.mp hzA
    have hnot_uz : ¬ G.Adj u z := fun huz => hzC (mem_filter.mpr ⟨hzS, hvz, hzu, huz⟩)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hzS, huS⟩, hzu, hnot_uz, Or.inr ⟨rfl, hvz, hvz_adj⟩⟩
  have hW₂_sub : W₂ ⊆ W := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    obtain ⟨hzA, hzC⟩ := mem_sdiff.mp hz
    obtain ⟨hzS, hvz, hzu, hzu_adj⟩ := mem_filter.mp hzA
    have hnot_zv : ¬ G.Adj z v := fun hzv => hzC (mem_filter.mpr ⟨hzS, hvz, hzu, hzv⟩)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hvS, hzS⟩, hvz, hnot_zv, Or.inl ⟨rfl, hzu, hzu_adj⟩⟩
  have hdisj : Disjoint W₁ W₂ := by
    rw [disjoint_left]
    intro p hp1 hp2
    obtain ⟨z₁, hz1, rfl⟩ := mem_image.mp hp1
    obtain ⟨z₂, _, heq⟩ := mem_image.mp hp2
    have hzv : z₁ = v := (congrArg Prod.fst heq).symm
    have := (mem_filter.mp (mem_sdiff.mp hz1).1).2.1
    rw [hzv] at this
    omega
  have hA₁_le : A₁.card ≤ (A₁ \ C₂).card + C₂.card := by
    calc A₁.card ≤ ((A₁ \ C₂) ∪ C₂).card := card_le_card (fun x hx => by
          by_cases h : x ∈ C₂
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩))
      _ ≤ (A₁ \ C₂).card + C₂.card := card_union_le _ _
  have hA₂_le : A₂.card ≤ (A₂ \ C₁).card + C₁.card := by
    calc A₂.card ≤ ((A₂ \ C₁) ∪ C₁).card := card_le_card (fun x hx => by
          by_cases h : x ∈ C₁
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩))
      _ ≤ (A₂ \ C₁).card + C₁.card := card_union_le _ _
  have hW_card : (A₁ \ C₂).card + (A₂ \ C₁).card ≤ W.card := by
    have hc1 : W₁.card = (A₁ \ C₂).card :=
      card_image_of_injective _ (fun x y h => congrArg Prod.fst h)
    have hc2 : W₂.card = (A₂ \ C₁).card :=
      card_image_of_injective _ (fun x y h => congrArg Prod.snd h)
    calc (A₁ \ C₂).card + (A₂ \ C₁).card = W₁.card + W₂.card := by rw [hc1, hc2]
      _ = (W₁ ∪ W₂).card := (card_union_of_disjoint hdisj).symm
      _ ≤ W.card := card_le_card (union_subset hW₁_sub hW₂_sub)
  change 2 ≤ W.card
  omega
