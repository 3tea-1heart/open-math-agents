import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1`

Exports the shared `n_4 = 5, 2 <= n_3 <= 4, k = 7` helper lemmas (`E19L1H1H1`) and splits
`L1.R1.H1.R1.H1` into 4 clean subcases:
- `H1`: `7 <= |L_3| <= 8` (`n_3 in {2, 3}`, so `|Heavy| <= 1`),
- `H2`: `|L_3| = 9` (`n_3 = 4`) and `|P*| <= 6`,
- `H3`: `|L_3| = 9` (`n_3 = 4`) and `|P*| = 7`,
- `H4`: `|L_3| = 9` (`n_3 = 4`) and `8 <= |P*|`.
-/

section

namespace E19L1H1H1

open Finset E19H43Core E19L1H1Core
open scoped Classical

-- Section 1: Maximal-extension star closer on P* = {v : 2*d4 v + d3 v <= 3}
set_option maxHeartbeats 1200000 in
lemma close_of_star_precover_k7 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (I : Finset (Fin 13)) (center : Fin 13) (F : Finset (Fin 13))
    (hF_sub : F ⊆ insert center I)
    (hI_q : ∀ v ∈ I, 2 ≤ 2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ v ∈ b).card)
    (hI_indep : ∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ I))
    (N0 : Fin 7 → Finset (Finset (Fin 13)))
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disj : ∀ A e, e ∈ N0 (c3 A) → Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (hN0_F : ∀ v ∈ F, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hN0_P : ∀ v : Fin 13,
      2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3 →
      v ∉ F →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) :
    False := by
  let L2 := L.filter fun e => e.card = 2
  let L3 := L.filter fun b => 3 ≤ b.card
  let d4 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let d2 : Fin 13 → ℕ := fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let Pstar : Finset (Fin 13) := univ.filter fun v => 2 * d4 v + d3 v ≤ 3
  let rem : (Fin 7 → Finset (Finset (Fin 13))) → Fin 13 → ℕ := fun N v =>
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  let Valid : (Fin 7 → Finset (Finset (Fin 13))) → Prop := fun N =>
    (∀ c, N c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (∀ v ∈ Pstar, rem N v ≤ rem N0 v)
  have hN0V : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disj, hN0_pdisj, fun _ _ => le_rfl⟩
  have hcard_le78 : ∀ N : Fin 7 → Finset (Finset (Fin 13)), Valid N → (Finset.univ.biUnion N).card ≤ L2.card :=
    fun N hNV => card_le_card (biUnion_subset.mpr fun c _ => hNV.1 c)
  have hex_k : ∃ k : ℕ, ∃ N, Valid N ∧ L2.card - (Finset.univ.biUnion N).card = k :=
    ⟨L2.card - (Finset.univ.biUnion N0).card, N0, hN0V, rfl⟩
  obtain ⟨N, hNV, hNmin_eq⟩ := Nat.find_spec hex_k
  have hNmax : ∀ N', Valid N' → (Finset.univ.biUnion N').card ≤ (Finset.univ.biUnion N).card := fun N' hN' => by
    have h1 : L2.card - (Finset.univ.biUnion N).card ≤ L2.card - (Finset.univ.biUnion N').card := by
      rw [hNmin_eq]; exact Nat.find_min' hex_k ⟨N', hN', rfl⟩
    have h2 := hcard_le78 N hNV
    have h3 := hcard_le78 N' hN'
    omega
  obtain ⟨hNsub, hNmatch, hNdisj, hNpdisj, hNrem⟩ := hNV
  have hdeg12 : ∀ v : Fin 13, d2 v + 3 * d4 v + 2 * d3 v = 12 := fun v =>
    deg_eq_12_gen L hsize hlin hcov hb4 v
  have hrem_le6 : ∀ v : Fin 13, rem N v ≤ 6 := fun v => by
    by_cases hvP : v ∈ Pstar
    · have h1 := hNrem v hvP
      by_cases hvF : v ∈ F
      · have h2 : rem N0 v ≤ 6 := hN0_F v hvF; omega
      · have h2 : rem N0 v ≤ 5 := hN0_P v (mem_filter.mp hvP).2 hvF; omega
    · have hq4 : 4 ≤ 2 * d4 v + d3 v := by
        by_contra hlt; exact hvP (mem_filter.mpr ⟨mem_univ v, by omega⟩)
      have h12 := hdeg12 v
      have hle : rem N v ≤ d2 v := card_le_card sdiff_subset
      omega
  -- For any v with rem N v = 6, the set of colors blocked at v has size <= 6 - (2*d4 v + d3 v)!
  let blocked : Fin 13 → Finset (Fin 7) := fun v =>
    (univ.filter fun c : Fin 7 =>
      (∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∨ (∃ e ∈ N c, v ∈ e))
  have hblocked_card : ∀ v : Fin 13, rem N v = 6 → (blocked v).card ≤ 6 - (2 * d4 v + d3 v) := fun v hrem6 => by
    let C1 : Finset (Fin 7) := (L3.attach.filter fun A => v ∈ A.1).image c3
    let C2 : Finset (Fin 7) := univ.filter fun c : Fin 7 => ∃ e ∈ N c, v ∈ e
    have hsub : blocked v ⊆ C1 ∪ C2 := fun c hc => by
      rcases (mem_filter.mp hc).2 with ⟨A, rfl, hvA⟩ | h2
      · exact mem_union_left _ (mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA⟩, rfl⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, h2⟩)
    have hC1_le : C1.card ≤ d4 v + d3 v := by
      have h1 : C1.card ≤ (L3.attach.filter fun A => v ∈ A.1).card := card_image_le
      have h2 : (L3.attach.filter fun A => v ∈ A.1).card = (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card :=
        card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, (mem_filter.mp hA).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩⟩,
            mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2.2⟩, rfl⟩)
      have h3 : (L.filter fun b => 3 ≤ b.card ∧ v ∈ b) =
          (L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
        ext b; simp only [mem_filter, mem_union]; constructor
        · rintro ⟨hbL, hb3, hvb⟩; have := hb4 b hbL
          by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
        · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨hbL, by omega, hvb⟩
      have hd : Disjoint (L.filter fun b => b.card = 4 ∧ v ∈ b) (L.filter fun b => b.card = 3 ∧ v ∈ b) :=
        disjoint_left.mpr fun b h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
      rw [h2, h3, card_union_of_disjoint hd] at h1; exact h1
    have hC2_le : C2.card ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let f : {c : Fin 7 // c ∈ C2} →
          {e : Finset (Fin 13) // e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N} := fun x =>
        let h := (mem_filter.mp x.2).2
        let e := h.choose
        let heN : e ∈ N x.1 := h.choose_spec.1
        let hve : v ∈ e := h.choose_spec.2
        ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hNsub x.1 heN)).1, (mem_filter.mp (hNsub x.1 heN)).2, hve⟩,
          mem_biUnion.mpr ⟨x.1, mem_univ _, heN⟩⟩⟩
      have hfinj : Function.Injective f := fun x y hxy => by
        by_contra hne
        have hne1 : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
        have heq : (f x).1 = (f y).1 := congrArg Subtype.val hxy
        have hxe : (f x).1 ∈ N x.1 := (mem_filter.mp x.2).2.choose_spec.1
        have hye : (f y).1 ∈ N y.1 := (mem_filter.mp y.2).2.choose_spec.1
        exact disjoint_left.mp (hNpdisj x.1 y.1 hne1) hxe (heq ▸ hye)
      have hle := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_coe, Fintype.card_coe] at hle; exact hle
    have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
    have h12 := hdeg12 v
    have hcu := (card_le_card hsub).trans (card_union_le C1 C2)
    change rem N v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = d2 v at hsp
    omega
  -- No uncovered L2-edge {x, y} can exist between two vertices with rem = 6 and q(x) + q(y) >= 6!
  have hno_edge_q6 : ∀ x y : Fin 13, x ≠ y → rem N x = 6 → rem N y = 6 →
      6 ≤ (2 * d4 x + d3 x) + (2 * d4 y + d3 y) →
      ({x, y} : Finset (Fin 13)) ∉ L2 \ Finset.univ.biUnion N := fun x y hxy hrx hry hq6 he => by
    have hbu : (blocked x ∪ blocked y).card ≤ 6 := by
      have h1 := hblocked_card x hrx
      have h2 := hblocked_card y hry
      have h3 := card_union_le (blocked x) (blocked y)
      omega
    have hlt7 : (blocked x ∪ blocked y).card < (univ : Finset (Fin 7)).card := by
      rw [card_univ, Fintype.card_fin]; omega
    obtain ⟨c0, _, hc0_not⟩ := exists_mem_notMem_of_card_lt_card hlt7
    have hx_nb : c0 ∉ blocked x := fun h => hc0_not (mem_union_left _ h)
    have hy_nb : c0 ∉ blocked y := fun h => hc0_not (mem_union_right _ h)
    let e0 : Finset (Fin 13) := {x, y}
    obtain ⟨heL2, heNotU⟩ := mem_sdiff.mp he
    let N' : Fin 7 → Finset (Finset (Fin 13)) := fun c => if c = c0 then insert e0 (N c0) else N c
    have hN'V : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs with h
        · exact insert_subset heL2 (hNsub c0)
        · exact hNsub c
      · intro c e₁ h1 e₂ h2 hne
        dsimp only [N'] at h1 h2; split_ifs at h1 h2 with hc
        · have he0_disj : ∀ e ∈ N c0, Disjoint e0 e := fun e heN => disjoint_left.mpr fun z hz1 hz2 => by
            rcases mem_insert.mp hz1 with rfl | hz'
            · exact hx_nb (mem_filter.mpr ⟨mem_univ c0, Or.inr ⟨e, heN, hz2⟩⟩)
            · exact hy_nb (mem_filter.mpr ⟨mem_univ c0, Or.inr ⟨e, heN, (mem_singleton.mp hz') ▸ hz2⟩⟩)
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact he0_disj e₂ h2'
          · exact (he0_disj e₁ h1').symm
          · exact hNmatch c0 e₁ h1' e₂ h2' hne
        · exact hNmatch c e₁ h1 e₂ h2 hne
      · intro A e heA
        dsimp only [N'] at heA; split_ifs at heA with hc
        · rcases mem_insert.mp heA with rfl | he'
          · exact disjoint_left.mpr fun z hzA hze0 => by
              rcases mem_insert.mp hze0 with rfl | hz'
              · exact hx_nb (mem_filter.mpr ⟨mem_univ c0, Or.inl ⟨A, hc, hzA⟩⟩)
              · exact hy_nb (mem_filter.mpr ⟨mem_univ c0, Or.inl ⟨A, hc, (mem_singleton.mp hz') ▸ hzA⟩⟩)
          · exact hNdisj A e (hc ▸ he')
        · exact hNdisj A e heA
      · intro c₁ c₂ hne; dsimp only [N']; split_ifs with h1 h2 h3
        · exact absurd (h1.trans h2.symm) hne
        · refine disjoint_left.mpr fun e he1 he2 => ?_
          rcases mem_insert.mp he1 with rfl | he1'
          · exact heNotU (mem_biUnion.mpr ⟨c₂, mem_univ _, he2⟩)
          · exact disjoint_left.mp (hNpdisj c0 c₂ (h1 ▸ hne)) he1' he2
        · refine disjoint_left.mpr fun e he1 he2 => ?_
          rcases mem_insert.mp he2 with rfl | he2'
          · exact heNotU (mem_biUnion.mpr ⟨c₁, mem_univ _, he1⟩)
          · exact disjoint_left.mp (hNpdisj c₁ c0 (h3 ▸ hne)) he1 he2'
        · exact hNpdisj c₁ c₂ hne
      · intro v hvP
        have hsub_bi : Finset.univ.biUnion N ⊆ Finset.univ.biUnion N' := fun e heU => by
          obtain ⟨c, _, hec⟩ := mem_biUnion.mp heU
          refine mem_biUnion.mpr ⟨c, mem_univ _, ?_⟩
          dsimp only [N']; split_ifs with h; exact mem_insert_of_mem (h ▸ hec); exact hec
        exact (card_le_card (sdiff_subset_sdiff subset_rfl hsub_bi)).trans (hNrem v hvP)
    have hbi_eq : Finset.univ.biUnion N' = insert e0 (Finset.univ.biUnion N) := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨c, hc⟩; dsimp only [N'] at hc; split_ifs at hc with h
        · rcases mem_insert.mp hc with rfl | hc'
          · exact Or.inl rfl
          · exact Or.inr ⟨c0, hc'⟩
        · exact Or.inr ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by dsimp only [N']; rw [if_pos rfl]; exact mem_insert_self _ _⟩
        · exact ⟨c, by dsimp only [N']; split_ifs with h; exact mem_insert_of_mem (h ▸ hc); exact hc⟩
    have hle := hNmax N' hN'V
    rw [hbi_eq, card_insert_of_notMem heNotU] at hle; omega
  -- Now contradict hMcore using star structure T ⊆ insert center J!
  obtain ⟨M, hMsub, _, _, hMno⟩ := hMcore
  refine hMno ⟨7, c3, N, hc3, hNmatch, hNdisj, ?_, ?_⟩
  · intro v
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
      sdiff_subset_sdiff (fun e he => mem_filter.mpr ⟨hMsub (mem_filter.mp he).1, (mem_filter.mp he).2⟩) subset_rfl
    have hc := card_le_card hsub
    have h6 := hrem_le6 v; dsimp only [rem] at h6; omega
  · intro B hBsub hBne
    -- Every v ∈ B has rem N v = 6, hence v ∈ F ∪ (univ \ Pstar) ⊆ insert center (I ∪ (univ \ Pstar))!
    have hB_rem6 : ∀ v ∈ B, rem N v = 6 := fun v hvB => by
      have hM6 := (mem_filter.mp (hBsub hvB)).2
      have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
        sdiff_subset_sdiff (fun e he => mem_filter.mpr ⟨hMsub (mem_filter.mp he).1, (mem_filter.mp he).2⟩) subset_rfl
      have hc := card_le_card hsub
      have h6 := hrem_le6 v; dsimp only [rem] at h6 ⊢; omega
    let J : Finset (Fin 13) := I ∪ (univ \ Pstar)
    have hB_in : B ⊆ insert center J := fun v hvB => by
      by_cases hvP : v ∈ Pstar
      · have hvF : v ∈ F := by
          by_contra hvnF
          have h1 := hNrem v hvP
          have h2 : rem N0 v ≤ 5 := hN0_P v (mem_filter.mp hvP).2 hvnF
          have h3 := hB_rem6 v hvB; omega
        rcases mem_insert.mp (hF_sub hvF) with rfl | hvI
        · exact mem_insert_self v J
        · exact mem_insert_of_mem (mem_union_left _ hvI)
      · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ v, hvP⟩))
    have hJ_noedge : ∀ e ∈ (M.filter fun e => e.card = 2) \ Finset.univ.biUnion N, e ⊆ B → ¬ (e ⊆ J) := by
      intro e heM heB heJ
      obtain ⟨heM2, heNotU⟩ := mem_sdiff.mp heM
      have heL2 : e ∈ L2 := mem_filter.mpr ⟨hMsub (mem_filter.mp heM2).1, (mem_filter.mp heM2).2⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_filter.mp heM2).2
      have hxB : x ∈ B := heB (mem_insert_self x {y})
      have hyB : y ∈ B := heB (mem_insert_of_mem (mem_singleton_self y))
      have hxJ : x ∈ J := heJ (mem_insert_self x {y})
      have hyJ : y ∈ J := heJ (mem_insert_of_mem (mem_singleton_self y))
      by_cases hxI : x ∈ I
      · by_cases hyI : y ∈ I
        · exact hI_indep {x, y} heL2 (insert_subset hxI (singleton_subset_iff.mpr hyI))
        · have hyP : y ∉ Pstar := by
            rcases mem_union.mp hyJ with h | h; exact absurd h hyI; exact (mem_sdiff.mp h).2
          have hqx : 2 ≤ 2 * d4 x + d3 x := hI_q x hxI
          have hqy : 4 ≤ 2 * d4 y + d3 y := by by_contra hlt; exact hyP (mem_filter.mpr ⟨mem_univ y, by omega⟩)
          exact hno_edge_q6 x y hxy (hB_rem6 x hxB) (hB_rem6 y hyB) (by omega) (mem_sdiff.mpr ⟨heL2, heNotU⟩)
      · have hxP : x ∉ Pstar := by
          rcases mem_union.mp hxJ with h | h; exact absurd h hxI; exact (mem_sdiff.mp h).2
        have hqx : 4 ≤ 2 * d4 x + d3 x := by by_contra hlt; exact hxP (mem_filter.mpr ⟨mem_univ x, by omega⟩)
        have hqy : 2 ≤ 2 * d4 y + d3 y := by
          rcases mem_union.mp hyJ with hyI | hyQ
          · exact hI_q y hyI
          · have hyP : y ∉ Pstar := (mem_sdiff.mp hyQ).2
            by_contra hlt; exact hyP (mem_filter.mpr ⟨mem_univ y, by omega⟩)
        exact hno_edge_q6 x y hxy (hB_rem6 x hxB) (hB_rem6 y hyB) (by omega) (mem_sdiff.mpr ⟨heL2, heNotU⟩)
    -- Now B ⊆ insert center J and no remaining M-edge inside B lies inside J => star acyclic!
    by_cases hBJ : (B.erase center).Nonempty
    · obtain ⟨x, hx⟩ := hBJ
      have hxc : x ≠ center := (mem_erase.mp hx).1
      have hxB : x ∈ B := mem_of_mem_erase hx
      have hxJ : x ∈ J := by
        rcases mem_insert.mp (hB_in hxB) with rfl | h
        · exact absurd rfl hxc
        · exact h
      refine ⟨x, hxB, ?_⟩
      have hsub_s : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, center}} := fun e he => by
        obtain ⟨heM, hxe, heB⟩ := mem_filter.mp he
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heM).1).2
        have hce : center ∈ e := by
          by_contra hcn
          refine hJ_noedge e heM heB fun z hz => ?_
          rcases mem_insert.mp (hB_in (heB hz)) with rfl | hzJ
          · exact absurd hz hcn
          · exact hzJ
        exact mem_singleton.mpr (eq_of_subset_of_card_le
          (insert_subset hxe (singleton_subset_iff.mpr hce)) (by rw [card_pair hxc, he2])).symm
      exact (card_le_card hsub_s).trans (by simp)
    · obtain ⟨x, hxB⟩ := hBne
      have hxc : x = center := by
        by_contra hne; exact hBJ ⟨x, mem_erase.mpr ⟨hne, hxB⟩⟩
      have hB1 : B.card ≤ 1 := by
        have hsub : B ⊆ {center} := fun z hz => by
          by_contra hne; exact hBJ ⟨z, mem_erase.mpr ⟨mem_singleton.not.mp hne, hz⟩⟩
        exact (card_le_card hsub).trans (by simp)
      refine ⟨x, hxB, ?_⟩
      have h0 : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
        have hc := (card_le_card (mem_filter.mp he).2.2).trans hB1; omega
      omega

-- Section 2: Star forest F ⊆ P* and convex sumW <= 51/52 bound
lemma exists_star_F (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hPne : (univ.filter fun v : Fin 13 =>
      2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3).Nonempty) :
    let d4 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
    let d3 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let d2 : Fin 13 → ℕ := fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let Pstar : Finset (Fin 13) := univ.filter fun v => 2 * d4 v + d3 v ≤ 3
    ∃ (s center : Fin 13) (I F : Finset (Fin 13)),
      s ∈ F ∧ F ⊆ Pstar ∧ F ⊆ insert center I ∧
      (∀ v ∈ I, 2 ≤ 2 * d4 v + d3 v) ∧
      (∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ I)) ∧
      (∀ v ∈ Pstar, d2 v ≤ d2 s) ∧
      (4 ≤ Pstar.card → 2 ≤ F.card) ∧
      (∀ b ∈ L.filter fun b => b.card = 4, (b ∩ Pstar).card ≤ F.card) ∧
      (∀ b ∈ L.filter fun b => b.card = 4, 2 ≤ (b ∩ Pstar).card →
        F.card = Pstar.card ∨ (b ∩ Pstar).card + 1 ≤ F.card) := by
  intro d4 d3 d2 Pstar
  let L4 := L.filter fun b => b.card = 4
  obtain ⟨s, hsP, hsmax⟩ := Finset.exists_max_image Pstar d2 hPne
  by_cases hex2 : (L4.filter fun b => 2 ≤ (b ∩ Pstar).card).Nonempty
  · obtain ⟨bm, hbmF, hbmMax⟩ := Finset.exists_max_image (L4.filter fun b => 2 ≤ (b ∩ Pstar).card)
      (fun b => (b ∩ Pstar).card) hex2
    obtain ⟨hbmL4, hbm2⟩ := mem_filter.mp hbmF
    obtain ⟨hbmL, hbm4⟩ := mem_filter.mp hbmL4
    have hI_q : ∀ v ∈ bm ∩ Pstar, 2 ≤ 2 * d4 v + d3 v := fun v hv => by
      have hd4 : 1 ≤ d4 v := card_pos.mpr ⟨bm, mem_filter.mpr ⟨hbmL, hbm4, (mem_inter.mp hv).1⟩⟩
      omega
    have hI_indep : ∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ bm ∩ Pstar) := fun e he hsub => by
      have heL := (mem_filter.mp he).1; have he2 := (mem_filter.mp he).2
      have hne : e ≠ bm := fun h => by subst h; omega
      have h2le : 2 ≤ (e ∩ bm).card := he2 ▸ card_le_card (fun x hx => mem_inter.mpr ⟨hx, (mem_inter.mp (hsub hx)).1⟩)
      have := hlin e heL bm hbmL hne; omega
    by_cases hsbm : s ∈ bm
    · by_cases hsubP : Pstar ⊆ bm ∩ Pstar
      · refine ⟨s, s, bm ∩ Pstar, bm ∩ Pstar, mem_inter.mpr ⟨hsbm, hsP⟩, inter_subset_right,
          subset_insert s _, hI_q, hI_indep, hsmax, fun _ => by omega,
          fun b _ => card_le_card (inter_subset_right.trans hsubP),
          fun _ _ _ => Or.inl (congrArg Finset.card (eq_of_subset_of_card_le inter_subset_right (card_le_card hsubP)))⟩
      · obtain ⟨u, huP, hun⟩ := not_subset.mp hsubP
        let F := insert u (bm ∩ Pstar)
        have hFc : F.card = (bm ∩ Pstar).card + 1 := card_insert_of_notMem hun
        refine ⟨s, u, bm ∩ Pstar, F, mem_insert_of_mem (mem_inter.mpr ⟨hsbm, hsP⟩),
          insert_subset huP inter_subset_right, subset_rfl, hI_q, hI_indep, hsmax, fun _ => by omega, ?_, ?_⟩
        · intro b hbL4
          by_cases hb2 : 2 ≤ (b ∩ Pstar).card
          · have := hbmMax b (mem_filter.mpr ⟨hbL4, hb2⟩); omega
          · omega
        · intro b hbL4 hb2
          have := hbmMax b (mem_filter.mpr ⟨hbL4, hb2⟩); exact Or.inr (by omega)
    · let F := insert s (bm ∩ Pstar)
      have hs_not : s ∉ bm ∩ Pstar := fun h => hsbm (mem_inter.mp h).1
      have hFc : F.card = (bm ∩ Pstar).card + 1 := card_insert_of_notMem hs_not
      refine ⟨s, s, bm ∩ Pstar, F, mem_insert_self s _, insert_subset hsP inter_subset_right,
        subset_rfl, hI_q, hI_indep, hsmax, fun _ => by omega, ?_, ?_⟩
      · intro b hbL4
        by_cases hb2 : 2 ≤ (b ∩ Pstar).card
        · have := hbmMax b (mem_filter.mpr ⟨hbL4, hb2⟩); omega
        · omega
      · intro b hbL4 hb2
        have := hbmMax b (mem_filter.mpr ⟨hbL4, hb2⟩); exact Or.inr (by omega)
  · rw [not_nonempty_iff_eq_empty] at hex2
    have hall1 : ∀ b ∈ L4, (b ∩ Pstar).card ≤ 1 := fun b hb => by
      by_contra hgt
      have : b ∈ L4.filter fun b => 2 ≤ (b ∩ Pstar).card := mem_filter.mpr ⟨hb, by omega⟩
      rw [hex2] at this; exact notMem_empty b this
    by_cases hexq2 : ((Pstar.erase s).filter fun u => 2 ≤ 2 * d4 u + d3 u).Nonempty
    · obtain ⟨u, hu⟩ := hexq2
      obtain ⟨huEr, huq2⟩ := mem_filter.mp hu
      have hsu : s ≠ u := (mem_erase.mp huEr).1.symm
      have huP : u ∈ Pstar := mem_of_mem_erase huEr
      have hI_indep : ∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ {u}) := fun e he hsub => by
        have hc := card_le_card hsub; rw [(mem_filter.mp he).2, card_singleton] at hc; omega
      refine ⟨s, s, {u}, {s, u}, mem_insert_self s {u}, insert_subset hsP (singleton_subset_iff.mpr huP),
        subset_rfl, fun v hv => (mem_singleton.mp hv) ▸ huq2, hI_indep, hsmax,
        fun _ => by rw [card_pair hsu],
        fun b hb => by have := hall1 b hb; rw [card_pair hsu]; omega,
        fun b hb hb2 => by have := hall1 b hb; omega⟩
    · -- No u in Pstar.erase s has q(u) >= 2 => every u in Pstar.erase s has d4 u = 0 => |Pstar| <= 3!
      rw [not_nonempty_iff_eq_empty] at hexq2
      have hP_le3 : Pstar.card ≤ 3 := by
        obtain ⟨hmag1, hmag2⟩ := magic_w0_w1_bound L hsize hlin hcov hb4
        let W0 := univ.filter fun v : Fin 13 => d4 v = 0
        have hW0_le3 : W0.card ≤ 3 := by
          change 6 * W0.card + 2 * _ + 2 * _ + 16 * L4.card = 78 + _ at hmag1
          change _ ≤ L4.card * (L4.card - 1) at hmag2
          have hL4_5 : L4.card = 5 := hn4
          rw [hL4_5] at hmag1 hmag2; omega
        have hsub : Pstar.erase s ⊆ W0 := fun u hu => by
          have hq1 : 2 * d4 u + d3 u ≤ 1 := by
            by_contra hgt
            have : u ∈ (Pstar.erase s).filter fun u => 2 ≤ 2 * d4 u + d3 u := mem_filter.mpr ⟨hu, by omega⟩
            rw [hexq2] at this; exact notMem_empty u this
          exact mem_filter.mpr ⟨mem_univ u, by omega⟩
        have hcs := card_erase_add_one hsP
        have hle := card_le_card hsub
        by_cases hs0 : d4 s = 0
        · have hsub2 : Pstar ⊆ W0 := fun u hu => by
            by_cases hus : u = s
            · exact hus ▸ mem_filter.mpr ⟨mem_univ s, hs0⟩
            · exact hsub (mem_erase.mpr ⟨hus, hu⟩)
          exact (card_le_card hsub2).trans hW0_le3
        · -- d4 s >= 1, so s ∈ W1 and 3*W0 + W1 <= 9 => W0 <= 2 => |Pstar| <= 3!
          have hs1 : d4 s = 1 := by have := (mem_filter.mp hsP).2; omega
          let W1 := univ.filter fun v : Fin 13 => d4 v = 1
          have hW1_1 : 1 ≤ W1.card := card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, hs1⟩⟩
          change 6 * W0.card + 2 * W1.card + 2 * _ + 16 * L4.card = 78 + _ at hmag1
          change _ ≤ L4.card * (L4.card - 1) at hmag2
          have hL4_5 : L4.card = 5 := hn4
          rw [hL4_5] at hmag1 hmag2; omega
      have hI_indep : ∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ ∅) := fun e he hsub => by
        have hc := card_le_card hsub; rw [(mem_filter.mp he).2, card_empty] at hc; omega
      refine ⟨s, s, ∅, {s}, mem_singleton_self s, singleton_subset_iff.mpr hsP,
        subset_rfl, fun _ h => absurd h (notMem_empty _), hI_indep, hsmax,
        fun h => by omega,
        fun b hb => by have := hall1 b hb; rw [card_singleton]; omega,
        fun b hb hb2 => by have := hall1 b hb; omega⟩

-- Convex pair-counting bound on sumW!
set_option maxHeartbeats 800000 in
lemma sumW_bounds (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hn3_lo : 2 ≤ (L.filter fun b => b.card = 3).card)
    (hn3_hi : (L.filter fun b => b.card = 3).card ≤ 6)
    (F : Finset (Fin 13))
    (hF_sub : F ⊆ univ.filter fun v : Fin 13 =>
      2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3)
    (hF_ge2 : 4 ≤ (univ.filter fun v : Fin 13 =>
      2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3).card → 2 ≤ F.card)
    (hF_blk : ∀ b ∈ L.filter fun b => b.card = 4,
      2 ≤ (b ∩ (univ.filter fun v : Fin 13 =>
        2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3)).card →
      F.card = (univ.filter fun v : Fin 13 =>
        2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3).card ∨
      (b ∩ (univ.filter fun v : Fin 13 =>
        2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3)).card + 1 ≤ F.card) :
    let d4 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
    let d3 : Fin 13 → ℕ := fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let d2 : Fin 13 → ℕ := fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let Pstar : Finset (Fin 13) := univ.filter fun v => 2 * d4 v + d3 v ≤ 3
    let n3 : ℕ := (L.filter fun b => b.card = 3).card
    let need : Fin 13 → ℕ := fun v => if v ∈ Pstar then (if v ∈ F then d2 v - 6 else d2 v - 5) else 0
    let sumW : ℕ := 20 + 3 * n3 + ∑ v ∈ Pstar, need v
    Pstar.card ≤ 8 ∧
    (Pstar.card = 4 → sumW ≤ 52) ∧
    (5 ≤ Pstar.card → sumW ≤ 51) ∧
    (7 ≤ Pstar.card → sumW ≤ 50) ∧
    (Pstar.card = 8 → sumW ≤ 49) := by
  intro d4 d3 d2 Pstar n3 need sumW
  let L4 := L.filter fun b => b.card = 4
  let L3_3 := L.filter fun b => b.card = 3
  change 4 ≤ Pstar.card → 2 ≤ F.card at hF_ge2
  change ∀ b ∈ L4, 2 ≤ (b ∩ Pstar).card → F.card = Pstar.card ∨ (b ∩ Pstar).card + 1 ≤ F.card at hF_blk
  let Q : Finset (Fin 13) := univ \ Pstar
  have hdeg12 : ∀ v : Fin 13, d2 v + 3 * d4 v + 2 * d3 v = 12 := fun v =>
    deg_eq_12_gen L hsize hlin hcov hb4 v
  have hP_d4 : ∀ v ∈ Pstar, d4 v ≤ 1 := fun v hv => by have := (mem_filter.mp hv).2; omega
  have hP_d2 : ∀ v ∈ Pstar, 6 ≤ d2 v := fun v hv => by
    have hq := (mem_filter.mp hv).2; have h12 := hdeg12 v; omega
  let W0 := univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := univ.filter fun v : Fin 13 => d4 v = 1
  obtain ⟨hmag1, hmag2⟩ := magic_w0_w1_bound L hsize hlin hcov hb4
  have h3w0w1 : 3 * W0.card + W1.card ≤ 9 := by
    change 6 * W0.card + 2 * W1.card + 2 * _ + 16 * L4.card = 78 + _ at hmag1
    change _ ≤ L4.card * (L4.card - 1) at hmag2
    have hL4_5 : L4.card = 5 := hn4
    rw [hL4_5] at hmag1 hmag2; omega
  have hW0_P : (Pstar.filter fun v => d4 v = 0).card ≤ W0.card := card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩)
  have hW1_P : (Pstar.filter fun v => d4 v = 1).card ≤ W1.card := card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩)
  have hP_split : (Pstar.filter fun v => d4 v = 0).card + (Pstar.filter fun v => d4 v = 1).card = Pstar.card := by
    have hu : Pstar = (Pstar.filter fun v => d4 v = 0) ∪ (Pstar.filter fun v => d4 v = 1) := by
      ext v; simp only [mem_union, mem_filter]; constructor
      · intro hv; have := hP_d4 v hv; by_cases h0 : d4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hd : Disjoint (Pstar.filter fun v => d4 v = 0) (Pstar.filter fun v => d4 v = 1) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    conv_rhs => rw [hu]
    exact (card_union_of_disjoint hd).symm
  have hP_le8 : Pstar.card ≤ 8 := by
    by_cases hW0 : W0.card = 0
    · have hW1_8 := w1_le_8_of_w0_eq_0 L hlin hn4 hW0
      change W1.card ≤ 8 at hW1_8; omega
    · omega
  -- Double counting D4(P*) = (Pstar.filter d4=1).card and D4(Q) + D4(P*) = 20, D3(Q) + D3(P*) = 3*n3
  have hD4_P_eq : ∑ v ∈ Pstar, d4 v = (Pstar.filter fun v => d4 v = 1).card := by
    calc ∑ v ∈ Pstar, d4 v = ∑ v ∈ Pstar, (if d4 v = 1 then 1 else 0) :=
          sum_congr rfl fun v hv => by have := hP_d4 v hv; split_ifs with h; exact h; omega
      _ = (Pstar.filter fun v => d4 v = 1).card := by rw [sum_boole, Nat.cast_id]
  have h3P_d4 : 3 * Pstar.card ≤ 9 + 2 * (∑ v ∈ Pstar, d4 v) := by omega
  have hD4_tot : ∑ v ∈ Pstar, d4 v + ∑ b ∈ L4, (b ∩ Q).card = 20 := by
    have hdc : ∑ v ∈ Pstar, d4 v = ∑ b ∈ L4, (b ∩ Pstar).card := by
      calc ∑ v ∈ Pstar, d4 v = ∑ v ∈ Pstar, ∑ b ∈ L4, (if v ∈ b then 1 else 0) :=
            sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]; dsimp only [d4]; congr 1; ext b; simp [L4, and_assoc]
        _ = ∑ b ∈ L4, ∑ v ∈ Pstar, (if v ∈ b then 1 else 0) := sum_comm
        _ = ∑ b ∈ L4, (b ∩ Pstar).card := sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
    rw [hdc, ← sum_add_distrib]
    calc ∑ b ∈ L4, ((b ∩ Pstar).card + (b ∩ Q).card)
        = ∑ _b ∈ L4, 4 := sum_congr rfl fun b hb => by
            have hu : b = (b ∩ Pstar) ∪ (b ∩ Q) := by
              ext v; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
              by_cases hv : v ∈ Pstar <;> simp [hv]
            have hd : Disjoint (b ∩ Pstar) (b ∩ Q) := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
            rw [← card_union_of_disjoint hd, ← hu]; exact (mem_filter.mp hb).2
      _ = 20 := by simp [L4, hn4]
  have hD3_tot : ∑ v ∈ Pstar, d3 v + ∑ b ∈ L3_3, (b ∩ Q).card = 3 * n3 := by
    have hdc : ∑ v ∈ Pstar, d3 v = ∑ b ∈ L3_3, (b ∩ Pstar).card := by
      calc ∑ v ∈ Pstar, d3 v = ∑ v ∈ Pstar, ∑ b ∈ L3_3, (if v ∈ b then 1 else 0) :=
            sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]; dsimp only [d3]; congr 1; ext b; simp [L3_3, and_assoc]
        _ = ∑ b ∈ L3_3, ∑ v ∈ Pstar, (if v ∈ b then 1 else 0) := sum_comm
        _ = ∑ b ∈ L3_3, (b ∩ Pstar).card := sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
    rw [hdc, ← sum_add_distrib]
    calc ∑ b ∈ L3_3, ((b ∩ Pstar).card + (b ∩ Q).card)
        = ∑ _b ∈ L3_3, 3 := sum_congr rfl fun b hb => by
            have hu : b = (b ∩ Pstar) ∪ (b ∩ Q) := by
              ext v; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
              by_cases hv : v ∈ Pstar <;> simp [hv]
            have hd : Disjoint (b ∩ Pstar) (b ∩ Q) := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
            rw [← card_union_of_disjoint hd, ← hu]; exact (mem_filter.mp hb).2
      _ = 3 * n3 := by simp [L3_3, n3, mul_comm]
  -- Pair bound in Q: sum_{L4} C(|b∩Q|, 2) + sum_{L3_3} C(|b∩Q|, 2) <= C(|Q|, 2)
  have hpair_Q : ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 + ∑ b ∈ L3_3, Nat.choose (b ∩ Q).card 2 ≤
      Nat.choose Q.card 2 := by
    let L3 := L.filter fun b => 3 ≤ b.card
    have hL3_eq : L3 = L4 ∪ L3_3 := by
      ext b; simp only [L3, L4, L3_3, mem_filter, mem_union]; constructor
      · rintro ⟨hbL, hb3⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4⟩; exact Or.inr ⟨hbL, by omega⟩
      · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
    have hd : Disjoint L4 L3_3 := disjoint_left.mpr fun b h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hpw : (L3 : Set (Finset (Fin 13))).PairwiseDisjoint fun b => (b ∩ Q).powersetCard 2 :=
      fun b₁ h1 b₂ h2 hne => disjoint_left.mpr fun p hp1 hp2 => by
        obtain ⟨hp1s, hp1c⟩ := mem_powersetCard.mp hp1
        obtain ⟨hp2s, _⟩ := mem_powersetCard.mp hp2
        have hpsub : p ⊆ b₁ ∩ b₂ := fun x hx =>
          mem_inter.mpr ⟨(mem_inter.mp (hp1s hx)).1, (mem_inter.mp (hp2s hx)).1⟩
        have hc := card_le_card hpsub
        have hl := hlin b₁ (mem_filter.mp h1).1 b₂ (mem_filter.mp h2).1 hne; omega
    have hsubP2 : L3.biUnion (fun b => (b ∩ Q).powersetCard 2) ⊆ Q.powersetCard 2 :=
      biUnion_subset.mpr fun b _ p hp =>
        mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans inter_subset_right, (mem_powersetCard.mp hp).2⟩
    have hc := card_le_card hsubP2
    rw [card_biUnion hpw, card_powersetCard] at hc
    have hsum_eq : ∑ b ∈ L3, ((b ∩ Q).powersetCard 2).card =
        ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 + ∑ b ∈ L3_3, Nat.choose (b ∩ Q).card 2 := by
      rw [hL3_eq, sum_union hd]
      congr 1 <;> exact sum_congr rfl fun b _ => card_powersetCard 2 (b ∩ Q)
    rw [hsum_eq] at hc; exact hc
  -- Convexity inequalities on Nat.choose x 2:
  have hch_1 : ∀ x : ℕ, x ≤ 1 + Nat.choose x 2 := fun x => by
    match x with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      have : Nat.choose (n + 2) 2 = (n + 2) * (n + 1) / 2 := Nat.choose_two_right (n + 2)
      rw [this]; have : 2 * (n + 1) ≤ (n + 2) * (n + 1) := Nat.mul_le_mul_right _ (by omega); omega
  have hch_2 : ∀ x : ℕ, 2 * x ≤ 3 + Nat.choose x 2 := fun x => by
    match x with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      have : Nat.choose (n + 3) 2 = (n + 3) * (n + 2) / 2 := Nat.choose_two_right (n + 3)
      rw [this]; have : 4 * (n + 3) ≤ (n + 3) * (n + 2) + 6 := by nlinarith
      omega
  have hch_3 : ∀ x : ℕ, 3 * x ≤ 6 + Nat.choose x 2 := fun x => by
    match x with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | n + 4 =>
      have : Nat.choose (n + 4) 2 = (n + 4) * (n + 3) / 2 := Nat.choose_two_right (n + 4)
      rw [this]; have : 6 * (n + 4) ≤ (n + 4) * (n + 3) + 12 := by nlinarith
      omega
  have hch4_1 : ∑ b ∈ L4, (b ∩ Q).card ≤ 5 + ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 := by
    calc ∑ b ∈ L4, (b ∩ Q).card ≤ ∑ b ∈ L4, (1 + Nat.choose (b ∩ Q).card 2) := sum_le_sum fun b _ => hch_1 _
      _ = 5 + ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 := by rw [sum_add_distrib]; simp [L4, hn4]
  have hch4_2 : 2 * ∑ b ∈ L4, (b ∩ Q).card ≤ 15 + ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 := by
    calc 2 * ∑ b ∈ L4, (b ∩ Q).card = ∑ b ∈ L4, 2 * (b ∩ Q).card := mul_sum _ _ _
      _ ≤ ∑ b ∈ L4, (3 + Nat.choose (b ∩ Q).card 2) := sum_le_sum fun b _ => hch_2 _
      _ = 15 + ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 := by rw [sum_add_distrib]; simp [L4, hn4]
  have hch4_3 : 3 * ∑ b ∈ L4, (b ∩ Q).card ≤ 30 + ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 := by
    calc 3 * ∑ b ∈ L4, (b ∩ Q).card = ∑ b ∈ L4, 3 * (b ∩ Q).card := mul_sum _ _ _
      _ ≤ ∑ b ∈ L4, (6 + Nat.choose (b ∩ Q).card 2) := sum_le_sum fun b _ => hch_3 _
      _ = 30 + ∑ b ∈ L4, Nat.choose (b ∩ Q).card 2 := by rw [sum_add_distrib]; simp [L4, hn4]
  have hch3_1 : ∑ b ∈ L3_3, (b ∩ Q).card ≤ n3 + ∑ b ∈ L3_3, Nat.choose (b ∩ Q).card 2 := by
    calc ∑ b ∈ L3_3, (b ∩ Q).card ≤ ∑ b ∈ L3_3, (1 + Nat.choose (b ∩ Q).card 2) := sum_le_sum fun b _ => hch_1 _
      _ = n3 + ∑ b ∈ L3_3, Nat.choose (b ∩ Q).card 2 := by rw [sum_add_distrib]; simp [L3_3, n3]
  have hch3_2 : 2 * ∑ b ∈ L3_3, (b ∩ Q).card ≤ 3 * n3 + ∑ b ∈ L3_3, Nat.choose (b ∩ Q).card 2 := by
    calc 2 * ∑ b ∈ L3_3, (b ∩ Q).card = ∑ b ∈ L3_3, 2 * (b ∩ Q).card := mul_sum _ _ _
      _ ≤ ∑ b ∈ L3_3, (3 + Nat.choose (b ∩ Q).card 2) := sum_le_sum fun b _ => hch_2 _
      _ = 3 * n3 + ∑ b ∈ L3_3, Nat.choose (b ∩ Q).card 2 := by rw [sum_add_distrib]; simp [L3_3, n3, mul_comm]
  -- Exact sumW identity: sumW + 3*D4(P*) + 2*D3(P*) + F.card = 20 + 3*n3 + 7*Pstar.card
  have hsumW_id : sumW + 3 * (∑ v ∈ Pstar, d4 v) + 2 * (∑ v ∈ Pstar, d3 v) + F.card =
      20 + 3 * n3 + 7 * Pstar.card := by
    have hneed_sum : (∑ v ∈ Pstar, need v) + F.card + 5 * Pstar.card = ∑ v ∈ Pstar, d2 v := by
      have h1 : ∀ v ∈ Pstar, need v + (if v ∈ F then 1 else 0) + 5 = d2 v := fun v hv => by
        dsimp only [need]; rw [if_pos hv]; have := hP_d2 v hv; split_ifs <;> omega
      have h2 := sum_congr rfl h1
      rw [sum_add_distrib, sum_add_distrib] at h2
      have hFsum : ∑ v ∈ Pstar, (if v ∈ F then 1 else 0) = F.card := by
        rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
        exact ⟨fun h => h.2, fun hvF => ⟨hF_sub hvF, hvF⟩⟩
      rw [hFsum] at h2; simp only [sum_const, smul_eq_mul] at h2
      change (∑ v ∈ Pstar, need v) + F.card + Pstar.card * 5 = ∑ v ∈ Pstar, d2 v at h2; omega
    have h12sum : (∑ v ∈ Pstar, d2 v) + 3 * (∑ v ∈ Pstar, d4 v) + 2 * (∑ v ∈ Pstar, d3 v) = 12 * Pstar.card := by
      have h1 : ∑ v ∈ Pstar, (d2 v + 3 * d4 v + 2 * d3 v) = ∑ _v ∈ Pstar, 12 := sum_congr rfl fun v _ => hdeg12 v
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h1
      simp only [sum_const, smul_eq_mul] at h1; omega
    dsimp only [sumW]; omega
  -- If 6 <= D4(P*), then some 4-block has >= 2 vertices in P*, so 3 <= F.card!
  have hF_ge3_of_d4 : 6 ≤ ∑ v ∈ Pstar, d4 v → 3 ≤ F.card := fun h6 => by
    have hdc : ∑ b ∈ L4, (b ∩ Pstar).card = ∑ v ∈ Pstar, d4 v := by
      calc ∑ b ∈ L4, (b ∩ Pstar).card = ∑ b ∈ L4, ∑ v ∈ Pstar, (if v ∈ b then 1 else 0) :=
            sum_congr rfl fun b _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
        _ = ∑ v ∈ Pstar, ∑ b ∈ L4, (if v ∈ b then 1 else 0) := sum_comm
        _ = ∑ v ∈ Pstar, d4 v := sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]; congr 1; ext b; simp [L4, and_assoc]
    have hex2 : ∃ b ∈ L4, 2 ≤ (b ∩ Pstar).card := by
      by_contra hall; push Not at hall
      have : ∑ b ∈ L4, (b ∩ Pstar).card ≤ ∑ _b ∈ L4, 1 := sum_le_sum fun b hb => by have := hall b hb; omega
      simp only [sum_const, smul_eq_mul] at this
      have hL4_5 : L4.card = 5 := hn4; omega
    obtain ⟨b, hbL4, hb2⟩ := hex2
    have hP6 : 6 ≤ Pstar.card := by omega
    rcases hF_blk b hbL4 hb2 with heq | hge
    · omega
    · omega
  have hQcard : Q.card = 13 - Pstar.card := by
    rw [card_sdiff_of_subset (subset_univ Pstar), card_univ, Fintype.card_fin]
  refine ⟨hP_le8, ?_, ?_, ?_, ?_⟩
  · intro hP4
    have hF2 : 2 ≤ F.card := hF_ge2 (by omega)
    have hQ9 : Q.card = 9 := by omega
    rw [hQ9] at hpair_Q
    have hch92 : Nat.choose 9 2 = 36 := by decide
    omega
  · intro hP5
    have hF2 : 2 ≤ F.card := hF_ge2 (by omega)
    by_cases hP5eq : Pstar.card = 5
    · have hQ8 : Q.card = 8 := by omega
      rw [hQ8] at hpair_Q; have hch82 : Nat.choose 8 2 = 28 := by decide
      omega
    · by_cases hP6eq : Pstar.card = 6
      · have hQ7 : Q.card = 7 := by omega
        rw [hQ7] at hpair_Q; have hch72 : Nat.choose 7 2 = 21 := by decide
        by_cases hd6 : 6 ≤ ∑ v ∈ Pstar, d4 v
        · have := hF_ge3_of_d4 hd6; omega
        · omega
      · by_cases hP7eq : Pstar.card = 7
        · have hQ6 : Q.card = 6 := by omega
          rw [hQ6] at hpair_Q; have hch62 : Nat.choose 6 2 = 15 := by decide
          have := hF_ge3_of_d4 (by omega); omega
        · have hP8eq : Pstar.card = 8 := by omega
          have hQ5 : Q.card = 5 := by omega
          rw [hQ5] at hpair_Q; have hch52 : Nat.choose 5 2 = 10 := by decide
          have := hF_ge3_of_d4 (by omega); omega
  · intro hP7
    by_cases hP7eq : Pstar.card = 7
    · have hQ6 : Q.card = 6 := by omega
      rw [hQ6] at hpair_Q; have hch62 : Nat.choose 6 2 = 15 := by decide
      have := hF_ge3_of_d4 (by omega); omega
    · have hP8eq : Pstar.card = 8 := by omega
      have hQ5 : Q.card = 5 := by omega
      rw [hQ5] at hpair_Q; have hch52 : Nat.choose 5 2 = 10 := by decide
      have := hF_ge3_of_d4 (by omega); omega
  · intro hP8eq
    have hQ5 : Q.card = 5 := by omega
    rw [hQ5] at hpair_Q; have hch52 : Nat.choose 5 2 = 10 := by decide
    have := hF_ge3_of_d4 (by omega); omega

-- Section 3: Weight profile bounds and schedule feasibility for n_3 <= 4
lemma profile_bounds_h1 {a b w : Fin 7 → ℕ} {n3 : ℕ}
    (hw_eq : ∀ c, w c = 4 * a c + 3 * b c)
    (ha_le2 : ∀ c, a c ≤ 2)
    (hsum_a : ∑ c : Fin 7, a c = 5)
    (hsum_b : ∑ c : Fin 7, b c = n3)
    (hn3_lo : 2 ≤ n3) (hn3_hi : n3 ≤ 4)
    (hw_ge3 : ∀ c, 3 ≤ w c) :
    (∑ c : Fin 7, w c = 20 + 3 * n3) ∧
    (∀ c, w c ≤ 11) ∧
    (∀ c, w c ≤ 4 ∨ 6 ≤ w c) ∧
    ((univ.filter fun c : Fin 7 => 6 ≤ w c).card ≤ n3 - 2) ∧
    (5 ≤ (univ.filter fun c : Fin 7 => w c ≤ 4).card) ∧
    ((univ.filter fun c : Fin 7 => 9 ≤ w c).card ≤ 1) ∧
    (∀ c, 9 ≤ w c → (univ.filter fun c' : Fin 7 => 6 ≤ w c').card = 1) := by
  have hsum_w : ∑ c : Fin 7, w c = 20 + 3 * n3 := by
    calc ∑ c : Fin 7, w c = ∑ c : Fin 7, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_eq c
      _ = 4 * ∑ c : Fin 7, a c + 3 * ∑ c : Fin 7, b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 20 + 3 * n3 := by rw [hsum_a, hsum_b]
  have hcnt_sum : ∑ c : Fin 7, (a c + b c) = 5 + n3 := by
    rw [sum_add_distrib, hsum_a, hsum_b]
  have hcnt_ge1 : ∀ c, 1 ≤ a c + b c := fun c => by have := hw_eq c; have := hw_ge3 c; omega
  have hsplit_w : ∀ c, w c ≤ 4 ∨ 6 ≤ w c := fun c => by
    have := hw_eq c; have := hw_ge3 c; omega
  have hheavy_cnt : ∀ c, 6 ≤ w c → 2 ≤ a c + b c := fun c h6 => by
    have := hw_eq c; omega
  have hH_le : (univ.filter fun c : Fin 7 => 6 ≤ w c).card ≤ n3 - 2 := by
    let H := univ.filter fun c : Fin 7 => 6 ≤ w c
    have h1 : 2 * H.card + (7 - H.card) ≤ ∑ c : Fin 7, (a c + b c) := by
      have hsp : ∑ c : Fin 7, (a c + b c) = ∑ c ∈ H, (a c + b c) + ∑ c ∈ univ \ H, (a c + b c) :=
        (sum_sdiff (subset_univ H)).symm.trans (add_comm _ _)
      have hA : 2 * H.card ≤ ∑ c ∈ H, (a c + b c) := by
        calc 2 * H.card = ∑ _c ∈ H, 2 := by simp [mul_comm]
          _ ≤ ∑ c ∈ H, (a c + b c) := sum_le_sum fun c hc => hheavy_cnt c (mem_filter.mp hc).2
      have hB : (univ \ H).card ≤ ∑ c ∈ univ \ H, (a c + b c) := by
        calc (univ \ H).card = ∑ _c ∈ univ \ H, 1 := by simp
          _ ≤ ∑ c ∈ univ \ H, (a c + b c) := sum_le_sum fun c _ => hcnt_ge1 c
      have hcs : (univ \ H).card = 7 - H.card := by
        rw [card_sdiff_of_subset (subset_univ H), card_univ, Fintype.card_fin]
      omega
    have hH7 : H.card ≤ 7 := (card_le_card (subset_univ H)).trans (by rw [card_univ, Fintype.card_fin])
    change H.card ≤ n3 - 2; omega
  have hL_ge5 : 5 ≤ (univ.filter fun c : Fin 7 => w c ≤ 4).card := by
    let H := univ.filter fun c : Fin 7 => 6 ≤ w c
    let Lt := univ.filter fun c : Fin 7 => w c ≤ 4
    have hu : Lt ∪ H = univ := by
      ext c; simp only [Lt, H, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact hsplit_w c
    have hd : Disjoint Lt H := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h7 : Lt.card + H.card = 7 := by
      rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]
    change 5 ≤ Lt.card; change H.card ≤ n3 - 2 at hH_le; omega
  have hw_le11 : ∀ c, w c ≤ 11 := fun c => by
    have hrest : 6 ≤ ∑ c' ∈ univ.erase c, (a c' + b c') := by
      calc 6 = (univ.erase c).card := by rw [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]
        _ = ∑ _c' ∈ univ.erase c, 1 := by simp
        _ ≤ ∑ c' ∈ univ.erase c, (a c' + b c') := sum_le_sum fun c' _ => hcnt_ge1 c'
    have hsp := add_sum_erase univ (fun c' => a c' + b c') (mem_univ c)
    have hcab : a c + b c ≤ 3 := by omega
    have := hw_eq c; have := ha_le2 c; omega
  have h9_H1 : ∀ c, 9 ≤ w c → (univ.filter fun c' : Fin 7 => 6 ≤ w c').card = 1 := fun c h9 => by
    have hc3 : 3 ≤ a c + b c := by have := hw_eq c; have := ha_le2 c; omega
    have hrest : ∑ c' ∈ univ.erase c, (a c' + b c') ≤ 6 := by
      have hsp := add_sum_erase univ (fun c' => a c' + b c') (mem_univ c); omega
    have hall1 : ∀ c' ∈ univ.erase c, a c' + b c' = 1 := fun c' hc' => by
      by_contra hne
      have hge2 : 2 ≤ a c' + b c' := by have := hcnt_ge1 c'; omega
      have hrest2 : 5 ≤ ∑ x ∈ (univ.erase c).erase c', (a x + b x) := by
        calc 5 = ((univ.erase c).erase c').card := by
              rw [card_erase_of_mem hc', card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]
          _ = ∑ _x ∈ (univ.erase c).erase c', 1 := by simp
          _ ≤ ∑ x ∈ (univ.erase c).erase c', (a x + b x) := sum_le_sum fun x _ => hcnt_ge1 x
      have hsp2 := add_sum_erase (univ.erase c) (fun x => a x + b x) hc'; omega
    have hH_eq : univ.filter (fun c' : Fin 7 => 6 ≤ w c') = {c} := by
      ext c'; simp only [mem_filter, mem_univ, true_and, mem_singleton]; constructor
      · intro h6; by_contra hne
        have h1 := hall1 c' (mem_erase.mpr ⟨hne, mem_univ c'⟩)
        have := hheavy_cnt c' h6; omega
      · rintro rfl; omega
    rw [hH_eq, card_singleton]
  have h9_le1 : (univ.filter fun c : Fin 7 => 9 ≤ w c).card ≤ 1 := by
    by_cases hex : (univ.filter fun c : Fin 7 => 9 ≤ w c).Nonempty
    · obtain ⟨c, hc⟩ := hex
      have hsub : univ.filter (fun c' : Fin 7 => 9 ≤ w c') ⊆ univ.filter (fun c' : Fin 7 => 6 ≤ w c') :=
        fun c' hc' => mem_filter.mpr ⟨mem_univ c', by have := (mem_filter.mp hc').2; omega⟩
      exact (card_le_card hsub).trans (by rw [h9_H1 c (mem_filter.mp hc).2])
    · rw [not_nonempty_iff_eq_empty] at hex; rw [hex, card_empty]; omega
  exact ⟨hsum_w, hw_le11, hsplit_w, hH_le, hL_ge5, h9_le1, h9_H1⟩

-- Schedule feasibility for all v in P* when n_3 <= 4!
set_option maxHeartbeats 800000 in
lemma sched_feasible_h1 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hH_le2 : (univ.filter fun c : Fin 7 =>
      6 ≤ (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion fun A => A.1).card).card ≤ 2)
    (h9_le1 : (univ.filter fun c : Fin 7 =>
      9 ≤ (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion fun A => A.1).card).card ≤ 1)
    (hw_le11 : ∀ c : Fin 7,
      (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ≤ 11)
    (_hw_split : ∀ c : Fin 7,
      (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ≤ 4 ∨
      6 ≤ (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion fun A => A.1).card)
    (F : Finset (Fin 13)) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let S := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
    let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let d2 := fun v : Fin 13 => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let Pstar := univ.filter fun v : Fin 13 => 2 * d4 v + d3 v ≤ 3
    let need := fun v : Fin 13 => if v ∈ Pstar then (if v ∈ F then d2 v - 6 else d2 v - 5) else 0
    ∀ v ∈ Pstar, need v ≤ (univ.filter fun c : Fin 7 =>
      v ∉ S c ∧ 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card := by
  intro L3 S d4 d3 d2 Pstar need v hvP
  let w := fun c : Fin 7 => (S c).card
  let av := fun c : Fin 7 => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
  have hdeg12 : d2 v + 3 * d4 v + 2 * d3 v = 12 := deg_eq_12_gen L hsize hlin hcov hb4 v
  have hq3 : 2 * d4 v + d3 v ≤ 3 := (mem_filter.mp hvP).2
  have hneed_le : need v ≤ d2 v - 5 := by dsimp only [need]; rw [if_pos hvP]; split_ifs <;> omega
  -- Count of colors containing v equals d4 v + d3 v:
  have hS_cnt : (univ.filter fun c : Fin 7 => v ∈ S c).card = d4 v + d3 v := by
    let Bv := L3.attach.filter fun A => v ∈ A.1
    have himg : univ.filter (fun c : Fin 7 => v ∈ S c) = Bv.image c3 := by
      ext c; simp only [S, Bv, mem_filter, mem_univ, true_and, mem_biUnion, mem_attach, mem_image]
      constructor
      · rintro ⟨A, hAc, hvA⟩; exact ⟨A, hvA, hAc⟩
      · rintro ⟨A, hvA, rfl⟩; exact ⟨A, rfl, hvA⟩
    rw [himg, card_image_of_injOn (fun A hA B hB hEq => by
      by_contra hne
      exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hA)).2, (mem_filter.mp (mem_coe.mp hB)).2⟩⟩ hEq)]
    have h1 : Bv.card = (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card :=
      card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2.2⟩, rfl⟩)
    have hu : (L.filter fun b => 3 ≤ b.card ∧ v ∈ b) =
        (L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
      ext b; simp only [mem_filter, mem_union]; constructor
      · rintro ⟨hbL, hb3, hvb⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
      · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨hbL, by omega, hvb⟩
    have hd : Disjoint (L.filter fun b => b.card = 4 ∧ v ∈ b) (L.filter fun b => b.card = 3 ∧ v ∈ b) :=
      disjoint_left.mpr fun b h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    rw [h1, hu, card_union_of_disjoint hd]
  have hnotS : (univ.filter fun c : Fin 7 => v ∉ S c).card = 7 - (d4 v + d3 v) := by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun c => v ∈ S c)
    rw [card_univ, Fintype.card_fin, hS_cnt] at hsp; omega
  have hav_ge : ∀ c : Fin 7, v ∉ S c → d2 v ≤ av c + w c := fun c hvS => by
    have h := avail_ge_with_multibonus L hlin v (S c) hvS
    dsimp only [d2, av, w]; omega
  let Good := univ.filter fun c : Fin 7 => v ∉ S c ∧ 1 ≤ av c
  -- Helper: any c with v ∉ S c and w c < d2 v is in Good!
  have hgood_of_lt : ∀ c : Fin 7, v ∉ S c → w c < d2 v → c ∈ Good := fun c hvS hlt =>
    mem_filter.mpr ⟨mem_univ c, hvS, by have := hav_ge c hvS; omega⟩
  have hbad_sub : (univ.filter fun c : Fin 7 => v ∉ S c) \ Good ⊆ univ.filter fun c : Fin 7 => d2 v ≤ w c :=
    fun c hc => by
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hc
      have hvS := (mem_filter.mp h1).2
      refine mem_filter.mpr ⟨mem_univ c, ?_⟩
      by_contra hlt; exact h2 (hgood_of_lt c hvS (by omega))
  have hGood_lb : (univ.filter fun c : Fin 7 => v ∉ S c).card - (univ.filter fun c : Fin 7 => d2 v ≤ w c).card ≤ Good.card := by
    have hsubG : Good ⊆ univ.filter fun c : Fin 7 => v ∉ S c := fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2.1⟩
    have hc1 := card_le_card hbad_sub
    rw [card_sdiff_of_subset hsubG] at hc1; omega
  change need v ≤ Good.card
  change (univ.filter fun c : Fin 7 => 6 ≤ w c).card ≤ 2 at hH_le2
  change (univ.filter fun c : Fin 7 => 9 ≤ w c).card ≤ 1 at h9_le1
  change ∀ c : Fin 7, w c ≤ 11 at hw_le11
  -- Case split on (d4 v, d3 v) using 2*d4 v + d3 v <= 3:
  by_cases h12 : d2 v = 12
  · have h0 : (univ.filter fun c : Fin 7 => d2 v ≤ w c).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro c hc; have := (mem_filter.mp hc).2; have := hw_le11 c; omega
    omega
  · by_cases hge9 : 9 ≤ d2 v
    · have hle1 : (univ.filter fun c : Fin 7 => d2 v ≤ w c).card ≤ 1 :=
        (card_le_card (fun c hc => mem_filter.mpr ⟨mem_univ c, by have := (mem_filter.mp hc).2; omega⟩)).trans h9_le1
      omega
    · have hle2 : (univ.filter fun c : Fin 7 => d2 v ≤ w c).card ≤ 2 :=
        (card_le_card (fun c hc => mem_filter.mpr ⟨mem_univ c, by have := (mem_filter.mp hc).2; omega⟩)).trans hH_le2
      omega


lemma ab_cross_le2 {a1 b1 a2 b2 w1 w2 : ℕ}
    (h1 : w1 = 4 * a1 + 3 * b1) (h2 : w2 = 4 * a2 + 3 * b2)
    (h1lo : 6 ≤ w1) (h1hi : w1 ≤ 8) (h2lo : 6 ≤ w2) (h2hi : w2 ≤ 8)
    (hcond : (w1 ≤ 7 ∧ w2 ≤ 7) ∨ 15 ≤ w1 + w2) :
    a1 * b2 + a2 * b1 ≤ 2 := by
  have hc1 : (a1 = 0 ∧ b1 = 2) ∨ (a1 = 1 ∧ b1 = 1) ∨ (a1 = 2 ∧ b1 = 0) := by omega
  have hc2 : (a2 = 0 ∧ b2 = 2) ∨ (a2 = 1 ∧ b2 = 1) ∨ (a2 = 2 ∧ b2 = 0) := by omega
  rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

end E19L1H1H1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset

/-- H1 : `7 <= |L_3| <= 8` (`n_3 in {2, 3}`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  7 ≤ L3.card → L3.card ≤ 8 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2 : `|L_3| = 9` (`n_3 = 4`) and `|P*| <= 6`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 9 → (Finset.univ.filter fun v : Fin 13 => 2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3).card ≤ 6 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3 : `|L_3| = 9` (`n_3 = 4`) and `|P*| = 7`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 9 → (Finset.univ.filter fun v : Fin 13 => 2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3).card = 7 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4 : `|L_3| = 9` (`n_3 = 4`) and `8 <= |P*|`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 9 → 8 ≤ (Finset.univ.filter fun v : Fin 13 => 2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3).card → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7
  by_cases hle8 : L3.card ≤ 8
  · exact h1 L hsize hlin hcov hMcore hL3lo hle8 hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7
  · have h9 : L3.card = 9 := by omega
    by_cases hP6 : (Finset.univ.filter fun v : Fin 13 => 2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3).card ≤ 6
    · exact h2 L hsize hlin hcov hMcore h9 hP6 hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7
    · by_cases hP7 : (Finset.univ.filter fun v : Fin 13 => 2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3).card = 7
      · exact h3 L hsize hlin hcov hMcore h9 hP7 hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7
      · exact h4 L hsize hlin hcov hMcore h9 (by omega) hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

end
