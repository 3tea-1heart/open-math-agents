import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2`

Exports the shared `n_4 = 5, n_3 in {5, 6}, k = 7` helper lemmas (`E19L1H1H2`) and splits
`L1.R1.H1.R1.H2` (`10 <= |L_3| <= 11`) into 2 clean subcases:
- `H1`: `|L_3| = 10` (`n_3 = 5`, `sum w = 35`),
- `H2`: `|L_3| = 11` (`n_3 = 6`, `sum w = 38`).
-/

section

namespace E19L1H1H2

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


-- Section 2: Upgraded magic bound (3*|W0| + |W1| + #{a=2} <= 9) and linearity lemmas
set_option maxHeartbeats 800000 in
lemma magic_w0_w1_a2_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
    let a := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
    3 * (univ.filter fun v : Fin 13 => d4 v = 0).card +
      (univ.filter fun v : Fin 13 => d4 v = 1).card +
      (univ.filter fun c : Fin 7 => a c = 2).card ≤ 9 := by
  intro L3 d4 a
  let L4 := L.filter fun b => b.card = 4
  let C2 := univ.filter fun c : Fin 7 => a c = 2
  obtain ⟨hmag1, _⟩ := magic_w0_w1_bound L hsize hlin hcov hb4
  -- Every c in C2 contributes 2 ordered disjoint pairs in L4.offDiag!
  have hex_pair : ∀ c ∈ C2, ∃ p ∈ L4.offDiag, Disjoint p.1 p.2 ∧
      (∃ A : ↑L3, A.1 = p.1 ∧ c3 A = c) ∧ (∃ B : ↑L3, B.1 = p.2 ∧ c3 B = c) := fun c hc => by
    have ha2 : (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card = 2 := (mem_filter.mp hc).2
    obtain ⟨A, B, hAB, hEq⟩ := card_eq_two.mp ha2
    have hAm : A ∈ L3.attach.filter fun X => c3 X = c ∧ X.1.card = 4 := hEq ▸ mem_insert_self A {B}
    have hBm : B ∈ L3.attach.filter fun X => c3 X = c ∧ X.1.card = 4 := hEq ▸ mem_insert_of_mem (mem_singleton_self B)
    obtain ⟨_, hcA, hA4⟩ := mem_filter.mp hAm
    obtain ⟨_, hcB, hB4⟩ := mem_filter.mp hBm
    have hA1L4 : A.1 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA4⟩
    have hB1L4 : B.1 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB4⟩
    have hne1 : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    have hdisj : Disjoint A.1 B.1 := disjoint_left.mpr fun x hxA hxB =>
      hc3 A B hAB ⟨x, mem_inter.mpr ⟨hxA, hxB⟩⟩ (hcA.trans hcB.symm)
    exact ⟨(A.1, B.1), mem_offDiag.mpr ⟨hA1L4, hB1L4, hne1⟩, hdisj, ⟨A, rfl, hcA⟩, ⟨B, rfl, hcB⟩⟩
  let D := L4.offDiag.filter fun p => (p.1 ∩ p.2).card = 0
  have hD_ge : 2 * C2.card ≤ D.card := by
    let f1 : {c : Fin 7 // c ∈ C2} → Finset (Fin 13) × Finset (Fin 13) := fun x => (hex_pair x.1 x.2).choose
    let f2 : {c : Fin 7 // c ∈ C2} → Finset (Fin 13) × Finset (Fin 13) := fun x => ((f1 x).2, (f1 x).1)
    let S1 : Finset (Finset (Fin 13) × Finset (Fin 13)) := C2.attach.image f1
    let S2 : Finset (Finset (Fin 13) × Finset (Fin 13)) := C2.attach.image f2
    have hsub1 : S1 ⊆ D := by
      intro p hp
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp
      have hsp := (hex_pair x.1 x.2).choose_spec
      exact mem_filter.mpr ⟨hsp.1, by rw [disjoint_iff_inter_eq_empty.mp hsp.2.1, card_empty]⟩
    have hsub2 : S2 ⊆ D := by
      intro p hp
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp
      have hsp := (hex_pair x.1 x.2).choose_spec
      obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hsp.1
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h2, h1, hne.symm⟩,
        by rw [disjoint_iff_inter_eq_empty.mp hsp.2.1.symm, card_empty]⟩
    have h1inj : Function.Injective f1 := fun x y hxy => by
      have hx := (hex_pair x.1 x.2).choose_spec.2.2.1
      have hy := (hex_pair y.1 y.2).choose_spec.2.2.1
      obtain ⟨A, hA1, hAc⟩ := hx
      obtain ⟨B, hB1, hBc⟩ := hy
      have hAB : A = B := Subtype.ext (hA1.trans ((congrArg Prod.fst hxy).trans hB1.symm))
      exact Subtype.ext (hAc.symm.trans ((congrArg c3 hAB).trans hBc))
    have h2inj : Function.Injective f2 := fun x y hxy =>
      h1inj (Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy))
    have hdisj12 : Disjoint S1 S2 := disjoint_left.mpr fun p hp1 hp2 => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨y, _, hEq⟩ := mem_image.mp hp2
      have hx := (hex_pair x.1 x.2).choose_spec
      have hy := (hex_pair y.1 y.2).choose_spec
      obtain ⟨Ax, hAx1, hAxc⟩ := hx.2.2.1
      obtain ⟨By, hBy2, hByc⟩ := hy.2.2.2
      have hAB : Ax = By := Subtype.ext (hAx1.trans ((congrArg Prod.fst hEq.symm).trans hBy2.symm))
      have hxy : x = y := Subtype.ext (hAxc.symm.trans ((congrArg c3 hAB).trans hByc))
      subst hxy
      have h12 : (f1 x).1 = (f1 x).2 := (congrArg Prod.fst hEq).symm
      exact (mem_offDiag.mp hx.1).2.2 h12
    have hc1 : S1.card = C2.card := by rw [card_image_of_injective _ h1inj, card_attach]
    have hc2 : S2.card = C2.card := by rw [card_image_of_injective _ h2inj, card_attach]
    have hle := card_le_card (union_subset hsub1 hsub2)
    rw [card_union_of_disjoint hdisj12, hc1, hc2] at hle; omega
  have hsum_inter : (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 20 - 2 * C2.card := by
    have hsub : L4.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty) ⊆ L4.offDiag \ D := fun p hp => by
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      refine mem_sdiff.mpr ⟨hp1, fun hpD => ?_⟩
      have h0 : (p.1 ∩ p.2).card = 0 := (mem_filter.mp hpD).2
      have hpos : 0 < (p.1 ∩ p.2).card := card_pos.mpr hp2
      omega
    have hoff : L4.offDiag.card = 20 := by rw [offDiag_card, hn4]
    have hcs : (L4.offDiag \ D).card = 20 - D.card := by
      rw [card_sdiff_of_subset (filter_subset _ _), hoff]
    have hD20 : D.card ≤ 20 := (card_le_card (filter_subset _ _)).trans (by rw [hoff])
    have hle := card_le_card hsub
    omega
  change 6 * (univ.filter fun v : Fin 13 => d4 v = 0).card +
    2 * (univ.filter fun v : Fin 13 => d4 v = 1).card + 2 * _ + 16 * L4.card =
    78 + (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card at hmag1
  have hL4_5 : L4.card = 5 := hn4
  rw [hL4_5] at hmag1
  change 3 * (univ.filter fun v : Fin 13 => d4 v = 0).card +
    (univ.filter fun v : Fin 13 => d4 v = 1).card + C2.card ≤ 9
  omega

-- Linearity: no color with a >= 1 can have S c2 ⊆ S c1 when c1 != c2 and c1 has <= 3 blocks!
set_option maxHeartbeats 800000 in
lemma not_subset_S_of_a_ge1_cnt3 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    {c₁ c₂ : Fin 7} (hne : c₁ ≠ c₂)
    (ha2 : 1 ≤ ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₂ ∧ A.1.card = 4).card)
    (hcnt1 : ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₁).card ≤ 3) :
    ¬ ((((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₂).biUnion fun A => A.1) ⊆
       (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₁).biUnion fun A => A.1)) := by
  intro hsub
  obtain ⟨B, hBm⟩ := card_pos.mp ha2
  obtain ⟨_, hcB, hB4⟩ := mem_filter.mp hBm
  have hBsub : B.1 ⊆ ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₁).biUnion fun A => A.1 :=
    (subset_biUnion_of_mem (fun A => A.1) (mem_filter.mpr ⟨mem_attach _ _, hcB⟩)).trans hsub
  have hB_eq : B.1 = ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₁).biUnion fun A => B.1 ∩ A.1 := by
    ext x; simp only [mem_biUnion, mem_inter]; constructor
    · intro hx; obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp (hBsub hx); exact ⟨A, hA, hx, hxA⟩
    · rintro ⟨_, _, hx, _⟩; exact hx
  have hle : B.1.card ≤ ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₁, (B.1 ∩ A.1).card := by
    conv_lhs => rw [hB_eq]
    exact card_biUnion_le
  have h1 : ∑ A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₁, (B.1 ∩ A.1).card ≤
      ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₁).card := by
    calc _ ≤ ∑ _A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₁, 1 :=
          sum_le_sum fun A hA => hlin B.1 (mem_filter.mp B.2).1 A.1 (mem_filter.mp A.2).1
            (fun hEq => hne (((mem_filter.mp hA).2).symm.trans ((congrArg c3 (Subtype.ext hEq)).symm.trans hcB)))
      _ = _ := by simp
  rw [hB4] at hle; omega

-- Linearity: |S c1 ∩ S c2| <= (cnt c1) * (cnt c2) for distinct colors!
lemma card_inter_S_le_mul (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    {c₁ c₂ : Fin 7} (hne : c₁ ≠ c₂) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let B1 := L3.attach.filter fun A => c3 A = c₁
    let B2 := L3.attach.filter fun A => c3 A = c₂
    ((B1.biUnion fun A => A.1) ∩ (B2.biUnion fun A => A.1)).card ≤ B1.card * B2.card := by
  intro L3 B1 B2
  have hsub : (B1.biUnion fun A => A.1) ∩ (B2.biUnion fun A => A.1) ⊆
      B1.biUnion fun A => B2.biUnion fun B => A.1 ∩ B.1 := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_inter.mp hx
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp h1
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp h2
    exact mem_biUnion.mpr ⟨A, hA, mem_biUnion.mpr ⟨B, hB, mem_inter.mpr ⟨hxA, hxB⟩⟩⟩
  calc ((B1.biUnion fun A => A.1) ∩ (B2.biUnion fun A => A.1)).card
      ≤ (B1.biUnion fun A => B2.biUnion fun B => A.1 ∩ B.1).card := card_le_card hsub
    _ ≤ ∑ A ∈ B1, (B2.biUnion fun B => A.1 ∩ B.1).card := card_biUnion_le
    _ ≤ ∑ A ∈ B1, ∑ B ∈ B2, (A.1 ∩ B.1).card := sum_le_sum fun A _ => card_biUnion_le
    _ ≤ ∑ _A ∈ B1, ∑ _B ∈ B2, 1 := sum_le_sum fun A hA => sum_le_sum fun B hB =>
          hlin A.1 (mem_filter.mp A.2).1 B.1 (mem_filter.mp B.2).1
            (fun hEq => hne (((mem_filter.mp hA).2).symm.trans ((congrArg c3 (Subtype.ext hEq)).trans (mem_filter.mp hB).2)))
    _ = B1.card * B2.card := by simp

-- Section 3: Upgraded Star forest F ⊆ P* (maximizing |b ∩ P2| over ALL b ∈ L3!)
lemma exists_star_F_h2 (L : Finset (Finset (Fin 13)))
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
    let P2 : Finset (Fin 13) := Pstar.filter fun v => 2 ≤ 2 * d4 v + d3 v
    ∃ (s center : Fin 13) (I F : Finset (Fin 13)),
      s ∈ F ∧ F ⊆ Pstar ∧ F ⊆ insert center I ∧
      (∀ v ∈ I, 2 ≤ 2 * d4 v + d3 v) ∧
      (∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ I)) ∧
      (∀ v ∈ Pstar, d2 v ≤ d2 s) ∧
      (4 ≤ Pstar.card → 2 ≤ F.card) ∧
      ((∃ u ∈ Pstar.erase s, 2 ≤ 2 * d4 u + d3 u) → 2 ≤ F.card) ∧
      (∀ b ∈ L.filter fun b => 3 ≤ b.card, (b ∩ P2).card ≤ F.card) ∧
      (∀ b ∈ L.filter fun b => 3 ≤ b.card, 2 ≤ (b ∩ P2).card →
        F.card = Pstar.card ∨ (b ∩ P2).card + 1 ≤ F.card) ∧
      (∀ b ∈ L.filter fun b => b.card = 4, 2 ≤ (b ∩ Pstar).card →
        F.card = Pstar.card ∨ (b ∩ Pstar).card + 1 ≤ F.card) := by
  intro d4 d3 d2 Pstar P2
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  have h4_eq : ∀ b ∈ L4, b ∩ Pstar = b ∩ P2 := fun b hb => by
    ext v; simp only [P2, mem_inter, mem_filter]
    constructor
    · rintro ⟨hvb, hvP⟩
      have hd4 : 1 ≤ d4 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hvb⟩⟩
      exact ⟨hvb, hvP, by omega⟩
    · rintro ⟨hvb, hvP, _⟩; exact ⟨hvb, hvP⟩
  have hP2_sub : P2 ⊆ Pstar := filter_subset _ _
  obtain ⟨s, hsP, hsmax⟩ := Finset.exists_max_image Pstar d2 hPne
  by_cases hex2 : (L3.filter fun b => 2 ≤ (b ∩ P2).card).Nonempty
  · obtain ⟨bm, hbmF, hbmMax⟩ := Finset.exists_max_image (L3.filter fun b => 2 ≤ (b ∩ P2).card)
      (fun b => (b ∩ P2).card) hex2
    obtain ⟨hbmL3, hbm2⟩ := mem_filter.mp hbmF
    obtain ⟨hbmL, hbm3⟩ := mem_filter.mp hbmL3
    have hI_q : ∀ v ∈ bm ∩ P2, 2 ≤ 2 * d4 v + d3 v := fun v hv => (mem_filter.mp (mem_inter.mp hv).2).2
    have hI_indep : ∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ bm ∩ P2) := fun e he hsub => by
      have heL := (mem_filter.mp he).1; have he2 := (mem_filter.mp he).2
      have hne : e ≠ bm := fun h => by subst h; omega
      have h2le : 2 ≤ (e ∩ bm).card := he2 ▸ card_le_card (fun x hx => mem_inter.mpr ⟨hx, (mem_inter.mp (hsub hx)).1⟩)
      have := hlin e heL bm hbmL hne; omega
    by_cases hsbm : s ∈ bm ∩ P2
    · by_cases hsubP : Pstar ⊆ bm ∩ P2
      · refine ⟨s, s, bm ∩ P2, bm ∩ P2, hsbm, inter_subset_right.trans hP2_sub,
          subset_insert s _, hI_q, hI_indep, hsmax, fun _ => by omega, fun _ => by omega,
          fun b _ => card_le_card ((inter_subset_right.trans hP2_sub).trans hsubP),
          fun _ _ _ => Or.inl (congrArg Finset.card (eq_of_subset_of_card_le (inter_subset_right.trans hP2_sub) (card_le_card hsubP))),
          fun _ _ _ => Or.inl (congrArg Finset.card (eq_of_subset_of_card_le (inter_subset_right.trans hP2_sub) (card_le_card hsubP)))⟩
      · obtain ⟨u, huP, hun⟩ := not_subset.mp hsubP
        let F := insert u (bm ∩ P2)
        have hFc : F.card = (bm ∩ P2).card + 1 := card_insert_of_notMem hun
        refine ⟨s, u, bm ∩ P2, F, mem_insert_of_mem hsbm,
          insert_subset huP (inter_subset_right.trans hP2_sub), subset_rfl, hI_q, hI_indep, hsmax,
          fun _ => by omega, fun _ => by omega, ?_, ?_, ?_⟩
        · intro b hbL3
          by_cases hb2 : 2 ≤ (b ∩ P2).card
          · have := hbmMax b (mem_filter.mpr ⟨hbL3, hb2⟩); omega
          · omega
        · intro b hbL3 hb2
          have := hbmMax b (mem_filter.mpr ⟨hbL3, hb2⟩); exact Or.inr (by omega)
        · intro b hbL4 hb2
          rw [h4_eq b hbL4] at hb2 ⊢
          have hbL3 : b ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hbL4).1, by have := (mem_filter.mp hbL4).2; omega⟩
          have := hbmMax b (mem_filter.mpr ⟨hbL3, hb2⟩); exact Or.inr (by omega)
    · let F := insert s (bm ∩ P2)
      have hFc : F.card = (bm ∩ P2).card + 1 := card_insert_of_notMem hsbm
      refine ⟨s, s, bm ∩ P2, F, mem_insert_self s _, insert_subset hsP (inter_subset_right.trans hP2_sub),
        subset_rfl, hI_q, hI_indep, hsmax, fun _ => by omega, fun _ => by omega, ?_, ?_, ?_⟩
      · intro b hbL3
        by_cases hb2 : 2 ≤ (b ∩ P2).card
        · have := hbmMax b (mem_filter.mpr ⟨hbL3, hb2⟩); omega
        · omega
      · intro b hbL3 hb2
        have := hbmMax b (mem_filter.mpr ⟨hbL3, hb2⟩); exact Or.inr (by omega)
      · intro b hbL4 hb2
        rw [h4_eq b hbL4] at hb2 ⊢
        have hbL3 : b ∈ L3 := mem_filter.mpr ⟨(mem_filter.mp hbL4).1, by have := (mem_filter.mp hbL4).2; omega⟩
        have := hbmMax b (mem_filter.mpr ⟨hbL3, hb2⟩); exact Or.inr (by omega)
  · rw [not_nonempty_iff_eq_empty] at hex2
    have hall1 : ∀ b ∈ L3, (b ∩ P2).card ≤ 1 := fun b hb => by
      by_contra hgt
      have : b ∈ L3.filter fun b => 2 ≤ (b ∩ P2).card := mem_filter.mpr ⟨hb, by omega⟩
      rw [hex2] at this; exact notMem_empty b this
    have hall1_4 : ∀ b ∈ L4, (b ∩ Pstar).card ≤ 1 := fun b hb => by
      rw [h4_eq b hb]
      exact hall1 b (mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩)
    by_cases hexq2 : ((Pstar.erase s).filter fun u => 2 ≤ 2 * d4 u + d3 u).Nonempty
    · obtain ⟨u, hu⟩ := hexq2
      obtain ⟨huEr, huq2⟩ := mem_filter.mp hu
      have hsu : s ≠ u := (mem_erase.mp huEr).1.symm
      have huP : u ∈ Pstar := mem_of_mem_erase huEr
      have hI_indep : ∀ e ∈ L.filter fun e => e.card = 2, ¬ (e ⊆ {u}) := fun e he hsub => by
        have hc := card_le_card hsub; rw [(mem_filter.mp he).2, card_singleton] at hc; omega
      refine ⟨s, s, {u}, {s, u}, mem_insert_self s {u}, insert_subset hsP (singleton_subset_iff.mpr huP),
        subset_rfl, fun v hv => (mem_singleton.mp hv) ▸ huq2, hI_indep, hsmax,
        fun _ => by rw [card_pair hsu], fun _ => by rw [card_pair hsu],
        fun b hb => by have := hall1 b hb; rw [card_pair hsu]; omega,
        fun b hb hb2 => by have := hall1 b hb; omega,
        fun b hb hb2 => by have := hall1_4 b hb; omega⟩
    · rw [not_nonempty_iff_eq_empty] at hexq2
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
        · have hs1 : d4 s = 1 := by have := (mem_filter.mp hsP).2; omega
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
        fun ⟨u, huEr, huq2⟩ => by
          have : u ∈ (Pstar.erase s).filter fun u => 2 ≤ 2 * d4 u + d3 u := mem_filter.mpr ⟨huEr, huq2⟩
          rw [hexq2] at this; exact absurd this (notMem_empty u),
        fun b hb => by have := hall1 b hb; rw [card_singleton]; omega,
        fun b hb hb2 => by have := hall1 b hb; omega,
        fun b hb hb2 => by have := hall1_4 b hb; omega⟩

-- Section 4: Sharp convex sumW bounds for n_3 in {5, 6} (proves P* <= 7 for n3=5 and P* <= 6 for n3=6!)
set_option maxHeartbeats 800000 in
lemma sumW_bounds_h2 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hn3_lo : 5 ≤ (L.filter fun b => b.card = 3).card)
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
    Pstar.card ≤ 7 ∧
    (n3 = 6 → Pstar.card ≤ 6) ∧
    (Pstar.card = 4 → sumW ≤ 52) ∧
    (5 ≤ Pstar.card → sumW ≤ 51) ∧
    (n3 = 5 → Pstar.card = 6 → sumW ≤ 50) ∧
    (n3 = 5 → Pstar.card = 7 → sumW ≤ 48) := by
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
  have hD4_P_eq : ∑ v ∈ Pstar, d4 v = (Pstar.filter fun v => d4 v = 1).card := by
    calc ∑ v ∈ Pstar, d4 v = ∑ v ∈ Pstar, (if d4 v = 1 then 1 else 0) :=
          sum_congr rfl fun v hv => by have := hP_d4 v hv; split_ifs with h; exact h; omega
      _ = (Pstar.filter fun v => d4 v = 1).card := by rw [sum_boole, Nat.cast_id]
  have h3P_d4 : 3 * Pstar.card ≤ 9 + 2 * (∑ v ∈ Pstar, d4 v) := by omega
  have hD4_leP : ∑ v ∈ Pstar, d4 v ≤ Pstar.card := by omega
  have h2D4_D3_le3P : 2 * (∑ v ∈ Pstar, d4 v) + ∑ v ∈ Pstar, d3 v ≤ 3 * Pstar.card := by
    calc 2 * (∑ v ∈ Pstar, d4 v) + ∑ v ∈ Pstar, d3 v
        = ∑ v ∈ Pstar, (2 * d4 v + d3 v) := by rw [mul_sum, ← sum_add_distrib]
      _ ≤ ∑ _v ∈ Pstar, 3 := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ = 3 * Pstar.card := by simp [mul_comm]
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
    rcases hF_blk b hbL4 hb2 with heq | hge <;> omega
  have hQcard : Q.card = 13 - Pstar.card := by
    rw [card_sdiff_of_subset (subset_univ Pstar), card_univ, Fintype.card_fin]
  have hP_le7 : Pstar.card ≤ 7 := by
    by_contra hgt
    have hP8 : Pstar.card = 8 := by omega
    have hQ5 : Q.card = 5 := by omega
    rw [hQ5] at hpair_Q; have hch52 : Nat.choose 5 2 = 10 := by decide
    omega
  have hP_le6_of6 : n3 = 6 → Pstar.card ≤ 6 := fun hn6 => by
    by_contra hgt
    have hP7 : Pstar.card = 7 := by omega
    have hQ6 : Q.card = 6 := by omega
    rw [hQ6] at hpair_Q; have hch62 : Nat.choose 6 2 = 15 := by decide
    omega
  refine ⟨hP_le7, hP_le6_of6, ?_, ?_, ?_, ?_⟩
  · intro hP4
    have hF2 : 2 ≤ F.card := hF_ge2 (by omega)
    have hQ9 : Q.card = 9 := by omega
    rw [hQ9] at hpair_Q; have hch92 : Nat.choose 9 2 = 36 := by decide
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
      · have hP7eq : Pstar.card = 7 := by omega
        have hn5 : n3 = 5 := by by_contra hne; have := hP_le6_of6 (by omega); omega
        have hQ6 : Q.card = 6 := by omega
        rw [hQ6] at hpair_Q; have hch62 : Nat.choose 6 2 = 15 := by decide
        have := hF_ge3_of_d4 (by omega); omega
  · intro hn5 hP6eq
    have hF2 : 2 ≤ F.card := hF_ge2 (by omega)
    have hQ7 : Q.card = 7 := by omega
    rw [hQ7] at hpair_Q; have hch72 : Nat.choose 7 2 = 21 := by decide
    by_cases hd6 : 6 ≤ ∑ v ∈ Pstar, d4 v
    · have := hF_ge3_of_d4 hd6; omega
    · omega
  · intro hn5 hP7eq
    have hQ6 : Q.card = 6 := by omega
    rw [hQ6] at hpair_Q; have hch62 : Nat.choose 6 2 = 15 := by decide
    have := hF_ge3_of_d4 (by omega); omega

-- Section 5: Weight profile bounds and ZERO-exception schedule feasibility for n_3 in {5, 6}
lemma profile_bounds_h2 {a b w : Fin 7 → ℕ} {n3 : ℕ}
    (hw_eq : ∀ c, w c = 4 * a c + 3 * b c)
    (ha_le2 : ∀ c, a c ≤ 2)
    (hsum_a : ∑ c : Fin 7, a c = 5)
    (hsum_b : ∑ c : Fin 7, b c = n3)
    (hn3_lo : 5 ≤ n3) (hn3_hi : n3 ≤ 6)
    (hw_ge3 : ∀ c, 3 ≤ w c) :
    (∑ c : Fin 7, w c = 20 + 3 * n3) ∧
    (∀ c, w c ≤ 4 ∨ 6 ≤ w c) ∧
    ((univ.filter fun c : Fin 7 => 6 ≤ w c).card ≤ n3 - 2) ∧
    (9 - n3 ≤ (univ.filter fun c : Fin 7 => w c ≤ 4).card) ∧
    ((univ.filter fun c : Fin 7 => 12 ≤ w c).card ≤ 1) ∧
    (n3 = 5 → (univ.filter fun c : Fin 7 => 11 ≤ w c).card ≤ 1) ∧
    (n3 = 6 → (univ.filter fun c : Fin 7 => 11 ≤ w c).card ≤ 2) ∧
    (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → 11 ≤ w c₁ → 11 ≤ w c₂ →
      n3 = 6 ∧ w c₁ = 11 ∧ w c₂ = 11 ∧ a c₁ = 2 ∧ a c₂ = 2 ∧ b c₁ = 1 ∧ b c₂ = 1 ∧
      (∀ c : Fin 7, c ≠ c₁ → c ≠ c₂ → w c ≤ 4)) := by
  have hsum_w : ∑ c : Fin 7, w c = 20 + 3 * n3 := by
    calc ∑ c : Fin 7, w c = ∑ c : Fin 7, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_eq c
      _ = 4 * ∑ c : Fin 7, a c + 3 * ∑ c : Fin 7, b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 20 + 3 * n3 := by rw [hsum_a, hsum_b]
  have hcnt_sum : ∑ c : Fin 7, (a c + b c) = 5 + n3 := by rw [sum_add_distrib, hsum_a, hsum_b]
  have hcnt_ge1 : ∀ c, 1 ≤ a c + b c := fun c => by have := hw_eq c; have := hw_ge3 c; omega
  have hsplit_w : ∀ c, w c ≤ 4 ∨ 6 ≤ w c := fun c => by have := hw_eq c; have := hw_ge3 c; omega
  have hheavy_cnt : ∀ c, 6 ≤ w c → 2 ≤ a c + b c := fun c h6 => by have := hw_eq c; omega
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
  have hL_ge : 9 - n3 ≤ (univ.filter fun c : Fin 7 => w c ≤ 4).card := by
    let H := univ.filter fun c : Fin 7 => 6 ≤ w c
    let Lt := univ.filter fun c : Fin 7 => w c ≤ 4
    have hu : Lt ∪ H = univ := by
      ext c; simp only [Lt, H, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact hsplit_w c
    have hd : Disjoint Lt H := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h7 : Lt.card + H.card = 7 := by
      rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]
    change 9 - n3 ≤ Lt.card; change H.card ≤ n3 - 2 at hH_le; omega
  -- Helper: sum of weights of any subset S + 3*(7 - |S|) <= sum_w
  have hsub_sum : ∀ S : Finset (Fin 7), ∑ c ∈ S, w c + 3 * (7 - S.card) ≤ 20 + 3 * n3 := fun S => by
    have hsp : ∑ c : Fin 7, w c = ∑ c ∈ S, w c + ∑ c ∈ univ \ S, w c :=
      (sum_sdiff (subset_univ S)).symm.trans (add_comm _ _)
    have hR : 3 * (univ \ S).card ≤ ∑ c ∈ univ \ S, w c := by
      calc 3 * (univ \ S).card = ∑ _c ∈ univ \ S, 3 := by simp [mul_comm]
        _ ≤ ∑ c ∈ univ \ S, w c := sum_le_sum fun c _ => hw_ge3 c
    have hcs : (univ \ S).card = 7 - S.card := by
      rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    omega
  have h12_le1 : (univ.filter fun c : Fin 7 => 12 ≤ w c).card ≤ 1 := by
    let S := univ.filter fun c : Fin 7 => 12 ≤ w c
    have h1 : 12 * S.card ≤ ∑ c ∈ S, w c := by
      calc 12 * S.card = ∑ _c ∈ S, 12 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S, w c := sum_le_sum fun c hc => (mem_filter.mp hc).2
    have h2 := hsub_sum S
    have hS7 : S.card ≤ 7 := (card_le_card (subset_univ S)).trans (by rw [card_univ, Fintype.card_fin])
    change S.card ≤ 1; omega
  have h11_5 : n3 = 5 → (univ.filter fun c : Fin 7 => 11 ≤ w c).card ≤ 1 := fun hn5 => by
    let S := univ.filter fun c : Fin 7 => 11 ≤ w c
    have h1 : 11 * S.card ≤ ∑ c ∈ S, w c := by
      calc 11 * S.card = ∑ _c ∈ S, 11 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S, w c := sum_le_sum fun c hc => (mem_filter.mp hc).2
    have h2 := hsub_sum S
    have hS7 : S.card ≤ 7 := (card_le_card (subset_univ S)).trans (by rw [card_univ, Fintype.card_fin])
    change S.card ≤ 1; omega
  have h11_6 : n3 = 6 → (univ.filter fun c : Fin 7 => 11 ≤ w c).card ≤ 2 := fun hn6 => by
    let S := univ.filter fun c : Fin 7 => 11 ≤ w c
    have h1 : 11 * S.card ≤ ∑ c ∈ S, w c := by
      calc 11 * S.card = ∑ _c ∈ S, 11 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S, w c := sum_le_sum fun c hc => (mem_filter.mp hc).2
    have h2 := hsub_sum S
    have hS7 : S.card ≤ 7 := (card_le_card (subset_univ S)).trans (by rw [card_univ, Fintype.card_fin])
    change S.card ≤ 2; omega
  have h11_pair : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → 11 ≤ w c₁ → 11 ≤ w c₂ →
      n3 = 6 ∧ w c₁ = 11 ∧ w c₂ = 11 ∧ a c₁ = 2 ∧ a c₂ = 2 ∧ b c₁ = 1 ∧ b c₂ = 1 ∧
      (∀ c : Fin 7, c ≠ c₁ → c ≠ c₂ → w c ≤ 4) := fun c₁ c₂ hne h1 h2 => by
    let S : Finset (Fin 7) := {c₁, c₂}
    have hSc : S.card = 2 := card_pair hne
    have hSsum : ∑ c ∈ S, w c = w c₁ + w c₂ := sum_pair hne
    have hbd := hsub_sum S
    rw [hSc, hSsum] at hbd
    have hn6 : n3 = 6 := by omega
    have hcnt_pair : (a c₁ + b c₁) + (a c₂ + b c₂) + 5 ≤ 5 + n3 := by
      have hsp : ∑ c : Fin 7, (a c + b c) = ∑ c ∈ S, (a c + b c) + ∑ c ∈ univ \ S, (a c + b c) :=
        (sum_sdiff (subset_univ S)).symm.trans (add_comm _ _)
      rw [sum_pair hne] at hsp
      have hR : 5 ≤ ∑ c ∈ univ \ S, (a c + b c) := by
        calc 5 = (univ \ S).card := by rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hSc]
          _ = ∑ _c ∈ univ \ S, 1 := by simp
          _ ≤ ∑ c ∈ univ \ S, (a c + b c) := sum_le_sum fun c _ => hcnt_ge1 c
      omega
    have ha1 := ha_le2 c₁; have ha2 := ha_le2 c₂
    have he1 := hw_eq c₁; have he2 := hw_eq c₂
    have hw1 : w c₁ = 11 := by omega
    have hw2 : w c₂ = 11 := by omega
    have hrest : ∀ c : Fin 7, c ≠ c₁ → c ≠ c₂ → w c ≤ 4 := fun c hc1 hc2 => by
      let T : Finset (Fin 7) := insert c S
      have hcS : c ∉ S := by simp [S, hc1, hc2]
      have hTc : T.card = 3 := by rw [card_insert_of_notMem hcS, hSc]
      have hTsum : ∑ x ∈ T, w x = w c + (w c₁ + w c₂) := by rw [sum_insert hcS, hSsum]
      have hbdT := hsub_sum T; rw [hTc, hTsum] at hbdT; omega
    exact ⟨hn6, hw1, hw2, by omega, by omega, by omega, by omega, hrest⟩
  exact ⟨hsum_w, hsplit_w, hH_le, hL_ge, h12_le1, h11_5, h11_6, h11_pair⟩

-- ZERO-exception schedule feasibility for n_3 in {5, 6}!
set_option maxHeartbeats 1200000 in
lemma sched_feasible_h2 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hn3_lo : 5 ≤ (L.filter fun b => b.card = 3).card)
    (hn3_hi : (L.filter fun b => b.card = 3).card ≤ 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hinter : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ →
      ((((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₁).biUnion fun A => A.1) ∩
       (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c₂).biUnion fun A => A.1)).Nonempty)
    (hlight1 : ∀ c : Fin 7,
      (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion fun A => A.1).card ≤ 4 →
      ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card = 1)
    (a b : Fin 7 → ℕ)
    (ha_def : ∀ c : Fin 7, a c = ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c ∧ A.1.card = 4).card)
    (hb_def : ∀ c : Fin 7, b c = ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c ∧ A.1.card = 3).card)
    (hw_eq : ∀ c : Fin 7,
      (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion fun A => A.1).card = 4 * a c + 3 * b c)
    (hcnt_eq : ∀ c : Fin 7,
      ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card = a c + b c)
    (ha_le2 : ∀ c : Fin 7, a c ≤ 2)
    (hsum_a : ∑ c : Fin 7, a c = 5)
    (hsum_b : ∑ c : Fin 7, b c = (L.filter fun b => b.card = 3).card)
    (hw_ge3 : ∀ c : Fin 7, 3 ≤ (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion fun A => A.1).card)
    (s : Fin 13) (F : Finset (Fin 13))
    (hsF : s ∈ F)
    (hsmax : ∀ v ∈ univ.filter (fun v : Fin 13 =>
      2 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 3),
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ (L.filter fun e => e.card = 2 ∧ s ∈ e).card) :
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
  let n3 := (L.filter fun b => b.card = 3).card
  let w := fun c : Fin 7 => (S c).card
  let av := fun c : Fin 7 => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
  have hdeg12 : ∀ x : Fin 13, d2 x + 3 * d4 x + 2 * d3 x = 12 := fun x => deg_eq_12_gen L hsize hlin hcov hb4 x
  have hq3 : 2 * d4 v + d3 v ≤ 3 := (mem_filter.mp hvP).2
  have hprof := profile_bounds_h2 hw_eq ha_le2 hsum_a hsum_b hn3_lo hn3_hi hw_ge3
  obtain ⟨hsum_w, hw_split, hH_le, hL_ge, h12_le1, h11_5, h11_6, h11_pair⟩ := hprof
  -- Count of colors containing v equals d4 v + d3 v:
  have hS_cnt : ∀ x : Fin 13, (univ.filter fun c : Fin 7 => x ∈ S c).card = d4 x + d3 x := fun x => by
    let Bx := L3.attach.filter fun A => x ∈ A.1
    have himg : univ.filter (fun c : Fin 7 => x ∈ S c) = Bx.image c3 := by
      ext c; simp only [S, Bx, mem_filter, mem_univ, true_and, mem_biUnion, mem_attach, mem_image]
      constructor
      · rintro ⟨A, hAc, hxA⟩; exact ⟨A, hxA, hAc⟩
      · rintro ⟨A, hxA, rfl⟩; exact ⟨A, rfl, hxA⟩
    rw [himg, card_image_of_injOn (fun A hA B hB hEq => by
      by_contra hne
      exact hc3 A B hne ⟨x, mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hA)).2, (mem_filter.mp (mem_coe.mp hB)).2⟩⟩ hEq)]
    have h1 : Bx.card = (L.filter fun b => 3 ≤ b.card ∧ x ∈ b).card :=
      card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2.2⟩, rfl⟩)
    have hu : (L.filter fun b => 3 ≤ b.card ∧ x ∈ b) =
        (L.filter fun b => b.card = 4 ∧ x ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ x ∈ b) := by
      ext blk; simp only [mem_filter, mem_union]; constructor
      · rintro ⟨hbL, hb3, hxb⟩; have := hb4 blk hbL; by_cases h4 : blk.card = 4; exact Or.inl ⟨hbL, h4, hxb⟩; exact Or.inr ⟨hbL, by omega, hxb⟩
      · rintro (⟨hbL, h4, hxb⟩ | ⟨hbL, h3, hxb⟩) <;> exact ⟨hbL, by omega, hxb⟩
    have hd : Disjoint (L.filter fun b => b.card = 4 ∧ x ∈ b) (L.filter fun b => b.card = 3 ∧ x ∈ b) :=
      disjoint_left.mpr fun blk h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    rw [h1, hu, card_union_of_disjoint hd]
  -- Light-color Hbonus: every Light color containing v contributes +1 to avail_ge_with_multibonus!
  let Lv : Finset (Fin 7) := univ.filter fun c' : Fin 7 => w c' ≤ 4 ∧ v ∈ S c'
  have hav_ge_Lv : ∀ c : Fin 7, v ∉ S c → d2 v + Lv.card ≤ av c + w c := fun c hvS => by
    have hmb := avail_ge_with_multibonus L hlin v (S c) hvS
    -- Map each c' in Lv to its unique block B in L3 containing v (which meets S c at a vertex != v!)
    have hLv_le : Lv.card ≤ (L.filter fun blk => 3 ≤ blk.card ∧ v ∈ blk ∧ (blk ∩ S c).Nonempty).card := by
      have hexB : ∀ c' ∈ Lv, ∃ blk ∈ L.filter (fun blk => 3 ≤ blk.card ∧ v ∈ blk ∧ (blk ∩ S c).Nonempty),
          ∃ A : ↑L3, A.1 = blk ∧ c3 A = c' := fun c' hc' => by
        obtain ⟨_, hw4, hvSc'⟩ := mem_filter.mp hc'
        have h1 := hlight1 c' hw4
        obtain ⟨A, hAeq⟩ := card_eq_one.mp h1
        have hAm : A ∈ L3.attach.filter fun X => c3 X = c' := hAeq ▸ mem_singleton_self A
        have hcA : c3 A = c' := (mem_filter.mp hAm).2
        have hSc'_eq : S c' = A.1 := by dsimp only [S]; rw [hAeq, singleton_biUnion]
        have hvA : v ∈ A.1 := hSc'_eq ▸ hvSc'
        have hne_cc : c' ≠ c := fun h => hvS (h ▸ hvSc')
        have hne_int := hinter c' c hne_cc
        change (S c' ∩ S c).Nonempty at hne_int
        rw [hSc'_eq] at hne_int
        exact ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, hvA, hne_int⟩, ⟨A, rfl, hcA⟩⟩
      let f : {c' : Fin 7 // c' ∈ Lv} →
          {blk : Finset (Fin 13) // blk ∈ L.filter fun blk => 3 ≤ blk.card ∧ v ∈ blk ∧ (blk ∩ S c).Nonempty} :=
        fun x => ⟨(hexB x.1 x.2).choose, (hexB x.1 x.2).choose_spec.1⟩
      have hfinj : Function.Injective f := fun x y hxy => by
        obtain ⟨Ax, hAx1, hAxc⟩ := (hexB x.1 x.2).choose_spec.2
        obtain ⟨Ay, hAy1, hAyc⟩ := (hexB y.1 y.2).choose_spec.2
        have hAB : Ax = Ay := Subtype.ext (hAx1.trans ((congrArg Subtype.val hxy).trans hAy1.symm))
        exact Subtype.ext (hAxc.symm.trans ((congrArg c3 hAB).trans hAyc))
      have hle := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_coe, Fintype.card_coe] at hle; exact hle
    dsimp only at hmb
    change d2 v + (L.filter fun blk => 3 ≤ blk.card ∧ v ∈ blk ∧ (blk ∩ S c).Nonempty).card ≤ av c + w c at hmb
    omega
  let Good := univ.filter fun c : Fin 7 => v ∉ S c ∧ 1 ≤ av c
  let Bad := univ.filter fun c : Fin 7 => v ∉ S c ∧ d2 v + Lv.card ≤ w c
  have hGood_lb : (univ.filter fun c : Fin 7 => v ∉ S c).card - Bad.card ≤ Good.card := by
    have hsubG : Good ⊆ univ.filter fun c : Fin 7 => v ∉ S c := fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2.1⟩
    have hsubB : (univ.filter fun c : Fin 7 => v ∉ S c) \ Good ⊆ Bad := fun c hc => by
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hc
      have hvS := (mem_filter.mp h1).2
      refine mem_filter.mpr ⟨mem_univ c, hvS, ?_⟩
      by_contra hlt
      have := hav_ge_Lv c hvS
      exact h2 (mem_filter.mpr ⟨mem_univ c, hvS, by omega⟩)
    have hc1 := card_le_card hsubB
    rw [card_sdiff_of_subset hsubG] at hc1; omega
  have hnotS : (univ.filter fun c : Fin 7 => v ∉ S c).card = 7 - (d4 v + d3 v) := by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun c => v ∈ S c)
    rw [card_univ, Fintype.card_fin, hS_cnt v] at hsp; omega
  -- Helper: Heavy colors NOT containing v have weight sum + 3*(7 - ...) <= 20 + 3*n3!
  -- Specifically, count of colors c with w c >= T and v not in S c:
  -- Notice Lv = (univ.filter (v in S)) \ Heavy_v, so |Heavy_v| + |Lv| = d4 v + d3 v!
  let Hv : Finset (Fin 7) := univ.filter fun c : Fin 7 => 6 ≤ w c ∧ v ∈ S c
  have hHv_Lv : Hv.card + Lv.card = d4 v + d3 v := by
    have hu : Lv ∪ Hv = univ.filter fun c : Fin 7 => v ∈ S c := by
      ext c; simp only [Lv, Hv, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; rcases hw_split c with h4 | h6; exact Or.inl ⟨h4, h⟩; exact Or.inr ⟨h6, h⟩
    have hd : Disjoint Lv Hv := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    have := card_union_of_disjoint hd
    rw [hu, hS_cnt v] at this; omega
  have hBad_Hv_disj : Disjoint Bad Hv := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.2
  have hBad_sum : (d2 v + Lv.card) * Bad.card + 6 * Hv.card + 3 * (7 - Bad.card - Hv.card) ≤ 20 + 3 * n3 := by
    have hB : (d2 v + Lv.card) * Bad.card ≤ ∑ c ∈ Bad, w c := by
      calc _ = ∑ _c ∈ Bad, (d2 v + Lv.card) := by simp [mul_comm]
        _ ≤ ∑ c ∈ Bad, w c := sum_le_sum fun c hc => (mem_filter.mp hc).2.2
    have hH : 6 * Hv.card ≤ ∑ c ∈ Hv, w c := by
      calc _ = ∑ _c ∈ Hv, 6 := by simp [mul_comm]
        _ ≤ ∑ c ∈ Hv, w c := sum_le_sum fun c hc => (mem_filter.mp hc).2.1
    have hR : 3 * (univ \ (Bad ∪ Hv)).card ≤ ∑ c ∈ univ \ (Bad ∪ Hv), w c := by
      calc _ = ∑ _c ∈ univ \ (Bad ∪ Hv), 3 := by simp [mul_comm]
        _ ≤ ∑ c ∈ univ \ (Bad ∪ Hv), w c := sum_le_sum fun c _ => hw_ge3 c
    have hsp : ∑ c : Fin 7, w c = ∑ c ∈ Bad ∪ Hv, w c + ∑ c ∈ univ \ (Bad ∪ Hv), w c :=
      (sum_sdiff (subset_univ (Bad ∪ Hv))).symm.trans (add_comm _ _)
    rw [sum_union hBad_Hv_disj] at hsp
    have hcs : (univ \ (Bad ∪ Hv)).card = 7 - Bad.card - Hv.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hBad_Hv_disj]; omega
    have hle7 : Bad.card + Hv.card ≤ 7 := by
      rw [← card_union_of_disjoint hBad_Hv_disj]
      exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    change ∑ c : Fin 7, w c = 20 + 3 * n3 at hsum_w
    omega
  change need v ≤ Good.card
  -- Case split on (d4 v, d3 v) using 2*d4 v + d3 v <= 3!
  have h12v := hdeg12 v
  by_cases hd2_12 : d2 v = 12
  · -- By hW12, at most one vertex has d2 = 12, so v = s ∈ F, need v = 6!
    have hvs : v = s := by
      by_contra hne
      have h12s := hdeg12 s
      have hds12 : d2 s = 12 := by have := hsmax v hvP; change d2 v ≤ d2 s at this; omega
      have hsub : L3.biUnion id ⊆ (univ.erase v).erase s := fun x hx => by
        obtain ⟨blk, hblk, hxblk⟩ := mem_biUnion.mp hx
        refine mem_erase.mpr ⟨fun hxs => ?_, mem_erase.mpr ⟨fun hxv => ?_, mem_univ x⟩⟩
        · subst hxs
          have hpos : 1 ≤ d4 x + d3 x := by
            have := hb4 blk (mem_filter.mp hblk).1; have := (mem_filter.mp hblk).2
            by_cases h4 : blk.card = 4
            · have : 1 ≤ d4 x := card_pos.mpr ⟨blk, mem_filter.mpr ⟨(mem_filter.mp hblk).1, h4, hxblk⟩⟩; omega
            · have : 1 ≤ d3 x := card_pos.mpr ⟨blk, mem_filter.mpr ⟨(mem_filter.mp hblk).1, by omega, hxblk⟩⟩; omega
          omega
        · subst hxv
          have hpos : 1 ≤ d4 x + d3 x := by
            have := hb4 blk (mem_filter.mp hblk).1; have := (mem_filter.mp hblk).2
            by_cases h4 : blk.card = 4
            · have : 1 ≤ d4 x := card_pos.mpr ⟨blk, mem_filter.mpr ⟨(mem_filter.mp hblk).1, h4, hxblk⟩⟩; omega
            · have : 1 ≤ d3 x := card_pos.mpr ⟨blk, mem_filter.mpr ⟨(mem_filter.mp hblk).1, by omega, hxblk⟩⟩; omega
          omega
      have hc := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, mem_univ s⟩),
        card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
      change 12 ≤ (L3.biUnion id).card at hW12; omega
    have hvF : v ∈ F := hvs ▸ hsF
    have hnd : need v = 6 := by dsimp only [need]; rw [if_pos hvP, if_pos hvF]; omega
    have hBad_le1 : Bad.card ≤ 1 := by
      have hsub : Bad ⊆ univ.filter fun c : Fin 7 => 12 ≤ w c := fun c hc =>
        mem_filter.mpr ⟨mem_univ c, by have := (mem_filter.mp hc).2.2; omega⟩
      exact (card_le_card hsub).trans h12_le1
    omega
  · by_cases h10 : d2 v = 10
    · -- (0, 1, 10): need v <= 5 (4 if v in F). Only exception: Bad.card = 2, Lv = 1, w c1 = w c2 = 11, v not in F!
      have hd40 : d4 v = 0 := by omega
      have hd31 : d3 v = 1 := by omega
      have hnd_le5 : need v ≤ 5 := by dsimp only [need]; rw [if_pos hvP]; split_ifs <;> omega
      by_cases hBad2 : Bad.card ≤ 1
      · omega
      · -- Bad.card >= 2! By hBad_sum, (10 + Lv.card) * Bad.card + 6 * Hv.card + 3 * (7 - Bad - Hv) <= 38!
        -- So Lv.card = 1, Hv.card = 0, Bad.card = 2, n3 = 6, both c in Bad have w c = 11!
        have hcnt_bd : 2 * Bad.card + Hv.card ≤ 4 := by
          have hcnt_sum : ∑ c : Fin 7, (a c + b c) = 5 + n3 := by rw [sum_add_distrib, hsum_a, hsum_b]
          have hB3 : 3 * Bad.card ≤ ∑ c ∈ Bad, (a c + b c) := by
            calc _ = ∑ _c ∈ Bad, 3 := by simp [mul_comm]
              _ ≤ ∑ c ∈ Bad, (a c + b c) := sum_le_sum fun c hc => by
                have h10c : 10 ≤ w c := by have := (mem_filter.mp hc).2.2; omega
                have hwc : w c = 4 * a c + 3 * b c := hw_eq c
                have := ha_le2 c; omega
          have hH2 : 2 * Hv.card ≤ ∑ c ∈ Hv, (a c + b c) := by
            calc _ = ∑ _c ∈ Hv, 2 := by simp [mul_comm]
              _ ≤ ∑ c ∈ Hv, (a c + b c) := sum_le_sum fun c hc => by
                have h6c : 6 ≤ w c := (mem_filter.mp hc).2.1
                have hwc : w c = 4 * a c + 3 * b c := hw_eq c; omega
          have hR1 : (univ \ (Bad ∪ Hv)).card ≤ ∑ c ∈ univ \ (Bad ∪ Hv), (a c + b c) := by
            calc _ = ∑ _c ∈ univ \ (Bad ∪ Hv), 1 := by simp
              _ ≤ ∑ c ∈ univ \ (Bad ∪ Hv), (a c + b c) := sum_le_sum fun c _ => by
                have hwc : w c = 4 * a c + 3 * b c := hw_eq c
                have hwc3 : 3 ≤ w c := hw_ge3 c; omega
          have hsp : ∑ c : Fin 7, (a c + b c) = ∑ c ∈ Bad ∪ Hv, (a c + b c) + ∑ c ∈ univ \ (Bad ∪ Hv), (a c + b c) :=
            (sum_sdiff (subset_univ (Bad ∪ Hv))).symm.trans (add_comm _ _)
          rw [sum_union hBad_Hv_disj] at hsp
          have hcs : (univ \ (Bad ∪ Hv)).card = 7 - Bad.card - Hv.card := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hBad_Hv_disj]; omega
          have hle7 : Bad.card + Hv.card ≤ 7 := by
            rw [← card_union_of_disjoint hBad_Hv_disj]
            exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
          have hn6 : n3 ≤ 6 := hn3_hi
          omega
        have hLv1 : Lv.card = 1 := by omega
        have hBad_eq2 : Bad.card = 2 := by omega
        -- If either c1 or c2 in Bad actually has av c >= 1, then Good.card >= 5!
        by_contra hlt
        obtain ⟨c₁, c₂, hne12, hBad_eq⟩ := card_eq_two.mp hBad_eq2
        have hc1B : c₁ ∈ Bad := hBad_eq ▸ mem_insert_self c₁ {c₂}
        have hc2B : c₂ ∈ Bad := hBad_eq ▸ mem_insert_of_mem (mem_singleton_self c₂)
        have hvSc1 : v ∉ S c₁ := (mem_filter.mp hc1B).2.1
        have hvSc2 : v ∉ S c₂ := (mem_filter.mp hc2B).2.1
        have hw1_11 : 11 ≤ w c₁ := by have := (mem_filter.mp hc1B).2.2; omega
        have hw2_11 : 11 ≤ w c₂ := by have := (mem_filter.mp hc2B).2.2; omega
        obtain ⟨hn6, hw1eq, hw2eq, ha1_2, ha2_2, hb1_1, hb2_1, hrest4⟩ := h11_pair c₁ c₂ hne12 hw1_11 hw2_11
        -- Both c1 and c2 must have av c = 0 (otherwise Good.card >= 5):
        have hav_zero : ∀ c ∈ Bad, av c = 0 := fun c hcB => by
          by_contra hpos
          have hcGood : c ∈ Good := mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hcB).2.1, by omega⟩
          have hsubG : Good ⊆ univ.filter fun x : Fin 7 => v ∉ S x := fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
          have hsubB : (univ.filter fun x : Fin 7 => v ∉ S x) \ Good ⊆ Bad.erase c := fun x hx => by
            obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
            have hne_xc : x ≠ c := fun h => h2 (h ▸ hcGood)
            have hxS := (mem_filter.mp h1).2
            refine mem_erase.mpr ⟨hne_xc, mem_filter.mpr ⟨mem_univ x, hxS, ?_⟩⟩
            by_contra hlt2; have := hav_ge_Lv x hxS; exact h2 (mem_filter.mpr ⟨mem_univ x, hxS, by omega⟩)
          have hc_le := card_le_card hsubB
          rw [card_sdiff_of_subset hsubG, card_erase_of_mem hcB] at hc_le; omega
        have hav1_0 : av c₁ = 0 := hav_zero c₁ hc1B
        have hav2_0 : av c₂ = 0 := hav_zero c₂ hc2B
        -- Also v not in F (otherwise need v = 4 <= Good.card)!
        have hvnF : v ∉ F := fun hvF => by
          have : need v = 4 := by dsimp only [need]; rw [if_pos hvP, if_pos hvF]; omega
          omega
        have hvs : v ≠ s := fun h => hvnF (h ▸ hsF)
        -- By magic_w0_w1_a2_bound with a c1 = 2, a c2 = 2: 3*|W0| + |W1| + 2 <= 9 => |W0| <= 2!
        -- Wait: we don't even need W0! Look directly at s (with d2 s >= 10, so d4 s = 0, d3 s <= 1):
        have hds_ge10 : 10 ≤ d2 s := by have := hsmax v hvP; change d2 v ≤ d2 s at this; omega
        have h12s := hdeg12 s
        have hs_d40 : d4 s = 0 := by omega
        have hs_d3_le1 : d3 s ≤ 1 := by omega
        -- For c in {c1, c2}: w c = 11 and v ∉ S c and av c = 0 => the unique vertex u ∈ univ \ (insert v (S c))
        -- is NOT L2-adjacent to v, so u lies in v's unique 3-block B_v!
        -- First get v's unique 3-block Bv (from Lv.card = 1):
        obtain ⟨cL, hcL_eq⟩ := card_eq_one.mp hLv1
        have hcL_mem : cL ∈ Lv := hcL_eq ▸ mem_singleton_self cL
        obtain ⟨_, hwL4, hvScL⟩ := mem_filter.mp hcL_mem
        obtain ⟨Bv, hBveq⟩ := card_eq_one.mp (hlight1 cL hwL4)
        have hBvm : Bv ∈ L3.attach.filter fun X => c3 X = cL := hBveq ▸ mem_singleton_self Bv
        have hScL_eq : S cL = Bv.1 := by dsimp only [S]; rw [hBveq, singleton_biUnion]
        have hvBv : v ∈ Bv.1 := hScL_eq ▸ hvScL
        have hBv3 : Bv.1.card = 3 := by
          have h1 := (mem_filter.mp Bv.2).2; have h2 := hb4 Bv.1 (mem_filter.mp Bv.2).1
          by_contra hne3
          have h4 : Bv.1.card = 4 := by omega
          have : 1 ≤ d4 v := card_pos.mpr ⟨Bv.1, mem_filter.mpr ⟨(mem_filter.mp Bv.2).1, h4, hvBv⟩⟩
          omega
        -- Any x != v with x ∉ S c (for c in {c1, c2}) must lie in Bv.1!
        have hnotS_in_Bv : ∀ c ∈ Bad, ∀ x : Fin 13, x ≠ v → x ∉ S c → x ∈ Bv.1 := fun c hcB x hxv hxSc => by
          have hav0 := hav_zero c hcB
          obtain ⟨e, heL, hve, hxe⟩ := hcov v x hxv.symm
          have he2_not : e.card ≠ 2 := fun he2 => by
            have he_eq : e = {v, x} := (eq_of_subset_of_card_le
              (insert_subset hve (singleton_subset_iff.mpr hxe)) (by rw [card_pair hxv.symm, he2])).symm
            have hdisj : Disjoint e (S c) := by
              rw [he_eq]; exact disjoint_left.mpr fun z hz1 hz2 => by
                rcases mem_insert.mp hz1 with rfl | hz'
                · exact (mem_filter.mp hcB).2.1 hz2
                · exact hxSc ((mem_singleton.mp hz') ▸ hz2)
            have hpos : 1 ≤ av c := card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, hve⟩, hdisj⟩⟩
            omega
          have he3 : 3 ≤ e.card := by have := hsize e heL; omega
          have he_eq_Bv : e = Bv.1 := by
            by_contra hne_e
            have h4not : e.card ≠ 4 := fun h4 => by
              have : 1 ≤ d4 v := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h4, hve⟩⟩; omega
            have he3eq : e.card = 3 := by have := hb4 e heL; omega
            have h2le : 2 ≤ d3 v := by
              have hsub : ({e, Bv.1} : Finset (Finset (Fin 13))) ⊆ L.filter fun blk => blk.card = 3 ∧ v ∈ blk :=
                insert_subset (mem_filter.mpr ⟨heL, he3eq, hve⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp Bv.2).1, hBv3, hvBv⟩))
              have := card_le_card hsub; rw [card_pair hne_e] at this; exact this
            omega
          exact he_eq_Bv ▸ hxe
        -- Now check s: d4 s = 0, d3 s <= 1!
        -- Can s be in BOTH S c1 and S c2? NO, because s is in at most d4 s + d3 s <= 1 color!
        have hs_not_both : s ∉ S c₁ ∨ s ∉ S c₂ := by
          by_contra hboth; push Not at hboth
          have h2le : 2 ≤ (univ.filter fun c : Fin 7 => s ∈ S c).card := by
            have hsub : ({c₁, c₂} : Finset (Fin 7)) ⊆ univ.filter fun c => s ∈ S c :=
              insert_subset (mem_filter.mpr ⟨mem_univ c₁, hboth.1⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c₂, hboth.2⟩))
            have := card_le_card hsub; rw [card_pair hne12] at this; exact this
          rw [hS_cnt s] at h2le; omega
        -- WLOG s not in S c (for one of c1, c2) => s in Bv.1!
        have hs_in_Bv : s ∈ Bv.1 := by
          rcases hs_not_both with h1 | h2
          · exact hnotS_in_Bv c₁ hc1B s hvs.symm h1
          · exact hnotS_in_Bv c₂ hc2B s hvs.symm h2
        -- Since s in Bv.1 = S cL, s is in color cL (and d4 s + d3 s <= 1 => ONLY color cL)!
        have hs_only_cL : ∀ c : Fin 7, s ∈ S c → c = cL := fun c hsc => by
          by_contra hne_c
          have h2le : 2 ≤ (univ.filter fun x : Fin 7 => s ∈ S x).card := by
            have hsub : ({c, cL} : Finset (Fin 7)) ⊆ univ.filter fun x => s ∈ S x :=
              insert_subset (mem_filter.mpr ⟨mem_univ c, hsc⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ cL, hScL_eq.symm ▸ hs_in_Bv⟩))
            have := card_le_card hsub; rw [card_pair hne_c] at this; exact this
          rw [hS_cnt s] at h2le; omega
        have hs_not_c1 : s ∉ S c₁ := fun h => by
          have := hs_only_cL c₁ h; subst this; omega
        have hs_not_c2 : s ∉ S c₂ := fun h => by
          have := hs_only_cL c₂ h; subst this; omega
        -- Therefore BOTH S c1 and S c2 equal univ \ {v, s}!
        have hS1_eq : S c₁ = (univ.erase v).erase s :=
          eq_of_subset_of_card_le (fun x hx => mem_erase.mpr ⟨fun h => hs_not_c1 (h ▸ hx),
            mem_erase.mpr ⟨fun h => hvSc1 (h ▸ hx), mem_univ x⟩⟩)
            (by rw [card_erase_of_mem (mem_erase.mpr ⟨hvs.symm, mem_univ s⟩),
              card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; exact hw1eq.ge)
        have hS2_eq : S c₂ = (univ.erase v).erase s :=
          eq_of_subset_of_card_le (fun x hx => mem_erase.mpr ⟨fun h => hs_not_c2 (h ▸ hx),
            mem_erase.mpr ⟨fun h => hvSc2 (h ▸ hx), mem_univ x⟩⟩)
            (by rw [card_erase_of_mem (mem_erase.mpr ⟨hvs.symm, mem_univ s⟩),
              card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; exact hw2eq.ge)
        have hsub21 : S c₂ ⊆ S c₁ := by rw [hS1_eq, hS2_eq]
        have hcnt1_3 : (L3.attach.filter fun A => c3 A = c₁).card ≤ 3 := by
          have hce := hcnt_eq c₁
          change (L3.attach.filter fun A => c3 A = c₁).card = a c₁ + b c₁ at hce; omega
        exact not_subset_S_of_a_ge1_cnt3 L hlin c3 hne12 (by rw [← ha_def c₂]; omega) hcnt1_3 hsub21
    · -- All other (d4 v, d3 v) in P*: (1, 0, 9), (0, 2, 8), (1, 1, 7), (0, 3, 6)
      have hnd_le : need v ≤ d2 v - 5 := by dsimp only [need]; rw [if_pos hvP]; split_ifs <;> omega
      have hle7 : Bad.card + Hv.card ≤ 7 := by
        rw [← card_union_of_disjoint hBad_Hv_disj]
        exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      have h21 : 3 * (7 - Bad.card - Hv.card) + 3 * Bad.card + 3 * Hv.card = 21 := by omega
      have hn6 : n3 ≤ 6 := hn3_hi
      by_cases h9 : d2 v = 9
      · have : Bad.card ≤ 2 := by nlinarith only [hBad_sum, hHv_Lv, hle7, h21, h9, h12v, hq3, hn6]
        omega
      · by_cases h8 : d2 v = 8
        · have : Bad.card ≤ 2 := by nlinarith only [hBad_sum, hHv_Lv, hle7, h21, h8, h12v, hq3, hn6]
          omega
        · by_cases h7 : d2 v = 7
          · have : Bad.card ≤ 3 := by nlinarith only [hBad_sum, hHv_Lv, hle7, h21, h7, h12v, hq3, hn6]
            omega
          · have h6 : d2 v = 6 := by omega
            have : Bad.card ≤ 3 := by nlinarith only [hBad_sum, hHv_Lv, hle7, h21, h6, h12v, hq3, hn6]
            omega

end E19L1H1H2

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-- `H1`: `n = 13`, `n_4 = 5`, `|L_3| = 10` (`n_3 = 5`), `¬ ∃ 6-col`, `∃ 7-col`. -/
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
  L3.card = 10 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- `H2`: `n = 13`, `n_4 = 5`, `|L_3| = 11` (`n_3 = 6`), `¬ ∃ 6-col`, `∃ 7-col`. -/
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
  L3.card = 11 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7
  dsimp only [L3] at hL3lo hL3hi
  by_cases h10 : (L.filter fun b => 3 ≤ b.card).card = 10
  · exact h1 L hsize hlin hcov hMcore h10 hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7
  · exact h2 L hsize hlin hcov hMcore (by omega) hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

end
