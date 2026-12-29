import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2` (`4 ≤ |P|`, `|Q10| ≤ 1`)

We prove the `4 ≤ |P|`, `|Q10| ≤ 1` case directly by contradicting `hMcore` via a `k = 7` precover
derived from any proper 7-coloring `c3 : ↑L3 → Fin 7`.
-/

section

open Finset
open scoped Classical

private lemma card_inter_ge_fin7 (A B : Finset (Fin 7)) :
    A.card + B.card ≤ (A ∩ B).card + 7 := by
  have h1 := card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ 7 := by
    calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin 7)).card := card_le_card (subset_univ _)
      _ = 7 := by simp
  omega

private lemma hall3_clean {α : Type*} [DecidableEq α] (A B C : Finset α)
    (hA : 1 ≤ A.card) (hB : 1 ≤ B.card) (hC : 1 ≤ C.card)
    (hAB : 2 ≤ (A ∪ B).card) (hAC : 2 ≤ (A ∪ C).card) (hBC : 2 ≤ (B ∪ C).card)
    (hABC : 3 ≤ (A ∪ B ∪ C).card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  -- Clean direct proof without nested dead branches
  by_cases h1 : ∃ c ∈ C, 2 ≤ ((A.erase c) ∪ (B.erase c)).card ∧ 1 ≤ (A.erase c).card ∧ 1 ≤ (B.erase c).card
  · obtain ⟨c, hcC, hABc, hAc, hBc⟩ := h1
    by_cases hA1 : (A.erase c).card = 1
    · obtain ⟨a, haEq⟩ := card_eq_one.mp hA1
      have ha_m : a ∈ A.erase c := haEq ▸ mem_singleton_self a
      have hne : ∃ b ∈ B.erase c, b ≠ a := by
        by_contra hall; push Not at hall
        have hsub : A.erase c ∪ B.erase c ⊆ {a} := by
          intro x hx; rcases mem_union.mp hx with hxa | hxb
          · exact haEq ▸ hxa
          · exact mem_singleton.mpr (hall x hxb)
        have := card_le_card hsub; simp at this; omega
      obtain ⟨b, hb_m, hba⟩ := hne
      exact ⟨a, (mem_erase.mp ha_m).2, b, (mem_erase.mp hb_m).2, c, hcC,
        Ne.symm hba, (mem_erase.mp ha_m).1, (mem_erase.mp hb_m).1⟩
    · obtain ⟨b, hb_m⟩ := card_pos.mp (by omega : 0 < (B.erase c).card)
      obtain ⟨a, ha_m, hab⟩ := exists_mem_ne (by omega : 1 < (A.erase c).card) b
      exact ⟨a, (mem_erase.mp ha_m).2, b, (mem_erase.mp hb_m).2, c, hcC,
        hab, (mem_erase.mp ha_m).1, (mem_erase.mp hb_m).1⟩
  · push Not at h1
    exfalso
    -- Every c ∈ C fails one of the 3 conditions.
    -- If C has c with (A.erase c).card = 0, then A = {c}; similarly B = {c}.
    -- Otherwise every c ∈ C has ((A ∪ B).erase c).card ≤ 1, so (A ∪ B).card = 2 and c ∈ A ∪ B!
    have hCsub : C ⊆ A ∪ B := by
      intro c hcC
      by_contra hnc
      have hncA : c ∉ A := fun h => hnc (mem_union_left _ h)
      have hncB : c ∉ B := fun h => hnc (mem_union_right _ h)
      have hAe : A.erase c = A := erase_eq_of_notMem hncA
      have hBe : B.erase c = B := erase_eq_of_notMem hncB
      have := h1 c hcC; rw [hAe, hBe] at this; omega
    have hAB3 : 3 ≤ (A ∪ B).card := by
      have : A ∪ B ∪ C = A ∪ B := union_eq_left.mpr hCsub
      rw [this] at hABC; omega
    obtain ⟨c, hcC⟩ := card_pos.mp (by omega : 0 < C.card)
    have hU : (A.erase c ∪ B.erase c) = (A ∪ B).erase c := by
      ext x; simp only [mem_union, mem_erase]; tauto
    have hU2 : 2 ≤ (A.erase c ∪ B.erase c).card := by
      rw [hU]; have := card_erase_add_one (hCsub hcC); omega
    have hfail := h1 c hcC hU2
    by_cases hAc : 1 ≤ (A.erase c).card
    · have hB0 : (B.erase c).card = 0 := by have := hfail hAc; omega
      have hBsub : B ⊆ {c} := fun x hx => by
        by_contra hxc; have := mem_erase.mpr ⟨mem_singleton.not.mp hxc, hx⟩
        exact absurd (card_pos.mpr ⟨x, this⟩) (by omega)
      have hBeq : B = {c} := Subset.antisymm hBsub (by
        intro x hx; rw [mem_singleton.mp hx]
        by_contra hncB; rw [erase_eq_of_notMem hncB] at hB0; omega)
      -- Since B = {c}, (B ∪ C).card ≥ 2 gives c' ∈ C with c' ≠ c.
      obtain ⟨c', hc'C, hc'ne⟩ : ∃ c' ∈ C, c' ≠ c := by
        by_contra hno; push Not at hno
        have hsub : B ∪ C ⊆ {c} := by
          intro x hx; rcases mem_union.mp hx with hxB | hxC
          · exact hBsub hxB
          · exact mem_singleton.mpr (hno x hxC)
        have := card_le_card hsub; simp at this; omega
      have hU' : 2 ≤ (A.erase c' ∪ B.erase c').card := by
        have hUe : A.erase c' ∪ B.erase c' = (A ∪ B).erase c' := by
          ext x; simp only [mem_union, mem_erase]; tauto
        rw [hUe]; have := card_erase_add_one (hCsub hc'C); omega
      have hBc' : 1 ≤ (B.erase c').card := by
        rw [hBeq, erase_eq_of_notMem (by simp [hc'ne])]; simp
      have hA0 : (A.erase c').card = 0 := by
        by_contra hpos; exact absurd hBc' (Nat.not_le.mpr (h1 c' hc'C hU' (by omega)))
      have hAsub : A ⊆ {c'} := fun x hx => by
        by_contra hxc'; have := mem_erase.mpr ⟨mem_singleton.not.mp hxc', hx⟩
        exact absurd (card_pos.mpr ⟨x, this⟩) (by omega)
      have hABle : (A ∪ B).card ≤ 2 := by
        calc (A ∪ B).card ≤ ({c'} ∪ {c} : Finset α).card := card_le_card (union_subset_union hAsub hBsub)
          _ ≤ ({c'} : Finset α).card + ({c} : Finset α).card := card_union_le _ _
          _ = 2 := by simp
      omega
    · have hA0 : (A.erase c).card = 0 := by omega
      have hAsub : A ⊆ {c} := fun x hx => by
        by_contra hxc; have := mem_erase.mpr ⟨mem_singleton.not.mp hxc, hx⟩
        exact absurd (card_pos.mpr ⟨x, this⟩) (by omega)
      have hAeq : A = {c} := Subset.antisymm hAsub (by
        intro x hx; rw [mem_singleton.mp hx]
        by_contra hncA; rw [erase_eq_of_notMem hncA] at hA0; omega)
      obtain ⟨c', hc'C, hc'ne⟩ : ∃ c' ∈ C, c' ≠ c := by
        by_contra hno; push Not at hno
        have hsub : A ∪ C ⊆ {c} := by
          intro x hx; rcases mem_union.mp hx with hxA | hxC
          · exact hAsub hxA
          · exact mem_singleton.mpr (hno x hxC)
        have := card_le_card hsub; simp at this; omega
      have hU' : 2 ≤ (A.erase c' ∪ B.erase c').card := by
        have hUe : A.erase c' ∪ B.erase c' = (A ∪ B).erase c' := by
          ext x; simp only [mem_union, mem_erase]; tauto
        rw [hUe]; have := card_erase_add_one (hCsub hc'C); omega
      have hAc' : 1 ≤ (A.erase c').card := by
        rw [hAeq, erase_eq_of_notMem (by simp [hc'ne])]; simp
      have hB0 : (B.erase c').card = 0 := by have := h1 c' hc'C hU' hAc'; omega
      have hBsub : B ⊆ {c'} := fun x hx => by
        by_contra hxc'; have := mem_erase.mpr ⟨mem_singleton.not.mp hxc', hx⟩
        exact absurd (card_pos.mpr ⟨x, this⟩) (by omega)
      have hABle : (A ∪ B).card ≤ 2 := by
        calc (A ∪ B).card ≤ ({c} ∪ {c'} : Finset α).card := card_le_card (union_subset_union hAsub hBsub)
          _ ≤ ({c} : Finset α).card + ({c'} : Finset α).card := card_union_le _ _
          _ = 2 := by simp
      omega

private lemma triangle_union_ge3_fin7 (F0 F1 F2 : Finset (Fin 7))
    (h0 : 5 ≤ F0.card) (h1 : 5 ≤ F1.card) (h2 : 5 ≤ F2.card)
    (c0 c1 c2 : Fin 7) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    3 ≤ (((F0 ∩ F1) \ {c0, c1}) ∪ ((F0 ∩ F2) \ {c0, c2}) ∪ ((F1 ∩ F2) \ {c1, c2})).card := by
  set A := (F0 ∩ F1) \ {c0, c1}
  set B := (F0 ∩ F2) \ {c0, c2}
  set C := (F1 ∩ F2) \ {c1, c2}
  set U := A ∪ B ∪ C
  by_contra hlt
  have hU2 : U.card ≤ 2 := by omega
  set S : Finset (Fin 7) := {c0, c1, c2}
  have hS3 : S.card ≤ 3 := by
    calc S.card ≤ ({c1, c2} : Finset (Fin 7)).card + 1 := card_insert_le _ _
      _ ≤ 3 := by have := card_le_two (a := c1) (b := c2); omega
  let mult : Fin 7 → ℕ := fun z =>
    (if z ∈ F0 then 1 else 0) + (if z ∈ F1 then 1 else 0) + (if z ∈ F2 then 1 else 0)
  have hsum_ge : 15 ≤ ∑ z : Fin 7, mult z := by
    have hs : ∑ z : Fin 7, mult z = F0.card + F1.card + F2.card := by
      simp only [mult, sum_add_distrib, sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, univ_inter]
    omega
  have hbd : ∀ z : Fin 7, mult z ≤ 1 + (if z ∈ U then 2 else if z ∈ S then 1 else 0) := by
    intro z
    by_cases hzU : z ∈ U
    · simp only [hzU, ↓reduceIte, mult]; split_ifs <;> omega
    · simp only [hzU, ↓reduceIte]
      have hnotA : z ∉ A := fun h => hzU (mem_union_left _ (mem_union_left _ h))
      have hnotB : z ∉ B := fun h => hzU (mem_union_left _ (mem_union_right _ h))
      have hnotC : z ∉ C := fun h => hzU (mem_union_right _ h)
      by_cases hzS : z ∈ S
      · simp only [hzS, ↓reduceIte, mult]
        have hcase : z = c0 ∨ z = c1 ∨ z = c2 := by simpa [S] using hzS
        rcases hcase with hz | hz | hz
        · subst hz
          by_cases hF1 : z ∈ F1 <;> by_cases hF2 : z ∈ F2
          · exfalso; exact hnotC (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hF1, hF2⟩, by simp [h01, h02]⟩)
          · split_ifs <;> omega
          · split_ifs <;> omega
          · split_ifs <;> omega
        · subst hz
          by_cases hF0 : z ∈ F0 <;> by_cases hF2 : z ∈ F2
          · exfalso; exact hnotB (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hF0, hF2⟩, by simp [h01.symm, h12]⟩)
          · split_ifs <;> omega
          · split_ifs <;> omega
          · split_ifs <;> omega
        · subst hz
          by_cases hF0 : z ∈ F0 <;> by_cases hF1 : z ∈ F1
          · exfalso; exact hnotA (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hF0, hF1⟩, by simp [h02.symm, h12.symm]⟩)
          · split_ifs <;> omega
          · split_ifs <;> omega
          · split_ifs <;> omega
      · simp only [hzS, ↓reduceIte, mult]
        have hnc0 : z ≠ c0 := fun h => hzS (by simp [S, h])
        have hnc1 : z ≠ c1 := fun h => hzS (by simp [S, h])
        have hnc2 : z ≠ c2 := fun h => hzS (by simp [S, h])
        by_cases hF0 : z ∈ F0 <;> by_cases hF1 : z ∈ F1 <;> by_cases hF2 : z ∈ F2
        · exfalso; exact hnotA (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hF0, hF1⟩, by simp [hnc0, hnc1]⟩)
        · exfalso; exact hnotA (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hF0, hF1⟩, by simp [hnc0, hnc1]⟩)
        · exfalso; exact hnotB (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hF0, hF2⟩, by simp [hnc0, hnc2]⟩)
        · simp [hF0, hF1, hF2]
        · exfalso; exact hnotC (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hF1, hF2⟩, by simp [hnc1, hnc2]⟩)
        · simp [hF0, hF1, hF2]
        · simp [hF0, hF1, hF2]
        · simp [hF0, hF1, hF2]
  have hsum_le : ∑ z : Fin 7, mult z ≤ 7 + 2 * U.card + (S \ U).card := by
    calc ∑ z : Fin 7, mult z
        ≤ ∑ z : Fin 7, (1 + (if z ∈ U then 2 else if z ∈ S then 1 else 0)) := sum_le_sum fun z _ => hbd z
      _ = ∑ _z : Fin 7, 1 + ∑ z : Fin 7, (if z ∈ U then 2 else 0) + ∑ z : Fin 7, (if z ∈ S \ U then 1 else 0) := by
          rw [sum_add_distrib, add_assoc]; congr 1
          rw [← sum_add_distrib]; refine sum_congr rfl fun z _ => ?_
          by_cases hzU : z ∈ U <;> by_cases hzS : z ∈ S <;> simp [hzU, hzS]
      _ = 7 + 2 * U.card + (S \ U).card := by
          have h1s : ∑ _z : Fin 7, (1 : ℕ) = 7 := by simp
          have h2s : ∑ z : Fin 7, (if z ∈ U then 2 else 0) = 2 * U.card := by
            rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter]; simp [mul_comm]
          have h3s : ∑ z : Fin 7, (if z ∈ S \ U then 1 else 0) = (S \ U).card := by
            rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter]; simp
          omega
  have hSU : (S \ U).card ≤ 3 := (card_le_card sdiff_subset).trans hS3
  omega

private lemma color_K4_of_star_fin7 (F0 F1 F2 F3 : Finset (Fin 7))
    (h0 : 5 ≤ F0.card) (h1 : 5 ≤ F1.card) (h2 : 5 ≤ F2.card)
    (c0 c1 c2 : Fin 7) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (hc0 : c0 ∈ F3 ∩ F0) (hc1 : c1 ∈ F3 ∩ F1) (hc2 : c2 ∈ F3 ∩ F2) :
    ∃ (d0 d1 d2 e01 e02 e12 : Fin 7),
      d0 ∈ F3 ∩ F0 ∧ d1 ∈ F3 ∩ F1 ∧ d2 ∈ F3 ∩ F2 ∧
      e01 ∈ F0 ∩ F1 ∧ e02 ∈ F0 ∩ F2 ∧ e12 ∈ F1 ∩ F2 ∧
      d0 ≠ d1 ∧ d0 ≠ d2 ∧ d1 ≠ d2 ∧
      e01 ≠ d0 ∧ e01 ≠ d1 ∧ e02 ≠ d0 ∧ e02 ≠ d2 ∧ e12 ≠ d1 ∧ e12 ≠ d2 ∧
      e01 ≠ e02 ∧ e01 ≠ e12 ∧ e02 ≠ e12 := by
  have htri_ok : ∀ (x0 x1 x2 : Fin 7),
      x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
      x0 ∈ F3 ∩ F0 → x1 ∈ F3 ∩ F1 → x2 ∈ F3 ∩ F2 →
      2 ≤ (((F0 ∩ F1) \ {x0, x1}) ∪ ((F0 ∩ F2) \ {x0, x2})).card →
      2 ≤ (((F0 ∩ F1) \ {x0, x1}) ∪ ((F1 ∩ F2) \ {x1, x2})).card →
      2 ≤ (((F0 ∩ F2) \ {x0, x2}) ∪ ((F1 ∩ F2) \ {x1, x2})).card →
      ∃ (d0 d1 d2 e01 e02 e12 : Fin 7),
        d0 ∈ F3 ∩ F0 ∧ d1 ∈ F3 ∩ F1 ∧ d2 ∈ F3 ∩ F2 ∧
        e01 ∈ F0 ∩ F1 ∧ e02 ∈ F0 ∩ F2 ∧ e12 ∈ F1 ∩ F2 ∧
        d0 ≠ d1 ∧ d0 ≠ d2 ∧ d1 ≠ d2 ∧
        e01 ≠ d0 ∧ e01 ≠ d1 ∧ e02 ≠ d0 ∧ e02 ≠ d2 ∧ e12 ≠ d1 ∧ e12 ≠ d2 ∧
        e01 ≠ e02 ∧ e01 ≠ e12 ∧ e02 ≠ e12 := by
    intro x0 x1 x2 hx01 hx02 hx12 hx0m hx1m hx2m hAB hAC hBC
    set A := (F0 ∩ F1) \ {x0, x1}
    set B := (F0 ∩ F2) \ {x0, x2}
    set C := (F1 ∩ F2) \ {x1, x2}
    have hA1 : 1 ≤ A.card := by
      have hi := card_inter_ge_fin7 F0 F1
      have h2' : ({x0, x1} : Finset (Fin 7)).card ≤ 2 := card_le_two
      have hle := le_card_sdiff {x0, x1} (F0 ∩ F1); dsimp only [A]; omega
    have hB1 : 1 ≤ B.card := by
      have hi := card_inter_ge_fin7 F0 F2
      have h2' : ({x0, x2} : Finset (Fin 7)).card ≤ 2 := card_le_two
      have hle := le_card_sdiff {x0, x2} (F0 ∩ F2); dsimp only [B]; omega
    have hC1 : 1 ≤ C.card := by
      have hi := card_inter_ge_fin7 F1 F2
      have h2' : ({x1, x2} : Finset (Fin 7)).card ≤ 2 := card_le_two
      have hle := le_card_sdiff {x1, x2} (F1 ∩ F2); dsimp only [C]; omega
    have hABC := triangle_union_ge3_fin7 F0 F1 F2 h0 h1 h2 x0 x1 x2 hx01 hx02 hx12
    obtain ⟨e01, he01, e02, he02, e12, he12, hne1, hne2, hne3⟩ :=
      hall3_clean A B C hA1 hB1 hC1 hAB hAC hBC hABC
    have hm01 := mem_sdiff.mp he01; have hm02 := mem_sdiff.mp he02; have hm12 := mem_sdiff.mp he12
    refine ⟨x0, x1, x2, e01, e02, e12, hx0m, hx1m, hx2m, hm01.1, hm02.1, hm12.1,
      hx01, hx02, hx12, ?_, ?_, ?_, ?_, ?_, ?_, hne1, hne2, hne3⟩
    · exact fun h => hm01.2 (by simp [h])
    · exact fun h => hm01.2 (by simp [h])
    · exact fun h => hm02.2 (by simp [h])
    · exact fun h => hm02.2 (by simp [h])
    · exact fun h => hm12.2 (by simp [h])
    · exact fun h => hm12.2 (by simp [h])
  -- Helper: if (F0 ∩ F1) \ {x0, x1} ∪ (F0 ∩ F2) \ {x0, x2} has card ≤ 1, then swapping x0 and x1 works!
  have hswap01 : ∀ (a0 a1 a2 : Fin 7) (G0 G1 G2 : Finset (Fin 7)),
      5 ≤ G0.card → 5 ≤ G1.card → 5 ≤ G2.card →
      a0 ≠ a1 → a0 ≠ a2 → a1 ≠ a2 →
      a0 ∈ F3 ∩ G0 → a1 ∈ F3 ∩ G1 → a2 ∈ F3 ∩ G2 →
      (((G0 ∩ G1) \ {a0, a1}) ∪ ((G0 ∩ G2) \ {a0, a2})).card ≤ 1 →
      a1 ∈ F3 ∩ G0 ∧ a0 ∈ F3 ∩ G1 ∧
      2 ≤ (((G0 ∩ G1) \ {a1, a0}) ∪ ((G0 ∩ G2) \ {a1, a2})).card ∧
      2 ≤ (((G0 ∩ G1) \ {a1, a0}) ∪ ((G1 ∩ G2) \ {a0, a2})).card ∧
      2 ≤ (((G0 ∩ G2) \ {a1, a2}) ∪ ((G1 ∩ G2) \ {a0, a2})).card := by
    intro a0 a1 a2 G0 G1 G2 hG0 hG1 hG2 ha01 ha02 ha12 hm0 hm1 hm2 hle1
    set A := (G0 ∩ G1) \ {a0, a1}
    set B := (G0 ∩ G2) \ {a0, a2}
    have hA1 : 1 ≤ A.card := by
      have hi := card_inter_ge_fin7 G0 G1
      have h2' : ({a0, a1} : Finset (Fin 7)).card ≤ 2 := card_le_two
      have hle := le_card_sdiff {a0, a1} (G0 ∩ G1); dsimp only [A]; omega
    have hB1 : 1 ≤ B.card := by
      have hi := card_inter_ge_fin7 G0 G2
      have h2' : ({a0, a2} : Finset (Fin 7)).card ≤ 2 := card_le_two
      have hle := le_card_sdiff {a0, a2} (G0 ∩ G2); dsimp only [B]; omega
    have hAeq1 : A.card = 1 := by have := card_le_card (subset_union_left (s₁ := A) (s₂ := B)); omega
    have hBeq1 : B.card = 1 := by have := card_le_card (subset_union_right (s₁ := A) (s₂ := B)); omega
    obtain ⟨x, hxA⟩ := card_eq_one.mp hAeq1
    have hxA_m : x ∈ A := hxA ▸ mem_singleton_self x
    have hUeq : A ∪ B = {x} := eq_of_subset_of_card_le
      (by intro y hy; exact mem_singleton.mpr (by
        by_contra hne
        have : ({x, y} : Finset (Fin 7)) ⊆ A ∪ B := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz
          · exact mem_union_left _ hxA_m
          · rw [mem_singleton.mp hz]; exact hy
        have h2c : ({x, y} : Finset (Fin 7)).card = 2 := card_pair (Ne.symm hne)
        have := card_le_card this; omega))
      (by rw [card_singleton]; have := card_le_card (subset_union_left (s₁ := A) (s₂ := B)); omega)
    have hxB_m : x ∈ B := by
      obtain ⟨y, hyB⟩ := card_pos.mp (by omega : 0 < B.card)
      have hyx : y = x := mem_singleton.mp (hUeq ▸ mem_union_right _ hyB)
      exact hyx ▸ hyB
    have hBeq : B = {x} := eq_of_subset_of_card_le
      (fun y hy => hUeq ▸ mem_union_right _ hy) (by rw [card_singleton]; omega)
    -- Since |G0 ∩ G1| ≥ 3 and |(G0 ∩ G1) \ {a0, a1}| = 1, BOTH a0 and a1 are in G0 ∩ G1!
    have hG01_ge3 : 3 ≤ (G0 ∩ G1).card := by have := card_inter_ge_fin7 G0 G1; omega
    have hG02_ge3 : 3 ≤ (G0 ∩ G2).card := by have := card_inter_ge_fin7 G0 G2; omega
    have hG12_ge3 : 3 ≤ (G1 ∩ G2).card := by have := card_inter_ge_fin7 G1 G2; omega
    have ha0_G01 : a0 ∈ G0 ∩ G1 := by
      by_contra hna
      have hsub : G0 ∩ G1 ⊆ insert a1 A := fun y hy => by
        by_cases h1' : y = a1; · rw [h1']; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy, by simp [h1', show y ≠ a0 from fun h => hna (h ▸ hy)]⟩)
      have := card_le_card hsub; have := card_insert_le a1 A; omega
    have ha1_G01 : a1 ∈ G0 ∩ G1 := by
      by_contra hna
      have hsub : G0 ∩ G1 ⊆ insert a0 A := fun y hy => by
        by_cases h0' : y = a0; · rw [h0']; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy, by simp [h0', show y ≠ a1 from fun h => hna (h ▸ hy)]⟩)
      have := card_le_card hsub; have := card_insert_le a0 A; omega
    have ha0_G02 : a0 ∈ G0 ∩ G2 := by
      by_contra hna
      have hsub : G0 ∩ G2 ⊆ insert a2 B := fun y hy => by
        by_cases h2' : y = a2; · rw [h2']; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy, by simp [h2', show y ≠ a0 from fun h => hna (h ▸ hy)]⟩)
      have := card_le_card hsub; have := card_insert_le a2 B; omega
    have ha2_G02 : a2 ∈ G0 ∩ G2 := by
      by_contra hna
      have hsub : G0 ∩ G2 ⊆ insert a0 B := fun y hy => by
        by_cases h0' : y = a0; · rw [h0']; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy, by simp [h0', show y ≠ a2 from fun h => hna (h ▸ hy)]⟩)
      have := card_le_card hsub; have := card_insert_le a0 B; omega
    have ha1_nG2 : a1 ∉ G2 := by
      intro h; have hm : a1 ∈ B := mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp ha1_G01).1, h⟩, by simp [ha01.symm, ha12]⟩
      rw [hBeq] at hm; exact (mem_sdiff.mp hxA_m).2 (by simp [mem_singleton.mp hm])
    have ha2_nG1 : a2 ∉ G1 := by
      intro h; have hm : a2 ∈ A := mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp ha2_G02).1, h⟩, by simp [ha02.symm, ha12.symm]⟩
      rw [hxA] at hm; exact (mem_sdiff.mp hxB_m).2 (by simp [mem_singleton.mp hm])
    have hx_ne_a0 : x ≠ a0 := fun h => (mem_sdiff.mp hxA_m).2 (by simp [h])
    have hx_ne_a1 : x ≠ a1 := fun h => (mem_sdiff.mp hxA_m).2 (by simp [h])
    have hx_ne_a2 : x ≠ a2 := fun h => (mem_sdiff.mp hxB_m).2 (by simp [h])
    have hB'2 : 2 ≤ ((G0 ∩ G2) \ {a1, a2}).card := by
      have hsub : ({a0, x} : Finset (Fin 7)) ⊆ (G0 ∩ G2) \ {a1, a2} := by
        intro y hy; rcases mem_insert.mp hy with rfl | hy
        · exact mem_sdiff.mpr ⟨ha0_G02, by simp [ha01, ha02]⟩
        · rw [mem_singleton.mp hy]; exact mem_sdiff.mpr ⟨(mem_sdiff.mp hxB_m).1, by simp [hx_ne_a1, hx_ne_a2]⟩
      have := card_le_card hsub; rw [card_pair (Ne.symm hx_ne_a0)] at this; omega
    have hC'2 : 2 ≤ ((G1 ∩ G2) \ {a0, a2}).card := by
      have hsub : (G1 ∩ G2).erase a0 ⊆ (G1 ∩ G2) \ {a0, a2} := fun y hy => by
        have hye := mem_erase.mp hy
        exact mem_sdiff.mpr ⟨hye.2, by simp [hye.1, show y ≠ a2 from fun h => ha2_nG1 (h ▸ (mem_inter.mp hye.2).1)]⟩
      have he : 2 ≤ ((G1 ∩ G2).erase a0).card := by
        by_cases h : a0 ∈ G1 ∩ G2
        · have := card_erase_add_one h; omega
        · rw [erase_eq_of_notMem h]; omega
      exact he.trans (card_le_card hsub)
    refine ⟨mem_inter.mpr ⟨(mem_inter.mp hm1).1, (mem_inter.mp ha1_G01).1⟩,
      mem_inter.mpr ⟨(mem_inter.mp hm0).1, (mem_inter.mp ha0_G01).2⟩, ?_, ?_, ?_⟩
    · exact hB'2.trans (card_le_card subset_union_right)
    · exact hC'2.trans (card_le_card subset_union_right)
    · exact hB'2.trans (card_le_card subset_union_left)
  by_cases hAB : 2 ≤ (((F0 ∩ F1) \ {c0, c1}) ∪ ((F0 ∩ F2) \ {c0, c2})).card
  · by_cases hAC : 2 ≤ (((F0 ∩ F1) \ {c0, c1}) ∪ ((F1 ∩ F2) \ {c1, c2})).card
    · by_cases hBC : 2 ≤ (((F0 ∩ F2) \ {c0, c2}) ∪ ((F1 ∩ F2) \ {c1, c2})).card
      · exact htri_ok c0 c1 c2 h01 h02 h12 hc0 hc1 hc2 hAB hAC hBC
      · -- B = C -> swap c2 and c0 (apply hswap01 to (c2, c0, c1), (F2, F0, F1))
        have hle : (((F2 ∩ F0) \ {c2, c0}) ∪ ((F2 ∩ F1) \ {c2, c1})).card ≤ 1 := by
          have h1e : (F2 ∩ F0) \ {c2, c0} = (F0 ∩ F2) \ {c0, c2} := by
            rw [inter_comm]; congr 1; ext x; simp [or_comm]
          have h2e : (F2 ∩ F1) \ {c2, c1} = (F1 ∩ F2) \ {c1, c2} := by
            rw [inter_comm]; congr 1; ext x; simp [or_comm]
          rw [h1e, h2e]; omega
        obtain ⟨h20, h02m, hs1, hs2, hs3⟩ := hswap01 c2 c0 c1 F2 F0 F1 h2 h0 h1 h02.symm h12.symm h01 hc2 hc0 hc1 hle
        refine htri_ok c2 c1 c0 h12.symm h02.symm h01.symm h02m hc1 h20 ?_ ?_ ?_
        · -- (F0 ∩ F1)\{c2,c1} ∪ (F0 ∩ F2)\{c2,c0}  =  ((F2∩F0)\{c0,c2} ∪ (F0∩F1)\{c2,c1})
          have he1 : (F0 ∩ F1) \ {c2, c1} = (F0 ∩ F1) \ {c2, c1} := rfl
          have he2 : (F0 ∩ F2) \ {c2, c0} = (F2 ∩ F0) \ {c0, c2} := by
            rw [inter_comm]; congr 1; ext x; simp [or_comm]
          rw [he2, union_comm]; exact hs2
        · have he1 : (F1 ∩ F2) \ {c1, c0} = (F2 ∩ F1) \ {c0, c1} := by
            rw [inter_comm]; congr 1; ext x; simp [or_comm]
          rw [he1, union_comm]; exact hs3
        · have he1 : (F0 ∩ F2) \ {c2, c0} = (F2 ∩ F0) \ {c0, c2} := by
            rw [inter_comm]; congr 1; ext x; simp [or_comm]
          have he2 : (F1 ∩ F2) \ {c1, c0} = (F2 ∩ F1) \ {c0, c1} := by
            rw [inter_comm]; congr 1; ext x; simp [or_comm]
          rw [he1, he2]; exact hs1
    · -- A = C -> swap c1 and c0 (apply hswap01 to (c1, c0, c2), (F1, F0, F2))
      have hle : (((F1 ∩ F0) \ {c1, c0}) ∪ ((F1 ∩ F2) \ {c1, c2})).card ≤ 1 := by
        have h1e : (F1 ∩ F0) \ {c1, c0} = (F0 ∩ F1) \ {c0, c1} := by
          rw [inter_comm]; congr 1; ext x; simp [or_comm]
        rw [h1e]; omega
      obtain ⟨h10, h01m, hs1, hs2, hs3⟩ := hswap01 c1 c0 c2 F1 F0 F2 h1 h0 h2 h01.symm h12 h02 hc1 hc0 hc2 hle
      refine htri_ok c1 c0 c2 h01.symm h12 h02 h01m h10 hc2 ?_ ?_ ?_
      · have he1 : (F0 ∩ F1) \ {c1, c0} = (F1 ∩ F0) \ {c0, c1} := by
          rw [inter_comm]; congr 1; ext x; simp [or_comm]
        have he2 : (F0 ∩ F2) \ {c1, c2} = (F0 ∩ F2) \ {c1, c2} := rfl
        rw [he1]; exact hs2
      · have he1 : (F0 ∩ F1) \ {c1, c0} = (F1 ∩ F0) \ {c0, c1} := by
          rw [inter_comm]; congr 1; ext x; simp [or_comm]
        rw [he1]; exact hs1
      · rw [union_comm]; exact hs3
  · -- A = B -> swap c0 and c1
    obtain ⟨h10, h01m, hs1, hs2, hs3⟩ := hswap01 c0 c1 c2 F0 F1 F2 h0 h1 h2 h01 h02 h12 hc0 hc1 hc2 (by omega)
    exact htri_ok c1 c0 c2 h01.symm h12 h02 h10 h01m hc2 hs1 hs2 hs3

private lemma color_K4_fin7 (F0 F1 F2 F3 : Finset (Fin 7))
    (h0 : 5 ≤ F0.card) (h1 : 5 ≤ F1.card) (h2 : 5 ≤ F2.card) (h3 : 4 ≤ F3.card)
    (hndeg : ¬ (F0 = F1 ∧ F1 = F2 ∧ (Finset.univ \ F3) ⊆ F0)) :
    ∃ (d0 d1 d2 e01 e02 e12 : Fin 7),
      d0 ∈ F3 ∩ F0 ∧ d1 ∈ F3 ∩ F1 ∧ d2 ∈ F3 ∩ F2 ∧
      e01 ∈ F0 ∩ F1 ∧ e02 ∈ F0 ∩ F2 ∧ e12 ∈ F1 ∩ F2 ∧
      d0 ≠ d1 ∧ d0 ≠ d2 ∧ d1 ≠ d2 ∧
      e01 ≠ d0 ∧ e01 ≠ d1 ∧ e02 ≠ d0 ∧ e02 ≠ d2 ∧ e12 ≠ d1 ∧ e12 ≠ d2 ∧
      e01 ≠ e02 ∧ e01 ≠ e12 ∧ e02 ≠ e12 := by
  have hS0 : 2 ≤ (F3 ∩ F0).card := by have := card_inter_ge_fin7 F3 F0; omega
  have hS1 : 2 ≤ (F3 ∩ F1).card := by have := card_inter_ge_fin7 F3 F1; omega
  have hS2 : 2 ≤ (F3 ∩ F2).card := by have := card_inter_ge_fin7 F3 F2; omega
  have hU3 : 3 ≤ ((F3 ∩ F0) ∪ (F3 ∩ F1) ∪ (F3 ∩ F2)).card := by
    by_contra hlt
    have hle2 : ((F3 ∩ F0) ∪ (F3 ∩ F1) ∪ (F3 ∩ F2)).card ≤ 2 := by omega
    have heq0 : F3 ∩ F0 = (F3 ∩ F0) ∪ (F3 ∩ F1) ∪ (F3 ∩ F2) :=
      eq_of_subset_of_card_le (subset_union_left.trans subset_union_left) (by omega)
    have heq1 : F3 ∩ F1 = (F3 ∩ F0) ∪ (F3 ∩ F1) ∪ (F3 ∩ F2) :=
      eq_of_subset_of_card_le (subset_union_right.trans subset_union_left) (by omega)
    have heq2 : F3 ∩ F2 = (F3 ∩ F0) ∪ (F3 ∩ F1) ∪ (F3 ∩ F2) :=
      eq_of_subset_of_card_le subset_union_right (by omega)
    have h0c : (F3 ∩ F0).card = 2 := by have := congrArg Finset.card heq0; omega
    have h1c : (F3 ∩ F1).card = 2 := by have := congrArg Finset.card heq1; omega
    have h2c : (F3 ∩ F2).card = 2 := by have := congrArg Finset.card heq2; omega
    have h3eq4 : F3.card = 4 := by have := card_inter_ge_fin7 F3 F0; omega
    have hUsub : ∀ (G : Finset (Fin 7)), 5 ≤ G.card → (F3 ∩ G).card = 2 →
        Finset.univ \ F3 ⊆ G ∧ G = (F3 ∩ G) ∪ (Finset.univ \ F3) := by
      intro G hG hFG
      have hcard_u : (Finset.univ \ F3).card = 3 := by
        have := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 7)) F3
        simp [univ_inter, h3eq4] at this; omega
      have hsub : G ⊆ (F3 ∩ G) ∪ (Finset.univ \ F3) := fun x hx => by
        by_cases hx3 : x ∈ F3
        · exact mem_union_left _ (mem_inter.mpr ⟨hx3, hx⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hx3⟩)
      have hdisj : Disjoint (F3 ∩ G) (Finset.univ \ F3) := disjoint_left.mpr fun x h1' h2' =>
        (mem_sdiff.mp h2').2 (mem_inter.mp h1').1
      have hEq := eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj]; omega)
      exact ⟨fun x hx => hEq ▸ mem_union_right _ hx, hEq⟩
    obtain ⟨hs0, hE0⟩ := hUsub F0 h0 h0c
    obtain ⟨_, hE1⟩ := hUsub F1 h1 h1c
    obtain ⟨_, hE2⟩ := hUsub F2 h2 h2c
    have h01eq : F3 ∩ F0 = F3 ∩ F1 := heq0.trans heq1.symm
    have h12eq : F3 ∩ F1 = F3 ∩ F2 := heq1.trans heq2.symm
    exact hndeg ⟨by rw [hE0, hE1, h01eq], by rw [hE1, hE2, h12eq], hs0⟩
  obtain ⟨c0, hc0, c1, hc1, c2, hc2, h01, h02, h12⟩ := hall3_clean (F3 ∩ F0) (F3 ∩ F1) (F3 ∩ F2)
    (by omega) (by omega) (by omega)
    (hS0.trans (card_le_card subset_union_left))
    (hS0.trans (card_le_card subset_union_left))
    (hS1.trans (card_le_card subset_union_left))
    hU3
  exact color_K4_of_star_fin7 F0 F1 F2 F3 h0 h1 h2 c0 c1 c2 h01 h02 h12 hc0 hc1 hc2

private lemma color_K4_fin7_ge5 (F0 F1 F2 F3 : Finset (Fin 7))
    (h0 : 5 ≤ F0.card) (h1 : 5 ≤ F1.card) (h2 : 5 ≤ F2.card) (h3 : 5 ≤ F3.card) :
    ∃ (d0 d1 d2 e01 e02 e12 : Fin 7),
      d0 ∈ F3 ∩ F0 ∧ d1 ∈ F3 ∩ F1 ∧ d2 ∈ F3 ∩ F2 ∧
      e01 ∈ F0 ∩ F1 ∧ e02 ∈ F0 ∩ F2 ∧ e12 ∈ F1 ∩ F2 ∧
      d0 ≠ d1 ∧ d0 ≠ d2 ∧ d1 ≠ d2 ∧
      e01 ≠ d0 ∧ e01 ≠ d1 ∧ e02 ≠ d0 ∧ e02 ≠ d2 ∧ e12 ≠ d1 ∧ e12 ≠ d2 ∧
      e01 ≠ e02 ∧ e01 ≠ e12 ∧ e02 ≠ e12 := by
  have hS0 : 3 ≤ (F3 ∩ F0).card := by have := card_inter_ge_fin7 F3 F0; omega
  have hS1 : 3 ≤ (F3 ∩ F1).card := by have := card_inter_ge_fin7 F3 F1; omega
  have hS2 : 3 ≤ (F3 ∩ F2).card := by have := card_inter_ge_fin7 F3 F2; omega
  obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (F3 ∩ F0).card)
  obtain ⟨c1, hc1, h10⟩ := exists_mem_ne (by omega : 1 < (F3 ∩ F1).card) c0
  have h2pos : 0 < ((F3 ∩ F2) \ {c0, c1}).card := by
    have := le_card_sdiff {c0, c1} (F3 ∩ F2)
    have : ({c0, c1} : Finset (Fin 7)).card ≤ 2 := card_le_two; omega
  obtain ⟨c2, hc2m⟩ := card_pos.mp h2pos
  exact color_K4_of_star_fin7 F0 F1 F2 F3 h0 h1 h2 c0 c1 c2 (Ne.symm h10)
    (fun h => (mem_sdiff.mp hc2m).2 (by simp [h]))
    (fun h => (mem_sdiff.mp hc2m).2 (by simp [h]))
    hc0 hc1 (mem_sdiff.mp hc2m).1

private lemma color_K4_minus_e_fin7 (F0 F1 F2 F3 : Finset (Fin 7))
    (h0 : 5 ≤ F0.card) (h1 : 5 ≤ F1.card) (h2 : 5 ≤ F2.card) (h3 : 4 ≤ F3.card) :
    ∃ (c31 c32 e01 e02 e12 : Fin 7),
      c31 ∈ F3 ∩ F1 ∧ c32 ∈ F3 ∩ F2 ∧
      e01 ∈ F0 ∩ F1 ∧ e02 ∈ F0 ∩ F2 ∧ e12 ∈ F1 ∩ F2 ∧
      c31 ≠ c32 ∧
      e01 ≠ c31 ∧ e02 ≠ c32 ∧ e12 ≠ c31 ∧ e12 ≠ c32 ∧
      e01 ≠ e02 ∧ e01 ≠ e12 ∧ e02 ≠ e12 := by
  have hS1 : 2 ≤ (F3 ∩ F1).card := by have := card_inter_ge_fin7 F3 F1; omega
  have hS2 : 2 ≤ (F3 ∩ F2).card := by have := card_inter_ge_fin7 F3 F2; omega
  obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (F3 ∩ F1).card)
  obtain ⟨c2, hc2, h21⟩ := exists_mem_ne (by omega : 1 < (F3 ∩ F2).card) c1
  have h12 : c1 ≠ c2 := Ne.symm h21
  set A := (F0 ∩ F1).erase c1
  set B := (F0 ∩ F2).erase c2
  set C := (F1 ∩ F2) \ {c1, c2}
  have h01 : 3 ≤ (F0 ∩ F1).card := by have := card_inter_ge_fin7 F0 F1; omega
  have h02 : 3 ≤ (F0 ∩ F2).card := by have := card_inter_ge_fin7 F0 F2; omega
  have h12c : 3 ≤ (F1 ∩ F2).card := by have := card_inter_ge_fin7 F1 F2; omega
  have hA2 : 2 ≤ A.card := by
    dsimp only [A]
    by_cases h : c1 ∈ F0 ∩ F1
    · have := card_erase_add_one h; omega
    · rw [erase_eq_of_notMem h]; omega
  have hB2 : 2 ≤ B.card := by
    dsimp only [B]
    by_cases h : c2 ∈ F0 ∩ F2
    · have := card_erase_add_one h; omega
    · rw [erase_eq_of_notMem h]; omega
  have hC1 : 1 ≤ C.card := by
    dsimp only [C]
    have h2' : ({c1, c2} : Finset (Fin 7)).card ≤ 2 := card_le_two
    have := le_card_sdiff {c1, c2} (F1 ∩ F2); omega
  have hABC3 : 3 ≤ (A ∪ B ∪ C).card := by
    by_contra hlt
    have hle2 : (A ∪ B ∪ C).card ≤ 2 := by omega
    have hAeq : A = A ∪ B ∪ C := eq_of_subset_of_card_le (subset_union_left.trans subset_union_left) (by omega)
    have hBeq : B = A ∪ B ∪ C := eq_of_subset_of_card_le (subset_union_right.trans subset_union_left) (by omega)
    have hABeq : A = B := hAeq.trans hBeq.symm
    have hAcard : A.card = 2 := by have := congrArg Finset.card hAeq; omega
    have hCsubA : C ⊆ A := hAeq ▸ subset_union_right
    -- Double-count sum_{z in Fin 7} (# of F0, F1, F2 containing z) >= 15 vs <= 13!
    let mult : Fin 7 → ℕ := fun z =>
      (if z ∈ F0 then 1 else 0) + (if z ∈ F1 then 1 else 0) + (if z ∈ F2 then 1 else 0)
    have hsum_ge : 15 ≤ ∑ z : Fin 7, mult z := by
      have hs : ∑ z : Fin 7, mult z = F0.card + F1.card + F2.card := by
        simp only [mult, sum_add_distrib, sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, univ_inter]
      omega
    have hbd : ∀ z : Fin 7, mult z ≤ 1 + (if z ∈ A then 2 else if z ∈ ({c1, c2} : Finset (Fin 7)) then 1 else 0) := by
      intro z
      by_cases hzA : z ∈ A
      · simp only [hzA, ↓reduceIte, mult]; split_ifs <;> omega
      · simp only [hzA, ↓reduceIte]
        have hzB : z ∉ B := fun h => hzA (hABeq.symm ▸ h)
        have hzC : z ∉ C := fun h => hzA (hCsubA h)
        by_cases hzS : z ∈ ({c1, c2} : Finset (Fin 7))
        · simp only [hzS, ↓reduceIte, mult]
          rcases (by simpa using hzS : z = c1 ∨ z = c2) with hz | hz
          · subst hz
            by_cases hF0 : z ∈ F0 <;> by_cases hF2 : z ∈ F2
            · exfalso; exact hzB (mem_erase.mpr ⟨h12, mem_inter.mpr ⟨hF0, hF2⟩⟩)
            · split_ifs <;> omega
            · split_ifs <;> omega
            · split_ifs <;> omega
          · subst hz
            by_cases hF0 : z ∈ F0 <;> by_cases hF1 : z ∈ F1
            · exfalso; exact hzA (mem_erase.mpr ⟨h12.symm, mem_inter.mpr ⟨hF0, hF1⟩⟩)
            · split_ifs <;> omega
            · split_ifs <;> omega
            · split_ifs <;> omega
        · simp only [hzS, ↓reduceIte, mult]
          have hnc1 : z ≠ c1 := fun h => hzS (by simp [h])
          have hnc2 : z ≠ c2 := fun h => hzS (by simp [h])
          by_cases hF0 : z ∈ F0 <;> by_cases hF1 : z ∈ F1 <;> by_cases hF2 : z ∈ F2
          · exfalso; exact hzA (mem_erase.mpr ⟨hnc1, mem_inter.mpr ⟨hF0, hF1⟩⟩)
          · exfalso; exact hzA (mem_erase.mpr ⟨hnc1, mem_inter.mpr ⟨hF0, hF1⟩⟩)
          · exfalso; exact hzB (mem_erase.mpr ⟨hnc2, mem_inter.mpr ⟨hF0, hF2⟩⟩)
          · simp [hF0, hF1, hF2]
          · exfalso; exact hzC (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hF1, hF2⟩, by simp [hnc1, hnc2]⟩)
          · simp [hF0, hF1, hF2]
          · simp [hF0, hF1, hF2]
          · simp [hF0, hF1, hF2]
    have hsum_le : ∑ z : Fin 7, mult z ≤ 7 + 2 * A.card + (({c1, c2} : Finset (Fin 7)) \ A).card := by
      calc ∑ z : Fin 7, mult z
          ≤ ∑ z : Fin 7, (1 + (if z ∈ A then 2 else if z ∈ ({c1, c2} : Finset (Fin 7)) then 1 else 0)) :=
            sum_le_sum fun z _ => hbd z
        _ = ∑ _z : Fin 7, 1 + ∑ z : Fin 7, (if z ∈ A then 2 else 0) +
              ∑ z : Fin 7, (if z ∈ ({c1, c2} : Finset (Fin 7)) \ A then 1 else 0) := by
            rw [sum_add_distrib, add_assoc]; congr 1
            rw [← sum_add_distrib]; refine sum_congr rfl fun z _ => ?_
            by_cases hzA : z ∈ A <;> by_cases hzS : z ∈ ({c1, c2} : Finset (Fin 7)) <;> simp [hzA, hzS]
        _ = 7 + 2 * A.card + (({c1, c2} : Finset (Fin 7)) \ A).card := by
            have h1s : ∑ _z : Fin 7, (1 : ℕ) = 7 := by simp
            have h2s : ∑ z : Fin 7, (if z ∈ A then 2 else 0) = 2 * A.card := by
              rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter]; simp [mul_comm]
            have h3s : ∑ z : Fin 7, (if z ∈ ({c1, c2} : Finset (Fin 7)) \ A then 1 else 0) =
                (({c1, c2} : Finset (Fin 7)) \ A).card := by
              rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter]; simp
            omega
    have hSA : (({c1, c2} : Finset (Fin 7)) \ A).card ≤ 2 := (card_le_card sdiff_subset).trans card_le_two
    omega
  obtain ⟨e01, he01, e02, he02, e12, he12, hne1, hne2, hne3⟩ := hall3_clean A B C
    (by omega) (by omega) hC1
    (hA2.trans (card_le_card subset_union_left))
    (hA2.trans (card_le_card subset_union_left))
    (hB2.trans (card_le_card subset_union_left))
    hABC3
  exact ⟨c1, c2, e01, e02, e12, hc1, hc2, (mem_erase.mp he01).2, (mem_erase.mp he02).2, (mem_sdiff.mp he12).1,
    h12, (mem_erase.mp he01).1, (mem_erase.mp he02).1,
    fun h => (mem_sdiff.mp he12).2 (by simp [h]),
    fun h => (mem_sdiff.mp he12).2 (by simp [h]),
    hne1, hne2, hne3⟩

private lemma color_C5_fin7 (F0 F1 F2 F3 F4 : Finset (Fin 7))
    (h0 : 5 ≤ F0.card) (h1 : 5 ≤ F1.card) (h2 : 5 ≤ F2.card) (h3 : 5 ≤ F3.card) (h4 : 5 ≤ F4.card) :
    ∃ (c01 c12 c23 c34 c40 : Fin 7),
      c01 ∈ F0 ∩ F1 ∧ c12 ∈ F1 ∩ F2 ∧ c23 ∈ F2 ∩ F3 ∧ c34 ∈ F3 ∩ F4 ∧ c40 ∈ F4 ∩ F0 ∧
      c01 ≠ c12 ∧ c12 ≠ c23 ∧ c23 ≠ c34 ∧ c34 ≠ c40 ∧ c40 ≠ c01 := by
  have h01 : 3 ≤ (F0 ∩ F1).card := by have := card_inter_ge_fin7 F0 F1; omega
  have h12 : 3 ≤ (F1 ∩ F2).card := by have := card_inter_ge_fin7 F1 F2; omega
  have h23 : 3 ≤ (F2 ∩ F3).card := by have := card_inter_ge_fin7 F2 F3; omega
  have h34 : 3 ≤ (F3 ∩ F4).card := by have := card_inter_ge_fin7 F3 F4; omega
  have h40 : 3 ≤ (F4 ∩ F0).card := by have := card_inter_ge_fin7 F4 F0; omega
  obtain ⟨c01, hc01⟩ := card_pos.mp (by omega : 0 < (F0 ∩ F1).card)
  obtain ⟨c12, hc12, hne01⟩ := exists_mem_ne (by omega : 1 < (F1 ∩ F2).card) c01
  obtain ⟨c23, hc23, hne12⟩ := exists_mem_ne (by omega : 1 < (F2 ∩ F3).card) c12
  obtain ⟨c34, hc34, hne23⟩ := exists_mem_ne (by omega : 1 < (F3 ∩ F4).card) c23
  have h40_rem : 0 < ((F4 ∩ F0) \ {c34, c01}).card := by
    have := le_card_sdiff {c34, c01} (F4 ∩ F0)
    have : ({c34, c01} : Finset (Fin 7)).card ≤ 2 := card_le_two; omega
  obtain ⟨c40, hc40m⟩ := card_pos.mp h40_rem
  have hc40 := (mem_sdiff.mp hc40m).1
  have hne34 : c40 ≠ c34 := fun h => (mem_sdiff.mp hc40m).2 (by simp [h])
  have hne40 : c40 ≠ c01 := fun h => (mem_sdiff.mp hc40m).2 (by simp [h])
  exact ⟨c01, c12, c23, c34, c40, hc01, hc12, hc23, hc34, hc40,
    Ne.symm hne01, Ne.symm hne12, Ne.symm hne23, Ne.symm hne34, hne40⟩

private lemma color_K23_fin7 (A0 A1 B0 B1 B2 : Finset (Fin 7))
    (hA0 : 5 ≤ A0.card) (hA1 : 5 ≤ A1.card)
    (hB0 : 5 ≤ B0.card) (hB1 : 5 ≤ B1.card) (hB2 : 5 ≤ B2.card) :
    ∃ (a0 a1 a2 b0 b1 b2 : Fin 7),
      a0 ∈ A0 ∩ B0 ∧ a1 ∈ A0 ∩ B1 ∧ a2 ∈ A0 ∩ B2 ∧
      b0 ∈ A1 ∩ B0 ∧ b1 ∈ A1 ∩ B1 ∧ b2 ∈ A1 ∩ B2 ∧
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧
      a0 ≠ b0 ∧ a1 ≠ b1 ∧ a2 ≠ b2 := by
  have h00 : 3 ≤ (A0 ∩ B0).card := by have := card_inter_ge_fin7 A0 B0; omega
  have h01 : 3 ≤ (A0 ∩ B1).card := by have := card_inter_ge_fin7 A0 B1; omega
  have h02 : 3 ≤ (A0 ∩ B2).card := by have := card_inter_ge_fin7 A0 B2; omega
  have h10 : 3 ≤ (A1 ∩ B0).card := by have := card_inter_ge_fin7 A1 B0; omega
  have h11 : 3 ≤ (A1 ∩ B1).card := by have := card_inter_ge_fin7 A1 B1; omega
  have h12 : 3 ≤ (A1 ∩ B2).card := by have := card_inter_ge_fin7 A1 B2; omega
  have htry : ∀ (a0 a1 a2 : Fin 7),
      a0 ∈ A0 ∩ B0 → a1 ∈ A0 ∩ B1 → a2 ∈ A0 ∩ B2 →
      a0 ≠ a1 → a0 ≠ a2 → a1 ≠ a2 →
      3 ≤ (((A1 ∩ B0).erase a0) ∪ ((A1 ∩ B1).erase a1) ∪ ((A1 ∩ B2).erase a2)).card →
      ∃ (b0 b1 b2 : Fin 7),
        b0 ∈ A1 ∩ B0 ∧ b1 ∈ A1 ∩ B1 ∧ b2 ∈ A1 ∩ B2 ∧
        b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧
        a0 ≠ b0 ∧ a1 ≠ b1 ∧ a2 ≠ b2 := by
    intro a0 a1 a2 _ _ _ _ _ _ hU3
    have he0 : 2 ≤ ((A1 ∩ B0).erase a0).card := by
      by_cases h : a0 ∈ A1 ∩ B0; · have := card_erase_add_one h; omega
      · rw [erase_eq_of_notMem h]; omega
    have he1 : 2 ≤ ((A1 ∩ B1).erase a1).card := by
      by_cases h : a1 ∈ A1 ∩ B1; · have := card_erase_add_one h; omega
      · rw [erase_eq_of_notMem h]; omega
    have he2 : 2 ≤ ((A1 ∩ B2).erase a2).card := by
      by_cases h : a2 ∈ A1 ∩ B2; · have := card_erase_add_one h; omega
      · rw [erase_eq_of_notMem h]; omega
    obtain ⟨b0, hb0, b1, hb1, b2, hb2, hne1, hne2, hne3⟩ :=
      hall3_clean ((A1 ∩ B0).erase a0) ((A1 ∩ B1).erase a1) ((A1 ∩ B2).erase a2)
        (by omega) (by omega) (by omega)
        (he0.trans (card_le_card subset_union_left))
        (he0.trans (card_le_card subset_union_left))
        (he1.trans (card_le_card subset_union_left))
        hU3
    exact ⟨b0, b1, b2, (mem_erase.mp hb0).2, (mem_erase.mp hb1).2, (mem_erase.mp hb2).2,
      hne1, hne2, hne3, Ne.symm (mem_erase.mp hb0).1, Ne.symm (mem_erase.mp hb1).1, Ne.symm (mem_erase.mp hb2).1⟩
  obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < (A0 ∩ B0).card)
  obtain ⟨a1, ha1, h10ne⟩ := exists_mem_ne (by omega : 1 < (A0 ∩ B1).card) a0
  have ha2_pos : 0 < ((A0 ∩ B2) \ {a0, a1}).card := by
    have := le_card_sdiff {a0, a1} (A0 ∩ B2)
    have : ({a0, a1} : Finset (Fin 7)).card ≤ 2 := card_le_two; omega
  obtain ⟨a2, ha2m⟩ := card_pos.mp ha2_pos
  have ha2 := (mem_sdiff.mp ha2m).1
  have h01ne : a0 ≠ a1 := Ne.symm h10ne
  have h02ne : a0 ≠ a2 := fun h => (mem_sdiff.mp ha2m).2 (by simp [h])
  have h12ne : a1 ≠ a2 := fun h => (mem_sdiff.mp ha2m).2 (by simp [h])
  by_cases hU3 : 3 ≤ (((A1 ∩ B0).erase a0) ∪ ((A1 ∩ B1).erase a1) ∪ ((A1 ∩ B2).erase a2)).card
  · obtain ⟨b0, b1, b2, hb⟩ := htry a0 a1 a2 ha0 ha1 ha2 h01ne h02ne h12ne hU3
    exact ⟨a0, a1, a2, b0, b1, b2, ha0, ha1, ha2, hb.1, hb.2.1, hb.2.2.1, h01ne, h02ne, h12ne, hb.2.2.2⟩
  · -- Otherwise all three erased sets equal the SAME 2-set X!
    set X := (A1 ∩ B0).erase a0
    have hX2 : 2 ≤ X.card := by
      dsimp only [X]
      by_cases h : a0 ∈ A1 ∩ B0; · have := card_erase_add_one h; omega
      · rw [erase_eq_of_notMem h]; omega
    have hU2 : (X ∪ ((A1 ∩ B1).erase a1) ∪ ((A1 ∩ B2).erase a2)).card ≤ 2 := by omega
    have hXeq : X = X ∪ ((A1 ∩ B1).erase a1) ∪ ((A1 ∩ B2).erase a2) :=
      eq_of_subset_of_card_le (subset_union_left.trans subset_union_left) (by omega)
    have hXcard : X.card = 2 := by have := congrArg Finset.card hXeq; omega
    have h1eq : (A1 ∩ B1).erase a1 = X := by
      have h2' : 2 ≤ ((A1 ∩ B1).erase a1).card := by
        by_cases h : a1 ∈ A1 ∩ B1; · have := card_erase_add_one h; omega
        · rw [erase_eq_of_notMem h]; omega
      exact (eq_of_subset_of_card_le (subset_union_right.trans subset_union_left) (by omega)).trans hXeq.symm
    have h2eq : (A1 ∩ B2).erase a2 = X := by
      have h2' : 2 ≤ ((A1 ∩ B2).erase a2).card := by
        by_cases h : a2 ∈ A1 ∩ B2; · have := card_erase_add_one h; omega
        · rw [erase_eq_of_notMem h]; omega
      exact (eq_of_subset_of_card_le subset_union_right (by omega)).trans hXeq.symm
    have ha0_10 : a0 ∈ A1 ∩ B0 := by
      by_contra hna; dsimp only [X] at hXcard; rw [erase_eq_of_notMem hna] at hXcard; omega
    have ha1_11 : a1 ∈ A1 ∩ B1 := by
      by_contra hna; rw [erase_eq_of_notMem hna] at h1eq; rw [h1eq] at h11; omega
    have ha2_12 : a2 ∈ A1 ∩ B2 := by
      by_contra hna; rw [erase_eq_of_notMem hna] at h2eq; rw [h2eq] at h12; omega
    have ha0_nX : a0 ∉ X := notMem_erase _ _
    have ha1_nX : a1 ∉ X := h1eq ▸ notMem_erase _ _
    have ha2_nX : a2 ∉ X := h2eq ▸ notMem_erase _ _
    -- Check if any of A0 ∩ B0, A0 ∩ B1, A0 ∩ B2 has an element outside {a0, a1, a2}
    by_cases h0_ext : ∃ z ∈ A0 ∩ B0, z ≠ a0 ∧ z ≠ a1 ∧ z ≠ a2
    · obtain ⟨z, hz, hz0, hz1, hz2⟩ := h0_ext
      have hU3' : 3 ≤ (((A1 ∩ B0).erase z) ∪ ((A1 ∩ B1).erase a1) ∪ ((A1 ∩ B2).erase a2)).card := by
        have hsub : insert a0 X ⊆ ((A1 ∩ B0).erase z) ∪ ((A1 ∩ B1).erase a1) ∪ ((A1 ∩ B2).erase a2) := by
          intro y hy; rcases mem_insert.mp hy with rfl | hyX
          · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨Ne.symm hz0, ha0_10⟩))
          · exact mem_union_left _ (mem_union_right _ (h1eq.symm ▸ hyX))
        have := card_le_card hsub; rw [card_insert_of_notMem ha0_nX] at this; omega
      obtain ⟨b0, b1, b2, hb⟩ := htry z a1 a2 hz ha1 ha2 hz1 hz2 h12ne hU3'
      exact ⟨z, a1, a2, b0, b1, b2, hz, ha1, ha2, hb.1, hb.2.1, hb.2.2.1, hz1, hz2, h12ne, hb.2.2.2⟩
    · by_cases h1_ext : ∃ z ∈ A0 ∩ B1, z ≠ a0 ∧ z ≠ a1 ∧ z ≠ a2
      · obtain ⟨z, hz, hz0, hz1, hz2⟩ := h1_ext
        have hU3' : 3 ≤ (((A1 ∩ B0).erase a0) ∪ ((A1 ∩ B1).erase z) ∪ ((A1 ∩ B2).erase a2)).card := by
          have hsub : insert a1 X ⊆ ((A1 ∩ B0).erase a0) ∪ ((A1 ∩ B1).erase z) ∪ ((A1 ∩ B2).erase a2) := by
            intro y hy; rcases mem_insert.mp hy with rfl | hyX
            · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨Ne.symm hz1, ha1_11⟩))
            · exact mem_union_left _ (mem_union_left _ hyX)
          have := card_le_card hsub; rw [card_insert_of_notMem ha1_nX] at this; omega
        obtain ⟨b0, b1, b2, hb⟩ := htry a0 z a2 ha0 hz ha2 (Ne.symm hz0) h02ne hz2 hU3'
        exact ⟨a0, z, a2, b0, b1, b2, ha0, hz, ha2, hb.1, hb.2.1, hb.2.2.1, Ne.symm hz0, h02ne, hz2, hb.2.2.2⟩
      · by_cases h2_ext : ∃ z ∈ A0 ∩ B2, z ≠ a0 ∧ z ≠ a1 ∧ z ≠ a2
        · obtain ⟨z, hz, hz0, hz1, hz2⟩ := h2_ext
          have hU3' : 3 ≤ (((A1 ∩ B0).erase a0) ∪ ((A1 ∩ B1).erase a1) ∪ ((A1 ∩ B2).erase z)).card := by
            have hsub : insert a2 X ⊆ ((A1 ∩ B0).erase a0) ∪ ((A1 ∩ B1).erase a1) ∪ ((A1 ∩ B2).erase z) := by
              intro y hy; rcases mem_insert.mp hy with rfl | hyX
              · exact mem_union_right _ (mem_erase.mpr ⟨Ne.symm hz2, ha2_12⟩)
              · exact mem_union_left _ (mem_union_left _ hyX)
            have := card_le_card hsub; rw [card_insert_of_notMem ha2_nX] at this; omega
          obtain ⟨b0, b1, b2, hb⟩ := htry a0 a1 z ha0 ha1 hz h01ne (Ne.symm hz0) (Ne.symm hz1) hU3'
          exact ⟨a0, a1, z, b0, b1, b2, ha0, ha1, hz, hb.1, hb.2.1, hb.2.2.1, h01ne, Ne.symm hz0, Ne.symm hz1, hb.2.2.2⟩
        · -- All three A0 ∩ B_i equal {a0, a1, a2}! Cyclically shift to (a1, a2, a0)!
          push Not at h0_ext h1_ext h2_ext
          have hsub0 : A0 ∩ B0 ⊆ {a0, a1, a2} := fun z hz => by
            by_contra h; simp only [mem_insert, mem_singleton, not_or] at h
            exact h.2.2 (h0_ext z hz h.1 h.2.1)
          have hsub1 : A0 ∩ B1 ⊆ {a0, a1, a2} := fun z hz => by
            by_contra h; simp only [mem_insert, mem_singleton, not_or] at h
            exact h.2.2 (h1_ext z hz h.1 h.2.1)
          have hsub2 : A0 ∩ B2 ⊆ {a0, a1, a2} := fun z hz => by
            by_contra h; simp only [mem_insert, mem_singleton, not_or] at h
            exact h.2.2 (h2_ext z hz h.1 h.2.1)
          have h3c : ({a0, a1, a2} : Finset (Fin 7)).card = 3 := by
            rw [card_insert_of_notMem (by simp [h01ne, h02ne]), card_pair h12ne]
          have hE0 := eq_of_subset_of_card_le hsub0 (by omega)
          have hE1 := eq_of_subset_of_card_le hsub1 (by omega)
          have hE2 := eq_of_subset_of_card_le hsub2 (by omega)
          have ha1_0 : a1 ∈ A0 ∩ B0 := hE0 ▸ by simp
          have ha2_1 : a2 ∈ A0 ∩ B1 := hE1 ▸ by simp
          have ha0_2 : a0 ∈ A0 ∩ B2 := hE2 ▸ by simp
          have hU3' : 3 ≤ (((A1 ∩ B0).erase a1) ∪ ((A1 ∩ B1).erase a2) ∪ ((A1 ∩ B2).erase a0)).card := by
            have hsub : insert a0 X ⊆ ((A1 ∩ B0).erase a1) ∪ ((A1 ∩ B1).erase a2) ∪ ((A1 ∩ B2).erase a0) := by
              intro y hy; rcases mem_insert.mp hy with rfl | hyX
              · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨h01ne, ha0_10⟩))
              · have hyne : y ≠ a1 := fun h => ha1_nX (h ▸ hyX)
                exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hyne, (mem_erase.mp hyX).2⟩))
            have := card_le_card hsub; rw [card_insert_of_notMem ha0_nX] at this; omega
          obtain ⟨b0, b1, b2, hb⟩ := htry a1 a2 a0 ha1_0 ha2_1 ha0_2 h12ne h01ne.symm h02ne.symm hU3'
          exact ⟨a1, a2, a0, b0, b1, b2, ha1_0, ha2_1, ha0_2, hb.1, hb.2.1, hb.2.2.1,
            h12ne, h01ne.symm, h02ne.symm, hb.2.2.2⟩

private structure H2Env where
  L : Finset (Finset (Fin 13))
  L3 : Finset (Finset (Fin 13))
  hL3_eq : L3 = L.filter fun b => 3 ≤ b.card
  M : Finset (Finset (Fin 13))
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hMsub : M ⊆ L
  hML3 : ∀ a ∈ L3, a ∈ M
  hMdeg : ∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card
  hMno : ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1
  hL3lo : 12 ≤ L3.card
  hL3hi : L3.card ≤ 13
  hb4 : ∀ b ∈ L, b.card ≤ 4
  hn4 : (L.filter fun b => b.card = 4).card = 5
  hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃
  hno6 : ¬ ∃ c3 : ↑L3 → Fin 6,
    ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  c3 : ↑L3 → Fin 7
  hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  hq10 : (Finset.univ.filter fun v : Fin 13 => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 1
  hP4 : 4 ≤ (Finset.univ.filter fun v : Fin 13 => 7 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card

namespace H2Env

private lemma mem_L3 (e : H2Env) {b : Finset (Fin 13)} : b ∈ e.L3 ↔ b ∈ e.L ∧ 3 ≤ b.card := by
  rw [e.hL3_eq, mem_filter]

private def E2 (e : H2Env) : Finset (Finset (Fin 13)) := e.L.filter fun b => b.card = 2
private def d2 (e : H2Env) (v : Fin 13) : ℕ := (e.L.filter fun b => b.card = 2 ∧ v ∈ b).card
private def d3 (e : H2Env) (v : Fin 13) : ℕ := (e.L.filter fun b => b.card = 3 ∧ v ∈ b).card
private def d4 (e : H2Env) (v : Fin 13) : ℕ := (e.L.filter fun b => b.card = 4 ∧ v ∈ b).card
private def dbig (e : H2Env) (v : Fin 13) : ℕ := e.d4 v + e.d3 v
private def n3 (e : H2Env) : ℕ := (e.L.filter fun b => b.card = 3).card
private def P (e : H2Env) : Finset (Fin 13) := Finset.univ.filter fun v => 7 ≤ e.d2 v
private def Y (e : H2Env) : Finset (Fin 13) := Finset.univ \ e.P
private def S (e : H2Env) (c : Fin 7) : Finset (Fin 13) :=
  (e.L3.attach.filter fun A => e.c3 A = c).biUnion fun A => A.1
private def F (e : H2Env) (v : Fin 13) : Finset (Fin 7) := Finset.univ.filter fun c => v ∉ e.S c
private def e2P (e : H2Env) : Finset (Finset (Fin 13)) := e.E2.filter fun x => x ⊆ e.P
private def e2Y (e : H2Env) : Finset (Finset (Fin 13)) := e.E2.filter fun x => x ⊆ e.Y

private lemma E2_filter_eq_d2 (e : H2Env) (v : Fin 13) :
    (e.E2.filter fun x => v ∈ x).card = e.d2 v := by
  dsimp only [E2, d2]; congr 1; ext x; simp [and_assoc]

private lemma pair_eq_of_mem_E2 (e : H2Env) {x : Finset (Fin 13)} (hx : x ∈ e.E2)
    {u v : Fin 13} (hu : u ∈ x) (hv : v ∈ x) (huv : u ≠ v) : x = {u, v} := by
  have hc : x.card = 2 := (mem_filter.mp hx).2
  have hsub : ({u, v} : Finset (Fin 13)) ⊆ x := by
    intro w hw; rcases mem_insert.mp hw with rfl | hw
    · exact hu
    · rw [mem_singleton.mp hw]; exact hv
  exact (eq_of_subset_of_card_le hsub (by rw [card_pair huv, hc])).symm

private lemma mem_E2_iff_pair (e : H2Env) {u v : Fin 13} (huv : u ≠ v) :
    ({u, v} : Finset (Fin 13)) ∈ e.E2 ↔
    ∀ b ∈ e.L3, ¬ (u ∈ b ∧ v ∈ b) := by
  constructor
  · intro h2 b hb ⟨hub, hvb⟩
    have h2L : ({u, v} : Finset (Fin 13)) ∈ e.L := (mem_filter.mp h2).1
    have hbL : b ∈ e.L := (e.mem_L3.mp hb).1
    have hne : ({u, v} : Finset (Fin 13)) ≠ b := by
      intro heq; have h3 := (e.mem_L3.mp hb).2; rw [← heq, card_pair huv] at h3; omega
    have hi := e.hlin _ h2L _ hbL hne
    have hsub : ({u, v} : Finset (Fin 13)) ⊆ ({u, v} : Finset (Fin 13)) ∩ b := fun w hw => by
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_inter.mpr ⟨by simp, hub⟩
      · rw [mem_singleton.mp hw]; exact mem_inter.mpr ⟨by simp, hvb⟩
    have := card_le_card hsub; rw [card_pair huv] at this; omega
  · intro hno
    obtain ⟨b, hbL, hub, hvb⟩ := e.hcov u v huv
    have h2 : b.card = 2 := by
      have hge := e.hsize b hbL
      by_contra hne
      exact hno b (e.mem_L3.mpr ⟨hbL, by omega⟩) ⟨hub, hvb⟩
    have hbe : b ∈ e.E2 := mem_filter.mpr ⟨hbL, h2⟩
    have := e.pair_eq_of_mem_E2 hbe hub hvb huv
    exact this ▸ hbe

private lemma kill_hMcore (e : H2Env)
    (E_used : Finset (Finset (Fin 13))) (col : Finset (Fin 13) → Fin 7)
    (hsub : E_used ⊆ e.E2)
    (hdisj : ∀ x ∈ E_used, ∀ y ∈ E_used, x ≠ y → col x = col y → Disjoint x y)
    (hcol_ok : ∀ x ∈ E_used, Disjoint (e.S (col x)) x)
    (hdeg6 : ∀ v : Fin 13, e.d2 v - (E_used.filter fun x => v ∈ x).card ≤ 6)
    (hacyc : ∀ B : Finset (Fin 13),
      B ⊆ Finset.univ.filter (fun v => e.d2 v - (E_used.filter fun x => v ∈ x).card = 6) →
      B.Nonempty →
      ∃ x ∈ B, ((e.E2 \ E_used).filter fun ed => x ∈ ed ∧ ed ⊆ B).card ≤ 1) :
    False := by
  let N : Fin 7 → Finset (Finset (Fin 13)) := fun c => E_used.filter fun x => col x = c
  have hbiU : Finset.univ.biUnion N = E_used := by
    ext x; simp only [N, mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨col x, hx, rfl⟩⟩
  have hM2_sub : ∀ v, (e.M.filter fun ed => ed.card = 2 ∧ v ∈ ed) \ E_used ⊆
      (e.E2.filter fun ed => v ∈ ed) \ E_used := fun v ed hed => by
    have hm := mem_sdiff.mp hed
    have hf := mem_filter.mp hm.1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨e.hMsub hf.1, hf.2.1⟩, hf.2.2⟩, hm.2⟩
  have hE2_diff : ∀ v, ((e.E2.filter fun ed => v ∈ ed) \ E_used).card =
      e.d2 v - (E_used.filter fun ed => v ∈ ed).card := fun v => by
    have hsubv : E_used.filter (fun ed => v ∈ ed) ⊆ e.E2.filter (fun ed => v ∈ ed) :=
      fun ed hed => mem_filter.mpr ⟨hsub (mem_filter.mp hed).1, (mem_filter.mp hed).2⟩
    have heq : (e.E2.filter fun ed => v ∈ ed) \ E_used =
        (e.E2.filter fun ed => v ∈ ed) \ (E_used.filter fun ed => v ∈ ed) := by
      ext ed; simp only [mem_sdiff, mem_filter]; tauto
    rw [heq, card_sdiff_of_subset hsubv, e.E2_filter_eq_d2]
  refine e.hMno ⟨7, e.c3, N, e.hc3, ?_, ?_, ?_, ?_⟩
  · intro c x hx y hy hxy
    have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
    exact hdisj x hx'.1 y hy'.1 hxy (hx'.2.trans hy'.2.symm)
  · intro A ed hed
    have hf := mem_filter.mp hed
    have hAsub : A.1 ⊆ e.S (col ed) := fun u hu =>
      mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hf.2.symm⟩, hu⟩
    exact (hcol_ok ed hf.1).mono_left hAsub
  · intro v; rw [hbiU]
    have hle := card_le_card (hM2_sub v); rw [hE2_diff v] at hle; have := hdeg6 v; omega
  · intro B hB hBne
    have hBsub : B ⊆ Finset.univ.filter (fun v => e.d2 v - (E_used.filter fun ed => v ∈ ed).card = 6) := by
      intro v hv
      have h13 := (mem_filter.mp (hB hv)).2
      rw [hbiU] at h13
      have hle := card_le_card (hM2_sub v); rw [hE2_diff v] at hle
      have := hdeg6 v
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    obtain ⟨x, hxB, hx1⟩ := hacyc B hBsub hBne
    refine ⟨x, hxB, (card_le_card ?_).trans hx1⟩
    intro ed hed; rw [hbiU] at hed
    have hf := mem_filter.mp hed; have hs := mem_sdiff.mp hf.1; have hm := mem_filter.mp hs.1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨e.hMsub hm.1, hm.2⟩, hs.2⟩, hf.2⟩

private lemma acyclic_of_card_edges_le_two {G : Finset (Finset (Fin 13))} {T : Finset (Fin 13)}
    (hG2 : ∀ ed ∈ G, ed.card = 2)
    (hle2 : (G.filter fun ed => ed ⊆ T).card ≤ 2) :
    ∀ B, B ⊆ T → B.Nonempty → ∃ x ∈ B, (G.filter fun ed => x ∈ ed ∧ ed ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  by_contra hall; push Not at hall
  have hsum_ge : 2 * B.card ≤ ∑ x ∈ B, (G.filter fun ed => x ∈ ed ∧ ed ⊆ B).card := by
    calc 2 * B.card = ∑ _x ∈ B, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ B, (G.filter fun ed => x ∈ ed ∧ ed ⊆ B).card := sum_le_sum fun x hx => hall x hx
  have hsum_eq : ∑ x ∈ B, (G.filter fun ed => x ∈ ed ∧ ed ⊆ B).card =
      2 * (G.filter fun ed => ed ⊆ B).card := by
    have h1 : ∑ x ∈ B, (G.filter fun ed => x ∈ ed ∧ ed ⊆ B).card =
        ∑ ed ∈ G.filter (fun ed => ed ⊆ B), (B.filter fun x => x ∈ ed).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun ed _ => ?_
      by_cases h1' : ed ⊆ B
      · simp [h1']
      · simp [h1']
    rw [h1]
    have h2 : ∑ ed ∈ G.filter (fun ed => ed ⊆ B), (B.filter fun x => x ∈ ed).card =
        ∑ _ed ∈ G.filter (fun ed => ed ⊆ B), 2 := by
      refine sum_congr rfl fun ed hed => ?_
      have hf := mem_filter.mp hed
      have hfeq : B.filter (fun x => x ∈ ed) = ed := by
        ext x; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hf.2 h, h⟩⟩
      rw [hfeq, hG2 ed hf.1]
    rw [h2]; simp [mul_comm]
  have hGB : (G.filter fun ed => ed ⊆ B).card ≤ 2 :=
    (card_le_card fun ed hed => mem_filter.mpr ⟨(mem_filter.mp hed).1, (mem_filter.mp hed).2.trans hBT⟩).trans hle2
  have hBle2 : B.card ≤ 2 := by omega
  -- If |B| ≤ 2, any vertex x ∈ B has at most 1 edge in B (every edge in B has card 2, so B = ed)!
  obtain ⟨x, hxB⟩ := hBne
  have hx1 : (G.filter fun ed => x ∈ ed ∧ ed ⊆ B).card ≤ 1 := by
    have hsub : G.filter (fun ed => x ∈ ed ∧ ed ⊆ B) ⊆ {B} := fun ed hed => by
      have hf := mem_filter.mp hed
      have h2 := hG2 ed hf.1
      exact mem_singleton.mpr (eq_of_subset_of_card_le hf.2.2 (by omega))
    exact (card_le_card hsub).trans (by simp)
  exact absurd (hall x hxB) (by omega)

private lemma acyclic_of_indep_plus_one {G : Finset (Finset (Fin 13))} {T I : Finset (Fin 13)}
    (hG2 : ∀ ed ∈ G, ed.card = 2)
    (hI : ∀ ed ∈ G, ¬ ed ⊆ I)
    (h1 : (T \ I).card ≤ 1) :
    ∀ B, B ⊆ T → B.Nonempty → ∃ x ∈ B, (G.filter fun ed => x ∈ ed ∧ ed ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  by_cases hBI : (B ∩ I).Nonempty
  · obtain ⟨x, hxBI⟩ := hBI
    have hxB := (mem_inter.mp hxBI).1
    have hxI := (mem_inter.mp hxBI).2
    refine ⟨x, hxB, ?_⟩
    -- Every edge ed ∈ G with x ∈ ed ∧ ed ⊆ B must contain a vertex of B \ I ⊆ T \ I (card ≤ 1)!
    by_cases hTI0 : (T \ I).card = 0
    · have h0 : (G.filter fun ed => x ∈ ed ∧ ed ⊆ B).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro ed hed
        have hf := mem_filter.mp hed
        apply hI ed hf.1
        intro y hy
        have hyT : y ∈ T := hBT (hf.2.2 hy)
        by_contra hyI
        have := card_pos.mpr ⟨y, mem_sdiff.mpr ⟨hyT, hyI⟩⟩; omega
      omega
    · obtain ⟨y0, hy0eq⟩ := card_eq_one.mp (by omega : (T \ I).card = 1)
      have hsub : G.filter (fun ed => x ∈ ed ∧ ed ⊆ B) ⊆ {{x, y0}} := fun ed hed => by
        have hf := mem_filter.mp hed
        have hex : ∃ y ∈ ed, y ∉ I := by
          by_contra hall; push Not at hall; exact hI ed hf.1 hall
        obtain ⟨y, hyed, hynI⟩ := hex
        have hy_y0 : y = y0 := mem_singleton.mp (hy0eq ▸ mem_sdiff.mpr ⟨hBT (hf.2.2 hyed), hynI⟩)
        have hxy : x ≠ y := fun h => hynI (h ▸ hxI)
        have hsub2 : ({x, y} : Finset (Fin 13)) ⊆ ed := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz
          · exact hf.2.1
          · rw [mem_singleton.mp hz]; exact hyed
        have heq := eq_of_subset_of_card_le hsub2 (by rw [card_pair hxy, hG2 ed hf.1])
        exact mem_singleton.mpr (by rw [← heq, hy_y0])
      exact (card_le_card hsub).trans (by simp)
  · -- B ∩ I = ∅ => B ⊆ T \ I, so B.card ≤ 1, hence 0 edges in B!
    have hBsub : B ⊆ T \ I := fun x hx =>
      mem_sdiff.mpr ⟨hBT hx, fun hxI => hBI ⟨x, mem_inter.mpr ⟨hx, hxI⟩⟩⟩
    have hB1 : B.card ≤ 1 := (card_le_card hBsub).trans h1
    obtain ⟨x, hxB⟩ := hBne
    refine ⟨x, hxB, ?_⟩
    have h0 : (G.filter fun ed => x ∈ ed ∧ ed ⊆ B).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro ed hed
      have hf := mem_filter.mp hed
      have := card_le_card hf.2.2; have := hG2 ed hf.1; omega
    omega

private lemma deg_identity (e : H2Env) (v : Fin 13) :
    e.d2 v + 3 * e.d4 v + 2 * e.d3 v = 12 := by
  let S := e.L.filter fun b => v ∈ b
  have hcov_u : (Finset.univ.erase v : Finset (Fin 13)) = S.biUnion (fun b => b.erase v) := by
    ext u; simp only [mem_erase, mem_univ, and_true, mem_biUnion, S, mem_filter]
    constructor
    · intro huv; obtain ⟨b, hbL, hvb, hub⟩ := e.hcov v u huv.symm
      exact ⟨b, ⟨hbL, hvb⟩, huv, hub⟩
    · rintro ⟨b, _, huv, _⟩; exact huv
  have hpw : (S : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hab
    refine disjoint_left.mpr fun u hua hub => ?_
    have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
    have hua' := mem_erase.mp hua; have hub' := mem_erase.mp hub
    have hi := e.hlin a ha'.1 b hb'.1 hab
    have hsub : ({u, v} : Finset (Fin 13)) ⊆ a ∩ b := fun w hw => by
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_inter.mpr ⟨hua'.2, hub'.2⟩
      · rw [mem_singleton.mp hw]; exact mem_inter.mpr ⟨ha'.2, hb'.2⟩
    have := card_le_card hsub; rw [card_pair hua'.1] at this; omega
  have h12 : 12 = ∑ b ∈ S, (b.card - 1) := by
    have hc : (Finset.univ.erase v : Finset (Fin 13)).card = 12 := by simp
    rw [← hc, hcov_u, card_biUnion hpw]
    refine sum_congr rfl fun b hb => ?_
    have := card_erase_add_one (mem_filter.mp hb).2; omega
  let S2 := e.L.filter fun b => b.card = 2 ∧ v ∈ b
  let S3 := e.L.filter fun b => b.card = 3 ∧ v ∈ b
  let S4 := e.L.filter fun b => b.card = 4 ∧ v ∈ b
  have hpart : S = S2 ∪ S3 ∪ S4 := by
    ext b; simp only [S, S2, S3, S4, mem_filter, mem_union]
    constructor
    · intro ⟨hbL, hvb⟩; have h2 := e.hsize b hbL; have h4 := e.hb4 b hbL
      by_cases hc2 : b.card = 2
      · exact Or.inl (Or.inl ⟨hbL, hc2, hvb⟩)
      · by_cases hc3 : b.card = 3
        · exact Or.inl (Or.inr ⟨hbL, hc3, hvb⟩)
        · exact Or.inr ⟨hbL, by omega, hvb⟩
    · rintro ((⟨hbL, _, hvb⟩ | ⟨hbL, _, hvb⟩) | ⟨hbL, _, hvb⟩) <;> exact ⟨hbL, hvb⟩
  have hd23 : Disjoint S2 S3 := disjoint_left.mpr fun b h1 h2 => by
    have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  have hd234 : Disjoint (S2 ∪ S3) S4 := disjoint_left.mpr fun b h1 h2 => by
    have h4 := (mem_filter.mp h2).2.1
    rcases mem_union.mp h1 with h1' | h1'
    · have := (mem_filter.mp h1').2.1; omega
    · have := (mem_filter.mp h1').2.1; omega
  rw [hpart, sum_union hd234, sum_union hd23] at h12
  have hs2 : ∑ b ∈ S2, (b.card - 1) = e.d2 v := by
    calc ∑ b ∈ S2, (b.card - 1) = ∑ _b ∈ S2, 1 := sum_congr rfl fun b hb => by
          have := (mem_filter.mp hb).2.1; omega
      _ = e.d2 v := by simp [S2, d2]
  have hs3 : ∑ b ∈ S3, (b.card - 1) = 2 * e.d3 v := by
    calc ∑ b ∈ S3, (b.card - 1) = ∑ _b ∈ S3, 2 := sum_congr rfl fun b hb => by
          have := (mem_filter.mp hb).2.1; omega
      _ = 2 * e.d3 v := by simp [S3, d3, mul_comm]
  have hs4 : ∑ b ∈ S4, (b.card - 1) = 3 * e.d4 v := by
    calc ∑ b ∈ S4, (b.card - 1) = ∑ _b ∈ S4, 3 := sum_congr rfl fun b hb => by
          have := (mem_filter.mp hb).2.1; omega
      _ = 3 * e.d4 v := by simp [S4, d4, mul_comm]
  omega

private lemma dbig_of_d2 (e : H2Env) (v : Fin 13) :
    (e.d2 v = 7 → e.d4 v = 1 ∧ e.d3 v = 1) ∧
    (e.d2 v = 8 → e.d4 v = 0 ∧ e.d3 v = 2) ∧
    (e.d2 v = 9 → e.d4 v = 1 ∧ e.d3 v = 0) ∧
    (e.d2 v = 10 → e.d4 v = 0 ∧ e.d3 v = 1) ∧
    (e.d2 v ≠ 11) ∧
    (e.d2 v = 12 → e.d4 v = 0 ∧ e.d3 v = 0) ∧
    (e.d2 v = 6 → e.dbig v ≤ 3) ∧
    (7 ≤ e.d2 v → e.dbig v ≤ 2) := by
  have h := e.deg_identity v
  dsimp only [dbig]
  refine ⟨fun h7 => by omega, fun h8 => by omega, fun h9 => by omega, fun h10 => by omega,
    by omega, fun h12 => by omega, fun h6 => by omega, fun h7 => by omega⟩

private lemma n3_eq (e : H2Env) : e.L3.card = 5 + e.n3 ∧ (e.n3 = 7 ∨ e.n3 = 8) := by
  have hpart : e.L3 = (e.L.filter fun b => b.card = 4) ∪ (e.L.filter fun b => b.card = 3) := by
    ext b; simp only [e.mem_L3, mem_filter, mem_union]
    constructor
    · intro ⟨hbL, h3⟩; have h4 := e.hb4 b hbL
      by_cases h : b.card = 4
      · exact Or.inl ⟨hbL, h⟩
      · exact Or.inr ⟨hbL, by omega⟩
    · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
  have hdisj : Disjoint (e.L.filter fun b => b.card = 4) (e.L.filter fun b => b.card = 3) :=
    disjoint_left.mpr fun b h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hcard : e.L3.card = 5 + e.n3 := by rw [hpart, card_union_of_disjoint hdisj, e.hn4]; rfl
  have hlo := e.hL3lo; have hhi := e.hL3hi
  change 12 ≤ e.L3.card at hlo; change e.L3.card ≤ 13 at hhi
  exact ⟨hcard, by omega⟩

private lemma sum_d2_all (e : H2Env) : ∑ v : Fin 13, e.d2 v = 96 - 6 * e.n3 := by
  have hsum_deg : ∑ v : Fin 13, (e.d2 v + 3 * e.d4 v + 2 * e.d3 v) = 156 := by
    calc ∑ v : Fin 13, (e.d2 v + 3 * e.d4 v + 2 * e.d3 v) = ∑ _v : Fin 13, 12 :=
          sum_congr rfl fun v _ => e.deg_identity v
      _ = 156 := by simp
  have hd4s : ∑ v : Fin 13, e.d4 v = 20 := by
    have h1 : ∑ v : Fin 13, e.d4 v = ∑ b ∈ e.L.filter (fun b => b.card = 4), b.card := by
      have hstep : ∀ v : Fin 13, e.d4 v = ∑ b ∈ e.L, (if b.card = 4 ∧ v ∈ b then 1 else 0) :=
        fun v => by simp only [d4, card_eq_sum_ones, sum_filter]
      rw [sum_congr rfl fun v _ => hstep v, sum_comm, sum_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases h4 : b.card = 4
      · simp only [h4, true_and, ↓reduceIte]
        rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter]; simp [h4]
      · simp only [h4, false_and, ↓reduceIte, sum_const_zero]
    rw [h1]
    calc ∑ b ∈ e.L.filter (fun b => b.card = 4), b.card =
          ∑ _b ∈ e.L.filter (fun b => b.card = 4), 4 := sum_congr rfl fun b hb => (mem_filter.mp hb).2
      _ = 20 := by rw [sum_const, e.hn4]; rfl
  have hd3s : ∑ v : Fin 13, e.d3 v = 3 * e.n3 := by
    have h1 : ∑ v : Fin 13, e.d3 v = ∑ b ∈ e.L.filter (fun b => b.card = 3), b.card := by
      have hstep : ∀ v : Fin 13, e.d3 v = ∑ b ∈ e.L, (if b.card = 3 ∧ v ∈ b then 1 else 0) :=
        fun v => by simp only [d3, card_eq_sum_ones, sum_filter]
      rw [sum_congr rfl fun v _ => hstep v, sum_comm, sum_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases h3 : b.card = 3
      · simp only [h3, true_and, ↓reduceIte]
        rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter]; simp [h3]
      · simp only [h3, false_and, ↓reduceIte, sum_const_zero]
    rw [h1]
    calc ∑ b ∈ e.L.filter (fun b => b.card = 3), b.card =
          ∑ _b ∈ e.L.filter (fun b => b.card = 3), 3 := sum_congr rfl fun b hb => (mem_filter.mp hb).2
      _ = 3 * e.n3 := by simp [n3, mul_comm]
  simp only [sum_add_distrib, ← mul_sum] at hsum_deg
  rw [hd4s, hd3s] at hsum_deg
  have hn3 := e.n3_eq.2
  omega

private lemma E2_card (e : H2Env) : e.E2.card = 48 - 3 * e.n3 := by
  have h1 : ∑ v : Fin 13, e.d2 v = 2 * e.E2.card := by
    have hsum : ∑ v : Fin 13, e.d2 v = ∑ ed ∈ e.E2, ed.card := by
      have hstep : ∀ v : Fin 13, e.d2 v = ∑ b ∈ e.L, (if b.card = 2 ∧ v ∈ b then 1 else 0) :=
        fun v => by simp only [d2, card_eq_sum_ones, sum_filter]
      rw [sum_congr rfl fun v _ => hstep v, sum_comm]; dsimp only [E2]; rw [sum_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases h2 : b.card = 2
      · simp only [h2, true_and, ↓reduceIte]
        rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter]; simp [h2]
      · simp only [h2, false_and, ↓reduceIte, sum_const_zero]
    rw [hsum]
    calc ∑ ed ∈ e.E2, ed.card = ∑ _ed ∈ e.E2, 2 := sum_congr rfl fun ed hed => (mem_filter.mp hed).2
      _ = 2 * e.E2.card := by simp [mul_comm]
  have h2 := e.sum_d2_all
  have hn3 := e.n3_eq.2
  omega

private lemma e2P_le_choose2 (e : H2Env) : 2 * e.e2P.card ≤ e.P.card * (e.P.card - 1) := by
  have h1 : e.e2P ⊆ e.P.powersetCard 2 := fun ed hed => by
    have hf := mem_filter.mp hed
    exact mem_powersetCard.mpr ⟨hf.2, (mem_filter.mp hf.1).2⟩
  have h2 := card_le_card h1
  rw [card_powersetCard, Nat.choose_two_right] at h2
  have hdiv : 2 * (e.P.card * (e.P.card - 1) / 2) = e.P.card * (e.P.card - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self e.P.card).two_dvd
  omega

private lemma pair_count_identity (e : H2Env) :
    (∑ v ∈ e.P, (e.d2 v - 7)) + e.e2Y.card + 7 * e.P.card + 3 * e.n3 = e.e2P.card + 48 := by
  let e2C := e.E2.filter fun x => (x ∩ e.P).card = 1
  have hpart : e.E2 = e.e2P ∪ e2C ∪ e.e2Y := by
    ext x; simp only [e2P, e2C, e2Y, mem_union, mem_filter]
    constructor
    · intro hx
      have h2 : x.card = 2 := (mem_filter.mp hx).2
      have hle : (x ∩ e.P).card ≤ 2 := (card_le_card inter_subset_left).trans (by omega)
      by_cases hc2 : (x ∩ e.P).card = 2
      · left; left; refine ⟨hx, ?_⟩
        have hEq := eq_of_subset_of_card_le inter_subset_left (by omega : x.card ≤ (x ∩ e.P).card)
        exact hEq ▸ inter_subset_right
      · by_cases hc1 : (x ∩ e.P).card = 1
        · left; right; exact ⟨hx, hc1⟩
        · right; refine ⟨hx, ?_⟩
          have hc0 : (x ∩ e.P).card = 0 := by omega
          intro v hv; exact mem_sdiff.mpr ⟨mem_univ _, fun hvP => by
            have := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hvP⟩⟩; omega⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hd1 : Disjoint e.e2P e2C := disjoint_left.mpr fun x h1 h2 => by
    have hsub := (mem_filter.mp h1).2
    have h2c : x.card = 2 := (mem_filter.mp (mem_filter.mp h1).1).2
    have hi : x ∩ e.P = x := inter_eq_left.mpr hsub
    have := (mem_filter.mp h2).2; rw [hi] at this; omega
  have hd2 : Disjoint (e.e2P ∪ e2C) e.e2Y := disjoint_left.mpr fun x h1 h2 => by
    have hsubY := (mem_filter.mp h2).2
    have h0 : (x ∩ e.P).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv; exact (mem_sdiff.mp (hsubY (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2
    rcases mem_union.mp h1 with h1' | h1'
    · have hsubP := (mem_filter.mp h1').2
      have h2c : x.card = 2 := (mem_filter.mp (mem_filter.mp h1').1).2
      rw [inter_eq_left.mpr hsubP] at h0; omega
    · have := (mem_filter.mp h1').2; omega
  have hE2sum : e.E2.card = e.e2P.card + e2C.card + e.e2Y.card := by
    rw [hpart, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hPsum : ∑ v ∈ e.P, e.d2 v = 2 * e.e2P.card + e2C.card := by
    have h1 : ∑ v ∈ e.P, e.d2 v = ∑ x ∈ e.E2, (x ∩ e.P).card := by
      have hstep : ∀ v ∈ e.P, e.d2 v = ∑ x ∈ e.E2, (if v ∈ x then 1 else 0) := fun v _ => by
        rw [← e.E2_filter_eq_d2 v, card_eq_sum_ones, sum_filter]
      rw [sum_congr rfl hstep, sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter]; simp only [sum_const, smul_eq_mul, mul_one]
      congr 1; ext v; simp only [mem_filter, mem_inter]; tauto
    rw [h1, hpart, sum_union hd2, sum_union hd1]
    have s1 : ∑ x ∈ e.e2P, (x ∩ e.P).card = 2 * e.e2P.card := by
      calc ∑ x ∈ e.e2P, (x ∩ e.P).card = ∑ _x ∈ e.e2P, 2 := sum_congr rfl fun x hx => by
            rw [inter_eq_left.mpr (mem_filter.mp hx).2]; exact (mem_filter.mp (mem_filter.mp hx).1).2
        _ = 2 * e.e2P.card := by simp [mul_comm]
    have s2 : ∑ x ∈ e2C, (x ∩ e.P).card = e2C.card := by
      calc ∑ x ∈ e2C, (x ∩ e.P).card = ∑ _x ∈ e2C, 1 := sum_congr rfl fun x hx => (mem_filter.mp hx).2
        _ = e2C.card := by simp
    have s3 : ∑ x ∈ e.e2Y, (x ∩ e.P).card = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv; exact (mem_sdiff.mp ((mem_filter.mp hx).2 (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2
    omega
  have hshift : ∑ v ∈ e.P, e.d2 v = ∑ v ∈ e.P, (e.d2 v - 7) + 7 * e.P.card := by
    have : ∑ v ∈ e.P, e.d2 v = ∑ v ∈ e.P, ((e.d2 v - 7) + 7) := sum_congr rfl fun v hv => by
      have := (mem_filter.mp hv).2; omega
    rw [this, sum_add_distrib]; simp [mul_comm]
  have hE2 := e.E2_card
  have hn3 := e.n3_eq.2
  omega

private lemma card_P_le_5 (e : H2Env) : e.P.card ≤ 5 := by
  have hpc := e.pair_count_identity
  have he2P := e.e2P_le_choose2
  have hn3 := e.n3_eq.2
  have hE2 := e.E2_card
  have he2P_le_E2 : e.e2P.card ≤ e.E2.card := card_le_card (filter_subset _ _)
  have hP7 : e.P.card ≤ 7 := by omega
  have hP6 : e.P.card ≤ 6 := by
    by_contra hgt
    have h7 : e.P.card = 7 := by omega
    rw [h7] at hpc he2P; omega
  by_contra hgt
  have h6 : e.P.card = 6 := by omega
  rw [h6] at hpc he2P
  have hn3_7 : e.n3 = 7 := by omega
  have he2P_15 : e.e2P.card = 15 := by omega
  have hsum0 : ∑ v ∈ e.P, (e.d2 v - 7) = 0 := by omega
  have hd2_7 : ∀ v ∈ e.P, e.d2 v = 7 := fun v hv => by
    have h0 := (sum_eq_zero_iff.mp hsum0) v hv
    have hge := (mem_filter.mp hv).2; omega
  -- Every v ∈ P has d4(v) = 1, hence a 4-block f v containing v.
  have hex4 : ∀ v ∈ e.P, ∃ b ∈ e.L.filter (fun b => b.card = 4), v ∈ b := fun v hv => by
    have hd4 := (e.dbig_of_d2 v).1 (hd2_7 v hv)
    have hpos : 0 < (e.L.filter fun b => b.card = 4 ∧ v ∈ b).card := by dsimp only [d4] at hd4; omega
    obtain ⟨b, hb⟩ := card_pos.mp hpos
    have hbf := mem_filter.mp hb
    exact ⟨b, mem_filter.mpr ⟨hbf.1, hbf.2.1⟩, hbf.2.2⟩
  -- Since e2P.card = 15 = C(6, 2), EVERY pair {u, v} ⊆ P is in e.E2!
  have hpow : e.e2P = e.P.powersetCard 2 := eq_of_subset_of_card_le
    (fun ed hed => mem_powersetCard.mpr ⟨(mem_filter.mp hed).2, (mem_filter.mp (mem_filter.mp hed).1).2⟩)
    (by rw [card_powersetCard, h6, he2P_15]; decide)
  -- Pick b_v for each v ∈ P; they must be pairwise distinct!
  choose f hfL hfv using fun v (hv : v ∈ e.P) => hex4 v hv
  have hinj : ∀ u (hu : u ∈ e.P) v (hv : v ∈ e.P), f u hu = f v hv → u = v := by
    intro u hu v hv heq
    by_contra huv
    have hpair : ({u, v} : Finset (Fin 13)) ∈ e.e2P := by
      rw [hpow]; exact mem_powersetCard.mpr ⟨fun w hw => by
        rcases mem_insert.mp hw with rfl | hw; exact hu; rw [mem_singleton.mp hw]; exact hv, card_pair huv⟩
    have hpairE2 : ({u, v} : Finset (Fin 13)) ∈ e.E2 := (mem_filter.mp hpair).1
    have hfbL3 : f u hu ∈ e.L3 := e.mem_L3.mpr ⟨(mem_filter.mp (hfL u hu)).1, by have := (mem_filter.mp (hfL u hu)).2; omega⟩
    exact (e.mem_E2_iff_pair huv).mp hpairE2 (f u hu) hfbL3 ⟨hfv u hu, heq ▸ hfv v hv⟩
  have h6le5 : e.P.card ≤ (e.L.filter fun b => b.card = 4).card :=
    card_le_card_of_injOn (fun v => if h : v ∈ e.P then f v h else ∅)
      (fun v hv => by
        have hv' : v ∈ e.P := hv
        show (if h : v ∈ e.P then f v h else ∅) ∈ e.L.filter fun b => b.card = 4
        rw [dif_pos hv']; exact hfL v hv')
      (fun u hu v hv heq => by
        have hu' : u ∈ e.P := hu; have hv' : v ∈ e.P := hv
        change (if h : u ∈ e.P then f u h else ∅) = (if h : v ∈ e.P then f v h else ∅) at heq
        rw [dif_pos hu', dif_pos hv'] at heq; exact hinj u hu' v hv' heq)
  rw [h6, e.hn4] at h6le5; omega

private lemma no6_of_empty_color (e : H2Env) (c0 : Fin 7) (hempty : ∀ A : ↑e.L3, e.c3 A ≠ c0) : False := by
  let g : Fin 7 → Fin 6 := fun c =>
    if h : c.1 < c0.1 then ⟨c.1, by omega⟩ else ⟨c.1 - 1, by omega⟩
  refine e.hno6 ⟨fun A => g (e.c3 A), fun A B hAB hi hEq => ?_⟩
  have hne := e.hc3 A B hAB hi
  have h1 := hempty A; have h2 := hempty B
  have hne1 : (e.c3 A).1 ≠ c0.1 := fun h => h1 (Fin.ext h)
  have hne2 : (e.c3 B).1 ≠ c0.1 := fun h => h2 (Fin.ext h)
  dsimp only [g] at hEq
  split_ifs at hEq with ha hb <;> simp only [Fin.mk.injEq] at hEq
  · exact hne (Fin.ext hEq)
  · omega
  · omega
  · exact hne (Fin.ext (by omega))

private lemma c3_props (e : H2Env) :
    let a := fun c : Fin 7 => (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 4).card
    let b := fun c : Fin 7 => (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 3).card
    (∀ c, (e.S c).card = 4 * a c + 3 * b c) ∧
    (∀ c, a c ≤ 2) ∧
    (∑ c : Fin 7, a c = 5) ∧
    (∑ c : Fin 7, b c = e.n3) ∧
    (∀ c, 1 ≤ a c + b c) ∧
    (∀ c, 3 ≤ (e.S c).card) ∧
    (∑ c : Fin 7, (e.S c).card = 20 + 3 * e.n3) := by
  intro a b
  have hpw : ∀ c : Fin 7, ((e.L3.attach.filter fun A => e.c3 A = c) : Set ↑e.L3).PairwiseDisjoint (fun A => A.1) := by
    intro c A hA B hB hne; by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huA, huB⟩ := hnd
    exact e.hc3 A B hne ⟨u, mem_inter.mpr ⟨huA, huB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hpart : ∀ c : Fin 7, e.L3.attach.filter (fun A => e.c3 A = c) =
      (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 4) ∪
      (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 3) := fun c => by
    ext A; simp only [mem_filter, mem_attach, true_and, mem_union]
    constructor
    · intro hc; have hL := (e.mem_L3.mp A.2).1; have h3 := (e.mem_L3.mp A.2).2; have h4 := e.hb4 A.1 hL
      by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  have hdisj_c : ∀ c : Fin 7, Disjoint (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 4)
      (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 3) := fun c =>
    disjoint_left.mpr fun A h1 h2 => by have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
  have hw_eq : ∀ c : Fin 7, (e.S c).card = 4 * a c + 3 * b c := fun c => by
    dsimp only [S]
    rw [card_biUnion (hpw c), hpart c, sum_union (hdisj_c c)]
    have h4s : ∑ A ∈ e.L3.attach.filter (fun A => e.c3 A = c ∧ A.1.card = 4), A.1.card = 4 * a c := by
      calc _ = ∑ _A ∈ e.L3.attach.filter (fun A => e.c3 A = c ∧ A.1.card = 4), 4 :=
            sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 4 * a c := by simp [a, mul_comm]
    have h3s : ∑ A ∈ e.L3.attach.filter (fun A => e.c3 A = c ∧ A.1.card = 3), A.1.card = 3 * b c := by
      calc _ = ∑ _A ∈ e.L3.attach.filter (fun A => e.c3 A = c ∧ A.1.card = 3), 3 :=
            sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 3 * b c := by simp [b, mul_comm]
    rw [h4s, h3s]
  have ha_le2 : ∀ c : Fin 7, a c ≤ 2 := fun c => by
    by_contra hgt
    have h3 : 3 ≤ (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 4).card := by dsimp only [a] at hgt; omega
    obtain ⟨s3, hs3sub, hs3c⟩ := exists_subset_card_eq h3
    obtain ⟨A₁, A₂, A₃, h12, h13, h23, hs3eq⟩ := card_eq_three.mp hs3c
    have hm1 := hs3sub (hs3eq ▸ mem_insert_self _ _)
    have hm2 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hm3 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hdisj : ∀ X Y, X ∈ e.L3.attach.filter (fun A => e.c3 A = c ∧ A.1.card = 4) →
        Y ∈ e.L3.attach.filter (fun A => e.c3 A = c ∧ A.1.card = 4) → X ≠ Y → Disjoint X.1 Y.1 :=
      fun X Y hX hY hXY => by
        by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huX, huY⟩ := hnd
        exact e.hc3 X Y hXY ⟨u, mem_inter.mpr ⟨huX, huY⟩⟩ ((mem_filter.mp hX).2.1.trans (mem_filter.mp hY).2.1.symm)
    exact e.hno3 ⟨A₁.1, (e.mem_L3.mp A₁.2).1, A₂.1, (e.mem_L3.mp A₂.2).1, A₃.1, (e.mem_L3.mp A₃.2).1,
      (mem_filter.mp hm1).2.2, (mem_filter.mp hm2).2.2, (mem_filter.mp hm3).2.2,
      hdisj A₁ A₂ hm1 hm2 h12, hdisj A₁ A₃ hm1 hm3 h13, hdisj A₂ A₃ hm2 hm3 h23⟩
  have hsum_a : ∑ c : Fin 7, a c = 5 := by
    have h1 : ∑ c : Fin 7, a c = (e.L3.attach.filter fun A => A.1.card = 4).card := by
      dsimp only [a]; rw [← card_biUnion]
      · congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
        exact ⟨fun ⟨_, _, h4⟩ => h4, fun h4 => ⟨e.c3 A, rfl, h4⟩⟩
      · intro j1 _ j2 _ hne; exact disjoint_left.mpr fun A h1 h2 =>
          hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
    have h2 : (e.L3.attach.filter fun A => A.1.card = 4).card = (e.L.filter fun x => x.card = 4).card := by
      refine card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA; exact mem_filter.mpr ⟨(e.mem_L3.mp A.2).1, (mem_filter.mp hA).2⟩
      · intro A₁ _ A₂ _ h; exact Subtype.ext h
      · intro x hx; refine ⟨⟨x, e.mem_L3.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx).2⟩, rfl⟩
    rw [h1, h2, e.hn4]
  have hsum_b : ∑ c : Fin 7, b c = e.n3 := by
    have h1 : ∑ c : Fin 7, b c = (e.L3.attach.filter fun A => A.1.card = 3).card := by
      dsimp only [b]; rw [← card_biUnion]
      · congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
        exact ⟨fun ⟨_, _, h3⟩ => h3, fun h3 => ⟨e.c3 A, rfl, h3⟩⟩
      · intro j1 _ j2 _ hne; exact disjoint_left.mpr fun A h1 h2 =>
          hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
    have h2 : (e.L3.attach.filter fun A => A.1.card = 3).card = e.n3 := by
      refine card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA; exact mem_filter.mpr ⟨(e.mem_L3.mp A.2).1, (mem_filter.mp hA).2⟩
      · intro A₁ _ A₂ _ h; exact Subtype.ext h
      · intro x hx; refine ⟨⟨x, e.mem_L3.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx).2⟩, rfl⟩
    rw [h1, h2]
  have hge1 : ∀ c : Fin 7, 1 ≤ a c + b c := fun c => by
    by_contra h0
    refine e.no6_of_empty_color c fun A hcA => ?_
    have hm : A ∈ e.L3.attach.filter fun A => e.c3 A = c := mem_filter.mpr ⟨mem_attach _ _, hcA⟩
    rw [hpart c] at hm
    have hcard := card_pos.mpr ⟨A, hm⟩
    rw [card_union_of_disjoint (hdisj_c c)] at hcard; dsimp only [a, b] at h0; omega
  have hw3 : ∀ c : Fin 7, 3 ≤ (e.S c).card := fun c => by
    have := hw_eq c; have := hge1 c; omega
  have hsumS : ∑ c : Fin 7, (e.S c).card = 20 + 3 * e.n3 := by
    calc ∑ c : Fin 7, (e.S c).card = ∑ c : Fin 7, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_eq c
      _ = 4 * ∑ c : Fin 7, a c + 3 * ∑ c : Fin 7, b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 20 + 3 * e.n3 := by rw [hsum_a, hsum_b]
  exact ⟨hw_eq, ha_le2, hsum_a, hsum_b, hge1, hw3, hsumS⟩

private lemma card_F (e : H2Env) (v : Fin 13) : (e.F v).card = 7 - e.dbig v := by
  let C_v := Finset.univ.filter fun c : Fin 7 => v ∈ e.S c
  have hdisj : Disjoint (e.F v) C_v := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hun : e.F v ∪ C_v = Finset.univ := by
    ext c; simp only [F, C_v, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hsum : (e.F v).card + C_v.card = 7 := by
    rw [← card_union_of_disjoint hdisj, hun]; simp
  have hCv : C_v.card = e.dbig v := by
    have hbij : C_v.card = (e.L3.attach.filter fun A => v ∈ A.1).card := by
      symm; refine card_bij (fun A _ => e.c3 A) ?_ ?_ ?_
      · intro A hA; exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, (mem_filter.mp hA).2⟩⟩
      · intro A hA B hB heq; by_contra hne
        exact e.hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ heq
      · intro c hc; obtain ⟨A, hAc, hvA⟩ := mem_biUnion.mp (mem_filter.mp hc).2
        exact ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA⟩, (mem_filter.mp hAc).2⟩
    have hL3v : (e.L3.attach.filter fun A => v ∈ A.1).card = e.dbig v := by
      have h1 : (e.L3.attach.filter fun A => v ∈ A.1).card = (e.L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card := by
        refine card_bij (fun A _ => A.1) ?_ ?_ ?_
        · intro A hA; exact mem_filter.mpr ⟨(e.mem_L3.mp A.2).1, (e.mem_L3.mp A.2).2, (mem_filter.mp hA).2⟩
        · intro A₁ _ A₂ _ h; exact Subtype.ext h
        · intro b hb; have hf := mem_filter.mp hb
          exact ⟨⟨b, e.mem_L3.mpr ⟨hf.1, hf.2.1⟩⟩, mem_filter.mpr ⟨mem_attach _ _, hf.2.2⟩, rfl⟩
      rw [h1]
      have hpart : (e.L.filter fun b => 3 ≤ b.card ∧ v ∈ b) =
          (e.L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (e.L.filter fun b => b.card = 3 ∧ v ∈ b) := by
        ext b; simp only [mem_filter, mem_union]
        constructor
        · intro ⟨hbL, h3, hvb⟩; have h4 := e.hb4 b hbL; by_cases h : b.card = 4; exact Or.inl ⟨hbL, h, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
        · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨hbL, by omega, hvb⟩
      have hd : Disjoint (e.L.filter fun b => b.card = 4 ∧ v ∈ b) (e.L.filter fun b => b.card = 3 ∧ v ∈ b) :=
        disjoint_left.mpr fun b h1' h2' => by have := (mem_filter.mp h1').2.1; have := (mem_filter.mp h2').2.1; omega
      rw [hpart, card_union_of_disjoint hd]; rfl
    rw [hbij, hL3v]
  omega

private lemma count_S_ge9_le2 (e : H2Env) (hn3 : e.n3 = 7) :
    (Finset.univ.filter fun c : Fin 7 => 9 ≤ (e.S c).card).card ≤ 2 := by
  obtain ⟨hw_eq, ha_le2, hsum_a, hsum_b, hge1, _, _⟩ := e.c3_props
  let a := fun c : Fin 7 => (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 4).card
  let b := fun c : Fin 7 => (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 3).card
  let G := Finset.univ.filter fun c : Fin 7 => 9 ≤ (e.S c).card
  have h1 : ∀ c ∈ G, 2 ≤ a c + b c - 1 := fun c hc => by
    have h9 := (mem_filter.mp hc).2
    have hw := hw_eq c; have ha := ha_le2 c; dsimp only [a, b] at hw ha ⊢; omega
  have hsum_ex : ∑ c : Fin 7, (a c + b c - 1) = 5 := by
    have hstep : ∑ c : Fin 7, (a c + b c) = ∑ c : Fin 7, (a c + b c - 1) + 7 := by
      have : ∑ c : Fin 7, (a c + b c) = ∑ c : Fin 7, ((a c + b c - 1) + 1) :=
        sum_congr rfl fun c _ => by have := hge1 c; dsimp only [a, b] at this ⊢; omega
      rw [this, sum_add_distrib]; simp
    have htot : ∑ c : Fin 7, (a c + b c) = 12 := by
      rw [sum_add_distrib]; dsimp only [a, b]; rw [hsum_a, hsum_b, hn3]
    omega
  have hle : 2 * G.card ≤ ∑ c : Fin 7, (a c + b c - 1) := by
    calc 2 * G.card = ∑ _c ∈ G, 2 := by simp [mul_comm]
      _ ≤ ∑ c ∈ G, (a c + b c - 1) := sum_le_sum h1
      _ ≤ ∑ c : Fin 7, (a c + b c - 1) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  change G.card ≤ 2; omega

private lemma count_S_ge8_le3 (e : H2Env) (hn3 : e.n3 = 7) :
    (Finset.univ.filter fun c : Fin 7 => 8 ≤ (e.S c).card).card ≤ 3 := by
  obtain ⟨hw_eq, ha_le2, hsum_a, hsum_b, hge1, _, _⟩ := e.c3_props
  let a := fun c : Fin 7 => (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 4).card
  let b := fun c : Fin 7 => (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 3).card
  let G := Finset.univ.filter fun c : Fin 7 => 8 ≤ (e.S c).card
  let G3 := G.filter fun c => 3 ≤ a c + b c
  let G2 := G.filter fun c => a c + b c ≤ 2
  have hpart : G = G3 ∪ G2 := by
    ext c; simp only [G3, G2, mem_union, mem_filter]; constructor
    · intro h; by_cases h3 : 3 ≤ a c + b c; exact Or.inl ⟨h, h3⟩; exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd : Disjoint G3 G2 := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum_ex : ∑ c : Fin 7, (a c + b c - 1) = 5 := by
    have hstep : ∑ c : Fin 7, (a c + b c) = ∑ c : Fin 7, (a c + b c - 1) + 7 := by
      have : ∑ c : Fin 7, (a c + b c) = ∑ c : Fin 7, ((a c + b c - 1) + 1) :=
        sum_congr rfl fun c _ => by have := hge1 c; dsimp only [a, b] at this ⊢; omega
      rw [this, sum_add_distrib]; simp
    have htot : ∑ c : Fin 7, (a c + b c) = 12 := by
      rw [sum_add_distrib]; dsimp only [a, b]; rw [hsum_a, hsum_b, hn3]
    omega
  have h2G3_G2 : 2 * G3.card + G2.card ≤ 5 := by
    have h1 : 2 * G3.card ≤ ∑ c ∈ G3, (a c + b c - 1) := by
      calc 2 * G3.card = ∑ _c ∈ G3, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ G3, (a c + b c - 1) := sum_le_sum fun c hc => by have := (mem_filter.mp hc).2; omega
    have h2 : G2.card ≤ ∑ c ∈ G2, (a c + b c - 1) := by
      calc G2.card = ∑ _c ∈ G2, 1 := by simp
        _ ≤ ∑ c ∈ G2, (a c + b c - 1) := sum_le_sum fun c hc => by
            have h8 := (mem_filter.mp (mem_filter.mp hc).1).2
            have hw := hw_eq c; have ha := ha_le2 c; dsimp only [a, b] at hw ha ⊢; omega
    have h3 : ∑ c ∈ G3, (a c + b c - 1) + ∑ c ∈ G2, (a c + b c - 1) ≤ ∑ c : Fin 7, (a c + b c - 1) := by
      rw [← sum_union hd]; exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  have hG2_le2 : 2 * G2.card ≤ 5 := by
    have h1 : 2 * G2.card ≤ ∑ c ∈ G2, a c := by
      calc 2 * G2.card = ∑ _c ∈ G2, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ G2, a c := sum_le_sum fun c hc => by
            have h8 := (mem_filter.mp (mem_filter.mp hc).1).2
            have hle2 := (mem_filter.mp hc).2
            have hw := hw_eq c; dsimp only [a, b] at hw hle2 ⊢; omega
    have h2 : ∑ c ∈ G2, a c ≤ ∑ c : Fin 7, a c := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have ha5 : ∑ c : Fin 7, a c = 5 := hsum_a
    omega
  change G.card ≤ 3; rw [hpart, card_union_of_disjoint hd]; omega

private lemma sum_S_inter_Y_F (e : H2Env) (v : Fin 13) (hv : v ∈ e.P) :
    ∑ c ∈ e.F v, (e.S c ∩ e.Y).card + (e.Y.card - (e.E2.filter fun x => v ∈ x ∧ (x ∩ e.Y).Nonempty).card) ≤
    20 + 3 * e.n3 - ∑ u ∈ e.P, e.dbig u := by
  obtain ⟨_, _, _, _, _, _, hsumS⟩ := e.c3_props
  -- Step 1: ∑ c, |S c ∩ P| = ∑ u ∈ P, dbig u!
  have hSP : ∑ c : Fin 7, (e.S c ∩ e.P).card = ∑ u ∈ e.P, e.dbig u := by
    have h1 : ∑ c : Fin 7, (e.S c ∩ e.P).card = ∑ u ∈ e.P, (Finset.univ.filter fun c : Fin 7 => u ∈ e.S c).card := by
      have hstep : ∀ c : Fin 7, (e.S c ∩ e.P).card = ∑ u ∈ e.P, (if u ∈ e.S c then 1 else 0) := fun c => by
        rw [← sum_filter]; simp only [sum_const, smul_eq_mul, mul_one]
        congr 1; ext u; simp only [mem_filter, mem_inter]; tauto
      rw [sum_congr rfl fun c _ => hstep c, sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter]; simp
    rw [h1]
    refine sum_congr rfl fun u _ => ?_
    have hF := e.card_F u
    have hdisj : Disjoint (e.F u) (Finset.univ.filter fun c : Fin 7 => u ∈ e.S c) :=
      disjoint_left.mpr fun c h1' h2' => (mem_filter.mp h1').2 (mem_filter.mp h2').2
    have hun : e.F u ∪ (Finset.univ.filter fun c : Fin 7 => u ∈ e.S c) = Finset.univ := by
      ext c; simp only [F, mem_union, mem_filter, mem_univ, true_and]; tauto
    have h7 : (e.F u).card + (Finset.univ.filter fun c : Fin 7 => u ∈ e.S c).card = 7 := by
      rw [← card_union_of_disjoint hdisj, hun]; simp
    have hle7 : e.dbig u ≤ 7 := by have := (e.dbig_of_d2 u).2.2.2.2.2.2.2 (mem_filter.mp ‹u ∈ e.P›).2; omega
    omega
  -- Step 2: ∑ c, |S c ∩ Y| = (20 + 3*n3) - ∑ u ∈ P, dbig u!
  have hSY : ∑ c : Fin 7, (e.S c ∩ e.Y).card + ∑ u ∈ e.P, e.dbig u = 20 + 3 * e.n3 := by
    rw [← hSP, ← sum_add_distrib, ← hsumS]
    refine sum_congr rfl fun c _ => ?_
    have hd : Disjoint (e.S c ∩ e.Y) (e.S c ∩ e.P) := disjoint_left.mpr fun u h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    rw [← card_union_of_disjoint hd]
    congr 1; ext u; simp only [mem_union, mem_inter, Y, mem_sdiff, mem_univ, true_and]
    by_cases hu : u ∈ e.P <;> simp [hu]
  -- Step 3: For each y ∈ Y with {v, y} ∉ E2, there is some c ∉ F v with y ∈ S c!
  let Y_big := e.Y.filter fun y => ({v, y} : Finset (Fin 13)) ∉ e.E2
  have hYbig_card : Y_big.card = e.Y.card - (e.E2.filter fun x => v ∈ x ∧ (x ∩ e.Y).Nonempty).card := by
    let Y_2 := e.Y.filter fun y => ({v, y} : Finset (Fin 13)) ∈ e.E2
    have hY2_eq : Y_2.card = (e.E2.filter fun x => v ∈ x ∧ (x ∩ e.Y).Nonempty).card := by
      refine card_bij (fun y _ => ({v, y} : Finset (Fin 13))) ?_ ?_ ?_
      · intro y hy
        have hf := mem_filter.mp hy
        exact mem_filter.mpr ⟨hf.2, by simp, ⟨y, mem_inter.mpr ⟨by simp, hf.1⟩⟩⟩
      · intro y1 hy1 y2 hy2 heq
        have hne1 : v ≠ y1 := fun h => (mem_sdiff.mp (mem_filter.mp hy1).1).2 (h ▸ hv)
        have hm : y1 ∈ ({v, y2} : Finset (Fin 13)) := heq ▸ by simp
        rcases mem_insert.mp hm with h | h
        · exact absurd h.symm hne1
        · exact mem_singleton.mp h
      · intro x hx
        have hf := mem_filter.mp hx
        obtain ⟨y, hy⟩ := hf.2.2
        have hyx := (mem_inter.mp hy).1
        have hyY := (mem_inter.mp hy).2
        have hvy : v ≠ y := fun h => (mem_sdiff.mp hyY).2 (h ▸ hv)
        have hxeq := e.pair_eq_of_mem_E2 hf.1 hf.2.1 hyx hvy
        exact ⟨y, mem_filter.mpr ⟨hyY, hxeq ▸ hf.1⟩, hxeq.symm⟩
    have hd : Disjoint Y_big Y_2 := disjoint_left.mpr fun y h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hun : Y_big ∪ Y_2 = e.Y := by
      ext y; simp only [Y_big, Y_2, mem_union, mem_filter]; by_cases h : ({v, y} : Finset (Fin 13)) ∈ e.E2 <;> simp [h]
    have hcard : Y_big.card + Y_2.card = e.Y.card := by rw [← card_union_of_disjoint hd, hun]
    omega
  -- Every y ∈ Y_big belongs to S c for some c ∈ univ \ F v!
  have hYbig_sub : Y_big ⊆ (Finset.univ \ e.F v).biUnion fun c => e.S c ∩ e.Y := by
    intro y hy
    have hf := mem_filter.mp hy
    have hvy : v ≠ y := fun h => (mem_sdiff.mp hf.1).2 (h ▸ hv)
    have hnotE2 := hf.2
    have hex : ∃ b ∈ e.L3, v ∈ b ∧ y ∈ b := by
      by_contra hno; push Not at hno
      exact hnotE2 ((e.mem_E2_iff_pair hvy).mpr fun b hb ⟨h1, h2⟩ => hno b hb h1 h2)
    obtain ⟨b, hbL3, hvb, hyb⟩ := hex
    let A : ↑e.L3 := ⟨b, hbL3⟩
    refine mem_biUnion.mpr ⟨e.c3 A, mem_sdiff.mpr ⟨mem_univ _, fun hF => (mem_filter.mp hF).2 ?_⟩,
      mem_inter.mpr ⟨?_, hf.1⟩⟩
    · exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
    · exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hyb⟩
  have hYbig_le : Y_big.card ≤ ∑ c ∈ Finset.univ \ e.F v, (e.S c ∩ e.Y).card :=
    (card_le_card hYbig_sub).trans card_biUnion_le
  have hsplit : ∑ c : Fin 7, (e.S c ∩ e.Y).card =
      ∑ c ∈ e.F v, (e.S c ∩ e.Y).card + ∑ c ∈ Finset.univ \ e.F v, (e.S c ∩ e.Y).card := by
    have := sum_sdiff (subset_univ (e.F v)) (f := fun c => (e.S c ∩ e.Y).card)
    omega
  omega

private lemma card_eq_five {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 5) :
    ∃ a b c d f : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ f ∧
      c ≠ d ∧ c ≠ f ∧ d ≠ f ∧ s = {a, b, c, d, f} := by
  obtain ⟨a, s4, ha, rfl, hs4⟩ := card_eq_succ.mp hs
  obtain ⟨b, s3, hb, rfl, hs3⟩ := card_eq_succ.mp hs4
  obtain ⟨c, s2, hc, rfl, hs2⟩ := card_eq_succ.mp hs3
  obtain ⟨d, f, hdf, rfl⟩ := card_eq_two.mp hs2
  simp only [mem_insert, mem_singleton, not_or] at ha hb hc
  exact ⟨a, b, c, d, f, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2,
    hc.1, hc.2, hdf, rfl⟩

private lemma card_eq_four {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  obtain ⟨a, s3, ha, rfl, hs3⟩ := card_eq_succ.mp hs
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := card_eq_three.mp hs3
  simp only [mem_insert, mem_singleton, not_or] at ha
  exact ⟨a, b, c, d, ha.1, ha.2.1, ha.2.2, hbc, hbd, hcd, rfl⟩

private lemma exists_C5_of_miss_le2 (e : H2Env) (hP5 : e.P.card = 5) (he2P : 8 ≤ e.e2P.card) :
    ∃ a0 a1 a2 a3 a4 : Fin 13,
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 ∧
      e.P = {a0, a1, a2, a3, a4} ∧
      ({a0, a1} : Finset (Fin 13)) ∈ e.E2 ∧ ({a1, a2} : Finset (Fin 13)) ∈ e.E2 ∧
      ({a2, a3} : Finset (Fin 13)) ∈ e.E2 ∧ ({a3, a4} : Finset (Fin 13)) ∈ e.E2 ∧
      ({a4, a0} : Finset (Fin 13)) ∈ e.E2 := by
  let miss := e.P.powersetCard 2 \ e.e2P
  have hsub : e.e2P ⊆ e.P.powersetCard 2 := fun ed hed =>
    mem_powersetCard.mpr ⟨(mem_filter.mp hed).2, (mem_filter.mp (mem_filter.mp hed).1).2⟩
  have hmiss_card : miss.card ≤ 2 := by
    have := card_sdiff_of_subset hsub
    have h10 : (e.P.powersetCard 2).card = 10 := by rw [card_powersetCard, hP5]; decide
    dsimp only [miss]; omega
  have hmem_E2 : ∀ u v : Fin 13, u ∈ e.P → v ∈ e.P → u ≠ v →
      ({u, v} : Finset (Fin 13)) ∉ miss → ({u, v} : Finset (Fin 13)) ∈ e.E2 := by
    intro u v hu hv huv hnm
    have hp : ({u, v} : Finset (Fin 13)) ∈ e.P.powersetCard 2 :=
      mem_powersetCard.mpr ⟨fun w hw => by rcases mem_insert.mp hw with rfl | hw; exact hu; rw [mem_singleton.mp hw]; exact hv,
        card_pair huv⟩
    by_contra hne2
    exact hnm (mem_sdiff.mpr ⟨hp, fun h => hne2 (mem_filter.mp h).1⟩)
  -- Helper: given a 5-tuple spanning e.P with all 5 cycle edges outside miss, we win!
  have hwin : ∀ a0 a1 a2 a3 a4 : Fin 13,
      a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 →
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      e.P = {a0, a1, a2, a3, a4} →
      ({a0, a1} : Finset (Fin 13)) ∉ miss → ({a1, a2} : Finset (Fin 13)) ∉ miss →
      ({a2, a3} : Finset (Fin 13)) ∉ miss → ({a3, a4} : Finset (Fin 13)) ∉ miss →
      ({a4, a0} : Finset (Fin 13)) ∉ miss →
      ∃ b0 b1 b2 b3 b4 : Fin 13,
        b0 ≠ b1 ∧ b0 ≠ b2 ∧ b0 ≠ b3 ∧ b0 ≠ b4 ∧
        b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4 ∧
        e.P = {b0, b1, b2, b3, b4} ∧
        ({b0, b1} : Finset (Fin 13)) ∈ e.E2 ∧ ({b1, b2} : Finset (Fin 13)) ∈ e.E2 ∧
        ({b2, b3} : Finset (Fin 13)) ∈ e.E2 ∧ ({b3, b4} : Finset (Fin 13)) ∈ e.E2 ∧
        ({b4, b0} : Finset (Fin 13)) ∈ e.E2 := by
    intro a0 a1 a2 a3 a4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hEq m01 m12 m23 m34 m40
    have ha0 : a0 ∈ e.P := by rw [hEq]; simp
    have ha1 : a1 ∈ e.P := by rw [hEq]; simp
    have ha2 : a2 ∈ e.P := by rw [hEq]; simp
    have ha3 : a3 ∈ e.P := by rw [hEq]; simp
    have ha4 : a4 ∈ e.P := by rw [hEq]; simp
    exact ⟨a0, a1, a2, a3, a4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, hEq,
      hmem_E2 _ _ ha0 ha1 h01 m01, hmem_E2 _ _ ha1 ha2 h12 m12,
      hmem_E2 _ _ ha2 ha3 h23 m23, hmem_E2 _ _ ha3 ha4 h34 m34, hmem_E2 _ _ ha4 ha0 h04.symm m40⟩
  by_cases hm0 : miss.card = 0
  · obtain ⟨a0, a1, a2, a3, a4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, hEq⟩ := card_eq_five hP5
    have hem : miss = ∅ := card_eq_zero.mp hm0
    exact hwin a0 a1 a2 a3 a4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hEq
      (by simp [hem]) (by simp [hem]) (by simp [hem]) (by simp [hem]) (by simp [hem])
  · by_cases hm1 : miss.card = 1
    · obtain ⟨ed1, hed1eq⟩ := card_eq_one.mp hm1
      have hed1m : ed1 ∈ e.P.powersetCard 2 := (mem_sdiff.mp (hed1eq ▸ mem_singleton_self ed1)).1
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hed1m).2
      have haP : a ∈ e.P := (mem_powersetCard.mp hed1m).1 (by simp)
      have hbP : b ∈ e.P := (mem_powersetCard.mp hed1m).1 (by simp)
      have hrem3 : (e.P \ {a, b}).card = 3 := by
        have hsub2 : ({a, b} : Finset (Fin 13)) ⊆ e.P := fun w hw => by
          rcases mem_insert.mp hw with rfl | hw; exact haP; rw [mem_singleton.mp hw]; exact hbP
        rw [card_sdiff_of_subset hsub2, card_pair hab, hP5]
      obtain ⟨x, y, z, hxy, hxz, hyz, hremeq⟩ := card_eq_three.mp hrem3
      have hPeq : e.P = {a, x, b, y, z} := by
        ext w; constructor
        · intro hw
          by_cases hwa : w = a; · simp [hwa]
          by_cases hwb : w = b; · simp [hwb]
          have hwm : w ∈ ({x, y, z} : Finset (Fin 13)) := hremeq ▸ mem_sdiff.mpr ⟨hw, by simp [hwa, hwb]⟩
          simp only [mem_insert, mem_singleton] at hwm ⊢; tauto
        · intro hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with hw | hw | hw | hw | hw <;> rw [hw]
          · exact haP
          · exact (mem_sdiff.mp (hremeq.symm ▸ by simp : x ∈ e.P \ {a, b})).1
          · exact hbP
          · exact (mem_sdiff.mp (hremeq.symm ▸ by simp : y ∈ e.P \ {a, b})).1
          · exact (mem_sdiff.mp (hremeq.symm ▸ by simp : z ∈ e.P \ {a, b})).1
      have hne : ∀ u ∈ ({x, y, z} : Finset (Fin 13)), u ≠ a ∧ u ≠ b := fun u hu => by
        have := (mem_sdiff.mp (hremeq.symm ▸ hu)).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
      obtain ⟨hxa, hxb⟩ := hne x (by simp)
      obtain ⟨hya, hyb⟩ := hne y (by simp)
      obtain ⟨hza, hzb⟩ := hne z (by simp)
      refine hwin a x b y z hxa.symm hab hya.symm hza.symm hxb hxy hxz hyb.symm hzb.symm hyz hPeq ?_ ?_ ?_ ?_ ?_
      all_goals (rw [hed1eq, mem_singleton]; intro h)
      · have hm : b ∈ ({a, x} : Finset (Fin 13)) := h ▸ by simp
        simp [hab.symm, hxb.symm] at hm
      · have hm : a ∈ ({x, b} : Finset (Fin 13)) := h ▸ by simp
        simp [hxa.symm, hab] at hm
      · have hm : a ∈ ({b, y} : Finset (Fin 13)) := h ▸ by simp
        simp [hab, hya.symm] at hm
      · have hm : a ∈ ({y, z} : Finset (Fin 13)) := h ▸ by simp
        simp [hya.symm, hza.symm] at hm
      · have hm : b ∈ ({z, a} : Finset (Fin 13)) := h ▸ by simp
        simp [hzb.symm, hab.symm] at hm
    · have hm2 : miss.card = 2 := by omega
      obtain ⟨ed1, ed2, hed12, hmeq⟩ := card_eq_two.mp hm2
      have hed1m : ed1 ∈ e.P.powersetCard 2 := (mem_sdiff.mp (hmeq.symm ▸ by simp : ed1 ∈ miss)).1
      have hed2m : ed2 ∈ e.P.powersetCard 2 := (mem_sdiff.mp (hmeq.symm ▸ by simp : ed2 ∈ miss)).1
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hed1m).2
      obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hed2m).2
      have haP : a ∈ e.P := (mem_powersetCard.mp hed1m).1 (by simp)
      have hbP : b ∈ e.P := (mem_powersetCard.mp hed1m).1 (by simp)
      have hcP : c ∈ e.P := (mem_powersetCard.mp hed2m).1 (by simp)
      have hdP : d ∈ e.P := (mem_powersetCard.mp hed2m).1 (by simp)
      by_cases hdisj : Disjoint ({a, b} : Finset (Fin 13)) {c, d}
      · have hac : a ≠ c := fun h => (disjoint_left.mp hdisj (by simp : a ∈ ({a, b} : Finset (Fin 13)))) (by simp [h])
        have had : a ≠ d := fun h => (disjoint_left.mp hdisj (by simp : a ∈ ({a, b} : Finset (Fin 13)))) (by simp [h])
        have hbc : b ≠ c := fun h => (disjoint_left.mp hdisj (by simp : b ∈ ({a, b} : Finset (Fin 13)))) (by simp [h])
        have hbd : b ≠ d := fun h => (disjoint_left.mp hdisj (by simp : b ∈ ({a, b} : Finset (Fin 13)))) (by simp [h])
        have h4 : ({a, b, c, d} : Finset (Fin 13)).card = 4 := by
          rw [card_insert_of_notMem (by simp [hab, hac, had]),
            card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
        have hrem1 : (e.P \ {a, b, c, d}).card = 1 := by
          have hsub4 : ({a, b, c, d} : Finset (Fin 13)) ⊆ e.P := fun w hw => by
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl <;> assumption
          rw [card_sdiff_of_subset hsub4, h4, hP5]
        obtain ⟨x, hxeq⟩ := card_eq_one.mp hrem1
        have hxP : x ∈ e.P := (mem_sdiff.mp (hxeq.symm ▸ mem_singleton_self x)).1
        have hxnot := (mem_sdiff.mp (hxeq.symm ▸ mem_singleton_self x)).2
        simp only [mem_insert, mem_singleton, not_or] at hxnot
        obtain ⟨hxa, hxb, hxc, hxd⟩ := hxnot
        have hPeq : e.P = {a, c, b, d, x} := by
          ext w; constructor
          · intro hw
            by_cases h4m : w ∈ ({a, b, c, d} : Finset (Fin 13))
            · simp only [mem_insert, mem_singleton] at h4m ⊢; tauto
            · have hwx : w = x := mem_singleton.mp (hxeq ▸ mem_sdiff.mpr ⟨hw, h4m⟩)
              simp [hwx]
          · intro hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
        -- Cycle a - c - b - d - x - a avoids {a, b} and {c, d}!
        refine hwin a c b d x hac hab had (Ne.symm hxa) hbc.symm hcd (Ne.symm hxc) hbd (Ne.symm hxb) (Ne.symm hxd) hPeq ?_ ?_ ?_ ?_ ?_
        all_goals (rw [hmeq]; simp only [mem_insert, mem_singleton, not_or]; constructor <;> intro h)
        · have hm : b ∈ ({a, c} : Finset (Fin 13)) := h ▸ by simp
          simp [hab.symm, hbc] at hm
        · have hm : d ∈ ({a, c} : Finset (Fin 13)) := h ▸ by simp
          simp [had.symm, hcd.symm] at hm
        · have hm : a ∈ ({c, b} : Finset (Fin 13)) := h ▸ by simp
          simp [hac, hab] at hm
        · have hm : d ∈ ({c, b} : Finset (Fin 13)) := h ▸ by simp
          simp [hcd.symm, hbd.symm] at hm
        · have hm : a ∈ ({b, d} : Finset (Fin 13)) := h ▸ by simp
          simp [hab, had] at hm
        · have hm : c ∈ ({b, d} : Finset (Fin 13)) := h ▸ by simp
          simp [hbc.symm, hcd] at hm
        · have hm : a ∈ ({d, x} : Finset (Fin 13)) := h ▸ by simp
          simp [had, Ne.symm hxa] at hm
        · have hm : c ∈ ({d, x} : Finset (Fin 13)) := h ▸ by simp
          simp [hcd, Ne.symm hxc] at hm
        · have hm : b ∈ ({x, a} : Finset (Fin 13)) := h ▸ by simp
          simp [Ne.symm hxb, hab.symm] at hm
        · have hm : c ∈ ({x, a} : Finset (Fin 13)) := h ▸ by simp
          simp [Ne.symm hxc, hac.symm] at hm
      · -- {a, b} and {c, d} share a vertex! Extract (p, q, r) with {a,b} = {p,q}, {c,d} = {p,r}, p,q,r distinct.
        have hshare : ∃ p q r : Fin 13, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
            ({a, b} : Finset (Fin 13)) = {p, q} ∧ ({c, d} : Finset (Fin 13)) = {p, r} := by
          rw [Finset.not_disjoint_iff] at hdisj; obtain ⟨p, hp1, hp2⟩ := hdisj
          rcases mem_insert.mp hp1 with rfl | hp1 <;> rcases mem_insert.mp hp2 with h2 | hp2
          · refine ⟨p, b, d, hab, h2 ▸ hcd, fun h => hed12 (by rw [h2, h]), rfl, by rw [h2]⟩
          · have hpd : p = d := mem_singleton.mp hp2
            refine ⟨p, b, c, hab, hpd ▸ hcd.symm, fun h => hed12 (by rw [← hpd, h, pair_comm]), rfl, by rw [← hpd, pair_comm]⟩
          · have hpb : p = b := mem_singleton.mp hp1
            refine ⟨p, a, d, hpb ▸ hab.symm, h2 ▸ hcd, fun h => hed12 (by rw [← hpb, h2, h, pair_comm]), by rw [← hpb, pair_comm], by rw [h2]⟩
          · have hpb : p = b := mem_singleton.mp hp1
            have hpd : p = d := mem_singleton.mp hp2
            refine ⟨p, a, c, hpb ▸ hab.symm, hpd ▸ hcd.symm, fun h => hed12 (by rw [← hpb, ← hpd, h]), by rw [← hpb, pair_comm], by rw [← hpd, pair_comm]⟩
        obtain ⟨p, q, r, hpq, hpr, hqr, h1eq, h2eq⟩ := hshare
        have hpP : p ∈ e.P := (mem_powersetCard.mp hed1m).1 (h1eq ▸ by simp)
        have hqP : q ∈ e.P := (mem_powersetCard.mp hed1m).1 (h1eq ▸ by simp)
        have hrP : r ∈ e.P := (mem_powersetCard.mp hed2m).1 (h2eq ▸ by simp)
        have h3 : ({p, q, r} : Finset (Fin 13)).card = 3 := by
          rw [card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr]
        have hrem2 : (e.P \ {p, q, r}).card = 2 := by
          have hsub3 : ({p, q, r} : Finset (Fin 13)) ⊆ e.P := fun w hw => by
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          rw [card_sdiff_of_subset hsub3, h3, hP5]
        obtain ⟨x, y, hxy, hxyeq⟩ := card_eq_two.mp hrem2
        have hxP : x ∈ e.P := (mem_sdiff.mp (hxyeq.symm ▸ by simp : x ∈ e.P \ {p, q, r})).1
        have hyP : y ∈ e.P := (mem_sdiff.mp (hxyeq.symm ▸ by simp : y ∈ e.P \ {p, q, r})).1
        have hxnot := (mem_sdiff.mp (hxyeq.symm ▸ by simp : x ∈ e.P \ {p, q, r})).2
        have hynot := (mem_sdiff.mp (hxyeq.symm ▸ by simp : y ∈ e.P \ {p, q, r})).2
        simp only [mem_insert, mem_singleton, not_or] at hxnot hynot
        obtain ⟨hxp, hxq, hxr⟩ := hxnot
        obtain ⟨hyp, hyq, hyr⟩ := hynot
        have hPeq : e.P = {p, x, q, r, y} := by
          ext w; constructor
          · intro hw
            by_cases h3m : w ∈ ({p, q, r} : Finset (Fin 13))
            · simp only [mem_insert, mem_singleton] at h3m ⊢; tauto
            · have hwm : w ∈ ({x, y} : Finset (Fin 13)) := hxyeq ▸ mem_sdiff.mpr ⟨hw, h3m⟩
              simp only [mem_insert, mem_singleton] at hwm ⊢; tauto
          · intro hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
        -- Cycle p - x - q - r - y - p avoids {p, q} and {p, r}!
        refine hwin p x q r y (Ne.symm hxp) hpq hpr (Ne.symm hyp) hxq hxr hxy hqr (Ne.symm hyq) (Ne.symm hyr) hPeq ?_ ?_ ?_ ?_ ?_
        all_goals (rw [hmeq, h1eq, h2eq]; simp only [mem_insert, mem_singleton, not_or]; constructor <;> intro h)
        · have hm : q ∈ ({p, x} : Finset (Fin 13)) := h ▸ by simp
          simp [hpq.symm, Ne.symm hxq] at hm
        · have hm : r ∈ ({p, x} : Finset (Fin 13)) := h ▸ by simp
          simp [hpr.symm, Ne.symm hxr] at hm
        · have hm : p ∈ ({x, q} : Finset (Fin 13)) := h ▸ by simp
          simp [Ne.symm hxp, hpq] at hm
        · have hm : p ∈ ({x, q} : Finset (Fin 13)) := h ▸ by simp
          simp [Ne.symm hxp, hpq] at hm
        · have hm : p ∈ ({q, r} : Finset (Fin 13)) := h ▸ by simp
          simp [hpq, hpr] at hm
        · have hm : p ∈ ({q, r} : Finset (Fin 13)) := h ▸ by simp
          simp [hpq, hpr] at hm
        · have hm : p ∈ ({r, y} : Finset (Fin 13)) := h ▸ by simp
          simp [hpr, Ne.symm hyp] at hm
        · have hm : p ∈ ({r, y} : Finset (Fin 13)) := h ▸ by simp
          simp [hpr, Ne.symm hyp] at hm
        · have hm : q ∈ ({y, p} : Finset (Fin 13)) := h ▸ by simp
          simp [Ne.symm hyq, hpq.symm] at hm
        · have hm : r ∈ ({y, p} : Finset (Fin 13)) := h ▸ by simp
          simp [Ne.symm hyr, hpr.symm] at hm

private lemma disjoint_pair_of_ne {a b c d : Fin 13}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint ({a, b} : Finset (Fin 13)) {c, d} := by
  refine disjoint_left.mpr fun w hw1 hw2 => ?_
  simp only [mem_insert, mem_singleton] at hw1 hw2
  rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;> contradiction

private lemma disjoint_S_pair (e : H2Env) {u v : Fin 13} {c : Fin 7}
    (hc : c ∈ e.F u ∩ e.F v) : Disjoint (e.S c) {u, v} := by
  refine disjoint_right.mpr fun w hw => ?_
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact (mem_filter.mp (mem_inter.mp hc).1).2
  · exact (mem_filter.mp (mem_inter.mp hc).2).2

set_option maxHeartbeats 800000 in
private lemma solve_P5 (e : H2Env) (hP5 : e.P.card = 5) : False := by
  have hpc := e.pair_count_identity
  have he2P := e.e2P_le_choose2
  have hn3 := e.n3_eq.2
  rw [hP5] at hpc he2P
  have hn3_7 : e.n3 = 7 := by omega
  rw [hn3_7] at hpc
  -- Now: ∑ v ∈ e.P, (e.d2 v - 7) + e.e2Y.card + (10 - e.e2P.card) = 2!
  have he2P_le10 : e.e2P.card ≤ 10 := by omega
  have he2P_ge8 : 8 ≤ e.e2P.card := by omega
  have he2Y_le2 : e.e2Y.card ≤ 2 := by omega
  have hsum_le2 : ∑ v ∈ e.P, (e.d2 v - 7) ≤ 2 := by omega
  have hF5 : ∀ v ∈ e.P, 5 ≤ (e.F v).card := fun v hv => by
    have hF := e.card_F v
    have hdb := (e.dbig_of_d2 v).2.2.2.2.2.2.2 (mem_filter.mp hv).2
    omega
  by_cases hC5_case : (∀ v ∈ e.P, e.d2 v = 7) ∨ (e.e2Y.card = 0 ∧ ∑ v ∈ e.P, (e.d2 v - 7) = 1)
  · obtain ⟨a0, a1, a2, a3, a4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, hPeq,
      he01, he12, he23, he34, he40⟩ := e.exists_C5_of_miss_le2 hP5 he2P_ge8
    have ha0 : a0 ∈ e.P := by rw [hPeq]; simp
    have ha1 : a1 ∈ e.P := by rw [hPeq]; simp
    have ha2 : a2 ∈ e.P := by rw [hPeq]; simp
    have ha3 : a3 ∈ e.P := by rw [hPeq]; simp
    have ha4 : a4 ∈ e.P := by rw [hPeq]; simp
    obtain ⟨c01, c12, c23, c34, c40, hc01, hc12, hc23, hc34, hc40,
      hne01, hne12, hne23, hne34, hne40⟩ :=
      color_C5_fin7 (e.F a0) (e.F a1) (e.F a2) (e.F a3) (e.F a4)
        (hF5 a0 ha0) (hF5 a1 ha1) (hF5 a2 ha2) (hF5 a3 ha3) (hF5 a4 ha4)
    let ed01 : Finset (Fin 13) := {a0, a1}
    let ed12 : Finset (Fin 13) := {a1, a2}
    let ed23 : Finset (Fin 13) := {a2, a3}
    let ed34 : Finset (Fin 13) := {a3, a4}
    let ed40 : Finset (Fin 13) := {a4, a0}
    let E_used : Finset (Finset (Fin 13)) := {ed01, ed12, ed23, ed34, ed40}
    let col : Finset (Fin 13) → Fin 7 := fun x =>
      if x = ed01 then c01 else if x = ed12 then c12 else if x = ed23 then c23 else if x = ed34 then c34 else c40
    have hEsub : E_used ⊆ e.E2 := fun x hx => by
      simp only [E_used, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hne_01_12 : ed01 ≠ ed12 := fun h => by have hm : a0 ∈ ed12 := (h ▸ by simp [ed01]); simp [ed12, h01, h02] at hm
    have hne_01_23 : ed01 ≠ ed23 := fun h => by have hm : a0 ∈ ed23 := (h ▸ by simp [ed01]); simp [ed23, h02, h03] at hm
    have hne_01_34 : ed01 ≠ ed34 := fun h => by have hm : a0 ∈ ed34 := (h ▸ by simp [ed01]); simp [ed34, h03, h04] at hm
    have hne_01_40 : ed01 ≠ ed40 := fun h => by have hm : a1 ∈ ed40 := (h ▸ by simp [ed01]); simp [ed40, h14, h01.symm] at hm
    have hne_12_23 : ed12 ≠ ed23 := fun h => by have hm : a1 ∈ ed23 := (h ▸ by simp [ed12]); simp [ed23, h12, h13] at hm
    have hne_12_34 : ed12 ≠ ed34 := fun h => by have hm : a1 ∈ ed34 := (h ▸ by simp [ed12]); simp [ed34, h13, h14] at hm
    have hne_12_40 : ed12 ≠ ed40 := fun h => by have hm : a1 ∈ ed40 := (h ▸ by simp [ed12]); simp [ed40, h14, h01.symm] at hm
    have hne_23_34 : ed23 ≠ ed34 := fun h => by have hm : a2 ∈ ed34 := (h ▸ by simp [ed23]); simp [ed34, h23, h24] at hm
    have hne_23_40 : ed23 ≠ ed40 := fun h => by have hm : a2 ∈ ed40 := (h ▸ by simp [ed23]); simp [ed40, h24, h02.symm] at hm
    have hne_34_40 : ed34 ≠ ed40 := fun h => by have hm : a3 ∈ ed40 := (h ▸ by simp [ed34]); simp [ed40, h34, h03.symm] at hm
    have hcol_01 : col ed01 = c01 := by simp [col]
    have hcol_12 : col ed12 = c12 := by simp [col, hne_01_12.symm]
    have hcol_23 : col ed23 = c23 := by simp [col, hne_01_23.symm, hne_12_23.symm]
    have hcol_34 : col ed34 = c34 := by simp [col, hne_01_34.symm, hne_12_34.symm, hne_23_34.symm]
    have hcol_40 : col ed40 = c40 := by simp [col, hne_01_40.symm, hne_12_40.symm, hne_23_40.symm, hne_34_40.symm]
    have hdisj : ∀ x ∈ E_used, ∀ y ∈ E_used, x ≠ y → col x = col y → Disjoint x y := by
      intro x hx y hy hxy hcol
      simp only [E_used, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      all_goals (try exact absurd rfl hxy)
      all_goals (simp only [hcol_01, hcol_12, hcol_23, hcol_34, hcol_40] at hcol)
      all_goals (first
        | exact absurd hcol hne01 | exact absurd hcol hne01.symm
        | exact absurd hcol hne12 | exact absurd hcol hne12.symm
        | exact absurd hcol hne23 | exact absurd hcol hne23.symm
        | exact absurd hcol hne34 | exact absurd hcol hne34.symm
        | exact absurd hcol hne40 | exact absurd hcol hne40.symm
        | exact disjoint_pair_of_ne h02 h03 h12 h13
        | exact disjoint_pair_of_ne h03 h04 h13 h14
        | exact disjoint_pair_of_ne h02.symm h12.symm h03.symm h13.symm
        | exact disjoint_pair_of_ne h13 h14 h23 h24
        | exact disjoint_pair_of_ne h14 h01.symm h24 h02.symm
        | exact disjoint_pair_of_ne h03.symm h13.symm h04.symm h14.symm
        | exact disjoint_pair_of_ne h13.symm h23.symm h14.symm h24.symm
        | exact disjoint_pair_of_ne h24 h02.symm h34 h03.symm
        | exact disjoint_pair_of_ne h14.symm h24.symm h01 h02
        | exact disjoint_pair_of_ne h24.symm h34.symm h02 h03)
    have hcol_ok : ∀ x ∈ E_used, Disjoint (e.S (col x)) x := by
      intro x hx
      simp only [E_used, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [hcol_01]; exact e.disjoint_S_pair hc01
      · rw [hcol_12]; exact e.disjoint_S_pair hc12
      · rw [hcol_23]; exact e.disjoint_S_pair hc23
      · rw [hcol_34]; exact e.disjoint_S_pair hc34
      · rw [hcol_40]; exact e.disjoint_S_pair hc40
    have hdegP : ∀ v ∈ e.P, 2 ≤ (E_used.filter fun x => v ∈ x).card := by
      intro v hv; rw [hPeq] at hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with hv | hv | hv | hv | hv <;> rw [hv]
      · have hsub2 : ({ed01, ed40} : Finset (Finset (Fin 13))) ⊆ E_used.filter fun x => a0 ∈ x := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            exact mem_filter.mpr ⟨by simp [E_used], by simp [ed01, ed40]⟩
        exact (card_pair hne_01_40).symm.le.trans (card_le_card hsub2)
      · have hsub2 : ({ed01, ed12} : Finset (Finset (Fin 13))) ⊆ E_used.filter fun x => a1 ∈ x := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            exact mem_filter.mpr ⟨by simp [E_used], by simp [ed01, ed12]⟩
        exact (card_pair hne_01_12).symm.le.trans (card_le_card hsub2)
      · have hsub2 : ({ed12, ed23} : Finset (Finset (Fin 13))) ⊆ E_used.filter fun x => a2 ∈ x := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            exact mem_filter.mpr ⟨by simp [E_used], by simp [ed12, ed23]⟩
        exact (card_pair hne_12_23).symm.le.trans (card_le_card hsub2)
      · have hsub2 : ({ed23, ed34} : Finset (Finset (Fin 13))) ⊆ E_used.filter fun x => a3 ∈ x := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            exact mem_filter.mpr ⟨by simp [E_used], by simp [ed23, ed34]⟩
        exact (card_pair hne_23_34).symm.le.trans (card_le_card hsub2)
      · have hsub2 : ({ed34, ed40} : Finset (Finset (Fin 13))) ⊆ E_used.filter fun x => a4 ∈ x := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            exact mem_filter.mpr ⟨by simp [E_used], by simp [ed34, ed40]⟩
        exact (card_pair hne_34_40).symm.le.trans (card_le_card hsub2)
    have hdeg6 : ∀ v : Fin 13, e.d2 v - (E_used.filter fun x => v ∈ x).card ≤ 6 := by
      intro v
      by_cases hv : v ∈ e.P
      · have h2 := hdegP v hv
        rcases hC5_case with h7 | ⟨_, hs1⟩
        · have := h7 v hv; omega
        · have hle := single_le_sum (f := fun u => e.d2 u - 7) (fun _ _ => Nat.zero_le _) hv
          omega
      · have hlt : e.d2 v ≤ 6 := by
          have : ¬ 7 ≤ e.d2 v := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩); omega
        omega
    refine e.kill_hMcore E_used col hEsub hdisj hcol_ok hdeg6 ?_
    set T := Finset.univ.filter fun v : Fin 13 => e.d2 v - (E_used.filter fun x => v ∈ x).card = 6
    rcases hC5_case with h7 | ⟨hY0, hs1⟩
    · refine acyclic_of_card_edges_le_two (fun ed hed => (mem_filter.mp (mem_sdiff.mp hed).1).2) ?_
      have hTsubY : T ⊆ e.Y := fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hvP => by
        have h6 := (mem_filter.mp hv).2; have h2 := hdegP v hvP; have := h7 v hvP; omega⟩
      have hsubY : ((e.E2 \ E_used).filter fun ed => ed ⊆ T) ⊆ e.e2Y := fun ed hed =>
        mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hed).1).1, (mem_filter.mp hed).2.trans hTsubY⟩
      exact (card_le_card hsubY).trans he2Y_le2
    · refine acyclic_of_indep_plus_one (I := e.Y) (fun ed hed => (mem_filter.mp (mem_sdiff.mp hed).1).2) ?_ ?_
      · intro ed hed hsubY
        have hmem : ed ∈ e.e2Y := mem_filter.mpr ⟨(mem_sdiff.mp hed).1, hsubY⟩
        have := card_pos.mpr ⟨ed, hmem⟩; omega
      · -- T \ Y ⊆ {v ∈ e.P | e.d2 v ≥ 8}, which has card ≤ ∑ v ∈ e.P, (e.d2 v - 7) = 1!
        have hsub8 : T \ e.Y ⊆ e.P.filter fun v => 8 ≤ e.d2 v := fun v hv => by
          have hvP : v ∈ e.P := by
            by_contra hnp; exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨mem_univ _, hnp⟩)
          have h6 := (mem_filter.mp (mem_sdiff.mp hv).1).2
          have h2 := hdegP v hvP
          exact mem_filter.mpr ⟨hvP, by omega⟩
        have hle1 : (e.P.filter fun v => 8 ≤ e.d2 v).card ≤ ∑ v ∈ e.P, (e.d2 v - 7) := by
          calc (e.P.filter fun v => 8 ≤ e.d2 v).card = ∑ _v ∈ e.P.filter (fun v => 8 ≤ e.d2 v), 1 := by simp
            _ ≤ ∑ v ∈ e.P.filter (fun v => 8 ≤ e.d2 v), (e.d2 v - 7) := sum_le_sum fun v hv => by
                have := (mem_filter.mp hv).2; omega
            _ ≤ ∑ v ∈ e.P, (e.d2 v - 7) := sum_le_sum_of_subset (filter_subset _ _)
        exact ((card_le_card hsub8).trans hle1).trans (by omega)
  · -- Case 2: b_in = 0 (e2P = K_5!), and either (sum = 1, p_Y = 1) or (sum = 2, p_Y = 0)!
    push Not at hC5_case
    have hs_pos : 1 ≤ ∑ v ∈ e.P, (e.d2 v - 7) := by
      obtain ⟨v, hvP, hne7⟩ := hC5_case.1
      have hge7 := (mem_filter.mp hvP).2
      have h1 : 1 ≤ e.d2 v - 7 := by omega
      exact h1.trans (single_le_sum (f := fun u => e.d2 u - 7) (fun _ _ => Nat.zero_le _) hvP)
    have he2P_10 : e.e2P.card = 10 := by
      by_cases hs1 : ∑ v ∈ e.P, (e.d2 v - 7) = 1
      · have hYpos : 1 ≤ e.e2Y.card := by have := hC5_case.2; omega
        omega
      · omega
    have hpow : e.e2P = e.P.powersetCard 2 := eq_of_subset_of_card_le
      (fun ed hed => mem_powersetCard.mpr ⟨(mem_filter.mp hed).2, (mem_filter.mp (mem_filter.mp hed).1).2⟩)
      (by rw [card_powersetCard, hP5, he2P_10]; decide)
    have hallE2 : ∀ u ∈ e.P, ∀ v ∈ e.P, u ≠ v → ({u, v} : Finset (Fin 13)) ∈ e.E2 := fun u hu v hv huv => by
      have hm : ({u, v} : Finset (Fin 13)) ∈ e.e2P := by
        rw [hpow]; exact mem_powersetCard.mpr ⟨fun w hw => by
          rcases mem_insert.mp hw with rfl | hw; exact hu; rw [mem_singleton.mp hw]; exact hv, card_pair huv⟩
      exact (mem_filter.mp hm).1
    -- Pick a0 ∈ e.P with maximum d2 (specifically d2 a0 ≥ 8)!
    obtain ⟨a0, ha0P, ha0_8⟩ : ∃ v ∈ e.P, 8 ≤ e.d2 v := by
      obtain ⟨v, hvP, hne7⟩ := hC5_case.1
      have hge7 := (mem_filter.mp hvP).2
      exact ⟨v, hvP, by omega⟩
    have hrem4 : (e.P.erase a0).card = 4 := by have := card_erase_add_one ha0P; omega
    obtain ⟨a1, b0, b1, b2, h1b0, h1b1, h1b2, hb01, hb02, hb12, hremeq⟩ := card_eq_four hrem4
    -- Make sure a1 has d2 a1 = 7 (if all 4 in erase a0 have sum ≤ 1, at least 3 have d2 = 7; pick a1 with d2 a1 = 7!)
    have hex7 : ∃ x ∈ e.P.erase a0, e.d2 x = 7 := by
      by_contra hall; push Not at hall
      have h4le : 4 ≤ ∑ v ∈ e.P.erase a0, (e.d2 v - 7) := by
        calc 4 = (e.P.erase a0).card := hrem4.symm
          _ = ∑ _v ∈ e.P.erase a0, 1 := by simp
          _ ≤ ∑ v ∈ e.P.erase a0, (e.d2 v - 7) := sum_le_sum fun v hv => by
              have hge := (mem_filter.mp (mem_erase.mp hv).2).2; have hne := hall v hv; omega
      have hle := sum_le_sum_of_subset (erase_subset a0 e.P) (f := fun v => e.d2 v - 7)
      omega
    obtain ⟨w1, hw1m, hw1_7⟩ := hex7
    have hrem3 : ((e.P.erase a0).erase w1).card = 3 := by have := card_erase_add_one hw1m; omega
    obtain ⟨u0, u1, u2, hu01, hu02, hu12, hrem3eq⟩ := card_eq_three.mp hrem3
    have hw1P : w1 ∈ e.P := (mem_erase.mp hw1m).2
    have h0w1 : a0 ≠ w1 := Ne.symm (mem_erase.mp hw1m).1
    have hu_mem : ∀ u ∈ ({u0, u1, u2} : Finset (Fin 13)), u ∈ e.P ∧ u ≠ a0 ∧ u ≠ w1 := fun u hu => by
      have hm := hrem3eq.symm ▸ hu
      exact ⟨(mem_erase.mp (mem_erase.mp hm).2).2, (mem_erase.mp (mem_erase.mp hm).2).1, (mem_erase.mp hm).1⟩
    obtain ⟨hu0P, hu0a, hu0w⟩ := hu_mem u0 (by simp)
    obtain ⟨hu1P, hu1a, hu1w⟩ := hu_mem u1 (by simp)
    obtain ⟨hu2P, hu2a, hu2w⟩ := hu_mem u2 (by simp)
    have hPeq : e.P = {a0, w1, u0, u1, u2} := by
      ext v; constructor
      · intro hv
        by_cases h1 : v = a0; · simp [h1]
        by_cases h2 : v = w1; · simp [h2]
        have hm : v ∈ ({u0, u1, u2} : Finset (Fin 13)) :=
          hrem3eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hv⟩⟩
        simp only [mem_insert, mem_singleton] at hm ⊢; tauto
      · intro hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
    -- Color K_{2,3} with parts {a0, w1} and {u0, u1, u2}!
    obtain ⟨c0, c1, c2, d0, d1, d2', hc0, hc1, hc2, hd0, hd1, hd2',
      hc01, hc02, hc12, hd01, hd02, hd12, hcd0, hcd1, hcd2⟩ :=
      color_K23_fin7 (e.F a0) (e.F w1) (e.F u0) (e.F u1) (e.F u2)
        (hF5 a0 ha0P) (hF5 w1 hw1P) (hF5 u0 hu0P) (hF5 u1 hu1P) (hF5 u2 hu2P)
    let ea0 : Finset (Fin 13) := {a0, u0}
    let ea1 : Finset (Fin 13) := {a0, u1}
    let ea2 : Finset (Fin 13) := {a0, u2}
    let ew0 : Finset (Fin 13) := {w1, u0}
    let ew1 : Finset (Fin 13) := {w1, u1}
    let ew2 : Finset (Fin 13) := {w1, u2}
    let E_used : Finset (Finset (Fin 13)) := {ea0, ea1, ea2, ew0, ew1, ew2}
    let col : Finset (Fin 13) → Fin 7 := fun x =>
      if x = ea0 then c0 else if x = ea1 then c1 else if x = ea2 then c2 else
      if x = ew0 then d0 else if x = ew1 then d1 else d2'
    have hEsub : E_used ⊆ e.E2 := fun x hx => by
      simp only [E_used, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hallE2 a0 ha0P u0 hu0P hu0a.symm
      · exact hallE2 a0 ha0P u1 hu1P hu1a.symm
      · exact hallE2 a0 ha0P u2 hu2P hu2a.symm
      · exact hallE2 w1 hw1P u0 hu0P hu0w.symm
      · exact hallE2 w1 hw1P u1 hu1P hu1w.symm
      · exact hallE2 w1 hw1P u2 hu2P hu2w.symm
    have hne_ea0_ea1 : ea0 ≠ ea1 := fun h => by have hm : u0 ∈ ea1 := (h ▸ by simp [ea0]); simp [ea1, hu0a, hu01] at hm
    have hne_ea0_ea2 : ea0 ≠ ea2 := fun h => by have hm : u0 ∈ ea2 := (h ▸ by simp [ea0]); simp [ea2, hu0a, hu02] at hm
    have hne_ea0_ew0 : ea0 ≠ ew0 := fun h => by have hm : a0 ∈ ew0 := (h ▸ by simp [ea0]); simp [ew0, h0w1, hu0a.symm] at hm
    have hne_ea0_ew1 : ea0 ≠ ew1 := fun h => by have hm : a0 ∈ ew1 := (h ▸ by simp [ea0]); simp [ew1, h0w1, hu1a.symm] at hm
    have hne_ea0_ew2 : ea0 ≠ ew2 := fun h => by have hm : a0 ∈ ew2 := (h ▸ by simp [ea0]); simp [ew2, h0w1, hu2a.symm] at hm
    have hne_ea1_ea2 : ea1 ≠ ea2 := fun h => by have hm : u1 ∈ ea2 := (h ▸ by simp [ea1]); simp [ea2, hu1a, hu12] at hm
    have hne_ea1_ew0 : ea1 ≠ ew0 := fun h => by have hm : a0 ∈ ew0 := (h ▸ by simp [ea1]); simp [ew0, h0w1, hu0a.symm] at hm
    have hne_ea1_ew1 : ea1 ≠ ew1 := fun h => by have hm : a0 ∈ ew1 := (h ▸ by simp [ea1]); simp [ew1, h0w1, hu1a.symm] at hm
    have hne_ea1_ew2 : ea1 ≠ ew2 := fun h => by have hm : a0 ∈ ew2 := (h ▸ by simp [ea1]); simp [ew2, h0w1, hu2a.symm] at hm
    have hne_ea2_ew0 : ea2 ≠ ew0 := fun h => by have hm : a0 ∈ ew0 := (h ▸ by simp [ea2]); simp [ew0, h0w1, hu0a.symm] at hm
    have hne_ea2_ew1 : ea2 ≠ ew1 := fun h => by have hm : a0 ∈ ew1 := (h ▸ by simp [ea2]); simp [ew1, h0w1, hu1a.symm] at hm
    have hne_ea2_ew2 : ea2 ≠ ew2 := fun h => by have hm : a0 ∈ ew2 := (h ▸ by simp [ea2]); simp [ew2, h0w1, hu2a.symm] at hm
    have hne_ew0_ew1 : ew0 ≠ ew1 := fun h => by have hm : u0 ∈ ew1 := (h ▸ by simp [ew0]); simp [ew1, hu0w, hu01] at hm
    have hne_ew0_ew2 : ew0 ≠ ew2 := fun h => by have hm : u0 ∈ ew2 := (h ▸ by simp [ew0]); simp [ew2, hu0w, hu02] at hm
    have hne_ew1_ew2 : ew1 ≠ ew2 := fun h => by have hm : u1 ∈ ew2 := (h ▸ by simp [ew1]); simp [ew2, hu1w, hu12] at hm
    have hcol_ea0 : col ea0 = c0 := by simp [col]
    have hcol_ea1 : col ea1 = c1 := by simp [col, hne_ea0_ea1.symm]
    have hcol_ea2 : col ea2 = c2 := by simp [col, hne_ea0_ea2.symm, hne_ea1_ea2.symm]
    have hcol_ew0 : col ew0 = d0 := by simp [col, hne_ea0_ew0.symm, hne_ea1_ew0.symm, hne_ea2_ew0.symm]
    have hcol_ew1 : col ew1 = d1 := by simp [col, hne_ea0_ew1.symm, hne_ea1_ew1.symm, hne_ea2_ew1.symm, hne_ew0_ew1.symm]
    have hcol_ew2 : col ew2 = d2' := by simp [col, hne_ea0_ew2.symm, hne_ea1_ew2.symm, hne_ea2_ew2.symm, hne_ew0_ew2.symm, hne_ew1_ew2.symm]
    have hdisj : ∀ x ∈ E_used, ∀ y ∈ E_used, x ≠ y → col x = col y → Disjoint x y := by
      intro x hx y hy hxy hcol
      simp only [E_used, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (try exact absurd rfl hxy)
      all_goals (simp only [hcol_ea0, hcol_ea1, hcol_ea2, hcol_ew0, hcol_ew1, hcol_ew2] at hcol)
      all_goals (first
        | exact absurd hcol hc01 | exact absurd hcol hc01.symm
        | exact absurd hcol hc02 | exact absurd hcol hc02.symm
        | exact absurd hcol hc12 | exact absurd hcol hc12.symm
        | exact absurd hcol hd01 | exact absurd hcol hd01.symm
        | exact absurd hcol hd02 | exact absurd hcol hd02.symm
        | exact absurd hcol hd12 | exact absurd hcol hd12.symm
        | exact absurd hcol hcd0 | exact absurd hcol hcd0.symm
        | exact absurd hcol hcd1 | exact absurd hcol hcd1.symm
        | exact absurd hcol hcd2 | exact absurd hcol hcd2.symm
        | exact disjoint_pair_of_ne h0w1 hu1a.symm hu0w hu01
        | exact disjoint_pair_of_ne h0w1 hu2a.symm hu0w hu02
        | exact disjoint_pair_of_ne h0w1 hu0a.symm hu1w hu01.symm
        | exact disjoint_pair_of_ne h0w1 hu2a.symm hu1w hu12
        | exact disjoint_pair_of_ne h0w1 hu0a.symm hu2w hu02.symm
        | exact disjoint_pair_of_ne h0w1 hu1a.symm hu2w hu12.symm
        | exact disjoint_pair_of_ne h0w1.symm hu0w.symm hu1a hu01.symm
        | exact disjoint_pair_of_ne h0w1.symm hu0w.symm hu2a hu02.symm
        | exact disjoint_pair_of_ne h0w1.symm hu1w.symm hu0a hu01
        | exact disjoint_pair_of_ne h0w1.symm hu1w.symm hu2a hu12.symm
        | exact disjoint_pair_of_ne h0w1.symm hu2w.symm hu0a hu02
        | exact disjoint_pair_of_ne h0w1.symm hu2w.symm hu1a hu12)
    have hcol_ok : ∀ x ∈ E_used, Disjoint (e.S (col x)) x := by
      intro x hx
      simp only [E_used, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hcol_ea0]; exact e.disjoint_S_pair hc0
      · rw [hcol_ea1]; exact e.disjoint_S_pair hc1
      · rw [hcol_ea2]; exact e.disjoint_S_pair hc2
      · rw [hcol_ew0]; exact e.disjoint_S_pair hd0
      · rw [hcol_ew1]; exact e.disjoint_S_pair hd1
      · rw [hcol_ew2]; exact e.disjoint_S_pair hd2'
    have hdeg_a0 : 3 ≤ (E_used.filter fun x => a0 ∈ x).card := by
      have hsub3 : ({ea0, ea1, ea2} : Finset (Finset (Fin 13))) ⊆ E_used.filter fun x => a0 ∈ x := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;>
          exact mem_filter.mpr ⟨by simp [E_used], by simp [ea0, ea1, ea2]⟩
      have h3 : ({ea0, ea1, ea2} : Finset (Finset (Fin 13))).card = 3 := by
        rw [card_insert_of_notMem (by simp [hne_ea0_ea1, hne_ea0_ea2]), card_pair hne_ea1_ea2]
      exact h3.symm.le.trans (card_le_card hsub3)
    have hdeg_rest : ∀ v ∈ e.P, 2 ≤ (E_used.filter fun x => v ∈ x).card := by
      intro v hv; rw [hPeq] at hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with hv | hv | hv | hv | hv <;> rw [hv]
      · omega
      · have hsub2 : ({ew0, ew1} : Finset (Finset (Fin 13))) ⊆ E_used.filter fun x => w1 ∈ x := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            exact mem_filter.mpr ⟨by simp [E_used], by simp [ew0, ew1]⟩
        exact (card_pair hne_ew0_ew1).symm.le.trans (card_le_card hsub2)
      · have hsub2 : ({ea0, ew0} : Finset (Finset (Fin 13))) ⊆ E_used.filter fun x => u0 ∈ x := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            exact mem_filter.mpr ⟨by simp [E_used], by simp [ea0, ew0]⟩
        exact (card_pair hne_ea0_ew0).symm.le.trans (card_le_card hsub2)
      · have hsub2 : ({ea1, ew1} : Finset (Finset (Fin 13))) ⊆ E_used.filter fun x => u1 ∈ x := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            exact mem_filter.mpr ⟨by simp [E_used], by simp [ea1, ew1]⟩
        exact (card_pair hne_ea1_ew1).symm.le.trans (card_le_card hsub2)
      · have hsub2 : ({ea2, ew2} : Finset (Finset (Fin 13))) ⊆ E_used.filter fun x => u2 ∈ x := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
            exact mem_filter.mpr ⟨by simp [E_used], by simp [ea2, ew2]⟩
        exact (card_pair hne_ea2_ew2).symm.le.trans (card_le_card hsub2)
    have hsum_P : ∑ v ∈ e.P, (e.d2 v - 7) = (e.d2 a0 - 7) + ∑ v ∈ e.P.erase a0, (e.d2 v - 7) := by
      rw [← add_sum_erase _ _ ha0P]
    have hdeg6 : ∀ v : Fin 13, e.d2 v - (E_used.filter fun x => v ∈ x).card ≤ 6 := by
      intro v
      by_cases hv : v ∈ e.P
      · by_cases hva0 : v = a0
        · subst hva0; omega
        · have h2 := hdeg_rest v hv
          have hle := single_le_sum (f := fun u => e.d2 u - 7) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hva0, hv⟩)
          omega
      · have hlt : e.d2 v ≤ 6 := by
          have : ¬ 7 ≤ e.d2 v := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩); omega
        omega
    refine e.kill_hMcore E_used col hEsub hdisj hcol_ok hdeg6 ?_
    set T := Finset.univ.filter fun v : Fin 13 => e.d2 v - (E_used.filter fun x => v ∈ x).card = 6
    by_cases hY1 : e.e2Y.card = 1
    · -- Then sum = 1, so d2 a0 = 8 and all other v ∈ P have d2 v = 7 -> T ⊆ Y!
      refine acyclic_of_card_edges_le_two (fun ed hed => (mem_filter.mp (mem_sdiff.mp hed).1).2) ?_
      have hTsubY : T ⊆ e.Y := fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hvP => by
        have h6 := (mem_filter.mp hv).2
        by_cases hva0 : v = a0
        · subst hva0; omega
        · have h2 := hdeg_rest v hvP
          have hle := single_le_sum (f := fun u => e.d2 u - 7) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hva0, hvP⟩)
          omega⟩
      have hsubY : ((e.E2 \ E_used).filter fun ed => ed ⊆ T) ⊆ e.e2Y := fun ed hed =>
        mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hed).1).1, (mem_filter.mp hed).2.trans hTsubY⟩
      exact (card_le_card hsubY).trans (by omega)
    · -- Then e2Y.card = 0! And T \ Y has card ≤ 1!
      have hY0 : e.e2Y.card = 0 := by omega
      refine acyclic_of_indep_plus_one (I := e.Y) (fun ed hed => (mem_filter.mp (mem_sdiff.mp hed).1).2) ?_ ?_
      · intro ed hed hsubY
        have hmem : ed ∈ e.e2Y := mem_filter.mpr ⟨(mem_sdiff.mp hed).1, hsubY⟩
        have := card_pos.mpr ⟨ed, hmem⟩; omega
      · by_cases ha0_9 : e.d2 a0 = 9
        · -- Only a0 can be in T \ Y!
          have hsub1 : T \ e.Y ⊆ {a0} := fun v hv => by
            have hvP : v ∈ e.P := by
              by_contra hnp; exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨mem_univ _, hnp⟩)
            have h6 := (mem_filter.mp (mem_sdiff.mp hv).1).2
            by_contra hva0
            have h2 := hdeg_rest v hvP
            have hle := single_le_sum (f := fun u => e.d2 u - 7) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨mem_singleton.not.mp hva0, hvP⟩)
            omega
          exact (card_le_card hsub1).trans (by simp)
        · -- d2 a0 = 8 (so a0 ∉ T!), and ∑_{v ∈ P.erase a0} (d2 v - 7) = 1, so at most 1 vertex in T \ Y!
          have ha0_eq8 : e.d2 a0 = 8 := by omega
          have hsub8 : T \ e.Y ⊆ (e.P.erase a0).filter fun v => 8 ≤ e.d2 v := fun v hv => by
            have hvP : v ∈ e.P := by
              by_contra hnp; exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨mem_univ _, hnp⟩)
            have h6 := (mem_filter.mp (mem_sdiff.mp hv).1).2
            have hva0 : v ≠ a0 := by intro heq; subst heq; omega
            have h2 := hdeg_rest v hvP
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨hva0, hvP⟩, by omega⟩
          have hle1 : ((e.P.erase a0).filter fun v => 8 ≤ e.d2 v).card ≤ ∑ v ∈ e.P.erase a0, (e.d2 v - 7) := by
            calc _ = ∑ _v ∈ (e.P.erase a0).filter (fun v => 8 ≤ e.d2 v), 1 := by simp
              _ ≤ ∑ v ∈ (e.P.erase a0).filter (fun v => 8 ≤ e.d2 v), (e.d2 v - 7) := sum_le_sum fun v hv => by
                  have := (mem_filter.mp hv).2; omega
              _ ≤ ∑ v ∈ e.P.erase a0, (e.d2 v - 7) := sum_le_sum_of_subset (filter_subset _ _)
          exact ((card_le_card hsub8).trans hle1).trans (by omega)

/-- For `|P| = 4`, any vertex `y ∈ Y` with `d2 y = 6` has at least `2` incident edges in `e2Y`. -/
private lemma deg_e2Y_ge2_of_d2_6 (e : H2Env) (hP4 : e.P.card = 4) {y : Fin 13}
    (hyY : y ∈ e.Y) (hd6 : e.d2 y = 6) : 2 ≤ (e.e2Y.filter fun ed => y ∈ ed).card := by
  let E_y := e.E2.filter fun ed => y ∈ ed
  let E_yP := E_y.filter fun ed => (ed ∩ e.P).Nonempty
  let E_yY := e.e2Y.filter fun ed => y ∈ ed
  have hpart : E_y = E_yP ∪ E_yY := by
    ext ed; simp only [E_y, E_yP, E_yY, e2Y, mem_union, mem_filter]
    constructor
    · intro ⟨hE2, hy⟩
      by_cases h : (ed ∩ e.P).Nonempty
      · exact Or.inl ⟨⟨hE2, hy⟩, h⟩
      · right; refine ⟨⟨hE2, fun w hw => mem_sdiff.mpr ⟨mem_univ _, fun hwP => h ⟨w, mem_inter.mpr ⟨hw, hwP⟩⟩⟩⟩, hy⟩
    · rintro (⟨h, _⟩ | ⟨⟨hE2, _⟩, hy⟩)
      · exact h
      · exact ⟨hE2, hy⟩
  have hP_le4 : E_yP.card ≤ 4 := by
    have hle : E_yP.card ≤ e.P.card := by
      have hex : ∀ ed ∈ E_yP, ∃ v ∈ e.P, ed = {y, v} := fun ed hed => by
        have hf := mem_filter.mp hed
        have hE2 := (mem_filter.mp hf.1).1
        have hyed := (mem_filter.mp hf.1).2
        obtain ⟨v, hv⟩ := hf.2
        have hvP := (mem_inter.mp hv).2
        have hvy : y ≠ v := fun h => (mem_sdiff.mp hyY).2 (h ▸ hvP)
        exact ⟨v, hvP, e.pair_eq_of_mem_E2 hE2 hyed (mem_inter.mp hv).1 hvy⟩
      choose f hfP hfeq using fun ed (hed : ed ∈ E_yP) => hex ed hed
      refine card_le_card_of_injOn (fun ed => if h : ed ∈ E_yP then f ed h else 0)
        (fun ed hed => by have h' : ed ∈ E_yP := hed; show (if h : ed ∈ E_yP then f ed h else 0) ∈ e.P; rw [dif_pos h']; exact hfP ed h')
        (fun a ha b hb heq => by
          have ha' : a ∈ E_yP := ha; have hb' : b ∈ E_yP := hb
          change (if h : a ∈ E_yP then f a h else 0) = (if h : b ∈ E_yP then f b h else 0) at heq
          rw [dif_pos ha', dif_pos hb'] at heq
          rw [hfeq a ha', hfeq b hb', heq])
    omega
  have hEy6 : E_y.card = 6 := by rw [e.E2_filter_eq_d2, hd6]
  have hun : E_y.card ≤ E_yP.card + E_yY.card := by rw [hpart]; exact card_union_le _ _
  dsimp only [E_yY] at hun; omega

/-- Miracle lemma for `|P| = 4`, `p_Y ≤ 2`: any valid coloring `E_used ⊇ e2P` reducing every
`v` to `d2_rem ≤ 6` automatically makes the tight set `T` acyclic! -/
private lemma miracle_P4_pY_le2 (e : H2Env) (hP4 : e.P.card = 4) (hpY : e.e2Y.card ≤ 2)
    (E_used : Finset (Finset (Fin 13))) (col : Finset (Fin 13) → Fin 7)
    (hsub : E_used ⊆ e.E2) (he2P_sub : e.e2P ⊆ E_used)
    (hdisj : ∀ x ∈ E_used, ∀ y ∈ E_used, x ≠ y → col x = col y → Disjoint x y)
    (hcol_ok : ∀ x ∈ E_used, Disjoint (e.S (col x)) x)
    (hdeg6 : ∀ v : Fin 13, e.d2 v - (E_used.filter fun x => v ∈ x).card ≤ 6) : False := by
  refine e.kill_hMcore E_used col hsub hdisj hcol_ok hdeg6 ?_
  set T := Finset.univ.filter fun v : Fin 13 => e.d2 v - (E_used.filter fun x => v ∈ x).card = 6
  refine acyclic_of_indep_plus_one (I := e.P) (fun ed hed => (mem_filter.mp (mem_sdiff.mp hed).1).2) ?_ ?_
  · intro ed hed hsubP
    exact (mem_sdiff.mp hed).2 (he2P_sub (mem_filter.mpr ⟨(mem_sdiff.mp hed).1, hsubP⟩))
  · -- At most 1 vertex in T \ P (every y ∈ T \ P has d2 y = 6, hence ≥ 2 edges in e2Y; 2 such vertices force ≥ 3 edges in e2Y!).
    by_contra hgt
    have h2 : 2 ≤ (T \ e.P).card := by omega
    obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq h2
    obtain ⟨y1, y2, hy12, hs2eq⟩ := card_eq_two.mp hs2c
    have hy1m : y1 ∈ T \ e.P := hs2sub (hs2eq ▸ by simp)
    have hy2m : y2 ∈ T \ e.P := hs2sub (hs2eq ▸ by simp)
    have hy1Y : y1 ∈ e.Y := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy1m).2⟩
    have hy2Y : y2 ∈ e.Y := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy2m).2⟩
    have hd1 : e.d2 y1 = 6 := by
      have h6 := (mem_filter.mp (mem_sdiff.mp hy1m).1).2
      have hle6 : e.d2 y1 ≤ 6 := by
        have : ¬ 7 ≤ e.d2 y1 := fun h => (mem_sdiff.mp hy1m).2 (mem_filter.mpr ⟨mem_univ _, h⟩); omega
      omega
    have hd2 : e.d2 y2 = 6 := by
      have h6 := (mem_filter.mp (mem_sdiff.mp hy2m).1).2
      have hle6 : e.d2 y2 ≤ 6 := by
        have : ¬ 7 ≤ e.d2 y2 := fun h => (mem_sdiff.mp hy2m).2 (mem_filter.mpr ⟨mem_univ _, h⟩); omega
      omega
    have hdeg1 := e.deg_e2Y_ge2_of_d2_6 hP4 hy1Y hd1
    have hdeg2 := e.deg_e2Y_ge2_of_d2_6 hP4 hy2Y hd2
    let A1 := e.e2Y.filter fun ed => y1 ∈ ed
    let A2 := e.e2Y.filter fun ed => y2 ∈ ed
    have hinter : (A1 ∩ A2).card ≤ 1 := by
      have hsub1 : A1 ∩ A2 ⊆ {{y1, y2}} := fun ed hed => by
        have h1 := mem_filter.mp (mem_inter.mp hed).1
        have h2 := mem_filter.mp (mem_inter.mp hed).2
        exact mem_singleton.mpr (e.pair_eq_of_mem_E2 (mem_filter.mp h1.1).1 h1.2 h2.2 hy12)
      exact (card_le_card hsub1).trans (by simp)
    have hun := card_union_add_card_inter A1 A2
    have hun_le : (A1 ∪ A2).card ≤ e.e2Y.card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    dsimp only [A1, A2] at hun hinter hun_le; omega

/-- Restriction of a coloring of `K_4` on `{v0, v1, v2, v3} = e.P` to `e.e2P`. -/
private lemma color_e2P_of_K4_tuple (e : H2Env)
    {v0 v1 v2 v3 : Fin 13}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hPeq : e.P = {v0, v1, v2, v3})
    {F0 F1 F2 F3 : Finset (Fin 7)}
    (hF0 : F0 ⊆ e.F v0) (hF1 : F1 ⊆ e.F v1) (hF2 : F2 ⊆ e.F v2) (hF3 : F3 ⊆ e.F v3)
    {d0 d1 d2 e01 e02 e12 : Fin 7}
    (hd0 : d0 ∈ F3 ∩ F0) (hd1 : d1 ∈ F3 ∩ F1) (hd2 : d2 ∈ F3 ∩ F2)
    (he01 : e01 ∈ F0 ∩ F1) (he02 : e02 ∈ F0 ∩ F2) (he12 : e12 ∈ F1 ∩ F2)
    (hnd01 : d0 ≠ d1) (hnd02 : d0 ≠ d2) (hnd12 : d1 ≠ d2)
    (hne01_d0 : e01 ≠ d0) (hne01_d1 : e01 ≠ d1)
    (hne02_d0 : e02 ≠ d0) (hne02_d2 : e02 ≠ d2)
    (hne12_d1 : e12 ≠ d1) (hne12_d2 : e12 ≠ d2)
    (hne01_02 : e01 ≠ e02) (hne01_12 : e01 ≠ e12) (hne02_12 : e02 ≠ e12) :
    ∃ col : Finset (Fin 13) → Fin 7,
      (∀ x ∈ e.e2P, ∀ y ∈ e.e2P, x ≠ y → col x = col y → Disjoint x y) ∧
      (∀ x ∈ e.e2P, Disjoint (e.S (col x)) x) ∧
      (∀ x ∈ e.e2P, (v0 ∈ x → col x ∈ F0) ∧ (v1 ∈ x → col x ∈ F1) ∧
        (v2 ∈ x → col x ∈ F2) ∧ (v3 ∈ x → col x ∈ F3)) := by
  let p03 : Finset (Fin 13) := {v3, v0}
  let p13 : Finset (Fin 13) := {v3, v1}
  let p23 : Finset (Fin 13) := {v3, v2}
  let p01 : Finset (Fin 13) := {v0, v1}
  let p02 : Finset (Fin 13) := {v0, v2}
  let p12 : Finset (Fin 13) := {v1, v2}
  let col : Finset (Fin 13) → Fin 7 := fun x =>
    if x = p03 then d0 else if x = p13 then d1 else if x = p23 then d2 else
    if x = p01 then e01 else if x = p02 then e02 else e12
  have hne_03_13 : p03 ≠ p13 := fun h => by have hm : v0 ∈ p13 := (h ▸ by simp [p03]); simp [p13, h03, h01] at hm
  have hne_03_23 : p03 ≠ p23 := fun h => by have hm : v0 ∈ p23 := (h ▸ by simp [p03]); simp [p23, h03, h02] at hm
  have hne_03_01 : p03 ≠ p01 := fun h => by have hm : v3 ∈ p01 := (h ▸ by simp [p03]); simp [p01, h03.symm, h13.symm] at hm
  have hne_03_02 : p03 ≠ p02 := fun h => by have hm : v3 ∈ p02 := (h ▸ by simp [p03]); simp [p02, h03.symm, h23.symm] at hm
  have hne_03_12 : p03 ≠ p12 := fun h => by have hm : v3 ∈ p12 := (h ▸ by simp [p03]); simp [p12, h13.symm, h23.symm] at hm
  have hne_13_23 : p13 ≠ p23 := fun h => by have hm : v1 ∈ p23 := (h ▸ by simp [p13]); simp [p23, h13, h12] at hm
  have hne_13_01 : p13 ≠ p01 := fun h => by have hm : v3 ∈ p01 := (h ▸ by simp [p13]); simp [p01, h03.symm, h13.symm] at hm
  have hne_13_02 : p13 ≠ p02 := fun h => by have hm : v3 ∈ p02 := (h ▸ by simp [p13]); simp [p02, h03.symm, h23.symm] at hm
  have hne_13_12 : p13 ≠ p12 := fun h => by have hm : v3 ∈ p12 := (h ▸ by simp [p13]); simp [p12, h13.symm, h23.symm] at hm
  have hne_23_01 : p23 ≠ p01 := fun h => by have hm : v3 ∈ p01 := (h ▸ by simp [p23]); simp [p01, h03.symm, h13.symm] at hm
  have hne_23_02 : p23 ≠ p02 := fun h => by have hm : v3 ∈ p02 := (h ▸ by simp [p23]); simp [p02, h03.symm, h23.symm] at hm
  have hne_23_12 : p23 ≠ p12 := fun h => by have hm : v3 ∈ p12 := (h ▸ by simp [p23]); simp [p12, h13.symm, h23.symm] at hm
  have hne_01_02 : p01 ≠ p02 := fun h => by have hm : v1 ∈ p02 := (h ▸ by simp [p01]); simp [p02, h01.symm, h12] at hm
  have hne_01_12 : p01 ≠ p12 := fun h => by have hm : v0 ∈ p12 := (h ▸ by simp [p01]); simp [p12, h01, h02] at hm
  have hne_02_12 : p02 ≠ p12 := fun h => by have hm : v0 ∈ p12 := (h ▸ by simp [p02]); simp [p12, h01, h02] at hm
  have hc03 : col p03 = d0 := by simp [col]
  have hc13 : col p13 = d1 := by simp [col, hne_03_13.symm]
  have hc23 : col p23 = d2 := by simp [col, hne_03_23.symm, hne_13_23.symm]
  have hc01 : col p01 = e01 := by simp [col, hne_03_01.symm, hne_13_01.symm, hne_23_01.symm]
  have hc02 : col p02 = e02 := by simp [col, hne_03_02.symm, hne_13_02.symm, hne_23_02.symm, hne_01_02.symm]
  have hc12 : col p12 = e12 := by simp [col, hne_03_12.symm, hne_13_12.symm, hne_23_12.symm, hne_01_12.symm, hne_02_12.symm]
  have hmem6 : ∀ x ∈ e.e2P, x = p03 ∨ x = p13 ∨ x = p23 ∨ x = p01 ∨ x = p02 ∨ x = p12 := fun x hx => by
    have hf := mem_filter.mp hx
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp (mem_filter.mp hf.1).2
    have huP : u ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hf.2 (by simp)
    have hwP : w ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hf.2 (by simp)
    simp only [mem_insert, mem_singleton] at huP hwP
    rcases huP with rfl | rfl | rfl | rfl <;> rcases hwP with rfl | rfl | rfl | rfl
    all_goals (try exact absurd rfl huw)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (pair_comm _ _)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (pair_comm _ _))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inl (pair_comm _ _))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pair_comm _ _)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pair_comm _ _)))))
    · exact Or.inr (Or.inr (Or.inl (pair_comm _ _)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  refine ⟨col, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hcol
    rcases hmem6 x hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hmem6 y hy with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (try exact absurd rfl hxy)
    all_goals (simp only [hc03, hc13, hc23, hc01, hc02, hc12] at hcol)
    all_goals (first
      | exact absurd hcol hnd01 | exact absurd hcol hnd01.symm
      | exact absurd hcol hnd02 | exact absurd hcol hnd02.symm
      | exact absurd hcol hnd12 | exact absurd hcol hnd12.symm
      | exact absurd hcol hne01_d0 | exact absurd hcol hne01_d0.symm
      | exact absurd hcol hne01_d1 | exact absurd hcol hne01_d1.symm
      | exact absurd hcol hne02_d0 | exact absurd hcol hne02_d0.symm
      | exact absurd hcol hne02_d2 | exact absurd hcol hne02_d2.symm
      | exact absurd hcol hne12_d1 | exact absurd hcol hne12_d1.symm
      | exact absurd hcol hne12_d2 | exact absurd hcol hne12_d2.symm
      | exact absurd hcol hne01_02 | exact absurd hcol hne01_02.symm
      | exact absurd hcol hne01_12 | exact absurd hcol hne01_12.symm
      | exact absurd hcol hne02_12 | exact absurd hcol hne02_12.symm
      | exact disjoint_pair_of_ne h13.symm h23.symm h01 h02
      | exact disjoint_pair_of_ne h03.symm h23.symm h01.symm h12
      | exact disjoint_pair_of_ne h03.symm h13.symm h02.symm h12.symm
      | exact disjoint_pair_of_ne h03 h02 h13 h12
      | exact disjoint_pair_of_ne h03 h01 h23 h12.symm
      | exact disjoint_pair_of_ne h13 h01.symm h23 h02.symm)
  · intro x hx
    rcases hmem6 x hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hc03]; exact e.disjoint_S_pair (mem_inter.mpr ⟨hF3 (mem_inter.mp hd0).1, hF0 (mem_inter.mp hd0).2⟩)
    · rw [hc13]; exact e.disjoint_S_pair (mem_inter.mpr ⟨hF3 (mem_inter.mp hd1).1, hF1 (mem_inter.mp hd1).2⟩)
    · rw [hc23]; exact e.disjoint_S_pair (mem_inter.mpr ⟨hF3 (mem_inter.mp hd2).1, hF2 (mem_inter.mp hd2).2⟩)
    · rw [hc01]; exact e.disjoint_S_pair (mem_inter.mpr ⟨hF0 (mem_inter.mp he01).1, hF1 (mem_inter.mp he01).2⟩)
    · rw [hc02]; exact e.disjoint_S_pair (mem_inter.mpr ⟨hF0 (mem_inter.mp he02).1, hF2 (mem_inter.mp he02).2⟩)
    · rw [hc12]; exact e.disjoint_S_pair (mem_inter.mpr ⟨hF1 (mem_inter.mp he12).1, hF2 (mem_inter.mp he12).2⟩)
  · intro x hx
    rcases hmem6 x hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hc03]; refine ⟨fun _ => (mem_inter.mp hd0).2, fun h => by simp [p03, h13, h01.symm] at h,
        fun h => by simp [p03, h23, h02.symm] at h, fun _ => (mem_inter.mp hd0).1⟩
    · rw [hc13]; refine ⟨fun h => by simp [p13, h03, h01] at h, fun _ => (mem_inter.mp hd1).2,
        fun h => by simp [p13, h23, h12.symm] at h, fun _ => (mem_inter.mp hd1).1⟩
    · rw [hc23]; refine ⟨fun h => by simp [p23, h03, h02] at h, fun h => by simp [p23, h13, h12] at h,
        fun _ => (mem_inter.mp hd2).2, fun _ => (mem_inter.mp hd2).1⟩
    · rw [hc01]; refine ⟨fun _ => (mem_inter.mp he01).1, fun _ => (mem_inter.mp he01).2,
        fun h => by simp [p01, h02.symm, h12.symm] at h, fun h => by simp [p01, h03.symm, h13.symm] at h⟩
    · rw [hc02]; refine ⟨fun _ => (mem_inter.mp he02).1, fun h => by simp [p02, h01.symm, h12] at h,
        fun _ => (mem_inter.mp he02).2, fun h => by simp [p02, h03.symm, h23.symm] at h⟩
    · rw [hc12]; refine ⟨fun h => by simp [p12, h01, h02] at h, fun _ => (mem_inter.mp he12).1,
        fun _ => (mem_inter.mp he12).2, fun h => by simp [p12, h13.symm, h23.symm] at h⟩

set_option maxHeartbeats 800000 in
/-- Handles ALL `|P| = 4` cases with `sum(need6) = 0` (including ALL `n3 = 8` and ALL `p_Y ≥ 3`)! -/
private lemma solve_P4_need0 (e : H2Env) (hP4 : e.P.card = 4)
    (hneed0 : ∀ v ∈ e.P, e.d2 v - (e.e2P.filter fun x => v ∈ x).card ≤ 6) : False := by
  obtain ⟨v0, v1, v2, v3, h01, h02, h03, h12, h13, h23, hPeq⟩ := card_eq_four hP4
  have hF5 : ∀ v ∈ e.P, 5 ≤ (e.F v).card := fun v hv => by
    have hF := e.card_F v
    have hdb := (e.dbig_of_d2 v).2.2.2.2.2.2.2 (mem_filter.mp hv).2
    omega
  have hv0 : v0 ∈ e.P := by rw [hPeq]; simp
  have hv1 : v1 ∈ e.P := by rw [hPeq]; simp
  have hv2 : v2 ∈ e.P := by rw [hPeq]; simp
  have hv3 : v3 ∈ e.P := by rw [hPeq]; simp
  obtain ⟨d0, d1, d2', e01, e02, e12, hd0, hd1, hd2', he01, he02, he12,
    hnd01, hnd02, hnd12, hne01_d0, hne01_d1, hne02_d0, hne02_d2, hne12_d1, hne12_d2,
    hne01_02, hne01_12, hne02_12⟩ :=
    color_K4_fin7_ge5 (e.F v0) (e.F v1) (e.F v2) (e.F v3)
      (hF5 v0 hv0) (hF5 v1 hv1) (hF5 v2 hv2) (hF5 v3 hv3)
  obtain ⟨col, hdisj, hcol_ok, _⟩ := e.color_e2P_of_K4_tuple h01 h02 h03 h12 h13 h23 hPeq
    Subset.rfl Subset.rfl Subset.rfl Subset.rfl hd0 hd1 hd2' he01 he02 he12
    hnd01 hnd02 hnd12 hne01_d0 hne01_d1 hne02_d0 hne02_d2 hne12_d1 hne12_d2 hne01_02 hne01_12 hne02_12
  have hdeg6 : ∀ v : Fin 13, e.d2 v - (e.e2P.filter fun x => v ∈ x).card ≤ 6 := fun v => by
    by_cases hv : v ∈ e.P
    · exact hneed0 v hv
    · have : e.d2 v ≤ 6 := by have : ¬ 7 ≤ e.d2 v := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩); omega
      omega
  by_cases hpY2 : e.e2Y.card ≤ 2
  · exact e.miracle_P4_pY_le2 hP4 hpY2 e.e2P col (filter_subset _ _) Subset.rfl hdisj hcol_ok hdeg6
  · -- 3 ≤ e.e2Y.card! Then n3 = 7, e2Y.card ≤ 5, and ∑ (d2 - 7) + (6 - e2P.card) = 5 - e2Y.card ≤ 2!
    have hpc := e.pair_count_identity
    have he2P := e.e2P_le_choose2
    have hn3 := e.n3_eq.2
    rw [hP4] at hpc he2P
    have hn3_7 : e.n3 = 7 := by omega
    rw [hn3_7] at hpc
    have hpY_le5 : e.e2Y.card ≤ 5 := by omega
    set T0 := Finset.univ.filter fun v : Fin 13 => e.d2 v - (e.e2P.filter fun x => v ∈ x).card = 6
    by_cases hacyc0 : ∀ B, B ⊆ T0 → B.Nonempty →
        ∃ x ∈ B, ((e.E2 \ e.e2P).filter fun ed => x ∈ ed ∧ ed ⊆ B).card ≤ 1
    · exact e.kill_hMcore e.e2P col (filter_subset _ _) hdisj hcol_ok hdeg6 hacyc0
    · -- There is a nonempty B ⊆ T0 with minimum degree ≥ 2 in E2 \ e2P!
      push Not at hacyc0
      obtain ⟨B, hBT0, hBne, hBmin2⟩ := hacyc0
      -- Show T0 ∩ e.P has card = 0 if 4 ≤ e2Y.card, and card ≤ 1 if e2Y.card = 3!
      have hsum_degP : ∑ v ∈ e.P, (e.e2P.filter fun x => v ∈ x).card = 2 * e.e2P.card := by
        have h1 : ∑ v ∈ e.P, (e.e2P.filter fun x => v ∈ x).card = ∑ ed ∈ e.e2P, ed.card := by
          have hstep : ∀ v ∈ e.P, (e.e2P.filter fun x => v ∈ x).card = ∑ ed ∈ e.e2P, if v ∈ ed then 1 else 0 :=
            fun v _ => by simp only [card_eq_sum_ones, sum_filter]
          rw [sum_congr rfl hstep, sum_comm]
          refine sum_congr rfl fun ed hed => ?_
          rw [← sum_filter]; simp only [sum_const, smul_eq_mul, mul_one]
          congr 1; ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp hed).2 h, h⟩⟩
        rw [h1]
        calc ∑ ed ∈ e.e2P, ed.card = ∑ _ed ∈ e.e2P, 2 := sum_congr rfl fun ed hed => (mem_filter.mp (mem_filter.mp hed).1).2
          _ = 2 * e.e2P.card := by simp [mul_comm]
      have hdeg_le3 : ∀ v ∈ e.P, (e.e2P.filter fun x => v ∈ x).card ≤ 3 := fun v hv => by
        have hsub : e.e2P.filter (fun x => v ∈ x) ⊆ (e.P.erase v).image (fun u => ({v, u} : Finset (Fin 13))) := by
          intro x hx
          have hxf := mem_filter.mp hx
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp hxf.1).1).2
          have hsubP := (mem_filter.mp hxf.1).2
          rcases mem_insert.mp hxf.2 with rfl | hb
          · exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hab.symm, hsubP (by simp)⟩, rfl⟩
          · have hvb : v = b := mem_singleton.mp hb
            exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hvb ▸ hab, hsubP (by simp)⟩, by rw [hvb, pair_comm]⟩
        have hle := (card_le_card hsub).trans card_image_le
        have h3 : (e.P.erase v).card = 3 := by have := card_erase_add_one hv; omega
        omega
      -- For every v ∈ e.P: (d2 v - deg_in v) = 4 + (d2 v - 7) + (3 - deg_in v)!
      -- Wait: sum_{v ∈ P} ((d2 v - 7) + (3 - deg_in v)) = ∑(d2-7) + 2*(6 - e2P.card)!
      -- And if v ∈ T0 ∩ P, then d2 v - deg_in v = 6, so (d2 v - 7) + (3 - deg_in v) = 2!
      have hTP_bound : 2 * (T0 ∩ e.P).card ≤ (∑ v ∈ e.P, (e.d2 v - 7)) + 2 * (6 - e.e2P.card) := by
        have h1 : 2 * (T0 ∩ e.P).card ≤ ∑ v ∈ T0 ∩ e.P, ((e.d2 v - 7) + (3 - (e.e2P.filter fun x => v ∈ x).card)) := by
          calc 2 * (T0 ∩ e.P).card = ∑ _v ∈ T0 ∩ e.P, 2 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun v hv => by
                have h6 := (mem_filter.mp (mem_inter.mp hv).1).2
                have hvP := (mem_inter.mp hv).2
                have hge7 := (mem_filter.mp hvP).2
                have hle3 := hdeg_le3 v hvP; omega
        have h2 : ∑ v ∈ T0 ∩ e.P, ((e.d2 v - 7) + (3 - (e.e2P.filter fun x => v ∈ x).card)) ≤
            ∑ v ∈ e.P, ((e.d2 v - 7) + (3 - (e.e2P.filter fun x => v ∈ x).card)) :=
          sum_le_sum_of_subset inter_subset_right
        have h3 : ∑ v ∈ e.P, (3 - (e.e2P.filter fun x => v ∈ x).card) = 2 * (6 - e.e2P.card) := by
          have ha : ∑ v ∈ e.P, ((3 - (e.e2P.filter fun x => v ∈ x).card) + (e.e2P.filter fun x => v ∈ x).card) = 12 := by
            calc _ = ∑ _v ∈ e.P, 3 := sum_congr rfl fun v hv => by have := hdeg_le3 v hv; omega
              _ = 12 := by simp [hP4]
          rw [sum_add_distrib, hsum_degP] at ha; omega
        rw [sum_add_distrib, sum_add_distrib, h3] at h2; rw [sum_add_distrib] at h1; omega
      -- Wait: if e2Y.card ≥ 4, ∑(d2-7) + (6 - e2P.card) ≤ 1:
      --   if 6 - e2P.card = 0: ∑(d2-7) ≤ 1 -> 2*(T0∩P) ≤ 1 -> (T0∩P) = 0!
      --   if 6 - e2P.card = 1: ∑(d2-7) = 0 -> e2P has 5 edges -> deg_in is (3,3,2,2), d2=(7,7,7,7) -> d2 - deg_in <= 5 -> (T0∩P) = 0!
      have hTP_0_of_ge4 : 4 ≤ e.e2Y.card → (T0 ∩ e.P).card = 0 := fun h4 => by
        by_contra hpos
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (T0 ∩ e.P).card)
        have h6 := (mem_filter.mp (mem_inter.mp hv).1).2
        have hvP := (mem_inter.mp hv).2
        have hge7 := (mem_filter.mp hvP).2
        have hle3 := hdeg_le3 v hvP
        have hsum1 : (∑ u ∈ e.P, (e.d2 u - 7)) + (6 - e.e2P.card) ≤ 1 := by omega
        have hd_le := single_le_sum (f := fun u => e.d2 u - 7) (fun _ _ => Nat.zero_le _) hvP
        -- If 6 - e2P.card = 0, deg_in v = 3 (all 3 other vertices adjacent), impossible since d2 v <= 8!
        -- Wait: if 6 - e2P.card = 1, can deg_in v = 1?! NO, only ONE missing edge in K_4, so every vertex has deg_in >= 2!
        have hdeg_ge : 3 - (6 - e.e2P.card) ≤ (e.e2P.filter fun x => v ∈ x).card := by
          -- Number of missing pairs at v is ≤ total missing pairs = 6 - e2P.card!
          let miss_v := (e.P.erase v).filter fun u => ({v, u} : Finset (Fin 13)) ∉ e.e2P
          let hit_v := (e.P.erase v).filter fun u => ({v, u} : Finset (Fin 13)) ∈ e.e2P
          have hhit_eq : hit_v.card = (e.e2P.filter fun x => v ∈ x).card := by
            refine card_bij (fun u _ => ({v, u} : Finset (Fin 13))) ?_ ?_ ?_
            · intro u hu; exact mem_filter.mpr ⟨(mem_filter.mp hu).2, by simp⟩
            · intro u1 hu1 u2 hu2 heq
              have hne1 : u1 ≠ v := (mem_erase.mp (mem_filter.mp hu1).1).1
              have hm : u1 ∈ ({v, u2} : Finset (Fin 13)) := heq ▸ by simp
              rcases mem_insert.mp hm with h | h; exact absurd h hne1; exact mem_singleton.mp h
            · intro x hx; have hf := mem_filter.mp hx
              obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp hf.1).1).2
              have hsubP := (mem_filter.mp hf.1).2
              rcases mem_insert.mp hf.2 with rfl | hb
              · exact ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hab.symm, hsubP (by simp)⟩, hf.1⟩, rfl⟩
              · have hvb : v = b := mem_singleton.mp hb
                exact ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨hvb ▸ hab, hsubP (by simp)⟩, by rw [hvb, pair_comm]; exact hf.1⟩, by rw [hvb, pair_comm]⟩
          have hmiss_le : miss_v.card ≤ 6 - e.e2P.card := by
            have hsub_m : miss_v.image (fun u => ({v, u} : Finset (Fin 13))) ⊆ e.P.powersetCard 2 \ e.e2P := by
              intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
              have huf := mem_filter.mp hu; have hue := mem_erase.mp huf.1
              exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨fun w hw => by
                rcases mem_insert.mp hw with rfl | hw; exact hvP; rw [mem_singleton.mp hw]; exact hue.2,
                card_pair hue.1.symm⟩, huf.2⟩
            have hinj : (miss_v : Set (Fin 13)).InjOn (fun u => ({v, u} : Finset (Fin 13))) := by
              intro u1 hu1 u2 hu2 heq
              have hne1 : u1 ≠ v := (mem_erase.mp (mem_filter.mp hu1).1).1
              dsimp only at heq
              have hm : u1 ∈ ({v, u2} : Finset (Fin 13)) := heq ▸ by simp
              rcases mem_insert.mp hm with h | h; exact absurd h hne1; exact mem_singleton.mp h
            have hc1 : miss_v.card = (miss_v.image (fun u => ({v, u} : Finset (Fin 13)))).card := (card_image_of_injOn hinj).symm
            have hc2 := card_le_card hsub_m
            have hc3 : (e.P.powersetCard 2 \ e.e2P).card = 6 - e.e2P.card := by
              have hsub : e.e2P ⊆ e.P.powersetCard 2 := fun ed hed =>
                mem_powersetCard.mpr ⟨(mem_filter.mp hed).2, (mem_filter.mp (mem_filter.mp hed).1).2⟩
              rw [card_sdiff_of_subset hsub, card_powersetCard, hP4]; rfl
            omega
          have hsum3 : miss_v.card + hit_v.card = 3 := by
            have hd : Disjoint miss_v hit_v := disjoint_left.mpr fun u h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
            have hun : miss_v ∪ hit_v = e.P.erase v := by
              ext u; simp only [miss_v, hit_v, mem_union, mem_filter]
              by_cases h : ({v, u} : Finset (Fin 13)) ∈ e.e2P <;> simp [h]
            have h3 : (e.P.erase v).card = 3 := by have := card_erase_add_one hvP; omega
            rw [← card_union_of_disjoint hd, hun, h3]
          omega
        omega
      -- Now find an edge ed_y = {y1, y2} ∈ e.e2Y with y1, y2 ∈ B!
      have hex_edY : ∃ y1 y2 : Fin 13, y1 ≠ y2 ∧ y1 ∈ B ∧ y2 ∈ B ∧ y1 ∈ e.Y ∧ y2 ∈ e.Y ∧
          ({y1, y2} : Finset (Fin 13)) ∈ e.e2Y := by
        by_contra hno; push Not at hno
        -- Then B ∩ e.Y has NO edges of E2 \ e2P inside it!
        -- Also B ∩ e.P has NO edges of E2 \ e2P inside it (since e2P is removed)!
        -- If (B ∩ e.P).card ≤ 1, then acyclic_of_indep_plus_one (I := e.Y) gives x ∈ B with deg_B ≤ 1, contradicting hBmin2!
        have hBP_le1 : (B ∩ e.P).card ≤ 1 := by
          by_cases h4 : 4 ≤ e.e2Y.card
          · have h0 := hTP_0_of_ge4 h4
            have hle : (B ∩ e.P).card ≤ (T0 ∩ e.P).card := card_le_card fun x hx => mem_inter.mpr ⟨hBT0 (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩; omega
          · -- e2Y.card = 3 => ∑(d2-7) + (6 - e2P.card) = 2!
            -- Check: can (T0 ∩ P).card ≥ 2?
            -- By hTP_bound, 2*(T0∩P) ≤ ∑(d2-7) + 2*(6 - e2P.card) ≤ 4,
            -- equality = 4 ONLY when 6 - e2P.card = 2, ∑(d2-7) = 0, so d2 = (7,7,7,7)!
            -- If d2 = (7,7,7,7) and 2 missing edges in K_4: a vertex v has d2 v - deg_in v = 6 ONLY if deg_in v = 1 (i.e. BOTH missing edges hit v!).
            -- With 2 missing edges in K_4, AT MOST ONE vertex can be hit by BOTH missing edges!
            have hTP_le1 : (T0 ∩ e.P).card ≤ 1 := by
              by_contra hgt1
              have h2 : 2 ≤ (T0 ∩ e.P).card := by omega
              obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq h2
              obtain ⟨u1, u2, hu12, hs2eq⟩ := card_eq_two.mp hs2c
              have hu1 := hs2sub (hs2eq.symm ▸ by simp : u1 ∈ s2)
              have hu2 := hs2sub (hs2eq.symm ▸ by simp : u2 ∈ s2)
              have h6_1 := (mem_filter.mp (mem_inter.mp hu1).1).2
              have h6_2 := (mem_filter.mp (mem_inter.mp hu2).1).2
              have hu1P := (mem_inter.mp hu1).2
              have hu2P := (mem_inter.mp hu2).2
              have hsum2 : (∑ u ∈ e.P, (e.d2 u - 7)) + (6 - e.e2P.card) = 2 := by omega
              -- From hTP_bound: 4 ≤ ∑(d2-7) + 2*(6 - e2P.card), combined with hsum2 forces 6 - e2P.card = 2 and ∑(d2-7) = 0!
              have hmiss2 : 6 - e.e2P.card = 2 := by omega
              have hsum0 : ∑ u ∈ e.P, (e.d2 u - 7) = 0 := by omega
              have hd1 : e.d2 u1 = 7 := by
                have := (sum_eq_zero_iff.mp hsum0) u1 hu1P; have := (mem_filter.mp hu1P).2; omega
              have hd2 : e.d2 u2 = 7 := by
                have := (sum_eq_zero_iff.mp hsum0) u2 hu2P; have := (mem_filter.mp hu2P).2; omega
              -- So deg_in u1 = 1 and deg_in u2 = 1!
              -- That means u1 is in 2 missing pairs and u2 is in 2 missing pairs, so total missing pairs ≥ 2 + 2 - 1 = 3 > 2!
              let miss := e.P.powersetCard 2 \ e.e2P
              have hmiss_card : miss.card = 2 := by
                have hsub : e.e2P ⊆ e.P.powersetCard 2 := fun ed hed =>
                  mem_powersetCard.mpr ⟨(mem_filter.mp hed).2, (mem_filter.mp (mem_filter.mp hed).1).2⟩
                dsimp only [miss]; rw [card_sdiff_of_subset hsub, card_powersetCard, hP4]
                change 6 - e.e2P.card = 2; exact hmiss2
              have hmiss_deg : ∀ u ∈ e.P, (e.e2P.filter fun x => u ∈ x).card = 1 → 2 ≤ (miss.filter fun x => u ∈ x).card := by
                intro u huP hdeg1
                have htot : (miss.filter fun x => u ∈ x).card + (e.e2P.filter fun x => u ∈ x).card = 3 := by
                  have hd : Disjoint (miss.filter fun x => u ∈ x) (e.e2P.filter fun x => u ∈ x) :=
                    disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
                  have hun : (miss.filter fun x => u ∈ x) ∪ (e.e2P.filter fun x => u ∈ x) =
                      (e.P.powersetCard 2).filter fun x => u ∈ x := by
                    ext x; simp only [miss, mem_union, mem_filter, mem_sdiff]
                    constructor
                    · rintro (⟨⟨hp, _⟩, hu⟩ | ⟨he, hu⟩)
                      · exact ⟨hp, hu⟩
                      · exact ⟨mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2⟩, hu⟩
                    · intro ⟨hp, hu⟩; by_cases h : x ∈ e.e2P; exact Or.inr ⟨h, hu⟩; exact Or.inl ⟨⟨hp, h⟩, hu⟩
                  have h3 : ((e.P.powersetCard 2).filter fun x => u ∈ x).card = 3 := by
                    have hbij : ((e.P.powersetCard 2).filter fun x => u ∈ x).card = (e.P.erase u).card := by
                      symm; refine card_bij (fun w _ => ({u, w} : Finset (Fin 13))) ?_ ?_ ?_
                      · intro w hw; have he := mem_erase.mp hw
                        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
                          rcases mem_insert.mp hz with rfl | hz; exact huP; rw [mem_singleton.mp hz]; exact he.2,
                          card_pair he.1.symm⟩, by simp⟩
                      · intro w1 hw1 w2 hw2 heq
                        have hne1 : w1 ≠ u := (mem_erase.mp hw1).1
                        have hm : w1 ∈ ({u, w2} : Finset (Fin 13)) := heq ▸ by simp
                        rcases mem_insert.mp hm with h | h; exact absurd h hne1; exact mem_singleton.mp h
                      · intro x hx; have hf := mem_filter.mp hx; have hp := mem_powersetCard.mp hf.1
                        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hp.2
                        rcases mem_insert.mp hf.2 with rfl | hb
                        · exact ⟨b, mem_erase.mpr ⟨hab.symm, hp.1 (by simp)⟩, rfl⟩
                        · have hub : u = b := mem_singleton.mp hb
                          exact ⟨a, mem_erase.mpr ⟨hub ▸ hab, hp.1 (by simp)⟩, by rw [hub, pair_comm]⟩
                    have h3' : (e.P.erase u).card = 3 := by have := card_erase_add_one huP; omega
                    omega
                  rw [← card_union_of_disjoint hd, hun, h3]
                omega
              have hm1 := hmiss_deg u1 hu1P (by omega)
              have hm2 := hmiss_deg u2 hu2P (by omega)
              have hinter : ((miss.filter fun x => u1 ∈ x) ∩ (miss.filter fun x => u2 ∈ x)).card ≤ 1 := by
                have hsub1 : (miss.filter fun x => u1 ∈ x) ∩ (miss.filter fun x => u2 ∈ x) ⊆ {{u1, u2}} := fun x hx => by
                  have h1 := mem_filter.mp (mem_inter.mp hx).1
                  have h2 := mem_filter.mp (mem_inter.mp hx).2
                  have hcard2 := (mem_powersetCard.mp (mem_sdiff.mp h1.1).1).2
                  have hsub2 : ({u1, u2} : Finset (Fin 13)) ⊆ x := fun w hw => by
                    rcases mem_insert.mp hw with rfl | hw; exact h1.2; rw [mem_singleton.mp hw]; exact h2.2
                  exact mem_singleton.mpr (eq_of_subset_of_card_le hsub2 (by rw [card_pair hu12, hcard2])).symm
                exact (card_le_card hsub1).trans (by simp)
              have hun := card_union_add_card_inter (miss.filter fun x => u1 ∈ x) (miss.filter fun x => u2 ∈ x)
              have hun_le : ((miss.filter fun x => u1 ∈ x) ∪ (miss.filter fun x => u2 ∈ x)).card ≤ miss.card :=
                card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
              omega
            exact (card_le_card (fun x hx => mem_inter.mpr ⟨hBT0 (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩)).trans hTP_le1
        have hacycB := acyclic_of_indep_plus_one (G := (e.E2 \ e.e2P).filter fun ed => ed ⊆ B) (T := B) (I := e.Y)
          (fun ed hed => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hed).1).1).2)
          (fun ed hed hsubY => by
            have hf := mem_filter.mp hed
            have hE2 := (mem_sdiff.mp hf.1).1
            obtain ⟨y1, y2, hy12, rfl⟩ := card_eq_two.mp (mem_filter.mp hE2).2
            exact hno y1 y2 hy12 (hf.2 (by simp)) (hf.2 (by simp)) (hsubY (by simp)) (hsubY (by simp))
              (mem_filter.mpr ⟨hE2, hsubY⟩))
          (by
            have hsubBP : B \ e.Y ⊆ B ∩ e.P := fun x hx => by
              have hs := mem_sdiff.mp hx
              exact mem_inter.mpr ⟨hs.1, by by_contra hnp; exact hs.2 (mem_sdiff.mpr ⟨mem_univ _, hnp⟩)⟩
            exact (card_le_card hsubBP).trans hBP_le1)
          B Subset.rfl hBne
        obtain ⟨x, hxB, hx1⟩ := hacycB
        have hfeq : ((e.E2 \ e.e2P).filter fun ed => ed ⊆ B).filter (fun ed => x ∈ ed ∧ ed ⊆ B) =
            (e.E2 \ e.e2P).filter fun ed => x ∈ ed ∧ ed ⊆ B := by
          ext ed; simp only [mem_filter]; tauto
        rw [hfeq] at hx1
        exact absurd (hBmin2 x hxB) (by omega)
      -- Add ed_y = {y1, y2} in a free color c_y ∈ e.F y1 ∩ e.F y2!
      obtain ⟨y1, y2, hy12, hy1B, hy2B, hy1Y, hy2Y, hedY_mem⟩ := hex_edY
      have hd_y1 : e.d2 y1 = 6 := by
        have h6 := (mem_filter.mp (hBT0 hy1B)).2
        have hle6 : e.d2 y1 ≤ 6 := by
          have : ¬ 7 ≤ e.d2 y1 := fun h => (mem_sdiff.mp hy1Y).2 (mem_filter.mpr ⟨mem_univ _, h⟩); omega
        omega
      have hd_y2 : e.d2 y2 = 6 := by
        have h6 := (mem_filter.mp (hBT0 hy2B)).2
        have hle6 : e.d2 y2 ≤ 6 := by
          have : ¬ 7 ≤ e.d2 y2 := fun h => (mem_sdiff.mp hy2Y).2 (mem_filter.mpr ⟨mem_univ _, h⟩); omega
        omega
      have hFy1 : 4 ≤ (e.F y1).card := by have := e.card_F y1; have := (e.dbig_of_d2 y1).2.2.2.2.2.2.1 hd_y1; omega
      have hFy2 : 4 ≤ (e.F y2).card := by have := e.card_F y2; have := (e.dbig_of_d2 y2).2.2.2.2.2.2.1 hd_y2; omega
      obtain ⟨cy, hcy⟩ := card_pos.mp (by have := card_inter_ge_fin7 (e.F y1) (e.F y2); omega : 0 < (e.F y1 ∩ e.F y2).card)
      let edY : Finset (Fin 13) := {y1, y2}
      let E_used := insert edY e.e2P
      let col' : Finset (Fin 13) → Fin 7 := fun x => if x = edY then cy else col x
      have hedY_disj_P : ∀ x ∈ e.e2P, Disjoint edY x := fun x hx =>
        disjoint_left.mpr fun w hw1 hw2 => by
          have hwP := (mem_filter.mp hx).2 hw2
          rcases mem_insert.mp hw1 with rfl | hw1
          · exact (mem_sdiff.mp hy1Y).2 hwP
          · have hwy2 := mem_singleton.mp hw1; exact (mem_sdiff.mp hy2Y).2 (hwy2 ▸ hwP)
      have hedY_notP : edY ∉ e.e2P := fun h => by
        have := (mem_filter.mp h).2 (by simp [edY] : y1 ∈ edY); exact (mem_sdiff.mp hy1Y).2 this
      have hsub' : E_used ⊆ e.E2 := insert_subset (mem_filter.mp hedY_mem).1 (filter_subset _ _)
      have hdisj' : ∀ x ∈ E_used, ∀ y ∈ E_used, x ≠ y → col' x = col' y → Disjoint x y := by
        intro x hx y hy hxy hcol
        rcases mem_insert.mp hx with rfl | hxP <;> rcases mem_insert.mp hy with rfl | hyP
        · exact absurd rfl hxy
        · exact hedY_disj_P y hyP
        · exact (hedY_disj_P x hxP).symm
        · have hxne : x ≠ edY := fun h => hedY_notP (h ▸ hxP)
          have hyne : y ≠ edY := fun h => hedY_notP (h ▸ hyP)
          simp only [col', hxne, hyne, ↓reduceIte] at hcol
          exact hdisj x hxP y hyP hxy hcol
      have hcol_ok' : ∀ x ∈ E_used, Disjoint (e.S (col' x)) x := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxP
        · simp only [col', ↓reduceIte]; exact e.disjoint_S_pair hcy
        · have hxne : x ≠ edY := fun h => hedY_notP (h ▸ hxP)
          simp only [col', hxne, ↓reduceIte]; exact hcol_ok x hxP
      have hdeg6' : ∀ v : Fin 13, e.d2 v - (E_used.filter fun x => v ∈ x).card ≤ 6 := fun v => by
        have hle : (e.e2P.filter fun x => v ∈ x).card ≤ (E_used.filter fun x => v ∈ x).card :=
          card_le_card (filter_subset_filter (fun x => v ∈ x) (subset_insert edY e.e2P))
        have := hdeg6 v; omega
      refine e.kill_hMcore E_used col' hsub' hdisj' hcol_ok' hdeg6' ?_
      set T' := Finset.univ.filter fun v : Fin 13 => e.d2 v - (E_used.filter fun x => v ∈ x).card = 6
      have hy1_nT' : y1 ∉ T' := fun h => by
        have h6 := (mem_filter.mp h).2
        have hpos : 1 ≤ (E_used.filter fun x => y1 ∈ x).card :=
          card_pos.mpr ⟨edY, mem_filter.mpr ⟨mem_insert_self _ _, by simp [edY]⟩⟩
        omega
      have hy2_nT' : y2 ∉ T' := fun h => by
        have h6 := (mem_filter.mp h).2
        have hpos : 1 ≤ (E_used.filter fun x => y2 ∈ x).card :=
          card_pos.mpr ⟨edY, mem_filter.mpr ⟨mem_insert_self _ _, by simp [edY]⟩⟩
        omega
      by_cases h4 : 4 ≤ e.e2Y.card
      · -- T' ⊆ T0 ⊆ Y, and y1, y2 ∉ T'! At least 3 edges of e2Y hit {y1, y2} (since y1, y2 ∈ B have deg_B ≥ 2 in e2Y)!
        refine acyclic_of_card_edges_le_two (fun ed hed => (mem_filter.mp (mem_sdiff.mp hed).1).2) ?_
        have hT'_sub_T0 : T' ⊆ T0 := fun v hv => by
          have h6 := (mem_filter.mp hv).2
          have hle : (e.e2P.filter fun x => v ∈ x).card ≤ (E_used.filter fun x => v ∈ x).card :=
            card_le_card (filter_subset_filter (fun x => v ∈ x) (subset_insert edY e.e2P))
          have h0 := hdeg6 v
          exact mem_filter.mpr ⟨mem_univ _, by omega⟩
        have hT'_sub_Y : T' ⊆ e.Y := fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hvP => by
          have := card_pos.mpr ⟨v, mem_inter.mpr ⟨hT'_sub_T0 hv, hvP⟩⟩
          have := hTP_0_of_ge4 h4; omega⟩
        -- Count edges of e2Y hitting {y1, y2}: y1 and y2 both have deg_B ≥ 2 in E2 \ e2P, and B ⊆ T0 ⊆ Y!
        have hBsubY : B ⊆ e.Y := fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hvP => by
          have := card_pos.mpr ⟨v, mem_inter.mpr ⟨hBT0 hv, hvP⟩⟩
          have := hTP_0_of_ge4 h4; omega⟩
        have hhit_ge3 : 3 ≤ (e.e2Y.filter fun ed => y1 ∈ ed ∨ y2 ∈ ed).card := by
          have h1 : 2 ≤ (e.e2Y.filter fun ed => y1 ∈ ed).card := by
            have hsub1 : ((e.E2 \ e.e2P).filter fun ed => y1 ∈ ed ∧ ed ⊆ B) ⊆ e.e2Y.filter fun ed => y1 ∈ ed := fun ed hed => by
              have hf := mem_filter.mp hed
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hf.1).1, hf.2.2.trans hBsubY⟩, hf.2.1⟩
            have := hBmin2 y1 hy1B; have := card_le_card hsub1; omega
          have h2 : 2 ≤ (e.e2Y.filter fun ed => y2 ∈ ed).card := by
            have hsub2 : ((e.E2 \ e.e2P).filter fun ed => y2 ∈ ed ∧ ed ⊆ B) ⊆ e.e2Y.filter fun ed => y2 ∈ ed := fun ed hed => by
              have hf := mem_filter.mp hed
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hf.1).1, hf.2.2.trans hBsubY⟩, hf.2.1⟩
            have := hBmin2 y2 hy2B; have := card_le_card hsub2; omega
          have hinter : ((e.e2Y.filter fun ed => y1 ∈ ed) ∩ (e.e2Y.filter fun ed => y2 ∈ ed)).card ≤ 1 := by
            have hsubi : (e.e2Y.filter fun ed => y1 ∈ ed) ∩ (e.e2Y.filter fun ed => y2 ∈ ed) ⊆ {edY} := fun ed hed => by
              have hf1 := mem_filter.mp (mem_inter.mp hed).1
              have hf2 := mem_filter.mp (mem_inter.mp hed).2
              exact mem_singleton.mpr (e.pair_eq_of_mem_E2 (mem_filter.mp hf1.1).1 hf1.2 hf2.2 hy12)
            exact (card_le_card hsubi).trans (by simp)
          have hun := card_union_add_card_inter (e.e2Y.filter fun ed => y1 ∈ ed) (e.e2Y.filter fun ed => y2 ∈ ed)
          have heq : (e.e2Y.filter fun ed => y1 ∈ ed) ∪ (e.e2Y.filter fun ed => y2 ∈ ed) =
              e.e2Y.filter fun ed => y1 ∈ ed ∨ y2 ∈ ed := by
            ext ed; simp only [mem_union, mem_filter]; tauto
          rw [heq] at hun; omega
        have hrem_sub : ((e.E2 \ E_used).filter fun ed => ed ⊆ T') ⊆
            e.e2Y \ (e.e2Y.filter fun ed => y1 ∈ ed ∨ y2 ∈ ed) := fun ed hed => by
          have hf := mem_filter.mp hed
          have hedY' : ed ∈ e.e2Y := mem_filter.mpr ⟨(mem_sdiff.mp hf.1).1, hf.2.trans hT'_sub_Y⟩
          refine mem_sdiff.mpr ⟨hedY', fun hhit => ?_⟩
          rcases (mem_filter.mp hhit).2 with h1 | h2
          · exact hy1_nT' (hf.2 h1)
          · exact hy2_nT' (hf.2 h2)
        have hsdiff := card_sdiff_of_subset (filter_subset (fun ed => y1 ∈ ed ∨ y2 ∈ ed) e.e2Y)
        have hle := card_le_card hrem_sub
        omega
      · -- e.e2Y.card = 3! Every y ∈ T' \ e.P has y ≠ y1, y ≠ y2, d2 y = 6, so ≥ 2 edges in e2Y.erase edY (card 2)!
        -- Hence (T' \ e.P).card ≤ 1! And e.e2P ⊆ E_used, so acyclic_of_indep_plus_one (I := e.P) closes!
        have hpY3 : e.e2Y.card = 3 := by omega
        refine acyclic_of_indep_plus_one (I := e.P) (fun ed hed => (mem_filter.mp (mem_sdiff.mp hed).1).2) ?_ ?_
        · intro ed hed hsubP
          exact (mem_sdiff.mp hed).2 (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp hed).1, hsubP⟩))
        · by_contra hgt1
          have h2 : 2 ≤ (T' \ e.P).card := by omega
          obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq h2
          obtain ⟨z1, z2, hz12, hs2eq⟩ := card_eq_two.mp hs2c
          have hz1m : z1 ∈ T' \ e.P := hs2sub (hs2eq ▸ by simp)
          have hz2m : z2 ∈ T' \ e.P := hs2sub (hs2eq ▸ by simp)
          have hz1Y : z1 ∈ e.Y := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz1m).2⟩
          have hz2Y : z2 ∈ e.Y := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz2m).2⟩
          have hz1_d6 : e.d2 z1 = 6 := by
            have h6 := (mem_filter.mp (mem_sdiff.mp hz1m).1).2
            have hle6 : e.d2 z1 ≤ 6 := by
              have : ¬ 7 ≤ e.d2 z1 := fun h => (mem_sdiff.mp hz1m).2 (mem_filter.mpr ⟨mem_univ _, h⟩); omega
            omega
          have hz2_d6 : e.d2 z2 = 6 := by
            have h6 := (mem_filter.mp (mem_sdiff.mp hz2m).1).2
            have hle6 : e.d2 z2 ≤ 6 := by
              have : ¬ 7 ≤ e.d2 z2 := fun h => (mem_sdiff.mp hz2m).2 (mem_filter.mpr ⟨mem_univ _, h⟩); omega
            omega
          have hz1_ned : z1 ∉ edY := fun h => by
            rcases mem_insert.mp h with rfl | h
            · exact hy1_nT' (mem_sdiff.mp hz1m).1
            · exact hy2_nT' (mem_singleton.mp h ▸ (mem_sdiff.mp hz1m).1)
          have hz2_ned : z2 ∉ edY := fun h => by
            rcases mem_insert.mp h with rfl | h
            · exact hy1_nT' (mem_sdiff.mp hz2m).1
            · exact hy2_nT' (mem_singleton.mp h ▸ (mem_sdiff.mp hz2m).1)
          let R2 := e.e2Y.erase edY
          have hR2 : R2.card = 2 := by
            have h := card_erase_add_one (show edY ∈ e.e2Y from hedY_mem); dsimp only [R2]; omega
          have hd1 : 2 ≤ (R2.filter fun ed => z1 ∈ ed).card := by
            have hsub1 : e.e2Y.filter (fun ed => z1 ∈ ed) ⊆ R2.filter (fun ed => z1 ∈ ed) := fun ed hed => by
              have hf := mem_filter.mp hed
              exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun heq => hz1_ned (heq ▸ hf.2), hf.1⟩, hf.2⟩
            exact (e.deg_e2Y_ge2_of_d2_6 hP4 hz1Y hz1_d6).trans (card_le_card hsub1)
          have hd2 : 2 ≤ (R2.filter fun ed => z2 ∈ ed).card := by
            have hsub2 : e.e2Y.filter (fun ed => z2 ∈ ed) ⊆ R2.filter (fun ed => z2 ∈ ed) := fun ed hed => by
              have hf := mem_filter.mp hed
              exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun heq => hz2_ned (heq ▸ hf.2), hf.1⟩, hf.2⟩
            exact (e.deg_e2Y_ge2_of_d2_6 hP4 hz2Y hz2_d6).trans (card_le_card hsub2)
          have hinter : ((R2.filter fun ed => z1 ∈ ed) ∩ (R2.filter fun ed => z2 ∈ ed)).card ≤ 1 := by
            have hsubi : (R2.filter fun ed => z1 ∈ ed) ∩ (R2.filter fun ed => z2 ∈ ed) ⊆ {{z1, z2}} := fun ed hed => by
              have hf1 := mem_filter.mp (mem_inter.mp hed).1
              have hf2 := mem_filter.mp (mem_inter.mp hed).2
              exact mem_singleton.mpr (e.pair_eq_of_mem_E2 (mem_filter.mp (mem_erase.mp hf1.1).2).1 hf1.2 hf2.2 hz12)
            exact (card_le_card hsubi).trans (by simp)
          have hun := card_union_add_card_inter (R2.filter fun ed => z1 ∈ ed) (R2.filter fun ed => z2 ∈ ed)
          have hun_le : ((R2.filter fun ed => z1 ∈ ed) ∪ (R2.filter fun ed => z2 ∈ ed)).card ≤ R2.card :=
            card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
          omega

private lemma d2_eq_E2_filter (e : H2Env) (v : Fin 13) :
    (e.E2.filter fun x => v ∈ x).card = e.d2 v := by
  dsimp only [E2, d2]; congr 1; ext x; simp only [mem_filter]; tauto

private lemma dbig_cases (e : H2Env) (v : Fin 13) :
    (e.d2 v ≤ 12) ∧ (e.d2 v ≠ 11) ∧
    (e.d2 v = 7 → e.dbig v = 2) ∧ (e.d2 v = 8 → e.dbig v = 2) ∧
    (e.d2 v = 9 → e.dbig v = 1) ∧ (e.d2 v = 10 → e.dbig v = 1) ∧
    (e.d2 v = 12 → e.dbig v = 0) := by
  have h := e.deg_identity v; have hd := e.dbig_of_d2 v; dsimp only [dbig]
  refine ⟨by omega, hd.2.2.2.2.1, fun h7 => by have := hd.1 h7; omega,
    fun h8 => by have := hd.2.1 h8; omega, fun h9 => by have := hd.2.2.1 h9; omega,
    fun h10 => by have := hd.2.2.2.1 h10; omega, fun h12 => by have := hd.2.2.2.2.2.1 h12; omega⟩

private lemma count_S_ge12_le1 (e : H2Env) (hn3 : e.n3 = 7) :
    (Finset.univ.filter fun c : Fin 7 => 12 ≤ (e.S c).card).card ≤ 1 := by
  obtain ⟨hSc, ha2, hsum_a, hsum_b, hpos, _, _⟩ := e.c3_props
  let a : Fin 7 → ℕ := fun c => (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 4).card
  let b : Fin 7 → ℕ := fun c => (e.L3.attach.filter fun A => e.c3 A = c ∧ A.1.card = 3).card
  let G := Finset.univ.filter fun c : Fin 7 => 12 ≤ (e.S c).card
  have hge4 : ∀ c ∈ G, 4 ≤ a c + b c := fun c hc => by
    have h12 := (mem_filter.mp hc).2
    have h1 : (e.S c).card = 4 * a c + 3 * b c := hSc c
    have h2 : a c ≤ 2 := ha2 c; omega
  have htot : ∑ c : Fin 7, (a c + b c) = 12 := by
    rw [sum_add_distrib, show ∑ c : Fin 7, a c = 5 from hsum_a, show ∑ c : Fin 7, b c = e.n3 from hsum_b, hn3]
  have hlb : 4 * G.card + (7 - G.card) ≤ ∑ c : Fin 7, (a c + b c) := by
    have hsplit := sum_sdiff (subset_univ G) (f := fun c => a c + b c)
    have h1 : 4 * G.card ≤ ∑ c ∈ G, (a c + b c) := by
      calc 4 * G.card = ∑ _c ∈ G, 4 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum hge4
    have h2 : (Finset.univ \ G).card ≤ ∑ c ∈ Finset.univ \ G, (a c + b c) := by
      calc (Finset.univ \ G).card = ∑ _c ∈ Finset.univ \ G, 1 := by simp
        _ ≤ _ := sum_le_sum fun c _ => hpos c
    have hcs : (Finset.univ \ G).card = 7 - G.card := by
      rw [card_sdiff_of_subset (subset_univ G), card_univ, Fintype.card_fin]
    omega
  change G.card ≤ 1; omega

private lemma sum_dbig_P_ge6 (e : H2Env) (hP4 : e.P.card = 4) (hn3 : e.n3 = 7) :
    6 ≤ ∑ u ∈ e.P, e.dbig u := by
  have hpc := e.pair_count_identity
  have he2P := e.e2P_le_choose2
  rw [hP4, hn3] at hpc; rw [hP4] at he2P
  have hsum_le5 : ∑ u ∈ e.P, (e.d2 u - 7) ≤ 5 := by omega
  have hpt : ∀ u ∈ e.P, 2 * (2 - e.dbig u) ≤ e.d2 u - 7 ∧ e.dbig u ≤ 2 := fun u hu => by
    have h7 : 7 ≤ e.d2 u := (mem_filter.mp hu).2
    have hd := e.dbig_cases u
    have hle12 : e.d2 u ≤ 12 := hd.1
    have hne11 : e.d2 u ≠ 11 := hd.2.1
    by_cases h7' : e.d2 u = 7; · have := hd.2.2.1 h7'; omega
    by_cases h8' : e.d2 u = 8; · have := hd.2.2.2.1 h8'; omega
    by_cases h9' : e.d2 u = 9; · have := hd.2.2.2.2.1 h9'; omega
    by_cases h10' : e.d2 u = 10; · have := hd.2.2.2.2.2.1 h10'; omega
    have h12' : e.d2 u = 12 := by omega
    have := hd.2.2.2.2.2.2 h12'; omega
  have hsum2 : ∑ u ∈ e.P, 2 * (2 - e.dbig u) ≤ ∑ u ∈ e.P, (e.d2 u - 7) :=
    sum_le_sum fun u hu => (hpt u hu).1
  have hadd : ∑ u ∈ e.P, (2 - e.dbig u) + ∑ u ∈ e.P, e.dbig u = 8 := by
    rw [← sum_add_distrib]
    calc ∑ u ∈ e.P, (2 - e.dbig u + e.dbig u) = ∑ _u ∈ e.P, 2 :=
          sum_congr rfl fun u hu => by have := (hpt u hu).2; omega
      _ = 8 := by simp [hP4]
  rw [← mul_sum] at hsum2; omega

private def N2Y (e : H2Env) (v : Fin 13) : Finset (Fin 13) :=
  e.Y.filter fun y => ({v, y} : Finset (Fin 13)) ∈ e.E2

private lemma card_N2Y (e : H2Env) {v : Fin 13} (hv : v ∈ e.P) :
    (e.N2Y v).card = e.d2 v - (e.e2P.filter fun x => v ∈ x).card := by
  have hE2Y_eq : (e.N2Y v).card = (e.E2.filter fun x => v ∈ x ∧ (x ∩ e.Y).Nonempty).card := by
    refine card_bij (fun y _ => ({v, y} : Finset (Fin 13))) ?_ ?_ ?_
    · intro y hy; have hf := mem_filter.mp hy
      exact mem_filter.mpr ⟨hf.2, by simp, ⟨y, mem_inter.mpr ⟨by simp, hf.1⟩⟩⟩
    · intro y1 hy1 y2 hy2 heq
      have hne1 : v ≠ y1 := fun h => (mem_sdiff.mp (mem_filter.mp hy1).1).2 (h ▸ hv)
      have hm : y1 ∈ ({v, y2} : Finset (Fin 13)) := heq ▸ by simp
      rcases mem_insert.mp hm with h | h; exact absurd h.symm hne1; exact mem_singleton.mp h
    · intro x hx; have hf := mem_filter.mp hx
      obtain ⟨y, hy⟩ := hf.2.2
      have hvy : v ≠ y := fun h => (mem_sdiff.mp (mem_inter.mp hy).2).2 (h ▸ hv)
      have hxeq := e.pair_eq_of_mem_E2 hf.1 hf.2.1 (mem_inter.mp hy).1 hvy
      exact ⟨y, mem_filter.mpr ⟨(mem_inter.mp hy).2, hxeq ▸ hf.1⟩, hxeq.symm⟩
  have hdisj : Disjoint (e.E2.filter fun x => v ∈ x ∧ (x ∩ e.Y).Nonempty) (e.e2P.filter fun x => v ∈ x) :=
    disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨y, hy⟩ := (mem_filter.mp h1).2.2
      exact (mem_sdiff.mp (mem_inter.mp hy).2).2 ((mem_filter.mp (mem_filter.mp h2).1).2 (mem_inter.mp hy).1)
  have hun : (e.E2.filter fun x => v ∈ x ∧ (x ∩ e.Y).Nonempty) ∪ (e.e2P.filter fun x => v ∈ x) =
      e.E2.filter fun x => v ∈ x := by
    ext x; simp only [mem_union, mem_filter, e2P]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨⟨h1, _⟩, h2⟩) <;> exact ⟨h1, h2⟩
    · intro ⟨h1, h2⟩
      by_cases hsub : x ⊆ e.P
      · exact Or.inr ⟨⟨h1, hsub⟩, h2⟩
      · obtain ⟨y, hyx, hynP⟩ := Finset.not_subset.mp hsub
        exact Or.inl ⟨h1, h2, ⟨y, mem_inter.mpr ⟨hyx, mem_sdiff.mpr ⟨mem_univ _, hynP⟩⟩⟩⟩
  have hcard : (e.E2.filter fun x => v ∈ x ∧ (x ∩ e.Y).Nonempty).card + (e.e2P.filter fun x => v ∈ x).card = e.d2 v := by
    rw [← card_union_of_disjoint hdisj, hun]; exact e.d2_eq_E2_filter v
  omega

private lemma card_N2Y_sdiff_S (e : H2Env) {v : Fin 13} (c : Fin 7) :
    (e.N2Y v).card - (e.S c ∩ e.Y).card ≤ (e.N2Y v \ e.S c).card := by
  have hsub : e.N2Y v ∩ e.S c ⊆ e.S c ∩ e.Y := fun y hy =>
    mem_inter.mpr ⟨(mem_inter.mp hy).2, (mem_filter.mp (mem_inter.mp hy).1).1⟩
  have h1 := card_le_card hsub
  have h2 := card_sdiff_add_card_inter (e.N2Y v) (e.S c)
  omega

private lemma finish_P4_cross_and_e2P (e : H2Env) (hP4 : e.P.card = 4) (hpY2 : e.e2Y.card ≤ 2)
    (E_cross : Finset (Finset (Fin 13)))
    (hEcr_sub : E_cross ⊆ e.E2)
    (hEcr_cross : ∀ x ∈ E_cross, ¬ x ⊆ e.P)
    (col_cr col_P : Finset (Fin 13) → Fin 7)
    (hcr_disj : ∀ x ∈ E_cross, ∀ y ∈ E_cross, x ≠ y → col_cr x = col_cr y → Disjoint x y)
    (hcr_S : ∀ x ∈ E_cross, Disjoint (e.S (col_cr x)) x)
    (hP_disj : ∀ x ∈ e.e2P, ∀ y ∈ e.e2P, x ≠ y → col_P x = col_P y → Disjoint x y)
    (hP_S : ∀ x ∈ e.e2P, Disjoint (e.S (col_P x)) x)
    (hcr_P_disj : ∀ x ∈ E_cross, ∀ y ∈ e.e2P, col_cr x = col_P y → Disjoint x y)
    (hdeg_ok : ∀ v ∈ e.P, e.d2 v - (E_cross.filter fun x => v ∈ x).card - (e.e2P.filter fun x => v ∈ x).card ≤ 6) :
    False := by
  let E_used := E_cross ∪ e.e2P
  let col : Finset (Fin 13) → Fin 7 := fun x => if x ∈ E_cross then col_cr x else col_P x
  have hdisj_sets : Disjoint E_cross e.e2P :=
    disjoint_left.mpr fun x h1 h2 => hEcr_cross x h1 (mem_filter.mp h2).2
  refine e.miracle_P4_pY_le2 hP4 hpY2 E_used col
    (union_subset hEcr_sub (filter_subset _ _)) subset_union_right ?_ ?_ ?_
  · intro x hx y hy hxy hcol
    rcases mem_union.mp hx with hx1 | hx2 <;> rcases mem_union.mp hy with hy1 | hy2
    · simp only [col, hx1, hy1, ↓reduceIte] at hcol; exact hcr_disj x hx1 y hy1 hxy hcol
    · have hy1' : y ∉ E_cross := disjoint_right.mp hdisj_sets hy2
      simp only [col, hx1, hy1', ↓reduceIte] at hcol; exact hcr_P_disj x hx1 y hy2 hcol
    · have hx1' : x ∉ E_cross := disjoint_right.mp hdisj_sets hx2
      simp only [col, hx1', hy1, ↓reduceIte] at hcol; exact (hcr_P_disj y hy1 x hx2 hcol.symm).symm
    · have hx1' : x ∉ E_cross := disjoint_right.mp hdisj_sets hx2
      have hy1' : y ∉ E_cross := disjoint_right.mp hdisj_sets hy2
      simp only [col, hx1', hy1', ↓reduceIte] at hcol; exact hP_disj x hx2 y hy2 hxy hcol
  · intro x hx
    rcases mem_union.mp hx with hx1 | hx2
    · simp only [col, hx1, ↓reduceIte]; exact hcr_S x hx1
    · have hx1' : x ∉ E_cross := disjoint_right.mp hdisj_sets hx2
      simp only [col, hx1', ↓reduceIte]; exact hP_S x hx2
  · intro v
    by_cases hvP : v ∈ e.P
    · have hfeq : E_used.filter (fun x => v ∈ x) = (E_cross.filter fun x => v ∈ x) ∪ (e.e2P.filter fun x => v ∈ x) := by
        ext x; simp only [E_used, mem_filter, mem_union]; tauto
      have hfd : Disjoint (E_cross.filter fun x => v ∈ x) (e.e2P.filter fun x => v ∈ x) :=
        disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hdisj_sets (mem_filter.mp h1).1 (mem_filter.mp h2).1
      have hc : (E_used.filter fun x => v ∈ x).card = (E_cross.filter fun x => v ∈ x).card + (e.e2P.filter fun x => v ∈ x).card := by
        rw [hfeq, card_union_of_disjoint hfd]
      have := hdeg_ok v hvP; omega
    · have hle6 : e.d2 v ≤ 6 := by
        have : ¬ 7 ≤ e.d2 v := fun h => hvP (mem_filter.mpr ⟨mem_univ _, h⟩); omega
      omega

private lemma color_e2P_of_K4_minus_e (e : H2Env)
    {v0 v1 v2 v3 : Fin 13}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hPeq : e.P = {v0, v1, v2, v3})
    (hmiss : ({v3, v0} : Finset (Fin 13)) ∉ e.e2P)
    {F0 F1 F2 F3 : Finset (Fin 7)}
    (hF0 : F0 ⊆ e.F v0) (hF1 : F1 ⊆ e.F v1) (hF2 : F2 ⊆ e.F v2) (hF3 : F3 ⊆ e.F v3)
    (hc0 : 5 ≤ F0.card) (hc1 : 5 ≤ F1.card) (hc2 : 5 ≤ F2.card) (hc3 : 4 ≤ F3.card) :
    ∃ col : Finset (Fin 13) → Fin 7,
      (∀ x ∈ e.e2P, ∀ y ∈ e.e2P, x ≠ y → col x = col y → Disjoint x y) ∧
      (∀ x ∈ e.e2P, Disjoint (e.S (col x)) x) ∧
      (∀ x ∈ e.e2P, (v0 ∈ x → col x ∈ F0) ∧ (v1 ∈ x → col x ∈ F1) ∧ (v2 ∈ x → col x ∈ F2) ∧ (v3 ∈ x → col x ∈ F3)) := by
  obtain ⟨c31, c32, e01, e02, e12, h31, h32, h01m, h02m, h12m,
    hn31_32, hne01_31, hne02_32, hne12_31, hne12_32, hne01_02, hne01_12, hne02_12⟩ :=
    color_K4_minus_e_fin7 F0 F1 F2 F3 hc0 hc1 hc2 hc3
  let p31 : Finset (Fin 13) := {v3, v1}
  let p32 : Finset (Fin 13) := {v3, v2}
  let p01 : Finset (Fin 13) := {v0, v1}
  let p02 : Finset (Fin 13) := {v0, v2}
  let p12 : Finset (Fin 13) := {v1, v2}
  let col : Finset (Fin 13) → Fin 7 := fun x =>
    if x = p31 then c31 else if x = p32 then c32 else
    if x = p01 then e01 else if x = p02 then e02 else e12
  have hmem5 : ∀ x ∈ e.e2P, x = p31 ∨ x = p32 ∨ x = p01 ∨ x = p02 ∨ x = p12 := fun x hx => by
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp hx).1).2
    have hsub := (mem_filter.mp hx).2
    have ha : a ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hsub (by simp)
    have hb : b ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hsub (by simp)
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
    all_goals subst ha; subst hb
    all_goals try exact absurd rfl hab
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exfalso; exact hmiss (pair_comm a b ▸ hx)
    · exact Or.inr (Or.inr (Or.inl (pair_comm _ _)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inl (pair_comm _ _)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (pair_comm _ _))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (pair_comm _ _))))
    · exact Or.inr (Or.inl (pair_comm _ _))
    · exfalso; exact hmiss hx
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hne_pair : ∀ a b c d : Fin 13, a ≠ c → a ≠ d → ({a, b} : Finset (Fin 13)) ≠ {c, d} :=
    fun a b c d hac had h => by
      have hm : a ∈ ({c, d} : Finset (Fin 13)) := h ▸ by simp
      simp [hac, had] at hm
  have hc31 : col p31 = c31 := by simp [col]
  have hc32 : col p32 = c32 := by
    have hne : p32 ≠ p31 := by dsimp only [p32, p31]; rw [pair_comm v3 v2]; exact hne_pair v2 v3 v3 v1 h23 h12.symm
    simp [col, hne]
  have hc01 : col p01 = e01 := by
    have h1 : p01 ≠ p31 := hne_pair v0 v1 v3 v1 h03 h01
    have h2 : p01 ≠ p32 := hne_pair v0 v1 v3 v2 h03 h02
    simp [col, h1, h2]
  have hc02 : col p02 = e02 := by
    have h1 : p02 ≠ p31 := hne_pair v0 v2 v3 v1 h03 h01
    have h2 : p02 ≠ p32 := hne_pair v0 v2 v3 v2 h03 h02
    have h3 : p02 ≠ p01 := by dsimp only [p02, p01]; rw [pair_comm v0 v2]; exact hne_pair v2 v0 v0 v1 h02.symm h12.symm
    simp [col, h1, h2, h3]
  have hc12 : col p12 = e12 := by
    have h1 : p12 ≠ p31 := by dsimp only [p12, p31]; rw [pair_comm v1 v2]; exact hne_pair v2 v1 v3 v1 h23 h12.symm
    have h2 : p12 ≠ p32 := hne_pair v1 v2 v3 v2 h13 h12
    have h3 : p12 ≠ p01 := by dsimp only [p12, p01]; rw [pair_comm v1 v2]; exact hne_pair v2 v1 v0 v1 h02.symm h12.symm
    have h4 : p12 ≠ p02 := hne_pair v1 v2 v0 v2 h01.symm h12
    simp [col, h1, h2, h3, h4]
  have hS_pair : ∀ u w : Fin 13, ∀ c : Fin 7, c ∈ e.F u → c ∈ e.F w → Disjoint (e.S c) ({u, w} : Finset (Fin 13)) :=
    fun u w c hu hw => disjoint_right.mpr fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_filter.mp hu).2
      · rw [mem_singleton.mp hz]; exact (mem_filter.mp hw).2
  refine ⟨col, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hcol
    rcases hmem5 x hx with rfl | rfl | rfl | rfl | rfl <;> rcases hmem5 y hy with rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hxy
    all_goals simp only [hc31, hc32, hc01, hc02, hc12] at hcol
    all_goals try exact absurd hcol hn31_32
    all_goals try exact absurd hcol.symm hn31_32
    all_goals try exact absurd hcol hne01_31
    all_goals try exact absurd hcol.symm hne01_31
    all_goals try exact absurd hcol hne02_32
    all_goals try exact absurd hcol.symm hne02_32
    all_goals try exact absurd hcol hne12_31
    all_goals try exact absurd hcol.symm hne12_31
    all_goals try exact absurd hcol hne12_32
    all_goals try exact absurd hcol.symm hne12_32
    all_goals try exact absurd hcol hne01_02
    all_goals try exact absurd hcol.symm hne01_02
    all_goals try exact absurd hcol hne01_12
    all_goals try exact absurd hcol.symm hne01_12
    all_goals try exact absurd hcol hne02_12
    all_goals try exact absurd hcol.symm hne02_12
    · exact disjoint_pair_of_ne h03.symm h23.symm h01.symm h12
    · exact disjoint_pair_of_ne h03.symm h13.symm h02.symm h12.symm
    · exact disjoint_pair_of_ne h03 h02 h13 h12
    · exact disjoint_pair_of_ne h03 h01 h23 h12.symm
  · intro x hx
    rcases hmem5 x hx with rfl | rfl | rfl | rfl | rfl
    · rw [hc31]; exact hS_pair v3 v1 c31 (hF3 (mem_inter.mp h31).1) (hF1 (mem_inter.mp h31).2)
    · rw [hc32]; exact hS_pair v3 v2 c32 (hF3 (mem_inter.mp h32).1) (hF2 (mem_inter.mp h32).2)
    · rw [hc01]; exact hS_pair v0 v1 e01 (hF0 (mem_inter.mp h01m).1) (hF1 (mem_inter.mp h01m).2)
    · rw [hc02]; exact hS_pair v0 v2 e02 (hF0 (mem_inter.mp h02m).1) (hF2 (mem_inter.mp h02m).2)
    · rw [hc12]; exact hS_pair v1 v2 e12 (hF1 (mem_inter.mp h12m).1) (hF2 (mem_inter.mp h12m).2)
  · intro x hx
    rcases hmem5 x hx with rfl | rfl | rfl | rfl | rfl
    · rw [hc31]; refine ⟨fun h => ?_, fun _ => (mem_inter.mp h31).2, fun h => ?_, fun _ => (mem_inter.mp h31).1⟩
      · simp [p31, h03, h01] at h
      · simp [p31, h23, h12.symm] at h
    · rw [hc32]; refine ⟨fun h => ?_, fun h => ?_, fun _ => (mem_inter.mp h32).2, fun _ => (mem_inter.mp h32).1⟩
      · simp [p32, h03, h02] at h
      · simp [p32, h13, h12] at h
    · rw [hc01]; refine ⟨fun _ => (mem_inter.mp h01m).1, fun _ => (mem_inter.mp h01m).2, fun h => ?_, fun h => ?_⟩
      · simp [p01, h02.symm, h12.symm] at h
      · simp [p01, h03.symm, h13.symm] at h
    · rw [hc02]; refine ⟨fun _ => (mem_inter.mp h02m).1, fun h => ?_, fun _ => (mem_inter.mp h02m).2, fun h => ?_⟩
      · simp [p02, h01.symm, h12] at h
      · simp [p02, h03.symm, h23.symm] at h
    · rw [hc12]; refine ⟨fun h => ?_, fun _ => (mem_inter.mp h12m).1, fun _ => (mem_inter.mp h12m).2, fun h => ?_⟩
      · simp [p12, h01, h02] at h
      · simp [p12, h13.symm, h23.symm] at h

private lemma color_e2P_of_leaf1 (e : H2Env)
    {v0 v1 v2 v3 : Fin 13}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hPeq : e.P = {v0, v1, v2, v3})
    (hmiss0 : ({v3, v0} : Finset (Fin 13)) ∉ e.e2P)
    (hmiss1 : ({v3, v1} : Finset (Fin 13)) ∉ e.e2P)
    {F0 F1 F2 F3 : Finset (Fin 7)}
    (hF0 : F0 ⊆ e.F v0) (hF1 : F1 ⊆ e.F v1) (hF2 : F2 ⊆ e.F v2) (hF3 : F3 ⊆ e.F v3)
    (hc0 : 5 ≤ F0.card) (hc1 : 5 ≤ F1.card) (hc2 : 5 ≤ F2.card) (hc3 : 3 ≤ F3.card) :
    ∃ col : Finset (Fin 13) → Fin 7,
      (∀ x ∈ e.e2P, ∀ y ∈ e.e2P, x ≠ y → col x = col y → Disjoint x y) ∧
      (∀ x ∈ e.e2P, Disjoint (e.S (col x)) x) ∧
      (∀ x ∈ e.e2P, (v0 ∈ x → col x ∈ F0) ∧ (v1 ∈ x → col x ∈ F1) ∧ (v2 ∈ x → col x ∈ F2) ∧ (v3 ∈ x → col x ∈ F3)) := by
  have h32_c : 1 ≤ (F3 ∩ F2).card := by have := card_inter_ge_fin7 F3 F2; omega
  have h20_c : 3 ≤ (F2 ∩ F0).card := by have := card_inter_ge_fin7 F2 F0; omega
  have h21_c : 3 ≤ (F2 ∩ F1).card := by have := card_inter_ge_fin7 F2 F1; omega
  have h01_c : 3 ≤ (F0 ∩ F1).card := by have := card_inter_ge_fin7 F0 F1; omega
  obtain ⟨c32, hc32m⟩ := card_pos.mp (by omega : 0 < (F3 ∩ F2).card)
  obtain ⟨e20, he20m, hne20_32⟩ := exists_mem_ne (by omega : 1 < (F2 ∩ F0).card) c32
  have h21_pos : 0 < ((F2 ∩ F1) \ {c32, e20}).card := by
    have := le_card_sdiff {c32, e20} (F2 ∩ F1)
    have : ({c32, e20} : Finset (Fin 7)).card ≤ 2 := card_le_two; omega
  obtain ⟨e21, he21s⟩ := card_pos.mp h21_pos
  have he21m : e21 ∈ F2 ∩ F1 := (mem_sdiff.mp he21s).1
  have hne21_32 : e21 ≠ c32 := fun h => (mem_sdiff.mp he21s).2 (by simp [h])
  have hne21_20 : e21 ≠ e20 := fun h => (mem_sdiff.mp he21s).2 (by simp [h])
  have h01_pos : 0 < ((F0 ∩ F1) \ {e20, e21}).card := by
    have := le_card_sdiff {e20, e21} (F0 ∩ F1)
    have : ({e20, e21} : Finset (Fin 7)).card ≤ 2 := card_le_two; omega
  obtain ⟨e01, he01s⟩ := card_pos.mp h01_pos
  have he01m : e01 ∈ F0 ∩ F1 := (mem_sdiff.mp he01s).1
  have hne01_20 : e01 ≠ e20 := fun h => (mem_sdiff.mp he01s).2 (by simp [h])
  have hne01_21 : e01 ≠ e21 := fun h => (mem_sdiff.mp he01s).2 (by simp [h])
  let p32 : Finset (Fin 13) := {v3, v2}
  let p20 : Finset (Fin 13) := {v2, v0}
  let p21 : Finset (Fin 13) := {v2, v1}
  let p01 : Finset (Fin 13) := {v0, v1}
  let col : Finset (Fin 13) → Fin 7 := fun x =>
    if x = p32 then c32 else if x = p20 then e20 else if x = p21 then e21 else e01
  have hmem4 : ∀ x ∈ e.e2P, x = p32 ∨ x = p20 ∨ x = p21 ∨ x = p01 := fun x hx => by
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp hx).1).2
    have hsub := (mem_filter.mp hx).2
    have ha : a ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hsub (by simp)
    have hb : b ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hsub (by simp)
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
    all_goals subst ha; subst hb
    all_goals try exact absurd rfl hab
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl (pair_comm _ _))
    · exfalso; exact hmiss0 (pair_comm a b ▸ hx)
    · exact Or.inr (Or.inr (Or.inr (pair_comm _ _)))
    · exact Or.inr (Or.inr (Or.inl (pair_comm _ _)))
    · exfalso; exact hmiss1 (pair_comm a b ▸ hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (pair_comm _ _)
    · exfalso; exact hmiss0 hx
    · exfalso; exact hmiss1 hx
    · exact Or.inl rfl
  have hne_pair : ∀ a b c d : Fin 13, a ≠ c → a ≠ d → ({a, b} : Finset (Fin 13)) ≠ {c, d} :=
    fun a b c d hac had h => by
      have hm : a ∈ ({c, d} : Finset (Fin 13)) := h ▸ by simp
      simp [hac, had] at hm
  have hc32 : col p32 = c32 := by simp [col]
  have hc20 : col p20 = e20 := by
    have h1 : p20 ≠ p32 := by dsimp only [p20, p32]; rw [pair_comm v2 v0]; exact hne_pair v0 v2 v3 v2 h03 h02
    simp [col, h1]
  have hc21 : col p21 = e21 := by
    have h1 : p21 ≠ p32 := by dsimp only [p21, p32]; rw [pair_comm v2 v1]; exact hne_pair v1 v2 v3 v2 h13 h12
    have h2 : p21 ≠ p20 := by dsimp only [p21, p20]; rw [pair_comm v2 v1]; exact hne_pair v1 v2 v2 v0 h12 h01.symm
    simp [col, h1, h2]
  have hc01 : col p01 = e01 := by
    have h1 : p01 ≠ p32 := hne_pair v0 v1 v3 v2 h03 h02
    have h2 : p01 ≠ p20 := by dsimp only [p01, p20]; rw [pair_comm v0 v1]; exact hne_pair v1 v0 v2 v0 h12 h01.symm
    have h3 : p01 ≠ p21 := hne_pair v0 v1 v2 v1 h02 h01
    simp [col, h1, h2, h3]
  have hS_pair : ∀ u w : Fin 13, ∀ c : Fin 7, c ∈ e.F u → c ∈ e.F w → Disjoint (e.S c) ({u, w} : Finset (Fin 13)) :=
    fun u w c hu hw => disjoint_right.mpr fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_filter.mp hu).2
      · rw [mem_singleton.mp hz]; exact (mem_filter.mp hw).2
  refine ⟨col, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hcol
    rcases hmem4 x hx with rfl | rfl | rfl | rfl <;> rcases hmem4 y hy with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hxy
    all_goals simp only [hc32, hc20, hc21, hc01] at hcol
    all_goals try exact absurd hcol hne20_32.symm
    all_goals try exact absurd hcol hne20_32
    all_goals try exact absurd hcol hne21_32.symm
    all_goals try exact absurd hcol hne21_32
    all_goals try exact absurd hcol hne21_20.symm
    all_goals try exact absurd hcol hne21_20
    all_goals try exact absurd hcol hne01_20.symm
    all_goals try exact absurd hcol hne01_20
    all_goals try exact absurd hcol hne01_21.symm
    all_goals try exact absurd hcol hne01_21
    · exact disjoint_pair_of_ne h03.symm h13.symm h02.symm h12.symm
    · exact disjoint_pair_of_ne h03 h02 h13 h12
  · intro x hx
    rcases hmem4 x hx with rfl | rfl | rfl | rfl
    · rw [hc32]; exact hS_pair v3 v2 c32 (hF3 (mem_inter.mp hc32m).1) (hF2 (mem_inter.mp hc32m).2)
    · rw [hc20]; exact hS_pair v2 v0 e20 (hF2 (mem_inter.mp he20m).1) (hF0 (mem_inter.mp he20m).2)
    · rw [hc21]; exact hS_pair v2 v1 e21 (hF2 (mem_inter.mp he21m).1) (hF1 (mem_inter.mp he21m).2)
    · rw [hc01]; exact hS_pair v0 v1 e01 (hF0 (mem_inter.mp he01m).1) (hF1 (mem_inter.mp he01m).2)
  · intro x hx
    rcases hmem4 x hx with rfl | rfl | rfl | rfl
    · rw [hc32]; refine ⟨fun h => ?_, fun h => ?_, fun _ => (mem_inter.mp hc32m).2, fun _ => (mem_inter.mp hc32m).1⟩
      · simp [p32, h03, h02] at h
      · simp [p32, h13, h12] at h
    · rw [hc20]; refine ⟨fun _ => (mem_inter.mp he20m).2, fun h => ?_, fun _ => (mem_inter.mp he20m).1, fun h => ?_⟩
      · simp [p20, h12, h01.symm] at h
      · simp [p20, h23.symm, h03.symm] at h
    · rw [hc21]; refine ⟨fun h => ?_, fun _ => (mem_inter.mp he21m).2, fun _ => (mem_inter.mp he21m).1, fun h => ?_⟩
      · simp [p21, h02, h01] at h
      · simp [p21, h23.symm, h13.symm] at h
    · rw [hc01]; refine ⟨fun _ => (mem_inter.mp he01m).1, fun _ => (mem_inter.mp he01m).2, fun h => ?_, fun h => ?_⟩
      · simp [p01, h02.symm, h12.symm] at h
      · simp [p01, h03.symm, h13.symm] at h

private lemma color_e2P_of_two_leaves (e : H2Env)
    {v0 v1 v2 v3 : Fin 13}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hPeq : e.P = {v0, v1, v2, v3})
    (hdeg2 : (e.e2P.filter fun x => v2 ∈ x).card ≤ 1)
    (hdeg3 : (e.e2P.filter fun x => v3 ∈ x).card ≤ 1)
    {F0 F1 F2 F3 : Finset (Fin 7)}
    (hF0 : F0 ⊆ e.F v0) (hF1 : F1 ⊆ e.F v1) (hF2 : F2 ⊆ e.F v2) (hF3 : F3 ⊆ e.F v3)
    (hc0 : 5 ≤ F0.card) (hc1 : 5 ≤ F1.card) (hc2 : 4 ≤ F2.card) (hc3 : 4 ≤ F3.card) :
    ∃ col : Finset (Fin 13) → Fin 7,
      (∀ x ∈ e.e2P, ∀ y ∈ e.e2P, x ≠ y → col x = col y → Disjoint x y) ∧
      (∀ x ∈ e.e2P, Disjoint (e.S (col x)) x) ∧
      (∀ x ∈ e.e2P, (v0 ∈ x → col x ∈ F0) ∧ (v1 ∈ x → col x ∈ F1) ∧ (v2 ∈ x → col x ∈ F2) ∧ (v3 ∈ x → col x ∈ F3)) := by
  have hS_pair : ∀ u w : Fin 13, ∀ c : Fin 7, c ∈ e.F u → c ∈ e.F w → Disjoint (e.S c) ({u, w} : Finset (Fin 13)) :=
    fun u w c hu hw => disjoint_right.mpr fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_filter.mp hu).2
      · rw [mem_singleton.mp hz]; exact (mem_filter.mp hw).2
  have hne_pair : ∀ a b c d : Fin 13, a ≠ c → a ≠ d → ({a, b} : Finset (Fin 13)) ≠ {c, d} :=
    fun a b c d hac had h => by
      have hm : a ∈ ({c, d} : Finset (Fin 13)) := h ▸ by simp
      simp [hac, had] at hm
  have hnot_both : ∀ u : Fin 13, (e.e2P.filter fun x => u ∈ x).card ≤ 1 →
      ∀ x y : Finset (Fin 13), x ∈ e.e2P → y ∈ e.e2P → u ∈ x → u ∈ y → x = y := by
    intro u hle x y hx hy hux huy
    by_contra hxy
    have hsub : ({x, y} : Finset (Finset (Fin 13))) ⊆ e.e2P.filter fun z => u ∈ z := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨hx, hux⟩
      · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨hy, huy⟩
    have := card_le_card hsub; rw [card_pair hxy] at this; omega
  let p23 : Finset (Fin 13) := {v2, v3}
  let p01 : Finset (Fin 13) := {v0, v1}
  let p20 : Finset (Fin 13) := {v2, v0}
  let p21 : Finset (Fin 13) := {v2, v1}
  let p30 : Finset (Fin 13) := {v3, v0}
  let p31 : Finset (Fin 13) := {v3, v1}
  have hmem6 : ∀ x ∈ e.e2P, x = p23 ∨ x = p01 ∨ x = p20 ∨ x = p21 ∨ x = p30 ∨ x = p31 := fun x hx => by
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp hx).1).2
    have hsub := (mem_filter.mp hx).2
    have ha : a ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hsub (by simp)
    have hb : b ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hsub (by simp)
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hab
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl (pair_comm _ _)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pair_comm _ _)))))
    · exact Or.inr (Or.inl (pair_comm _ _))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (pair_comm _ _))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pair_comm _ _)))))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inl (pair_comm _ _)
  by_cases hp23 : p23 ∈ e.e2P
  · have h23_c : 1 ≤ (F2 ∩ F3).card := by have := card_inter_ge_fin7 F2 F3; omega
    have h01_c : 3 ≤ (F0 ∩ F1).card := by have := card_inter_ge_fin7 F0 F1; omega
    obtain ⟨c23, hc23m⟩ := card_pos.mp (by omega : 0 < (F2 ∩ F3).card)
    obtain ⟨c01, hc01m⟩ := card_pos.mp (by omega : 0 < (F0 ∩ F1).card)
    have hmem2 : ∀ x ∈ e.e2P, x = p23 ∨ x = p01 := fun x hx => by
      rcases hmem6 x hx with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact (hne_pair v0 v2 v2 v3 h02 h03) (by dsimp only [p20, p23] at h ⊢; rw [pair_comm v0 v2, ← h]; exact hnot_both v2 hdeg2 x p23 hx hp23 (by rw [h]; simp [p20]) (by simp [p23]))
      · exfalso; exact (hne_pair v1 v2 v2 v3 h12 h13) (by dsimp only [p21, p23] at h ⊢; rw [pair_comm v1 v2, ← h]; exact hnot_both v2 hdeg2 x p23 hx hp23 (by rw [h]; simp [p21]) (by simp [p23]))
      · exfalso; exact (hne_pair v0 v3 v2 v3 h02 h03) (by dsimp only [p30, p23] at h ⊢; rw [pair_comm v0 v3, ← h]; exact hnot_both v3 hdeg3 x p23 hx hp23 (by rw [h]; simp [p30]) (by simp [p23]))
      · exfalso; exact (hne_pair v1 v3 v2 v3 h12 h13) (by dsimp only [p31, p23] at h ⊢; rw [pair_comm v1 v3, ← h]; exact hnot_both v3 hdeg3 x p23 hx hp23 (by rw [h]; simp [p31]) (by simp [p23]))
    let col : Finset (Fin 13) → Fin 7 := fun x => if x = p23 then c23 else c01
    have hc23 : col p23 = c23 := by simp [col]
    have hc01 : col p01 = c01 := by
      have hne : p01 ≠ p23 := hne_pair v0 v1 v2 v3 h02 h03
      simp [col, hne]
    refine ⟨col, ?_, ?_, ?_⟩
    · intro x hx y hy hxy _
      rcases hmem2 x hx with rfl | rfl <;> rcases hmem2 y hy with rfl | rfl
      all_goals try exact absurd rfl hxy
      · exact disjoint_pair_of_ne h02.symm h12.symm h03.symm h13.symm
      · exact disjoint_pair_of_ne h02 h03 h12 h13
    · intro x hx; rcases hmem2 x hx with rfl | rfl
      · rw [hc23]; exact hS_pair v2 v3 c23 (hF2 (mem_inter.mp hc23m).1) (hF3 (mem_inter.mp hc23m).2)
      · rw [hc01]; exact hS_pair v0 v1 c01 (hF0 (mem_inter.mp hc01m).1) (hF1 (mem_inter.mp hc01m).2)
    · intro x hx; rcases hmem2 x hx with rfl | rfl
      · rw [hc23]; refine ⟨fun h => ?_, fun h => ?_, fun _ => (mem_inter.mp hc23m).1, fun _ => (mem_inter.mp hc23m).2⟩
        · simp [p23, h02, h03] at h
        · simp [p23, h12, h13] at h
      · rw [hc01]; refine ⟨fun _ => (mem_inter.mp hc01m).1, fun _ => (mem_inter.mp hc01m).2, fun h => ?_, fun h => ?_⟩
        · simp [p01, h02.symm, h12.symm] at h
        · simp [p01, h03.symm, h13.symm] at h
  · -- p23 ∉ e.e2P! Pick c20 ∈ F2∩F0, c30 ∈ (F3∩F0).erase c20, c21 ∈ F2∩F1, c31 ∈ (F3∩F1).erase c21!
    have h20_c : 2 ≤ (F2 ∩ F0).card := by have := card_inter_ge_fin7 F2 F0; omega
    have h30_c : 2 ≤ (F3 ∩ F0).card := by have := card_inter_ge_fin7 F3 F0; omega
    have h21_c : 2 ≤ (F2 ∩ F1).card := by have := card_inter_ge_fin7 F2 F1; omega
    have h31_c : 2 ≤ (F3 ∩ F1).card := by have := card_inter_ge_fin7 F3 F1; omega
    have h01_c : 3 ≤ (F0 ∩ F1).card := by have := card_inter_ge_fin7 F0 F1; omega
    obtain ⟨c20, hc20m⟩ := card_pos.mp (by omega : 0 < (F2 ∩ F0).card)
    obtain ⟨c30, hc30m, hne30_20⟩ := exists_mem_ne (by omega : 1 < (F3 ∩ F0).card) c20
    obtain ⟨c21, hc21m⟩ := card_pos.mp (by omega : 0 < (F2 ∩ F1).card)
    obtain ⟨c31, hc31m, hne31_21⟩ := exists_mem_ne (by omega : 1 < (F3 ∩ F1).card) c21
    -- At most 1 of {p20, p21} is in e.e2P, and at most 1 of {p30, p31} is in e.e2P!
    let leaf_col : Finset (Fin 13) → Fin 7 := fun x =>
      if x = p20 then c20 else if x = p21 then c21 else if x = p30 then c30 else c31
    let Ledges := e.e2P.filter fun x => v2 ∈ x ∨ v3 ∈ x
    have hLcard : Ledges.card ≤ 2 := by
      have hsub : Ledges ⊆ (e.e2P.filter fun x => v2 ∈ x) ∪ (e.e2P.filter fun x => v3 ∈ x) := fun x hx => by
        have hf := mem_filter.mp hx
        rcases hf.2 with h2 | h3
        · exact mem_union_left _ (mem_filter.mpr ⟨hf.1, h2⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hf.1, h3⟩)
      have := (card_le_card hsub).trans (card_union_le _ _); omega
    let U01 := Ledges.image leaf_col
    have hU01 : U01.card ≤ 2 := card_image_le.trans hLcard
    have h01_pos : 0 < ((F0 ∩ F1) \ U01).card := by have := le_card_sdiff U01 (F0 ∩ F1); omega
    obtain ⟨c01, hc01s⟩ := card_pos.mp h01_pos
    have hc01m : c01 ∈ F0 ∩ F1 := (mem_sdiff.mp hc01s).1
    have hc01_nU : c01 ∉ U01 := (mem_sdiff.mp hc01s).2
    let col : Finset (Fin 13) → Fin 7 := fun x => if x = p01 then c01 else leaf_col x
    have hc01 : col p01 = c01 := by simp [col]
    have hc20 : col p20 = c20 := by
      have h1 : p20 ≠ p01 := hne_pair v2 v0 v0 v1 h02.symm h12.symm
      simp [col, leaf_col, h1]
    have hc21 : col p21 = c21 := by
      have h1 : p21 ≠ p01 := hne_pair v2 v1 v0 v1 h02.symm h12.symm
      have h2 : p21 ≠ p20 := by dsimp only [p21, p20]; rw [pair_comm v2 v1]; exact hne_pair v1 v2 v2 v0 h12 h01.symm
      simp [col, leaf_col, h1, h2]
    have hc30 : col p30 = c30 := by
      have h1 : p30 ≠ p01 := hne_pair v3 v0 v0 v1 h03.symm h13.symm
      have h2 : p30 ≠ p20 := hne_pair v3 v0 v2 v0 h23.symm h03.symm
      have h3 : p30 ≠ p21 := hne_pair v3 v0 v2 v1 h23.symm h13.symm
      simp [col, leaf_col, h1, h2, h3]
    have hc31 : col p31 = c31 := by
      have h1 : p31 ≠ p01 := hne_pair v3 v1 v0 v1 h03.symm h13.symm
      have h2 : p31 ≠ p20 := hne_pair v3 v1 v2 v0 h23.symm h03.symm
      have h3 : p31 ≠ p21 := hne_pair v3 v1 v2 v1 h23.symm h13.symm
      have h4 : p31 ≠ p30 := by dsimp only [p31, p30]; rw [pair_comm v3 v1]; exact hne_pair v1 v3 v3 v0 h13 h01.symm
      simp [col, leaf_col, h1, h2, h3, h4]
    have hmem5 : ∀ x ∈ e.e2P, x = p01 ∨ x = p20 ∨ x = p21 ∨ x = p30 ∨ x = p31 := fun x hx => by
      rcases hmem6 x hx with h | h | h | h | h | h
      · exact absurd (h ▸ hx) hp23
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have hnot01 : ∀ x ∈ Ledges, c01 ≠ leaf_col x := fun x hx h => hc01_nU (h ▸ mem_image_of_mem leaf_col hx)
    have hne_c01_p : ∀ x, x ∈ e.e2P → (v2 ∈ x ∨ v3 ∈ x) → c01 ≠ col x := fun x hx hv h => by
      have hne01 : x ≠ p01 := fun heq => by
        rw [heq] at hv
        rcases hv with h2 | h3
        · simp [p01, h02.symm, h12.symm] at h2
        · simp [p01, h03.symm, h13.symm] at h3
      have : col x = leaf_col x := by simp [col, hne01]
      exact hnot01 x (mem_filter.mpr ⟨hx, hv⟩) (this ▸ h)
    refine ⟨col, ?_, ?_, ?_⟩
    · intro x hx y hy hxy hcol
      rcases hmem5 x hx with rfl | rfl | rfl | rfl | rfl <;> rcases hmem5 y hy with rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hxy
      · exact absurd (hc01 ▸ hcol) (hne_c01_p p20 hy (Or.inl (by simp [p20])))
      · exact absurd (hc01 ▸ hcol) (hne_c01_p p21 hy (Or.inl (by simp [p21])))
      · exact absurd (hc01 ▸ hcol) (hne_c01_p p30 hy (Or.inr (by simp [p30])))
      · exact absurd (hc01 ▸ hcol) (hne_c01_p p31 hy (Or.inr (by simp [p31])))
      · exact absurd (hc01 ▸ hcol.symm) (hne_c01_p p20 hx (Or.inl (by simp [p20])))
      · exact absurd (hnot_both v2 hdeg2 p20 p21 hx hy (by simp [p20]) (by simp [p21])) hxy
      · rw [hc20, hc30] at hcol; exact absurd hcol hne30_20.symm
      · exact disjoint_pair_of_ne h23 h12.symm h03 h01
      · exact absurd (hc01 ▸ hcol.symm) (hne_c01_p p21 hx (Or.inl (by simp [p21])))
      · exact absurd (hnot_both v2 hdeg2 p21 p20 hx hy (by simp [p21]) (by simp [p20])) hxy
      · exact disjoint_pair_of_ne h23 h02.symm h13 h01.symm
      · rw [hc21, hc31] at hcol; exact absurd hcol hne31_21.symm
      · exact absurd (hc01 ▸ hcol.symm) (hne_c01_p p30 hx (Or.inr (by simp [p30])))
      · rw [hc30, hc20] at hcol; exact absurd hcol hne30_20
      · exact disjoint_pair_of_ne h23.symm h13.symm h02 h01
      · exact absurd (hnot_both v3 hdeg3 p30 p31 hx hy (by simp [p30]) (by simp [p31])) hxy
      · exact absurd (hc01 ▸ hcol.symm) (hne_c01_p p31 hx (Or.inr (by simp [p31])))
      · exact disjoint_pair_of_ne h23.symm h03.symm h12 h01.symm
      · rw [hc31, hc21] at hcol; exact absurd hcol hne31_21
      · exact absurd (hnot_both v3 hdeg3 p31 p30 hx hy (by simp [p31]) (by simp [p30])) hxy
    · intro x hx
      rcases hmem5 x hx with rfl | rfl | rfl | rfl | rfl
      · rw [hc01]; exact hS_pair v0 v1 c01 (hF0 (mem_inter.mp hc01m).1) (hF1 (mem_inter.mp hc01m).2)
      · rw [hc20]; exact hS_pair v2 v0 c20 (hF2 (mem_inter.mp hc20m).1) (hF0 (mem_inter.mp hc20m).2)
      · rw [hc21]; exact hS_pair v2 v1 c21 (hF2 (mem_inter.mp hc21m).1) (hF1 (mem_inter.mp hc21m).2)
      · rw [hc30]; exact hS_pair v3 v0 c30 (hF3 (mem_inter.mp hc30m).1) (hF0 (mem_inter.mp hc30m).2)
      · rw [hc31]; exact hS_pair v3 v1 c31 (hF3 (mem_inter.mp hc31m).1) (hF1 (mem_inter.mp hc31m).2)
    · intro x hx
      rcases hmem5 x hx with rfl | rfl | rfl | rfl | rfl
      · rw [hc01]; refine ⟨fun _ => (mem_inter.mp hc01m).1, fun _ => (mem_inter.mp hc01m).2, fun h => ?_, fun h => ?_⟩
        · simp [p01, h02.symm, h12.symm] at h
        · simp [p01, h03.symm, h13.symm] at h
      · rw [hc20]; refine ⟨fun _ => (mem_inter.mp hc20m).2, fun h => ?_, fun _ => (mem_inter.mp hc20m).1, fun h => ?_⟩
        · simp [p20, h12, h01.symm] at h
        · simp [p20, h23.symm, h03.symm] at h
      · rw [hc21]; refine ⟨fun h => ?_, fun _ => (mem_inter.mp hc21m).2, fun _ => (mem_inter.mp hc21m).1, fun h => ?_⟩
        · simp [p21, h02, h01] at h
        · simp [p21, h23.symm, h13.symm] at h
      · rw [hc30]; refine ⟨fun _ => (mem_inter.mp hc30m).2, fun h => ?_, fun h => ?_, fun _ => (mem_inter.mp hc30m).1⟩
        · simp [p30, h13, h01.symm] at h
        · simp [p30, h23, h02.symm] at h
      · rw [hc31]; refine ⟨fun h => ?_, fun _ => (mem_inter.mp hc31m).2, fun h => ?_, fun _ => (mem_inter.mp hc31m).1⟩
        · simp [p31, h03, h01] at h
        · simp [p31, h23, h12.symm] at h

private lemma color_e2P_one_low (e : H2Env)
    {v0 v1 v2 v3 : Fin 13}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hPeq : e.P = {v0, v1, v2, v3})
    {F0 F1 F2 F3 : Finset (Fin 7)}
    (hF0 : F0 ⊆ e.F v0) (hF1 : F1 ⊆ e.F v1) (hF2 : F2 ⊆ e.F v2) (hF3 : F3 ⊆ e.F v3)
    (hc0 : 5 ≤ F0.card) (hc1 : 5 ≤ F1.card) (hc2 : 5 ≤ F2.card)
    (h3ok : (5 ≤ F3.card) ∨ ((e.e2P.filter fun x => v3 ∈ x).card = 0) ∨
      ((e.e2P.filter fun x => v3 ∈ x).card = 1 ∧ 3 ≤ F3.card) ∨
      ((e.e2P.filter fun x => v3 ∈ x).card = 2 ∧ 4 ≤ F3.card) ∨
      (4 ≤ F3.card ∧ ¬ (F0 = F1 ∧ F1 = F2 ∧ (Finset.univ \ F3) ⊆ F0))) :
    ∃ col : Finset (Fin 13) → Fin 7,
      (∀ x ∈ e.e2P, ∀ y ∈ e.e2P, x ≠ y → col x = col y → Disjoint x y) ∧
      (∀ x ∈ e.e2P, Disjoint (e.S (col x)) x) ∧
      (∀ x ∈ e.e2P, (v0 ∈ x → col x ∈ F0) ∧ (v1 ∈ x → col x ∈ F1) ∧ (v2 ∈ x → col x ∈ F2) ∧ (v3 ∈ x → col x ∈ F3)) := by
  have hv3P : v3 ∈ e.P := hPeq.symm ▸ by simp
  rcases h3ok with h5 | hdeg0 | ⟨hdeg1, h3⟩ | ⟨hdeg2, h4⟩ | ⟨h4, hndeg⟩
  · obtain ⟨d0, d1, d2, e01, e02, e12, hd0, hd1, hd2, he01, he02, he12,
      hnd01, hnd02, hnd12, hne01_d0, hne01_d1, hne02_d0, hne02_d2, hne12_d1, hne12_d2,
      hne01_02, hne01_12, hne02_12⟩ := color_K4_fin7_ge5 F0 F1 F2 F3 hc0 hc1 hc2 h5
    exact e.color_e2P_of_K4_tuple h01 h02 h03 h12 h13 h23 hPeq hF0 hF1 hF2 hF3
      hd0 hd1 hd2 he01 he02 he12 hnd01 hnd02 hnd12 hne01_d0 hne01_d1 hne02_d0 hne02_d2
      hne12_d1 hne12_d2 hne01_02 hne01_12 hne02_12
  · have hFv3_5 : 5 ≤ (e.F v3).card := by
      have h1 := e.card_F v3
      have h2 := (e.dbig_of_d2 v3).2.2.2.2.2.2.2 (mem_filter.mp hv3P).2; omega
    obtain ⟨d0, d1, d2, e01, e02, e12, hd0, hd1, hd2, he01, he02, he12,
      hnd01, hnd02, hnd12, hne01_d0, hne01_d1, hne02_d0, hne02_d2, hne12_d1, hne12_d2,
      hne01_02, hne01_12, hne02_12⟩ := color_K4_fin7_ge5 F0 F1 F2 (e.F v3) hc0 hc1 hc2 hFv3_5
    obtain ⟨col, h1, h2, h3m⟩ := e.color_e2P_of_K4_tuple h01 h02 h03 h12 h13 h23 hPeq hF0 hF1 hF2 Subset.rfl
      hd0 hd1 hd2 he01 he02 he12 hnd01 hnd02 hnd12 hne01_d0 hne01_d1 hne02_d0 hne02_d2
      hne12_d1 hne12_d2 hne01_02 hne01_12 hne02_12
    refine ⟨col, h1, h2, fun x hx => ?_⟩
    have hm := h3m x hx
    refine ⟨hm.1, hm.2.1, hm.2.2.1, fun hv3x => ?_⟩
    have hpos : 0 < (e.e2P.filter fun z => v3 ∈ z).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hv3x⟩⟩
    omega
  · -- deg_in v3 = 1: at least two of {v3, v0}, {v3, v1}, {v3, v2} are NOT in e.e2P!
    have hnot_both : ∀ a b : Fin 13, a ≠ b → ({v3, a} : Finset (Fin 13)) ∈ e.e2P → ({v3, b} : Finset (Fin 13)) ∈ e.e2P → False := by
      intro a b hab ha hb
      have hne : ({v3, a} : Finset (Fin 13)) ≠ {v3, b} := fun h => by
        have hm : a ∈ ({v3, b} : Finset (Fin 13)) := h ▸ by simp
        rcases mem_insert.mp hm with h1 | h1
        · have := (mem_filter.mp (mem_filter.mp ha).1).2; rw [h1, pair_eq_singleton] at this; simp at this
        · exact hab (mem_singleton.mp h1)
      have hsub : ({{v3, a}, {v3, b}} : Finset (Finset (Fin 13))) ⊆ e.e2P.filter fun z => v3 ∈ z := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨ha, by simp⟩
        · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨hb, by simp⟩
      have := card_le_card hsub; rw [card_pair hne] at this; omega
    by_cases hm0 : ({v3, v0} : Finset (Fin 13)) ∈ e.e2P
    · have hnm1 : ({v3, v1} : Finset (Fin 13)) ∉ e.e2P := fun h => hnot_both v0 v1 h01 hm0 h
      have hnm2 : ({v3, v2} : Finset (Fin 13)) ∉ e.e2P := fun h => hnot_both v0 v2 h02 hm0 h
      have hP' : e.P = {v1, v2, v0, v3} := by rw [hPeq]; ext x; simp [or_comm, or_left_comm]
      obtain ⟨col, h1, h2, h3m⟩ := e.color_e2P_of_leaf1 h12 h01.symm h13 h02.symm h23 h03 hP' hnm1 hnm2
        hF1 hF2 hF0 hF3 hc1 hc2 hc0 h3
      exact ⟨col, h1, h2, fun x hx => ⟨(h3m x hx).2.2.1, (h3m x hx).1, (h3m x hx).2.1, (h3m x hx).2.2.2⟩⟩
    · by_cases hm1 : ({v3, v1} : Finset (Fin 13)) ∈ e.e2P
      · have hnm2 : ({v3, v2} : Finset (Fin 13)) ∉ e.e2P := fun h => hnot_both v1 v2 h12 hm1 h
        have hP' : e.P = {v0, v2, v1, v3} := by rw [hPeq]; ext x; simp [or_comm, or_left_comm]
        obtain ⟨col, h1, h2, h3m⟩ := e.color_e2P_of_leaf1 h02 h01 h03 h12.symm h23 h13 hP' hm0 hnm2
          hF0 hF2 hF1 hF3 hc0 hc2 hc1 h3
        exact ⟨col, h1, h2, fun x hx => ⟨(h3m x hx).1, (h3m x hx).2.2.1, (h3m x hx).2.1, (h3m x hx).2.2.2⟩⟩
      · exact e.color_e2P_of_leaf1 h01 h02 h03 h12 h13 h23 hPeq hm0 hm1 hF0 hF1 hF2 hF3 hc0 hc1 hc2 h3
  · -- deg_in v3 = 2: at least one of {v3, v0}, {v3, v1}, {v3, v2} is NOT in e.e2P!
    by_cases hm0 : ({v3, v0} : Finset (Fin 13)) ∉ e.e2P
    · exact e.color_e2P_of_K4_minus_e h01 h02 h03 h12 h13 h23 hPeq hm0 hF0 hF1 hF2 hF3 hc0 hc1 hc2 h4
    · push Not at hm0
      by_cases hm1 : ({v3, v1} : Finset (Fin 13)) ∉ e.e2P
      · have hP' : e.P = {v1, v0, v2, v3} := by rw [hPeq]; ext x; simp [or_comm, or_left_comm]
        obtain ⟨col, h1, h2, h3m⟩ := e.color_e2P_of_K4_minus_e h01.symm h12 h13 h02 h03 h23 hP' hm1
          hF1 hF0 hF2 hF3 hc1 hc0 hc2 h4
        exact ⟨col, h1, h2, fun x hx => ⟨(h3m x hx).2.1, (h3m x hx).1, (h3m x hx).2.2.1, (h3m x hx).2.2.2⟩⟩
      · push Not at hm1
        have hm2 : ({v3, v2} : Finset (Fin 13)) ∉ e.e2P := fun hm2 => by
          have hne01 : ({v3, v0} : Finset (Fin 13)) ≠ {v3, v1} := fun h => by
            have hm : v0 ∈ ({v3, v1} : Finset (Fin 13)) := h ▸ by simp
            simp [h03, h01] at hm
          have hne02 : ({v3, v0} : Finset (Fin 13)) ≠ {v3, v2} := fun h => by
            have hm : v0 ∈ ({v3, v2} : Finset (Fin 13)) := h ▸ by simp
            simp [h03, h02] at hm
          have hne12 : ({v3, v1} : Finset (Fin 13)) ≠ {v3, v2} := fun h => by
            have hm : v1 ∈ ({v3, v2} : Finset (Fin 13)) := h ▸ by simp
            simp [h13, h12] at hm
          have hsub : ({{v3, v0}, {v3, v1}, {v3, v2}} : Finset (Finset (Fin 13))) ⊆ e.e2P.filter fun z => v3 ∈ z := fun z hz => by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by simp⟩
          have hc3 : ({{v3, v0}, {v3, v1}, {v3, v2}} : Finset (Finset (Fin 13))).card = 3 := by
            rw [card_insert_of_notMem (by simp [hne01, hne02]), card_pair hne12]
          have := card_le_card hsub; omega
        have hP' : e.P = {v2, v0, v1, v3} := by rw [hPeq]; ext x; simp [or_comm, or_left_comm]
        obtain ⟨col, h1, h2, h3m⟩ := e.color_e2P_of_K4_minus_e h02.symm h12.symm h23 h01 h03 h13 hP' hm2
          hF2 hF0 hF1 hF3 hc2 hc0 hc1 h4
        exact ⟨col, h1, h2, fun x hx => ⟨(h3m x hx).2.1, (h3m x hx).2.2.1, (h3m x hx).1, (h3m x hx).2.2.2⟩⟩
  · obtain ⟨d0, d1, d2, e01, e02, e12, hd0, hd1, hd2, he01, he02, he12,
      hnd01, hnd02, hnd12, hne01_d0, hne01_d1, hne02_d0, hne02_d2, hne12_d1, hne12_d2,
      hne01_02, hne01_12, hne02_12⟩ := color_K4_fin7 F0 F1 F2 F3 hc0 hc1 hc2 h4 hndeg
    exact e.color_e2P_of_K4_tuple h01 h02 h03 h12 h13 h23 hPeq hF0 hF1 hF2 hF3
      hd0 hd1 hd2 he01 he02 he12 hnd01 hnd02 hnd12 hne01_d0 hne01_d1 hne02_d0 hne02_d2
      hne12_d1 hne12_d2 hne01_02 hne01_12 hne02_12

private lemma solve_P4_need2 (e : H2Env) (hP4 : e.P.card = 4) (hn3_7 : e.n3 = 7) (hpY2 : e.e2Y.card ≤ 2)
    {v0 v1 v2 v3 : Fin 13}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hPeq : e.P = {v0, v1, v2, v3})
    (hd_other : ∀ u ∈ ({v0, v1, v2} : Finset (Fin 13)), e.d2 u - (e.e2P.filter fun x => u ∈ x).card ≤ 6)
    (hN8 : (e.N2Y v3).card = 8)
    (hdeg_le : (e.e2P.filter fun x => v3 ∈ x).card ≤ 3)
    (hsum_SY_F3 : ∑ c ∈ e.F v3, (e.S c ∩ e.Y).card + (9 - (e.N2Y v3).card) ≤ 35) : False := by
  have hv0P : v0 ∈ e.P := hPeq.symm ▸ by simp
  have hv1P : v1 ∈ e.P := hPeq.symm ▸ by simp
  have hv2P : v2 ∈ e.P := hPeq.symm ▸ by simp
  have hv3P : v3 ∈ e.P := hPeq.symm ▸ by simp
  have hF5 : ∀ u ∈ e.P, 5 ≤ (e.F u).card := fun u hu => by
    have h1 := e.card_F u
    have h2 := (e.dbig_of_d2 u).2.2.2.2.2.2.2 (mem_filter.mp hu).2; omega
  have hN3_eq : (e.N2Y v3).card = e.d2 v3 - (e.e2P.filter fun x => v3 ∈ x).card := e.card_N2Y hv3P
  have hS_cross : ∀ v y : Fin 13, ∀ c : Fin 7, c ∈ e.F v → y ∉ e.S c →
      Disjoint (e.S c) ({v, y} : Finset (Fin 13)) := fun v y c hF hyS =>
    disjoint_right.mpr fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_filter.mp hF).2
      · rw [mem_singleton.mp hz]; exact hyS
  have hnot_subP : ∀ v y : Fin 13, y ∈ e.Y → ¬ ({v, y} : Finset (Fin 13)) ⊆ e.P := fun v y hyY hsub =>
    (mem_sdiff.mp hyY).2 (hsub (by simp))
  have hs : ∑ c ∈ e.F v3, (e.S c ∩ e.Y).card ≤ 34 := by rw [hN8] at hsum_SY_F3; omega
  have hex_c1 : ∃ c1 ∈ e.F v3, (e.S c1 ∩ e.Y).card ≤ 6 := by
    by_contra hno; push Not at hno
    have hlb : 7 * (e.F v3).card ≤ ∑ c ∈ e.F v3, (e.S c ∩ e.Y).card := by
      calc 7 * (e.F v3).card = ∑ _c ∈ e.F v3, 7 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => by have := hno c hc; omega
    have := hF5 v3 hv3P; omega
  obtain ⟨c1, hc1F, hc1S⟩ := hex_c1
  have hex_c2 : ∃ c2 ∈ (e.F v3).erase c1, (e.S c2 ∩ e.Y).card ≤ 7 := by
    have hbad3 := e.count_S_ge8_le3 hn3_7
    let B := Finset.univ.filter fun c : Fin 7 => 8 ≤ (e.S c).card
    have hpos : 0 < (((e.F v3).erase c1) \ B).card := by
      have := le_card_sdiff B ((e.F v3).erase c1)
      have her := card_erase_add_one hc1F
      have := hF5 v3 hv3P; dsimp only [B] at *; omega
    obtain ⟨c2, hc2s⟩ := card_pos.mp hpos
    have hc2e := (mem_sdiff.mp hc2s).1
    have hlt8 : (e.S c2).card ≤ 7 := by
      have : ¬ 8 ≤ (e.S c2).card := fun h => (mem_sdiff.mp hc2s).2 (mem_filter.mpr ⟨mem_univ _, h⟩); omega
    have hle : (e.S c2 ∩ e.Y).card ≤ (e.S c2).card := card_le_card inter_subset_left
    exact ⟨c2, hc2e, by omega⟩
  obtain ⟨c2, hc2e, hc2S⟩ := hex_c2
  have hc21 : c2 ≠ c1 := (mem_erase.mp hc2e).1
  have hc2F : c2 ∈ e.F v3 := (mem_erase.mp hc2e).2
  have hpos2 : 0 < (e.N2Y v3 \ e.S c2).card := by have := e.card_N2Y_sdiff_S (v := v3) c2; omega
  have hpos1 : 2 ≤ (e.N2Y v3 \ e.S c1).card := by have := e.card_N2Y_sdiff_S (v := v3) c1; omega
  obtain ⟨y2, hy2s⟩ := card_pos.mp hpos2
  obtain ⟨y1, hy1s, hy12⟩ := exists_mem_ne (by omega : 1 < (e.N2Y v3 \ e.S c1).card) y2
  have hy1Y : y1 ∈ e.Y := (mem_filter.mp (mem_sdiff.mp hy1s).1).1
  have hy2Y : y2 ∈ e.Y := (mem_filter.mp (mem_sdiff.mp hy2s).1).1
  have hy1E : ({v3, y1} : Finset (Fin 13)) ∈ e.E2 := (mem_filter.mp (mem_sdiff.mp hy1s).1).2
  have hy2E : ({v3, y2} : Finset (Fin 13)) ∈ e.E2 := (mem_filter.mp (mem_sdiff.mp hy2s).1).2
  have hne_cr : ({v3, y1} : Finset (Fin 13)) ≠ {v3, y2} := fun h => by
    have hm : y1 ∈ ({v3, y2} : Finset (Fin 13)) := h ▸ by simp
    rcases mem_insert.mp hm with h1 | h1
    · exact (mem_sdiff.mp hy1Y).2 (h1 ▸ hv3P)
    · exact hy12 (mem_singleton.mp h1)
  let F3 := e.F v3 \ {c1, c2}
  have hF3_eq : F3.card = (e.F v3).card - 2 := by
    have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ e.F v3 := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz; exact hc1F; rw [mem_singleton.mp hz]; exact hc2F
    dsimp only [F3]; rw [card_sdiff_of_subset hsub, card_pair hc21.symm]
  have h3ok : (5 ≤ F3.card) ∨ ((e.e2P.filter fun x => v3 ∈ x).card = 0) ∨
      ((e.e2P.filter fun x => v3 ∈ x).card = 1 ∧ 3 ≤ F3.card) ∨
      ((e.e2P.filter fun x => v3 ∈ x).card = 2 ∧ 4 ≤ F3.card) ∨
      (4 ≤ F3.card ∧ ¬ (e.F v0 = e.F v1 ∧ e.F v1 = e.F v2 ∧ (Finset.univ \ F3) ⊆ e.F v0)) := by
    have hd := e.dbig_cases v3; have hdb := e.card_F v3
    by_cases hd0 : (e.e2P.filter fun x => v3 ∈ x).card = 0
    · exact Or.inr (Or.inl hd0)
    · by_cases hd1 : (e.e2P.filter fun x => v3 ∈ x).card = 1
      · have h9 : e.d2 v3 = 9 := by omega
        have := hd.2.2.2.2.1 h9
        exact Or.inr (Or.inr (Or.inl ⟨hd1, by omega⟩))
      · have hd2 : (e.e2P.filter fun x => v3 ∈ x).card = 2 := by
          by_contra hne2; have hd3 : (e.e2P.filter fun x => v3 ∈ x).card = 3 := by omega
          have h11 : e.d2 v3 = 11 := by omega
          exact hd.2.1 h11
        have h10 : e.d2 v3 = 10 := by omega
        have := hd.2.2.2.2.2.1 h10
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hd2, by omega⟩)))
  obtain ⟨col_P, hP_disj, hP_S, hP_F⟩ := e.color_e2P_one_low h01 h02 h03 h12 h13 h23 hPeq
    Subset.rfl Subset.rfl Subset.rfl sdiff_subset (hF5 v0 hv0P) (hF5 v1 hv1P) (hF5 v2 hv2P) h3ok
  let E_cross : Finset (Finset (Fin 13)) := {{v3, y1}, {v3, y2}}
  let col_cr : Finset (Fin 13) → Fin 7 := fun x => if x = {v3, y1} then c1 else c2
  refine e.finish_P4_cross_and_e2P hP4 hpY2 E_cross ?_ ?_ col_cr col_P ?_ ?_ hP_disj hP_S ?_ ?_
  · intro x hx; rcases mem_insert.mp hx with rfl | hx; exact hy1E; rw [mem_singleton.mp hx]; exact hy2E
  · intro x hx; rcases mem_insert.mp hx with rfl | hx
    · exact hnot_subP v3 y1 hy1Y
    · rw [mem_singleton.mp hx]; exact hnot_subP v3 y2 hy2Y
  · intro x hx y hy hxy hcol
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact absurd rfl hxy
    · rw [mem_singleton.mp hy] at hcol; simp only [col_cr, ↓reduceIte, hne_cr.symm] at hcol; exact absurd hcol hc21.symm
    · rw [mem_singleton.mp hx] at hcol; simp only [col_cr, ↓reduceIte, hne_cr.symm] at hcol; exact absurd hcol hc21
    · rw [mem_singleton.mp hx, mem_singleton.mp hy] at hxy; exact absurd rfl hxy
  · intro x hx; rcases mem_insert.mp hx with rfl | hx
    · simp only [col_cr, ↓reduceIte]; exact hS_cross v3 y1 c1 hc1F (mem_sdiff.mp hy1s).2
    · rw [mem_singleton.mp hx]; simp only [col_cr, hne_cr.symm, ↓reduceIte]
      exact hS_cross v3 y2 c2 hc2F (mem_sdiff.mp hy2s).2
  · intro x hx y hy hcol
    have hyP := (mem_filter.mp hy).2
    rcases mem_insert.mp hx with rfl | hx
    · simp only [col_cr, ↓reduceIte] at hcol
      exact disjoint_left.mpr fun z hz1 hz2 => by
        rcases mem_insert.mp hz1 with rfl | hz1
        · exact (mem_sdiff.mp ((hP_F y hy).2.2.2 hz2)).2 (by simp [hcol.symm])
        · exact (mem_sdiff.mp hy1Y).2 (mem_singleton.mp hz1 ▸ hyP hz2)
    · rw [mem_singleton.mp hx] at hcol ⊢
      simp only [col_cr, hne_cr.symm, ↓reduceIte] at hcol
      exact disjoint_left.mpr fun z hz1 hz2 => by
        rcases mem_insert.mp hz1 with rfl | hz1
        · exact (mem_sdiff.mp ((hP_F y hy).2.2.2 hz2)).2 (by simp [hcol.symm])
        · exact (mem_sdiff.mp hy2Y).2 (mem_singleton.mp hz1 ▸ hyP hz2)
  · intro v hv; have hvm : v ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hv
    simp only [mem_insert, mem_singleton] at hvm
    rcases hvm with h | h | h | h <;> rw [h]
    · have := hd_other v0 (by simp); omega
    · have := hd_other v1 (by simp); omega
    · have := hd_other v2 (by simp); omega
    · have h2 : 2 ≤ (E_cross.filter fun x => v3 ∈ x).card := by
        have hsub : E_cross ⊆ E_cross.filter fun x => v3 ∈ x := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_filter.mpr ⟨by simp [E_cross], by simp⟩
          · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨by simp [E_cross], by simp⟩
        have := card_le_card hsub; dsimp only [E_cross] at this; rw [card_pair hne_cr] at this; exact this
      omega

set_option maxHeartbeats 800000 in
private lemma solve_P4_need3 (e : H2Env) (hP4 : e.P.card = 4) (hn3_7 : e.n3 = 7) (hpY2 : e.e2Y.card ≤ 2)
    (hsum_le5 : ∑ u ∈ e.P, (e.d2 u - 7) + (6 - e.e2P.card) ≤ 5)
    {v0 v1 v2 v3 : Fin 13}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hPeq : e.P = {v0, v1, v2, v3})
    (hd_other : ∀ u ∈ ({v0, v1, v2} : Finset (Fin 13)), e.d2 u - (e.e2P.filter fun x => u ∈ x).card ≤ 6)
    (hN9 : (e.N2Y v3).card = 9)
    (hdeg_le : (e.e2P.filter fun x => v3 ∈ x).card ≤ 3)
    (hsum_SY_F3 : ∑ c ∈ e.F v3, (e.S c ∩ e.Y).card + (9 - (e.N2Y v3).card) ≤ 35) : False := by
  have hv0P : v0 ∈ e.P := hPeq.symm ▸ by simp
  have hv1P : v1 ∈ e.P := hPeq.symm ▸ by simp
  have hv2P : v2 ∈ e.P := hPeq.symm ▸ by simp
  have hv3P : v3 ∈ e.P := hPeq.symm ▸ by simp
  have hF5 : ∀ u ∈ e.P, 5 ≤ (e.F u).card := fun u hu => by
    have h1 := e.card_F u
    have h2 := (e.dbig_of_d2 u).2.2.2.2.2.2.2 (mem_filter.mp hu).2; omega
  have hN3_eq : (e.N2Y v3).card = e.d2 v3 - (e.e2P.filter fun x => v3 ∈ x).card := e.card_N2Y hv3P
  have hS_cross : ∀ v y : Fin 13, ∀ c : Fin 7, c ∈ e.F v → y ∉ e.S c →
      Disjoint (e.S c) ({v, y} : Finset (Fin 13)) := fun v y c hF hyS =>
    disjoint_right.mpr fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_filter.mp hF).2
      · rw [mem_singleton.mp hz]; exact hyS
  have hnot_subP : ∀ v y : Fin 13, y ∈ e.Y → ¬ ({v, y} : Finset (Fin 13)) ⊆ e.P := fun v y hyY hsub =>
    (mem_sdiff.mp hyY).2 (hsub (by simp))
  have hd := e.dbig_cases v3; have hdb := e.card_F v3
  have hF3_ge6 : 6 ≤ (e.F v3).card := by
    have hge9 : 9 ≤ e.d2 v3 := by omega
    by_cases h9 : e.d2 v3 = 9; · have := hd.2.2.2.2.1 h9; omega
    by_cases h10 : e.d2 v3 = 10; · have := hd.2.2.2.2.2.1 h10; omega
    have h12' : e.d2 v3 = 12 := by have := hd.1; have := hd.2.1; omega
    have := hd.2.2.2.2.2.2 h12'; omega
  have hs : ∑ c ∈ e.F v3, (e.S c ∩ e.Y).card ≤ 35 := by rw [hN9] at hsum_SY_F3; omega
  have hex_c3_triple : ∃ c1 c2 c3 : Fin 7,
      c1 ∈ e.F v3 ∧ c2 ∈ e.F v3 ∧ c3 ∈ e.F v3 ∧
      c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧
      (e.S c1 ∩ e.Y).card ≤ 6 ∧ (e.S c2 ∩ e.Y).card ≤ 7 ∧ (e.S c3 ∩ e.Y).card ≤ 8 ∧
      (e.d2 v3 = 12 → e.F v0 = e.F v1 → e.F v1 = e.F v2 → c3 ∉ e.F v0) := by
    by_cases hspec : e.d2 v3 = 12 ∧ e.F v0 = e.F v1 ∧ e.F v1 = e.F v2
    · obtain ⟨hd3_12, hF01, hF12⟩ := hspec
      have hFv3_7 : (e.F v3).card = 7 := by have := hd.2.2.2.2.2.2 hd3_12; omega
      have hFv3_univ : e.F v3 = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hFv3_7])
      have hsum_d : ∑ u ∈ e.P, (e.d2 u - 7) = 5 := by
        have hle := single_le_sum (f := fun u => e.d2 u - 7) (fun _ _ => Nat.zero_le _) hv3P; omega
      have hd0_7 : e.d2 v0 = 7 := by
        have hsub : ({v0, v3} : Finset (Fin 13)) ⊆ e.P := fun w hw => by
          rcases mem_insert.mp hw with rfl | hw; exact hv0P; rw [mem_singleton.mp hw]; exact hv3P
        have hle := sum_le_sum_of_subset (f := fun u => e.d2 u - 7) hsub
        rw [sum_pair h03] at hle; have := (mem_filter.mp hv0P).2; omega
      have hF0_5 : (e.F v0).card = 5 := by
        have := e.card_F v0; have := (e.dbig_cases v0).2.2.1 hd0_7; omega
      let U0 := Finset.univ \ e.F v0
      have hU0_2 : U0.card = 2 := by
        dsimp only [U0]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hF0_5]
      let B12 := Finset.univ.filter fun c : Fin 7 => 12 ≤ (e.S c).card
      have hB12_le1 := e.count_S_ge12_le1 hn3_7
      have hpos3 : 0 < (U0 \ B12).card := by have := le_card_sdiff B12 U0; dsimp only [B12] at *; omega
      obtain ⟨c3, hc3s⟩ := card_pos.mp hpos3
      have hc3_nF0 : c3 ∉ e.F v0 := (mem_sdiff.mp (mem_sdiff.mp hc3s).1).2
      have hc3_lt12 : (e.S c3).card ≤ 11 := by
        have : ¬ 12 ≤ (e.S c3).card := fun h => (mem_sdiff.mp hc3s).2 (mem_filter.mpr ⟨mem_univ _, h⟩); omega
      have hv0S : v0 ∈ e.S c3 := by by_contra h; exact hc3_nF0 (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hv1S : v1 ∈ e.S c3 := by by_contra h; exact hc3_nF0 (hF01 ▸ mem_filter.mpr ⟨mem_univ _, h⟩)
      have hv2S : v2 ∈ e.S c3 := by by_contra h; exact hc3_nF0 (hF01 ▸ hF12 ▸ mem_filter.mpr ⟨mem_univ _, h⟩)
      have hSc3Y : (e.S c3 ∩ e.Y).card ≤ 8 := by
        have hdisj : Disjoint (e.S c3 ∩ e.Y) ({v0, v1, v2} : Finset (Fin 13)) :=
          disjoint_right.mpr fun z hz hmem => by
            have hY := (mem_inter.mp hmem).2
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> exact (mem_sdiff.mp hY).2 (by assumption)
        have hsub : (e.S c3 ∩ e.Y) ∪ {v0, v1, v2} ⊆ e.S c3 := union_subset inter_subset_left fun z hz => by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have hc3v : ({v0, v1, v2} : Finset (Fin 13)).card = 3 := by
          rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
        have := card_le_card hsub; rw [card_union_of_disjoint hdisj, hc3v] at this; omega
      have hex_c1 : ∃ c1 ∈ Finset.univ.erase c3, (e.S c1 ∩ e.Y).card ≤ 6 := by
        by_contra hno; push Not at hno
        have hlb : 7 * (Finset.univ.erase c3).card ≤ ∑ c ∈ Finset.univ.erase c3, (e.S c ∩ e.Y).card := by
          calc 7 * (Finset.univ.erase c3).card = ∑ _c ∈ Finset.univ.erase c3, 7 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun c hc => by have := hno c hc; omega
        have hle := sum_le_sum_of_subset (f := fun c => (e.S c ∩ e.Y).card) (show Finset.univ.erase c3 ⊆ e.F v3 by rw [hFv3_univ]; exact subset_univ _)
        have h6 : (Finset.univ.erase c3).card = 6 := by
          have := card_erase_add_one (mem_univ c3); rw [card_univ, Fintype.card_fin] at this; omega
        omega
      obtain ⟨c1, hc1e, hc1S⟩ := hex_c1
      have h13c : c1 ≠ c3 := (mem_erase.mp hc1e).1
      let B8 := Finset.univ.filter fun c : Fin 7 => 8 ≤ (e.S c).card
      have hB8 := e.count_S_ge8_le3 hn3_7
      have hpos2 : 0 < ((Finset.univ \ {c1, c3}) \ B8).card := by
        have h1 := le_card_sdiff B8 (Finset.univ \ {c1, c3})
        have h2 : (Finset.univ \ {c1, c3}).card = 5 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair h13c]
        dsimp only [B8] at *; omega
      obtain ⟨c2, hc2s⟩ := card_pos.mp hpos2
      have hc2_n13 : c2 ∉ ({c1, c3} : Finset (Fin 7)) := (mem_sdiff.mp (mem_sdiff.mp hc2s).1).2
      have hc2S : (e.S c2 ∩ e.Y).card ≤ 7 := by
        have hlt : ¬ 8 ≤ (e.S c2).card := fun h => (mem_sdiff.mp hc2s).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        have := card_le_card (inter_subset_left : e.S c2 ∩ e.Y ⊆ e.S c2); omega
      exact ⟨c1, c2, c3, hFv3_univ.symm ▸ mem_univ _, hFv3_univ.symm ▸ mem_univ _, hFv3_univ.symm ▸ mem_univ _,
        fun h => hc2_n13 (by simp [h]), h13c, fun h => hc2_n13 (by simp [h]),
        hc1S, hc2S, hSc3Y, fun _ _ _ => hc3_nF0⟩
    · have hex_c1 : ∃ c1 ∈ e.F v3, (e.S c1 ∩ e.Y).card ≤ 6 := by
        by_contra hno; push Not at hno
        have hlb : 7 * (e.F v3).card ≤ ∑ c ∈ e.F v3, (e.S c ∩ e.Y).card := by
          calc 7 * (e.F v3).card = ∑ _c ∈ e.F v3, 7 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun c hc => by have := hno c hc; omega
        omega
      obtain ⟨c1, hc1F, hc1S⟩ := hex_c1
      let B8 := Finset.univ.filter fun c : Fin 7 => 8 ≤ (e.S c).card
      have hB8 := e.count_S_ge8_le3 hn3_7
      have hpos2 : 0 < (((e.F v3).erase c1) \ B8).card := by
        have := le_card_sdiff B8 ((e.F v3).erase c1); have := card_erase_add_one hc1F; dsimp only [B8] at *; omega
      obtain ⟨c2, hc2s⟩ := card_pos.mp hpos2
      have hc2e := (mem_sdiff.mp hc2s).1
      have hc21 : c2 ≠ c1 := (mem_erase.mp hc2e).1
      have hc2F : c2 ∈ e.F v3 := (mem_erase.mp hc2e).2
      have hc2S : (e.S c2 ∩ e.Y).card ≤ 7 := by
        have hlt : ¬ 8 ≤ (e.S c2).card := fun h => (mem_sdiff.mp hc2s).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        have := card_le_card (inter_subset_left : e.S c2 ∩ e.Y ⊆ e.S c2); omega
      let B9 := Finset.univ.filter fun c : Fin 7 => 9 ≤ (e.S c).card
      have hB9 := e.count_S_ge9_le2 hn3_7
      have hpos3 : 0 < ((e.F v3 \ {c1, c2}) \ B9).card := by
        have h1 := le_card_sdiff B9 (e.F v3 \ {c1, c2})
        have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ e.F v3 := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz; exact hc1F; rw [mem_singleton.mp hz]; exact hc2F
        have h2 : (e.F v3 \ {c1, c2}).card = (e.F v3).card - 2 := by
          rw [card_sdiff_of_subset hsub, card_pair hc21.symm]
        dsimp only [B9] at *; omega
      obtain ⟨c3, hc3s⟩ := card_pos.mp hpos3
      have hc3m := (mem_sdiff.mp hc3s).1
      have hc3F : c3 ∈ e.F v3 := (mem_sdiff.mp hc3m).1
      have hc3_n12 : c3 ∉ ({c1, c2} : Finset (Fin 7)) := (mem_sdiff.mp hc3m).2
      have hc3S : (e.S c3 ∩ e.Y).card ≤ 8 := by
        have hlt : ¬ 9 ≤ (e.S c3).card := fun h => (mem_sdiff.mp hc3s).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        have := card_le_card (inter_subset_left : e.S c3 ∩ e.Y ⊆ e.S c3); omega
      exact ⟨c1, c2, c3, hc1F, hc2F, hc3F, hc21.symm, fun h => hc3_n12 (by simp [h]), fun h => hc3_n12 (by simp [h]),
        hc1S, hc2S, hc3S, fun h12' h01' h12'' => absurd ⟨h12', h01', h12''⟩ hspec⟩
  obtain ⟨c1, c2, c3, hc1F, hc2F, hc3F, hc12, hc13, hc23, hc1S, hc2S, hc3S, hspec_c3⟩ := hex_c3_triple
  have hpos3 : 0 < (e.N2Y v3 \ e.S c3).card := by have := e.card_N2Y_sdiff_S (v := v3) c3; omega
  have hpos2 : 2 ≤ (e.N2Y v3 \ e.S c2).card := by have := e.card_N2Y_sdiff_S (v := v3) c2; omega
  have hpos1 : 3 ≤ (e.N2Y v3 \ e.S c1).card := by have := e.card_N2Y_sdiff_S (v := v3) c1; omega
  obtain ⟨y3, hy3s⟩ := card_pos.mp hpos3
  obtain ⟨y2, hy2s, hy23⟩ := exists_mem_ne (by omega : 1 < (e.N2Y v3 \ e.S c2).card) y3
  have hpos1' : 0 < ((e.N2Y v3 \ e.S c1) \ {y2, y3}).card := by
    have := le_card_sdiff {y2, y3} (e.N2Y v3 \ e.S c1)
    have : ({y2, y3} : Finset (Fin 13)).card ≤ 2 := card_le_two; omega
  obtain ⟨y1, hy1s'⟩ := card_pos.mp hpos1'
  have hy1s : y1 ∈ e.N2Y v3 \ e.S c1 := (mem_sdiff.mp hy1s').1
  have hy12 : y1 ≠ y2 := fun h => (mem_sdiff.mp hy1s').2 (by simp [h])
  have hy13 : y1 ≠ y3 := fun h => (mem_sdiff.mp hy1s').2 (by simp [h])
  have hy1Y : y1 ∈ e.Y := (mem_filter.mp (mem_sdiff.mp hy1s).1).1
  have hy2Y : y2 ∈ e.Y := (mem_filter.mp (mem_sdiff.mp hy2s).1).1
  have hy3Y : y3 ∈ e.Y := (mem_filter.mp (mem_sdiff.mp hy3s).1).1
  have hy1E : ({v3, y1} : Finset (Fin 13)) ∈ e.E2 := (mem_filter.mp (mem_sdiff.mp hy1s).1).2
  have hy2E : ({v3, y2} : Finset (Fin 13)) ∈ e.E2 := (mem_filter.mp (mem_sdiff.mp hy2s).1).2
  have hy3E : ({v3, y3} : Finset (Fin 13)) ∈ e.E2 := (mem_filter.mp (mem_sdiff.mp hy3s).1).2
  have hne_pair_v3 : ∀ a b : Fin 13, a ∈ e.Y → a ≠ b → ({v3, a} : Finset (Fin 13)) ≠ {v3, b} :=
    fun a b haY hab h => by
      have hm : a ∈ ({v3, b} : Finset (Fin 13)) := h ▸ by simp
      rcases mem_insert.mp hm with h1 | h1
      · exact (mem_sdiff.mp haY).2 (h1 ▸ hv3P)
      · exact hab (mem_singleton.mp h1)
  have hne12 : ({v3, y1} : Finset (Fin 13)) ≠ {v3, y2} := hne_pair_v3 y1 y2 hy1Y hy12
  have hne13 : ({v3, y1} : Finset (Fin 13)) ≠ {v3, y3} := hne_pair_v3 y1 y3 hy1Y hy13
  have hne23 : ({v3, y2} : Finset (Fin 13)) ≠ {v3, y3} := hne_pair_v3 y2 y3 hy2Y hy23
  let F3 := e.F v3 \ {c1, c2, c3}
  have hF3_eq : F3.card = (e.F v3).card - 3 := by
    have hsub : ({c1, c2, c3} : Finset (Fin 7)) ⊆ e.F v3 := fun z hz => by
      simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hc3c : ({c1, c2, c3} : Finset (Fin 7)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hc12, hc13]), card_pair hc23]
    dsimp only [F3]; rw [card_sdiff_of_subset hsub, hc3c]
  have h3ok : (5 ≤ F3.card) ∨ ((e.e2P.filter fun x => v3 ∈ x).card = 0) ∨
      ((e.e2P.filter fun x => v3 ∈ x).card = 1 ∧ 3 ≤ F3.card) ∨
      ((e.e2P.filter fun x => v3 ∈ x).card = 2 ∧ 4 ≤ F3.card) ∨
      (4 ≤ F3.card ∧ ¬ (e.F v0 = e.F v1 ∧ e.F v1 = e.F v2 ∧ (Finset.univ \ F3) ⊆ e.F v0)) := by
    by_cases hd0 : (e.e2P.filter fun x => v3 ∈ x).card = 0
    · exact Or.inr (Or.inl hd0)
    · by_cases hd1 : (e.e2P.filter fun x => v3 ∈ x).card = 1
      · have h10 : e.d2 v3 = 10 := by clear * - hN9 hN3_eq hd1; omega
        have hdb1 := hd.2.2.2.2.2.1 h10
        exact Or.inr (Or.inr (Or.inl ⟨hd1, by clear * - hF3_eq hdb hdb1; omega⟩))
      · have hd3 : (e.e2P.filter fun x => v3 ∈ x).card = 3 := by
          by_contra hne3
          have hd2 : (e.e2P.filter fun x => v3 ∈ x).card = 2 := by clear * - hdeg_le hd0 hd1 hne3; omega
          have h11 : e.d2 v3 = 11 := by clear * - hN9 hN3_eq hd2; omega
          exact hd.2.1 h11
        have h12' : e.d2 v3 = 12 := by clear * - hN9 hN3_eq hd3; omega
        have hdb0 := hd.2.2.2.2.2.2 h12'
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear * - hF3_eq hdb hdb0; omega, ?_⟩)))
        rintro ⟨h01', h12'', hsub⟩
        exact hspec_c3 h12' h01' h12'' (hsub (mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_sdiff.mp hm).2 (by simp)⟩))
  obtain ⟨col_P, hP_disj, hP_S, hP_F⟩ := e.color_e2P_one_low h01 h02 h03 h12 h13 h23 hPeq
    Subset.rfl Subset.rfl Subset.rfl sdiff_subset (hF5 v0 hv0P) (hF5 v1 hv1P) (hF5 v2 hv2P) h3ok
  let E_cross : Finset (Finset (Fin 13)) := {{v3, y1}, {v3, y2}, {v3, y3}}
  let col_cr : Finset (Fin 13) → Fin 7 := fun x =>
    if x = {v3, y1} then c1 else if x = {v3, y2} then c2 else c3
  have hcr1 : col_cr {v3, y1} = c1 := by simp [col_cr]
  have hcr2 : col_cr {v3, y2} = c2 := by simp [col_cr, hne12.symm]
  have hcr3 : col_cr {v3, y3} = c3 := by simp [col_cr, hne13.symm, hne23.symm]
  refine e.finish_P4_cross_and_e2P hP4 hpY2 E_cross ?_ ?_ col_cr col_P ?_ ?_ hP_disj hP_S ?_ ?_
  · intro x hx; simp only [E_cross, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro x hx; simp only [E_cross, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hnot_subP v3 y1 hy1Y
    · exact hnot_subP v3 y2 hy2Y
    · exact hnot_subP v3 y3 hy3Y
  · intro x hx y hy hxy hcol
    simp only [E_cross, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals try exact absurd rfl hxy
    all_goals simp only [hcr1, hcr2, hcr3] at hcol
    · exact absurd hcol hc12
    · exact absurd hcol hc13
    · exact absurd hcol.symm hc12
    · exact absurd hcol hc23
    · exact absurd hcol.symm hc13
    · exact absurd hcol.symm hc23
  · intro x hx; simp only [E_cross, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hcr1]; exact hS_cross v3 y1 c1 hc1F (mem_sdiff.mp hy1s).2
    · rw [hcr2]; exact hS_cross v3 y2 c2 hc2F (mem_sdiff.mp hy2s).2
    · rw [hcr3]; exact hS_cross v3 y3 c3 hc3F (mem_sdiff.mp hy3s).2
  · intro x hx y hy hcol
    have hyP := (mem_filter.mp hy).2
    simp only [E_cross, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hcr1] at hcol
      exact disjoint_left.mpr fun z hz1 hz2 => by
        rcases mem_insert.mp hz1 with rfl | hz1
        · exact (mem_sdiff.mp ((hP_F y hy).2.2.2 hz2)).2 (by simp [hcol.symm])
        · exact (mem_sdiff.mp hy1Y).2 (mem_singleton.mp hz1 ▸ hyP hz2)
    · rw [hcr2] at hcol
      exact disjoint_left.mpr fun z hz1 hz2 => by
        rcases mem_insert.mp hz1 with rfl | hz1
        · exact (mem_sdiff.mp ((hP_F y hy).2.2.2 hz2)).2 (by simp [hcol.symm])
        · exact (mem_sdiff.mp hy2Y).2 (mem_singleton.mp hz1 ▸ hyP hz2)
    · rw [hcr3] at hcol
      exact disjoint_left.mpr fun z hz1 hz2 => by
        rcases mem_insert.mp hz1 with rfl | hz1
        · exact (mem_sdiff.mp ((hP_F y hy).2.2.2 hz2)).2 (by simp [hcol.symm])
        · exact (mem_sdiff.mp hy3Y).2 (mem_singleton.mp hz1 ▸ hyP hz2)
  · intro v hv; have hvm : v ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hv
    simp only [mem_insert, mem_singleton] at hvm
    rcases hvm with h | h | h | h <;> rw [h]
    · have h0 := hd_other v0 (by simp); clear * - h0; omega
    · have h1 := hd_other v1 (by simp); clear * - h1; omega
    · have h2 := hd_other v2 (by simp); clear * - h2; omega
    · have h3 : 3 ≤ (E_cross.filter fun x => v3 ∈ x).card := by
        have hsub : E_cross ⊆ E_cross.filter fun x => v3 ∈ x := fun x hx => by
          simp only [E_cross, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by simp [E_cross], by simp⟩
        have hc3 : E_cross.card = 3 := by
          dsimp only [E_cross]; rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
        have hle := card_le_card hsub; clear * - hc3 hle; omega
      clear * - hN9 hN3_eq h3; omega

set_option maxHeartbeats 800000 in
private lemma solve_P4_need_pos (e : H2Env) (hP4 : e.P.card = 4)
    (hex : ∃ v ∈ e.P, 7 ≤ e.d2 v - (e.e2P.filter fun x => v ∈ x).card) : False := by
  have hpc := e.pair_count_identity
  have he2P := e.e2P_le_choose2
  rw [hP4] at hpc he2P
  have hY9 : e.Y.card = 9 := by
    dsimp only [Y]; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hP4]
  have hF5 : ∀ u ∈ e.P, 5 ≤ (e.F u).card := fun u hu => by
    have h1 := e.card_F u
    have h2 := (e.dbig_of_d2 u).2.2.2.2.2.2.2 (mem_filter.mp hu).2; omega
  have hmiss_at : ∀ v ∈ e.P, 3 - (e.e2P.filter fun x => v ∈ x).card ≤ 6 - e.e2P.card ∧
      (e.e2P.filter fun x => v ∈ x).card ≤ 3 := fun v hv => by
    let miss := e.P.powersetCard 2 \ e.e2P
    have hsub : e.e2P ⊆ e.P.powersetCard 2 := fun ed hed =>
      mem_powersetCard.mpr ⟨(mem_filter.mp hed).2, (mem_filter.mp (mem_filter.mp hed).1).2⟩
    have hmc : miss.card = 6 - e.e2P.card := by
      dsimp only [miss]; rw [card_sdiff_of_subset hsub, card_powersetCard, hP4]; rfl
    have hdisj : Disjoint (miss.filter fun x => v ∈ x) (e.e2P.filter fun x => v ∈ x) :=
      disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
    have hun : (miss.filter fun x => v ∈ x) ∪ (e.e2P.filter fun x => v ∈ x) =
        (e.P.powersetCard 2).filter fun x => v ∈ x := by
      ext x; simp only [miss, mem_union, mem_filter, mem_sdiff]
      constructor
      · rintro (⟨⟨hp, _⟩, hvx⟩ | ⟨he, hvx⟩)
        · exact ⟨hp, hvx⟩
        · exact ⟨hsub he, hvx⟩
      · intro ⟨hp, hvx⟩; by_cases h : x ∈ e.e2P; exact Or.inr ⟨h, hvx⟩; exact Or.inl ⟨⟨hp, h⟩, hvx⟩
    have h3 : ((e.P.powersetCard 2).filter fun x => v ∈ x).card = 3 := by
      have hbij : ((e.P.powersetCard 2).filter fun x => v ∈ x).card = (e.P.erase v).card := by
        symm; refine card_bij (fun w _ => ({v, w} : Finset (Fin 13))) ?_ ?_ ?_
        · intro w hw; have he := mem_erase.mp hw
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
            rcases mem_insert.mp hz with rfl | hz; exact hv; rw [mem_singleton.mp hz]; exact he.2,
            card_pair he.1.symm⟩, by simp⟩
        · intro w1 hw1 w2 hw2 heq
          have hne1 : w1 ≠ v := (mem_erase.mp hw1).1
          have hm : w1 ∈ ({v, w2} : Finset (Fin 13)) := heq ▸ by simp
          rcases mem_insert.mp hm with h | h; exact absurd h hne1; exact mem_singleton.mp h
        · intro x hx; have hf := mem_filter.mp hx; have hp := mem_powersetCard.mp hf.1
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hp.2
          rcases mem_insert.mp hf.2 with rfl | hb
          · exact ⟨b, mem_erase.mpr ⟨hab.symm, hp.1 (by simp)⟩, rfl⟩
          · have hvb : v = b := mem_singleton.mp hb
            exact ⟨a, mem_erase.mpr ⟨hvb ▸ hab, hp.1 (by simp)⟩, by rw [hvb, pair_comm]⟩
      have h3' : (e.P.erase v).card = 3 := by have := card_erase_add_one hv; omega
      omega
    have htot : (miss.filter fun x => v ∈ x).card + (e.e2P.filter fun x => v ∈ x).card = 3 := by
      rw [← card_union_of_disjoint hdisj, hun, h3]
    have hle : (miss.filter fun x => v ∈ x).card ≤ miss.card := card_le_card (filter_subset _ _)
    omega
  obtain ⟨v_ex, hv_exP, hv_ex7⟩ := hex
  have hge3_ex : 3 ≤ (∑ u ∈ e.P, (e.d2 u - 7)) + (6 - e.e2P.card) := by
    have h1 := hmiss_at v_ex hv_exP
    have h2 := single_le_sum (f := fun u => e.d2 u - 7) (fun _ _ => Nat.zero_le _) hv_exP
    have h3 := (mem_filter.mp hv_exP).2; omega
  have hn3_7 : e.n3 = 7 := by have := e.n3_eq; omega
  rw [hn3_7] at hpc
  have hpY2 : e.e2Y.card ≤ 2 := by omega
  have hSP6 : 6 ≤ ∑ u ∈ e.P, e.dbig u := e.sum_dbig_P_ge6 hP4 hn3_7
  have hsum_le5 : ∑ u ∈ e.P, (e.d2 u - 7) + (6 - e.e2P.card) ≤ 5 := by omega
  let Ppos := e.P.filter fun v => 7 ≤ e.d2 v - (e.e2P.filter fun x => v ∈ x).card
  have hPpos_ne : Ppos.Nonempty := ⟨v_ex, mem_filter.mpr ⟨hv_exP, hv_ex7⟩⟩
  -- Prove Ppos.card ≤ 2: if 3 ≤ Ppos.card, |P \ Ppos| ≤ 1 so every edge of e2P hits Ppos!
  have hPpos_le2 : Ppos.card ≤ 2 := by
    by_contra hgt2
    have hge3 : 3 ≤ Ppos.card := by omega
    have hrest_le1 : (e.P \ Ppos).card ≤ 1 := by
      have hsub : Ppos ⊆ e.P := filter_subset _ _
      rw [card_sdiff_of_subset hsub, hP4]; omega
    have hhit_all : ∀ x ∈ e.e2P, ∃ u ∈ Ppos, u ∈ x := fun x hx => by
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp hx).1).2
      have haP := (mem_filter.mp hx).2 (by simp : a ∈ ({a, b} : Finset (Fin 13)))
      have hbP := (mem_filter.mp hx).2 (by simp : b ∈ ({a, b} : Finset (Fin 13)))
      by_contra hno; push Not at hno
      have haR : a ∈ e.P \ Ppos := mem_sdiff.mpr ⟨haP, fun h => hno a h (by simp)⟩
      have hbR : b ∈ e.P \ Ppos := mem_sdiff.mpr ⟨hbP, fun h => hno b h (by simp)⟩
      have hsub : ({a, b} : Finset (Fin 13)) ⊆ e.P \ Ppos := fun w hw => by
        rcases mem_insert.mp hw with rfl | hw; exact haR; rw [mem_singleton.mp hw]; exact hbR
      have := card_le_card hsub; rw [card_pair hab] at this; omega
    have hcov_e2P : e.e2P ⊆ Ppos.biUnion fun u => e.e2P.filter fun x => u ∈ x := fun x hx => by
      obtain ⟨u, hu, hux⟩ := hhit_all x hx
      exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hx, hux⟩⟩
    have hle_deg : e.e2P.card ≤ ∑ u ∈ Ppos, (e.e2P.filter fun x => u ∈ x).card :=
      (card_le_card hcov_e2P).trans card_biUnion_le
    have hdeg_le_d : ∑ u ∈ Ppos, (e.e2P.filter fun x => u ∈ x).card ≤ ∑ u ∈ Ppos, (e.d2 u - 7) :=
      sum_le_sum fun u hu => by have h7 := (mem_filter.mp hu).2; omega
    have hsub_sum : ∑ u ∈ Ppos, (e.d2 u - 7) ≤ ∑ u ∈ e.P, (e.d2 u - 7) :=
      sum_le_sum_of_subset (filter_subset _ _)
    omega
  -- Helper: crossing edge {v, y} with v ∈ P, y ∈ Y is disjoint from S c when c ∈ F v and y ∉ S c
  have hS_cross : ∀ v y : Fin 13, ∀ c : Fin 7, c ∈ e.F v → y ∉ e.S c →
      Disjoint (e.S c) ({v, y} : Finset (Fin 13)) := fun v y c hF hyS =>
    disjoint_right.mpr fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_filter.mp hF).2
      · rw [mem_singleton.mp hz]; exact hyS
  -- Helper: crossing edge {v, y} with v ∈ P, y ∈ Y is NOT a subset of e.P
  have hnot_subP : ∀ v y : Fin 13, y ∈ e.Y → ¬ ({v, y} : Finset (Fin 13)) ⊆ e.P := fun v y hyY hsub =>
    (mem_sdiff.mp hyY).2 (hsub (by simp))
  -- Helper: sum_{c ∈ F v} |S c ∩ Y| ≤ 41 - 6 - (9 - drem_Y) = 26 + drem_Y!
  have hsum_SY_F : ∀ v ∈ e.P, ∑ c ∈ e.F v, (e.S c ∩ e.Y).card + (9 - (e.N2Y v).card) ≤ 35 := fun v hv => by
    have h1 := e.sum_S_inter_Y_F v hv
    have hE2Y_eq : (e.N2Y v).card = (e.E2.filter fun x => v ∈ x ∧ (x ∩ e.Y).Nonempty).card := by
      have h2 := e.card_N2Y hv
      have hdisj : Disjoint (e.E2.filter fun x => v ∈ x ∧ (x ∩ e.Y).Nonempty) (e.e2P.filter fun x => v ∈ x) :=
        disjoint_left.mpr fun x ha hb => by
          obtain ⟨y, hy⟩ := (mem_filter.mp ha).2.2
          exact (mem_sdiff.mp (mem_inter.mp hy).2).2 ((mem_filter.mp (mem_filter.mp hb).1).2 (mem_inter.mp hy).1)
      have hun : (e.E2.filter fun x => v ∈ x ∧ (x ∩ e.Y).Nonempty) ∪ (e.e2P.filter fun x => v ∈ x) =
          e.E2.filter fun x => v ∈ x := by
        ext x; simp only [mem_union, mem_filter, e2P]
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨⟨h1, _⟩, h2⟩) <;> exact ⟨h1, h2⟩
        · intro ⟨h1, h2⟩
          by_cases hsub : x ⊆ e.P
          · exact Or.inr ⟨⟨h1, hsub⟩, h2⟩
          · obtain ⟨y, hyx, hynP⟩ := Finset.not_subset.mp hsub
            exact Or.inl ⟨h1, h2, ⟨y, mem_inter.mpr ⟨hyx, mem_sdiff.mpr ⟨mem_univ _, hynP⟩⟩⟩⟩
      have hc : (e.E2.filter fun x => v ∈ x ∧ (x ∩ e.Y).Nonempty).card + (e.e2P.filter fun x => v ∈ x).card = e.d2 v := by
        rw [← card_union_of_disjoint hdisj, hun]; exact e.d2_eq_E2_filter v
      omega
    rw [hn3_7, hY9, ← hE2Y_eq] at h1; omega
  -- Split by Ppos.card = 2 vs Ppos.card = 1!
  by_cases hPpos2 : Ppos.card = 2
  · obtain ⟨v2, v3, hv23, hPpos_eq⟩ := card_eq_two.mp hPpos2
    have hrem2 : (e.P \ Ppos).card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hP4, hPpos2]
    obtain ⟨v0, v1, hv01, hrem_eq⟩ := card_eq_two.mp hrem2
    have hv2_m : v2 ∈ Ppos := hPpos_eq ▸ by simp
    have hv3_m : v3 ∈ Ppos := hPpos_eq ▸ by simp
    have hv0_m : v0 ∈ e.P \ Ppos := hrem_eq ▸ by simp
    have hv1_m : v1 ∈ e.P \ Ppos := hrem_eq ▸ by simp
    have hv0P : v0 ∈ e.P := (mem_sdiff.mp hv0_m).1
    have hv1P : v1 ∈ e.P := (mem_sdiff.mp hv1_m).1
    have hv2P : v2 ∈ e.P := (mem_filter.mp hv2_m).1
    have hv3P : v3 ∈ e.P := (mem_filter.mp hv3_m).1
    have h02 : v0 ≠ v2 := fun h => (mem_sdiff.mp hv0_m).2 (h ▸ hv2_m)
    have h03 : v0 ≠ v3 := fun h => (mem_sdiff.mp hv0_m).2 (h ▸ hv3_m)
    have h12 : v1 ≠ v2 := fun h => (mem_sdiff.mp hv1_m).2 (h ▸ hv2_m)
    have h13 : v1 ≠ v3 := fun h => (mem_sdiff.mp hv1_m).2 (h ▸ hv3_m)
    have hPeq : e.P = {v0, v1, v2, v3} := by
      ext x; constructor
      · intro hx; by_cases hxp : x ∈ Ppos
        · rw [hPpos_eq] at hxp; simp only [mem_insert, mem_singleton] at hxp ⊢; tauto
        · have hxr : x ∈ e.P \ Ppos := mem_sdiff.mpr ⟨hx, hxp⟩
          rw [hrem_eq] at hxr; simp only [mem_insert, mem_singleton] at hxr ⊢; tauto
      · intro hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hd0_le6 : e.d2 v0 - (e.e2P.filter fun x => v0 ∈ x).card ≤ 6 := by
      have : ¬ 7 ≤ e.d2 v0 - (e.e2P.filter fun x => v0 ∈ x).card := fun h => (mem_sdiff.mp hv0_m).2 (mem_filter.mpr ⟨hv0P, h⟩); omega
    have hd1_le6 : e.d2 v1 - (e.e2P.filter fun x => v1 ∈ x).card ≤ 6 := by
      have : ¬ 7 ≤ e.d2 v1 - (e.e2P.filter fun x => v1 ∈ x).card := fun h => (mem_sdiff.mp hv1_m).2 (mem_filter.mpr ⟨hv1P, h⟩); omega
    have hd2_ge7 : 7 ≤ e.d2 v2 - (e.e2P.filter fun x => v2 ∈ x).card := (mem_filter.mp hv2_m).2
    have hd3_ge7 : 7 ≤ e.d2 v3 - (e.e2P.filter fun x => v3 ∈ x).card := (mem_filter.mp hv3_m).2
    -- Prove drem_Y v2 = 7 and drem_Y v3 = 7!
    have he2P_m1 : e.e2P.card - 1 ≤ (e.e2P.filter fun x => v2 ∈ x).card + (e.e2P.filter fun x => v3 ∈ x).card := by
      have hsub : e.e2P \ {{v0, v1}} ⊆ (e.e2P.filter fun x => v2 ∈ x) ∪ (e.e2P.filter fun x => v3 ∈ x) := fun x hx => by
        have hxs := mem_sdiff.mp hx
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp hxs.1).1).2
        have hsubP := (mem_filter.mp hxs.1).2
        have ha : a ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hsubP (by simp)
        have hb : b ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hsubP (by simp)
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals try exact absurd rfl hab
        · exfalso; exact hxs.2 (mem_singleton.mpr rfl)
        · exact mem_union_left _ (mem_filter.mpr ⟨hxs.1, by simp⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hxs.1, by simp⟩)
        · exfalso; exact hxs.2 (mem_singleton.mpr (pair_comm _ _))
        · exact mem_union_left _ (mem_filter.mpr ⟨hxs.1, by simp⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hxs.1, by simp⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hxs.1, by simp⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hxs.1, by simp⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hxs.1, by simp⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hxs.1, by simp⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hxs.1, by simp⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hxs.1, by simp⟩)
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := le_card_sdiff ({{v0, v1}} : Finset (Finset (Fin 13))) e.e2P
      simp only [card_singleton] at h2; omega
    have hsum_23 : (e.d2 v2 - 7) + (e.d2 v3 - 7) ≤ ∑ u ∈ e.P, (e.d2 u - 7) := by
      have hsub : ({v2, v3} : Finset (Fin 13)) ⊆ e.P := fun w hw => by
        rcases mem_insert.mp hw with rfl | hw; exact hv2P; rw [mem_singleton.mp hw]; exact hv3P
      calc (e.d2 v2 - 7) + (e.d2 v3 - 7) = ∑ u ∈ ({v2, v3} : Finset (Fin 13)), (e.d2 u - 7) := by rw [sum_pair hv23]
        _ ≤ _ := sum_le_sum_of_subset hsub
    have h7_2 : e.d2 v2 - (e.e2P.filter fun x => v2 ∈ x).card = 7 := by
      have := (mem_filter.mp hv2P).2; have := (mem_filter.mp hv3P).2; omega
    have h7_3 : e.d2 v3 - (e.e2P.filter fun x => v3 ∈ x).card = 7 := by
      have := (mem_filter.mp hv2P).2; have := (mem_filter.mp hv3P).2; omega
    have hN2 : (e.N2Y v2).card = 7 := by rw [e.card_N2Y hv2P, h7_2]
    have hN3 : (e.N2Y v3).card = 7 := by rw [e.card_N2Y hv3P, h7_3]
    have hs2 : ∑ c ∈ e.F v2, (e.S c ∩ e.Y).card ≤ 33 := by have := hsum_SY_F v2 hv2P; rw [hN2] at this; omega
    have hs3 : ∑ c ∈ e.F v3, (e.S c ∩ e.Y).card ≤ 33 := by have := hsum_SY_F v3 hv3P; rw [hN3] at this; omega
    let G2 := (e.F v2).filter fun c => (e.S c ∩ e.Y).card ≤ 6
    let G3 := (e.F v3).filter fun c => (e.S c ∩ e.Y).card ≤ 6
    have hG2_ne : G2.Nonempty := by
      by_contra hem; push Not at hem
      have hge7 : ∀ c ∈ e.F v2, 7 ≤ (e.S c ∩ e.Y).card := fun c hc => by
        by_contra hlt; exact notMem_empty c (hem ▸ mem_filter.mpr ⟨hc, by omega⟩)
      have hlb : 7 * (e.F v2).card ≤ ∑ c ∈ e.F v2, (e.S c ∩ e.Y).card := by
        calc 7 * (e.F v2).card = ∑ _c ∈ e.F v2, 7 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum hge7
      have := hF5 v2 hv2P; omega
    have hG3_ne : G3.Nonempty := by
      by_contra hem; push Not at hem
      have hge7 : ∀ c ∈ e.F v3, 7 ≤ (e.S c ∩ e.Y).card := fun c hc => by
        by_contra hlt; exact notMem_empty c (hem ▸ mem_filter.mpr ⟨hc, by omega⟩)
      have hlb : 7 * (e.F v3).card ≤ ∑ c ∈ e.F v3, (e.S c ∩ e.Y).card := by
        calc 7 * (e.F v3).card = ∑ _c ∈ e.F v3, 7 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum hge7
      have := hF5 v3 hv3P; omega
    -- Pick (c2, y2) and (c3, y3) with c2 ≠ c3 ∨ y2 ≠ y3!
    have hex_pair : ∃ c2 c3 : Fin 7, ∃ y2 y3 : Fin 13,
        c2 ∈ e.F v2 ∧ c3 ∈ e.F v3 ∧
        y2 ∈ e.N2Y v2 \ e.S c2 ∧ y3 ∈ e.N2Y v3 \ e.S c3 ∧ (c2 ≠ c3 ∨ y2 ≠ y3) := by
      by_cases hdiff : ∃ c2 ∈ G2, ∃ c3 ∈ G3, c2 ≠ c3
      · obtain ⟨c2, hc2, c3, hc3, h23c⟩ := hdiff
        have hc2f := mem_filter.mp hc2; have hc3f := mem_filter.mp hc3
        have hpos2 : 0 < (e.N2Y v2 \ e.S c2).card := by have := e.card_N2Y_sdiff_S (v := v2) c2; omega
        have hpos3 : 0 < (e.N2Y v3 \ e.S c3).card := by have := e.card_N2Y_sdiff_S (v := v3) c3; omega
        obtain ⟨y2, hy2⟩ := card_pos.mp hpos2
        obtain ⟨y3, hy3⟩ := card_pos.mp hpos3
        exact ⟨c2, c3, y2, y3, hc2f.1, hc3f.1, hy2, hy3, Or.inl h23c⟩
      · push Not at hdiff
        obtain ⟨c0, hc0⟩ := hG2_ne
        have hc0_3 : c0 ∈ G3 := by obtain ⟨c3, hc3⟩ := hG3_ne; rw [hdiff c0 hc0 c3 hc3]; exact hc3
        have hall_ge7 : ∀ c ∈ (e.F v2).erase c0, 7 ≤ (e.S c ∩ e.Y).card := fun c hc => by
          by_contra hlt
          have hcm : c ∈ G2 := mem_filter.mpr ⟨(mem_erase.mp hc).2, by omega⟩
          exact (mem_erase.mp hc).1 (hdiff c hcm c0 hc0_3)
        have hlb : 7 * ((e.F v2).erase c0).card ≤ ∑ c ∈ (e.F v2).erase c0, (e.S c ∩ e.Y).card := by
          calc 7 * ((e.F v2).erase c0).card = ∑ _c ∈ (e.F v2).erase c0, 7 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum hall_ge7
        have hsum_eq := add_sum_erase (e.F v2) (fun c => (e.S c ∩ e.Y).card) (mem_filter.mp hc0).1
        have her := card_erase_add_one (mem_filter.mp hc0).1
        have hF2_5 := hF5 v2 hv2P
        have hSc0_le5 : (e.S c0 ∩ e.Y).card ≤ 5 := by omega
        have hpos2 : 2 ≤ (e.N2Y v2 \ e.S c0).card := by have := e.card_N2Y_sdiff_S (v := v2) c0; omega
        have hpos3 : 2 ≤ (e.N2Y v3 \ e.S c0).card := by have := e.card_N2Y_sdiff_S (v := v3) c0; omega
        obtain ⟨y2, hy2⟩ := card_pos.mp (by omega : 0 < (e.N2Y v2 \ e.S c0).card)
        obtain ⟨y3, hy3, hy32⟩ := exists_mem_ne (by omega : 1 < (e.N2Y v3 \ e.S c0).card) y2
        exact ⟨c0, c0, y2, y3, (mem_filter.mp hc0).1, (mem_filter.mp hc0_3).1, hy2, hy3, Or.inr hy32.symm⟩
    obtain ⟨c2, c3, y2, y3, hc2F, hc3F, hy2s, hy3s, hc_or_y⟩ := hex_pair
    have hy2Y : y2 ∈ e.Y := (mem_filter.mp (mem_sdiff.mp hy2s).1).1
    have hy3Y : y3 ∈ e.Y := (mem_filter.mp (mem_sdiff.mp hy3s).1).1
    have hy2E : ({v2, y2} : Finset (Fin 13)) ∈ e.E2 := (mem_filter.mp (mem_sdiff.mp hy2s).1).2
    have hy3E : ({v3, y3} : Finset (Fin 13)) ∈ e.E2 := (mem_filter.mp (mem_sdiff.mp hy3s).1).2
    have hvy2 : v2 ≠ y2 := fun h => (mem_sdiff.mp hy2Y).2 (h ▸ hv2P)
    have hvy3 : v3 ≠ y3 := fun h => (mem_sdiff.mp hy3Y).2 (h ▸ hv3P)
    have hne_cr : ({v2, y2} : Finset (Fin 13)) ≠ {v3, y3} := fun h => by
      have hm : v2 ∈ ({v3, y3} : Finset (Fin 13)) := h ▸ by simp
      rcases mem_insert.mp hm with h1 | h1
      · exact hv23 h1
      · exact (mem_sdiff.mp hy3Y).2 (mem_singleton.mp h1 ▸ hv2P)
    -- Color e2P with F0 = e.F v0, F1 = e.F v1, F2 = (e.F v2).erase c2, F3 = (e.F v3).erase c3!
    let F2 := (e.F v2).erase c2
    let F3 := (e.F v3).erase c3
    have hF2c : 4 ≤ F2.card := by have := card_erase_add_one hc2F; have := hF5 v2 hv2P; dsimp only [F2]; omega
    have hF3c : 4 ≤ F3.card := by have := card_erase_add_one hc3F; have := hF5 v3 hv3P; dsimp only [F3]; omega
    have hdeg_of_F4 : ∀ v ∈ e.P, e.d2 v - (e.e2P.filter fun x => v ∈ x).card = 7 →
        (e.F v).card = 5 → (e.e2P.filter fun x => v ∈ x).card ≤ 1 := fun v hvP h7 hF5' => by
      have hdb := e.card_F v
      have hd := e.dbig_cases v
      have hle8 : e.d2 v ≤ 8 := by
        by_contra hgt8
        by_cases h9 : e.d2 v = 9; · have := hd.2.2.2.2.1 h9; omega
        by_cases h10 : e.d2 v = 10; · have := hd.2.2.2.2.2.1 h10; omega
        have h12 : e.d2 v = 12 := by have := hd.1; have := hd.2.1; omega
        have := hd.2.2.2.2.2.2 h12; omega
      omega
    have hex_colP : ∃ col_P : Finset (Fin 13) → Fin 7,
        (∀ x ∈ e.e2P, ∀ y ∈ e.e2P, x ≠ y → col_P x = col_P y → Disjoint x y) ∧
        (∀ x ∈ e.e2P, Disjoint (e.S (col_P x)) x) ∧
        (∀ x ∈ e.e2P, (v2 ∈ x → col_P x ∈ F2) ∧ (v3 ∈ x → col_P x ∈ F3)) := by
      by_cases hF2_5 : 5 ≤ F2.card
      · have h3ok : (5 ≤ F3.card) ∨ ((e.e2P.filter fun x => v3 ∈ x).card = 0) ∨
            ((e.e2P.filter fun x => v3 ∈ x).card = 1 ∧ 3 ≤ F3.card) ∨
            ((e.e2P.filter fun x => v3 ∈ x).card = 2 ∧ 4 ≤ F3.card) ∨
            (4 ≤ F3.card ∧ ¬ (e.F v0 = e.F v1 ∧ e.F v1 = F2 ∧ (Finset.univ \ F3) ⊆ e.F v0)) := by
          by_cases h5 : 5 ≤ F3.card; · exact Or.inl h5
          · have hF3_eq : (e.F v3).card = 5 := by have := card_erase_add_one hc3F; have := hF5 v3 hv3P; dsimp only [F3] at h5 ⊢; omega
            have hd3 := hdeg_of_F4 v3 hv3P h7_3 hF3_eq
            by_cases hd0 : (e.e2P.filter fun x => v3 ∈ x).card = 0
            · exact Or.inr (Or.inl hd0)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        obtain ⟨col, h1, h2, h3m⟩ := e.color_e2P_one_low hv01 h02 h03 h12 h13 hv23 hPeq
          Subset.rfl Subset.rfl (erase_subset _ _) (erase_subset _ _) (hF5 v0 hv0P) (hF5 v1 hv1P) hF2_5 h3ok
        exact ⟨col, h1, h2, fun x hx => ⟨(h3m x hx).2.2.1, (h3m x hx).2.2.2⟩⟩
      · by_cases hF3_5 : 5 ≤ F3.card
        · have hF2_eq : (e.F v2).card = 5 := by have := card_erase_add_one hc2F; have := hF5 v2 hv2P; dsimp only [F2] at hF2_5 ⊢; omega
          have hd2 := hdeg_of_F4 v2 hv2P h7_2 hF2_eq
          have h2ok : (5 ≤ F2.card) ∨ ((e.e2P.filter fun x => v2 ∈ x).card = 0) ∨
              ((e.e2P.filter fun x => v2 ∈ x).card = 1 ∧ 3 ≤ F2.card) ∨
              ((e.e2P.filter fun x => v2 ∈ x).card = 2 ∧ 4 ≤ F2.card) ∨
              (4 ≤ F2.card ∧ ¬ (e.F v0 = e.F v1 ∧ e.F v1 = F3 ∧ (Finset.univ \ F2) ⊆ e.F v0)) := by
            by_cases hd0 : (e.e2P.filter fun x => v2 ∈ x).card = 0
            · exact Or.inr (Or.inl hd0)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          have hP' : e.P = {v0, v1, v3, v2} := by rw [hPeq]; ext x; simp [or_comm, or_left_comm]
          obtain ⟨col, h1, h2, h3m⟩ := e.color_e2P_one_low hv01 h03 h02 h13 h12 hv23.symm hP'
            Subset.rfl Subset.rfl (erase_subset _ _) (erase_subset _ _) (hF5 v0 hv0P) (hF5 v1 hv1P) hF3_5 h2ok
          exact ⟨col, h1, h2, fun x hx => ⟨(h3m x hx).2.2.2, (h3m x hx).2.2.1⟩⟩
        · have hF2_eq : (e.F v2).card = 5 := by have := card_erase_add_one hc2F; have := hF5 v2 hv2P; dsimp only [F2] at hF2_5 ⊢; omega
          have hF3_eq : (e.F v3).card = 5 := by have := card_erase_add_one hc3F; have := hF5 v3 hv3P; dsimp only [F3] at hF3_5 ⊢; omega
          obtain ⟨col, h1, h2, h3m⟩ := e.color_e2P_of_two_leaves hv01 h02 h03 h12 h13 hv23 hPeq
            (hdeg_of_F4 v2 hv2P h7_2 hF2_eq) (hdeg_of_F4 v3 hv3P h7_3 hF3_eq)
            Subset.rfl Subset.rfl (erase_subset _ _) (erase_subset _ _) (hF5 v0 hv0P) (hF5 v1 hv1P) hF2c hF3c
          exact ⟨col, h1, h2, fun x hx => ⟨(h3m x hx).2.2.1, (h3m x hx).2.2.2⟩⟩
    obtain ⟨col_P, hP_disj, hP_S, hP_F⟩ := hex_colP
    let E_cross : Finset (Finset (Fin 13)) := {{v2, y2}, {v3, y3}}
    let col_cr : Finset (Fin 13) → Fin 7 := fun x => if x = {v2, y2} then c2 else c3
    refine e.finish_P4_cross_and_e2P hP4 hpY2 E_cross ?_ ?_ col_cr col_P ?_ ?_ hP_disj hP_S ?_ ?_
    · intro x hx; rcases mem_insert.mp hx with rfl | hx; exact hy2E; rw [mem_singleton.mp hx]; exact hy3E
    · intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact hnot_subP v2 y2 hy2Y
      · rw [mem_singleton.mp hx]; exact hnot_subP v3 y3 hy3Y
    · intro x hx y hy hxy hcol
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact absurd rfl hxy
      · rw [mem_singleton.mp hy] at hcol ⊢
        simp only [col_cr, ↓reduceIte, hne_cr.symm] at hcol
        rcases hc_or_y with hcne | hyne
        · exact absurd hcol hcne
        · exact disjoint_pair_of_ne hv23 (fun h => (mem_sdiff.mp hy3Y).2 (h ▸ hv2P))
            (fun h => (mem_sdiff.mp hy2Y).2 (h.symm ▸ hv3P)) hyne
      · rw [mem_singleton.mp hx] at hcol ⊢
        simp only [col_cr, ↓reduceIte, hne_cr.symm] at hcol
        rcases hc_or_y with hcne | hyne
        · exact absurd hcol.symm hcne
        · exact disjoint_pair_of_ne hv23.symm (fun h => (mem_sdiff.mp hy2Y).2 (h ▸ hv3P))
            (fun h => (mem_sdiff.mp hy3Y).2 (h.symm ▸ hv2P)) hyne.symm
      · rw [mem_singleton.mp hx, mem_singleton.mp hy] at hxy; exact absurd rfl hxy
    · intro x hx; rcases mem_insert.mp hx with rfl | hx
      · simp only [col_cr, ↓reduceIte]; exact hS_cross v2 y2 c2 hc2F (mem_sdiff.mp hy2s).2
      · rw [mem_singleton.mp hx]; simp only [col_cr, hne_cr.symm, ↓reduceIte]
        exact hS_cross v3 y3 c3 hc3F (mem_sdiff.mp hy3s).2
    · intro x hx y hy hcol
      have hyP := (mem_filter.mp hy).2
      rcases mem_insert.mp hx with rfl | hx
      · simp only [col_cr, ↓reduceIte] at hcol
        exact disjoint_left.mpr fun z hz1 hz2 => by
          rcases mem_insert.mp hz1 with rfl | hz1
          · exact (mem_erase.mp ((hP_F y hy).1 hz2)).1 hcol.symm
          · exact (mem_sdiff.mp hy2Y).2 (mem_singleton.mp hz1 ▸ hyP hz2)
      · rw [mem_singleton.mp hx] at hcol ⊢
        simp only [col_cr, hne_cr.symm, ↓reduceIte] at hcol
        exact disjoint_left.mpr fun z hz1 hz2 => by
          rcases mem_insert.mp hz1 with rfl | hz1
          · exact (mem_erase.mp ((hP_F y hy).2 hz2)).1 hcol.symm
          · exact (mem_sdiff.mp hy3Y).2 (mem_singleton.mp hz1 ▸ hyP hz2)
    · intro v hv
      have hvm : v ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hv
      simp only [mem_insert, mem_singleton] at hvm
      rcases hvm with h | h | h | h <;> rw [h]
      · omega
      · omega
      · have h1 : 1 ≤ (E_cross.filter fun x => v2 ∈ x).card := card_pos.mpr ⟨{v2, y2}, mem_filter.mpr ⟨by simp [E_cross], by simp⟩⟩
        omega
      · have h1 : 1 ≤ (E_cross.filter fun x => v3 ∈ x).card := card_pos.mpr ⟨{v3, y3}, mem_filter.mpr ⟨by simp [E_cross], by simp⟩⟩
        omega
  · -- Ppos.card = 1!
    have hPpos1 : Ppos.card = 1 := by have := card_pos.mpr hPpos_ne; omega
    obtain ⟨v3, hPpos_eq⟩ := card_eq_one.mp hPpos1
    have hrem3 : (e.P \ Ppos).card = 3 := by rw [card_sdiff_of_subset (filter_subset _ _), hP4, hPpos1]
    obtain ⟨v0, v1, v2, h01, h02, h12, hrem_eq⟩ := card_eq_three.mp hrem3
    have hv3_m : v3 ∈ Ppos := hPpos_eq ▸ by simp
    have hv0_m : v0 ∈ e.P \ Ppos := hrem_eq ▸ by simp
    have hv1_m : v1 ∈ e.P \ Ppos := hrem_eq ▸ by simp
    have hv2_m : v2 ∈ e.P \ Ppos := hrem_eq ▸ by simp
    have hv0P : v0 ∈ e.P := (mem_sdiff.mp hv0_m).1
    have hv1P : v1 ∈ e.P := (mem_sdiff.mp hv1_m).1
    have hv2P : v2 ∈ e.P := (mem_sdiff.mp hv2_m).1
    have hv3P : v3 ∈ e.P := (mem_filter.mp hv3_m).1
    have h03 : v0 ≠ v3 := fun h => (mem_sdiff.mp hv0_m).2 (h ▸ hv3_m)
    have h13 : v1 ≠ v3 := fun h => (mem_sdiff.mp hv1_m).2 (h ▸ hv3_m)
    have h23 : v2 ≠ v3 := fun h => (mem_sdiff.mp hv2_m).2 (h ▸ hv3_m)
    have hPeq : e.P = {v0, v1, v2, v3} := by
      ext x; constructor
      · intro hx; by_cases hxp : x ∈ Ppos
        · rw [hPpos_eq, mem_singleton] at hxp; simp [hxp]
        · have hxr : x ∈ e.P \ Ppos := mem_sdiff.mpr ⟨hx, hxp⟩
          rw [hrem_eq] at hxr; simp only [mem_insert, mem_singleton] at hxr ⊢; tauto
      · intro hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hd_other : ∀ u ∈ ({v0, v1, v2} : Finset (Fin 13)), e.d2 u - (e.e2P.filter fun x => u ∈ x).card ≤ 6 := fun u hu => by
      have hum : u ∈ e.P \ Ppos := hrem_eq.symm ▸ hu
      have : ¬ 7 ≤ e.d2 u - (e.e2P.filter fun x => u ∈ x).card := fun h =>
        (mem_sdiff.mp hum).2 (mem_filter.mpr ⟨(mem_sdiff.mp hum).1, h⟩)
      omega
    have hN3_eq : (e.N2Y v3).card = e.d2 v3 - (e.e2P.filter fun x => v3 ∈ x).card := e.card_N2Y hv3P
    have hN3_ge7 : 7 ≤ (e.N2Y v3).card := hN3_eq ▸ (mem_filter.mp hv3_m).2
    have hN3_le9 : (e.N2Y v3).card ≤ 9 := (card_le_card (filter_subset _ _)).trans (by rw [hY9])
    -- Split by (e.N2Y v3).card ∈ {7, 8, 9}!
    by_cases hN7 : (e.N2Y v3).card = 7
    · -- need(v3) = 1: pick 1 color c1 ∈ F v3 with |S c1 ∩ Y| ≤ 6!
      have hs : ∑ c ∈ e.F v3, (e.S c ∩ e.Y).card ≤ 33 := by have := hsum_SY_F v3 hv3P; rw [hN7] at this; omega
      have hex_c1 : ∃ c1 ∈ e.F v3, (e.S c1 ∩ e.Y).card ≤ 6 := by
        by_contra hno; push Not at hno
        have hlb : 7 * (e.F v3).card ≤ ∑ c ∈ e.F v3, (e.S c ∩ e.Y).card := by
          calc 7 * (e.F v3).card = ∑ _c ∈ e.F v3, 7 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun c hc => by have := hno c hc; omega
        have := hF5 v3 hv3P; omega
      obtain ⟨c1, hc1F, hc1S⟩ := hex_c1
      have hpos1 : 0 < (e.N2Y v3 \ e.S c1).card := by have := e.card_N2Y_sdiff_S (v := v3) c1; omega
      obtain ⟨y1, hy1s⟩ := card_pos.mp hpos1
      have hy1Y : y1 ∈ e.Y := (mem_filter.mp (mem_sdiff.mp hy1s).1).1
      have hy1E : ({v3, y1} : Finset (Fin 13)) ∈ e.E2 := (mem_filter.mp (mem_sdiff.mp hy1s).1).2
      let F3 := (e.F v3).erase c1
      have hF3c : 4 ≤ F3.card := by have := card_erase_add_one hc1F; have := hF5 v3 hv3P; dsimp only [F3]; omega
      have h3ok : (5 ≤ F3.card) ∨ ((e.e2P.filter fun x => v3 ∈ x).card = 0) ∨
          ((e.e2P.filter fun x => v3 ∈ x).card = 1 ∧ 3 ≤ F3.card) ∨
          ((e.e2P.filter fun x => v3 ∈ x).card = 2 ∧ 4 ≤ F3.card) ∨
          (4 ≤ F3.card ∧ ¬ (e.F v0 = e.F v1 ∧ e.F v1 = e.F v2 ∧ (Finset.univ \ F3) ⊆ e.F v0)) := by
        by_cases h5 : 5 ≤ F3.card; · exact Or.inl h5
        · have hF3_eq : (e.F v3).card = 5 := by have := card_erase_add_one hc1F; have := hF5 v3 hv3P; dsimp only [F3] at h5 ⊢; omega
          have hdb := e.card_F v3; have hd := e.dbig_cases v3
          have hle8 : e.d2 v3 ≤ 8 := by
            by_contra hgt8
            by_cases h9 : e.d2 v3 = 9; · have := hd.2.2.2.2.1 h9; omega
            by_cases h10 : e.d2 v3 = 10; · have := hd.2.2.2.2.2.1 h10; omega
            have h12 : e.d2 v3 = 12 := by have := hd.1; have := hd.2.1; omega
            have := hd.2.2.2.2.2.2 h12; omega
          by_cases hd0 : (e.e2P.filter fun x => v3 ∈ x).card = 0
          · exact Or.inr (Or.inl hd0)
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      obtain ⟨col_P, hP_disj, hP_S, hP_F⟩ := e.color_e2P_one_low h01 h02 h03 h12 h13 h23 hPeq
        Subset.rfl Subset.rfl Subset.rfl (erase_subset _ _) (hF5 v0 hv0P) (hF5 v1 hv1P) (hF5 v2 hv2P) h3ok
      let E_cross : Finset (Finset (Fin 13)) := {{v3, y1}}
      refine e.finish_P4_cross_and_e2P hP4 hpY2 E_cross ?_ ?_ (fun _ => c1) col_P ?_ ?_ hP_disj hP_S ?_ ?_
      · intro x hx; rw [mem_singleton.mp hx]; exact hy1E
      · intro x hx; rw [mem_singleton.mp hx]; exact hnot_subP v3 y1 hy1Y
      · intro x hx y hy hxy _; rw [mem_singleton.mp hx, mem_singleton.mp hy] at hxy; exact absurd rfl hxy
      · intro x hx; rw [mem_singleton.mp hx]; exact hS_cross v3 y1 c1 hc1F (mem_sdiff.mp hy1s).2
      · intro x hx y hy hcol; rw [mem_singleton.mp hx]
        have hyP := (mem_filter.mp hy).2
        exact disjoint_left.mpr fun z hz1 hz2 => by
          rcases mem_insert.mp hz1 with rfl | hz1
          · exact (mem_erase.mp ((hP_F y hy).2.2.2 hz2)).1 hcol.symm
          · exact (mem_sdiff.mp hy1Y).2 (mem_singleton.mp hz1 ▸ hyP hz2)
      · intro v hv; have hvm : v ∈ ({v0, v1, v2, v3} : Finset (Fin 13)) := hPeq ▸ hv
        simp only [mem_insert, mem_singleton] at hvm
        rcases hvm with h | h | h | h <;> rw [h]
        · have := hd_other v0 (by simp); omega
        · have := hd_other v1 (by simp); omega
        · have := hd_other v2 (by simp); omega
        · have h1 : 1 ≤ (E_cross.filter fun x => v3 ∈ x).card := card_pos.mpr ⟨{v3, y1}, mem_filter.mpr ⟨by simp [E_cross], by simp⟩⟩
          omega
    · by_cases hN8 : (e.N2Y v3).card = 8
      · exact e.solve_P4_need2 hP4 hn3_7 hpY2 h01 h02 h03 h12 h13 h23 hPeq hd_other hN8 (hmiss_at v3 hv3P).2 (hsum_SY_F v3 hv3P)
      · exact e.solve_P4_need3 hP4 hn3_7 hpY2 hsum_le5 h01 h02 h03 h12 h13 h23 hPeq hd_other (by omega) (hmiss_at v3 hv3P).2 (hsum_SY_F v3 hv3P)

private lemma solve_P4 (e : H2Env) (hP4 : e.P.card = 4) : False := by
  by_cases hneed0 : ∀ v ∈ e.P, e.d2 v - (e.e2P.filter fun x => v ∈ x).card ≤ 6
  · exact e.solve_P4_need0 hP4 hneed0
  · push Not at hneed0
    obtain ⟨v, hv, hgt⟩ := hneed0
    exact e.solve_P4_need_pos hP4 ⟨v, hv, by omega⟩

end H2Env

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro L L3 hsize hlin hcov hMcore hL3lo hL3hi _hLlo _hLhi _hW12 hb4 hn4 hno34 hno6 h7 hQ10 hP4
  obtain ⟨M, hMsub, hML3, hMdeg, hMno⟩ := hMcore
  obtain ⟨c3, hc3⟩ := h7
  let env : H2Env := {
    L := L
    L3 := L3
    hL3_eq := rfl
    M := M
    hsize := hsize
    hlin := hlin
    hcov := hcov
    hMsub := hMsub
    hML3 := hML3
    hMdeg := hMdeg
    hMno := hMno
    hL3lo := hL3lo
    hL3hi := hL3hi
    hb4 := hb4
    hn4 := hn4
    hno3 := hno34
    hno6 := hno6
    c3 := c3
    hc3 := hc3
    hq10 := hQ10
    hP4 := hP4
  }
  have hle5 : env.P.card ≤ 5 := env.card_P_le_5
  have hge4 : 4 ≤ env.P.card := hP4
  exfalso
  by_cases h4 : env.P.card = 4
  · exact env.solve_P4 h4
  · exact env.solve_P5 (by omega)

end
