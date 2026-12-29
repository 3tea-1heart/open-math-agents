import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @thatoneguy006

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
Source: https://github.com/lefttosolve2/open-math-agents/pull/217602
The grid notation and the three marks are from the parent by @denstu473.

Delete all five size-eight blocks. Each of them covers the sixteen points
by eight chords, so deletion preserves every incidence through a star.
For the remaining family, consider *individual* possible extensions.
In each case ask for a transversal of at most four rows, excluding the pivot.
Any five simultaneous extensions would then share a second row.

Split according to whether the blocks through 4,5 and 0,1 share a chord.
For a computational approach, enumerate the partitions through each star
and join them subject to the pairwise intersection bound. Prune a partial
choice once at most four extensions remain (take one nonpivot row apiece).
At a leaf, branch on a row in an unhit extension, to depth four. Exploratory
enumeration suggests the bound is sharp. No computation is assumed here.
-/

open Finset
open private Q P S star C L row pivotSupport cross nextCol covers conditions marked HasRow01Match d1032 from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

private lemma row_subset (r : L) : row r ⊆ S := by
  cases r with
  | inl a => exact filter_subset _ _
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).1

private lemma row_card (r : L) : (row r).card = 2 + if r.isLeft then 2 else 0 := by
  cases r with
  | inl a =>
    change (star a).card = 4
    revert a
    decide +kernel
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).2

private lemma unique_row_disjoint {t : Finset L} (h : covers t) :
    (t : Set L).PairwiseDisjoint row := by
  intro l hl m hm hne
  refine disjoint_left.mpr fun s hs hms => hne ?_
  obtain ⟨r, _, hu⟩ := h s (row_subset l hs)
  exact (hu l ⟨hl, hs⟩).trans (hu m ⟨hm, hms⟩).symm

private lemma row_union {t : Finset L} (h : covers t) :
    t.biUnion row = S := by
  ext s
  constructor
  · intro hs
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp hs
    exact row_subset l hl
  · intro hs
    obtain ⟨l, hl, _⟩ := h s hs
    exact mem_biUnion.mpr ⟨l, hl.1, hl.2⟩

private lemma block_weight {t : Finset L} (h : covers t) :
    t.card + (t.filter (fun r => r.isLeft)).card = 8 := by
  have size := card_biUnion (unique_row_disjoint h)
  rw [row_union h, show S.card = 16 by decide +kernel] at size
  simp only [row_card, sum_add_distrib, sum_const, smul_eq_mul] at size
  rw [← sum_filter, sum_const, smul_eq_mul] at size
  omega

private lemma noStar {t : Finset L} (h : covers t) (ht : t.card = 8) (a : Fin 8) :
    Sum.inl a ∉ t := by
  intro ha
  have pos : 0 < (t.filter fun r => r.isLeft).card := card_pos.mpr
    ⟨Sum.inl a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have := block_weight h
  omega

def H1 : Prop :=
  ∀ (b : ↥C) (F : Finset (Finset L)),
    b.val = pivotSupport ∧
    (F.filter (fun t => t.card = 6)).card = 12 ∧
    (F.filter (fun t => t.card = 7)).card = 32 ∧
    (∀ t ∈ F, t.card = 6 ∨ t.card = 7) ∧
    (∀ t ∈ F, covers t) ∧
    (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
    (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
      ∃! t, t ∈ F ∧ Sum.inl a ∈ t ∧ l ∈ t) ∧
    marked b F 2 3 cross ∧ marked b F 6 7 nextCol ∧ HasRow01Match F d1032 →
    (∃ x ∈ F, Sum.inl (4 : Fin 8) ∈ x ∧ Sum.inl (5 : Fin 8) ∈ x ∧
      ∃ y ∈ F, Sum.inl (0 : Fin 8) ∈ y ∧ Sum.inl (1 : Fin 8) ∈ y ∧
      ∃ r : ↥C, Sum.inr r ∈ x ∧ Sum.inr r ∈ y) →
    ∃ H : Finset L, H.card ≤ 4 ∧ Sum.inr b ∉ H ∧
      ∀ t : Finset L, t.card = 8 → Sum.inr b ∈ t → covers t →
        (∀ u ∈ F, ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) →
        ∃ r ∈ H, r ∈ t

def H2 : Prop :=
  ∀ (b : ↥C) (F : Finset (Finset L)),
    b.val = pivotSupport ∧
    (F.filter (fun t => t.card = 6)).card = 12 ∧
    (F.filter (fun t => t.card = 7)).card = 32 ∧
    (∀ t ∈ F, t.card = 6 ∨ t.card = 7) ∧
    (∀ t ∈ F, covers t) ∧
    (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
    (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
      ∃! t, t ∈ F ∧ Sum.inl a ∈ t ∧ l ∈ t) ∧
    marked b F 2 3 cross ∧ marked b F 6 7 nextCol ∧ HasRow01Match F d1032 →
    ¬ (∃ x ∈ F, Sum.inl (4 : Fin 8) ∈ x ∧ Sum.inl (5 : Fin 8) ∈ x ∧
      ∃ y ∈ F, Sum.inl (0 : Fin 8) ∈ y ∧ Sum.inl (1 : Fin 8) ∈ y ∧
      ∃ r : ↥C, Sum.inr r ∈ x ∧ Sum.inr r ∈ y) →
    ∃ H : Finset L, H.card ≤ 4 ∧ Sum.inr b ∉ H ∧
      ∀ t : Finset L, t.card = 8 → Sum.inr b ∈ t → covers t →
        (∀ u ∈ F, ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) →
        ∃ r ∈ H, r ∈ t

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h₁ h₂
  change ¬ ∃ b : ↥C, b.val = pivotSupport ∧ ∃ F, conditions b F ∧
    marked b F 2 3 cross ∧ marked b F 6 7 nextCol ∧ HasRow01Match F d1032
  rintro ⟨b, hb, F, ⟨h6, h7, h8, hs, hc, hl, hp⟩, m23, m67, m01⟩
  let G := F.filter fun t => t.card ≠ 8
  let E := F.filter fun t => t.card = 8
  have keep (t : Finset L) (ht : t ∈ F) (a : Fin 8) (ha : Sum.inl a ∈ t) : t ∈ G :=
    mem_filter.mpr ⟨ht, fun h => noStar (hc t ht) h a ha⟩
  have same (k : ℕ) (hk : k ≠ 8) :
      G.filter (fun t => t.card = k) = F.filter (fun t => t.card = k) := by
    ext t
    simp only [G, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun e => hk (h.2.symm.trans e)⟩, h.2⟩⟩
  have sub : G ⊆ F := filter_subset _ _
  have small : b.val = pivotSupport ∧
    (G.filter (fun t => t.card = 6)).card = 12 ∧
    (G.filter (fun t => t.card = 7)).card = 32 ∧
    (∀ t ∈ G, t.card = 6 ∨ t.card = 7) ∧
    (∀ t ∈ G, covers t) ∧
    (∀ t ∈ G, ∀ u ∈ G, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
    (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
      ∃! t, t ∈ G ∧ Sum.inl a ∈ t ∧ l ∈ t) ∧
    marked b G 2 3 cross ∧ marked b G 6 7 nextCol ∧ HasRow01Match G d1032 := by
    refine ⟨hb, ?_, ?_, ?_, fun t ht => hc t (sub ht),
      fun t ht u hu => hl t (sub ht) u (sub hu), ?_, ?_, ?_, ?_⟩
    · rw [same 6 (by decide), h6]
    · rw [same 7 (by decide), h7]
    · intro t ht
      rcases hs t (sub ht) with h | h | h
      · exact .inl h
      · exact .inr h
      · exact False.elim ((mem_filter.mp ht).2 h.1)
    · intro a l hne hd
      obtain ⟨t, ⟨ht, ha, hr⟩, hu⟩ := hp a l hne hd
      exact ⟨t, ⟨keep t ht a ha, ha, hr⟩, fun u h => hu u ⟨sub h.1, h.2⟩⟩
    · obtain ⟨t, ht, h⟩ := m23
      exact ⟨t, keep t ht 2 h.2.2.1, h⟩
    · obtain ⟨t, ht, h⟩ := m67
      exact ⟨t, keep t ht 6 h.2.2.1, h⟩
    · obtain ⟨t, ht, h⟩ := m01
      exact ⟨t, keep t ht 0 h.1, h⟩
  have bound : ∃ H : Finset L, H.card ≤ 4 ∧ Sum.inr b ∉ H ∧
      ∀ t : Finset L, t.card = 8 → Sum.inr b ∈ t → covers t →
        (∀ u ∈ G, ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) →
        ∃ r ∈ H, r ∈ t := by
    by_cases h : (∃ x ∈ G, Sum.inl (4 : Fin 8) ∈ x ∧ Sum.inl (5 : Fin 8) ∈ x ∧
      ∃ y ∈ G, Sum.inl (0 : Fin 8) ∈ y ∧ Sum.inl (1 : Fin 8) ∈ y ∧
      ∃ r : ↥C, Sum.inr r ∈ x ∧ Sum.inr r ∈ y)
    · exact h₁ b G small h
    · exact h₂ b G small h
  obtain ⟨H, hH, hn, pick⟩ := bound
  have piv (t : Finset L) (ht : t ∈ E) : Sum.inr b ∈ t := by
    obtain ⟨hf, he⟩ := mem_filter.mp ht
    rcases hs t hf with h | h | h
    · omega
    · omega
    · exact h.2
  have existsRow : ∀ t ∈ E, ∃ r ∈ H, r ∈ t := by
    intro t ht
    obtain ⟨hf, he⟩ := mem_filter.mp ht
    apply pick t he (piv t ht) (hc t hf)
    intro u hu
    apply hl t hf u (sub hu)
    rintro rfl
    exact (mem_filter.mp hu).2 he
  let _ : Nonempty L := ⟨.inl 0⟩
  choose! f hf hr using existsRow
  have le : E.card ≤ H.card := by
    apply card_le_card_of_injOn f hf
    intro t ht u hu eq
    by_contra ne
    have common : f t ∈ u := by rw [eq]; exact hr u hu
    have he := hl t (mem_filter.mp ht).1 u (mem_filter.mp hu).1 ne
      (f t) (hr t ht) (Sum.inr b) (piv t ht) common (piv u hu)
    exact hn (he ▸ hf t ht)
  change E.card = 5 at h8
  omega

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
