import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases

/-!
Classify the forced pivot-free 6-block at star pair (3, 6) under
`Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2` (which fixes (1, 2) = pattern 1, (5, 6) = moveChords (pattern 1),
and (2, 7) ∈ {q27 2, q27 3}). Because `¬HasSix F b` forbids
`B = {pt 0 4, pt 1 5}` in any 6-block, (3, 6) has 4 completions `moveChords (q27 m)`,
splitting the 8 pairs (i, m) into 4 balanced cases H1..H4.
-/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2
-- Credit: @carsyng1979

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

open Finset
open scoped BigOperators
open scoped Classical

private abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
private abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
private def pt (i j : Fin 8) (h : i < j := by decide) : P := .inl (.inl ⟨(i,j),h⟩)
private def S : Finset P := ((univ : Finset Q).filter (fun e =>
    (0x3da1087 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
private def star (a : Fin 8) : Finset P := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
private def C : Finset (Finset P) :=
  S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
private abbrev Row := Fin 8 ⊕ ↥C
private abbrev Block := Finset Row
private def row : Row → Finset P := Sum.elim star Subtype.val
private def B : Finset P := {pt 0 4, pt 1 5}

private def Cover (F : Finset Block) : Prop :=
  F.card = 95 ∧
  (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
  (∀ l m, l ≠ m → Disjoint (row l) (row m) → ∃! t, t ∈ F ∧ l ∈ t ∧ m ∈ t) ∧
  (F.filter (fun t => t.card = 6)).card = 12 ∧
  (F.filter (fun t => t.card = 7)).card = 32 ∧
  (F.filter (fun t => t.card = 8)).card = 51

private def HasSix (F : Finset Block) (r : ↥C) : Prop :=
  ∃ t ∈ F, t.card = 6 ∧ Sum.inr r ∈ t

private def Chords (t : Block) : Finset (Finset P) := (t.filter (fun r => r.isRight)).image row

private def At (F : Finset Block) (a d : Fin 8) (cs : Finset (Finset P)) : Prop :=
  ∃ t ∈ F, Sum.inl a ∈ t ∧ Sum.inl d ∈ t ∧ Chords t = cs

private def moveP : Equiv.Perm P :=
  (((((Equiv.swap (pt 0 5) (pt 1 4)).trans (Equiv.swap (pt 0 6) (pt 2 4))).trans
    (Equiv.swap (pt 0 7) (pt 3 4))).trans (Equiv.swap (pt 1 3) (pt 5 7))).trans
    (Equiv.swap (pt 1 6) (pt 2 5))).trans (Equiv.swap (pt 2 3) (pt 6 7))

private def moveChords (cs : Finset (Finset P)) : Finset (Finset P) :=
  cs.image (fun c => c.map moveP.toEmbedding)

private def pattern (i : Fin 3) : Finset (Finset P) :=
  if i = 0 then
    {{pt 0 4, pt 3 7}, {pt 0 5, pt 6 7}, {pt 0 6, pt 5 7}, {pt 0 7, pt 3 4}}
  else if i = 1 then
    {{pt 0 4, pt 5 7}, {pt 0 5, pt 6 7}, {pt 0 6, pt 3 7}, {pt 0 7, pt 3 4}}
  else
    {{pt 0 4, pt 6 7}, {pt 0 5, pt 3 7}, {pt 0 6, pt 5 7}, {pt 0 7, pt 3 4}}

private def q27 (k : Fin 4) : Finset (Finset P) :=
  if k = 0 then
    {{pt 0 4, pt 1 3}, {pt 0 5, pt 1 4}, {pt 0 6, pt 1 5}, {pt 1 6, pt 3 4}}
  else if k = 1 then
    {{pt 0 4, pt 1 3}, {pt 0 5, pt 1 6}, {pt 0 6, pt 1 4}, {pt 1 5, pt 3 4}}
  else if k = 2 then
    {{pt 0 4, pt 1 6}, {pt 0 5, pt 1 3}, {pt 0 6, pt 1 4}, {pt 1 5, pt 3 4}}
  else
    {{pt 0 4, pt 1 6}, {pt 0 5, pt 1 4}, {pt 0 6, pt 1 3}, {pt 1 5, pt 3 4}}

private lemma row_subset (r : Row) : row r ⊆ S := by
  cases r with
  | inl a => exact filter_subset _ _
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).1

private lemma row_card (r : Row) : (row r).card = 2 + if r.isLeft then 2 else 0 := by
  cases r with
  | inl a =>
    change (star a).card = 4
    revert a
    decide +kernel
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).2

private lemma unique_row_disjoint {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    (t : Set Row).PairwiseDisjoint row := by
  intro l hl m hm hne
  refine disjoint_left.mpr fun s hs hms => hne ?_
  obtain ⟨r, _, hu⟩ := h.2.1 t ht s (row_subset l hs)
  exact (hu l ⟨hl, hs⟩).trans (hu m ⟨hm, hms⟩).symm

private lemma row_union {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.biUnion row = S := by
  ext s
  constructor
  · intro hs
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp hs
    exact row_subset l hl
  · intro hs
    obtain ⟨l, hl, _⟩ := h.2.1 t ht s hs
    exact mem_biUnion.mpr ⟨l, hl.1, hl.2⟩

private lemma block_weight {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.card + (t.filter (fun r => r.isLeft)).card = 8 := by
  have size := card_biUnion (unique_row_disjoint h ht)
  rw [row_union h ht, show S.card = 16 by decide +kernel] at size
  simp only [row_card, sum_add_distrib, sum_const, smul_eq_mul] at size
  rw [← sum_filter, sum_const, smul_eq_mul] at size
  omega

private lemma all_sizes {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.card = 6 ∨ t.card = 7 ∨ t.card = 8 := by
  let g := F.filter fun t => t.card = 6 ∨ t.card = 7 ∨ t.card = 8
  have hg : g = ((F.filter (fun t => t.card = 6)) ∪ (F.filter (fun t => t.card = 7))) ∪
      (F.filter (fun t => t.card = 8)) := by ext; simp [g]; tauto
  have d1 : Disjoint (F.filter (fun t => t.card = 6)) (F.filter (fun t => t.card = 7)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    simp only [mem_filter] at hu hv
    omega
  have d2 : Disjoint ((F.filter (fun t => t.card = 6)) ∪ (F.filter (fun t => t.card = 7)))
      (F.filter (fun t => t.card = 8)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    rw [mem_union] at hu
    rcases hu with hu | hu <;> simp only [mem_filter] at hu hv <;> omega
  have hcard : g.card = F.card := by
    rw [hg, card_union_of_disjoint d2, card_union_of_disjoint d1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2, h.1]
  have eq : g = F := eq_of_subset_of_card_le (filter_subset _ _) hcard.ge
  exact (mem_filter.mp (show t ∈ g by rwa [eq])).2

private lemma forced_six {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F)
    {a d : Fin 8} (hne : a ≠ d) (ha : Sum.inl a ∈ t) (hd : Sum.inl d ∈ t) : t.card = 6 := by
  have pair : ({Sum.inl a, Sum.inl d} : Block) ⊆ t.filter (fun r => r.isLeft) := by
    simp [insert_subset_iff, ha, hd]
  have hc := card_le_card pair
  rw [card_pair (Sum.inl_injective.ne hne)] at hc
  rcases all_sizes h ht with hs | hs | hs <;> have hw := block_weight h ht <;> omega

private lemma chord_mem {t : Block} {c : Finset P} : c ∈ Chords t ↔
    ∃ r : ↥C, Sum.inr r ∈ t ∧ r.val = c := by
  rw [Chords, mem_image]
  constructor
  · rintro ⟨r, hr, hc⟩
    cases r with
    | inl a => simp at hr
    | inr q => exact ⟨q, (mem_filter.mp hr).1, hc⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Sum.inr r, mem_filter.mpr ⟨hr, rfl⟩, rfl⟩

private lemma table_36_mem_C {c : Finset P} (hc : c ∈ C)
    (hd : Disjoint c (star 3 ∪ star 6)) (hnb : c ≠ B) :
    c = {pt 0 4, pt 2 5} ∨ c = {pt 0 4, pt 5 7} ∨ c = {pt 0 5, pt 1 4} ∨
    c = {pt 0 5, pt 2 4} ∨ c = {pt 0 7, pt 1 4} ∨ c = {pt 0 7, pt 1 5} ∨
    c = {pt 0 7, pt 2 4} ∨ c = {pt 0 7, pt 2 5} ∨ c = {pt 1 4, pt 2 5} ∨
    c = {pt 1 4, pt 5 7} ∨ c = {pt 1 5, pt 2 4} ∨ c = {pt 2 4, pt 5 7} := by
  have hmem_rem : c ∈ ((S \ (star 3 ∪ star 6)).powersetCard 2 \
      (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)).erase B := by
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hc
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hp
    refine mem_erase.mpr ⟨hnb, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨fun x hx => ?_, hcard⟩, hn⟩⟩
    exact mem_sdiff.mpr ⟨hsub hx, disjoint_left.mp hd hx⟩
  have htbl : ((S \ (star 3 ∪ star 6)).powersetCard 2 \
      (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)).erase B =
      {{pt 0 4, pt 2 5}, {pt 0 4, pt 5 7}, {pt 0 5, pt 1 4}, {pt 0 5, pt 2 4},
       {pt 0 7, pt 1 4}, {pt 0 7, pt 1 5}, {pt 0 7, pt 2 4}, {pt 0 7, pt 2 5},
       {pt 1 4, pt 2 5}, {pt 1 4, pt 5 7}, {pt 1 5, pt 2 4}, {pt 2 4, pt 5 7}} := by
    decide +kernel
  rw [htbl] at hmem_rem
  simpa only [mem_insert, mem_singleton] using hmem_rem

private lemma classify_36 {F : Finset Block} (h : Cover F) {b : ↥C} (hb : b.val = B)
    (hno : ¬HasSix F b) : ∃ m : Fin 4, At F 3 6 (moveChords (q27 m)) := by
  obtain ⟨u, ⟨hu, hu3, hu6⟩, _⟩ := h.2.2.2.1 (Sum.inl (3 : Fin 8)) (Sum.inl (6 : Fin 8))
    (by decide) (by decide +kernel)
  have hus := forced_six h hu (by decide : (3 : Fin 8) ≠ 6) hu3 hu6
  have hnotB : ∀ r : ↥C, Sum.inr r ∈ u → r.val ≠ B := by
    intro r hru hrval
    have hreq : r = b := Subtype.ext (hrval.trans hb.symm)
    subst hreq
    exact hno ⟨u, hu, hus, hru⟩
  have hleft : u.filter (fun r => r.isLeft) = {Sum.inl 3, Sum.inl 6} := by
    apply (eq_of_subset_of_card_le (s := ({Sum.inl 3, Sum.inl 6} : Block)) ?_ ?_).symm
    · simp [insert_subset_iff, hu3, hu6]
    · rw [card_pair (by decide : (Sum.inl (3 : Fin 8) : Row) ≠ Sum.inl 6)]
      have hw := block_weight h hu
      omega
  have hright : (u.filter (fun r => r.isRight)).card = 4 := by
    have hsplit := card_filter_add_card_filter_not (s := u) (fun r : Row => r.isLeft = true)
    have heq : u.filter (fun r => ¬r.isLeft = true) = u.filter (fun r => r.isRight) := by
      ext r; cases r <;> simp
    rw [hleft, heq, card_pair (by decide : (Sum.inl (3 : Fin 8) : Row) ≠ Sum.inl 6), hus] at hsplit
    omega
  have hcc : (Chords u).card = 4 := by
    rw [Chords, card_image_of_injOn, hright]
    intro r hr s hs heq
    cases r with
    | inl i => simp at hr
    | inr r =>
      cases s with
      | inl i => simp at hs
      | inr s => exact congrArg Sum.inr (Subtype.ext heq)
  have hsep {c : Finset P} (hc : c ∈ Chords u) : Disjoint c (star 3 ∪ star 6) := by
    obtain ⟨r, hr, rfl⟩ := chord_mem.mp hc
    apply disjoint_left.mpr
    intro x hxr hx
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp (unique_row_disjoint h hu hr hu3 (by simp)) hxr hx
    · exact disjoint_left.mp (unique_row_disjoint h hu hr hu6 (by simp)) hxr hx
  have hpair_disj {c d : Finset P} (hc : c ∈ Chords u) (hd : d ∈ Chords u) (hne : c ≠ d) :
      Disjoint c d := by
    obtain ⟨r, hr, rfl⟩ := chord_mem.mp hc
    obtain ⟨s, hs, rfl⟩ := chord_mem.mp hd
    exact unique_row_disjoint h hu hr hs (fun eq => hne (by cases eq; rfl))
  have hcover_pt {x : P} (hx : x ∈ S) (hnx : x ∉ star 3 ∪ star 6) :
      ∃ c ∈ Chords u, x ∈ c := by
    obtain ⟨r, ⟨hr, hxr⟩, _⟩ := h.2.1 u hu x hx
    cases r with
    | inl i =>
      have hl : (Sum.inl i : Row) ∈ u.filter (fun r => r.isLeft) := mem_filter.mpr ⟨hr, rfl⟩
      rw [hleft, mem_insert, mem_singleton] at hl
      rcases hl with heq | heq
      · cases heq; exact (hnx (mem_union_left _ hxr)).elim
      · cases heq; exact (hnx (mem_union_right _ hxr)).elim
    | inr c => exact ⟨c.val, chord_mem.mpr ⟨c, hr, rfl⟩, hxr⟩
  have hlist_in {c : Finset P} (hc : c ∈ Chords u) :
      c = {pt 0 4, pt 2 5} ∨ c = {pt 0 4, pt 5 7} ∨ c = {pt 0 5, pt 1 4} ∨
      c = {pt 0 5, pt 2 4} ∨ c = {pt 0 7, pt 1 4} ∨ c = {pt 0 7, pt 1 5} ∨
      c = {pt 0 7, pt 2 4} ∨ c = {pt 0 7, pt 2 5} ∨ c = {pt 1 4, pt 2 5} ∨
      c = {pt 1 4, pt 5 7} ∨ c = {pt 1 5, pt 2 4} ∨ c = {pt 2 4, pt 5 7} := by
    obtain ⟨r, hr, rfl⟩ := chord_mem.mp hc
    exact table_36_mem_C r.property (hsep hc) (hnotB r hr)
  have hclose (c1 c2 c3 c4 : Finset P) (hc1 : c1 ∈ Chords u) (hc2 : c2 ∈ Chords u)
      (hc3 : c3 ∈ Chords u) (hc4 : c4 ∈ Chords u)
      (h4card : ({c1, c2, c3, c4} : Finset (Finset P)).card = 4) :
      Chords u = {c1, c2, c3, c4} := by
    have hsub : ({c1, c2, c3, c4} : Finset (Finset P)) ⊆ Chords u := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    exact (eq_of_subset_of_card_le hsub (by rw [hcc, h4card])).symm
  have not_share {c d : Finset P} (hc : c ∈ Chords u) (hd : d ∈ Chords u)
      (x : P) (hxc : x ∈ c) (hxd : x ∈ d) (hne : c ≠ d) : False :=
    disjoint_left.mp (hpair_disj hc hd hne) hxc hxd
  -- Exact constructive branching on the 8 remaining points
  obtain ⟨c04, hc04, hp04⟩ := hcover_pt (x := pt 0 4) (by decide +kernel) (by decide +kernel)
  obtain ⟨c57, hc57, hp57⟩ := hcover_pt (x := pt 5 7) (by decide +kernel) (by decide +kernel)
  obtain ⟨c15, hc15, hp15⟩ := hcover_pt (x := pt 1 5) (by decide +kernel) (by decide +kernel)
  obtain ⟨c05, hc05, hp05⟩ := hcover_pt (x := pt 0 5) (by decide +kernel) (by decide +kernel)
  obtain ⟨c14, hc14, hp14⟩ := hcover_pt (x := pt 1 4) (by decide +kernel) (by decide +kernel)
  obtain ⟨c24, hc24, hp24⟩ := hcover_pt (x := pt 2 4) (by decide +kernel) (by decide +kernel)
  obtain ⟨c07, hc07, hp07⟩ := hcover_pt (x := pt 0 7) (by decide +kernel) (by decide +kernel)
  have h04_two : c04 = {pt 0 4, pt 2 5} ∨ c04 = {pt 0 4, pt 5 7} := by
    rcases hlist_in hc04 with h | h | h | h | h | h | h | h | h | h | h | h
    · left; exact h
    · right; exact h
    all_goals (subst h; exfalso; revert hp04; decide +kernel)
  have h57_two (h04 : c04 = {pt 0 4, pt 2 5}) :
      c57 = {pt 1 4, pt 5 7} ∨ c57 = {pt 2 4, pt 5 7} := by
    rcases hlist_in hc57 with h | h | h | h | h | h | h | h | h | h | h | h
    · subst h; exfalso; revert hp57; decide +kernel
    · subst h; subst h04; exfalso; exact not_share hc04 hc57 (pt 0 4) (by simp) (by simp) (by decide +kernel)
    · subst h; exfalso; revert hp57; decide +kernel
    · subst h; exfalso; revert hp57; decide +kernel
    · subst h; exfalso; revert hp57; decide +kernel
    · subst h; exfalso; revert hp57; decide +kernel
    · subst h; exfalso; revert hp57; decide +kernel
    · subst h; exfalso; revert hp57; decide +kernel
    · subst h; exfalso; revert hp57; decide +kernel
    · left; exact h
    · subst h; exfalso; revert hp57; decide +kernel
    · right; exact h
  have h15_two : c15 = {pt 0 7, pt 1 5} ∨ c15 = {pt 1 5, pt 2 4} := by
    rcases hlist_in hc15 with h | h | h | h | h | h | h | h | h | h | h | h
    · subst h; exfalso; revert hp15; decide +kernel
    · subst h; exfalso; revert hp15; decide +kernel
    · subst h; exfalso; revert hp15; decide +kernel
    · subst h; exfalso; revert hp15; decide +kernel
    · subst h; exfalso; revert hp15; decide +kernel
    · left; exact h
    · subst h; exfalso; revert hp15; decide +kernel
    · subst h; exfalso; revert hp15; decide +kernel
    · subst h; exfalso; revert hp15; decide +kernel
    · subst h; exfalso; revert hp15; decide +kernel
    · right; exact h
    · subst h; exfalso; revert hp15; decide +kernel
  have h05_two : c05 = {pt 0 5, pt 1 4} ∨ c05 = {pt 0 5, pt 2 4} := by
    rcases hlist_in hc05 with h | h | h | h | h | h | h | h | h | h | h | h
    · subst h; exfalso; revert hp05; decide +kernel
    · subst h; exfalso; revert hp05; decide +kernel
    · left; exact h
    · right; exact h
    all_goals (subst h; exfalso; revert hp05; decide +kernel)
  have h24_of :
      c24 = {pt 0 5, pt 2 4} ∨ c24 = {pt 0 7, pt 2 4} ∨
      c24 = {pt 1 5, pt 2 4} ∨ c24 = {pt 2 4, pt 5 7} := by
    rcases hlist_in hc24 with e | e | e | e | e | e | e | e | e | e | e | e
    · subst e; exfalso; revert hp24; decide +kernel
    · subst e; exfalso; revert hp24; decide +kernel
    · subst e; exfalso; revert hp24; decide +kernel
    · left; exact e
    · subst e; exfalso; revert hp24; decide +kernel
    · subst e; exfalso; revert hp24; decide +kernel
    · right; left; exact e
    · subst e; exfalso; revert hp24; decide +kernel
    · subst e; exfalso; revert hp24; decide +kernel
    · subst e; exfalso; revert hp24; decide +kernel
    · right; right; left; exact e
    · right; right; right; exact e
  have h14_four :
      c14 = {pt 0 5, pt 1 4} ∨ c14 = {pt 0 7, pt 1 4} ∨
      c14 = {pt 1 4, pt 2 5} ∨ c14 = {pt 1 4, pt 5 7} := by
    rcases hlist_in hc14 with e | e | e | e | e | e | e | e | e | e | e | e
    · subst e; exfalso; revert hp14; decide +kernel
    · subst e; exfalso; revert hp14; decide +kernel
    · left; exact e
    · subst e; exfalso; revert hp14; decide +kernel
    · right; left; exact e
    · subst e; exfalso; revert hp14; decide +kernel
    · subst e; exfalso; revert hp14; decide +kernel
    · subst e; exfalso; revert hp14; decide +kernel
    · right; right; left; exact e
    · right; right; right; exact e
    · subst e; exfalso; revert hp14; decide +kernel
    · subst e; exfalso; revert hp14; decide +kernel
  have h07_four :
      c07 = {pt 0 7, pt 1 4} ∨ c07 = {pt 0 7, pt 1 5} ∨
      c07 = {pt 0 7, pt 2 4} ∨ c07 = {pt 0 7, pt 2 5} := by
    rcases hlist_in hc07 with e | e | e | e | e | e | e | e | e | e | e | e
    · subst e; exfalso; revert hp07; decide +kernel
    · subst e; exfalso; revert hp07; decide +kernel
    · subst e; exfalso; revert hp07; decide +kernel
    · subst e; exfalso; revert hp07; decide +kernel
    · left; exact e
    · right; left; exact e
    · right; right; left; exact e
    · right; right; right; exact e
    · subst e; exfalso; revert hp07; decide +kernel
    · subst e; exfalso; revert hp07; decide +kernel
    · subst e; exfalso; revert hp07; decide +kernel
    · subst e; exfalso; revert hp07; decide +kernel
  rcases h04_two with h04 | h04
  · -- c04 = {pt 0 4, pt 2 5}
    rcases h57_two h04 with h57 | h57
    · -- c57 = {pt 1 4, pt 5 7} => q27 2
      rcases h15_two with h15 | h15
      · rcases h05_two with h05 | h05
        · subst h57 h05; exfalso; exact not_share hc57 hc05 (pt 1 4) (by simp) (by simp) (by decide +kernel)
        · subst h04 h57 h15 h05
          have heq := hclose _ _ _ _ hc04 hc57 hc15 hc05 (by decide +kernel)
          have hq : moveChords (q27 2) = {{pt 0 4, pt 2 5}, {pt 1 4, pt 5 7}, {pt 0 7, pt 1 5}, {pt 0 5, pt 2 4}} := by decide +kernel
          exact ⟨2, u, hu, hu3, hu6, heq.trans hq.symm⟩
      · rcases h05_two with h05 | h05
        · subst h57 h05; exfalso; exact not_share hc57 hc05 (pt 1 4) (by simp) (by simp) (by decide +kernel)
        · subst h15 h05; exfalso; exact not_share hc15 hc05 (pt 2 4) (by simp) (by simp) (by decide +kernel)
    · -- c57 = {pt 2 4, pt 5 7} => q27 3
      rcases h05_two with h05 | h05
      · rcases h15_two with h15 | h15
        · subst h04 h57 h05 h15
          have heq := hclose _ _ _ _ hc04 hc57 hc05 hc15 (by decide +kernel)
          have hq : moveChords (q27 3) = {{pt 0 4, pt 2 5}, {pt 2 4, pt 5 7}, {pt 0 5, pt 1 4}, {pt 0 7, pt 1 5}} := by decide +kernel
          exact ⟨3, u, hu, hu3, hu6, heq.trans hq.symm⟩
        · subst h57 h15; exfalso; exact not_share hc57 hc15 (pt 2 4) (by simp) (by simp) (by decide +kernel)
      · subst h57 h05; exfalso; exact not_share hc57 hc05 (pt 2 4) (by simp) (by simp) (by decide +kernel)
  · -- c04 = {pt 0 4, pt 5 7}
    rcases h15_two with h15 | h15
    · -- c15 = {pt 0 7, pt 1 5} => q27 1
      rcases h05_two with h05 | h05
      · rcases h24_of with h24 | h24 | h24 | h24
        · subst h05 h24; exfalso; exact not_share hc05 hc24 (pt 0 5) (by simp) (by simp) (by decide +kernel)
        · subst h15 h24; exfalso; exact not_share hc15 hc24 (pt 0 7) (by simp) (by simp) (by decide +kernel)
        · subst h15 h24; exfalso; exact not_share hc15 hc24 (pt 1 5) (by simp) (by simp) (by decide +kernel)
        · subst h04 h24; exfalso; exact not_share hc04 hc24 (pt 5 7) (by simp) (by simp) (by decide +kernel)
      · rcases h14_four with h14 | h14 | h14 | h14
        · subst h05 h14; exfalso; exact not_share hc05 hc14 (pt 0 5) (by simp) (by simp) (by decide +kernel)
        · subst h15 h14; exfalso; exact not_share hc15 hc14 (pt 0 7) (by simp) (by simp) (by decide +kernel)
        · subst h04 h15 h05 h14
          have heq := hclose _ _ _ _ hc04 hc15 hc05 hc14 (by decide +kernel)
          have hq : moveChords (q27 1) = {{pt 0 4, pt 5 7}, {pt 0 7, pt 1 5}, {pt 0 5, pt 2 4}, {pt 1 4, pt 2 5}} := by decide +kernel
          exact ⟨1, u, hu, hu3, hu6, heq.trans hq.symm⟩
        · subst h04 h14; exfalso; exact not_share hc04 hc14 (pt 5 7) (by simp) (by simp) (by decide +kernel)
    · -- c15 = {pt 1 5, pt 2 4} => q27 0
      rcases h05_two with h05 | h05
      · rcases h07_four with h07 | h07 | h07 | h07
        · subst h05 h07; exfalso; exact not_share hc05 hc07 (pt 1 4) (by simp) (by simp) (by decide +kernel)
        · subst h15 h07; exfalso; exact not_share hc15 hc07 (pt 1 5) (by simp) (by simp) (by decide +kernel)
        · subst h15 h07; exfalso; exact not_share hc15 hc07 (pt 2 4) (by simp) (by simp) (by decide +kernel)
        · subst h04 h15 h05 h07
          have heq := hclose _ _ _ _ hc04 hc15 hc05 hc07 (by decide +kernel)
          have hq : moveChords (q27 0) = {{pt 0 4, pt 5 7}, {pt 1 5, pt 2 4}, {pt 0 5, pt 1 4}, {pt 0 7, pt 2 5}} := by decide +kernel
          exact ⟨0, u, hu, hu3, hu6, heq.trans hq.symm⟩
      · subst h15 h05; exfalso; exact not_share hc15 hc05 (pt 2 4) (by simp) (by simp) (by decide +kernel)

private def ExcludeSym (i : Fin 4) (js : Finset (Fin 4)) : Prop :=
  ¬ ∃ b : ↥C, b.val = B ∧ ∃ F : Finset Block, Cover F ∧ (¬HasSix F b) ∧
    At F 1 2 (pattern 1) ∧ At F 5 6 (moveChords (pattern 1)) ∧
    At F 2 7 (q27 i) ∧ ∃ j ∈ js, At F 3 6 (moveChords (q27 j))

def H1 : Prop := ExcludeSym 2 {0, 1}
def H2 : Prop := ExcludeSym 2 {2, 3}
def H3 : Prop := ExcludeSym 3 {0, 1}
def H4 : Prop := ExcludeSym 3 {2, 3}

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  rintro ⟨b, hb, F, hcov, hno, ha, hd, k, hk, he⟩
  obtain ⟨m, hf⟩ := classify_36 hcov hb hno
  change k ∈ ({2, 3} : Finset (Fin 4)) at hk
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · fin_cases m
    · exact h1 ⟨b, hb, F, hcov, hno, ha, hd, he, 0, by decide, hf⟩
    · exact h1 ⟨b, hb, F, hcov, hno, ha, hd, he, 1, by decide, hf⟩
    · exact h2 ⟨b, hb, F, hcov, hno, ha, hd, he, 2, by decide, hf⟩
    · exact h2 ⟨b, hb, F, hcov, hno, ha, hd, he, 3, by decide, hf⟩
  · fin_cases m
    · exact h3 ⟨b, hb, F, hcov, hno, ha, hd, he, 0, by decide, hf⟩
    · exact h3 ⟨b, hb, F, hcov, hno, ha, hd, he, 1, by decide, hf⟩
    · exact h4 ⟨b, hb, F, hcov, hno, ha, hd, he, 2, by decide, hf⟩
    · exact h4 ⟨b, hb, F, hcov, hno, ha, hd, he, 3, by decide, hf⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
