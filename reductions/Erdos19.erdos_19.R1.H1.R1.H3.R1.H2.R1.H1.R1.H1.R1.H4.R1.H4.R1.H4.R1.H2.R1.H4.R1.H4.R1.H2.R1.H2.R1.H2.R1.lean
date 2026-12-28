import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-! Part 1 helpers for H4.R1.H4.R1.H2.R1.H2.R1 -/

section

open Finset
open scoped Classical
open E19H44Core E19H44H2

namespace E19H44H2R1

private abbrev Block13 := Finset (Fin 13)

private def mkL3 (L : Finset Block13) : Finset Block13 :=
  L.filter fun b => 3 ≤ b.card

private def mkL4 (L : Finset Block13) : Finset Block13 :=
  L.filter fun b => b.card = 4

private def mkD4 (L : Finset Block13) (v : Fin 13) : ℕ :=
  (L.filter fun b => b.card = 4 ∧ v ∈ b).card

private def mkD3 (L : Finset Block13) (v : Fin 13) : ℕ :=
  (L.filter fun b => b.card = 3 ∧ v ∈ b).card

private def mkD2 (L : Finset Block13) (v : Fin 13) : ℕ :=
  (L.filter fun b => b.card = 2 ∧ v ∈ b).card

private def mkU {k : ℕ} (L : Finset Block13) (c3 : ↑(mkL3 L) → Fin k) (c : Fin k) : Finset (Fin 13) :=
  (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).biUnion fun b => b.1

private def mkRv (L : Finset Block13) (v : Fin 13) : Finset (Fin 13) :=
  Finset.univ.filter fun w : Fin 13 => ({v, w} : Block13) ∈ L.filter fun e => e.card = 2

private lemma shrink_surj_col {α : Type*} [Fintype α] (adj : α → α → Prop) :
    ∀ {k : ℕ} (c : α → Fin k),
      (∀ a b, a ≠ b → adj a b → c a ≠ c b) →
      ∃ k' ≤ k, ∃ c' : α → Fin k',
        (∀ a b, a ≠ b → adj a b → c' a ≠ c' b) ∧ Function.Surjective c'
  | 0, c, hc => ⟨0, le_rfl, c, hc, fun y => Fin.elim0 y⟩
  | k + 1, c, hc => by
    by_cases hsurj : Function.Surjective c
    · exact ⟨k + 1, le_rfl, c, hc, hsurj⟩
    · simp only [Function.Surjective, not_forall] at hsurj
      obtain ⟨j0, hj0⟩ := hsurj
      let c1 : α → Fin k := fun a =>
        if h : (c a).1 < j0.1 then ⟨(c a).1, by have := j0.2; omega⟩
        else ⟨(c a).1 - 1, by
          have ha := (c a).2
          have hne : (c a).1 ≠ j0.1 := fun heq => hj0 ⟨a, Fin.ext heq⟩
          omega⟩
      have hc1 : ∀ a b, a ≠ b → adj a b → c1 a ≠ c1 b := fun a b hne hadj heq => by
        have hnea : (c a).1 ≠ j0.1 := fun h => hj0 ⟨a, Fin.ext h⟩
        have hneb : (c b).1 ≠ j0.1 := fun h => hj0 ⟨b, Fin.ext h⟩
        have hv := congrArg Fin.val heq
        dsimp only [c1] at hv
        by_cases ha : (c a).1 < j0.1 <;> by_cases hb : (c b).1 < j0.1
        · simp only [dif_pos ha, dif_pos hb] at hv; exact hc a b hne hadj (Fin.ext hv)
        · simp only [dif_pos ha, dif_neg hb] at hv; omega
        · simp only [dif_neg ha, dif_pos hb] at hv; omega
        · simp only [dif_neg ha, dif_neg hb] at hv; exact hc a b hne hadj (Fin.ext (by omega))
      obtain ⟨k', hk', c', hc', hsurj'⟩ := shrink_surj_col adj c1 hc1
      exact ⟨k', hk'.trans (Nat.le_succ k), c', hc', hsurj'⟩

private lemma pair_mem_L2_iff (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v w : Fin 13) :
    w ∈ mkRv L v ↔ (w ≠ v ∧ ∀ b ∈ mkL3 L, v ∈ b → w ∉ b) := by
  simp only [mkRv, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hpL, hpc⟩
    have hne : w ≠ v := by
      intro rfl; rw [Finset.pair_eq_singleton, card_singleton] at hpc; omega
    refine ⟨hne, fun b hb hvb hwb => ?_⟩
    obtain ⟨hbL, hb3⟩ := mem_filter.mp hb
    have hbne : ({v, w} : Block13) ≠ b := fun h => by rw [← h] at hb3; omega
    have hsub : ({v, w} : Block13) ⊆ ({v, w} : Block13) ∩ b := fun z hz => by
      refine mem_inter.mpr ⟨hz, ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact hvb
      · rw [mem_singleton.mp hz]; exact hwb
    have h2 : 2 ≤ (({v, w} : Block13) ∩ b).card := hpc ▸ card_le_card hsub
    have := hlin _ hpL b hbL hbne; omega
  · rintro ⟨hne, hno3⟩
    obtain ⟨e, heL, hve, hwe⟩ := hcov v w hne.symm
    have he2 : e.card = 2 := by
      have hge := hsize e heL
      by_contra hne2
      have hge3 : 3 ≤ e.card := by omega
      exact hno3 e (mem_filter.mpr ⟨heL, hge3⟩) hve hwe
    have hsub : ({v, w} : Block13) ⊆ e := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact hve
      · rw [mem_singleton.mp hz]; exact hwe
    have heq : ({v, w} : Block13) = e :=
      Finset.eq_of_subset_of_card_le hsub (by rw [he2, card_pair hne.symm])
    exact ⟨heq ▸ heL, card_pair hne.symm⟩

private lemma mkRv_card (L : Finset Block13) (v : Fin 13) :
    (mkRv L v).card = mkD2 L v := by
  have hinj : ∀ w₁ ∈ mkRv L v, ∀ w₂ ∈ mkRv L v, ({v, w₁} : Block13) = {v, w₂} → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : ({v, w₁} : Block13).card = 2 := (mem_filter.mp (mem_filter.mp hw₁).2).2
    have hne1 : w₁ ≠ v := by intro rfl; rw [Finset.pair_eq_singleton, card_singleton] at h1; omega
    have hm : w₁ ∈ ({v, w₂} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
    rcases mem_insert.mp hm with rfl | hm2
    · exact absurd rfl hne1
    · exact mem_singleton.mp hm2
  refine Finset.card_bij (fun w _ => ({v, w} : Block13)) ?_ hinj ?_
  · intro w hw
    obtain ⟨heL, he2⟩ := mem_filter.mp (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨heL, he2, mem_insert_self v {w}⟩
  · intro e he
    obtain ⟨heL, he2, hve⟩ := mem_filter.mp he
    have her : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, he2]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp her
    have hwm : w ∈ e.erase v := hw ▸ mem_singleton_self w
    obtain ⟨hwv, hwe⟩ := mem_erase.mp hwm
    have heq : ({v, w} : Block13) = e := by
      rw [← insert_erase hve, hw]
    exact ⟨w, mem_filter.mpr ⟨mem_univ w, mem_filter.mpr ⟨heq ▸ heL, heq ▸ he2⟩⟩, heq⟩

private lemma mkRv_avail_eq {k : ℕ} (L : Finset Block13)
    (c3 : ↑(mkL3 L) → Fin k) (v : Fin 13) (c : Fin k) (hvU : v ∉ mkU L c3 c) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ∀ b, c3 b = c → Disjoint e b.1).card =
    (mkRv L v \ mkU L c3 c).card := by
  symm
  refine Finset.card_bij (fun w _ => ({v, w} : Block13)) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hwR, hwU⟩ := mem_sdiff.mp hw
    obtain ⟨heL, he2⟩ := mem_filter.mp (mem_filter.mp hwR).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, mem_insert_self v {w}⟩, fun b hb => ?_⟩
    rw [Finset.disjoint_left]; intro z hz hzb
    have hzU : z ∈ mkU L c3 c := mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩, hzb⟩
    rcases mem_insert.mp hz with rfl | hz2
    · exact hvU hzU
    · rw [mem_singleton.mp hz2] at hzU; exact hwU hzU
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 : ({v, w₁} : Block13).card = 2 := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hw₁).1).2).2
    have hne1 : w₁ ≠ v := by intro rfl; rw [Finset.pair_eq_singleton, card_singleton] at h1; omega
    have hm : w₁ ∈ ({v, w₂} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
    rcases mem_insert.mp hm with rfl | hm2
    · exact absurd rfl hne1
    · exact mem_singleton.mp hm2
  · intro e he
    obtain ⟨he2v, hdisj⟩ := mem_filter.mp he
    obtain ⟨heL, he2, hve⟩ := mem_filter.mp he2v
    have her : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, he2]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp her
    have heq : ({v, w} : Block13) = e := by rw [← insert_erase hve, hw]
    have hwR : w ∈ mkRv L v := mem_filter.mpr ⟨mem_univ w, mem_filter.mpr ⟨heq ▸ heL, heq ▸ he2⟩⟩
    have hwU : w ∉ mkU L c3 c := by
      intro hmem; obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hmem
      exact Finset.disjoint_left.mp (hdisj b (mem_filter.mp hb).2)
        (heq ▸ mem_insert_of_mem (mem_singleton_self w)) hwb
    exact ⟨w, mem_sdiff.mpr ⟨hwR, hwU⟩, heq⟩

private lemma mkU_card_eq_sum {k : ℕ} (L : Finset Block13)
    (c3 : ↑(mkL3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c : Fin k) :
    (mkU L c3 c).card = ∑ b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = c), b.1.card := by
  refine card_biUnion fun A hA B hB hAB => ?_
  show Disjoint A.1 B.1
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  exact hc3 A B hAB (Finset.nonempty_iff_ne_empty.mpr hne)
    ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)

private lemma sum_Rv_inter_U_eq {k : ℕ} (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(mkL3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (v : Fin 13) :
    ∑ c : Fin k, (mkRv L v ∩ mkU L c3 c).card = ∑ w ∈ mkRv L v, (mkD4 L w + mkD3 L w) := by
  have hL3_deg : ∀ w : Fin 13,
      (Finset.univ.filter fun c : Fin k => w ∈ mkU L c3 c).card = mkD4 L w + mkD3 L w := fun w => by
    have h1 : (Finset.univ.filter fun c : Fin k => w ∈ mkU L c3 c).card =
        (Finset.univ.filter fun b : ↑(mkL3 L) => w ∈ b.1).card := by
      symm
      refine Finset.card_bij (fun b _ => c3 b) ?_ ?_ ?_
      · intro b hb; exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, rfl⟩, (mem_filter.mp hb).2⟩⟩
      · intro a ha b hb heq
        by_contra hne
        exact hc3 a b hne ⟨w, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ heq
      · intro c hc; obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp (mem_filter.mp hc).2
        exact ⟨b, mem_filter.mpr ⟨mem_univ _, hwb⟩, (mem_filter.mp hb).2⟩
    have h2 : (Finset.univ.filter fun b : ↑(mkL3 L) => w ∈ b.1).card =
        ((mkL3 L).filter fun b => w ∈ b).card := by
      refine Finset.card_bij (fun b _ => b.1) (fun b hb => mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩)
        (fun a _ b _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)
    have hsp : (mkL3 L).filter (fun b => w ∈ b) =
        (L.filter fun b => b.card = 4 ∧ w ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ w ∈ b) := by
      ext b; simp only [mkL3, mem_filter, mem_union]; constructor
      · rintro ⟨⟨hbL, hb3⟩, hwb⟩
        have hb4' := hb4 b hbL
        by_cases h4 : b.card = 4
        · left; exact ⟨hbL, h4, hwb⟩
        · right; exact ⟨hbL, by omega, hwb⟩
      · rintro (⟨hbL, hb4', hwb⟩ | ⟨hbL, hb3', hwb⟩) <;> exact ⟨⟨hbL, by omega⟩, hwb⟩
    have hdj : Disjoint (L.filter fun b => b.card = 4 ∧ w ∈ b) (L.filter fun b => b.card = 3 ∧ w ∈ b) := by
      rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
    rw [h1, h2, hsp, card_union_of_disjoint hdj]
    rfl
  calc ∑ c : Fin k, (mkRv L v ∩ mkU L c3 c).card
      = ∑ c : Fin k, ∑ w ∈ mkRv L v, if w ∈ mkU L c3 c then 1 else 0 := by
          refine sum_congr rfl fun c _ => ?_
          rw [← card_filter, Finset.filter_mem_eq_inter]
    _ = ∑ w ∈ mkRv L v, ∑ c : Fin k, if w ∈ mkU L c3 c then 1 else 0 := sum_comm
    _ = ∑ w ∈ mkRv L v, (Finset.univ.filter fun c : Fin k => w ∈ mkU L c3 c).card := by
          refine sum_congr rfl fun w _ => ?_; rw [← card_filter]
    _ = ∑ w ∈ mkRv L v, (mkD4 L w + mkD3 L w) := sum_congr rfl fun w _ => hL3_deg w

private lemma S_card_eq {k : ℕ} (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(mkL3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (v : Fin 13) :
    (Finset.univ.filter fun c : Fin k => v ∉ mkU L c3 c).card + (mkD4 L v + mkD3 L v) = k := by
  have hblk : (Finset.univ.filter fun c : Fin k => v ∈ mkU L c3 c).card = mkD4 L v + mkD3 L v := by
    have h1 : (Finset.univ.filter fun c : Fin k => v ∈ mkU L c3 c).card =
        (Finset.univ.filter fun b : ↑(mkL3 L) => v ∈ b.1).card := by
      symm
      refine Finset.card_bij (fun b _ => c3 b) ?_ ?_ ?_
      · intro b hb; exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, rfl⟩, (mem_filter.mp hb).2⟩⟩
      · intro a ha b hb heq; by_contra hne
        exact hc3 a b hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ heq
      · intro c hc; obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp (mem_filter.mp hc).2
        exact ⟨b, mem_filter.mpr ⟨mem_univ _, hvb⟩, (mem_filter.mp hb).2⟩
    have h2 : (Finset.univ.filter fun b : ↑(mkL3 L) => v ∈ b.1).card =
        ((mkL3 L).filter fun b => v ∈ b).card :=
      Finset.card_bij (fun b _ => b.1) (fun b hb => mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩)
        (fun a _ b _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)
    have hsp : (mkL3 L).filter (fun b => v ∈ b) =
        (L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
      ext b; simp only [mkL3, mem_filter, mem_union]; constructor
      · rintro ⟨⟨hbL, hb3⟩, hvb⟩
        have hb4' := hb4 b hbL
        by_cases h4 : b.card = 4
        · left; exact ⟨hbL, h4, hvb⟩
        · right; exact ⟨hbL, by omega, hvb⟩
      · rintro (⟨hbL, hb4', hvb⟩ | ⟨hbL, hb3', hvb⟩) <;> exact ⟨⟨hbL, by omega⟩, hvb⟩
    have hdj : Disjoint (L.filter fun b => b.card = 4 ∧ v ∈ b) (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
      rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
    rw [h1, h2, hsp, card_union_of_disjoint hdj]
    rfl
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun c => v ∈ mkU L c3 c)
  rw [card_univ, Fintype.card_fin, hblk] at hcomp; omega

/-- Helper: sort a finite set `S` of size `s` by ascending `f : α → ℕ`, so the top `nd` elements
    satisfy `f(e j) ≥ base + j` iff no `j < nd` has `(s - nd) + j + 1` elements with `f < base + j`. -/
private lemma exists_top_nd_order {α : Type*} [LinearOrder α]
    (S : Finset α) (f : α → ℕ) (base nd : ℕ) (hnd : nd ≤ S.card)
    (hgood : ∀ j : ℕ, j < nd →
      ¬ ((S.card - nd) + j + 1 ≤ (S.filter fun x => f x < base + j).card)) :
    ∃ T ⊆ S, T.card = nd ∧ ∃ e : Fin nd ≃ ↑T,
      (∀ j : Fin nd, base + j.1 ≤ f (e j).1) ∧
      (∀ i j : Fin nd, i.1 ≤ j.1 → f (e i).1 ≤ f (e j).1) ∧
      (∀ x ∈ S \ T, ∀ y ∈ T, f x ≤ f y) := by
  let r : α → α → Prop := fun a b => f a < f b ∨ (f a = f b ∧ a ≤ b)
  have hr_tot : Std.Total r := ⟨fun a b => by
    rcases lt_trichotomy (f a) (f b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)⟩
  have hr_tr : IsTrans α r := ⟨fun a b c hab hbc => by
    rcases hab with hab | ⟨heq1, hle1⟩ <;> rcases hbc with hbc | ⟨heq2, hle2⟩
    · exact Or.inl (lt_trans hab hbc)
    · exact Or.inl (heq2 ▸ hab)
    · exact Or.inl (heq1.symm ▸ hbc)
    · exact Or.inr ⟨heq1.trans heq2, le_trans hle1 hle2⟩⟩
  have hr_anti : Std.Antisymm r := ⟨fun a b hab hba => by
    rcases hab with hab | ⟨_, hle1⟩ <;> rcases hba with hba | ⟨_, hle2⟩
    · exact absurd (lt_trans hab hba) (lt_irrefl _)
    · exact absurd hab (by omega)
    · exact absurd hba (by omega)
    · exact le_antisymm hle1 hle2⟩
  have hr_le : ∀ a b, r a b → f a ≤ f b := fun a b h => by
    rcases h with h | ⟨h, _⟩ <;> omega
  let l := S.sort r
  have hl_len : l.length = S.card := Finset.length_sort r
  have hl_nd : l.Nodup := Finset.sort_nodup S r
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ S := fun x => Finset.mem_sort r
  have hl_sorted : l.Pairwise r := Finset.pairwise_sort S r
  let off := S.card - nd
  let g : Fin nd → α := fun j => l.get ⟨off + j.1, by omega⟩
  have hg_inj : Function.Injective g := fun i j hij => by
    have := (List.nodup_iff_injective_get.mp hl_nd) hij
    exact Fin.ext (by have := congrArg Fin.val this; dsimp only at this; omega)
  let T : Finset α := Finset.univ.image g
  have hT_sub : T ⊆ S := fun x hx => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact (hl_mem _).mp (List.get_mem l _)
  have hT_card : T.card = nd := by
    rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_fin]
  let e : Fin nd ≃ ↑T := Equiv.ofBijective
    (fun j => ⟨g j, mem_image.mpr ⟨j, mem_univ j, rfl⟩⟩)
    ⟨fun i j h => hg_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact ⟨j, rfl⟩⟩
  refine ⟨T, hT_sub, hT_card, e, ?_, ?_, ?_⟩
  · intro j
    by_contra hlt
    have hle : f (g j) < base + j.1 := by change ¬ (base + j.1 ≤ f (g j)) at hlt; omega
    let Pset : Finset α := (Finset.univ : Finset (Fin (off + j.1 + 1))).image
      (fun i => l.get ⟨i.1, by have := i.2; omega⟩)
    have hP_card : Pset.card = off + j.1 + 1 := by
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro a b hab
      have hget := (List.nodup_iff_injective_get.mp hl_nd) hab
      exact Fin.ext (by simpa using congrArg Fin.val hget)
    have hP_sub : Pset ⊆ S.filter fun x => f x < base + j.1 := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      refine mem_filter.mpr ⟨(hl_mem _).mp (List.get_mem l _), ?_⟩
      by_cases hi : i.1 = off + j.1
      · have heq : l.get ⟨i.1, by have := i.2; omega⟩ = g j := by congr 1; exact Fin.ext hi
        rw [heq]; exact hle
      · have hlt_i : i.1 < off + j.1 := by have := i.2; omega
        exact lt_of_le_of_lt
          (hr_le _ _ (List.pairwise_iff_get.mp hl_sorted ⟨i.1, by have := i.2; omega⟩ ⟨off + j.1, by omega⟩ hlt_i))
          hle
    exact hgood j.1 j.2 (hP_card ▸ card_le_card hP_sub)
  · intro i j hij
    by_cases heq : i.1 = j.1
    · have : i = j := Fin.ext heq; subst this; exact le_rfl
    · exact hr_le _ _ (List.pairwise_iff_get.mp hl_sorted ⟨off + i.1, by omega⟩ ⟨off + j.1, by omega⟩
        (show off + i.1 < off + j.1 by omega))
  · intro x hx y hy
    obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hx
    obtain ⟨jy, _, rfl⟩ := mem_image.mp hy
    obtain ⟨ix, hix⟩ := List.mem_iff_get.mp ((hl_mem x).mpr hxS)
    have hix_lt : ix.1 < off := by
      by_contra hge
      have hge' : off ≤ ix.1 := by omega
      have hlt_nd : ix.1 - off < nd := by have := ix.2; omega
      apply hxT; refine mem_image.mpr ⟨⟨ix.1 - off, hlt_nd⟩, mem_univ _, ?_⟩
      rw [← hix]; dsimp only [g]; congr 1; exact Fin.ext (show off + (ix.1 - off) = ix.1 by omega)
    rw [← hix]
    exact hr_le _ _ (List.pairwise_iff_get.mp hl_sorted ix ⟨off + jy.1, by omega⟩ (show ix.1 < off + jy.1 by omega))

/-- Core 1-vertex greedy matcher: given `v`, `T ⊆ S(v)` ordered by `e : Fin nd ≃ ↑T`, and per-color
    forbidden vertex sets `F c`, greedily picks `nd` pairwise distinct vertices in `R_v \ (U c ∪ F c)`. -/
private lemma greedy_1v_edges {k : ℕ} (L : Finset Block13)
    (c3 : ↑(mkL3 L) → Fin k) (v : Fin 13)
    (T : Finset (Fin k)) (nd : ℕ) (e : Fin nd ≃ ↑T)
    (F : Fin k → Finset (Fin 13))
    (hcap : ∀ j : Fin nd, j.1 + 1 ≤ (mkRv L v \ (mkU L c3 (e j).1 ∪ F (e j).1)).card) :
    ∃ w : Fin nd → Fin 13,
      Function.Injective w ∧
      (∀ j : Fin nd, w j ∈ mkRv L v \ (mkU L c3 (e j).1 ∪ F (e j).1)) := by
  suffices hstep : ∀ s : ℕ, (hs : s ≤ nd) →
      ∃ w : Fin s → Fin 13,
        Function.Injective w ∧
        (∀ j : Fin s, w j ∈ mkRv L v \ (mkU L c3 (e ⟨j.1, by omega⟩).1 ∪ F (e ⟨j.1, by omega⟩).1)) by
    exact hstep nd le_rfl
  intro s
  induction s with
  | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ s ih =>
    intro hs
    obtain ⟨w_prev, hprev_inj, hprev_mem⟩ := ih (by omega)
    let jcur : Fin nd := ⟨s, hs⟩
    let avail_s := mkRv L v \ (mkU L c3 (e jcur).1 ∪ F (e jcur).1)
    let used_s : Finset (Fin 13) := Finset.univ.image w_prev
    have hused_card : used_s.card ≤ s := (card_image_le).trans (by rw [card_univ, Fintype.card_fin])
    have hpos : 0 < (avail_s \ used_s).card := by
      have h1 := card_sdiff_add_card_inter avail_s used_s
      have hle : (avail_s ∩ used_s).card ≤ used_s.card := card_le_card inter_subset_right
      have hc : s + 1 ≤ avail_s.card := hcap jcur
      omega
    obtain ⟨w_new, hw_new⟩ := Finset.card_pos.mp hpos
    obtain ⟨hw_av, hw_nu⟩ := mem_sdiff.mp hw_new
    let w_ext : Fin (s + 1) → Fin 13 := fun j =>
      if h : j.1 < s then w_prev ⟨j.1, h⟩ else w_new
    refine ⟨w_ext, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a.1 < s <;> by_cases hb : b.1 < s
      · simp only [w_ext, dif_pos ha, dif_pos hb] at hab
        have hfeq : (⟨a.1, ha⟩ : Fin s) = ⟨b.1, hb⟩ := hprev_inj hab
        exact Fin.ext (by simpa using congrArg Fin.val hfeq)
      · simp only [w_ext, dif_pos ha, dif_neg hb] at hab
        exact absurd (mem_image.mpr ⟨⟨a.1, ha⟩, mem_univ _, hab⟩) hw_nu
      · simp only [w_ext, dif_neg ha, dif_pos hb] at hab
        exact absurd (mem_image.mpr ⟨⟨b.1, hb⟩, mem_univ _, hab.symm⟩) hw_nu
      · exact Fin.ext (by omega)
    · intro j
      by_cases hj : j.1 < s
      · simp only [w_ext, dif_pos hj]; exact hprev_mem ⟨j.1, hj⟩
      · simp only [w_ext, dif_neg hj]
        have hjeq : (⟨j.1, by have := j.2; omega⟩ : Fin nd) = jcur := Fin.ext (by have := j.2; dsimp only [jcur]; omega)
        rw [hjeq]; exact hw_av

/-- Forced version of `greedy_1v_edges`: forces `w j0 = w0` when `w0` is available at `j0` and unavailable before `j0`. -/
private lemma greedy_1v_edges_forced {k : ℕ} (L : Finset Block13)
    (c3 : ↑(mkL3 L) → Fin k) (v : Fin 13)
    (T : Finset (Fin k)) (nd : ℕ) (e : Fin nd ≃ ↑T)
    (hcap : ∀ j : Fin nd, j.1 + 1 ≤ (mkRv L v \ mkU L c3 (e j).1).card)
    (w0 : Fin 13) (j0 : Fin nd)
    (hw0_av : w0 ∈ mkRv L v \ mkU L c3 (e j0).1)
    (hw0_pre : ∀ j : Fin nd, j.1 < j0.1 → w0 ∈ mkU L c3 (e j).1) :
    ∃ w : Fin nd → Fin 13,
      Function.Injective w ∧
      (∀ j : Fin nd, w j ∈ mkRv L v \ mkU L c3 (e j).1) ∧
      w j0 = w0 := by
  suffices hstep : ∀ s : ℕ, (hs : s ≤ nd) →
      ∃ w : Fin s → Fin 13,
        Function.Injective w ∧
        (∀ j : Fin s, w j ∈ mkRv L v \ mkU L c3 (e ⟨j.1, by omega⟩).1) ∧
        (∀ h : j0.1 < s, w ⟨j0.1, h⟩ = w0) by
    obtain ⟨w, hinj, hmem, hf⟩ := hstep nd le_rfl
    exact ⟨w, hinj, hmem, hf j0.2⟩
  intro s
  induction s with
  | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun h => by omega⟩
  | succ s ih =>
    intro hs
    obtain ⟨w_prev, hprev_inj, hprev_mem, hprev_f⟩ := ih (by omega)
    let jcur : Fin nd := ⟨s, hs⟩
    let avail_s := mkRv L v \ mkU L c3 (e jcur).1
    let used_s : Finset (Fin 13) := Finset.univ.image w_prev
    have hused_card : used_s.card ≤ s := (card_image_le).trans (by rw [card_univ, Fintype.card_fin])
    have hex_next : ∃ w_new ∈ avail_s \ used_s, (j0.1 = s → w_new = w0) := by
      by_cases hjs : j0.1 = s
      · have hj_eq : j0 = jcur := Fin.ext hjs
        have hw_av : w0 ∈ avail_s := by dsimp only [avail_s]; rw [← hj_eq]; exact hw0_av
        have hw_nu : w0 ∉ used_s := by
          intro hmem; obtain ⟨i, _, hi⟩ := mem_image.mp hmem
          have h1 := hprev_mem i
          have hi_lt : i.1 < j0.1 := by have := i.2; omega
          have h2 := hw0_pre ⟨i.1, by have := i.2; omega⟩ hi_lt
          rw [hi] at h1; exact (mem_sdiff.mp h1).2 h2
        exact ⟨w0, mem_sdiff.mpr ⟨hw_av, hw_nu⟩, fun _ => rfl⟩
      · have hpos : 0 < (avail_s \ used_s).card := by
          have h1 := card_sdiff_add_card_inter avail_s used_s
          have hle : (avail_s ∩ used_s).card ≤ used_s.card := card_le_card inter_subset_right
          have hc : s + 1 ≤ avail_s.card := hcap jcur
          omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, hx, fun h => absurd h hjs⟩
    obtain ⟨w_new, hw_new, hfn⟩ := hex_next
    obtain ⟨hw_av, hw_nu⟩ := mem_sdiff.mp hw_new
    let w_ext : Fin (s + 1) → Fin 13 := fun j =>
      if h : j.1 < s then w_prev ⟨j.1, h⟩ else w_new
    refine ⟨w_ext, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a.1 < s <;> by_cases hb : b.1 < s
      · simp only [w_ext, dif_pos ha, dif_pos hb] at hab
        have hfeq : (⟨a.1, ha⟩ : Fin s) = ⟨b.1, hb⟩ := hprev_inj hab
        exact Fin.ext (by simpa using congrArg Fin.val hfeq)
      · simp only [w_ext, dif_pos ha, dif_neg hb] at hab
        exact absurd (mem_image.mpr ⟨⟨a.1, ha⟩, mem_univ _, hab⟩) hw_nu
      · simp only [w_ext, dif_neg ha, dif_pos hb] at hab
        exact absurd (mem_image.mpr ⟨⟨b.1, hb⟩, mem_univ _, hab.symm⟩) hw_nu
      · exact Fin.ext (by omega)
    · intro j
      by_cases hj : j.1 < s
      · simp only [w_ext, dif_pos hj]; exact hprev_mem ⟨j.1, hj⟩
      · simp only [w_ext, dif_neg hj]
        have hjeq : (⟨j.1, by have := j.2; omega⟩ : Fin nd) = jcur := Fin.ext (by have := j.2; dsimp only [jcur]; omega)
        rw [hjeq]; exact hw_av
    · intro hlt
      by_cases hlt' : j0.1 < s
      · simp only [w_ext, dif_pos hlt']; exact hprev_f hlt'
      · simp only [w_ext, dif_neg hlt']; exact hfn (by omega)

/-- Inflate any surjective `k`-coloring of `α` to a surjective `m`-coloring whenever `k ≤ m ≤ Fintype.card α`. -/
private lemma inflate_surj_col {α : Type*} [Fintype α] [DecidableEq α] (adj : α → α → Prop)
    (m : ℕ) (hm : m ≤ Fintype.card α) :
    ∀ {k : ℕ}, k ≤ m → ∀ c : α → Fin k,
      (∀ a b, a ≠ b → adj a b → c a ≠ c b) → Function.Surjective c →
      ∃ c' : α → Fin m, (∀ a b, a ≠ b → adj a b → c' a ≠ c' b) ∧ Function.Surjective c' := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero => intro c hc hs; exact ⟨c, hc, hs⟩
  | succ d ih =>
    intro c hc hs
    have hlt : k < Fintype.card α := by omega
    -- By pigeonhole, some two distinct elements share a color
    have hnotinj : ¬ Function.Injective c := fun hinj => by
      have := Fintype.card_le_of_injective c hinj
      rw [Fintype.card_fin] at this; omega
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨a0, b0, hab_eq, hab_ne⟩ := hnotinj
    let c1 : α → Fin (k + 1) := fun x =>
      if x = b0 then ⟨k, Nat.lt_succ_self k⟩ else ⟨(c x).1, Nat.lt_succ_of_lt (c x).2⟩
    have hc1 : ∀ a b, a ≠ b → adj a b → c1 a ≠ c1 b := fun a b hne hadj heq => by
      dsimp only [c1] at heq
      by_cases ha : a = b0 <;> by_cases hb : b = b0
      · exact hne (ha.trans hb.symm)
      · rw [if_pos ha, if_neg hb] at heq
        have := congrArg Fin.val heq; dsimp only at this; have := (c b).2; omega
      · rw [if_neg ha, if_pos hb] at heq
        have := congrArg Fin.val heq; dsimp only at this; have := (c a).2; omega
      · rw [if_neg ha, if_neg hb] at heq
        exact hc a b hne hadj (Fin.ext (by simpa using congrArg Fin.val heq))
    have hs1 : Function.Surjective c1 := fun y => by
      by_cases hy : y.1 = k
      · exact ⟨b0, Fin.ext (by simp [c1, hy])⟩
      · have hylt : y.1 < k := by have := y.2; omega
        obtain ⟨x, hx⟩ := hs ⟨y.1, hylt⟩
        by_cases hxb : x = b0
        · refine ⟨a0, Fin.ext ?_⟩
          have ha_ne : a0 ≠ b0 := hab_ne
          simp only [c1, if_neg ha_ne]
          have hca : c a0 = ⟨y.1, hylt⟩ := hab_eq.trans (hxb ▸ hx)
          exact congrArg Fin.val hca
        · refine ⟨x, Fin.ext ?_⟩
          simp only [c1, if_neg hxb]
          exact congrArg Fin.val hx
    have hstep : k + 1 + d = k + (d + 1) := by omega
    have hm' : k + 1 + d ≤ Fintype.card α := by omega
    obtain ⟨c', hc', hs'⟩ := ih (k := k + 1) hm' (Nat.le_add_right _ _) c1 hc1 hs1
    refine ⟨fun x => ⟨(c' x).1, by have := (c' x).2; omega⟩, ?_, ?_⟩
    · intro a b hne hadj heq
      exact hc' a b hne hadj (Fin.ext (by simpa using congrArg Fin.val heq))
    · intro y
      obtain ⟨x, hx⟩ := hs' ⟨y.1, by have := y.2; omega⟩
      exact ⟨x, Fin.ext (by simpa using congrArg Fin.val hx)⟩

/-- From any proper `k`-coloring (`k ≤ 8`) when `10 ≤ |L_3|`, obtain a surjective `7`- or `8`-coloring. -/
private lemma surj_7_or_8_of_le_8 (L : Finset Block13)
    (hL3_10 : 10 ≤ (mkL3 L).card)
    {k : ℕ} (hk8 : k ≤ 8)
    (c3 : ↑(mkL3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    (∃ c7 : ↑(mkL3 L) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B) ∧ Function.Surjective c7) ∨
    (∃ c8 : ↑(mkL3 L) → Fin 8,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c8 A ≠ c8 B) ∧ Function.Surjective c8) := by
  obtain ⟨k', hk', c', hc', hs'⟩ := shrink_surj_col (fun A B : ↑(mkL3 L) => (A.1 ∩ B.1).Nonempty) c3 hc3
  have hcard : 7 ≤ Fintype.card ↑(mkL3 L) := by rw [Fintype.card_coe]; omega
  by_cases hk7 : k' ≤ 7
  · left; exact inflate_surj_col (fun A B : ↑(mkL3 L) => (A.1 ∩ B.1).Nonempty) 7 hcard hk7 c' hc' hs'
  · right
    have hk8' : k' = 8 := by omega
    subst hk8'; exact ⟨c', hc', hs'⟩

/-- Exact `c_2` formula for `n_4 = 7`. -/
private lemma c2_formula_n4_7 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (mkL4 L).card = 7) :
    let w0 := (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 0).card
    let w1 := (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 1).card
    let k4 := (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card
    let c2 := ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card
    34 + 6 * w0 + 2 * w1 + 2 * k4 = c2 ∧ c2 ≤ 42 ∧ 3 * w0 + w1 + k4 ≤ 4 := by
  have hm := magic_w0_w1_bound L hsize hlin hcov hb4
  change 6 * (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 0).card +
    2 * (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 1).card +
    2 * (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card +
    16 * (mkL4 L).card =
    78 + ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ∧
    ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤
    (mkL4 L).card * ((mkL4 L).card - 1) at hm
  rw [hn4] at hm
  refine ⟨by omega, by omega, by omega⟩

/-- Number of disjoint ordered pairs of 4-blocks is `42 - c_2`, so at most `disjp := (42 - c_2) / 2`
    colors can contain `≥ 2` four-blocks. -/
private lemma dup4_colors_le_disjp {k : ℕ} (L : Finset Block13)
    (hn4 : (mkL4 L).card = 7)
    (c3 : ↑(mkL3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    let c2 := ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card
    2 * (Finset.univ.filter fun c : Fin k =>
      2 ≤ (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4 ∧ c3 b = c).card).card ≤ 42 - c2 := by
  intro c2
  let L4 := mkL4 L
  let disjOff := L4.offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty
  have hdisj_card : disjOff.card = 42 - c2 := by
    have htot := Finset.card_filter_add_card_filter_not (s := L4.offDiag)
      (p := fun p : Block13 × Block13 => (p.1 ∩ p.2).Nonempty)
    have hoff : L4.offDiag.card = 42 := by rw [Finset.offDiag_card, show L4.card = 7 from hn4]
    rw [hoff] at htot
    change c2 + disjOff.card = 42 at htot; omega
  let D := Finset.univ.filter fun c : Fin k =>
    2 ≤ (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4 ∧ c3 b = c).card
  -- Each c in D contributes at least 2 disjoint ordered pairs (a, b) in L4.offDiag with c3 a = c3 b = c
  have hpair_disj : ∀ c ∈ D, ∃ p₁ ∈ disjOff, ∃ p₂ ∈ disjOff, p₁ ≠ p₂ ∧
      (∃ h1 : p₁.1 ∈ mkL3 L, c3 ⟨p₁.1, h1⟩ = c) ∧
      (∃ h2 : p₂.1 ∈ mkL3 L, c3 ⟨p₂.1, h2⟩ = c) := by
    intro c hc
    have h2 := (mem_filter.mp hc).2
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hScard
    have hA := mem_filter.mp (hSsub (mem_insert_self A {B}))
    have hB := mem_filter.mp (hSsub (mem_insert_of_mem (mem_singleton_self B)))
    have hA4 : A.1 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA.2.1⟩
    have hB4 : B.1 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB.2.1⟩
    have hABval : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    have hnoI : ¬ (A.1 ∩ B.1).Nonempty := fun hi => hc3 A B hAB hi (hA.2.2.trans hB.2.2.symm)
    have hnoI' : ¬ (B.1 ∩ A.1).Nonempty := fun hi => hnoI (by rwa [Finset.inter_comm])
    refine ⟨(A.1, B.1), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hA4, hB4, hABval⟩, hnoI⟩,
            (B.1, A.1), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hB4, hA4, hABval.symm⟩, hnoI'⟩,
            fun h => hABval (congrArg Prod.fst h), ⟨A.2, hA.2.2⟩, ⟨B.2, hB.2.2⟩⟩
  let f1 : Fin k → Block13 × Block13 := fun c => if h : c ∈ D then (hpair_disj c h).choose else (∅, ∅)
  let f2 : Fin k → Block13 × Block13 := fun c => if h : c ∈ D then (hpair_disj c h).choose_spec.2.choose else (∅, ∅)
  have hf1_mem : ∀ c ∈ D, f1 c ∈ disjOff := fun c hc => by simp only [f1, dif_pos hc]; exact (hpair_disj c hc).choose_spec.1
  have hf2_mem : ∀ c ∈ D, f2 c ∈ disjOff := fun c hc => by simp only [f2, dif_pos hc]; exact (hpair_disj c hc).choose_spec.2.choose_spec.1
  have hf1_col : ∀ c ∈ D, ∃ h : (f1 c).1 ∈ mkL3 L, c3 ⟨(f1 c).1, h⟩ = c := fun c hc => by
    simp only [f1, dif_pos hc]; exact (hpair_disj c hc).choose_spec.2.choose_spec.2.2.1
  have hf2_col : ∀ c ∈ D, ∃ h : (f2 c).1 ∈ mkL3 L, c3 ⟨(f2 c).1, h⟩ = c := fun c hc => by
    simp only [f2, dif_pos hc]; exact (hpair_disj c hc).choose_spec.2.choose_spec.2.2.2
  have hf12_ne : ∀ c ∈ D, f1 c ≠ f2 c := fun c hc => by
    simp only [f1, f2, dif_pos hc]; exact (hpair_disj c hc).choose_spec.2.choose_spec.2.1
  have h1_inj : Set.InjOn f1 D := fun c₁ hc₁ c₂ hc₂ heq => by
    obtain ⟨h1, hc1⟩ := hf1_col c₁ hc₁; obtain ⟨h2, hc2⟩ := hf1_col c₂ hc₂
    rw [← hc1, ← hc2]; congr 1; exact Subtype.ext (congrArg Prod.fst heq)
  have h2_inj : Set.InjOn f2 D := fun c₁ hc₁ c₂ hc₂ heq => by
    obtain ⟨h1, hc1⟩ := hf2_col c₁ hc₁; obtain ⟨h2, hc2⟩ := hf2_col c₂ hc₂
    rw [← hc1, ← hc2]; congr 1; exact Subtype.ext (congrArg Prod.fst heq)
  have hdj : Disjoint (D.image f1) (D.image f2) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨c₁, hc₁, rfl⟩ := mem_image.mp hp1
    obtain ⟨c₂, hc₂, heq⟩ := mem_image.mp hp2
    obtain ⟨h1, hc1'⟩ := hf1_col c₁ hc₁; obtain ⟨h2, hc2'⟩ := hf2_col c₂ hc₂
    have hceq : c₂ = c₁ := by rw [← hc2', ← hc1']; congr 1; exact Subtype.ext (congrArg Prod.fst heq)
    subst hceq; exact hf12_ne c₂ hc₂ heq.symm
  have hsub : D.image f1 ∪ D.image f2 ⊆ disjOff := by
    refine union_subset (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp hp; exact hf1_mem c hc
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp hp; exact hf2_mem c hc
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdj, card_image_of_injOn h1_inj, card_image_of_injOn h2_inj, hdisj_card] at hle
  change 2 * D.card ≤ 42 - c2
  omega

/-- For `v` with `d4 v = 1` and unique 4-block `B_v`:
    (1) `2 * p0 ≤ 42 - c_2` where `p0 = #{b ∈ L_4 | Disjoint b B_v}`,
    (2) `∑ w ∈ B_v, d4 w = 10 - p0`. -/
private lemma unique_B4_identities (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (mkL4 L).card = 7)
    (v : Fin 13) (hd4 : mkD4 L v = 1) :
    ∃ Bv ∈ mkL4 L, v ∈ Bv ∧
      (∀ b ∈ mkL4 L, v ∈ b → b = Bv) ∧
      2 * ((mkL4 L).filter fun b => Disjoint b Bv).card ≤
        42 - ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ∧
      ∑ w ∈ Bv, mkD4 L w + ((mkL4 L).filter fun b => Disjoint b Bv).card = 10 := by
  have h1 : (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 := hd4
  obtain ⟨Bv, hBv_eq⟩ := Finset.card_eq_one.mp h1
  have hBv_mem : Bv ∈ L.filter fun b => b.card = 4 ∧ v ∈ b := hBv_eq ▸ mem_singleton_self Bv
  obtain ⟨hBvL, hBv4, hvBv⟩ := mem_filter.mp hBv_mem
  have hBvL4 : Bv ∈ mkL4 L := mem_filter.mpr ⟨hBvL, hBv4⟩
  have huniq : ∀ b ∈ mkL4 L, v ∈ b → b = Bv := fun b hb hvb => by
    have hm : b ∈ L.filter fun b => b.card = 4 ∧ v ∈ b := mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hvb⟩
    rw [hBv_eq] at hm; exact mem_singleton.mp hm
  let P0 := (mkL4 L).filter fun b => Disjoint b Bv
  have hBv_not_P0 : Bv ∉ P0 := fun h => by
    have := (mem_filter.mp h).2; exact Finset.disjoint_left.mp this hvBv hvBv
  let disjOff := (mkL4 L).offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty
  have hdisj_card : disjOff.card = 42 - ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by
    have htot := Finset.card_filter_add_card_filter_not (s := (mkL4 L).offDiag)
      (p := fun p : Block13 × Block13 => (p.1 ∩ p.2).Nonempty)
    have hoff : (mkL4 L).offDiag.card = 42 := by rw [Finset.offDiag_card, hn4]
    rw [hoff] at htot
    change ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card + disjOff.card = 42 at htot
    omega
  have hp0_le : 2 * P0.card ≤ 42 - ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by
    let I1 := P0.image fun b => (b, Bv)
    let I2 := P0.image fun b => (Bv, b)
    have hdj : Disjoint I1 I2 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨b₁, hb₁, rfl⟩ := mem_image.mp hp1
      obtain ⟨b₂, hb₂, heq⟩ := mem_image.mp hp2
      have hb1eq : b₁ = Bv := (congrArg Prod.fst heq).symm
      exact hBv_not_P0 (hb1eq ▸ hb₁)
    have hsub : I1 ∪ I2 ⊆ disjOff := by
      refine union_subset (fun p hp => ?_) (fun p hp => ?_)
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        obtain ⟨hbL4, hdb⟩ := mem_filter.mp hb
        have hne : b ≠ Bv := fun h => hBv_not_P0 (h ▸ hb)
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbL4, hBvL4, hne⟩,
          fun ⟨z, hz⟩ => Finset.disjoint_left.mp hdb (mem_inter.mp hz).1 (mem_inter.mp hz).2⟩
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        obtain ⟨hbL4, hdb⟩ := mem_filter.mp hb
        have hne : Bv ≠ b := fun h => hBv_not_P0 (h.symm ▸ hb)
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hBvL4, hbL4, hne⟩,
          fun ⟨z, hz⟩ => Finset.disjoint_left.mp hdb (mem_inter.mp hz).2 (mem_inter.mp hz).1⟩
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdj,
        card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
        hdisj_card] at hle
    omega
  have hsum : ∑ w ∈ Bv, mkD4 L w + P0.card = 10 := by
    -- ∑_{w ∈ Bv} d4 w = ∑_{b ∈ L4} |b ∩ Bv| = 4 + #{b ∈ L4 \ {Bv} | (b ∩ Bv).Nonempty} = 4 + (6 - P0.card)
    have h1 : ∑ w ∈ Bv, mkD4 L w = ∑ b ∈ mkL4 L, (b ∩ Bv).card := by
      calc ∑ w ∈ Bv, mkD4 L w
          = ∑ w ∈ Bv, ((mkL4 L).filter fun b => w ∈ b).card := by
              refine sum_congr rfl fun w _ => ?_
              change (L.filter fun b => b.card = 4 ∧ w ∈ b).card = ((mkL4 L).filter fun b => w ∈ b).card
              congr 1; ext b; simp [mkL4, and_assoc]
        _ = ∑ w ∈ Bv, ∑ b ∈ mkL4 L, if w ∈ b then 1 else 0 := by
              refine sum_congr rfl fun w _ => ?_; rw [card_filter]
        _ = ∑ b ∈ mkL4 L, ∑ w ∈ Bv, if w ∈ b then 1 else 0 := sum_comm
        _ = ∑ b ∈ mkL4 L, (b ∩ Bv).card := by
              refine sum_congr rfl fun b _ => ?_
              rw [← card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
    have h2 : ∑ b ∈ mkL4 L, (b ∩ Bv).card = 4 + (((mkL4 L).erase Bv).filter fun b => ¬ Disjoint b Bv).card := by
      rw [← add_sum_erase (mkL4 L) (fun b => (b ∩ Bv).card) hBvL4, Finset.inter_self, hBv4]
      congr 1
      calc ∑ b ∈ (mkL4 L).erase Bv, (b ∩ Bv).card
          = ∑ b ∈ (mkL4 L).erase Bv, if ¬ Disjoint b Bv then 1 else 0 := by
              refine sum_congr rfl fun b hb => ?_
              obtain ⟨hne, hbL4⟩ := mem_erase.mp hb
              by_cases hdj : Disjoint b Bv
              · rw [if_neg (not_not.mpr hdj), Finset.disjoint_iff_inter_eq_empty.mp hdj, card_empty]
              · rw [if_pos hdj]
                have hpos : 1 ≤ (b ∩ Bv).card := Finset.card_pos.mpr (Finset.not_disjoint_iff.mp hdj |>.imp fun x hx => mem_inter.mpr hx)
                have hle1 := hlin b (mem_filter.mp hbL4).1 Bv hBvL hne
                omega
        _ = (((mkL4 L).erase Bv).filter fun b => ¬ Disjoint b Bv).card := by rw [← card_filter]
    have hP0_eq : P0 = ((mkL4 L).erase Bv).filter fun b => Disjoint b Bv := by
      ext b; simp only [P0, mem_filter, mem_erase]
      exact ⟨fun ⟨hb, hd⟩ => ⟨⟨fun h => hBv_not_P0 (h ▸ mem_filter.mpr ⟨hb, hd⟩), hb⟩, hd⟩,
             fun ⟨⟨_, hb⟩, hd⟩ => ⟨hb, hd⟩⟩
    have hcomp := Finset.card_filter_add_card_filter_not (s := (mkL4 L).erase Bv) (p := fun b => Disjoint b Bv)
    rw [card_erase_of_mem hBvL4, hn4, ← hP0_eq] at hcomp
    omega
  exact ⟨Bv, hBvL4, hvBv, huniq, hp0_le, hsum⟩

/-- Sum of `d3` over `mkRv L v` is at most `15 - 3 * d3 v` (since `n_3 ≤ 5` and each 3-block through `v` is outside `mkRv L v`). -/
private lemma sum_Rv_d3_le (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
    (v : Fin 13) :
    ∑ w ∈ mkRv L v, mkD3 L w ≤ 15 - 3 * mkD3 L v := by
  let L3only := L.filter fun b => b.card = 3
  have hn3_le5 : L3only.card ≤ 5 := by
    have hsp : mkL3 L = mkL4 L ∪ L3only := by
      ext b; simp only [mkL3, mkL4, L3only, mem_filter, mem_union]; constructor
      · rintro ⟨hbL, hb3⟩; have := hb4 b hbL
        by_cases h4 : b.card = 4
        · left; exact ⟨hbL, h4⟩
        · right; exact ⟨hbL, by omega⟩
      · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
    have hdj : Disjoint (mkL4 L) L3only := by
      rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
    rw [hsp, card_union_of_disjoint hdj, hn4] at hL3_12; omega
  -- Every 3-block containing v is disjoint from mkRv L v
  have hsub : ∑ w ∈ mkRv L v, mkD3 L w = ∑ b ∈ L3only.filter (fun b => v ∉ b), (b ∩ mkRv L v).card := by
    calc ∑ w ∈ mkRv L v, mkD3 L w
        = ∑ w ∈ mkRv L v, (L3only.filter fun b => w ∈ b).card := by
            refine sum_congr rfl fun w _ => ?_
            change (L.filter fun b => b.card = 3 ∧ w ∈ b).card = (L3only.filter fun b => w ∈ b).card
            congr 1; ext b; simp [L3only, and_assoc]
      _ = ∑ w ∈ mkRv L v, ∑ b ∈ L3only, if w ∈ b then 1 else 0 := by
            refine sum_congr rfl fun w _ => ?_; rw [card_filter]
      _ = ∑ b ∈ L3only, ∑ w ∈ mkRv L v, if w ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L3only, (b ∩ mkRv L v).card := by
            refine sum_congr rfl fun b _ => ?_
            rw [← card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
      _ = ∑ b ∈ L3only.filter (fun b => v ∉ b), (b ∩ mkRv L v).card := by
            symm; refine sum_subset (filter_subset _ _) fun b hb hnot => ?_
            have hvb : v ∈ b := by
              by_contra hnv; exact hnot (mem_filter.mpr ⟨hb, hnv⟩)
            have hemp : b ∩ mkRv L v = ∅ := by
              ext w; simp only [mem_inter, notMem_empty, iff_false, not_and]
              intro hwb hwR
              have hno3 := ((pair_mem_L2_iff L hsize hlin hcov v w).mp hwR).2
              exact hno3 b (mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩) hvb hwb
            rw [hemp, card_empty]
  have hle_sum : ∑ b ∈ L3only.filter (fun b => v ∉ b), (b ∩ mkRv L v).card ≤
      ∑ b ∈ L3only.filter (fun b => v ∉ b), 3 :=
    sum_le_sum fun b hb => (card_le_card inter_subset_left).trans (by rw [(mem_filter.mp (mem_filter.mp hb).1).2])
  rw [sum_const, smul_eq_mul] at hle_sum
  have hcomp := Finset.card_filter_add_card_filter_not (s := L3only) (p := fun b => v ∈ b)
  have hd3_eq : (L3only.filter fun b => v ∈ b).card = mkD3 L v := by
    congr 1; ext b; simp [L3only, and_assoc]
  rw [hd3_eq] at hcomp
  omega

/-- Universal `3 * ∑_{R_v} (d4 + d3) ≤ 11 * d2 v + (15 - 3 * d3 v)` bound. -/
private lemma sum_Rv_3x_le (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
    (v : Fin 13) :
    3 * ∑ w ∈ mkRv L v, (mkD4 L w + mkD3 L w) ≤ 11 * mkD2 L v + (15 - 3 * mkD3 L v) := by
  have h1 : ∀ w ∈ mkRv L v, 3 * mkD4 L w + 2 * mkD3 L w ≤ 11 := fun w hw => by
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 w
    change mkD2 L w + 3 * mkD4 L w + 2 * mkD3 L w = 12 at h12
    have hpos : 1 ≤ mkD2 L w := by
      have hp := (mem_filter.mp hw).2
      have ⟨hpL, hp2⟩ := mem_filter.mp hp
      exact Finset.card_pos.mpr ⟨{v, w}, mem_filter.mpr ⟨hpL, hp2, mem_insert_of_mem (mem_singleton_self w)⟩⟩
    omega
  have hsum1 := sum_le_sum h1
  rw [sum_const, smul_eq_mul, mkRv_card L v] at hsum1
  have hsplit : ∑ w ∈ mkRv L v, (3 * mkD4 L w + 2 * mkD3 L w) =
      3 * ∑ w ∈ mkRv L v, mkD4 L w + 2 * ∑ w ∈ mkRv L v, mkD3 L w := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hsum_add : ∑ w ∈ mkRv L v, (mkD4 L w + mkD3 L w) =
      ∑ w ∈ mkRv L v, mkD4 L w + ∑ w ∈ mkRv L v, mkD3 L w := sum_add_distrib
  have hd3 := sum_Rv_d3_le L hsize hlin hcov hb4 hL3_12 hn4 v
  omega

/-- Per-color `r_c(v) ≤ 3 * blocks(c) + d_c` when `d4 v = 1` (using `hno34`: at most 1 block in `c` disjoint from `B_v`). -/
private lemma rc_le_of_d4_eq_1 {k : ℕ} (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hno34 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑(mkL3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (v : Fin 13) (Bv : Block13) (hBv : Bv ∈ mkL4 L) (hvBv : v ∈ Bv)
    (c : Fin k) :
    let blks_c := Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c
    let dc := if ∃ b ∈ blks_c, b.1.card = 4 ∧ Disjoint b.1 Bv then 1 else 0
    (mkRv L v ∩ mkU L c3 c).card ≤ 3 * blks_c.card + dc := by
  intro blks_c dc
  have hBvL : Bv ∈ L := (mem_filter.mp hBv).1
  have hBv4 : Bv.card = 4 := (mem_filter.mp hBv).2
  -- First: at most ONE block in blks_c is a 4-block disjoint from Bv (by hno34!)
  have hdisj_le1 : (blks_c.filter fun b : ↑(mkL3 L) => b.1.card = 4 ∧ Disjoint b.1 Bv).card ≤ 1 := by
    by_contra hgt1
    have h2 : 2 ≤ (blks_c.filter fun b : ↑(mkL3 L) => b.1.card = 4 ∧ Disjoint b.1 Bv).card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hScard
    have hA := mem_filter.mp (hSsub (mem_insert_self A {B}))
    have hB := mem_filter.mp (hSsub (mem_insert_of_mem (mem_singleton_self B)))
    have hAB_disj : Disjoint A.1 B.1 := by
      rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
      exact hc3 A B hAB (Finset.nonempty_iff_ne_empty.mpr hne)
        ((mem_filter.mp hA.1).2.trans (mem_filter.mp hB.1).2.symm)
    exact hno34 ⟨Bv, hBvL, A.1, (mem_filter.mp A.2).1, B.1, (mem_filter.mp B.2).1,
      hBv4, hA.2.1, hB.2.1, hA.2.2.symm, hB.2.2.symm, hAB_disj⟩
  -- Next: (mkRv L v ∩ mkU L c3 c).card ≤ ∑ b ∈ blks_c, (mkRv L v ∩ b.1).card
  have hcov_sum : (mkRv L v ∩ mkU L c3 c).card ≤ ∑ b ∈ blks_c, (mkRv L v ∩ b.1).card := by
    have hsub : mkRv L v ∩ mkU L c3 c ⊆ blks_c.biUnion fun b => mkRv L v ∩ b.1 := by
      intro w hw
      obtain ⟨hwR, hwU⟩ := mem_inter.mp hw
      obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hwU
      exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hwR, hwb⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  -- For each b ∈ blks_c: (mkRv L v ∩ b.1).card ≤ 3 + (if b.1.card = 4 ∧ Disjoint b.1 Bv then 1 else 0)
  have hterm : ∀ b ∈ blks_c,
      (mkRv L v ∩ b.1).card ≤ 3 + if b.1.card = 4 ∧ Disjoint b.1 Bv then 1 else 0 := by
    intro b hb
    have hbL : b.1 ∈ L := (mem_filter.mp b.2).1
    have hb4' := hb4 b.1 hbL
    by_cases h4d : b.1.card = 4 ∧ Disjoint b.1 Bv
    · rw [if_pos h4d]; exact (card_le_card inter_subset_right).trans (by omega)
    · rw [if_neg h4d]
      by_cases h4 : b.1.card = 4
      · have hnd : ¬ Disjoint b.1 Bv := fun hd => h4d ⟨h4, hd⟩
        obtain ⟨z, hzb, hzBv⟩ := Finset.not_disjoint_iff.mp hnd
        have hz_not_Rv : z ∉ mkRv L v := fun hzR => by
          have hno3 := ((pair_mem_L2_iff L hsize hlin hcov v z).mp hzR).2
          exact hno3 Bv (mem_filter.mpr ⟨hBvL, by omega⟩) hvBv hzBv
        have hsub : mkRv L v ∩ b.1 ⊆ b.1.erase z := fun w hw =>
          mem_erase.mpr ⟨fun h => hz_not_Rv (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hzb, h4])
      · exact (card_le_card inter_subset_right).trans (by omega)
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at hsum
  have hdc_ge : (blks_c.filter fun b : ↑(mkL3 L) => b.1.card = 4 ∧ Disjoint b.1 Bv).card ≤ dc := by
    by_cases hex : ∃ b ∈ blks_c, b.1.card = 4 ∧ Disjoint b.1 Bv
    · simp only [dc, if_pos hex]; exact hdisj_le1
    · simp only [dc, if_neg hex]
      have hemp : blks_c.filter (fun b : ↑(mkL3 L) => b.1.card = 4 ∧ Disjoint b.1 Bv) = ∅ := by
        ext b; simp only [mem_filter, notMem_empty, iff_false]; intro ⟨hb, h⟩; exact hex ⟨b, hb, h⟩
      rw [hemp, card_empty]
  omega

/-- Per-color `r_c(v) ≤ 3 * blocks(c) + a4(c)` and `a4(c) ≤ 2` (by `hno34`, `≤ 1` if `c_2 = 42`). -/
private lemma rc_le_of_d4_eq_0 {k : ℕ} (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hno34 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑(mkL3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (v : Fin 13) (c : Fin k) :
    let blks_c := Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c
    let a4_c := (blks_c.filter fun b : ↑(mkL3 L) => b.1.card = 4).card
    (mkRv L v ∩ mkU L c3 c).card ≤ 3 * blks_c.card + a4_c ∧ a4_c ≤ 2 := by
  intro blks_c a4_c
  have hcov_sum : (mkRv L v ∩ mkU L c3 c).card ≤ ∑ b ∈ blks_c, b.1.card := by
    have h1 : (mkRv L v ∩ mkU L c3 c).card ≤ (mkU L c3 c).card := card_le_card inter_subset_right
    rw [mkU_card_eq_sum L c3 hc3 c] at h1; exact h1
  have hterm : ∀ b ∈ blks_c, b.1.card ≤ 3 + if b.1.card = 4 then 1 else 0 := fun b _ => by
    have := hb4 b.1 (mem_filter.mp b.2).1
    by_cases h4 : b.1.card = 4
    · rw [if_pos h4]; omega
    · rw [if_neg h4]; omega
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at hsum
  have ha4_le2 : a4_c ≤ 2 := by
    by_contra hgt2
    have h3 : 3 ≤ a4_c := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp hScard
    have hA := mem_filter.mp (hSsub (mem_insert_self A {B, C}))
    have hB := mem_filter.mp (hSsub (mem_insert_of_mem (mem_insert_self B {C})))
    have hC := mem_filter.mp (hSsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self C))))
    have hd : ∀ X Y : ↑(mkL3 L), X ≠ Y → c3 X = c → c3 Y = c → Disjoint X.1 Y.1 := fun X Y hne hx hy => by
      rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne'
      exact hc3 X Y hne (Finset.nonempty_iff_ne_empty.mpr hne') (hx.trans hy.symm)
    exact hno34 ⟨A.1, (mem_filter.mp A.2).1, B.1, (mem_filter.mp B.2).1, C.1, (mem_filter.mp C.2).1,
      hA.2, hB.2, hC.2,
      hd A B hAB (mem_filter.mp hA.1).2 (mem_filter.mp hB.1).2,
      hd A C hAC (mem_filter.mp hA.1).2 (mem_filter.mp hC.1).2,
      hd B C hBC (mem_filter.mp hB.1).2 (mem_filter.mp hC.1).2⟩
  exact ⟨by omega, ha4_le2⟩

/-- Sum of `d4` over `mkRv L v` bounded via `cov3(v)` and `B_v` (when `d4 v = 1`). -/
private lemma sum_Rv_d4_le (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hn4 : (mkL4 L).card = 7)
    (v : Fin 13) :
    let cov3 := ((L.filter fun b => b.card = 3 ∧ v ∈ b).biUnion id).erase v
    cov3.card = 2 * mkD3 L v ∧
    Disjoint (mkRv L v) cov3 ∧
    (mkD4 L v = 0 → ∑ w ∈ mkRv L v, mkD4 L w + ∑ w ∈ cov3, mkD4 L w ≤ 28) ∧
    (∀ Bv ∈ mkL4 L, v ∈ Bv →
      Disjoint (mkRv L v) Bv ∧ Disjoint cov3 Bv ∧
      ∑ w ∈ mkRv L v, mkD4 L w + ∑ w ∈ Bv, mkD4 L w + ∑ w ∈ cov3, mkD4 L w ≤ 28) := by
  intro cov3
  have hsum28 : ∑ w : Fin 13, mkD4 L w = 28 := by
    have hs := sum_d4_eq L
    change ∑ w : Fin 13, mkD4 L w = 4 * (mkL4 L).card at hs
    rw [hn4] at hs; exact hs
  -- Each 3-block through v contributes 2 disjoint vertices to cov3
  let T3v := L.filter fun b => b.card = 3 ∧ v ∈ b
  have hcov3_eq : cov3 = T3v.biUnion fun b => b.erase v := by
    ext w; simp only [cov3, T3v, mem_erase, mem_biUnion, id_eq]; constructor
    · rintro ⟨hwv, b, hb, hwb⟩; exact ⟨b, hb, hwv, hwb⟩
    · rintro ⟨b, hb, hwv, hwb⟩; exact ⟨hwv, b, hb, hwb⟩
  have hcov3_card : cov3.card = 2 * mkD3 L v := by
    rw [hcov3_eq, card_biUnion]
    · calc ∑ b ∈ T3v, (b.erase v).card
          = ∑ b ∈ T3v, 2 := sum_congr rfl fun b hb => by
              rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
        _ = 2 * mkD3 L v := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
    · intro a ha b hb hab
      show Disjoint (a.erase v) (b.erase v)
      rw [Finset.disjoint_left]; intro w hwa hwb
      obtain ⟨hwv, hwa'⟩ := mem_erase.mp hwa
      obtain ⟨_, hwb'⟩ := mem_erase.mp hwb
      have hsub : ({v, w} : Block13) ⊆ a ∩ b := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hwa', hwb'⟩
      have h2 := card_le_card hsub
      rw [card_pair hwv.symm] at h2
      have := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab; omega
  have hdj_Rc : Disjoint (mkRv L v) cov3 := by
    rw [Finset.disjoint_left]; intro w hwR hwc
    rw [hcov3_eq] at hwc
    obtain ⟨b, hb, hw_er⟩ := mem_biUnion.mp hwc
    obtain ⟨_, hwb⟩ := mem_erase.mp hw_er
    obtain ⟨hbL, hb3, hvb⟩ := mem_filter.mp hb
    exact ((pair_mem_L2_iff L hsize hlin hcov v w).mp hwR).2 b (mem_filter.mpr ⟨hbL, by omega⟩) hvb hwb
  refine ⟨hcov3_card, hdj_Rc, ?_, ?_⟩
  · intro _
    have hle : ∑ w ∈ mkRv L v ∪ cov3, mkD4 L w ≤ ∑ w : Fin 13, mkD4 L w :=
      sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [sum_union hdj_Rc, hsum28] at hle; exact hle
  · intro Bv hBv hvBv
    obtain ⟨hBvL, hBv4⟩ := mem_filter.mp hBv
    have hdj_RB : Disjoint (mkRv L v) Bv := by
      rw [Finset.disjoint_left]; intro w hwR hwB
      exact ((pair_mem_L2_iff L hsize hlin hcov v w).mp hwR).2 Bv (mem_filter.mpr ⟨hBvL, by omega⟩) hvBv hwB
    have hdj_cB : Disjoint cov3 Bv := by
      rw [Finset.disjoint_left]; intro w hwc hwB
      rw [hcov3_eq] at hwc
      obtain ⟨b, hb, hw_er⟩ := mem_biUnion.mp hwc
      obtain ⟨hwv, hwb⟩ := mem_erase.mp hw_er
      obtain ⟨hbL, hb3, hvb⟩ := mem_filter.mp hb
      have hne : b ≠ Bv := fun h => by rw [h] at hb3; omega
      have hsub : ({v, w} : Block13) ⊆ b ∩ Bv := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨hvb, hvBv⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hwb, hwB⟩
      have h2 := card_le_card hsub; rw [card_pair hwv.symm] at h2
      have := hlin b hbL Bv hBvL hne; omega
    refine ⟨hdj_RB, hdj_cB, ?_⟩
    have hdj_RB_c : Disjoint (mkRv L v ∪ Bv) cov3 := disjoint_union_left.mpr ⟨hdj_Rc, hdj_cB.symm⟩
    have hle : ∑ w ∈ (mkRv L v ∪ Bv) ∪ cov3, mkD4 L w ≤ ∑ w : Fin 13, mkD4 L w :=
      sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [sum_union hdj_RB_c, sum_union hdj_RB, hsum28] at hle; exact hle

/-- Lower bound on `∑ w ∈ cov3, d4 w` using `|P| ≤ 2` and `w0 ≤ 1`. -/
private lemma sum_cov3_d4_ge (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (mkL4 L).card = 7)
    (v : Fin 13) (hvP : mkD4 L v ≤ 1)
    (hP_le2 : (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card ≤ 2) :
    let cov3 := ((L.filter fun b => b.card = 3 ∧ v ∈ b).biUnion id).erase v
    let c2 := ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card
    ((∀ w ∈ cov3, 2 ≤ mkD4 L w) → 4 * mkD3 L v ≤ ∑ w ∈ cov3, mkD4 L w) ∧
    (mkD4 L v = 0 → 4 * mkD3 L v - (if 0 < mkD3 L v then 1 else 0) ≤ ∑ w ∈ cov3, mkD4 L w) ∧
    (mkD4 L v = 1 →
      4 * mkD3 L v - (if 0 < mkD3 L v then (if c2 = 42 then 2 else 1) else 0) ≤ ∑ w ∈ cov3, mkD4 L w) := by
  intro cov3 c2
  have hcov3_card : cov3.card = 2 * mkD3 L v := (sum_Rv_d4_le L hsize hlin hcov hn4 v).1
  have hcf := c2_formula_n4_7 L hsize hlin hcov hb4 hn4
  dsimp only at hcf
  let P := Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
  have hP_le2' : P.card ≤ 2 := hP_le2
  have hv_mem_P : v ∈ P := mem_filter.mpr ⟨mem_univ v, hvP⟩
  have hv_not_cov3 : v ∉ cov3 := notMem_erase v _
  -- At most 1 vertex of cov3 lies in P (since v ∈ P \ cov3 and |P| ≤ 2)
  have hcov3_P_le1 : (cov3 ∩ P).card ≤ 1 := by
    have hsub : insert v (cov3 ∩ P) ⊆ P := insert_subset hv_mem_P inter_subset_right
    have hv_not : v ∉ cov3 ∩ P := fun h => hv_not_cov3 (mem_inter.mp h).1
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hv_not] at hle; omega
  have hdj_cov : Disjoint (cov3 ∩ P) (cov3 \ P) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2; exact (mem_sdiff.mp hw2).2 (mem_inter.mp hw1).2
  refine ⟨?_, ?_, ?_⟩
  · intro hall
    have hle := sum_le_sum hall
    rw [sum_const, smul_eq_mul, hcov3_card] at hle; omega
  · intro hd4v0
    -- Since d4 v = 0, w0 ≥ 1, and 3*w0 + w1 ≤ 4 ⇒ w0 = 1, so NO w ∈ cov3 has d4 w = 0!
    have hno0 : ∀ w ∈ cov3, 1 ≤ mkD4 L w := fun w hw => by
      by_contra h0
      have hw0 : mkD4 L w = 0 := by omega
      have hvw : v ≠ w := fun h => hv_not_cov3 (h ▸ hw)
      have hsub : ({v, w} : Finset (Fin 13)) ⊆ Finset.univ.filter fun x => mkD4 L x = 0 := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_univ _, hd4v0⟩
        · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, hw0⟩
      have h2 := card_le_card hsub; rw [card_pair hvw] at h2; omega
    by_cases hpos : 0 < mkD3 L v
    · rw [if_pos hpos]
      have hsplit : ∑ w ∈ cov3, mkD4 L w =
          ∑ w ∈ cov3 ∩ P, mkD4 L w + ∑ w ∈ cov3 \ P, mkD4 L w := by
        rw [← sum_union hdj_cov, Finset.union_comm, Finset.sdiff_union_inter]
      have h1 : (cov3 ∩ P).card ≤ ∑ w ∈ cov3 ∩ P, mkD4 L w := by
        have := sum_le_sum (s := cov3 ∩ P) fun w hw => hno0 w (mem_inter.mp hw).1
        rwa [sum_const, smul_eq_mul, mul_one] at this
      have h2 : 2 * (cov3 \ P).card ≤ ∑ w ∈ cov3 \ P, mkD4 L w := by
        have := sum_le_sum fun w (hw : w ∈ cov3 \ P) => (show 2 ≤ mkD4 L w by
          by_contra hlt; exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ w, by omega⟩))
        rw [sum_const, smul_eq_mul] at this; omega
      have hcard := card_sdiff_add_card_inter cov3 P
      omega
    · rw [if_neg hpos]; omega
  · intro hd4v1
    by_cases hpos : 0 < mkD3 L v
    · rw [if_pos hpos]
      have hsplit : ∑ w ∈ cov3, mkD4 L w =
          ∑ w ∈ cov3 ∩ P, mkD4 L w + ∑ w ∈ cov3 \ P, mkD4 L w := by
        rw [← sum_union hdj_cov, Finset.union_comm, Finset.sdiff_union_inter]
      have h2 : 2 * (cov3 \ P).card ≤ ∑ w ∈ cov3 \ P, mkD4 L w := by
        have := sum_le_sum fun w (hw : w ∈ cov3 \ P) => (show 2 ≤ mkD4 L w by
          by_contra hlt; exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ w, by omega⟩))
        rw [sum_const, smul_eq_mul] at this; omega
      have hcard := card_sdiff_add_card_inter cov3 P
      by_cases hc42 : c2 = 42
      · rw [if_pos hc42]; omega
      · rw [if_neg hc42]
        -- Since d4 v = 1 (w1 ≥ 1) and c2 ≠ 42, we MUST have w0 = 0 (since w0 ≥ 1 ∧ w1 ≥ 1 ⇒ 34 + 6 + 2 ≤ c2 ⇒ c2 = 42)!
        have hw1_pos : 1 ≤ (Finset.univ.filter fun x : Fin 13 => mkD4 L x = 1).card :=
          Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hd4v1⟩⟩
        have hno0 : ∀ w ∈ cov3, 1 ≤ mkD4 L w := fun w _ => by
          by_contra h0
          have hw0_pos : 1 ≤ (Finset.univ.filter fun x : Fin 13 => mkD4 L x = 0).card :=
            Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, by omega⟩⟩
          omega
        have h1 : (cov3 ∩ P).card ≤ ∑ w ∈ cov3 ∩ P, mkD4 L w := by
          have := sum_le_sum (s := cov3 ∩ P) fun w hw => hno0 w (mem_inter.mp hw).1
          rwa [sum_const, smul_eq_mul, mul_one] at this
        omega
    · rw [if_neg hpos]; omega

/-- Extra-block budget for a surjective coloring `c3 : ↑(mkL3 L) → Fin k`:
    total extra blocks across `S(v)` is at most `(12 - k) - blk_ex`, where
    `blk_ex := 7 - disjp - k + d3 v` (clipped at 0). -/
private lemma extra_budget_S {k : ℕ} (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
    (c3 : ↑(mkL3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsurj : Function.Surjective c3)
    (v : Fin 13) :
    let ex := fun c : Fin k => (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).card - 1
    let S := Finset.univ.filter fun c : Fin k => v ∉ mkU L c3 c
    let c2 := ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card
    let disjp := (42 - c2) / 2
    ∑ c : Fin k, ex c + k = (mkL3 L).card ∧
    ∑ c ∈ S, ex c + ((7 + mkD3 L v) - (disjp + k)) ≤ 12 - k := by
  intro ex S c2 disjp
  have hpos_c : ∀ c : Fin k, 1 ≤ (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).card := fun c => by
    obtain ⟨b, hb⟩ := hsurj c
    exact Finset.card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩⟩
  have htot_blks : ∑ c : Fin k, (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).card = (mkL3 L).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := c3) (s := (Finset.univ : Finset ↑(mkL3 L)))
      (t := (Finset.univ : Finset (Fin k))) (fun b _ => mem_univ _)
    rw [card_univ, Fintype.card_coe] at h1; exact h1.symm
  have htot_ex : ∑ c : Fin k, ex c + k = (mkL3 L).card := by
    have h1 : ∑ c : Fin k, (ex c + 1) = ∑ c : Fin k, (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).card :=
      sum_congr rfl fun c _ => by dsimp only [ex]; have := hpos_c c; omega
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, htot_blks] at h1
    exact h1
  refine ⟨htot_ex, ?_⟩
  -- Lower bound on ∑_{c ∉ S} ex c:
  -- Count colors in `C4 = {c | ∃ 4-block in c}`: each color has ≤ 1 four-block except at most `disjp` colors with ≥ 2 four-blocks
  -- Wait: even simpler! Count pairs `(b, c)`? No: `7 = ∑_{c ∈ C4} a4(c) ≤ |C4| + ∑_{c ∈ D} (a4(c) - 1)` — actually by `no_3_disj`? No, without `no_3_disj` wait: we only need `|C4| ≥ 7 - disjp`?
  -- Wait: if a color has 3 four-blocks, it contributes 6 ordered disjoint pairs = 3 to disjp, and 2 to `a4 - 1`!
  -- Even simpler: for EVERY c ∈ C4, `2 * (a4(c) - 1) ≤ a4(c) * (a4(c) - 1) = #{ordered pairs in L4.offDiag with both in c}`!
  -- Wait: for ANY n ≥ 1, `2 * (n - 1) ≤ n * (n - 1)`! YES!
  --   n = 1: 0 ≤ 0; n = 2: 2 ≤ 2; n ≥ 3: 2 ≤ n!
  let a4 := fun c : Fin k => (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4 ∧ c3 b = c).card
  let C4 := Finset.univ.filter fun c : Fin k => 1 ≤ a4 c
  have hsum_a4 : ∑ c : Fin k, a4 c = 7 := by
    have h1 : ∑ c : Fin k, a4 c = (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := c3)
        (s := Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4)
        (t := (Finset.univ : Finset (Fin k))) (fun b _ => mem_univ _)]
      refine sum_congr rfl fun c _ => ?_; dsimp only [a4]; congr 1; ext b; simp
    have h2 : (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4).card = (mkL4 L).card :=
      Finset.card_bij (fun b _ => b.1)
        (fun b hb => mem_filter.mpr ⟨(mem_filter.mp b.2).1, (mem_filter.mp hb).2⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)
    rw [h1, h2, hn4]
  -- Number of disjoint ordered pairs of 4-blocks ≥ ∑_{c} a4(c) * (a4(c) - 1) ≥ 2 * ∑_{c ∈ C4} (a4(c) - 1)
  have hC4_lb : 7 ≤ C4.card + disjp := by
    let disjOff := (mkL4 L).offDiag.filter fun p => ¬ (p.1 ∩ p.2).Nonempty
    have hdisj_card : disjOff.card = 42 - c2 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (mkL4 L).offDiag)
        (p := fun p : Block13 × Block13 => (p.1 ∩ p.2).Nonempty)
      have hoff : (mkL4 L).offDiag.card = 42 := by rw [Finset.offDiag_card, hn4]
      rw [hoff] at htot; change c2 + disjOff.card = 42 at htot; omega
    let F := fun c : Fin k => ((mkL4 L).filter fun b => ∃ h : b ∈ mkL3 L, c3 ⟨b, h⟩ = c).offDiag
    have hF_card : ∀ c : Fin k, (F c).card = a4 c * (a4 c - 1) := fun c => by
      rw [Finset.offDiag_card]
      have hce : ((mkL4 L).filter fun b => ∃ h : b ∈ mkL3 L, c3 ⟨b, h⟩ = c).card = a4 c :=
        Finset.card_bij (fun b hb => ⟨b, (mem_filter.mp hb).2.choose⟩)
          (fun b hb => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hb).1).2, (mem_filter.mp hb).2.choose_spec⟩)
          (fun a _ b _ h => congrArg Subtype.val h)
          (fun b hb => ⟨b.1, mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp b.2).1, (mem_filter.mp hb).2.1⟩, b.2, (mem_filter.mp hb).2.2⟩, Subtype.ext rfl⟩)
      rw [hce]
      rcases a4 c with _ | m
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
    have hF_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) F := by
      intro c₁ _ c₂ _ hne
      show Disjoint (F c₁) (F c₂)
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (mem_filter.mp (mem_offDiag.mp hp1).1).2
      have h2 := (mem_filter.mp (mem_offDiag.mp hp2).1).2
      exact hne (h1.choose_spec.symm.trans h2.choose_spec)
    have hF_sub : (Finset.univ : Finset (Fin k)).biUnion F ⊆ disjOff := by
      intro p hp
      obtain ⟨c, _, hpF⟩ := mem_biUnion.mp hp
      obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hpF
      obtain ⟨h1L4, h1m, h1c⟩ := mem_filter.mp h1
      obtain ⟨h2L4, h2m, h2c⟩ := mem_filter.mp h2
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨h1L4, h2L4, hne⟩, fun hi => ?_⟩
      exact hc3 ⟨p.1, h1m⟩ ⟨p.2, h2m⟩ (fun h => hne (congrArg Subtype.val h)) hi (h1c.trans h2c.symm)
    have hle := card_le_card hF_sub
    rw [card_biUnion hF_disj, hdisj_card] at hle
    have h2le : 2 * ∑ c ∈ C4, (a4 c - 1) ≤ ∑ c : Fin k, (F c).card := by
      calc 2 * ∑ c ∈ C4, (a4 c - 1)
          = ∑ c ∈ C4, 2 * (a4 c - 1) := by rw [mul_sum]
        _ ≤ ∑ c ∈ C4, (F c).card := sum_le_sum fun c _ => by
              rw [hF_card c]
              rcases ha : a4 c with _ | m
              · simp
              · rcases m with _ | m'
                · simp
                · nlinarith
        _ ≤ ∑ c : Fin k, (F c).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    have hsum_C4 : ∑ c ∈ C4, a4 c = 7 := by
      rw [← hsum_a4]; refine sum_subset (subset_univ _) fun c _ hnot => ?_
      have : ¬ (1 ≤ a4 c) := fun h => hnot (mem_filter.mpr ⟨mem_univ c, h⟩)
      omega
    have hsplit_C4 : ∑ c ∈ C4, (a4 c - 1) + C4.card = 7 := by
      have h1 : ∑ c ∈ C4, ((a4 c - 1) + 1) = ∑ c ∈ C4, a4 c :=
        sum_congr rfl fun c hc => by have := (mem_filter.mp hc).2; omega
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hsum_C4] at h1; exact h1
    omega
  -- Now let B3v = {c | ∃ 3-block through v in c}, B4v = {c | ∃ 4-block through v in c}.
  -- Notice C4 ∩ B3v consists of colors OUTSIDE S that contain BOTH a 4-block AND a 3-block (through v), so ex c ≥ 1!
  let B3v := Finset.univ.filter fun c : Fin k => ∃ b : ↑(mkL3 L), b.1.card = 3 ∧ v ∈ b.1 ∧ c3 b = c
  let B4v := Finset.univ.filter fun c : Fin k => ∃ b : ↑(mkL3 L), b.1.card = 4 ∧ v ∈ b.1 ∧ c3 b = c
  have hB3_card : B3v.card = mkD3 L v := by
    symm
    refine Finset.card_bij (fun b hb => c3 ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2.1; omega⟩⟩) ?_ ?_ ?_
    · intro b hb; refine mem_filter.mpr ⟨mem_univ _, ⟨b, _⟩, (mem_filter.mp hb).2.1, (mem_filter.mp hb).2.2, rfl⟩
    · intro a ha b hb heq; by_contra hne
      exact hc3 ⟨a, _⟩ ⟨b, _⟩ (fun h => hne (congrArg Subtype.val h))
        ⟨v, mem_inter.mpr ⟨(mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩⟩ heq
    · intro c hc; obtain ⟨b, hb3, hvb, rfl⟩ := (mem_filter.mp hc).2
      exact ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp b.2).1, hb3, hvb⟩, rfl⟩
  have hB4_card : B4v.card = mkD4 L v := by
    symm
    refine Finset.card_bij (fun b hb => c3 ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2.1; omega⟩⟩) ?_ ?_ ?_
    · intro b hb; refine mem_filter.mpr ⟨mem_univ _, ⟨b, _⟩, (mem_filter.mp hb).2.1, (mem_filter.mp hb).2.2, rfl⟩
    · intro a ha b hb heq; by_contra hne
      exact hc3 ⟨a, _⟩ ⟨b, _⟩ (fun h => hne (congrArg Subtype.val h))
        ⟨v, mem_inter.mpr ⟨(mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩⟩ heq
    · intro c hc; obtain ⟨b, hb4', hvb, rfl⟩ := (mem_filter.mp hc).2
      exact ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp b.2).1, hb4', hvb⟩, rfl⟩
  have hC4_sub : C4 ⊆ S ∪ B4v ∪ B3v := by
    intro c _
    by_cases hv : v ∈ mkU L c3 c
    · obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hv
      have hcb : c3 b = c := (mem_filter.mp hb).2
      have hbL := (mem_filter.mp b.2).1
      have hb3 := (mem_filter.mp b.2).2
      have hb4' := hb4 b.1 hbL
      by_cases h4 : b.1.card = 4
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ c, b, h4, hvb, hcb⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, b, by omega, hvb, hcb⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ c, hv⟩))
  -- Every c ∈ C4 ∩ B3v is NOT in S and has ex c ≥ 1!
  have hdj_S_B3 : Disjoint S (C4 ∩ B3v) := by
    rw [Finset.disjoint_left]; intro c hcS hcCB
    obtain ⟨b, _, hvb, hcb⟩ := (mem_filter.mp (mem_inter.mp hcCB).2).2
    exact (mem_filter.mp hcS).2 (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hcb⟩, hvb⟩)
  have hex_ge1 : ∀ c ∈ C4 ∩ B3v, 1 ≤ ex c := fun c hc => by
    obtain ⟨hC4c, hB3c⟩ := mem_inter.mp hc
    obtain ⟨A, hA⟩ := Finset.card_pos.mp (mem_filter.mp hC4c).2
    obtain ⟨B, hB3, _, hBc⟩ := (mem_filter.mp hB3c).2
    have hAB : A ≠ B := fun h => by have := (mem_filter.mp hA).2.1; rw [h] at this; omega
    have hsub : ({A, B} : Finset ↑(mkL3 L)) ⊆ Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).2.2⟩
      · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hBc⟩
    have h2 := card_le_card hsub; rw [card_pair hAB] at h2
    dsimp only [ex]; omega
  -- Size bound: (C4 ∩ B3v).card ≥ C4.card - (S.card + B4v.card) = C4.card - (k - mkD3 L v)
  have hS_card := S_card_eq L hb4 c3 hc3 v
  have hCB_lb : C4.card ≤ S.card + B4v.card + (C4 ∩ B3v).card := by
    have h1 : C4 ⊆ (S ∪ B4v) ∪ (C4 ∩ B3v) := fun c hc => by
      rcases mem_union.mp (hC4_sub hc) with hSB | hB3
      · exact mem_union_left _ hSB
      · exact mem_union_right _ (mem_inter.mpr ⟨hc, hB3⟩)
    calc C4.card ≤ ((S ∪ B4v) ∪ (C4 ∩ B3v)).card := card_le_card h1
      _ ≤ (S ∪ B4v).card + (C4 ∩ B3v).card := card_union_le _ _
      _ ≤ S.card + B4v.card + (C4 ∩ B3v).card := by have := card_union_le S B4v; omega
  have hsum_le : ∑ c ∈ S, ex c + (C4 ∩ B3v).card ≤ ∑ c : Fin k, ex c := by
    have h1 : (C4 ∩ B3v).card ≤ ∑ c ∈ C4 ∩ B3v, ex c := by
      have := sum_le_sum hex_ge1; rwa [sum_const, smul_eq_mul, mul_one] at this
    have h2 : ∑ c ∈ S ∪ (C4 ∩ B3v), ex c ≤ ∑ c : Fin k, ex c :=
      sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [sum_union hdj_S_B3] at h2; omega
  change S.card + (mkD4 L v + mkD3 L v) = k at hS_card
  omega

/-- Decidable arithmetic kernel for `|P| = 1`, `|P| = 2 Pass 1`, and `|P| = 2 Pass 2 Case B` (`k ∈ {7, 8}`). -/
private def checkUnif (k d4 d3 c2 p0 cid j : ℕ) : Bool :=
  if 3 * d4 + 2 * d3 > 12 then true
  else if c2 > 42 || 2 * p0 > 42 - c2 then true
  else if d4 == 0 && c2 < 40 then true
  else if cid != 0 && c2 < 38 then true
  else if cid != 0 && d4 == 0 && c2 != 42 then true
  else if cid == 1 && d4 == 0 && d3 < 2 then true
  else
    let base := if cid == 2 then 2 else 1
    let nd := if cid == 1 then k - 3 * d4 - 2 * d3 else k - 3 * d4 - 2 * d3 - 1
    if nd == 0 || j >= nd then true
    else
      let d2 := 12 - 3 * d4 - 2 * d3
      let m := (k - d4 - d3 - nd) + j + 1
      let R := d2 + 1 - (base + j)
      let disjp := (42 - c2) / 2
      let blk_ex := (7 + d3) - (disjp + k)
      if blk_ex > 12 - k then true
      else
        let ex_hi := (12 - k) - blk_ex
        let s3x := (11 * d2 + (15 - 3 * d3)) / 3
        let s_deg :=
          if d4 == 0 then 28 - (4 * d3 - if 0 < d3 then 1 else 0) + (15 - 3 * d3)
          else if cid == 0 then 28 - (10 - p0) - 4 * d3 + (15 - 3 * d3)
          else 28 - (10 - p0) - (4 * d3 - if 0 < d3 then (if c2 == 42 then 2 else 1) else 0) + (15 - 3 * d3)
        let Smax := min s3x s_deg
        let rc_blk :=
          if d4 == 1 then 3 * (m + ex_hi) + p0
          else 3 * (m + ex_hi) + min 7 (m + disjp)
        let min_ex :=
          if d4 == 1 then
            if R >= 8 then 2 * m
            else if R == 7 then max m (2 * m - p0)
            else if R >= 5 then m
            else if R == 4 then m - p0
            else 0
          else
            if R >= 12 then 3 * m
            else if R == 11 then max (2 * m) (3 * m - disjp)
            else if R >= 9 then 2 * m
            else if R == 8 then max m (2 * m - disjp)
            else if R >= 5 then m
            else 0
        (m * R > Smax) || (m * R > rc_blk) || (min_ex > ex_hi)

private lemma checkUnif_all_bool :
    ([7, 8] : List ℕ).all (fun k =>
      ([0, 1] : List ℕ).all (fun d4 =>
        ([0, 1, 2] : List ℕ).all (fun cid =>
          (if d4 == 0 then (if cid == 0 then [40, 42] else [42])
           else (if cid == 0 then [36, 38, 40, 42] else [38, 40, 42])).all (fun c2 =>
            (List.range ((42 - c2) / 2 + 1)).all (fun p0 =>
              (List.range (if d4 == 0 then 4 else 3)).all (fun d3 =>
                let nd := if cid == 1 then k - 3 * d4 - 2 * d3 else k - 3 * d4 - 2 * d3 - 1
                (List.range nd).all (fun j => checkUnif k d4 d3 c2 p0 cid j))))))) = true := by
  decide

private lemma checkUnif_all
    {k d4 cid c2 p0 d3 j : ℕ}
    (hk : k ∈ ([7, 8] : List ℕ)) (hd4 : d4 ∈ ([0, 1] : List ℕ)) (hcid : cid ∈ ([0, 1, 2] : List ℕ))
    (hc2 : c2 ∈ (if d4 == 0 then (if cid == 0 then [40, 42] else [42])
                 else (if cid == 0 then [36, 38, 40, 42] else [38, 40, 42])))
    (hp0 : p0 < (42 - c2) / 2 + 1)
    (hd3 : d3 < if d4 == 0 then 4 else 3)
    (hj : j < if cid == 1 then k - 3 * d4 - 2 * d3 else k - 3 * d4 - 2 * d3 - 1) :
    checkUnif k d4 d3 c2 p0 cid j = true := by
  have h := checkUnif_all_bool
  simp only [List.all_eq_true, List.mem_range] at h
  exact h k hk d4 hd4 cid hcid c2 hc2 p0 hp0 d3 hd3 j hj

/-- Pure arithmetic contradiction for `|P| = 1`, `|P| = 2 Pass 1`, and `|P| = 2 Pass 2 Case B` (`k ∈ {7, 8}`). -/
private lemma arith_no_bad_uniform
    (k d4 d3 c2 p0 base nd j m R Smax ex_avail sum_rc sum_ex sum_dc sum_a4 sum_dup4 : ℕ)
    (hk : k = 7 ∨ k = 8) (hd4 : d4 = 0 ∨ d4 = 1) (hd3 : 3 * d4 + 2 * d3 ≤ 12)
    (hc2_le : c2 ≤ 42) (hc2_even : c2 % 2 = 0)
    (hc2_lo : (d4 = 0 → 40 ≤ c2) ∧ (d4 = 1 → 36 ≤ c2))
    (hbase : base = 1 ∨ base = 2)
    (hnd_pos : 0 < nd) (hj : j < nd)
    (hm_def : m = (k - d4 - d3 - nd) + j + 1)
    (hR_def : R = (12 - 3 * d4 - 2 * d3) + 1 - (base + j))
    (hSmax_3x : 3 * Smax ≤ 11 * (12 - 3 * d4 - 2 * d3) + (15 - 3 * d3))
    (hSmax_0 : d4 = 0 → Smax ≤ 28 - (4 * d3 - if 0 < d3 then 1 else 0) + (15 - 3 * d3))
    (hSmax_1 : d4 = 1 → Smax ≤ 28 - (10 - p0) - (4 * d3 - if 0 < d3 then (if c2 = 42 then 2 else 1) else 0) + (15 - 3 * d3))
    (hp0_le : 2 * p0 ≤ 42 - c2)
    (hex_av : ex_avail + ((7 + d3) - ((42 - c2) / 2 + k)) ≤ 12 - k)
    (hrc_lo : m * R ≤ sum_rc) (hrc_hi : sum_rc ≤ Smax)
    (hex_hi : sum_ex ≤ ex_avail)
    (hd4_1_bnd : d4 = 1 → sum_rc ≤ 3 * (m + sum_ex) + sum_dc ∧ sum_dc ≤ p0 ∧
      (8 ≤ R → 2 * m ≤ sum_ex) ∧ (R = 7 → m ≤ sum_ex ∧ 2 * m ≤ sum_ex + sum_dc) ∧
      (5 ≤ R → m ≤ sum_ex) ∧ (R = 4 → m ≤ sum_ex + sum_dc))
    (hd4_0_bnd : d4 = 0 → sum_rc ≤ 3 * (m + sum_ex) + sum_a4 ∧ sum_a4 ≤ 7 ∧ sum_a4 ≤ m + sum_dup4 ∧
      2 * sum_dup4 ≤ 42 - c2 ∧
      (12 ≤ R → 3 * m ≤ sum_ex) ∧ (R = 11 → 2 * m ≤ sum_ex ∧ 3 * m ≤ sum_ex + sum_dup4) ∧
      (9 ≤ R → 2 * m ≤ sum_ex) ∧ (R = 8 → m ≤ sum_ex ∧ 2 * m ≤ sum_ex + sum_dup4) ∧
      (5 ≤ R → m ≤ sum_ex))
    (hcase :
      (base = 1 ∧ nd = k - 3 * d4 - 2 * d3 - 1 ∧
        (d4 = 1 → Smax ≤ 28 - (10 - p0) - 4 * d3 + (15 - 3 * d3))) ∨
      (base = 1 ∧ nd = k - 3 * d4 - 2 * d3 ∧ 38 ≤ c2 ∧ (d4 = 0 → c2 = 42 ∧ 2 ≤ d3)) ∨
      (base = 2 ∧ nd = k - 3 * d4 - 2 * d3 - 1 ∧ 38 ≤ c2 ∧ (d4 = 0 → c2 = 42))) :
    False := by
  have hk_mem : k ∈ ([7, 8] : List ℕ) := by rcases hk with rfl | rfl <;> simp
  have hd4_mem : d4 ∈ ([0, 1] : List ℕ) := by rcases hd4 with rfl | rfl <;> simp
  have hp0_lt : p0 < (42 - c2) / 2 + 1 := by
    clear hd4_0_bnd hd4_1_bnd hSmax_0 hSmax_1 hc2_lo hcase hbase hSmax_3x hex_av hrc_lo hrc_hi hex_hi hR_def hm_def
    omega
  have hd3_lt : d3 < if d4 == 0 then 4 else 3 := by
    clear hd4_0_bnd hd4_1_bnd hSmax_0 hSmax_1 hc2_lo hbase hSmax_3x hex_av hp0_le hrc_lo hrc_hi hex_hi hR_def hm_def
    rcases hk with rfl | rfl <;> rcases hd4 with rfl | rfl <;>
      rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> simp <;> omega
  -- Pick cid ∈ {0, 1, 2} matching hcase
  have hcid : ∃ cid : Fin 3,
      checkUnif k d4 d3 c2 p0 cid.1 j = true ∧
      (cid.1 = 0 ∧ base = 1 ∧ nd = k - 3 * d4 - 2 * d3 - 1 ∧
        (d4 = 1 → Smax ≤ 28 - (10 - p0) - 4 * d3 + (15 - 3 * d3)) ∨
       cid.1 = 1 ∧ base = 1 ∧ nd = k - 3 * d4 - 2 * d3 ∧ 38 ≤ c2 ∧ (d4 = 0 → c2 = 42 ∧ 2 ≤ d3) ∨
       cid.1 = 2 ∧ base = 2 ∧ nd = k - 3 * d4 - 2 * d3 - 1 ∧ 38 ≤ c2 ∧ (d4 = 0 → c2 = 42)) := by
    rcases hcase with h | h | h
    · have hc2m : c2 ∈ (if d4 == 0 then (if (0 : ℕ) == 0 then [40, 42] else [42])
                        else (if (0 : ℕ) == 0 then [36, 38, 40, 42] else [38, 40, 42])) := by
        clear hd4_0_bnd hd4_1_bnd hSmax_0 hSmax_1 hbase hSmax_3x hex_av hp0_le hrc_lo hrc_hi hex_hi hR_def hm_def h
        rcases hd4 with rfl | rfl
        · have := hc2_lo.1 rfl; simp only [beq_self_eq_true, ↓reduceIte]
          have : c2 = 40 ∨ c2 = 42 := by omega
          rcases this with rfl | rfl <;> simp
        · have := hc2_lo.2 rfl; simp only [show ((1 : ℕ) == 0) = false by decide, beq_self_eq_true, ↓reduceIte]
          have : c2 = 36 ∨ c2 = 38 ∨ c2 = 40 ∨ c2 = 42 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp
      exact ⟨⟨0, by decide⟩, checkUnif_all hk_mem hd4_mem (by simp) hc2m hp0_lt hd3_lt (by simpa using h.2.1 ▸ hj), Or.inl ⟨rfl, h⟩⟩
    · have hc2m : c2 ∈ (if d4 == 0 then (if (1 : ℕ) == 0 then [40, 42] else [42])
                        else (if (1 : ℕ) == 0 then [36, 38, 40, 42] else [38, 40, 42])) := by
        clear hd4_0_bnd hd4_1_bnd hSmax_0 hSmax_1 hbase hSmax_3x hex_av hp0_le hrc_lo hrc_hi hex_hi hR_def hm_def hc2_lo
        rcases hd4 with rfl | rfl
        · have := (h.2.2.2 rfl).1; simp [this]
        · have := h.2.2.1; simp only [show ((1 : ℕ) == 0) = false by decide]
          have : c2 = 38 ∨ c2 = 40 ∨ c2 = 42 := by omega
          rcases this with rfl | rfl | rfl <;> simp
      exact ⟨⟨1, by decide⟩, checkUnif_all hk_mem hd4_mem (by simp) hc2m hp0_lt hd3_lt (by simpa using h.2.1 ▸ hj), Or.inr (Or.inl ⟨rfl, h⟩)⟩
    · have hc2m : c2 ∈ (if d4 == 0 then (if (2 : ℕ) == 0 then [40, 42] else [42])
                        else (if (2 : ℕ) == 0 then [36, 38, 40, 42] else [38, 40, 42])) := by
        clear hd4_0_bnd hd4_1_bnd hSmax_0 hSmax_1 hbase hSmax_3x hex_av hp0_le hrc_lo hrc_hi hex_hi hR_def hm_def hc2_lo
        rcases hd4 with rfl | rfl
        · have := h.2.2.2 rfl; simp [this]
        · have := h.2.2.1; simp only [show ((1 : ℕ) == 0) = false by decide, show ((2 : ℕ) == 0) = false by decide]
          have : c2 = 38 ∨ c2 = 40 ∨ c2 = 42 := by omega
          rcases this with rfl | rfl | rfl <;> simp
      exact ⟨⟨2, by decide⟩, checkUnif_all hk_mem hd4_mem (by simp) hc2m hp0_lt hd3_lt (by simpa using h.2.1 ▸ hj), Or.inr (Or.inr ⟨rfl, h⟩)⟩
  obtain ⟨cid, hchk, hcinfo⟩ := hcid
  have hrc_S : m * R ≤ Smax := hrc_lo.trans hrc_hi
  unfold checkUnif at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    gt_iff_lt, ge_iff_le] at hchk
  have h1_f : ¬ (3 * d4 + 2 * d3 > 12) := by omega
  have h2_f : ¬ (c2 > 42 ∨ 2 * p0 > 42 - c2) := by omega
  have h3_f : ¬ (d4 = 0 ∧ c2 < 40) := by rintro ⟨rfl, hlt⟩; have := hc2_lo.1 rfl; omega
  have h4_f : ¬ (cid.1 ≠ 0 ∧ c2 < 38) := by
    rintro ⟨hne, hlt⟩; rcases hcinfo with ⟨h0, _⟩ | ⟨_, _, _, hc38, _⟩ | ⟨_, _, _, hc38, _⟩ <;> omega
  have h5_f : ¬ ((cid.1 ≠ 0 ∧ d4 = 0) ∧ c2 ≠ 42) := by
    rintro ⟨⟨hne, rfl⟩, hnc⟩; rcases hcinfo with ⟨h0, _⟩ | ⟨_, _, _, _, h0⟩ | ⟨_, _, _, _, h0⟩
    · exact hne h0
    · exact hnc (h0 rfl).1
    · exact hnc (h0 rfl)
  have h6_f : ¬ ((cid.1 = 1 ∧ d4 = 0) ∧ d3 < 2) := by
    rintro ⟨⟨h1, rfl⟩, hlt⟩; rcases hcinfo with ⟨h0, _⟩ | ⟨_, _, _, _, h0⟩ | ⟨h2, _⟩
    · omega
    · have := (h0 rfl).2; omega
    · omega
  rw [if_neg h1_f, if_neg h2_f, if_neg h3_f, if_neg h4_f, if_neg h5_f, if_neg h6_f] at hchk
  have hbase_eq : (if cid.1 = 2 then 2 else 1) = base := by
    rcases hcinfo with ⟨h0, rfl, _⟩ | ⟨h1, rfl, _⟩ | ⟨h2, rfl, _⟩
    · simp [h0]
    · simp [h1]
    · simp [h2]
  have hnd_eq : (if cid.1 = 1 then k - 3 * d4 - 2 * d3 else k - 3 * d4 - 2 * d3 - 1) = nd := by
    rcases hcinfo with ⟨h0, _, rfl, _⟩ | ⟨h1, _, rfl, _⟩ | ⟨h2, _, rfl, _⟩
    · simp [h0]
    · simp [h1]
    · simp [h2]
  rw [hbase_eq, hnd_eq] at hchk
  have h7_f : ¬ (nd = 0 ∨ nd ≤ j) := by
    rintro (h0 | hle)
    · exact absurd h0 (Nat.ne_of_gt hnd_pos)
    · exact not_le_of_gt hj hle
  have h8_f : ¬ (12 - k < (7 + d3) - ((42 - c2) / 2 + k)) := by
    intro hlt; exact absurd (Nat.le_trans (Nat.le_add_left _ _) hex_av) (not_le_of_gt hlt)
  rw [if_neg h7_f, if_neg h8_f] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rw [← hm_def, ← hR_def] at hchk
  have hex_le : ex_avail ≤ (12 - k) - ((7 + d3) - ((42 - c2) / 2 + k)) := Nat.le_sub_of_add_le hex_av
  have hS_le : Smax ≤ min ((11 * (12 - 3 * d4 - 2 * d3) + (15 - 3 * d3)) / 3)
      (if d4 = 0 then 28 - (4 * d3 - if 0 < d3 then 1 else 0) + (15 - 3 * d3)
       else if cid.1 = 0 then 28 - (10 - p0) - 4 * d3 + (15 - 3 * d3)
       else 28 - (10 - p0) - (4 * d3 - if 0 < d3 then (if c2 = 42 then 2 else 1) else 0) + (15 - 3 * d3)) := by
    refine le_min ((Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using hSmax_3x)) ?_
    by_cases hd0 : d4 = 0
    · rw [if_pos hd0]; exact hSmax_0 hd0
    · rw [if_neg hd0]
      have hd1 : d4 = 1 := hd4.resolve_left hd0
      by_cases hc0 : cid.1 = 0
      · rw [if_pos hc0]
        rcases hcinfo with ⟨_, _, _, hS1p⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hS1p hd1
        · exact absurd (hc0.symm.trans h1) (by decide)
        · exact absurd (hc0.symm.trans h2) (by decide)
      · rw [if_neg hc0]; exact hSmax_1 hd1
  clear hcase hcinfo hSmax_0 hSmax_1 hSmax_3x h1_f h2_f h3_f h4_f h5_f h6_f h7_f h8_f hbase_eq hnd_eq hc2_lo hbase
  rcases hchk with (hgtS | hgtBlk) | hgtEx
  · exact absurd (hrc_S.trans hS_le) (not_le_of_gt hgtS)
  · rcases hd4 with rfl | rfl
    · obtain ⟨h1, h2, h3, h4, _⟩ := hd4_0_bnd rfl
      simp only [show ¬ (0 = 1) by decide, ↓reduceIte] at hgtBlk
      have hdup_le : sum_dup4 ≤ (42 - c2) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using h4)
      have ha4_le : sum_a4 ≤ min 7 (m + (42 - c2) / 2) := le_min h2 (h3.trans (Nat.add_le_add_left hdup_le m))
      have hle : m * R ≤ 3 * (m + ((12 - k) - ((7 + d3) - ((42 - c2) / 2 + k)))) + min 7 (m + (42 - c2) / 2) :=
        hrc_lo.trans (h1.trans (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.add_le_add_left (hex_hi.trans hex_le) m)) ha4_le))
      exact absurd hle (not_le_of_gt hgtBlk)
    · obtain ⟨h1, h2, _⟩ := hd4_1_bnd rfl
      simp only [↓reduceIte] at hgtBlk
      have hle : m * R ≤ 3 * (m + ((12 - k) - ((7 + d3) - ((42 - c2) / 2 + k)))) + p0 :=
        hrc_lo.trans (h1.trans (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.add_le_add_left (hex_hi.trans hex_le) m)) h2))
      exact absurd hle (not_le_of_gt hgtBlk)
  · clear hS_le hrc_S hrc_lo hrc_hi
    rcases hd4 with rfl | rfl
    · obtain ⟨_, _, _, h4, h5, h6, h7, h8, h9⟩ := hd4_0_bnd rfl
      clear hd4_0_bnd hd4_1_bnd
      simp only [show ¬ (0 = 1) by decide, ↓reduceIte] at hgtEx
      have hdup_le : sum_dup4 ≤ (42 - c2) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using h4)
      by_cases h12 : 12 ≤ R
      · rw [if_pos h12] at hgtEx; have := h5 h12; omega
      · rw [if_neg h12] at hgtEx
        by_cases h11 : R = 11
        · rw [if_pos h11] at hgtEx; have := h6 h11; omega
        · rw [if_neg h11] at hgtEx
          by_cases h9' : 9 ≤ R
          · rw [if_pos h9'] at hgtEx; have := h7 h9'; omega
          · rw [if_neg h9'] at hgtEx
            by_cases h8' : R = 8
            · rw [if_pos h8'] at hgtEx; have := h8 h8'; omega
            · rw [if_neg h8'] at hgtEx
              by_cases h5' : 5 ≤ R
              · rw [if_pos h5'] at hgtEx; have := h9 h5'; omega
              · rw [if_neg h5'] at hgtEx; omega
    · obtain ⟨_, h2, h3, h4, h5, h6⟩ := hd4_1_bnd rfl
      clear hd4_0_bnd hd4_1_bnd
      simp only [↓reduceIte] at hgtEx
      by_cases h8' : 8 ≤ R
      · rw [if_pos h8'] at hgtEx; have := h3 h8'; omega
      · rw [if_neg h8'] at hgtEx
        by_cases h7' : R = 7
        · rw [if_pos h7'] at hgtEx; have := h4 h7'; omega
        · rw [if_neg h7'] at hgtEx
          by_cases h5' : 5 ≤ R
          · rw [if_pos h5'] at hgtEx; have := h5 h5'; omega
          · rw [if_neg h5'] at hgtEx
            by_cases h4' : R = 4
            · rw [if_pos h4'] at hgtEx; have := h6 h4'; omega
            · rw [if_neg h4'] at hgtEx; omega

set_option maxHeartbeats 800000 in
/-- Wrapper proving the `exists_top_nd_order` condition for `|P| = 1`, `|P| = 2 Pass 1`, and `|P| = 2 Pass 2B`. -/
private lemma no_bad_subset_uniform {k : ℕ} (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
    (hno34 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hk : k = 7 ∨ k = 8)
    (c3 : ↑(mkL3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsurj : Function.Surjective c3)
    (hP_le2 : (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card ≤ 2)
    (v : Fin 13) (hvP : mkD4 L v ≤ 1)
    (base nd : ℕ) (hbase : base = 1 ∨ base = 2)
    (hcase :
      (base = 1 ∧ nd = k - 3 * mkD4 L v - 2 * mkD3 L v - 1 ∧
        (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card = 1) ∨
      (base = 1 ∧ nd = k - 3 * mkD4 L v - 2 * mkD3 L v ∧
        (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card = 2 ∧
        (mkD4 L v = 0 → 2 ≤ mkD3 L v)) ∨
      (base = 2 ∧ nd = k - 3 * mkD4 L v - 2 * mkD3 L v - 1 ∧
        (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card = 2)) :
    let S := Finset.univ.filter fun c : Fin k => v ∉ mkU L c3 c
    nd ≤ S.card ∧
    ∀ j : ℕ, j < nd →
      ¬ ((S.card - nd) + j + 1 ≤
        (S.filter fun c => (mkRv L v \ mkU L c3 c).card < base + j).card) := by
  intro S
  have h12v := deg_eq_12_gen L hsize hlin hcov hb4 v
  change mkD2 L v + 3 * mkD4 L v + 2 * mkD3 L v = 12 at h12v
  have hS_card := S_card_eq L hb4 c3 hc3 v
  change S.card + (mkD4 L v + mkD3 L v) = k at hS_card
  have hnd_le : nd ≤ S.card := by
    rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _⟩ <;> omega
  refine ⟨hnd_le, fun j hj hge => ?_⟩
  have hcf := c2_formula_n4_7 L hsize hlin hcov hb4 hn4
  dsimp only at hcf
  let c2 := ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card
  let w0 := (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 0).card
  let w1 := (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 1).card
  have hP_eq : (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card = w0 + w1 := by
    have hsp : (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1) =
        (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 0) ∪
        (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 1) := by
      ext w; simp only [mem_filter, mem_union, mem_univ, true_and]; omega
    have hdj : Disjoint (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 0)
        (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 1) := by
      rw [Finset.disjoint_left]; intro w h0 h1
      have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
    rw [hsp, card_union_of_disjoint hdj]
  -- Extract a subset M ⊆ S of exact size m = (S.card - nd) + j + 1
  obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq hge
  have hM_S : M ⊆ S := hMsub.trans (filter_subset _ _)
  let m := (S.card - nd) + j + 1
  let R := mkD2 L v + 1 - (base + j)
  have hR_le : ∀ c ∈ M, R ≤ (mkRv L v ∩ mkU L c3 c).card := fun c hc => by
    have hlt := (mem_filter.mp (hMsub hc)).2
    have hsp := card_sdiff_add_card_inter (mkRv L v) (mkU L c3 c)
    rw [mkRv_card L v] at hsp
    omega
  let ex := fun c : Fin k => (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).card - 1
  have hpos_c : ∀ c : Fin k, 1 ≤ (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).card := fun c => by
    obtain ⟨b, hb⟩ := hsurj c; exact Finset.card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩⟩
  have hbud := extra_budget_S L hb4 hL3_12 hn4 c3 hc3 hsurj v
  dsimp only at hbud
  let sum_rc := ∑ c ∈ M, (mkRv L v ∩ mkU L c3 c).card
  let sum_ex := ∑ c ∈ M, ex c
  let Smax := ∑ w ∈ mkRv L v, (mkD4 L w + mkD3 L w)
  have hrc_lo : m * R ≤ sum_rc := by
    have := sum_le_sum hR_le
    rwa [sum_const, smul_eq_mul, hMcard] at this
  have hrc_hi : sum_rc ≤ Smax := by
    calc sum_rc ≤ ∑ c : Fin k, (mkRv L v ∩ mkU L c3 c).card :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = Smax := sum_Rv_inter_U_eq L hb4 c3 hc3 v
  have hex_hi : sum_ex ≤ ∑ c ∈ S, ex c :=
    sum_le_sum_of_subset_of_nonneg hM_S fun _ _ _ => Nat.zero_le _
  have hS3x := sum_Rv_3x_le L hsize hlin hcov hb4 hL3_12 hn4 v
  have hSd3 := sum_Rv_d3_le L hsize hlin hcov hb4 hL3_12 hn4 v
  have hSd4 := sum_Rv_d4_le L hsize hlin hcov hn4 v
  have hcov3 := sum_cov3_d4_ge L hsize hlin hcov hb4 hn4 v hvP hP_le2
  dsimp only at hSd4 hcov3
  have hSmax_eq : Smax = ∑ w ∈ mkRv L v, mkD4 L w + ∑ w ∈ mkRv L v, mkD3 L w := sum_add_distrib
  -- Handle d4 v = 0 vs d4 v = 1 to supply p0, sum_dc, sum_a4, sum_dup4
  by_cases hd4v : mkD4 L v = 0
  · -- d4 v = 0
    have hw0_pos : 1 ≤ w0 := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hd4v⟩⟩
    let a4 := fun c : Fin k => ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).filter fun b => b.1.card = 4).card
    let dup4 := fun c : Fin k => if 2 ≤ a4 c then 1 else 0
    have ha4_sum_le7 : ∑ c ∈ M, a4 c ≤ 7 := by
      have htot : ∑ c : Fin k, a4 c = 7 := by
        have h1 : ∑ c : Fin k, a4 c = (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := c3)
            (s := Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4)
            (t := (Finset.univ : Finset (Fin k))) (fun b _ => mem_univ _)]
          refine sum_congr rfl fun c _ => ?_; dsimp only [a4]; congr 1; ext b; simp [and_comm]
        have h2 : (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4).card = (mkL4 L).card :=
          Finset.card_bij (fun b _ => b.1)
            (fun b hb => mem_filter.mpr ⟨(mem_filter.mp b.2).1, (mem_filter.mp hb).2⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩⟩,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)
        rw [h1, h2, hn4]
      exact (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (le_of_eq htot)
    have hdup4_le : 2 * ∑ c ∈ M, dup4 c ≤ 42 - c2 := by
      have h1 : ∑ c ∈ M, dup4 c ≤ (Finset.univ.filter fun c : Fin k =>
          2 ≤ (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4 ∧ c3 b = c).card).card := by
        calc ∑ c ∈ M, dup4 c ≤ ∑ c : Fin k, dup4 c := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = (Finset.univ.filter fun c : Fin k => 2 ≤ a4 c).card := by rw [← card_filter]
          _ = (Finset.univ.filter fun c : Fin k =>
                2 ≤ (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4 ∧ c3 b = c).card).card := by
                congr 1; ext c; simp only [mem_filter, mem_univ, true_and, a4]
                have : ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).filter fun b => b.1.card = 4) =
                    (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4 ∧ c3 b = c) := by
                  ext b; simp [and_comm]
                rw [this]
      have h2 := dup4_colors_le_disjp L hn4 c3 hc3
      dsimp only at h2; omega
    have hrc_each : ∀ c ∈ M,
        (mkRv L v ∩ mkU L c3 c).card ≤ 3 * (1 + ex c) + a4 c ∧
        a4 c ≤ 1 + dup4 c ∧ a4 c ≤ 1 + ex c := fun c _ => by
      have h := rc_le_of_d4_eq_0 L hb4 hno34 c3 hc3 v c
      change (mkRv L v ∩ mkU L c3 c).card ≤ 3 * (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).card + a4 c ∧
        a4 c ≤ 2 at h
      have hp := hpos_c c
      have ha4_le_blks : a4 c ≤ (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).card :=
        card_le_card (filter_subset _ _)
      have hdup : a4 c ≤ 1 + dup4 c := by dsimp only [dup4]; split_ifs <;> omega
      have hex_c : ex c + 1 = (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).card := by dsimp only [ex]; omega
      omega
    have hsum_rc_le : sum_rc ≤ 3 * (m + sum_ex) + ∑ c ∈ M, a4 c := by
      have h1 := sum_le_sum fun c hc => (hrc_each c hc).1
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hMcard] at h1
      exact h1
    have ha4_le_md : ∑ c ∈ M, a4 c ≤ m + ∑ c ∈ M, dup4 c := by
      have h1 := sum_le_sum fun c hc => (hrc_each c hc).2.1
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hMcard] at h1; exact h1
    refine arith_no_bad_uniform k (mkD4 L v) (mkD3 L v) c2 0 base nd j m R Smax (∑ c ∈ S, ex c) sum_rc sum_ex 0
      (∑ c ∈ M, a4 c) (∑ c ∈ M, dup4 c) hk (Or.inl hd4v) (by omega) hcf.2.1 (by omega)
      ⟨fun _ => by omega, fun h => by omega⟩ hbase (by omega) hj (by dsimp only [m]; omega) (by dsimp only [R]; omega)
      (by omega) (fun _ => by have := hSd4.2.2.1 hd4v; have := hcov3.2.1 hd4v; omega) (fun h => by omega)
      (by omega) hbud.2 hrc_lo hrc_hi hex_hi (fun h => by omega) ?_ ?_
    · intro _
      refine ⟨hsum_rc_le, ha4_sum_le7, ha4_le_md, hdup4_le, ?_, ?_, ?_, ?_, ?_⟩
      · intro h12R; have := sum_le_sum fun c hc => (show 3 ≤ ex c by
          have := hR_le c hc; have := hrc_each c hc; have : dup4 c ≤ 1 := by dsimp only [dup4]; split_ifs <;> omega
          omega)
        rw [sum_const, smul_eq_mul, hMcard] at this; omega
      · intro h11R
        refine ⟨?_, ?_⟩
        · have := sum_le_sum fun c hc => (show 2 ≤ ex c by
            have := hR_le c hc; have := hrc_each c hc; have : dup4 c ≤ 1 := by dsimp only [dup4]; split_ifs <;> omega
            omega)
          rw [sum_const, smul_eq_mul, hMcard] at this; omega
        · have := sum_le_sum fun c hc => (show 3 ≤ ex c + dup4 c by
            have := hR_le c hc; have := hrc_each c hc; omega)
          rw [sum_const, smul_eq_mul, hMcard, sum_add_distrib] at this; omega
      · intro h9R; have := sum_le_sum fun c hc => (show 2 ≤ ex c by
          have := hR_le c hc; have := hrc_each c hc; have : dup4 c ≤ 1 := by dsimp only [dup4]; split_ifs <;> omega
          omega)
        rw [sum_const, smul_eq_mul, hMcard] at this; omega
      · intro h8R
        refine ⟨?_, ?_⟩
        · have := sum_le_sum fun c hc => (show 1 ≤ ex c by
            have := hR_le c hc; have := hrc_each c hc; have : dup4 c ≤ 1 := by dsimp only [dup4]; split_ifs <;> omega
            omega)
          rw [sum_const, smul_eq_mul, hMcard] at this; omega
        · have := sum_le_sum fun c hc => (show 2 ≤ ex c + dup4 c by
            have := hR_le c hc; have := hrc_each c hc; omega)
          rw [sum_const, smul_eq_mul, hMcard, sum_add_distrib] at this; omega
      · intro h5R; have := sum_le_sum fun c hc => (show 1 ≤ ex c by
          have := hR_le c hc; have := hrc_each c hc; have : dup4 c ≤ 1 := by dsimp only [dup4]; split_ifs <;> omega
          omega)
        rw [sum_const, smul_eq_mul, hMcard] at this; omega
    · rcases hcase with ⟨hb1, hnd1, hP1⟩ | ⟨hb1, hnd1, hP2, hd3_2⟩ | ⟨hb2, hnd2, hP2⟩
      · exact Or.inl ⟨hb1, hnd1, fun h => by omega⟩
      · exact Or.inr (Or.inl ⟨hb1, hnd1, by omega, fun _ => ⟨by omega, hd3_2 hd4v⟩⟩)
      · exact Or.inr (Or.inr ⟨hb2, hnd2, by omega, fun _ => by omega⟩)
  · -- d4 v = 1
    have hd4v1 : mkD4 L v = 1 := by omega
    have hw1_pos : 1 ≤ w1 := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hd4v1⟩⟩
    obtain ⟨Bv, hBv, hvBv, _, hp0_le, hsum_Bv⟩ := unique_B4_identities L hlin hn4 v hd4v1
    let P0 := (mkL4 L).filter fun b => Disjoint b Bv
    have hsum_Bv' : ∑ w ∈ Bv, mkD4 L w + P0.card = 10 := hsum_Bv
    let hasP0 : Fin k → Prop := fun c =>
      ∃ b : ↑(mkL3 L), c3 b = c ∧ b.1.card = 4 ∧ Disjoint b.1 Bv
    let dc : Fin k → ℕ := fun c => if hasP0 c then 1 else 0
    have hdc_sum_le : ∑ c ∈ M, dc c ≤ P0.card := by
      let M1 := M.filter hasP0
      have hsum_eq : ∑ c ∈ M, dc c = M1.card := by simp only [dc, M1, card_filter]
      rw [hsum_eq]
      let g : Fin k → Block13 := fun c => if h : hasP0 c then h.choose.1 else ∅
      have hg_mem : ∀ c ∈ M1, g c ∈ P0 := fun c hc => by
        have hp : hasP0 c := (mem_filter.mp hc).2
        simp only [g, dif_pos hp]
        have hs := hp.choose_spec
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp.choose.2).1, hs.2.1⟩, hs.2.2⟩
      have hg_inj : Set.InjOn g M1 := fun c₁ hc₁ c₂ hc₂ heq => by
        have hp1 : hasP0 c₁ := (mem_filter.mp hc₁).2
        have hp2 : hasP0 c₂ := (mem_filter.mp hc₂).2
        simp only [g, dif_pos hp1, dif_pos hp2] at heq
        have hsub : hp1.choose = hp2.choose := Subtype.ext heq
        rw [← hp1.choose_spec.1, ← hp2.choose_spec.1, hsub]
      calc M1.card = (M1.image g).card := (card_image_of_injOn hg_inj).symm
        _ ≤ P0.card := card_le_card fun b hb => by obtain ⟨c, hc, rfl⟩ := mem_image.mp hb; exact hg_mem c hc
    have hrc_each : ∀ c ∈ M, (mkRv L v ∩ mkU L c3 c).card ≤ 3 * (1 + ex c) + dc c ∧ dc c ≤ 1 := fun c _ => by
      have h := rc_le_of_d4_eq_1 L hsize hlin hcov hb4 hno34 c3 hc3 v Bv hBv hvBv c
      dsimp only at h
      have hp := hpos_c c
      have hiff : (∃ b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = c), b.1.card = 4 ∧ Disjoint b.1 Bv) ↔ hasP0 c := by
        constructor
        · rintro ⟨b, hb, h4, hd⟩; exact ⟨b, (mem_filter.mp hb).2, h4, hd⟩
        · rintro ⟨b, hc, h4, hd⟩; exact ⟨b, mem_filter.mpr ⟨mem_univ b, hc⟩, h4, hd⟩
      by_cases hex : hasP0 c
      · have hex' : ∃ b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = c), b.1.card = 4 ∧ Disjoint b.1 Bv := hiff.mpr hex
        rw [if_pos hex'] at h
        have hdc1 : dc c = 1 := if_pos hex
        dsimp only [ex] at *; omega
      · have hex' : ¬ ∃ b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = c), b.1.card = 4 ∧ Disjoint b.1 Bv := fun h' => hex (hiff.mp h')
        rw [if_neg hex'] at h
        have hdc0 : dc c = 0 := if_neg hex
        dsimp only [ex] at *; omega
    have hsum_rc_le : sum_rc ≤ 3 * (m + sum_ex) + ∑ c ∈ M, dc c := by
      have h1 := sum_le_sum fun c hc => (hrc_each c hc).1
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hMcard] at h1
      exact h1
    have hSd4_1 := (hSd4.2.2.2 Bv hBv hvBv).2.2
    have hcov3_1 : 4 * mkD3 L v - (if 0 < mkD3 L v then (if c2 = 42 then 2 else 1) else 0) ≤
        ∑ w ∈ ((L.filter fun b => b.card = 3 ∧ v ∈ b).biUnion id).erase v, mkD4 L w := hcov3.2.2 hd4v1
    refine arith_no_bad_uniform k (mkD4 L v) (mkD3 L v) c2 P0.card base nd j m R Smax (∑ c ∈ S, ex c) sum_rc sum_ex
      (∑ c ∈ M, dc c) 0 0 hk (Or.inr hd4v1) (by omega) hcf.2.1 (by omega)
      ⟨fun h => by omega, fun _ => by omega⟩ hbase (by omega) hj (by dsimp only [m]; omega) (by dsimp only [R]; omega)
      (by omega) (fun h => by omega) (fun _ => by omega)
      hp0_le hbud.2 hrc_lo hrc_hi hex_hi ?_ (fun h => by omega) ?_
    · intro _
      refine ⟨hsum_rc_le, hdc_sum_le, ?_, ?_, ?_, ?_⟩
      · intro h8R; have := sum_le_sum fun c hc => (show 2 ≤ ex c by
          have := hR_le c hc; have := hrc_each c hc; omega)
        rw [sum_const, smul_eq_mul, hMcard] at this; omega
      · intro h7R
        refine ⟨?_, ?_⟩
        · have := sum_le_sum fun c hc => (show 1 ≤ ex c by
            have := hR_le c hc; have := hrc_each c hc; omega)
          rw [sum_const, smul_eq_mul, hMcard] at this; omega
        · have := sum_le_sum fun c hc => (show 2 ≤ ex c + dc c by
            have := hR_le c hc; have := hrc_each c hc; omega)
          rw [sum_const, smul_eq_mul, hMcard, sum_add_distrib] at this; omega
      · intro h5R; have := sum_le_sum fun c hc => (show 1 ≤ ex c by
          have := hR_le c hc; have := hrc_each c hc; omega)
        rw [sum_const, smul_eq_mul, hMcard] at this; omega
      · intro h4R; have := sum_le_sum fun c hc => (show 1 ≤ ex c + dc c by
          have := hR_le c hc; have := hrc_each c hc; omega)
        rw [sum_const, smul_eq_mul, hMcard, sum_add_distrib] at this; omega
    · rcases hcase with ⟨hb1, hnd1, hP1⟩ | ⟨hb1, hnd1, hP2, hd3_2⟩ | ⟨hb2, hnd2, hP2⟩
      · refine Or.inl ⟨hb1, hnd1, fun _ => ?_⟩
        have hall_cov3 : ∀ w ∈ ((L.filter fun b => b.card = 3 ∧ v ∈ b).biUnion id).erase v, 2 ≤ mkD4 L w := fun w hw => by
          have hwv : w ≠ v := (mem_erase.mp hw).1
          by_contra hlt
          have hwP : w ∈ Finset.univ.filter fun x : Fin 13 => mkD4 L x ≤ 1 := mem_filter.mpr ⟨mem_univ w, by omega⟩
          have hvP' : v ∈ Finset.univ.filter fun x : Fin 13 => mkD4 L x ≤ 1 := mem_filter.mpr ⟨mem_univ v, hvP⟩
          have h2 : 2 ≤ (Finset.univ.filter fun x : Fin 13 => mkD4 L x ≤ 1).card := by
            have hsub : ({v, w} : Finset (Fin 13)) ⊆ Finset.univ.filter fun x : Fin 13 => mkD4 L x ≤ 1 := by
              intro z hz; rcases mem_insert.mp hz with rfl | hz
              · exact hvP'
              · rw [mem_singleton.mp hz]; exact hwP
            have := card_le_card hsub; rwa [card_pair hwv.symm] at this
          omega
        have hc4 := hcov3.1 hall_cov3
        omega
      · exact Or.inr (Or.inl ⟨hb1, hnd1, by omega, fun h => by omega⟩)
      · exact Or.inr (Or.inr ⟨hb2, hnd2, by omega, fun h => by omega⟩)

/-- Decidable arithmetic kernel for `|P| = 2 Pass 2 Case A` (`k ∈ {7, 8}`), returning `true` when
    pure arithmetic kills the tuple OR it is one of the 5 tight `S_1`-maximality cases. -/
private def checkPass2A (k d4 d3 c2 p0 j m_in : ℕ) : Bool :=
  if 3 * d4 + 2 * d3 > 12 then true
  else if c2 > 42 || 2 * p0 > 42 - c2 || c2 < 38 then true
  else if d4 == 0 && c2 != 42 then true
  else
    let nd0_raw := k - 3 * d4 - 2 * d3
    let nd0 := nd0_raw - 1
    let nd0p := nd0 - 1
    if nd0p == 0 || j >= nd0p then true
    else
      let d2 := 12 - 3 * d4 - 2 * d3
      let m := (k - d4 - d3 - nd0) + j + 1
      let nd1_max := if d4 == 0 then min nd0_raw (k - 3) else nd0_raw
      if m_in > m || m_in >= nd1_max then true
      else
        let disjp := (42 - c2) / 2
        let blk_ex := (7 + d3) - (disjp + k)
        if blk_ex > 12 - k then true
        else if (d4 == 0 && d3 == 0 && c2 == 42 && j == 0 &&
            ((k == 7 && (m_in == 1 || m_in == 2)) || (k == 8 && m_in == 2))) then true
        else if (k == 8 && d4 == 0 && d3 == 1 && c2 == 42 && j == 1 && m_in == 4) then true
        else if (k == 7 && d4 == 1 && d3 == 0 && c2 == 38 && p0 == 2 && j == 1 && m_in == 3) then true
        else
          let ex_hi := (12 - k) - blk_ex
          let R := d2 - 1 - j
          let m_out := m - m_in
          let r_cstar_lb :=
            if d4 == 0 then (if d3 == 0 then 3 else if d3 == 1 then 2 else 0)
            else (if d3 == 0 then 2 else if d3 == 1 then 1 else 0)
          let s3x := (11 * d2 + (15 - 3 * d3)) / 3
          let s_deg :=
            if d4 == 0 then 28 - 4 * d3 + (15 - 3 * d3)
            else 28 - (10 - p0) - 4 * d3 + (15 - 3 * d3)
          let Smax := min s3x s_deg
          let sum_r_M_lb := m_in * (R - 1) + m_out * R
          let rc_blk :=
            if d4 == 1 then 3 * (m + ex_hi) + p0
            else 3 * (m + ex_hi) + min 7 m
          let min_ex :=
            if d4 == 1 then
              let ex1 := fun r => if r >= 7 then 2 else if r >= 4 then 1 else 0
              let sv1 := fun r => if r == 4 || r == 7 then 1 else 0
              (m_out * ex1 R + m_in * ex1 (R - 1)) - min p0 (m_out * sv1 R + m_in * sv1 (R - 1))
            else
              let ex0 := fun r => if r >= 11 then 3 else if r >= 8 then 2 else if r >= 5 then 1 else 0
              m_out * ex0 R + m_in * ex0 (R - 1)
          (sum_r_M_lb + r_cstar_lb > Smax) || (sum_r_M_lb > rc_blk) || (min_ex > ex_hi)

private lemma checkPass2A_all_bool :
    ([7, 8] : List ℕ).all (fun k =>
      ([0, 1] : List ℕ).all (fun d4 =>
        (if d4 == 0 then [42] else [38, 40, 42]).all (fun c2 =>
          (List.range ((42 - c2) / 2 + 1)).all (fun p0 =>
            (List.range (if d4 == 0 then 3 else 2)).all (fun d3 =>
              let nd0_raw := k - 3 * d4 - 2 * d3
              let nd0 := nd0_raw - 1
              let nd0p := nd0 - 1
              let nd1_max := if d4 == 0 then min nd0_raw (k - 3) else nd0_raw
              (List.range nd0p).all (fun j =>
                let m := (k - d4 - d3 - nd0) + j + 1
                (List.range (min (m + 1) nd1_max)).all (fun m_in =>
                  checkPass2A k d4 d3 c2 p0 j m_in))))))) = true := by
  decide

private lemma checkPass2A_all
    {k d4 c2 p0 d3 j m_in : ℕ}
    (hk : k ∈ ([7, 8] : List ℕ)) (hd4 : d4 ∈ ([0, 1] : List ℕ))
    (hc2 : c2 ∈ if d4 == 0 then [42] else [38, 40, 42])
    (hp0 : p0 < (42 - c2) / 2 + 1)
    (hd3 : d3 < if d4 == 0 then 3 else 2)
    (hj : j < k - 3 * d4 - 2 * d3 - 1 - 1)
    (hmin : m_in < min ((k - d4 - d3 - (k - 3 * d4 - 2 * d3 - 1)) + j + 1 + 1)
      (if d4 == 0 then min (k - 3 * d4 - 2 * d3) (k - 3) else k - 3 * d4 - 2 * d3)) :
    checkPass2A k d4 d3 c2 p0 j m_in = true := by
  have h := checkPass2A_all_bool
  simp only [List.all_eq_true, List.mem_range] at h
  exact h k hk d4 hd4 c2 hc2 p0 hp0 d3 hd3 j hj m_in hmin

/-- Lower bound on `r_c(v)` for any color `c ∈ S(v)` when `c3` is surjective. -/
private lemma rc_lb_of_surj {k : ℕ} (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(mkL3 L) → Fin k)
    (hsurj : Function.Surjective c3)
    (v : Fin 13) (c : Fin k) (hvU : v ∉ mkU L c3 c) :
    3 - (mkD4 L v + mkD3 L v) ≤ (mkRv L v ∩ mkU L c3 c).card := by
  obtain ⟨b, hbc⟩ := hsurj c
  have hbL : b.1 ∈ L := (mem_filter.mp b.2).1
  have hb3 : 3 ≤ b.1.card := (mem_filter.mp b.2).2
  have hb_sub_U : b.1 ⊆ mkU L c3 c := fun w hw =>
    mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hbc⟩, hw⟩
  have hv_nb : v ∉ b.1 := fun h => hvU (hb_sub_U h)
  -- Every vertex w ∈ b.1 \ mkRv L v must lie in some block a ∈ mkL3 L with v ∈ a!
  -- Each such block a ≠ b.1 (since v ∈ a and v ∉ b.1), so |a ∩ b.1| ≤ 1.
  let Bv3 := (mkL3 L).filter fun a => v ∈ a
  have hBv3_card : Bv3.card = mkD4 L v + mkD3 L v := by
    have hsp : Bv3 = (L.filter fun a => a.card = 4 ∧ v ∈ a) ∪ (L.filter fun a => a.card = 3 ∧ v ∈ a) := by
      ext a; simp only [Bv3, mkL3, mem_filter, mem_union]; constructor
      · rintro ⟨⟨haL, ha3⟩, hva⟩; have := hb4 a haL
        by_cases h4 : a.card = 4
        · left; exact ⟨haL, h4, hva⟩
        · right; exact ⟨haL, by omega, hva⟩
      · rintro (⟨haL, h4, hva⟩ | ⟨haL, h3, hva⟩) <;> exact ⟨⟨haL, by omega⟩, hva⟩
    have hdj : Disjoint (L.filter fun a => a.card = 4 ∧ v ∈ a) (L.filter fun a => a.card = 3 ∧ v ∈ a) := by
      rw [Finset.disjoint_left]; intro a h4 h3; have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
    rw [hsp, card_union_of_disjoint hdj]; rfl
  have hmiss_sub : b.1 \ mkRv L v ⊆ Bv3.biUnion fun a => a ∩ b.1 := by
    intro w hw
    obtain ⟨hwb, hwR⟩ := mem_sdiff.mp hw
    have hwv : w ≠ v := fun h => hv_nb (h ▸ hwb)
    have hnot : ¬ (w ≠ v ∧ ∀ a ∈ mkL3 L, v ∈ a → w ∉ a) := fun h =>
      hwR ((pair_mem_L2_iff L hsize hlin hcov v w).mpr h)
    have hex : ∃ a ∈ mkL3 L, v ∈ a ∧ w ∈ a := by
      by_contra hnone; apply hnot; refine ⟨hwv, fun a ha hva hwa => hnone ⟨a, ha, hva, hwa⟩⟩
    obtain ⟨a, haL3, hva, hwa⟩ := hex
    exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨haL3, hva⟩, mem_inter.mpr ⟨hwa, hwb⟩⟩
  have hmiss_le : (b.1 \ mkRv L v).card ≤ Bv3.card := by
    calc (b.1 \ mkRv L v).card ≤ (Bv3.biUnion fun a => a ∩ b.1).card := card_le_card hmiss_sub
      _ ≤ ∑ a ∈ Bv3, (a ∩ b.1).card := card_biUnion_le
      _ ≤ ∑ _a ∈ Bv3, 1 := sum_le_sum fun a ha => by
            have haL3 := (mem_filter.mp ha).1
            have hva := (mem_filter.mp ha).2
            have hne : a ≠ b.1 := fun h => hv_nb (h ▸ hva)
            exact hlin a (mem_filter.mp haL3).1 b.1 hbL hne
      _ = Bv3.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hsp_b := card_sdiff_add_card_inter b.1 (mkRv L v)
  have hle_U : (b.1 ∩ mkRv L v).card ≤ (mkRv L v ∩ mkU L c3 c).card := by
    rw [Finset.inter_comm]
    exact card_le_card (Finset.inter_subset_inter_left hb_sub_U)
  omega

private lemma arith_pass2A_d4_0
    (k d3 j m m_in m_out R Smax r_cstar ex_avail sum_rc_M sum_ex_M min_ex_lb : ℕ)
    (hk : k = 7 ∨ k = 8) (hd3 : d3 < 3)
    (hj : j < k - 3 * 0 - 2 * d3 - 1 - 1)
    (hm_def : m = (k - 0 - d3 - (k - 3 * 0 - 2 * d3 - 1)) + j + 1)
    (hio : m_in + m_out = m) (hmin_lt : m_in < min (k - 3 * 0 - 2 * d3) (k - 3))
    (hR_def : R = 12 - 3 * 0 - 2 * d3 - 1 - j)
    (hS3x : 3 * Smax ≤ 11 * (12 - 3 * 0 - 2 * d3) + (15 - 3 * d3))
    (hSdeg : Smax ≤ 28 - 4 * d3 + (15 - 3 * d3))
    (hrcstar : (if d3 = 0 then 3 else if d3 = 1 then 2 else 0) ≤ r_cstar)
    (hex_av : ex_avail + ((7 + d3) - ((42 - 42) / 2 + k)) ≤ 12 - k)
    (hsum_rc_lo : m_in * (R - 1) + m_out * R ≤ sum_rc_M)
    (hsum_rc_S : sum_rc_M + r_cstar ≤ Smax)
    (hsum_rc_blk : sum_rc_M ≤ 3 * (m + sum_ex_M) + min 7 m)
    (hex_hi : sum_ex_M ≤ ex_avail)
    (hmin_ex_eq : min_ex_lb =
      m_out * (if 11 ≤ R then 3 else if 8 ≤ R then 2 else if 5 ≤ R then 1 else 0) +
      m_in * (if 11 ≤ R - 1 then 3 else if 8 ≤ R - 1 then 2 else if 5 ≤ R - 1 then 1 else 0))
    (hmin_ex_le : min_ex_lb ≤ sum_ex_M) :
    (d3 = 0 ∧ j = 0 ∧ ((k = 7 ∧ (m_in = 1 ∨ m_in = 2)) ∨ (k = 8 ∧ m_in = 2))) ∨
    (k = 8 ∧ d3 = 1 ∧ j = 1 ∧ m_in = 4) := by
  by_contra hnot
  have hk_mem : k ∈ ([7, 8] : List ℕ) := by rcases hk with rfl | rfl <;> simp
  have hchk := checkPass2A_all (k := k) (d4 := 0) (c2 := 42) (p0 := 0) (d3 := d3) (j := j) (m_in := m_in)
    hk_mem (by simp) (by simp) (by decide) (by simpa using hd3) hj
    (by simp only [beq_self_eq_true, ↓reduceIte]; rw [← hm_def]; omega)
  unfold checkPass2A at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    gt_iff_lt, ge_iff_le, true_and, and_true, ↓reduceIte,
    show ¬ (42 ≠ 42) by decide, show ¬ (0 = 1) by decide, show ¬ (42 = 38) by decide,
    show ¬ (42 < 38) by decide, show ¬ (42 < 42) by decide, show ¬ (0 < 2 * 0) by decide] at hchk
  have hs1 : ¬ (3 * 0 + 2 * d3 > 12) := by omega
  have hs4 : ¬ (k - 3 * 0 - 2 * d3 - 1 - 1 = 0 ∨ k - 3 * 0 - 2 * d3 - 1 - 1 ≤ j) := by omega
  have hs5 : ¬ (k - 0 - d3 - (k - 3 * 0 - 2 * d3 - 1) + j + 1 < m_in ∨
      min (k - 3 * 0 - 2 * d3) (k - 3) ≤ m_in) := by rw [← hm_def]; omega
  have hs6 : ¬ (12 - k < 7 + d3 - ((42 - 42) / 2 + k)) := by
    intro hlt; exact absurd (Nat.le_trans (Nat.le_add_left _ _) hex_av) (not_le_of_gt hlt)
  have hsA : ¬ ((d3 = 0 ∧ j = 0) ∧ (k = 7 ∧ (m_in = 1 ∨ m_in = 2) ∨ k = 8 ∧ m_in = 2)) := by
    rintro ⟨⟨h1, h2⟩, h3⟩; exact hnot (Or.inl ⟨h1, h2, h3⟩)
  have hsB : ¬ (((k = 8 ∧ d3 = 1) ∧ j = 1) ∧ m_in = 4) := by
    rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact hnot (Or.inr ⟨h1, h2, h3, h4⟩)
  have hsC : ¬ ((((k = 7 ∧ False) ∧ d3 = 0) ∧ False) ∧ 0 = 2 ∧ j = 1 ∧ m_in = 3) := by
    intro h; exact h.1.1.1.2
  simp only [hs1, hs4, hs5, hs6, hsA, hsB, false_and, and_false, or_false, ↓reduceIte,
    Bool.or_eq_true, decide_eq_true_eq] at hchk
  rw [← hm_def, ← hR_def, show m - m_in = m_out by omega] at hchk
  have hS_le : Smax ≤ min ((11 * (12 - 3 * 0 - 2 * d3) + (15 - 3 * d3)) / 3)
      (28 - 4 * d3 + (15 - 3 * d3)) :=
    le_min ((Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using hS3x)) hSdeg
  have hex_le : ex_avail ≤ 12 - k - (7 + d3 - ((42 - 42) / 2 + k)) := Nat.le_sub_of_add_le hex_av
  rcases hchk with (hgtS | hgtBlk) | hgtEx
  · exact absurd ((Nat.add_le_add hsum_rc_lo hrcstar).trans (hsum_rc_S.trans hS_le)) (not_le_of_gt hgtS)
  · exact absurd (hsum_rc_lo.trans (hsum_rc_blk.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.add_le_add_left (hex_hi.trans hex_le) m)) _)))
      (not_le_of_gt hgtBlk)
  · rw [← hmin_ex_eq] at hgtEx
    exact absurd (hmin_ex_le.trans (hex_hi.trans hex_le)) (not_le_of_gt hgtEx)

private lemma arith_pass2A_d4_1
    (k d3 c2 p0 j m m_in m_out R Smax r_cstar ex_avail sum_rc_M sum_ex_M min_ex_lb : ℕ)
    (hk : k = 7 ∨ k = 8) (hd3 : d3 < 2) (hc2 : c2 ∈ ([38, 40, 42] : List ℕ))
    (hp0 : 2 * p0 ≤ 42 - c2)
    (hj : j < k - 3 * 1 - 2 * d3 - 1 - 1)
    (hm_def : m = (k - 1 - d3 - (k - 3 * 1 - 2 * d3 - 1)) + j + 1)
    (hio : m_in + m_out = m) (hmin_lt : m_in < k - 3 * 1 - 2 * d3)
    (hR_def : R = 12 - 3 * 1 - 2 * d3 - 1 - j)
    (hS3x : 3 * Smax ≤ 11 * (12 - 3 * 1 - 2 * d3) + (15 - 3 * d3))
    (hSdeg : Smax ≤ 28 - (10 - p0) - 4 * d3 + (15 - 3 * d3))
    (hrcstar : (if d3 = 0 then 2 else if d3 = 1 then 1 else 0) ≤ r_cstar)
    (hex_av : ex_avail + ((7 + d3) - ((42 - c2) / 2 + k)) ≤ 12 - k)
    (hsum_rc_lo : m_in * (R - 1) + m_out * R ≤ sum_rc_M)
    (hsum_rc_S : sum_rc_M + r_cstar ≤ Smax)
    (hsum_rc_blk : sum_rc_M ≤ 3 * (m + sum_ex_M) + p0)
    (hex_hi : sum_ex_M ≤ ex_avail)
    (hmin_ex_eq : min_ex_lb =
      (m_out * (if 7 ≤ R then 2 else if 4 ≤ R then 1 else 0) +
       m_in * (if 7 ≤ R - 1 then 2 else if 4 ≤ R - 1 then 1 else 0)) -
      min p0 (m_out * (if R = 4 ∨ R = 7 then 1 else 0) +
              m_in * (if R - 1 = 4 ∨ R - 1 = 7 then 1 else 0)))
    (hmin_ex_le : min_ex_lb ≤ sum_ex_M) :
    k = 7 ∧ d3 = 0 ∧ c2 = 38 ∧ p0 = 2 ∧ j = 1 ∧ m_in = 3 := by
  by_contra hnot
  have hk_mem : k ∈ ([7, 8] : List ℕ) := by rcases hk with rfl | rfl <;> simp
  have hc2_bnd : 38 ≤ c2 ∧ c2 ≤ 42 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
    rcases hc2 with rfl | rfl | rfl <;> omega
  have hchk := checkPass2A_all (k := k) (d4 := 1) (c2 := c2) (p0 := p0) (d3 := d3) (j := j) (m_in := m_in)
    hk_mem (by simp) (by simpa using hc2) (by omega) (by simpa using hd3) hj
    (by change m_in < min (k - 1 - d3 - (k - 3 * 1 - 2 * d3 - 1) + j + 1 + 1) (k - 3 * 1 - 2 * d3); rw [← hm_def]; omega)
  unfold checkPass2A at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    gt_iff_lt, ge_iff_le, and_true, show ¬ (1 = 0) by decide, false_and, and_false,
    ↓reduceIte] at hchk
  have hs1 : ¬ (3 * 1 + 2 * d3 > 12) := by omega
  have hs2 : ¬ ((42 < c2 ∨ 42 - c2 < 2 * p0) ∨ c2 < 38) := by omega
  have hs4 : ¬ (k - 3 * 1 - 2 * d3 - 1 - 1 = 0 ∨ k - 3 * 1 - 2 * d3 - 1 - 1 ≤ j) := by omega
  have hs5 : ¬ (k - 1 - d3 - (k - 3 * 1 - 2 * d3 - 1) + j + 1 < m_in ∨
      k - 3 * 1 - 2 * d3 ≤ m_in) := by rw [← hm_def]; omega
  have hs6 : ¬ (12 - k < 7 + d3 - ((42 - c2) / 2 + k)) := by
    intro hlt; exact absurd (Nat.le_trans (Nat.le_add_left _ _) hex_av) (not_le_of_gt hlt)
  have hsC : ¬ (((((k = 7 ∧ d3 = 0) ∧ c2 = 38) ∧ p0 = 2) ∧ j = 1) ∧ m_in = 3) := by
    rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩; exact hnot ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [hs1, hs2, hs4, hs5, hs6, hsC, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hchk
  rw [← hm_def, ← hR_def, show m - m_in = m_out by omega] at hchk
  have hS_le : Smax ≤ min ((11 * (12 - 3 * 1 - 2 * d3) + (15 - 3 * d3)) / 3)
      (28 - (10 - p0) - 4 * d3 + (15 - 3 * d3)) :=
    le_min ((Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using hS3x)) hSdeg
  have hex_le : ex_avail ≤ 12 - k - (7 + d3 - ((42 - c2) / 2 + k)) := Nat.le_sub_of_add_le hex_av
  rcases hchk with (hgtS | hgtBlk) | hgtEx
  · exact absurd ((Nat.add_le_add hsum_rc_lo hrcstar).trans (hsum_rc_S.trans hS_le)) (not_le_of_gt hgtS)
  · exact absurd (hsum_rc_lo.trans (hsum_rc_blk.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.add_le_add_left (hex_hi.trans hex_le) m)) _)))
      (not_le_of_gt hgtBlk)
  · rw [← hmin_ex_eq] at hgtEx
    exact absurd (hmin_ex_le.trans (hex_hi.trans hex_le)) (not_le_of_gt hgtEx)

set_option maxHeartbeats 800000 in
/-- `|P| = 2 Pass 2 Case A` (`{v0, v1} ∈ L_2`, `c_star ∈ S1 ∩ S(v0)`): proves `exists_top_nd_order` condition
    for `S_rem = S(v0).erase c_star` with `f c = avail(v0, c) - (if c ∈ S1 then 1 else 0)` and `base = 2`. -/
private lemma no_bad_subset_P2_pass2A {k : ℕ} (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
    (hno34 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hk : k = 7 ∨ k = 8)
    (c3 : ↑(mkL3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsurj : Function.Surjective c3)
    (v0 v1 : Fin 13) (hv01 : v0 ≠ v1)
    (hP_eq_pair : (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1) = {v0, v1})
    (hmax : k - 3 * mkD4 L v1 - 2 * mkD3 L v1 ≤ k - 3 * mkD4 L v0 - 2 * mkD3 L v0)
    (hv1R0 : v1 ∈ mkRv L v0)
    (S1 : Finset (Fin k))
    (hS1_sub : S1 ⊆ Finset.univ.filter fun c : Fin k => v1 ∉ mkU L c3 c)
    (hS1_card : S1.card = k - 3 * mkD4 L v1 - 2 * mkD3 L v1)
    (hS1_top : ∀ x ∈ (Finset.univ.filter fun c : Fin k => v1 ∉ mkU L c3 c) \ S1,
      ∀ y ∈ S1, (mkRv L v1 \ mkU L c3 x).card ≤ (mkRv L v1 \ mkU L c3 y).card)
    (c_star : Fin k) (hcstar_S1 : c_star ∈ S1)
    (hcstar_S0 : v0 ∉ mkU L c3 c_star) :
    let S0 := Finset.univ.filter fun c : Fin k => v0 ∉ mkU L c3 c
    let S_rem := S0.erase c_star
    let nd0 := k - 3 * mkD4 L v0 - 2 * mkD3 L v0 - 1
    let nd0p := nd0 - 1
    nd0p ≤ S_rem.card ∧
    ∀ j : ℕ, j < nd0p →
      ¬ ((S_rem.card - nd0p) + j + 1 ≤
        (S_rem.filter fun c =>
          (mkRv L v0 \ mkU L c3 c).card - (if c ∈ S1 then 1 else 0) < 2 + j).card) := by
  intro S0 S_rem nd0 nd0p
  have hv0P : mkD4 L v0 ≤ 1 := by
    have : v0 ∈ Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1 := hP_eq_pair ▸ mem_insert_self v0 {v1}
    exact (mem_filter.mp this).2
  have hv1P : mkD4 L v1 ≤ 1 := by
    have : v1 ∈ Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1 :=
      hP_eq_pair ▸ mem_insert_of_mem (mem_singleton_self v1)
    exact (mem_filter.mp this).2
  have hP_card2 : (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card = 2 := by
    rw [hP_eq_pair, card_pair hv01]
  have h12v0 := deg_eq_12_gen L hsize hlin hcov hb4 v0
  change mkD2 L v0 + 3 * mkD4 L v0 + 2 * mkD3 L v0 = 12 at h12v0
  have h12v1 := deg_eq_12_gen L hsize hlin hcov hb4 v1
  change mkD2 L v1 + 3 * mkD4 L v1 + 2 * mkD3 L v1 = 12 at h12v1
  have hS0_card := S_card_eq L hb4 c3 hc3 v0
  change S0.card + (mkD4 L v0 + mkD3 L v0) = k at hS0_card
  let S1full := Finset.univ.filter fun c : Fin k => v1 ∉ mkU L c3 c
  have hS1full_card := S_card_eq L hb4 c3 hc3 v1
  change S1full.card + (mkD4 L v1 + mkD3 L v1) = k at hS1full_card
  have hcstar_mem : c_star ∈ S0 := mem_filter.mpr ⟨mem_univ _, hcstar_S0⟩
  have hSrem_card : S_rem.card = S0.card - 1 := card_erase_of_mem hcstar_mem
  have hnd0p_le : nd0p ≤ S_rem.card := by omega
  refine ⟨hnd0p_le, fun j hj hge => ?_⟩
  -- Basic structural parameters
  have hcf := c2_formula_n4_7 L hsize hlin hcov hb4 hn4
  dsimp only at hcf
  let c2 := ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card
  let w0 := (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 0).card
  let w1 := (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 1).card
  have hP_w01 : w0 + w1 = 2 := by
    have hsp : (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1) =
        (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 0) ∪
        (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 1) := by
      ext w; simp only [mem_filter, mem_union, mem_univ, true_and]; omega
    have hdj : Disjoint (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 0)
        (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 1) := by
      rw [Finset.disjoint_left]; intro w h0 h1
      have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
    rw [hsp, card_union_of_disjoint hdj] at hP_card2; exact hP_card2
  have hc2_mem : c2 ∈ ([38, 40, 42] : List ℕ) := by
    have : c2 = 38 ∨ c2 = 40 ∨ c2 = 42 := by omega
    rcases this with h | h | h <;> simp [h]
  have hd3v0_mem : mkD3 L v0 ∈ ([0, 1, 2] : List ℕ) := by
    have : mkD3 L v0 = 0 ∨ mkD3 L v0 = 1 ∨ mkD3 L v0 = 2 := by omega
    rcases this with h | h | h <;> simp [h]
  -- Extract M ⊆ S_rem of exact card m = (S_rem.card - nd0p) + j + 1
  obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq hge
  have hM_Srem : M ⊆ S_rem := hMsub.trans (filter_subset _ _)
  have hM_S0 : M ⊆ S0 := hM_Srem.trans (erase_subset _ _)
  have hcstar_notM : c_star ∉ M := fun h => (mem_erase.mp (hM_Srem h)).1 rfl
  let m := (S_rem.card - nd0p) + j + 1
  let M_in := M ∩ S1
  let M_out := M \ S1
  have hdj_io : Disjoint M_in M_out := by
    rw [Finset.disjoint_left]; intro c h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hunion_io : M_in ∪ M_out = M := by rw [Finset.union_comm, Finset.sdiff_union_inter]
  have hcard_io : M_in.card + M_out.card = m := by
    have := card_union_of_disjoint hdj_io; rw [hunion_io, hMcard] at this; omega
  have hmin_lt_nd1 : M_in.card < S1.card := by
    have hsub : insert c_star M_in ⊆ S1 := insert_subset hcstar_S1 inter_subset_right
    have hnot : c_star ∉ M_in := fun h => hcstar_notM (mem_inter.mp h).1
    have hle := card_le_card hsub; rw [card_insert_of_notMem hnot] at hle; omega
  let R := mkD2 L v0 - 1 - j
  have hR_out : ∀ c ∈ M_out, R ≤ (mkRv L v0 ∩ mkU L c3 c).card := fun c hc => by
    have hcM := (mem_sdiff.mp hc).1
    have hcS1 := (mem_sdiff.mp hc).2
    have hlt := (mem_filter.mp (hMsub hcM)).2
    rw [if_neg hcS1] at hlt
    have hsp := card_sdiff_add_card_inter (mkRv L v0) (mkU L c3 c)
    rw [mkRv_card L v0] at hsp; omega
  have hR_in : ∀ c ∈ M_in, R - 1 ≤ (mkRv L v0 ∩ mkU L c3 c).card := fun c hc => by
    have hcM := (mem_inter.mp hc).1
    have hcS1 := (mem_inter.mp hc).2
    have hlt := (mem_filter.mp (hMsub hcM)).2
    rw [if_pos hcS1] at hlt
    have hsp := card_sdiff_add_card_inter (mkRv L v0) (mkU L c3 c)
    rw [mkRv_card L v0] at hsp; omega
  let ex := fun c : Fin k => (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).card - 1
  have hpos_c : ∀ c : Fin k, 1 ≤ (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).card := fun c => by
    obtain ⟨b, hb⟩ := hsurj c; exact Finset.card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩⟩
  have hbud := extra_budget_S L hb4 hL3_12 hn4 c3 hc3 hsurj v0
  dsimp only at hbud
  have hSd4 := sum_Rv_d4_le L hsize hlin hcov hn4 v0
  have hcov3 := sum_cov3_d4_ge L hsize hlin hcov hb4 hn4 v0 hv0P (by omega)
  dsimp only at hSd4 hcov3
  -- Since v1 ∈ mkRv L v0 and mkRv L v0 is disjoint from cov3(v0), EVERY w ∈ cov3(v0) has d4 w ≥ 2!
  have hall_cov3_ge2 : ∀ w ∈ ((L.filter fun b => b.card = 3 ∧ v0 ∈ b).biUnion id).erase v0, 2 ≤ mkD4 L w := fun w hw => by
    by_contra hlt
    have hwP : w ∈ ({v0, v1} : Finset (Fin 13)) := hP_eq_pair ▸ mem_filter.mpr ⟨mem_univ w, by omega⟩
    rcases mem_insert.mp hwP with rfl | hw1
    · exact notMem_erase w _ hw
    · rw [mem_singleton.mp hw1] at hw
      exact Finset.disjoint_left.mp hSd4.2.1 hv1R0 hw
  have hcov3_4d3 : 4 * mkD3 L v0 ≤ ∑ w ∈ ((L.filter fun b => b.card = 3 ∧ v0 ∈ b).biUnion id).erase v0, mkD4 L w :=
    hcov3.1 hall_cov3_ge2
  let Smax := ∑ w ∈ mkRv L v0, (mkD4 L w + mkD3 L w)
  have hS3x := sum_Rv_3x_le L hsize hlin hcov hb4 hL3_12 hn4 v0
  have hSd3 := sum_Rv_d3_le L hsize hlin hcov hb4 hL3_12 hn4 v0
  have hSmax_eq : Smax = ∑ w ∈ mkRv L v0, mkD4 L w + ∑ w ∈ mkRv L v0, mkD3 L w := sum_add_distrib
  let sum_rc_M := ∑ c ∈ M, (mkRv L v0 ∩ mkU L c3 c).card
  let sum_ex_M := ∑ c ∈ M, ex c
  have hsum_rc_M_lb : M_in.card * (R - 1) + M_out.card * R ≤ sum_rc_M := by
    have hsp : sum_rc_M = ∑ c ∈ M_in, (mkRv L v0 ∩ mkU L c3 c).card + ∑ c ∈ M_out, (mkRv L v0 ∩ mkU L c3 c).card := by
      dsimp only [sum_rc_M]; rw [← sum_union hdj_io, hunion_io]
    have h1 := sum_le_sum hR_in; rw [sum_const, smul_eq_mul] at h1
    have h2 := sum_le_sum hR_out; rw [sum_const, smul_eq_mul] at h2
    omega
  have hsum_rc_plus_cstar : sum_rc_M + (mkRv L v0 ∩ mkU L c3 c_star).card ≤ Smax := by
    have h1 : ∑ c ∈ insert c_star M, (mkRv L v0 ∩ mkU L c3 c).card ≤ ∑ c : Fin k, (mkRv L v0 ∩ mkU L c3 c).card :=
      sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [sum_insert hcstar_notM, sum_Rv_inter_U_eq L hb4 c3 hc3 v0] at h1
    change (mkRv L v0 ∩ mkU L c3 c_star).card + sum_rc_M ≤ Smax at h1; omega
  have hrcstar_lb := rc_lb_of_surj L hsize hlin hcov hb4 c3 hsurj v0 c_star hcstar_S0
  have hex_hi : sum_ex_M ≤ ∑ c ∈ S0, ex c :=
    sum_le_sum_of_subset_of_nonneg hM_S0 fun _ _ _ => Nat.zero_le _
  have hex_S0_le : ∑ c ∈ S0, ex c ≤ (12 - k) - ((7 + mkD3 L v0) - ((42 - c2) / 2 + k)) :=
    Nat.le_sub_of_add_le hbud.2
  -- Split d4 v0 = 0 vs d4 v0 = 1
  by_cases hd4v0 : mkD4 L v0 = 0
  · -- d4 v0 = 0 ⇒ w0 = 1, w1 = 1, c2 = 42, d4 v1 = 1!
    have hw0_pos : 1 ≤ w0 := Finset.card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_univ v0, hd4v0⟩⟩
    have hc42 : c2 = 42 := by omega
    have hd4v1 : mkD4 L v1 = 1 := by
      by_contra hne
      have hv1_0 : mkD4 L v1 = 0 := by omega
      have h2 : 2 ≤ w0 := by
        have hsub : ({v0, v1} : Finset (Fin 13)) ⊆ Finset.univ.filter fun w => mkD4 L w = 0 := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz
          · exact mem_filter.mpr ⟨mem_univ _, hd4v0⟩
          · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, hv1_0⟩
        have := card_le_card hsub; rwa [card_pair hv01] at this
      omega
    obtain ⟨Bv1, hBv1, hv1Bv1, _, hp0_v1, _⟩ := unique_B4_identities L hlin hn4 v1 hd4v1
    have hp0_v1_zero : ((mkL4 L).filter fun b => Disjoint b Bv1).card = 0 := by
      change 2 * _ ≤ 42 - c2 at hp0_v1; omega
    -- All colors have a4 ≤ 1 since c2 = 42!
    have ha4_le1 : ∀ c : Fin k, ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).filter fun b => b.1.card = 4).card ≤ 1 := fun c => by
      have hdup := dup4_colors_le_disjp L hn4 c3 hc3
      change 2 * _ ≤ 42 - c2 at hdup
      by_contra hgt1
      have hpos : 1 ≤ (Finset.univ.filter fun c' : Fin k =>
          2 ≤ (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4 ∧ c3 b = c').card).card := by
        refine Finset.card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, ?_⟩⟩
        have heq : (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4 ∧ c3 b = c) =
            ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).filter fun b => b.1.card = 4) := by
          ext b; simp [and_comm]
        rw [heq]; omega
      omega
    have hrc_each : ∀ c : Fin k, (mkRv L v0 ∩ mkU L c3 c).card ≤ 3 * (1 + ex c) + 1 := fun c => by
      have h := rc_le_of_d4_eq_0 L hb4 hno34 c3 hc3 v0 c
      have h1 := ha4_le1 c; have hp := hpos_c c
      dsimp only [ex] at *; omega
    have hsum_rc_blk : sum_rc_M ≤ 3 * (m + sum_ex_M) + min 7 m := by
      let a4 := fun c : Fin k => ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = c).filter fun b => b.1.card = 4).card
      have ha4_sum_le7 : ∑ c ∈ M, a4 c ≤ 7 := by
        have htot : ∑ c : Fin k, a4 c = 7 := by
          have h1 : ∑ c : Fin k, a4 c = (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4).card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := c3)
              (s := Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4)
              (t := (Finset.univ : Finset (Fin k))) (fun b _ => mem_univ _)]
            refine sum_congr rfl fun c _ => ?_; dsimp only [a4]; congr 1; ext b; simp [and_comm]
          have h2 : (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4).card = (mkL4 L).card :=
            Finset.card_bij (fun b _ => b.1)
              (fun b hb => mem_filter.mpr ⟨(mem_filter.mp b.2).1, (mem_filter.mp hb).2⟩)
              (fun a _ b _ h => Subtype.ext h)
              (fun b hb => ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩⟩,
                mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)
          rw [h1, h2, hn4]
        exact (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (le_of_eq htot)
      have ha4_sum_lem : ∑ c ∈ M, a4 c ≤ m := by
        have := sum_le_sum fun c (_ : c ∈ M) => ha4_le1 c
        rwa [sum_const, smul_eq_mul, mul_one, hMcard] at this
      have h1 : sum_rc_M ≤ ∑ c ∈ M, (3 * (1 + ex c) + a4 c) := sum_le_sum fun c _ => by
        have h := rc_le_of_d4_eq_0 L hb4 hno34 c3 hc3 v0 c
        have hp := hpos_c c; dsimp only [ex, a4] at *; omega
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hMcard] at h1
      have hmin7 : ∑ c ∈ M, a4 c ≤ min 7 m := le_min ha4_sum_le7 ha4_sum_lem
      omega
    -- Call arith_pass2A_d4_0 to reduce directly to Tight Case A or Tight Case B!
    let ex0 := fun r : ℕ => if 11 ≤ r then 3 else if 8 ≤ r then 2 else if 5 ≤ r then 1 else 0
    have hex0_le : ∀ c : Fin k, ∀ r : ℕ, r ≤ (mkRv L v0 ∩ mkU L c3 c).card → ex0 r ≤ ex c := fun c r hr => by
      have hrc := hrc_each c; dsimp only [ex0]; split_ifs <;> omega
    have hmin_ex_le : M_out.card * ex0 R + M_in.card * ex0 (R - 1) ≤ sum_ex_M := by
      have h1 : M_out.card * ex0 R ≤ ∑ c ∈ M_out, ex c := by
        have := sum_le_sum fun c hc => hex0_le c R (hR_out c hc); rwa [sum_const, smul_eq_mul] at this
      have h2 : M_in.card * ex0 (R - 1) ≤ ∑ c ∈ M_in, ex c := by
        have := sum_le_sum fun c hc => hex0_le c (R - 1) (hR_in c hc); rwa [sum_const, smul_eq_mul] at this
      have hsp : sum_ex_M = ∑ c ∈ M_in, ex c + ∑ c ∈ M_out, ex c := by
        dsimp only [sum_ex_M]; rw [← sum_union hdj_io, hunion_io]
      omega
    have hpre0 :
        mkD3 L v0 < 3 ∧
        j < k - 3 * 0 - 2 * mkD3 L v0 - 1 - 1 ∧
        m = (k - 0 - mkD3 L v0 - (k - 3 * 0 - 2 * mkD3 L v0 - 1)) + j + 1 ∧
        M_in.card < min (k - 3 * 0 - 2 * mkD3 L v0) (k - 3) ∧
        R = 12 - 3 * 0 - 2 * mkD3 L v0 - 1 - j ∧
        3 * Smax ≤ 11 * (12 - 3 * 0 - 2 * mkD3 L v0) + (15 - 3 * mkD3 L v0) ∧
        Smax ≤ 28 - 4 * mkD3 L v0 + (15 - 3 * mkD3 L v0) ∧
        (if mkD3 L v0 = 0 then 3 else if mkD3 L v0 = 1 then 2 else 0) ≤ (mkRv L v0 ∩ mkU L c3 c_star).card := by
      have hSd4_0 := hSd4.2.2.1 hd4v0
      have hm_eq0 : m = (S0.card - 1 - nd0p) + j + 1 := by dsimp only [m]; rw [hSrem_card]
      have hR_eq0 : R = mkD2 L v0 - 1 - j := rfl
      have hnd0p_eq0 : nd0p = k - 3 * mkD4 L v0 - 2 * mkD3 L v0 - 1 - 1 := rfl
      clear hbud hSd4 hcov3 hsum_rc_M_lb hsum_rc_plus_cstar hex_hi hex_S0_le hS1_top hR_in hR_out
        hsum_rc_blk hmin_ex_le hex0_le ha4_le1 hrc_each hMsub hM_Srem hM_S0 hcstar_notM hdj_io hunion_io
        hpos_c hall_cov3_ge2 hP_w01 hcf hp0_v1 hp0_v1_zero hS1_sub
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by split_ifs <;> omega⟩
    have htight := arith_pass2A_d4_0 k (mkD3 L v0) j m M_in.card M_out.card R Smax
      (mkRv L v0 ∩ mkU L c3 c_star).card (∑ c ∈ S0, ex c) sum_rc_M sum_ex_M
      (M_out.card * ex0 R + M_in.card * ex0 (R - 1)) hk hpre0.1 hpre0.2.1
      hpre0.2.2.1 hcard_io hpre0.2.2.2.1 hpre0.2.2.2.2.1
      hpre0.2.2.2.2.2.1 hpre0.2.2.2.2.2.2.1 hpre0.2.2.2.2.2.2.2
      (by have := hbud.2; rw [show ((mkL4 L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 42 from hc42] at this; exact this)
      hsum_rc_M_lb hsum_rc_plus_cstar hsum_rc_blk hex_hi rfl hmin_ex_le
    rcases htight with ⟨hd30, hj0, hkm⟩ | ⟨rfl, hd31, hj1, hmin4⟩
    · -- Tight Case A: d4 v0 = 0, d3 v0 = 0, c2 = 42, j = 0, m = 2, (k=7 ∧ m_in∈{1,2}) ∨ (k=8 ∧ m_in=2)
      clear hpre0 hmin_ex_le hex0_le hsum_rc_blk hsum_rc_M_lb hsum_rc_plus_cstar hSd4 hcov3 hcf hex_hi hex_S0_le hrcstar_lb hMsub
      have hm2 : m = 2 := by dsimp only [m]; omega
      have hR11 : R = 11 := by dsimp only [R]; omega
      -- Every y ∈ M_in has r_y(v0) ≥ 10 ⇒ (mkU y).card ≥ 10 ⇒ ex y ≥ 2 ∧ avail(v1, y) ≤ 2!
      have hMin_ex : ∀ y ∈ M_in, 2 ≤ ex y ∧ (mkRv L v1 \ mkU L c3 y).card ≤ 2 := fun y hy => by
        have h10 : 10 ≤ (mkRv L v0 ∩ mkU L c3 y).card := by have := hR_in y hy; omega
        have hrc := hrc_each y
        have hU10 : 10 ≤ (mkU L c3 y).card := h10.trans (card_le_card inter_subset_right)
        -- For v1: mkU y ⊆ univ \ {v1}, and univ \ mkRv L v1 has card 13 - d2 v1 = 4 + 2*d3 v1 (including v1!)
        -- So (mkU y \ mkRv L v1).card ≤ (univ.erase v1 \ mkRv L v1).card = 3 + 2*d3 v1!
        have hv1_notU : v1 ∉ mkU L c3 y := (mem_filter.mp (hS1_sub (mem_inter.mp hy).2)).2
        have hsp_U := card_sdiff_add_card_inter (mkU L c3 y) (mkRv L v1)
        have hsub_miss : mkU L c3 y \ mkRv L v1 ⊆ (Finset.univ.erase v1) \ mkRv L v1 :=
          sdiff_subset_sdiff (fun z hz => mem_erase.mpr ⟨fun h => hv1_notU (h ▸ hz), mem_univ z⟩) subset_rfl
        have hRv_sub : mkRv L v1 ⊆ Finset.univ.erase v1 := fun z hz =>
          mem_erase.mpr ⟨((pair_mem_L2_iff L hsize hlin hcov v1 z).mp hz).1, mem_univ z⟩
        have hmiss_card : ((Finset.univ.erase v1) \ mkRv L v1).card = 12 - mkD2 L v1 := by
          have h1 := card_sdiff_add_card_inter (Finset.univ.erase v1) (mkRv L v1)
          rw [Finset.inter_eq_right.mpr hRv_sub, card_erase_of_mem (mem_univ v1), card_univ,
              Fintype.card_fin, mkRv_card L v1] at h1
          omega
        have hle_miss := (card_le_card hsub_miss).trans (le_of_eq hmiss_card)
        have hsp_Rv := card_sdiff_add_card_inter (mkRv L v1) (mkU L c3 y)
        rw [mkRv_card L v1, Finset.inter_comm] at hsp_Rv
        omega
      have hMout_ex : ∀ y ∈ M_out, 3 ≤ ex y := fun y hy => by
        have h11 : 11 ≤ (mkRv L v0 ∩ mkU L c3 y).card := by have := hR_out y hy; omega
        have hrc := hrc_each y; omega
      have hsum_ex_M : (if M_in.card = 1 then 5 else 4) ≤ sum_ex_M := by
        have hsp : sum_ex_M = ∑ y ∈ M_in, ex y + ∑ y ∈ M_out, ex y := by
          dsimp only [sum_ex_M]; rw [← sum_union hdj_io, hunion_io]
        have h1 := sum_le_sum fun y hy => (hMin_ex y hy).1; rw [sum_const, smul_eq_mul] at h1
        have h2 := sum_le_sum hMout_ex; rw [sum_const, smul_eq_mul] at h2
        split_ifs <;> omega
      -- Every color x ∈ S1full with ex x = 0 has avail(v1, x) ≥ d2 v1 - 3 ≥ 4 > 2!
      have hd3v1_le1 : mkD3 L v1 ≤ 1 := by rcases hkm with ⟨rfl, h1 | h2⟩ | ⟨rfl, h2⟩ <;> omega
      have hsolo_in_S1 : ∀ x ∈ S1full, ex x = 0 → x ∈ S1 := fun x hx hex0 => by
        by_contra hx_not
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < M_in.card by rcases hkm with ⟨_, h | h⟩ | ⟨_, h⟩ <;> omega)
        have hle_top := hS1_top x (mem_sdiff.mpr ⟨hx, hx_not⟩) y (mem_inter.mp hy).2
        have hy_av : (mkRv L v1 \ mkU L c3 y).card ≤ 2 := (hMin_ex y hy).2
        have hx_rc := rc_le_of_d4_eq_1 L hsize hlin hcov hb4 hno34 c3 hc3 v1 Bv1 hBv1 hv1Bv1 x
        have hx_dc0 : ¬ ∃ b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = x), b.1.card = 4 ∧ Disjoint b.1 Bv1 := by
          rintro ⟨b, _, hb4', hdj⟩
          have : 1 ≤ ((mkL4 L).filter fun a => Disjoint a Bv1).card :=
            Finset.card_pos.mpr ⟨b.1, mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp b.2).1, hb4'⟩, hdj⟩⟩
          omega
        dsimp only at hx_rc
        rw [if_neg hx_dc0] at hx_rc
        have hx_blk1 : (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = x).card = 1 := by
          have := hpos_c x; dsimp only [ex] at hex0; omega
        rw [hx_blk1] at hx_rc
        have hsp_x := card_sdiff_add_card_inter (mkRv L v1) (mkU L c3 x)
        rw [mkRv_card L v1] at hsp_x
        omega
      -- Count solo colors in S1full \ M:
      let nonSolo := (S1full \ M).filter fun x => 1 ≤ ex x
      have hns_le : nonSolo.card ≤ (12 - k) - sum_ex_M := by
        have hdj_Mns : Disjoint M nonSolo := by
          rw [Finset.disjoint_left]; intro c hcM hcns; exact (mem_sdiff.mp (mem_filter.mp hcns).1).2 hcM
        have h1 : nonSolo.card ≤ ∑ c ∈ nonSolo, ex c := by
          have := sum_le_sum (s := nonSolo) fun c hc => (mem_filter.mp hc).2
          rwa [sum_const, smul_eq_mul, mul_one] at this
        have h2 : ∑ c ∈ M ∪ nonSolo, ex c ≤ ∑ c : Fin k, ex c := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have htot_ex : ∑ c : Fin k, ex c + k = (mkL3 L).card := hbud.1
        rw [sum_union hdj_Mns] at h2
        change sum_ex_M + ∑ c ∈ nonSolo, ex c ≤ ∑ c : Fin k, ex c at h2
        omega
      let soloOut := (S1full \ M).filter fun x => ex x = 0
      have hsolo_sub : soloOut ⊆ S1 := fun x hx => hsolo_in_S1 x (mem_sdiff.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2
      have hdj_Min_solo : Disjoint M_in soloOut := by
        rw [Finset.disjoint_left]; intro c h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp h1).1
      have hS1_ge : M_in.card + soloOut.card ≤ S1.card := by
        have hsub : M_in ∪ soloOut ⊆ S1 := union_subset inter_subset_right hsolo_sub
        have := card_le_card hsub; rwa [card_union_of_disjoint hdj_Min_solo] at this
      have hsp_out : soloOut.card + nonSolo.card = (S1full \ M).card := by
        have := Finset.card_filter_add_card_filter_not (s := S1full \ M) (p := fun x => ex x = 0)
        have heq : (S1full \ M).filter (fun x => ¬ ex x = 0) = nonSolo := by
          ext x; simp only [nonSolo, mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
        rw [heq] at this; exact this
      have hM2 : M.card = 2 := by rw [hMcard]; exact hm2
      have hSm_ge : S1full.card - M.card ≤ (S1full \ M).card := by
        have := card_sdiff_add_card_inter S1full M
        have : (S1full ∩ M).card ≤ M.card := card_le_card inter_subset_right
        omega
      rcases hkm with ⟨rfl, h1 | h2⟩ | ⟨rfl, h2⟩
      · rw [if_pos h1] at hsum_ex_M; omega
      · rw [if_neg (by omega)] at hsum_ex_M; omega
      · rw [if_neg (by omega)] at hsum_ex_M; omega
    · -- Tight Case B: k = 8, d4 v0 = 0, d3 v0 = 1, c2 = 42, j = 1, m = 4, m_in = 4
      clear hpre0 hmin_ex_le hex0_le hsum_rc_blk hsum_rc_M_lb hsum_rc_plus_cstar hSd4 hcov3 hcf hex_hi hex_S0_le hrcstar_lb hMsub
      have hm4 : m = 4 := by dsimp only [m]; omega
      have hM4 : M.card = 4 := by rw [hMcard]; exact hm4
      have hd3v1_0 : mkD3 L v1 = 0 := by omega
      have hR8 : R = 8 := by dsimp only [R]; omega
      have hM_eq_Min : M_in = M := eq_of_subset_of_card_le inter_subset_left (by omega)
      -- Every y ∈ M has r_y(v0) ≥ 7 ⇒ ex y ≥ 1! Since ∑ ex ≤ 4 and |M| = 4, ex y = 1 on M and ex x = 0 outside M!
      have hM_ex_ge1 : ∀ y ∈ M, 1 ≤ ex y := fun y hy => by
        have h7 : 7 ≤ (mkRv L v0 ∩ mkU L c3 y).card := by
          have := hR_in y (hM_eq_Min.symm ▸ hy); omega
        have hrc := hrc_each y; omega
      have hsum_ex_ge4 : 4 ≤ sum_ex_M := by
        have := sum_le_sum hM_ex_ge1
        rw [sum_const, smul_eq_mul, hM4, mul_one] at this; exact this
      have htot_ex4 : ∑ c : Fin 8, ex c ≤ 4 := by
        have := hbud.1; change ∑ c : Fin 8, ex c + 8 = (mkL3 L).card at this; omega
      have hle4 : sum_ex_M ≤ 4 := (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans htot_ex4
      have hM_ex_eq1 : ∀ y ∈ M, ex y = 1 := fun y hy => by
        have h1 : ex y + ∑ z ∈ M.erase y, ex z = sum_ex_M := add_sum_erase M ex hy
        have h2 : (M.erase y).card ≤ ∑ z ∈ M.erase y, ex z := by
          have := sum_le_sum (s := M.erase y) fun z hz => hM_ex_ge1 z (mem_erase.mp hz).2
          rwa [sum_const, smul_eq_mul, mul_one] at this
        rw [card_erase_of_mem hy, hM4] at h2
        have hge := hM_ex_ge1 y hy
        omega
      have hout_ex_0 : ∀ x : Fin 8, x ∉ M → ex x = 0 := fun x hx => by
        have h1 : ∑ c ∈ insert x M, ex c ≤ ∑ c : Fin 8, ex c := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        rw [sum_insert hx] at h1
        change ex x + sum_ex_M ≤ ∑ c : Fin 8, ex c at h1
        omega
      -- Every y ∈ M has 2 blocks (ex = 1), each hitting Bv1 in ≤ 1 pt, and |mkU y| ≥ 7 ⇒ r_y(v1) ≥ 5 ⇒ avail(v1, y) ≤ 4!
      have hy_av_le4 : ∀ y ∈ M, (mkRv L v1 \ mkU L c3 y).card ≤ 4 := fun y hy => by
        have h7 : 7 ≤ (mkU L c3 y).card :=
          (show 7 ≤ (mkRv L v0 ∩ mkU L c3 y).card by have := hR_in y (hM_eq_Min.symm ▸ hy); omega).trans
            (card_le_card inter_subset_right)
        have hblks2 : (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).card = 2 := by
          have := hM_ex_eq1 y hy; have := hpos_c y; dsimp only [ex] at *; omega
        have hv1_notU : v1 ∉ mkU L c3 y := (mem_filter.mp (hS1_sub (mem_inter.mp (hM_eq_Min.symm ▸ hy)).2)).2
        have hinter_le2 : (mkU L c3 y ∩ Bv1).card ≤ 2 := by
          have hsub : mkU L c3 y ∩ Bv1 ⊆ (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).biUnion fun b => b.1 ∩ Bv1 := by
            intro z hz; obtain ⟨hzU, hzB⟩ := mem_inter.mp hz
            obtain ⟨b, hb, hzb⟩ := mem_biUnion.mp hzU
            exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hzb, hzB⟩⟩
          calc (mkU L c3 y ∩ Bv1).card
              ≤ ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).biUnion fun b => b.1 ∩ Bv1).card := card_le_card hsub
            _ ≤ ∑ b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = y), (b.1 ∩ Bv1).card := card_biUnion_le
            _ ≤ ∑ _b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = y), 1 := sum_le_sum fun b hb => by
                  have hne : b.1 ≠ Bv1 := fun h => hv1_notU (mem_biUnion.mpr ⟨b, hb, h.symm ▸ hv1Bv1⟩)
                  exact hlin b.1 (mem_filter.mp b.2).1 Bv1 (mem_filter.mp hBv1).1 hne
            _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hblks2]
        -- Since d3 v1 = 0, mkRv L v1 = univ \ Bv1, so mkU y \ mkRv L v1 ⊆ mkU y ∩ Bv1!
        have hsub_sdiff : mkU L c3 y \ mkRv L v1 ⊆ mkU L c3 y ∩ Bv1 := by
          intro z hz; obtain ⟨hzU, hzR⟩ := mem_sdiff.mp hz
          refine mem_inter.mpr ⟨hzU, ?_⟩
          by_contra hzB
          apply hzR; rw [pair_mem_L2_iff L hsize hlin hcov v1 z]
          refine ⟨fun h => hv1_notU (h ▸ hzU), fun b hb hv1b hzb => ?_⟩
          obtain ⟨hbL, hb3⟩ := mem_filter.mp hb
          have := hb4 b hbL
          by_cases h4 : b.card = 4
          · have hb_eq : b = Bv1 := by
              have := (unique_B4_identities L hlin hn4 v1 hd4v1).choose_spec
              have hm1 : b ∈ L.filter fun a => a.card = 4 ∧ v1 ∈ a := mem_filter.mpr ⟨hbL, h4, hv1b⟩
              have hm2 : Bv1 ∈ L.filter fun a => a.card = 4 ∧ v1 ∈ a :=
                mem_filter.mpr ⟨(mem_filter.mp hBv1).1, (mem_filter.mp hBv1).2, hv1Bv1⟩
              have h1 : (L.filter fun a => a.card = 4 ∧ v1 ∈ a).card = 1 := hd4v1
              obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
              rw [hq] at hm1 hm2; exact (mem_singleton.mp hm1).trans (mem_singleton.mp hm2).symm
            exact hzB (hb_eq ▸ hzb)
          · have hpos3 : 1 ≤ mkD3 L v1 := Finset.card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, by omega, hv1b⟩⟩
            omega
        have hsp_U := card_sdiff_add_card_inter (mkU L c3 y) (mkRv L v1)
        have hsp_R := card_sdiff_add_card_inter (mkRv L v1) (mkU L c3 y)
        rw [mkRv_card L v1, Finset.inter_comm] at hsp_R
        have hle2 := (card_le_card hsub_sdiff).trans hinter_le2
        omega
      -- Every x ∈ S1full \ M has ex x = 0 ⇒ avail(v1, x) ≥ 6 > 4 ⇒ x ∈ S1!
      have hout_in_S1 : S1full \ M ⊆ S1 := fun x hx => by
        obtain ⟨hxS1f, hxM⟩ := mem_sdiff.mp hx
        by_contra hx_not
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
        have hle_top := hS1_top x (mem_sdiff.mpr ⟨hxS1f, hx_not⟩) y (mem_inter.mp (hM_eq_Min.symm ▸ hy)).2
        have hy4 := hy_av_le4 y hy
        have hx_rc := rc_le_of_d4_eq_1 L hsize hlin hcov hb4 hno34 c3 hc3 v1 Bv1 hBv1 hv1Bv1 x
        have hx_dc0 : ¬ ∃ b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = x), b.1.card = 4 ∧ Disjoint b.1 Bv1 := by
          rintro ⟨b, _, hb4', hdj⟩
          have : 1 ≤ ((mkL4 L).filter fun a => Disjoint a Bv1).card :=
            Finset.card_pos.mpr ⟨b.1, mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp b.2).1, hb4'⟩, hdj⟩⟩
          omega
        dsimp only at hx_rc
        rw [if_neg hx_dc0] at hx_rc
        have hx_blk1 : (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = x).card = 1 := by
          have := hout_ex_0 x hxM; have := hpos_c x; dsimp only [ex] at *; omega
        rw [hx_blk1] at hx_rc
        have hsp_x := card_sdiff_add_card_inter (mkRv L v1) (mkU L c3 x)
        rw [mkRv_card L v1] at hsp_x; omega
      have hdj_M_out : Disjoint M (S1full \ M) := by
        rw [Finset.disjoint_left]; intro c h1 h2; exact (mem_sdiff.mp h2).2 h1
      have hS1_ge : M.card + (S1full \ M).card ≤ S1.card := by
        have hsub : M ∪ (S1full \ M) ⊆ S1 := union_subset (hM_eq_Min ▸ inter_subset_right) hout_in_S1
        have := card_le_card hsub; rwa [card_union_of_disjoint hdj_M_out] at this
      have hSm := card_sdiff_add_card_inter S1full M
      have : (S1full ∩ M).card ≤ M.card := card_le_card inter_subset_right
      omega
  · -- d4 v0 = 1
    have hd4v0_1 : mkD4 L v0 = 1 := by omega
    obtain ⟨Bv0, hBv0, hv0Bv0, hBv0_uniq, hp0_le, hsum_Bv0⟩ := unique_B4_identities L hlin hn4 v0 hd4v0_1
    let P0 := (mkL4 L).filter fun b => Disjoint b Bv0
    have hsum_Bv0' : ∑ w ∈ Bv0, mkD4 L w + P0.card = 10 := hsum_Bv0
    have hp0_mem : P0.card ∈ ([0, 1, 2] : List ℕ) := by
      have : P0.card = 0 ∨ P0.card = 1 ∨ P0.card = 2 := by change 2 * P0.card ≤ 42 - c2 at hp0_le; omega
      rcases this with h | h | h <;> simp [h]
    let hasP0 : Fin k → Prop := fun c =>
      ∃ b : ↑(mkL3 L), c3 b = c ∧ b.1.card = 4 ∧ Disjoint b.1 Bv0
    let dc : Fin k → ℕ := fun c => if hasP0 c then 1 else 0
    have hdc_sum_le : ∑ c ∈ M, dc c ≤ P0.card := by
      let M1 := M.filter hasP0
      have hsum_eq : ∑ c ∈ M, dc c = M1.card := by simp only [dc, M1, card_filter]
      rw [hsum_eq]
      let g : Fin k → Block13 := fun c => if h : hasP0 c then h.choose.1 else ∅
      have hg_mem : ∀ c ∈ M1, g c ∈ P0 := fun c hc => by
        have hp : hasP0 c := (mem_filter.mp hc).2
        simp only [g, dif_pos hp]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp.choose.2).1, hp.choose_spec.2.1⟩, hp.choose_spec.2.2⟩
      have hg_inj : Set.InjOn g M1 := fun c₁ hc₁ c₂ hc₂ heq => by
        have hp1 : hasP0 c₁ := (mem_filter.mp hc₁).2
        have hp2 : hasP0 c₂ := (mem_filter.mp hc₂).2
        simp only [g, dif_pos hp1, dif_pos hp2] at heq
        have hsub : hp1.choose = hp2.choose := Subtype.ext heq
        rw [← hp1.choose_spec.1, ← hp2.choose_spec.1, hsub]
      calc M1.card = (M1.image g).card := (card_image_of_injOn hg_inj).symm
        _ ≤ P0.card := card_le_card fun b hb => by obtain ⟨c, hc, rfl⟩ := mem_image.mp hb; exact hg_mem c hc
    have hrc_each : ∀ c ∈ M, (mkRv L v0 ∩ mkU L c3 c).card ≤ 3 * (1 + ex c) + dc c ∧ dc c ≤ 1 := fun c _ => by
      have h := rc_le_of_d4_eq_1 L hsize hlin hcov hb4 hno34 c3 hc3 v0 Bv0 hBv0 hv0Bv0 c
      dsimp only at h
      have hp := hpos_c c
      have hiff : (∃ b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = c), b.1.card = 4 ∧ Disjoint b.1 Bv0) ↔ hasP0 c := by
        constructor
        · rintro ⟨b, hb, h4, hd⟩; exact ⟨b, (mem_filter.mp hb).2, h4, hd⟩
        · rintro ⟨b, hc, h4, hd⟩; exact ⟨b, mem_filter.mpr ⟨mem_univ b, hc⟩, h4, hd⟩
      by_cases hex : hasP0 c
      · rw [if_pos (hiff.mpr hex)] at h; have hdc1 : dc c = 1 := if_pos hex; dsimp only [ex] at *; omega
      · rw [if_neg (fun h' => hex (hiff.mp h'))] at h; have hdc0 : dc c = 0 := if_neg hex; dsimp only [ex] at *; omega
    have hsum_rc_blk : sum_rc_M ≤ 3 * (m + sum_ex_M) + P0.card := by
      have h1 := sum_le_sum fun c hc => (hrc_each c hc).1
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hMcard] at h1; omega
    -- Call arith_pass2A_d4_1 to reduce directly to Tight Case C!
    let ex1 := fun r : ℕ => if 7 ≤ r then 2 else if 4 ≤ r then 1 else 0
    let sv1 := fun r : ℕ => if r = 4 ∨ r = 7 then 1 else 0
    have hex1_le : ∀ c ∈ M, ∀ r : ℕ, r ≤ (mkRv L v0 ∩ mkU L c3 c).card →
        ex1 r ≤ ex c + (if sv1 r = 1 then dc c else 0) := fun c hc r hr => by
      have := hrc_each c hc; dsimp only [ex1, sv1]; split_ifs <;> omega
    have hmin_ex_le : (M_out.card * ex1 R + M_in.card * ex1 (R - 1)) -
        min P0.card (M_out.card * sv1 R + M_in.card * sv1 (R - 1)) ≤ sum_ex_M := by
      have h1 : M_out.card * ex1 R ≤ ∑ c ∈ M_out, ex c + ∑ c ∈ M_out, (if sv1 R = 1 then dc c else 0) := by
        have := sum_le_sum fun c hc => hex1_le c (mem_sdiff.mp hc).1 R (hR_out c hc)
        rwa [sum_const, smul_eq_mul, sum_add_distrib] at this
      have h2 : M_in.card * ex1 (R - 1) ≤ ∑ c ∈ M_in, ex c + ∑ c ∈ M_in, (if sv1 (R - 1) = 1 then dc c else 0) := by
        have := sum_le_sum fun c hc => hex1_le c (mem_inter.mp hc).1 (R - 1) (hR_in c hc)
        rwa [sum_const, smul_eq_mul, sum_add_distrib] at this
      have hsave_le_p0 : (∑ c ∈ M_out, if sv1 R = 1 then dc c else 0) +
          (∑ c ∈ M_in, if sv1 (R - 1) = 1 then dc c else 0) ≤ P0.card := by
        have h3 : ∑ c ∈ M_out, (if sv1 R = 1 then dc c else 0) ≤ ∑ c ∈ M_out, dc c :=
          sum_le_sum fun c _ => by split_ifs <;> omega
        have h4 : ∑ c ∈ M_in, (if sv1 (R - 1) = 1 then dc c else 0) ≤ ∑ c ∈ M_in, dc c :=
          sum_le_sum fun c _ => by split_ifs <;> omega
        have hsp_d : ∑ c ∈ M_in, dc c + ∑ c ∈ M_out, dc c = ∑ c ∈ M, dc c := by
          rw [← sum_union hdj_io, hunion_io]
        omega
      have hsave_le_sv : (∑ c ∈ M_out, if sv1 R = 1 then dc c else 0) +
          (∑ c ∈ M_in, if sv1 (R - 1) = 1 then dc c else 0) ≤ M_out.card * sv1 R + M_in.card * sv1 (R - 1) := by
        have h3 : ∑ c ∈ M_out, (if sv1 R = 1 then dc c else 0) ≤ M_out.card * sv1 R := by
          have := sum_le_sum (s := M_out) (f := fun c => if sv1 R = 1 then dc c else 0) (g := fun _ => sv1 R) fun c hc => by
            have hdc1 : dc c ≤ 1 := (hrc_each c (mem_sdiff.mp hc).1).2
            by_cases hsv : sv1 R = 1
            · rw [if_pos hsv, hsv]; exact hdc1
            · rw [if_neg hsv]; exact Nat.zero_le _
          rwa [sum_const, smul_eq_mul] at this
        have h4 : ∑ c ∈ M_in, (if sv1 (R - 1) = 1 then dc c else 0) ≤ M_in.card * sv1 (R - 1) := by
          have := sum_le_sum (s := M_in) (f := fun c => if sv1 (R - 1) = 1 then dc c else 0) (g := fun _ => sv1 (R - 1)) fun c hc => by
            have hdc1 : dc c ≤ 1 := (hrc_each c (mem_inter.mp hc).1).2
            by_cases hsv : sv1 (R - 1) = 1
            · rw [if_pos hsv, hsv]; exact hdc1
            · rw [if_neg hsv]; exact Nat.zero_le _
          rwa [sum_const, smul_eq_mul] at this
        exact Nat.add_le_add h3 h4
      have hsp_e : sum_ex_M = ∑ c ∈ M_in, ex c + ∑ c ∈ M_out, ex c := by
        dsimp only [sum_ex_M]; rw [← sum_union hdj_io, hunion_io]
      omega
    have hpre1 :
        mkD3 L v0 < 2 ∧
        j < k - 3 * 1 - 2 * mkD3 L v0 - 1 - 1 ∧
        m = (k - 1 - mkD3 L v0 - (k - 3 * 1 - 2 * mkD3 L v0 - 1)) + j + 1 ∧
        M_in.card < k - 3 * 1 - 2 * mkD3 L v0 ∧
        R = 12 - 3 * 1 - 2 * mkD3 L v0 - 1 - j ∧
        3 * Smax ≤ 11 * (12 - 3 * 1 - 2 * mkD3 L v0) + (15 - 3 * mkD3 L v0) ∧
        Smax ≤ 28 - (10 - P0.card) - 4 * mkD3 L v0 + (15 - 3 * mkD3 L v0) ∧
        (if mkD3 L v0 = 0 then 2 else if mkD3 L v0 = 1 then 1 else 0) ≤ (mkRv L v0 ∩ mkU L c3 c_star).card := by
      have hSd4_1 := (hSd4.2.2.2 Bv0 hBv0 hv0Bv0).2.2
      have hm_eq1 : m = (S0.card - 1 - nd0p) + j + 1 := by dsimp only [m]; rw [hSrem_card]
      have hR_eq1 : R = mkD2 L v0 - 1 - j := rfl
      have hnd0p_eq1 : nd0p = k - 3 * mkD4 L v0 - 2 * mkD3 L v0 - 1 - 1 := rfl
      clear hbud hSd4 hcov3 hsum_rc_M_lb hsum_rc_plus_cstar hex_hi hex_S0_le hS1_top hR_in hR_out
        hsum_rc_blk hmin_ex_le hex1_le hrc_each hdc_sum_le hMsub hM_Srem hM_S0 hcstar_notM hdj_io hunion_io
        hpos_c hall_cov3_ge2 hP_w01 hcf hp0_le hS1_sub hBv0_uniq
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by split_ifs <;> omega⟩
    obtain ⟨rfl, hd30, hc38, hp02, hj1, hmin3⟩ := arith_pass2A_d4_1 k (mkD3 L v0) c2 P0.card j m M_in.card M_out.card R Smax
      (mkRv L v0 ∩ mkU L c3 c_star).card (∑ c ∈ S0, ex c) sum_rc_M sum_ex_M
      ((M_out.card * ex1 R + M_in.card * ex1 (R - 1)) - min P0.card (M_out.card * sv1 R + M_in.card * sv1 (R - 1)))
      hk hpre1.1 hc2_mem (by change 2 * P0.card ≤ 42 - c2 at hp0_le; exact hp0_le) hpre1.2.1
      hpre1.2.2.1 hcard_io hpre1.2.2.2.1 hpre1.2.2.2.2.1
      hpre1.2.2.2.2.2.1 hpre1.2.2.2.2.2.2.1 hpre1.2.2.2.2.2.2.2
      hbud.2 hsum_rc_M_lb hsum_rc_plus_cstar hsum_rc_blk hex_hi rfl hmin_ex_le
    -- Tight Case C: k = 7, d4 v0 = 1, d3 v0 = 0, c2 = 38, p0 = 2, j = 1, m = 5, m_in = 3
    clear hpre1 hmin_ex_le hex1_le hsum_rc_blk hsum_rc_M_lb hsum_rc_plus_cstar hSd4 hcov3 hex_hi hex_S0_le hrcstar_lb hMsub
    have hm5 : m = 5 := by dsimp only [m]; omega
    have hw0_zero : w0 = 0 := by omega
    have hd4v1_1 : mkD4 L v1 = 1 := by
      by_contra hne
      have hv10 : mkD4 L v1 = 0 := by omega
      have : 1 ≤ w0 := Finset.card_pos.mpr ⟨v1, mem_filter.mpr ⟨mem_univ v1, hv10⟩⟩; omega
    have hd3v1_0 : mkD3 L v1 = 0 := by omega
    have hR7 : R = 7 := by dsimp only [R]; omega
    -- Every c ∈ M_out has r ≥ 7 ⇒ ex + dc ≥ 2; every c ∈ M_in has r ≥ 6 ⇒ ex ≥ 1!
    -- Since ∑_{M} dc ≤ 2, ∑_{M} ex ≥ 2*2 - 2 + 3 = 5! And total ∑_{Fin 7} ex ≤ 5!
    have hMin_ex1 : ∀ y ∈ M_in, 1 ≤ ex y := fun y hy => by
      have h6 : 6 ≤ (mkRv L v0 ∩ mkU L c3 y).card := by have := hR_in y hy; omega
      have := hrc_each y (mem_inter.mp hy).1; omega
    have hMout_ex : ∀ y ∈ M_out, 2 ≤ ex y + dc y ∧ 1 ≤ ex y := fun y hy => by
      have h7 : 7 ≤ (mkRv L v0 ∩ mkU L c3 y).card := by have := hR_out y hy; omega
      have := hrc_each y (mem_sdiff.mp hy).1; omega
    have hsum_ex_M_ge5 : 5 ≤ sum_ex_M := by
      have hsp_e : sum_ex_M = ∑ y ∈ M_in, ex y + ∑ y ∈ M_out, ex y := by
        dsimp only [sum_ex_M]; rw [← sum_union hdj_io, hunion_io]
      have h1 := sum_le_sum hMin_ex1; rw [sum_const, smul_eq_mul, mul_one] at h1
      have h2 := sum_le_sum fun y hy => (hMout_ex y hy).1
      rw [sum_const, smul_eq_mul, sum_add_distrib] at h2
      have hdc_out : ∑ y ∈ M_out, dc y ≤ P0.card :=
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.zero_le _).trans hdc_sum_le
      omega
    -- Therefore ex y = 1 on ALL of M, and ex x = 0 outside M (including c(Bv0))!
    have hM5 : M.card = 5 := by rw [hMcard]; exact hm5
    have htot_ex5 : ∑ c : Fin 7, ex c ≤ 5 := by
      have := hbud.1; change ∑ c : Fin 7, ex c + 7 = (mkL3 L).card at this; omega
    have hle5 : sum_ex_M ≤ 5 := (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans htot_ex5
    have hM_ex_eq1 : ∀ y ∈ M, ex y = 1 := fun y hy => by
      have hge1 : ∀ z ∈ M, 1 ≤ ex z := fun z hz => by
        by_cases h : z ∈ S1
        · exact hMin_ex1 z (mem_inter.mpr ⟨hz, h⟩)
        · exact (hMout_ex z (mem_sdiff.mpr ⟨hz, h⟩)).2
      have h1 : ex y + ∑ z ∈ M.erase y, ex z = sum_ex_M := add_sum_erase M ex hy
      have h2 : (M.erase y).card ≤ ∑ z ∈ M.erase y, ex z := by
        have := sum_le_sum (s := M.erase y) fun z hz => hge1 z (mem_erase.mp hz).2
        rwa [sum_const, smul_eq_mul, mul_one] at this
      rw [card_erase_of_mem hy, hM5] at h2
      have hge := hge1 y hy
      omega
    have hout_ex_0 : ∀ x : Fin 7, x ∉ M → ex x = 0 := fun x hx => by
      have h1 : ∑ c ∈ insert x M, ex c ≤ ∑ c : Fin 7, ex c := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [sum_insert hx] at h1
      change ex x + sum_ex_M ≤ ∑ c : Fin 7, ex c at h1
      omega
    -- Let cBv0 = c3 ⟨Bv0, _⟩. It is NOT in S0 (hence NOT in M, NOT in S1 since S1 = insert c_star M_in ⊆ S0!)
    let Bv0_el : ↑(mkL3 L) := ⟨Bv0, mem_filter.mpr ⟨(mem_filter.mp hBv0).1, by have := (mem_filter.mp hBv0).2; omega⟩⟩
    let cBv0 := c3 Bv0_el
    have hcBv0_notS0 : cBv0 ∉ S0 := fun h =>
      (mem_filter.mp h).2 (mem_biUnion.mpr ⟨Bv0_el, mem_filter.mpr ⟨mem_univ _, rfl⟩, hv0Bv0⟩)
    have hcBv0_notM : cBv0 ∉ M := fun h => hcBv0_notS0 (hM_S0 h)
    have hS1_eq : S1 = insert c_star M_in := by
      symm; refine eq_of_subset_of_card_le (insert_subset hcstar_S1 inter_subset_right) ?_
      rw [card_insert_of_notMem (fun h => hcstar_notM (mem_inter.mp h).1), hmin3]; omega
    have hcBv0_notS1 : cBv0 ∉ S1 := by
      rw [hS1_eq]; intro h; rcases mem_insert.mp h with heq | hm
      · exact hcBv0_notS0 (heq ▸ hcstar_mem)
      · exact hcBv0_notM (mem_inter.mp hm).1
    -- Since ex cBv0 = 0, mkU cBv0 = Bv0, and v1 ∈ mkRv L v0 ⇒ v1 ∉ Bv0, so cBv0 ∈ S1full \ S1!
    have hcBv0_U : mkU L c3 cBv0 = Bv0 := by
      have h1 : (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = cBv0).card = 1 := by
        have := hout_ex_0 cBv0 hcBv0_notM; have := hpos_c cBv0; dsimp only [ex] at *; omega
      have hmem : Bv0_el ∈ Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = cBv0 := mem_filter.mpr ⟨mem_univ _, rfl⟩
      have heq : (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = cBv0) = {Bv0_el} := by
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
        rw [hq] at hmem; rw [hq, mem_singleton.mp hmem]
      simp only [mkU, heq, Finset.singleton_biUnion]; rfl
    have hv1_notBv0 : v1 ∉ Bv0 := fun h =>
      ((pair_mem_L2_iff L hsize hlin hcov v0 v1).mp hv1R0).2 Bv0 Bv0_el.2 hv0Bv0 h
    have hcBv0_S1full : cBv0 ∈ S1full := mem_filter.mpr ⟨mem_univ _, by rw [hcBv0_U]; exact hv1_notBv0⟩
    have hcBv0_av_ge5 : 5 ≤ (mkRv L v1 \ mkU L c3 cBv0).card := by
      have hsp := card_sdiff_add_card_inter (mkRv L v1) (mkU L c3 cBv0)
      rw [mkRv_card L v1, hcBv0_U] at hsp
      rw [hcBv0_U]
      have hle4 : (mkRv L v1 ∩ Bv0).card ≤ 4 := (card_le_card inter_subset_right).trans (le_of_eq (mem_filter.mp hBv0).2)
      omega
    -- Every y ∈ M_in (3 colors!) has avail(v1, y) ≥ 5 ⇒ r_y(v1) ≤ 4 ⇒ |mkU y| ≤ 6 (since 2 blocks, each hitting Bv1 in ≤1 pt)
    -- ⇒ BOTH blocks in y have size 3! Summing over 3 colors of M_in gives ≥ 6 three-blocks > 5!
    obtain ⟨Bv1, hBv1, hv1Bv1, _, _, _⟩ := unique_B4_identities L hlin hn4 v1 hd4v1_1
    have hMin_two3 : ∀ y ∈ M_in, 2 ≤ ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).filter fun b => b.1.card = 3).card := fun y hy => by
      have hy_av5 : 5 ≤ (mkRv L v1 \ mkU L c3 y).card :=
        hcBv0_av_ge5.trans (hS1_top cBv0 (mem_sdiff.mpr ⟨hcBv0_S1full, hcBv0_notS1⟩) y (mem_inter.mp hy).2)
      have hblks2 : (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).card = 2 := by
        have := hM_ex_eq1 y (mem_inter.mp hy).1; have := hpos_c y; dsimp only [ex] at *; omega
      have hv1_notU : v1 ∉ mkU L c3 y := (mem_filter.mp (hS1_sub (mem_inter.mp hy).2)).2
      have hinter_le2 : (mkU L c3 y ∩ Bv1).card ≤ 2 := by
        have hsub : mkU L c3 y ∩ Bv1 ⊆ (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).biUnion fun b => b.1 ∩ Bv1 := by
          intro z hz; obtain ⟨hzU, hzB⟩ := mem_inter.mp hz
          obtain ⟨b, hb, hzb⟩ := mem_biUnion.mp hzU
          exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hzb, hzB⟩⟩
        calc (mkU L c3 y ∩ Bv1).card
            ≤ ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).biUnion fun b => b.1 ∩ Bv1).card := card_le_card hsub
          _ ≤ ∑ b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = y), (b.1 ∩ Bv1).card := card_biUnion_le
          _ ≤ ∑ _b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = y), 1 := sum_le_sum fun b hb => by
                have hne : b.1 ≠ Bv1 := fun h => hv1_notU (mem_biUnion.mpr ⟨b, hb, h.symm ▸ hv1Bv1⟩)
                exact hlin b.1 (mem_filter.mp b.2).1 Bv1 (mem_filter.mp hBv1).1 hne
          _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hblks2]
      have hsub_sdiff : mkU L c3 y \ mkRv L v1 ⊆ mkU L c3 y ∩ Bv1 := by
        intro z hz; obtain ⟨hzU, hzR⟩ := mem_sdiff.mp hz
        refine mem_inter.mpr ⟨hzU, ?_⟩
        by_contra hzB
        apply hzR; rw [pair_mem_L2_iff L hsize hlin hcov v1 z]
        refine ⟨fun h => hv1_notU (h ▸ hzU), fun b hb hv1b hzb => ?_⟩
        obtain ⟨hbL, hb3⟩ := mem_filter.mp hb; have := hb4 b hbL
        by_cases h4 : b.card = 4
        · have hm1 : b ∈ L.filter fun a => a.card = 4 ∧ v1 ∈ a := mem_filter.mpr ⟨hbL, h4, hv1b⟩
          have hm2 : Bv1 ∈ L.filter fun a => a.card = 4 ∧ v1 ∈ a :=
            mem_filter.mpr ⟨(mem_filter.mp hBv1).1, (mem_filter.mp hBv1).2, hv1Bv1⟩
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (show (L.filter fun a => a.card = 4 ∧ v1 ∈ a).card = 1 from hd4v1_1)
          rw [hq] at hm1 hm2
          exact hzB (((mem_singleton.mp hm1).trans (mem_singleton.mp hm2).symm) ▸ hzb)
        · have : 1 ≤ mkD3 L v1 := Finset.card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, by omega, hv1b⟩⟩; omega
      have hsp_U := card_sdiff_add_card_inter (mkU L c3 y) (mkRv L v1)
      have hsp_R := card_sdiff_add_card_inter (mkRv L v1) (mkU L c3 y)
      rw [mkRv_card L v1, Finset.inter_comm] at hsp_R
      have hU_le6 : (mkU L c3 y).card ≤ 6 := by
        have hsd_le : (mkU L c3 y \ mkRv L v1).card ≤ 2 := (card_le_card hsub_sdiff).trans hinter_le2
        have hd2v1_9 : mkD2 L v1 = 9 := by clear hsub_sdiff hinter_le2 hsp_U hsp_R hrc_each hdc_sum_le hS1_top hR_in hR_out hbud; omega
        omega
      rw [mkU_card_eq_sum L c3 hc3 y] at hU_le6
      have hall3 : ∀ b ∈ Finset.univ.filter (fun b : ↑(mkL3 L) => c3 b = y), b.1.card = 3 := fun b hb => by
        have hb3 := (mem_filter.mp b.2).2
        have hb4' := hb4 b.1 (mem_filter.mp b.2).1
        have h1 := add_sum_erase (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y) (fun a => a.1.card) hb
        have h2 : 3 ≤ ∑ a ∈ (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).erase b, a.1.card := by
          have := sum_le_sum fun (a : ↑(mkL3 L)) (_ : a ∈ (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).erase b) =>
            (mem_filter.mp a.2).2
          rw [sum_const, smul_eq_mul, card_erase_of_mem hb, hblks2] at this
          simpa using this
        clear hsub_sdiff hinter_le2 hsp_U hsp_R hrc_each hdc_sum_le hS1_top hR_in hR_out hbud
        omega
      have heq_f : ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).filter fun b => b.1.card = 3) =
          (Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y) :=
        filter_true_of_mem hall3
      rw [heq_f, hblks2]
    -- Sum over M_in (card 3) gives ≥ 6 three-blocks!
    have h6_le_n3 : 6 ≤ (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 3).card := by
      have h1 : 6 ≤ ∑ y ∈ M_in, ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).filter fun b => b.1.card = 3).card := by
        have := sum_le_sum hMin_two3; rw [sum_const, smul_eq_mul, hmin3] at this; exact this
      have h2 : ∑ y ∈ M_in, ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).filter fun b => b.1.card = 3).card ≤
          ∑ y : Fin 7, ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).filter fun b => b.1.card = 3).card :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have h3 : ∑ y : Fin 7, ((Finset.univ.filter fun b : ↑(mkL3 L) => c3 b = y).filter fun b => b.1.card = 3).card =
          (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 3).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := c3)
          (s := Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 3)
          (t := (Finset.univ : Finset (Fin 7))) (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun y _ => ?_; congr 1; ext b; simp [and_comm]
      exact h1.trans (h2.trans (le_of_eq h3))
    -- Contradiction with |mkL3 L| ≤ 12 and |mkL4 L| = 7 (so at most 5 three-blocks)!
    have hn3_le5 : (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 3).card ≤ 5 := by
      have h4 : (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4).card = 7 := by
        rw [← hn4]
        exact Finset.card_bij (fun b _ => b.1)
          (fun b hb => mem_filter.mpr ⟨(mem_filter.mp b.2).1, (mem_filter.mp hb).2⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)
      have hdj34 : Disjoint (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 3)
          (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4) := by
        rw [Finset.disjoint_left]; intro b h3 h4'; have := (mem_filter.mp h3).2; have := (mem_filter.mp h4').2; omega
      have hle12 : ((Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 3) ∪
          (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4)).card ≤ (mkL3 L).card := by
        have := card_le_univ ((Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 3) ∪
          (Finset.univ.filter fun b : ↑(mkL3 L) => b.1.card = 4))
        rwa [Fintype.card_coe] at this
      rw [card_union_of_disjoint hdj34, h4] at hle12
      exact Nat.le_of_add_le_add_right (hle12.trans hL3_12)
    exact absurd h6_le_n3 (not_le_of_gt (Nat.lt_of_le_of_lt hn3_le5 (by decide)))

/-- Helper: given `w ∈ mkRv L v \ mkU L c3 c` and `v ∉ mkU L c3 c`, the pair `{v, w}` is an `L_2`-edge
    disjoint from every block of color `c`. -/
private lemma pair_L2_and_disj {k : ℕ} (L : Finset Block13)
    (c3 : ↑(mkL3 L) → Fin k) (v w : Fin 13) (c : Fin k)
    (hvU : v ∉ mkU L c3 c) (hw : w ∈ mkRv L v \ mkU L c3 c) :
    ({v, w} : Block13) ∈ L.filter (fun e => e.card = 2) ∧
    ({v, w} : Block13) ∈ L.filter (fun e => e.card = 2 ∧ v ∈ e) ∧
    ∀ b : ↑(mkL3 L), c3 b = c → Disjoint b.1 ({v, w} : Block13) := by
  obtain ⟨hwR, hwU⟩ := mem_sdiff.mp hw
  have hmem := (mem_filter.mp hwR).2
  obtain ⟨hL, h2⟩ := mem_filter.mp hmem
  refine ⟨hmem, mem_filter.mpr ⟨hL, h2, mem_insert_self v {w}⟩, fun b hb => ?_⟩
  rw [Finset.disjoint_right]
  intro z hz hzb
  rcases mem_insert.mp hz with rfl | hzw
  · exact hvU (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩, hzb⟩)
  · rw [mem_singleton.mp hzw] at hzb
    exact hwU (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩, hzb⟩)

/-- Helper: if `{v, w1} = {v, w2}` then `w1 = w2`. -/
private lemma pair_eq_pair_left {α : Type*} [DecidableEq α] {v w1 w2 : α}
    (h : ({v, w1} : Finset α) = {v, w2}) : w1 = w2 := by
  by_cases hw1 : w1 = v
  · subst hw1
    have h2 : w2 ∈ ({w1, w1} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self w2)
    rcases mem_insert.mp h2 with rfl | h2'
    · rfl
    · exact (mem_singleton.mp h2').symm
  · have h1 : w1 ∈ ({v, w2} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self w1)
    rcases mem_insert.mp h1 with h1' | h1'
    · exact absurd h1' hw1
    · exact mem_singleton.mp h1'

set_option maxHeartbeats 800000 in
/-- Complete precover builder for ALL `1 ≤ |P| ≤ 2` and surjective `k ∈ {7, 8}`! -/
private lemma precover_of_P_le_2 {k : ℕ} (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
    (hno34 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hk : k = 7 ∨ k = 8)
    (c3 : ↑(mkL3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsurj : Function.Surjective c3)
    (hP_pos : 0 < (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card)
    (hP_le2 : (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card ≤ 2) :
    ∃ (m : ℕ) (hm : 0 < m) (xs : Fin m → Fin 13) (N0 : Fin k → Finset Block13),
      (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - k) ≤
        ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ Finset.univ.biUnion N0).card) ∧
      (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
        (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - k) ≤
        ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let P := Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1
  by_cases hP1 : P.card = 1
  · -- Case |P| = 1: P = {v0}
    obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hP1
    have hv0P : mkD4 L v0 ≤ 1 := (mem_filter.mp (show v0 ∈ P from hv0_eq ▸ mem_singleton_self v0)).2
    have h12v0 := deg_eq_12_gen L hsize hlin hcov hb4 v0
    change mkD2 L v0 + 3 * mkD4 L v0 + 2 * mkD3 L v0 = 12 at h12v0
    let nd0 := k - 3 * mkD4 L v0 - 2 * mkD3 L v0 - 1
    let S0 := Finset.univ.filter fun c : Fin k => v0 ∉ mkU L c3 c
    have hbad0 := no_bad_subset_uniform L hsize hlin hcov hb4 hL3_12 hn4 hno34 hk c3 hc3 hsurj
      hP_le2 v0 hv0P 1 nd0 (Or.inl rfl) (Or.inl ⟨rfl, rfl, hP1⟩)
    dsimp only at hbad0
    obtain ⟨T0, hT0_sub, _, e0, hcap0, _, _⟩ := exists_top_nd_order S0
      (fun c => (mkRv L v0 \ mkU L c3 c).card) 1 nd0 hbad0.1 hbad0.2
    obtain ⟨w0, hw0_inj, hw0_mem⟩ := greedy_1v_edges L c3 v0 T0 nd0 e0 (fun _ => ∅)
      (fun j => by simp only [union_empty]; have := hcap0 j; omega)
    let N0 : Fin k → Finset Block13 := fun c =>
      if hc : c ∈ T0 then {({v0, w0 (e0.symm ⟨c, hc⟩)} : Block13)} else ∅
    refine ⟨1, by decide, fun _ => v0, N0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have hmem : v ∈ ({v0} : Finset (Fin 13)) := hv0_eq ▸ mem_filter.mpr ⟨mem_univ v, hv⟩
      exact ⟨⟨0, by decide⟩, (mem_singleton.mp hmem).symm⟩
    · intro c e he
      dsimp only [N0] at he; split_ifs at he with hc
      · rw [mem_singleton.mp he]
        have hm := hw0_mem (e0.symm ⟨c, hc⟩)
        simp only [union_empty, Equiv.apply_symm_apply] at hm
        exact (pair_L2_and_disj L c3 v0 _ c (mem_filter.mp (hT0_sub hc)).2 hm).1
      · exact absurd he (notMem_empty _)
    · intro c e1 he1 e2 he2 hne
      dsimp only [N0] at he1 he2; split_ifs at he1 he2 with hc
      · exact absurd ((mem_singleton.mp he1).trans (mem_singleton.mp he2).symm) hne
      · exact absurd he1 (notMem_empty _)
    · intro b e he
      dsimp only [N0] at he; split_ifs at he with hc
      · rw [mem_singleton.mp he]
        have hm := hw0_mem (e0.symm ⟨c3 b, hc⟩)
        simp only [union_empty, Equiv.apply_symm_apply] at hm
        exact (pair_L2_and_disj L c3 v0 _ (c3 b) (mem_filter.mp (hT0_sub hc)).2 hm).2.2 b rfl
      · exact absurd he (notMem_empty _)
    · intro c1 c2 hne
      rw [Finset.disjoint_left]; intro e he1 he2
      dsimp only [N0] at he1 he2; split_ifs at he1 with hc1 <;> split_ifs at he2 with hc2
      · have hpeq := (mem_singleton.mp he1).symm.trans (mem_singleton.mp he2)
        have hweq := pair_eq_pair_left hpeq
        have heq := congrArg Subtype.val (e0.symm.injective (hw0_inj hweq))
        exact hne heq
      · exact notMem_empty _ he2
      · exact notMem_empty _ he1
      · exact notMem_empty _ he1
    · have hneed_eq : (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - (13 - k) = nd0 := by
        change mkD2 L v0 - (13 - k) = nd0; dsimp only [nd0]; omega
      rw [hneed_eq]
      let E0 : Finset Block13 := Finset.univ.image fun j : Fin nd0 => ({v0, w0 j} : Block13)
      have hE0_card : E0.card = nd0 := by
        rw [card_image_of_injective _ (fun a b h => hw0_inj (pair_eq_pair_left h)), card_univ, Fintype.card_fin]
      have hE0_sub : E0 ⊆ (L.filter fun e => e.card = 2 ∧ v0 ∈ e) ∩ Finset.univ.biUnion N0 := by
        intro e he; obtain ⟨j, _, rfl⟩ := mem_image.mp he
        have hm := hw0_mem j; simp only [union_empty] at hm
        refine mem_inter.mpr ⟨(pair_L2_and_disj L c3 v0 _ (e0 j).1 (mem_filter.mp (hT0_sub (e0 j).2)).2 hm).2.1, ?_⟩
        refine mem_biUnion.mpr ⟨(e0 j).1, mem_univ _, ?_⟩
        dsimp only [N0]; rw [dif_pos (e0 j).2]; simp
      exact hE0_card ▸ card_le_card hE0_sub
    · intro i hi; exact absurd (Fin.ext (by have := i.2; omega)) hi
  · -- Case |P| = 2: P = {v0, v1} with max-need vertex v0
    have hP2 : P.card = 2 := by
      have h1 : 0 < P.card := hP_pos
      have h2 : P.card ≤ 2 := hP_le2
      omega
    obtain ⟨u0, u1, hu01, hP_u⟩ := Finset.card_eq_two.mp hP2
    have hordered : ∃ v0 v1 : Fin 13, v0 ≠ v1 ∧ P = {v0, v1} ∧
        k - 3 * mkD4 L v1 - 2 * mkD3 L v1 ≤ k - 3 * mkD4 L v0 - 2 * mkD3 L v0 := by
      by_cases hle : k - 3 * mkD4 L u1 - 2 * mkD3 L u1 ≤ k - 3 * mkD4 L u0 - 2 * mkD3 L u0
      · exact ⟨u0, u1, hu01, hP_u, hle⟩
      · exact ⟨u1, u0, hu01.symm, by rw [hP_u, Finset.pair_comm], by omega⟩
    obtain ⟨v0, v1, hv01, hP_eq, hmax⟩ := hordered
    have hv0P : mkD4 L v0 ≤ 1 := (mem_filter.mp (show v0 ∈ P from hP_eq ▸ mem_insert_self v0 {v1})).2
    have hv1P : mkD4 L v1 ≤ 1 := (mem_filter.mp (show v1 ∈ P from hP_eq ▸ mem_insert_of_mem (mem_singleton_self v1))).2
    have h12v0 := deg_eq_12_gen L hsize hlin hcov hb4 v0
    have h12v1 := deg_eq_12_gen L hsize hlin hcov hb4 v1
    change mkD2 L v0 + 3 * mkD4 L v0 + 2 * mkD3 L v0 = 12 at h12v0
    change mkD2 L v1 + 3 * mkD4 L v1 + 2 * mkD3 L v1 = 12 at h12v1
    -- If d4 v1 = 0, then d4 v0 = 1 (since w0 ≤ 1), hence 2 ≤ d3 v1 by hmax!
    have hv1_d40 : mkD4 L v1 = 0 → 2 ≤ mkD3 L v1 := fun hd0 => by
      have hcf := c2_formula_n4_7 L hsize hlin hcov hb4 hn4
      have hw0_le1 : (Finset.univ.filter fun w : Fin 13 => mkD4 L w = 0).card ≤ 1 := by omega
      have hv0_ne0 : mkD4 L v0 ≠ 0 := fun hv00 => by
        have hsub : ({v0, v1} : Finset (Fin 13)) ⊆ Finset.univ.filter fun w => mkD4 L w = 0 := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz
          · exact mem_filter.mpr ⟨mem_univ _, hv00⟩
          · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, hd0⟩
        have := card_le_card hsub; rw [card_pair hv01] at this; omega
      have hv0_1 : mkD4 L v0 = 1 := by omega
      omega
    let nd1 := k - 3 * mkD4 L v1 - 2 * mkD3 L v1
    let nd0 := k - 3 * mkD4 L v0 - 2 * mkD3 L v0 - 1
    let S1full := Finset.univ.filter fun c : Fin k => v1 ∉ mkU L c3 c
    let S0 := Finset.univ.filter fun c : Fin k => v0 ∉ mkU L c3 c
    -- Pass 1: top nd1 colors T1 for v1
    have hbad1 := no_bad_subset_uniform L hsize hlin hcov hb4 hL3_12 hn4 hno34 hk c3 hc3 hsurj
      hP_le2 v1 hv1P 1 nd1 (Or.inl rfl) (Or.inr (Or.inl ⟨rfl, rfl, hP2, hv1_d40⟩))
    dsimp only at hbad1
    obtain ⟨T1, hT1_sub, hT1_card, e1, hcap1, _, hT1_top⟩ := exists_top_nd_order S1full
      (fun c => (mkRv L v1 \ mkU L c3 c).card) 1 nd1 hbad1.1 hbad1.2
    let xs : Fin 2 → Fin 13 := fun i => if i.1 = 0 then v0 else v1
    have hxs_cov : ∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin 2, xs i = v := fun v hv => by
      have hmem : v ∈ ({v0, v1} : Finset (Fin 13)) := hP_eq ▸ mem_filter.mpr ⟨mem_univ v, hv⟩
      rcases mem_insert.mp hmem with rfl | h1
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · rw [mem_singleton.mp h1]; exact ⟨⟨1, by decide⟩, rfl⟩
    have hnd1_eq : (L.filter fun e => e.card = 2 ∧ v1 ∈ e).card - (12 - k) = nd1 := by
      change mkD2 L v1 - (12 - k) = nd1; dsimp only [nd1]; omega
    have hnd0_eq : (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - (13 - k) = nd0 := by
      change mkD2 L v0 - (13 - k) = nd0; dsimp only [nd0]; omega
    by_cases hCaseA : v1 ∈ mkRv L v0 ∧ (T1 ∩ S0).Nonempty
    · -- Subcase A: {v0, v1} ∈ L_2 and T1 ∩ S0 nonempty → force {v1, v0} at earliest j_star!
      obtain ⟨hv1R0, hne_T1S0⟩ := hCaseA
      have hv0R1 : v0 ∈ mkRv L v1 := by
        simp only [mkRv, mem_filter, mem_univ, true_and] at hv1R0 ⊢
        rwa [Finset.pair_comm]
      have hex_j : ∃ j : ℕ, ∃ hj : j < nd1, (e1 ⟨j, hj⟩).1 ∈ S0 := by
        obtain ⟨c, hc⟩ := hne_T1S0
        obtain ⟨hcT1, hcS0⟩ := mem_inter.mp hc
        refine ⟨(e1.symm ⟨c, hcT1⟩).1, (e1.symm ⟨c, hcT1⟩).2, ?_⟩
        simpa using hcS0
      let j_nat := Nat.find hex_j
      have hj_spec := Nat.find_spec hex_j
      let j_star : Fin nd1 := ⟨j_nat, hj_spec.1⟩
      let c_star : Fin k := (e1 j_star).1
      have hcstar_T1 : c_star ∈ T1 := (e1 j_star).2
      have hcstar_S0 : c_star ∈ S0 := hj_spec.2
      have hv0_pre : ∀ j : Fin nd1, j.1 < j_star.1 → v0 ∈ mkU L c3 (e1 j).1 := fun j hlt => by
        by_contra hnot
        have hmemS0 : (e1 j).1 ∈ S0 := mem_filter.mpr ⟨mem_univ _, hnot⟩
        exact Nat.find_min hex_j hlt ⟨j.2, hmemS0⟩
      obtain ⟨w1, hw1_inj, hw1_mem, hw1_star⟩ := greedy_1v_edges_forced L c3 v1 T1 nd1 e1
        (fun j => by have := hcap1 j; omega) v0 j_star
        (mem_sdiff.mpr ⟨hv0R1, (mem_filter.mp hcstar_S0).2⟩) hv0_pre
      -- Pass 2A for v0 on S_rem = S0.erase c_star
      let S_rem := S0.erase c_star
      let nd0p := nd0 - 1
      have hbad2A := no_bad_subset_P2_pass2A L hsize hlin hcov hb4 hL3_12 hn4 hno34 hk c3 hc3 hsurj
        v0 v1 hv01 hP_eq hmax hv1R0 T1 hT1_sub hT1_card hT1_top c_star hcstar_T1 (mem_filter.mp hcstar_S0).2
      dsimp only at hbad2A
      obtain ⟨T0, hT0_sub, _, e0, hcap0, _, _⟩ := exists_top_nd_order S_rem
        (fun c => (mkRv L v0 \ mkU L c3 c).card - (if c ∈ T1 then 1 else 0)) 2 nd0p hbad2A.1 hbad2A.2
      let F0 : Fin k → Finset (Fin 13) := fun c =>
        if hc : c ∈ T1 then {v1, w1 (e1.symm ⟨c, hc⟩)} else {v1}
      have hcap0_F : ∀ j : Fin nd0p, j.1 + 1 ≤ (mkRv L v0 \ (mkU L c3 (e0 j).1 ∪ F0 (e0 j).1)).card := fun j => by
        have hc := hcap0 j
        have hsd : mkRv L v0 \ (mkU L c3 (e0 j).1 ∪ F0 (e0 j).1) =
            (mkRv L v0 \ mkU L c3 (e0 j).1) \ F0 (e0 j).1 := by
          ext z; simp only [mem_sdiff, mem_union, not_or]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
        rw [hsd]
        have hsp := card_sdiff_add_card_inter (mkRv L v0 \ mkU L c3 (e0 j).1) (F0 (e0 j).1)
        have hleF : ((mkRv L v0 \ mkU L c3 (e0 j).1) ∩ F0 (e0 j).1).card ≤ (F0 (e0 j).1).card :=
          card_le_card inter_subset_right
        dsimp only [F0] at hsp hleF ⊢
        by_cases h1 : (e0 j).1 ∈ T1
        · rw [dif_pos h1] at hsp hleF ⊢; rw [if_pos h1] at hc
          have h2 : ({v1, w1 (e1.symm ⟨(e0 j).1, h1⟩)} : Finset (Fin 13)).card ≤ 2 := card_le_two
          omega
        · rw [dif_neg h1] at hsp hleF ⊢; rw [if_neg h1] at hc
          rw [card_singleton] at hleF; omega
      obtain ⟨w0, hw0_inj, hw0_mem⟩ := greedy_1v_edges L c3 v0 T0 nd0p e0 F0 hcap0_F
      let N0 : Fin k → Finset Block13 := fun c =>
        (if h1 : c ∈ T1 then {({v1, w1 (e1.symm ⟨c, h1⟩)} : Block13)} else ∅) ∪
        (if h0 : c ∈ T0 then {({v0, w0 (e0.symm ⟨c, h0⟩)} : Block13)} else ∅)
      have hw0_not_v1 : ∀ j : Fin nd0p, w0 j ≠ v1 := fun j h => by
        have hnot := (mem_sdiff.mp (hw0_mem j)).2
        apply hnot; refine mem_union_right _ ?_
        dsimp only [F0]; split_ifs
        · rw [h]; exact mem_insert_self v1 _
        · rw [h]; exact mem_singleton_self v1
      refine ⟨2, by decide, xs, N0, hxs_cov, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c e he
        rcases mem_union.mp he with h1 | h0
        · split_ifs at h1 with hc1
          · rw [mem_singleton.mp h1]
            have hm := hw1_mem (e1.symm ⟨c, hc1⟩); simp only [Equiv.apply_symm_apply] at hm
            exact (pair_L2_and_disj L c3 v1 _ c (mem_filter.mp (hT1_sub hc1)).2 hm).1
          · exact absurd h1 (notMem_empty _)
        · split_ifs at h0 with hc0
          · rw [mem_singleton.mp h0]
            have hm := hw0_mem (e0.symm ⟨c, hc0⟩); simp only [Equiv.apply_symm_apply] at hm
            have hm' : w0 (e0.symm ⟨c, hc0⟩) ∈ mkRv L v0 \ mkU L c3 c :=
              mem_sdiff.mpr ⟨(mem_sdiff.mp hm).1, fun h => (mem_sdiff.mp hm).2 (mem_union_left _ h)⟩
            exact (pair_L2_and_disj L c3 v0 _ c (mem_filter.mp (mem_erase.mp (hT0_sub hc0)).2).2 hm').1
          · exact absurd h0 (notMem_empty _)
      · intro c e1' he1' e2' he2' hne
        have hdisj_pair : ∀ (hc1 : c ∈ T1) (hc0 : c ∈ T0),
            Disjoint ({v1, w1 (e1.symm ⟨c, hc1⟩)} : Block13) ({v0, w0 (e0.symm ⟨c, hc0⟩)} : Block13) := fun hc1 hc0 => by
          have hc_ne_star : c ≠ c_star := (mem_erase.mp (hT0_sub hc0)).1
          have hw1_ne_v0 : w1 (e1.symm ⟨c, hc1⟩) ≠ v0 := fun h => by
            have heq := hw1_inj (h.trans hw1_star.symm)
            have := congrArg (fun j : Fin nd1 => (e1 j).1) heq
            simp only [Equiv.apply_symm_apply] at this
            exact hc_ne_star this
          have hm0 := hw0_mem (e0.symm ⟨c, hc0⟩); simp only [Equiv.apply_symm_apply] at hm0
          have hnotF : w0 (e0.symm ⟨c, hc0⟩) ∉ F0 c := fun h => (mem_sdiff.mp hm0).2 (mem_union_right _ h)
          dsimp only [F0] at hnotF; rw [dif_pos hc1] at hnotF
          rw [Finset.disjoint_left]; intro z hz1 hz0
          rcases mem_insert.mp hz1 with hzv1 | hz1'
          · rw [hzv1] at hz0
            rcases mem_insert.mp hz0 with h | h
            · exact hv01 h.symm
            · exact hnotF (mem_singleton.mp h ▸ mem_insert_self v1 _)
          · rw [mem_singleton.mp hz1'] at hz0
            rcases mem_insert.mp hz0 with h | h
            · exact hw1_ne_v0 h
            · exact hnotF (mem_singleton.mp h ▸ mem_insert_of_mem (mem_singleton_self _))
        rcases mem_union.mp he1' with h1a | h0a <;> rcases mem_union.mp he2' with h1b | h0b
        · split_ifs at h1a h1b with hc1
          · exact absurd ((mem_singleton.mp h1a).trans (mem_singleton.mp h1b).symm) hne
          · exact absurd h1a (notMem_empty _)
        · split_ifs at h1a with hc1 <;> split_ifs at h0b with hc0
          · rw [mem_singleton.mp h1a, mem_singleton.mp h0b]; exact hdisj_pair hc1 hc0
          · exact absurd h0b (notMem_empty _)
          · exact absurd h1a (notMem_empty _)
          · exact absurd h1a (notMem_empty _)
        · split_ifs at h0a with hc0 <;> split_ifs at h1b with hc1
          · rw [mem_singleton.mp h0a, mem_singleton.mp h1b]; exact (hdisj_pair hc1 hc0).symm
          · exact absurd h1b (notMem_empty _)
          · exact absurd h0a (notMem_empty _)
          · exact absurd h0a (notMem_empty _)
        · split_ifs at h0a h0b with hc0
          · exact absurd ((mem_singleton.mp h0a).trans (mem_singleton.mp h0b).symm) hne
          · exact absurd h0a (notMem_empty _)
      · intro b e he
        rcases mem_union.mp he with h1 | h0
        · split_ifs at h1 with hc1
          · rw [mem_singleton.mp h1]
            have hm := hw1_mem (e1.symm ⟨c3 b, hc1⟩); simp only [Equiv.apply_symm_apply] at hm
            exact (pair_L2_and_disj L c3 v1 _ (c3 b) (mem_filter.mp (hT1_sub hc1)).2 hm).2.2 b rfl
          · exact absurd h1 (notMem_empty _)
        · split_ifs at h0 with hc0
          · rw [mem_singleton.mp h0]
            have hm := hw0_mem (e0.symm ⟨c3 b, hc0⟩); simp only [Equiv.apply_symm_apply] at hm
            have hm' : w0 (e0.symm ⟨c3 b, hc0⟩) ∈ mkRv L v0 \ mkU L c3 (c3 b) :=
              mem_sdiff.mpr ⟨(mem_sdiff.mp hm).1, fun h => (mem_sdiff.mp hm).2 (mem_union_left _ h)⟩
            exact (pair_L2_and_disj L c3 v0 _ (c3 b) (mem_filter.mp (mem_erase.mp (hT0_sub hc0)).2).2 hm').2.2 b rfl
          · exact absurd h0 (notMem_empty _)
      · intro c1 c2 hne
        rw [Finset.disjoint_left]; intro e he1 he2
        have hcross : ∀ (j1 : Fin nd1) (j0 : Fin nd0p),
            ({v1, w1 j1} : Block13) ≠ ({v0, w0 j0} : Block13) := fun j1 j0 heq => by
          have hv1in : v1 ∈ ({v0, w0 j0} : Block13) := heq ▸ mem_insert_self v1 _
          rcases mem_insert.mp hv1in with h | h
          · exact hv01 h.symm
          · exact hw0_not_v1 j0 (mem_singleton.mp h).symm
        rcases mem_union.mp he1 with h1a | h0a <;> rcases mem_union.mp he2 with h1b | h0b
        · split_ifs at h1a with hc1 <;> split_ifs at h1b with hc2
          · exact hne (congrArg Subtype.val (e1.symm.injective (hw1_inj (pair_eq_pair_left
              ((mem_singleton.mp h1a).symm.trans (mem_singleton.mp h1b))))))
          · exact notMem_empty _ h1b
          · exact notMem_empty _ h1a
          · exact notMem_empty _ h1a
        · split_ifs at h1a with hc1 <;> split_ifs at h0b with hc2
          · exact hcross _ _ ((mem_singleton.mp h1a).symm.trans (mem_singleton.mp h0b))
          · exact notMem_empty _ h0b
          · exact notMem_empty _ h1a
          · exact notMem_empty _ h1a
        · split_ifs at h0a with hc1 <;> split_ifs at h1b with hc2
          · exact hcross _ _ ((mem_singleton.mp h1b).symm.trans (mem_singleton.mp h0a))
          · exact notMem_empty _ h1b
          · exact notMem_empty _ h0a
          · exact notMem_empty _ h0a
        · split_ifs at h0a with hc1 <;> split_ifs at h0b with hc2
          · exact hne (congrArg Subtype.val (e0.symm.injective (hw0_inj (pair_eq_pair_left
              ((mem_singleton.mp h0a).symm.trans (mem_singleton.mp h0b))))))
          · exact notMem_empty _ h0b
          · exact notMem_empty _ h0a
          · exact notMem_empty _ h0a
      · change (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - (13 - k) ≤
          ((L.filter fun e => e.card = 2 ∧ v0 ∈ e) ∩ Finset.univ.biUnion N0).card
        rw [hnd0_eq]
        let E0 : Finset Block13 := insert ({v0, v1} : Block13)
          (Finset.univ.image fun j : Fin nd0p => ({v0, w0 j} : Block13))
        have hv1_notE : ({v0, v1} : Block13) ∉ Finset.univ.image (fun j : Fin nd0p => ({v0, w0 j} : Block13)) := by
          intro hm; obtain ⟨j, _, hj⟩ := mem_image.mp hm
          exact hw0_not_v1 j (pair_eq_pair_left hj)
        have hE0_card : E0.card = nd0p + 1 := by
          rw [card_insert_of_notMem hv1_notE,
              card_image_of_injective _ (fun a b h => hw0_inj (pair_eq_pair_left h)),
              card_univ, Fintype.card_fin]
        have hE0_sub : E0 ⊆ (L.filter fun e => e.card = 2 ∧ v0 ∈ e) ∩ Finset.univ.biUnion N0 := by
          intro e he
          rcases mem_insert.mp he with rfl | he'
          · refine mem_inter.mpr ⟨?_, mem_biUnion.mpr ⟨c_star, mem_univ _, ?_⟩⟩
            · have hm := (mem_filter.mp hv1R0).2
              exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, mem_insert_self v0 {v1}⟩
            · refine mem_union_left _ ?_
              rw [dif_pos hcstar_T1]; simp only [mem_singleton]
              have hsym : e1.symm ⟨c_star, hcstar_T1⟩ = j_star := by
                apply e1.injective; simp [c_star]
              rw [hsym, hw1_star, Finset.pair_comm]
          · obtain ⟨j, _, rfl⟩ := mem_image.mp he'
            have hm := hw0_mem j
            have hm' : w0 j ∈ mkRv L v0 \ mkU L c3 (e0 j).1 :=
              mem_sdiff.mpr ⟨(mem_sdiff.mp hm).1, fun h => (mem_sdiff.mp hm).2 (mem_union_left _ h)⟩
            refine mem_inter.mpr ⟨(pair_L2_and_disj L c3 v0 _ (e0 j).1
              (mem_filter.mp (mem_erase.mp (hT0_sub (e0 j).2)).2).2 hm').2.1, ?_⟩
            refine mem_biUnion.mpr ⟨(e0 j).1, mem_univ _, mem_union_right _ ?_⟩
            rw [dif_pos (e0 j).2]; simp
        have hle : nd0 ≤ E0.card := by dsimp only [nd0p] at hE0_card; omega
        exact hle.trans (card_le_card hE0_sub)
      · intro i hi
        have hi1 : i = ⟨1, by decide⟩ := by fin_cases i <;> first | exact absurd rfl hi | rfl
        subst hi1
        change (L.filter fun e => e.card = 2 ∧ v1 ∈ e).card - (12 - k) ≤
          ((L.filter fun e => e.card = 2 ∧ v1 ∈ e) ∩ Finset.univ.biUnion N0).card
        rw [hnd1_eq]
        let E1 : Finset Block13 := Finset.univ.image fun j : Fin nd1 => ({v1, w1 j} : Block13)
        have hE1_card : E1.card = nd1 := by
          rw [card_image_of_injective _ (fun a b h => hw1_inj (pair_eq_pair_left h)), card_univ, Fintype.card_fin]
        have hE1_sub : E1 ⊆ (L.filter fun e => e.card = 2 ∧ v1 ∈ e) ∩ Finset.univ.biUnion N0 := by
          intro e he; obtain ⟨j, _, rfl⟩ := mem_image.mp he
          refine mem_inter.mpr ⟨(pair_L2_and_disj L c3 v1 _ (e1 j).1 (mem_filter.mp (hT1_sub (e1 j).2)).2 (hw1_mem j)).2.1, ?_⟩
          refine mem_biUnion.mpr ⟨(e1 j).1, mem_univ _, mem_union_left _ ?_⟩
          rw [dif_pos (e1 j).2]; simp
        exact hE1_card ▸ card_le_card hE1_sub
    · -- Subcase B: ¬ (v1 ∈ mkRv L v0 ∧ (T1 ∩ S0).Nonempty)
      obtain ⟨w1, hw1_inj, hw1_mem⟩ := greedy_1v_edges L c3 v1 T1 nd1 e1 (fun _ => ∅)
        (fun j => by simp only [union_empty]; have := hcap1 j; omega)
      have hbad2B := no_bad_subset_uniform L hsize hlin hcov hb4 hL3_12 hn4 hno34 hk c3 hc3 hsurj
        hP_le2 v0 hv0P 2 nd0 (Or.inr rfl) (Or.inr (Or.inr ⟨rfl, rfl, hP2⟩))
      dsimp only at hbad2B
      obtain ⟨T0, hT0_sub, _, e0, hcap0, _, _⟩ := exists_top_nd_order S0
        (fun c => (mkRv L v0 \ mkU L c3 c).card) 2 nd0 hbad2B.1 hbad2B.2
      let F0 : Fin k → Finset (Fin 13) := fun c =>
        if hc : c ∈ T1 then {w1 (e1.symm ⟨c, hc⟩)} else {v1}
      have hcap0_F : ∀ j : Fin nd0, j.1 + 1 ≤ (mkRv L v0 \ (mkU L c3 (e0 j).1 ∪ F0 (e0 j).1)).card := fun j => by
        have hc := hcap0 j
        have hsd : mkRv L v0 \ (mkU L c3 (e0 j).1 ∪ F0 (e0 j).1) =
            (mkRv L v0 \ mkU L c3 (e0 j).1) \ F0 (e0 j).1 := by
          ext z; simp only [mem_sdiff, mem_union, not_or]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
        rw [hsd]
        have hsp := card_sdiff_add_card_inter (mkRv L v0 \ mkU L c3 (e0 j).1) (F0 (e0 j).1)
        have hleF : ((mkRv L v0 \ mkU L c3 (e0 j).1) ∩ F0 (e0 j).1).card ≤ (F0 (e0 j).1).card :=
          card_le_card inter_subset_right
        have hF1 : (F0 (e0 j).1).card = 1 := by dsimp only [F0]; split_ifs <;> exact card_singleton _
        omega
      obtain ⟨w0, hw0_inj, hw0_mem⟩ := greedy_1v_edges L c3 v0 T0 nd0 e0 F0 hcap0_F
      let N0 : Fin k → Finset Block13 := fun c =>
        (if h1 : c ∈ T1 then {({v1, w1 (e1.symm ⟨c, h1⟩)} : Block13)} else ∅) ∪
        (if h0 : c ∈ T0 then {({v0, w0 (e0.symm ⟨c, h0⟩)} : Block13)} else ∅)
      refine ⟨2, by decide, xs, N0, hxs_cov, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c e he
        rcases mem_union.mp he with h1 | h0
        · split_ifs at h1 with hc1
          · rw [mem_singleton.mp h1]
            have hm := hw1_mem (e1.symm ⟨c, hc1⟩); simp only [union_empty, Equiv.apply_symm_apply] at hm
            exact (pair_L2_and_disj L c3 v1 _ c (mem_filter.mp (hT1_sub hc1)).2 hm).1
          · exact absurd h1 (notMem_empty _)
        · split_ifs at h0 with hc0
          · rw [mem_singleton.mp h0]
            have hm := hw0_mem (e0.symm ⟨c, hc0⟩); simp only [Equiv.apply_symm_apply] at hm
            have hm' : w0 (e0.symm ⟨c, hc0⟩) ∈ mkRv L v0 \ mkU L c3 c :=
              mem_sdiff.mpr ⟨(mem_sdiff.mp hm).1, fun h => (mem_sdiff.mp hm).2 (mem_union_left _ h)⟩
            exact (pair_L2_and_disj L c3 v0 _ c (mem_filter.mp (hT0_sub hc0)).2 hm').1
          · exact absurd h0 (notMem_empty _)
      · intro c e1' he1' e2' he2' hne
        have hdisj_pair : ∀ (hc1 : c ∈ T1) (hc0 : c ∈ T0),
            Disjoint ({v1, w1 (e1.symm ⟨c, hc1⟩)} : Block13) ({v0, w0 (e0.symm ⟨c, hc0⟩)} : Block13) := fun hc1 hc0 => by
          have hv1_notR0 : v1 ∉ mkRv L v0 := fun h => hCaseA ⟨h, ⟨c, mem_inter.mpr ⟨hc1, hT0_sub hc0⟩⟩⟩
          have hv0_notR1 : v0 ∉ mkRv L v1 := fun h => hv1_notR0 (by
            simp only [mkRv, mem_filter, mem_univ, true_and] at h ⊢; rwa [Finset.pair_comm])
          have hm1 := hw1_mem (e1.symm ⟨c, hc1⟩); simp only [union_empty, Equiv.apply_symm_apply] at hm1
          have hm0 := hw0_mem (e0.symm ⟨c, hc0⟩); simp only [Equiv.apply_symm_apply] at hm0
          have hw1_ne_v0 : w1 (e1.symm ⟨c, hc1⟩) ≠ v0 := fun h => hv0_notR1 (h ▸ (mem_sdiff.mp hm1).1)
          have hw0_ne_v1 : w0 (e0.symm ⟨c, hc0⟩) ≠ v1 := fun h => hv1_notR0 (h ▸ (mem_sdiff.mp hm0).1)
          have hnotF : w0 (e0.symm ⟨c, hc0⟩) ∉ F0 c := fun h => (mem_sdiff.mp hm0).2 (mem_union_right _ h)
          dsimp only [F0] at hnotF; rw [dif_pos hc1] at hnotF
          rw [Finset.disjoint_left]; intro z hz1 hz0
          rcases mem_insert.mp hz1 with rfl | hz1'
          · rcases mem_insert.mp hz0 with h | h
            · exact hv01 h.symm
            · exact hw0_ne_v1 (mem_singleton.mp h).symm
          · rw [mem_singleton.mp hz1'] at hz0
            rcases mem_insert.mp hz0 with h | h
            · exact hw1_ne_v0 h
            · exact hnotF (mem_singleton.mp h ▸ mem_singleton_self _)
        rcases mem_union.mp he1' with h1a | h0a <;> rcases mem_union.mp he2' with h1b | h0b
        · split_ifs at h1a h1b with hc1
          · exact absurd ((mem_singleton.mp h1a).trans (mem_singleton.mp h1b).symm) hne
          · exact absurd h1a (notMem_empty _)
        · split_ifs at h1a with hc1 <;> split_ifs at h0b with hc0
          · rw [mem_singleton.mp h1a, mem_singleton.mp h0b]; exact hdisj_pair hc1 hc0
          · exact absurd h0b (notMem_empty _)
          · exact absurd h1a (notMem_empty _)
          · exact absurd h1a (notMem_empty _)
        · split_ifs at h0a with hc0 <;> split_ifs at h1b with hc1
          · rw [mem_singleton.mp h0a, mem_singleton.mp h1b]; exact (hdisj_pair hc1 hc0).symm
          · exact absurd h1b (notMem_empty _)
          · exact absurd h0a (notMem_empty _)
          · exact absurd h0a (notMem_empty _)
        · split_ifs at h0a h0b with hc0
          · exact absurd ((mem_singleton.mp h0a).trans (mem_singleton.mp h0b).symm) hne
          · exact absurd h0a (notMem_empty _)
      · intro b e he
        rcases mem_union.mp he with h1 | h0
        · split_ifs at h1 with hc1
          · rw [mem_singleton.mp h1]
            have hm := hw1_mem (e1.symm ⟨c3 b, hc1⟩); simp only [union_empty, Equiv.apply_symm_apply] at hm
            exact (pair_L2_and_disj L c3 v1 _ (c3 b) (mem_filter.mp (hT1_sub hc1)).2 hm).2.2 b rfl
          · exact absurd h1 (notMem_empty _)
        · split_ifs at h0 with hc0
          · rw [mem_singleton.mp h0]
            have hm := hw0_mem (e0.symm ⟨c3 b, hc0⟩); simp only [Equiv.apply_symm_apply] at hm
            have hm' : w0 (e0.symm ⟨c3 b, hc0⟩) ∈ mkRv L v0 \ mkU L c3 (c3 b) :=
              mem_sdiff.mpr ⟨(mem_sdiff.mp hm).1, fun h => (mem_sdiff.mp hm).2 (mem_union_left _ h)⟩
            exact (pair_L2_and_disj L c3 v0 _ (c3 b) (mem_filter.mp (hT0_sub hc0)).2 hm').2.2 b rfl
          · exact absurd h0 (notMem_empty _)
      · intro c1 c2 hne
        rw [Finset.disjoint_left]; intro e he1 he2
        have hcross : ∀ (j1 : Fin nd1) (j0 : Fin nd0),
            ({v1, w1 j1} : Block13) ≠ ({v0, w0 j0} : Block13) := fun j1 j0 heq => by
          have hv1in : v1 ∈ ({v0, w0 j0} : Block13) := heq ▸ mem_insert_self v1 _
          rcases mem_insert.mp hv1in with h | h
          · exact hv01 h.symm
          · have hw0v1 : w0 j0 = v1 := (mem_singleton.mp h).symm
            have hm0 := hw0_mem j0
            have hv1R0 : v1 ∈ mkRv L v0 := hw0v1 ▸ (mem_sdiff.mp hm0).1
            have hc2_notT1 : (e0 j0).1 ∉ T1 := fun h1 =>
              hCaseA ⟨hv1R0, ⟨(e0 j0).1, mem_inter.mpr ⟨h1, hT0_sub (e0 j0).2⟩⟩⟩
            have hnotF : w0 j0 ∉ F0 (e0 j0).1 := fun hf => (mem_sdiff.mp hm0).2 (mem_union_right _ hf)
            dsimp only [F0] at hnotF; rw [dif_neg hc2_notT1, hw0v1] at hnotF
            exact hnotF (mem_singleton_self v1)
        rcases mem_union.mp he1 with h1a | h0a <;> rcases mem_union.mp he2 with h1b | h0b
        · split_ifs at h1a with hc1 <;> split_ifs at h1b with hc2
          · exact hne (congrArg Subtype.val (e1.symm.injective (hw1_inj (pair_eq_pair_left
              ((mem_singleton.mp h1a).symm.trans (mem_singleton.mp h1b))))))
          · exact notMem_empty _ h1b
          · exact notMem_empty _ h1a
          · exact notMem_empty _ h1a
        · split_ifs at h1a with hc1 <;> split_ifs at h0b with hc2
          · exact hcross _ _ ((mem_singleton.mp h1a).symm.trans (mem_singleton.mp h0b))
          · exact notMem_empty _ h0b
          · exact notMem_empty _ h1a
          · exact notMem_empty _ h1a
        · split_ifs at h0a with hc1 <;> split_ifs at h1b with hc2
          · exact hcross _ _ ((mem_singleton.mp h1b).symm.trans (mem_singleton.mp h0a))
          · exact notMem_empty _ h1b
          · exact notMem_empty _ h0a
          · exact notMem_empty _ h0a
        · split_ifs at h0a with hc1 <;> split_ifs at h0b with hc2
          · exact hne (congrArg Subtype.val (e0.symm.injective (hw0_inj (pair_eq_pair_left
              ((mem_singleton.mp h0a).symm.trans (mem_singleton.mp h0b))))))
          · exact notMem_empty _ h0b
          · exact notMem_empty _ h0a
          · exact notMem_empty _ h0a
      · change (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - (13 - k) ≤
          ((L.filter fun e => e.card = 2 ∧ v0 ∈ e) ∩ Finset.univ.biUnion N0).card
        rw [hnd0_eq]
        let E0 : Finset Block13 := Finset.univ.image fun j : Fin nd0 => ({v0, w0 j} : Block13)
        have hE0_card : E0.card = nd0 := by
          rw [card_image_of_injective _ (fun a b h => hw0_inj (pair_eq_pair_left h)), card_univ, Fintype.card_fin]
        have hE0_sub : E0 ⊆ (L.filter fun e => e.card = 2 ∧ v0 ∈ e) ∩ Finset.univ.biUnion N0 := by
          intro e he; obtain ⟨j, _, rfl⟩ := mem_image.mp he
          have hm := hw0_mem j
          have hm' : w0 j ∈ mkRv L v0 \ mkU L c3 (e0 j).1 :=
            mem_sdiff.mpr ⟨(mem_sdiff.mp hm).1, fun h => (mem_sdiff.mp hm).2 (mem_union_left _ h)⟩
          refine mem_inter.mpr ⟨(pair_L2_and_disj L c3 v0 _ (e0 j).1 (mem_filter.mp (hT0_sub (e0 j).2)).2 hm').2.1, ?_⟩
          refine mem_biUnion.mpr ⟨(e0 j).1, mem_univ _, mem_union_right _ ?_⟩
          rw [dif_pos (e0 j).2]; simp
        exact hE0_card ▸ card_le_card hE0_sub
      · intro i hi
        have hi1 : i = ⟨1, by decide⟩ := by fin_cases i <;> first | exact absurd rfl hi | rfl
        subst hi1
        change (L.filter fun e => e.card = 2 ∧ v1 ∈ e).card - (12 - k) ≤
          ((L.filter fun e => e.card = 2 ∧ v1 ∈ e) ∩ Finset.univ.biUnion N0).card
        rw [hnd1_eq]
        let E1 : Finset Block13 := Finset.univ.image fun j : Fin nd1 => ({v1, w1 j} : Block13)
        have hE1_card : E1.card = nd1 := by
          rw [card_image_of_injective _ (fun a b h => hw1_inj (pair_eq_pair_left h)), card_univ, Fintype.card_fin]
        have hE1_sub : E1 ⊆ (L.filter fun e => e.card = 2 ∧ v1 ∈ e) ∩ Finset.univ.biUnion N0 := by
          intro e he; obtain ⟨j, _, rfl⟩ := mem_image.mp he
          have hm := hw1_mem j; simp only [union_empty] at hm
          refine mem_inter.mpr ⟨(pair_L2_and_disj L c3 v1 _ (e1 j).1 (mem_filter.mp (hT1_sub (e1 j).2)).2 hm).2.1, ?_⟩
          refine mem_biUnion.mpr ⟨(e1 j).1, mem_univ _, mem_union_left _ ?_⟩
          rw [dif_pos (e1 j).2]; simp
        exact hE1_card ▸ card_le_card hE1_sub

end E19H44H2R1
end


/- Section 4 scratch: `overload_bounds_L2`, `grid3x3_7col`, `no_over_k8`. -/

section
open Finset
open scoped Classical
open E19H44Core

namespace E19H44H2R1Sec4

private abbrev Block13 := Finset (Fin 13)
private abbrev mkL3 (L : Finset Block13) := L.filter fun b => 3 ≤ b.card
private abbrev mkL4 (L : Finset Block13) := L.filter fun b => b.card = 4
private abbrev mkD4 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 4 ∧ v ∈ b).card
private abbrev mkD3 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 3 ∧ v ∈ b).card
private abbrev mkD2 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 2 ∧ v ∈ b).card

private lemma sum_sub_lt_of_swap {k : ℕ} (hk12 : k ≤ 12) (r r' : Fin 13 → ℕ) (u z : Fin 13)
    (hu_over : 14 - k ≤ r u) (hz_le : r z < 13 - k)
    (hru : r' u = r u - 1) (hrz : r' z ≤ r z + 1)
    (hoth : ∀ v, v ≠ u → v ≠ z → r' v ≤ r v) :
    (∑ v : Fin 13, (r' v - (13 - k))) < ∑ v : Fin 13, (r v - (13 - k)) := by
  refine Finset.sum_lt_sum (fun v _ => ?_) ⟨u, mem_univ u, by omega⟩
  by_cases hvu : v = u
  · subst hvu; omega
  · by_cases hvz : v = z
    · subst hvz; omega
    · have := hoth v hvu hvz; omega

set_option maxHeartbeats 1200000 in
private lemma overload_bounds_L2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {k : ℕ} (hk12 : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 N : Fin k → Finset Block13)
    (P : Finset (Fin 13))
    (hVN :
      (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
      (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card))
    (hNmin : ∀ N' : Fin k → Finset Block13,
      ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧
       (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
       (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧
       (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
       (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤
         ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card)) →
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card - (13 - k))) +
        (78 - (Finset.univ.biUnion N).card) ≤
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card - (13 - k))) +
        (78 - (Finset.univ.biUnion N').card))
    {u : Fin 13}
    (hu_over : 14 - k ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card) :
    let rem := fun v : Fin 13 => ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
    let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
    let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let nbrU := Finset.univ.filter fun w : Fin 13 => ({u, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
    let BAD := (P ∪ Finset.univ.filter fun z : Fin 13 => 13 - k ≤ rem z).erase u
    nbrU.card = rem u ∧
    (∀ w ∈ nbrU, rem u + rem w + (2 * d4 u + d3 u) + (2 * d4 w + d3 w) ≤ 24 - k) ∧
    (∀ w ∈ nbrU, (rem u + k - 12 + (2 * d4 u + d3 u)) - (d4 w + d3 w) ≤ ((BAD.erase w).filter fun z => ({w, z} : Block13) ∈ L.filter fun e => e.card = 2).card) := by
  intro rem d4 d3 nbrU BAD
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩ := hVN
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  have hL2_card : L2.card ≤ 78 := by
    have hsub : L2 ⊆ (Finset.univ : Finset (Fin 13)).powersetCard 2 := fun e he =>
      mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp he).2⟩
    exact (card_le_card hsub).trans (by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide)
  have hnbrU_card : nbrU.card = rem u := by
    refine Finset.card_bij (fun w _ => ({u, w} : Block13))
      (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_) (fun e he => ?_)
    · obtain ⟨he2, hnu⟩ := mem_sdiff.mp (mem_filter.mp hw).2
      obtain ⟨heL, hec2⟩ := mem_filter.mp he2
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2, mem_insert_self u {w}⟩, hnu⟩
    · have hw1ne : w₁ ≠ u := by
        intro rfl
        have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw₁).2).1).2
        rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
      have hw1in : w₁ ∈ ({u, w₂} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
      rcases mem_insert.mp hw1in with h | h
      · exact absurd h hw1ne
      · exact mem_singleton.mp h
    · obtain ⟨he2u, hnu⟩ := mem_sdiff.mp he
      obtain ⟨heL, hec2, hue⟩ := mem_filter.mp he2u
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hec2
      rcases mem_insert.mp hue with rfl | hub
      · exact ⟨b, mem_filter.mpr ⟨mem_univ b, mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, card_pair hab⟩, hnu⟩⟩, rfl⟩
      · have hub' : u = b := mem_singleton.mp hub
        subst hub'
        refine ⟨a, mem_filter.mpr ⟨mem_univ a, mem_sdiff.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, ?_⟩⟩, Finset.pair_comm u a⟩
        · rwa [Finset.pair_comm]
        · exact card_pair hab.symm
        · rwa [Finset.pair_comm]
  have hfree_card : ∀ v : Fin 13,
      (Finset.univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card +
        d4 v + d3 v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = k := by
    intro v
    let freeC := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
    let Cb := Finset.univ.filter fun c : Fin k => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let Cm := Finset.univ.filter fun c : Fin k => ∃ e ∈ N c, v ∈ e
    have hdisj_bm : Disjoint Cb Cm := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc1).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc2).2
      exact Finset.disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hpart : freeC.card + Cb.card + Cm.card = k := by
      have hu : freeC ∪ (Cb ∪ Cm) = Finset.univ := by
        ext c
        simp only [freeC, Cb, Cm, mem_union, mem_filter, mem_univ, true_and]
        by_cases h1 : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
        · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl h1)⟩
        · by_cases h2 : ∃ e ∈ N c, v ∈ e
          · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr h2)⟩
          · exact ⟨fun _ => trivial, fun _ => Or.inl ⟨fun A hA hvA => h1 ⟨A, hA, hvA⟩, fun e he hve => h2 ⟨e, he, hve⟩⟩⟩
      have hd1 : Disjoint freeC (Cb ∪ Cm) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        obtain ⟨hnb, hne⟩ := (mem_filter.mp hc1).2
        rcases mem_union.mp hc2 with h | h
        · obtain ⟨A, hA, hvA⟩ := (mem_filter.mp h).2; exact hnb A hA hvA
        · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h).2; exact hne e heN hve
      have hcard := congrArg Finset.card hu
      rw [card_union_of_disjoint hd1, card_union_of_disjoint hdisj_bm, card_univ, Fintype.card_fin] at hcard
      omega
    have hCb_eq : Cb.card = d4 v + d3 v := by
      let Bv := L3.filter fun b => v ∈ b
      have hbij : Bv.card = Cb.card := by
        refine Finset.card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
          (fun b hb => mem_filter.mpr ⟨mem_univ _, ⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩)
          (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun c hc => ?_)
        · by_contra hne
          exact hc3 ⟨b₁, (mem_filter.mp hb₁).1⟩ ⟨b₂, (mem_filter.mp hb₂).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb₁).2, (mem_filter.mp hb₂).2⟩⟩ heq
        · obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩
      rw [← hbij]
      have hsplit : Bv = (L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
        ext b; simp only [Bv, L3, mem_filter, mem_union]
        constructor
        · rintro ⟨⟨hbL, hb3⟩, hvb⟩
          have hb4' := hb4 b hbL
          by_cases h4 : b.card = 4
          · exact Or.inl ⟨hbL, h4, hvb⟩
          · exact Or.inr ⟨hbL, by omega, hvb⟩
        · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩)
          · exact ⟨⟨hbL, by omega⟩, hvb⟩
          · exact ⟨⟨hbL, by omega⟩, hvb⟩
      have hd34 : Disjoint (L.filter fun b => b.card = 4 ∧ v ∈ b) (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
        rw [Finset.disjoint_left]; intro b h4 h3
        have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
      rw [hsplit, card_union_of_disjoint hd34]
    have hCm_eq : Cm.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N
      have hex : ∀ c ∈ Cm, ∃ e ∈ Ev, e ∈ N c := by
        intro c hc
        obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
        obtain ⟨heL, he2⟩ := mem_filter.mp (hN_sub c heN)
        exact ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨heL, he2, hve⟩, mem_biUnion.mpr ⟨c, mem_univ c, heN⟩⟩, heN⟩
      choose fe hfeEv hfeN using hex
      refine Finset.card_bij (fun c hc => fe c hc) (fun c hc => hfeEv c hc)
        (fun c₁ hc₁ c₂ hc₂ heq => ?_) (fun e he => ?_)
      · by_contra hne
        exact Finset.disjoint_left.mp (hN_pdisj c₁ c₂ hne) (hfeN c₁ hc₁) (heq ▸ hfeN c₂ hc₂)
      · obtain ⟨he2v, heU⟩ := mem_inter.mp he
        obtain ⟨c, _, heN⟩ := mem_biUnion.mp heU
        have hcCm : c ∈ Cm := mem_filter.mpr ⟨mem_univ c, e, heN, (mem_filter.mp he2v).2.2⟩
        refine ⟨c, hcCm, ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hN_match c _ (hfeN c hcCm) e heN hne)
          (mem_filter.mp (mem_inter.mp (hfeEv c hcCm)).1).2.2
          (mem_filter.mp he2v).2.2
    have hfc_eq : freeC.card = (Finset.univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card := rfl
    omega
  have hno_common_free : ∀ w ∈ nbrU, ∀ c : Fin k,
      ¬ ((∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ f ∈ N c, u ∉ f) ∧
         (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ f ∈ N c, w ∉ f)) := by
    intro w hw c0 ⟨hnuB, hnuN, hnwB, hnwN⟩
    obtain ⟨he2, henu⟩ := mem_sdiff.mp (mem_filter.mp hw).2
    let N' : Fin k → Finset Block13 := fun c => if c = c0 then insert {u, w} (N c0) else N c
    have hbiU' : Finset.univ.biUnion N' = insert {u, w} (Finset.univ.biUnion N) := by
      ext f; simp only [mem_biUnion, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨c, hc⟩
        by_cases hcc0 : c = c0
        · subst hcc0
          have hc' : f ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using hc
          rcases mem_insert.mp hc' with rfl | hf
          · exact Or.inl rfl
          · exact Or.inr ⟨c, hf⟩
        · exact Or.inr ⟨c, by simpa only [N', if_neg hcc0] using hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by simp only [N', if_pos rfl, mem_insert, true_or]⟩
        · refine ⟨c, ?_⟩
          by_cases hcc0 : c = c0
          · subst hcc0; simp only [N', if_pos rfl]; exact mem_insert_of_mem hc
          · simp only [N', if_neg hcc0]; exact hc
    have hV' :
      (∀ c, N' c ⊆ L2) ∧
      (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑L3, ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
      (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c; by_cases h : c = c0
        · subst h; simp only [N', if_pos rfl]; exact insert_subset he2 (hN_sub c)
        · simp only [N', if_neg h]; exact hN_sub c
      · intro c e₁ he₁ e₂ he₂ hne
        by_cases h : c = c0
        · subst h
          have he₁' : e₁ ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using he₁
          have he₂' : e₂ ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using he₂
          rcases mem_insert.mp he₁' with rfl | h1 <;> rcases mem_insert.mp he₂' with rfl | h2
          · exact absurd rfl hne
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            rcases mem_insert.mp hz1 with rfl | hz1
            · exact hnuN e₂ h2 hz2
            · rw [mem_singleton.mp hz1] at hz2; exact hnwN e₂ h2 hz2
          · rw [Finset.disjoint_right]; intro z hz2 hz1
            rcases mem_insert.mp hz2 with rfl | hz2
            · exact hnuN e₁ h1 hz1
            · rw [mem_singleton.mp hz2] at hz1; exact hnwN e₁ h1 hz1
          · exact hN_match c e₁ h1 e₂ h2 hne
        · exact hN_match c e₁ (by simpa only [N', if_neg h] using he₁)
            e₂ (by simpa only [N', if_neg h] using he₂) hne
      · intro A f hf
        by_cases h : c3 A = c0
        · have hf' : f ∈ insert ({u, w} : Block13) (N c0) := by
            simpa only [N', h, if_pos rfl] using hf
          rcases mem_insert.mp hf' with rfl | hf1
          · rw [Finset.disjoint_right]; intro z hz hza
            rcases mem_insert.mp hz with rfl | hz
            · exact hnuB A h hza
            · rw [mem_singleton.mp hz] at hza; exact hnwB A h hza
          · exact hN_disjB A f (h.symm ▸ hf1)
        · exact hN_disjB A f (by simpa only [N', if_neg h] using hf)
      · intro c₁ c₂ hne
        by_cases h1 : c₁ = c0 <;> by_cases h2 : c₂ = c0
        · exfalso; exact hne (h1.trans h2.symm)
        · subst h1; simp only [N', if_pos rfl, if_neg h2, Finset.disjoint_insert_left]
          exact ⟨fun hm => henu (mem_biUnion.mpr ⟨c₂, mem_univ _, hm⟩), hN_pdisj c₁ c₂ hne⟩
        · subst h2; simp only [N', if_neg h1, if_pos rfl, Finset.disjoint_insert_right]
          exact ⟨fun hm => henu (mem_biUnion.mpr ⟨c₁, mem_univ _, hm⟩), hN_pdisj c₁ c₂ hne⟩
        · simp only [N', if_neg h1, if_neg h2]; exact hN_pdisj c₁ c₂ hne
      · intro v hvP
        exact (card_le_card (Finset.sdiff_subset_sdiff Subset.rfl (by rw [hbiU']; exact subset_insert _ _))).trans (hN_P v hvP)
    have hPhi_le : (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card - (13 - k))) ≤
        ∑ v : Fin 13, (rem v - (13 - k)) := by
      refine sum_le_sum fun v _ => ?_
      have h1 : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤ rem v :=
        card_le_card (Finset.sdiff_subset_sdiff Subset.rfl (by rw [hbiU']; exact subset_insert _ _))
      omega
    have hcard' : (Finset.univ.biUnion N').card = (Finset.univ.biUnion N).card + 1 := by
      rw [hbiU', card_insert_of_notMem henu]
    have hbiU_lt : (Finset.univ.biUnion N).card < 78 := by
      have hsub : insert {u, w} (Finset.univ.biUnion N) ⊆ L2 :=
        insert_subset he2 (fun f hf => by obtain ⟨c, _, hc⟩ := mem_biUnion.mp hf; exact hN_sub c hc)
      have := card_le_card hsub; rw [card_insert_of_notMem henu] at this; omega
    have hmin' := hNmin N' hV'
    have hsum_eq : (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card - (13 - k))) =
        ∑ v : Fin 13, (rem v - (13 - k)) := Finset.sum_congr rfl fun _ _ => rfl
    rw [hsum_eq, hcard'] at hmin'
    omega
  have hmax_ineq : ∀ w ∈ nbrU, rem u + rem w + (2 * d4 u + d3 u) + (2 * d4 w + d3 w) ≤ 24 - k := by
    intro w hw
    let freeU := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ f ∈ N c, u ∉ f)
    let freeW := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ f ∈ N c, w ∉ f)
    have hdisj : Disjoint freeU freeW := by
      rw [Finset.disjoint_left]
      intro c hcu hcw
      obtain ⟨h1, h2⟩ := (mem_filter.mp hcu).2
      obtain ⟨h3, h4⟩ := (mem_filter.mp hcw).2
      exact hno_common_free w hw c ⟨h1, h2, h3, h4⟩
    have hsum_le : freeU.card + freeW.card ≤ k := by
      rw [← card_union_of_disjoint hdisj]
      calc (freeU ∪ freeW).card ≤ (Finset.univ : Finset (Fin k)).card := card_le_card (subset_univ _)
        _ = k := by simp
    have hfu : freeU.card + d4 u + d3 u +
        ((L.filter fun b => b.card = 2 ∧ u ∈ b) ∩ Finset.univ.biUnion N).card = k := hfree_card u
    have hfw : freeW.card + d4 w + d3 w +
        ((L.filter fun b => b.card = 2 ∧ w ∈ b) ∩ Finset.univ.biUnion N).card = k := hfree_card w
    have h12u := deg_eq_12_gen L hsize hlin hcov hb4 u
    have h12w := deg_eq_12_gen L hsize hlin hcov hb4 w
    have hru : rem u + ((L.filter fun b => b.card = 2 ∧ u ∈ b) ∩ Finset.univ.biUnion N).card =
        (L.filter fun b => b.card = 2 ∧ u ∈ b).card := card_sdiff_add_card_inter _ _
    have hrw : rem w + ((L.filter fun b => b.card = 2 ∧ w ∈ b) ∩ Finset.univ.biUnion N).card =
        (L.filter fun b => b.card = 2 ∧ w ∈ b).card := card_sdiff_add_card_inter _ _
    change (L.filter fun b => b.card = 2 ∧ u ∈ b).card + 3 * d4 u + 2 * d3 u = 12 at h12u
    change (L.filter fun b => b.card = 2 ∧ w ∈ b).card + 3 * d4 w + 2 * d3 w = 12 at h12w
    omega
  have hswap_ineq : ∀ w ∈ nbrU, (rem u + k - 12 + (2 * d4 u + d3 u)) - (d4 w + d3 w) ≤ ((BAD.erase w).filter fun z => ({w, z} : Block13) ∈ L.filter fun e => e.card = 2).card := by
    intro w hw
    obtain ⟨he2, henu⟩ := mem_sdiff.mp (mem_filter.mp hw).2
    have huw : u ≠ w := by
      intro rfl
      have h2 := (mem_filter.mp he2).2
      rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
    let freeU := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ f ∈ N c, u ∉ f)
    let Cw := freeU.filter fun c : Fin k => ∀ A : ↑L3, c3 A = c → w ∉ A.1
    have hfreeU_val : freeU.card = rem u + k - 12 + (2 * d4 u + d3 u) := by
      have hfu : freeU.card + d4 u + d3 u +
          ((L.filter fun b => b.card = 2 ∧ u ∈ b) ∩ Finset.univ.biUnion N).card = k := hfree_card u
      have h12u := deg_eq_12_gen L hsize hlin hcov hb4 u
      change (L.filter fun b => b.card = 2 ∧ u ∈ b).card + 3 * d4 u + 2 * d3 u = 12 at h12u
      have hru : rem u + ((L.filter fun b => b.card = 2 ∧ u ∈ b) ∩ Finset.univ.biUnion N).card =
          (L.filter fun b => b.card = 2 ∧ u ∈ b).card := card_sdiff_add_card_inter _ _
      have hu_over' : 14 - k ≤ rem u := hu_over
      omega
    have hCw_ge : freeU.card - (d4 w + d3 w) ≤ Cw.card := by
      let Cbad := freeU.filter fun c : Fin k => ∃ A : ↑L3, c3 A = c ∧ w ∈ A.1
      have hsplit : Cw.card + Cbad.card = freeU.card := by
        have h1 := card_filter_add_card_filter_not (s := freeU) (fun c : Fin k => ∀ A : ↑L3, c3 A = c → w ∉ A.1)
        have h2 : freeU.filter (fun c : Fin k => ¬ ∀ A : ↑L3, c3 A = c → w ∉ A.1) = Cbad := by
          ext c; simp only [Cbad, mem_filter, not_forall, Classical.not_not]
          exact ⟨fun ⟨hc, A, hA, hw⟩ => ⟨hc, A, hA, hw⟩, fun ⟨hc, A, hA, hw⟩ => ⟨hc, A, hA, hw⟩⟩
        rw [← h2]; exact h1
      have hCbad_le : Cbad.card ≤ d4 w + d3 w := by
        let Bw := L3.filter fun b => w ∈ b
        have hBw_eq : Bw.card = d4 w + d3 w := by
          have hsp : Bw = (L.filter fun b => b.card = 4 ∧ w ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ w ∈ b) := by
            ext b; simp only [Bw, L3, mem_filter, mem_union]
            constructor
            · rintro ⟨⟨hbL, hb3⟩, hwb⟩
              have hb4' := hb4 b hbL
              by_cases h4 : b.card = 4
              · exact Or.inl ⟨hbL, h4, hwb⟩
              · exact Or.inr ⟨hbL, by omega, hwb⟩
            · rintro (⟨hbL, h4, hwb⟩ | ⟨hbL, h3, hwb⟩)
              · exact ⟨⟨hbL, by omega⟩, hwb⟩
              · exact ⟨⟨hbL, by omega⟩, hwb⟩
          have hd34 : Disjoint (L.filter fun b => b.card = 4 ∧ w ∈ b) (L.filter fun b => b.card = 3 ∧ w ∈ b) := by
            rw [Finset.disjoint_left]; intro b h4 h3
            have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
          rw [hsp, card_union_of_disjoint hd34]
        rw [← hBw_eq]
        have hex : ∀ c ∈ Cbad, ∃ b ∈ Bw, ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c := by
          intro c hc
          obtain ⟨A, hA, hwA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hwA⟩, A.2, hA⟩
        choose fb hfbBw hfb3 hfbC using hex
        have hinj : Set.InjOn (fun c => if h : c ∈ Cbad then fb c h else ∅) (Cbad : Set (Fin k)) := by
          intro c₁ hc₁ c₂ hc₂ heq
          simp only [mem_coe] at hc₁ hc₂
          simp only [dif_pos hc₁, dif_pos hc₂] at heq
          rw [← hfbC c₁ hc₁, ← hfbC c₂ hc₂]
          congr 1; exact Subtype.ext heq
        exact Finset.card_le_card_of_injOn _ (fun c hc => by
          change (if h : c ∈ Cbad then fb c h else ∅) ∈ Bw
          rw [dif_pos (mem_coe.mp hc)]; exact hfbBw c (mem_coe.mp hc)) hinj
      omega
    have hex_z : ∀ c ∈ Cw, ∃ z ∈ BAD.erase w, ({w, z} : Block13) ∈ N c := by
      intro c hc
      obtain ⟨hcu, hnwB⟩ := mem_filter.mp hc
      obtain ⟨hnuB, hnuN⟩ := (mem_filter.mp hcu).2
      have hex_e : ∃ e ∈ N c, w ∈ e := by
        by_contra hno
        exact hno_common_free w hw c ⟨hnuB, hnuN, hnwB, fun f hf hwf => hno ⟨f, hf, hwf⟩⟩
      obtain ⟨e, heN, hwe⟩ := hex_e
      have he2c : e.card = 2 := (mem_filter.mp (hN_sub c heN)).2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2c
      have hex_pair : ∃ z : Fin 13, z ≠ w ∧ ({w, z} : Block13) ∈ N c := by
        rcases mem_insert.mp hwe with rfl | hwb
        · exact ⟨b, hab.symm, heN⟩
        · have hwb' : w = b := mem_singleton.mp hwb
          subst hwb'
          exact ⟨a, hab, by rwa [Finset.pair_comm]⟩
      obtain ⟨z, hzw, hwzN⟩ := hex_pair
      have hzu : z ≠ u := fun h => hnuN {w, z} hwzN (h ▸ mem_insert_of_mem (mem_singleton_self z))
      refine ⟨z, mem_erase.mpr ⟨hzw, mem_erase.mpr ⟨hzu, ?_⟩⟩, hwzN⟩
      by_contra hnot
      rw [mem_union, mem_filter] at hnot
      have hzP : z ∉ P := fun h => hnot (Or.inl h)
      have hz_rem : rem z < 13 - k := by
        by_contra hge
        exact hnot (Or.inr ⟨mem_univ z, by omega⟩)
      let N' : Fin k → Finset Block13 := fun c' =>
        if c' = c then insert {u, w} ((N c).erase {w, z}) else N c'
      have hne_edges : ({u, w} : Block13) ≠ {w, z} := fun h =>
        henu (mem_biUnion.mpr ⟨c, mem_univ c, h ▸ hwzN⟩)
      have hbiU' : Finset.univ.biUnion N' = insert {u, w} ((Finset.univ.biUnion N).erase {w, z}) := by
        ext f
        simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_erase]
        constructor
        · rintro ⟨c', hc'⟩
          by_cases hcc' : c' = c
          · subst hcc'
            have hc'' : f ∈ insert ({u, w} : Block13) ((N c').erase {w, z}) := by
              simpa only [N', if_pos rfl] using hc'
            rcases mem_insert.mp hc'' with rfl | hf1
            · exact Or.inl rfl
            · obtain ⟨hnef, hfN⟩ := mem_erase.mp hf1
              exact Or.inr ⟨hnef, c', hfN⟩
          · have hc'' : f ∈ N c' := by simpa only [N', if_neg hcc'] using hc'
            have hnef : f ≠ {w, z} := fun h =>
              Finset.disjoint_left.mp (hN_pdisj c' c hcc') hc'' (h ▸ hwzN)
            exact Or.inr ⟨hnef, c', hc''⟩
        · rintro (rfl | ⟨hnef, c', hc'⟩)
          · exact ⟨c, by simp only [N', if_pos rfl, mem_insert, true_or]⟩
          · refine ⟨c', ?_⟩
            by_cases hcc' : c' = c
            · subst hcc'; simp only [N', if_pos rfl]
              exact mem_insert_of_mem (mem_erase.mpr ⟨hnef, hc'⟩)
            · simp only [N', if_neg hcc']; exact hc'
      have hV' :
        (∀ c', N' c' ⊆ L2) ∧
        (∀ c', ∀ e₁ ∈ N' c', ∀ e₂ ∈ N' c', e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A : ↑L3, ∀ f ∈ N' (c3 A), Disjoint A.1 f) ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
        (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro c'
          by_cases hcc' : c' = c
          · subst hcc'; simp only [N', if_pos rfl]
            exact insert_subset he2 ((erase_subset _ _).trans (hN_sub c'))
          · simp only [N', if_neg hcc']; exact hN_sub c'
        · intro c' e₁ he₁ e₂ he₂ hne
          by_cases hcc' : c' = c
          · subst hcc'
            have he₁' : e₁ ∈ insert ({u, w} : Block13) ((N c').erase {w, z}) := by
              simpa only [N', if_pos rfl] using he₁
            have he₂' : e₂ ∈ insert ({u, w} : Block13) ((N c').erase {w, z}) := by
              simpa only [N', if_pos rfl] using he₂
            rcases mem_insert.mp he₁' with rfl | h1' <;> rcases mem_insert.mp he₂' with rfl | h2'
            · exact absurd rfl hne
            · obtain ⟨hne2, h2⟩ := mem_erase.mp h2'
              rw [Finset.disjoint_left]; intro y hy1 hy2
              rcases mem_insert.mp hy1 with rfl | hy1
              · exact hnuN e₂ h2 hy2
              · rw [mem_singleton.mp hy1] at hy2
                exact Finset.disjoint_left.mp (hN_match c' e₂ h2 {w, z} hwzN hne2) hy2 (mem_insert_self w {z})
            · obtain ⟨hne1, h1⟩ := mem_erase.mp h1'
              rw [Finset.disjoint_right]; intro y hy2 hy1
              rcases mem_insert.mp hy2 with rfl | hy2
              · exact hnuN e₁ h1 hy1
              · rw [mem_singleton.mp hy2] at hy1
                exact Finset.disjoint_left.mp (hN_match c' e₁ h1 {w, z} hwzN hne1) hy1 (mem_insert_self w {z})
            · exact hN_match c' e₁ (mem_erase.mp h1').2 e₂ (mem_erase.mp h2').2 hne
          · exact hN_match c' e₁ (by simpa only [N', if_neg hcc'] using he₁)
              e₂ (by simpa only [N', if_neg hcc'] using he₂) hne
        · intro A f hf
          by_cases hcc' : c3 A = c
          · have hf' : f ∈ insert ({u, w} : Block13) ((N c).erase {w, z}) := by
              simpa only [N', hcc', if_pos rfl] using hf
            rcases mem_insert.mp hf' with rfl | hf1
            · rw [Finset.disjoint_right]; intro y hy hya
              rcases mem_insert.mp hy with rfl | hy
              · exact hnuB A hcc' hya
              · rw [mem_singleton.mp hy] at hya; exact hnwB A hcc' hya
            · exact hN_disjB A f (hcc'.symm ▸ (mem_erase.mp hf1).2)
          · exact hN_disjB A f (by simpa only [N', if_neg hcc'] using hf)
        · intro c₁ c₂ hne
          by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c
          · exfalso; exact hne (h1.trans h2.symm)
          · subst h1; simp only [N', if_pos rfl, if_neg h2, Finset.disjoint_insert_left]
            exact ⟨fun hm => henu (mem_biUnion.mpr ⟨c₂, mem_univ _, hm⟩),
              (hN_pdisj c₁ c₂ hne).mono_left (erase_subset _ _)⟩
          · subst h2; simp only [N', if_neg h1, if_pos rfl, Finset.disjoint_insert_right]
            exact ⟨fun hm => henu (mem_biUnion.mpr ⟨c₁, mem_univ _, hm⟩),
              (hN_pdisj c₁ c₂ hne).mono_right (erase_subset _ _)⟩
          · simp only [N', if_neg h1, if_neg h2]; exact hN_pdisj c₁ c₂ hne
        · intro v hvP
          have hvz : v ≠ z := fun h => hzP (h ▸ hvP)
          have hrem_le' : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤ rem v := by
            by_cases hvw : v = w
            · subst hvw
              let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
              have h1 : (Ev \ Finset.univ.biUnion N') = insert {v, z} ((Ev \ Finset.univ.biUnion N).erase {u, v}) := by
                ext f; rw [hbiU']
                simp only [Ev, mem_sdiff, mem_insert, mem_erase, mem_filter]
                by_cases hfuw : f = {u, v}
                · subst hfuw; simp [hne_edges]
                · by_cases hfwz : f = {v, z}
                  · subst hfwz
                    have hL2wz := mem_filter.mp (hN_sub c hwzN)
                    have hinU : ({v, z} : Block13) ∈ Finset.univ.biUnion N := mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩
                    simp [hL2wz.1, hL2wz.2, hne_edges.symm, hinU]
                  · simp [hfuw, hfwz]
              have huw_in : ({u, v} : Block13) ∈ Ev \ Finset.univ.biUnion N :=
                mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he2).1, (mem_filter.mp he2).2,
                  mem_insert_of_mem (mem_singleton_self v)⟩, henu⟩
              have hwz_not : ({v, z} : Block13) ∉ (Ev \ Finset.univ.biUnion N).erase {u, v} := fun h =>
                (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩)
              change (Ev \ Finset.univ.biUnion N').card ≤ (Ev \ Finset.univ.biUnion N).card
              rw [h1, card_insert_of_notMem hwz_not, card_erase_of_mem huw_in]
              have hpos : 0 < (Ev \ Finset.univ.biUnion N).card := Finset.card_pos.mpr ⟨{u, v}, huw_in⟩
              omega
            · refine card_le_card fun f hf => ?_
              obtain ⟨hfEv, hfnU'⟩ := mem_sdiff.mp hf
              refine mem_sdiff.mpr ⟨hfEv, fun hfU => hfnU' ?_⟩
              rw [hbiU']; refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hfU⟩)
              intro rfl
              rcases mem_insert.mp (mem_filter.mp hfEv).2.2 with h | h
              · exact hvw h
              · exact hvz (mem_singleton.mp h)
          exact hrem_le'.trans (hN_P v hvP)
      have hcard_biU' : (Finset.univ.biUnion N').card = (Finset.univ.biUnion N).card := by
        rw [hbiU', card_insert_of_notMem (fun h => henu (mem_erase.mp h).2),
            card_erase_of_mem (mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩)]
        have hpos : 0 < (Finset.univ.biUnion N).card :=
          Finset.card_pos.mpr ⟨{w, z}, mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩⟩
        omega
      let rem' := fun v : Fin 13 => ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card
      have hrem'_u : rem' u = rem u - 1 := by
        let Eu := L.filter fun e => e.card = 2 ∧ u ∈ e
        have heq : Eu \ Finset.univ.biUnion N' = (Eu \ Finset.univ.biUnion N).erase {u, w} := by
          ext f; rw [hbiU']
          simp only [Eu, mem_sdiff, mem_insert, mem_erase, mem_filter]
          by_cases hfuw : f = {u, w}
          · subst hfuw; simp
          · by_cases hfwz : f = {w, z}
            · subst hfwz
              have hun : u ∉ ({w, z} : Block13) := fun h => by
                rcases mem_insert.mp h with h1 | h2
                · exact huw h1
                · exact hzu (mem_singleton.mp h2).symm
              simp [hfuw, hun]
            · simp [hfuw, hfwz]
        have huw_in : ({u, w} : Block13) ∈ Eu \ Finset.univ.biUnion N :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he2).1, (mem_filter.mp he2).2,
            mem_insert_self u {w}⟩, henu⟩
        change (Eu \ Finset.univ.biUnion N').card = _
        rw [heq, card_erase_of_mem huw_in]
      have hrem'_z : rem' z ≤ rem z + 1 := by
        let Ez := L.filter fun e => e.card = 2 ∧ z ∈ e
        have hsub : Ez \ Finset.univ.biUnion N' ⊆ insert {w, z} (Ez \ Finset.univ.biUnion N) := by
          intro f hf
          obtain ⟨hfEz, hfnU'⟩ := mem_sdiff.mp hf
          by_cases hfwz : f = {w, z}
          · exact hfwz ▸ mem_insert_self _ _
          · refine mem_insert_of_mem (mem_sdiff.mpr ⟨hfEz, fun hfU => hfnU' ?_⟩)
            rw [hbiU']; exact mem_insert_of_mem (mem_erase.mpr ⟨hfwz, hfU⟩)
        exact (card_le_card hsub).trans (card_insert_le _ _)
      have hrem'_other : ∀ v : Fin 13, v ≠ u → v ≠ z → rem' v ≤ rem v := by
        intro v hvu hvz
        by_cases hvw : v = w
        · subst hvw
          let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
          have h1 : (Ev \ Finset.univ.biUnion N') = insert {v, z} ((Ev \ Finset.univ.biUnion N).erase {u, v}) := by
            ext f; rw [hbiU']
            simp only [Ev, mem_sdiff, mem_insert, mem_erase, mem_filter]
            by_cases hfuw : f = {u, v}
            · subst hfuw; simp [hne_edges]
            · by_cases hfwz : f = {v, z}
              · subst hfwz
                have hL2wz := mem_filter.mp (hN_sub c hwzN)
                have hinU : ({v, z} : Block13) ∈ Finset.univ.biUnion N := mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩
                simp [hL2wz.1, hL2wz.2, hne_edges.symm, hinU]
              · simp [hfuw, hfwz]
          have huw_in : ({u, v} : Block13) ∈ Ev \ Finset.univ.biUnion N :=
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he2).1, (mem_filter.mp he2).2,
              mem_insert_of_mem (mem_singleton_self v)⟩, henu⟩
          have hwz_not : ({v, z} : Block13) ∉ (Ev \ Finset.univ.biUnion N).erase {u, v} := fun h =>
            (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_biUnion.mpr ⟨c, mem_univ c, hwzN⟩)
          change (Ev \ Finset.univ.biUnion N').card ≤ (Ev \ Finset.univ.biUnion N).card
          rw [h1, card_insert_of_notMem hwz_not, card_erase_of_mem huw_in]
          have hpos : 0 < (Ev \ Finset.univ.biUnion N).card := Finset.card_pos.mpr ⟨{u, v}, huw_in⟩
          omega
        · refine card_le_card fun f hf => ?_
          obtain ⟨hfEv, hfnU'⟩ := mem_sdiff.mp hf
          refine mem_sdiff.mpr ⟨hfEv, fun hfU => hfnU' ?_⟩
          rw [hbiU']; refine mem_insert_of_mem (mem_erase.mpr ⟨?_, hfU⟩)
          intro rfl
          rcases mem_insert.mp (mem_filter.mp hfEv).2.2 with h | h
          · exact hvw h
          · exact hvz (mem_singleton.mp h)
      have hu_over' : 14 - k ≤ rem u := hu_over
      have hPhi_lt : (∑ v : Fin 13, (rem' v - (13 - k))) < ∑ v : Fin 13, (rem v - (13 - k)) :=
        sum_sub_lt_of_swap hk12 rem rem' u z hu_over' hz_rem hrem'_u hrem'_z hrem'_other
      have hmin' := hNmin N' hV'
      have heq1 : (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card - (13 - k))) =
          ∑ v : Fin 13, (rem v - (13 - k)) := Finset.sum_congr rfl fun _ _ => rfl
      have heq2 : (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card - (13 - k))) =
          ∑ v : Fin 13, (rem' v - (13 - k)) := Finset.sum_congr rfl fun _ _ => rfl
      rw [heq1, heq2, hcard_biU'] at hmin'
      exact absurd hmin' (by omega)
    choose fz hfzB hfzN using hex_z
    have hinj : Set.InjOn (fun c => if h : c ∈ Cw then fz c h else w) (Cw : Set (Fin k)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      simp only [mem_coe] at hc₁ hc₂
      simp only [dif_pos hc₁, dif_pos hc₂] at heq
      by_contra hne
      have h1 : ({w, fz c₁ hc₁} : Block13) ∈ N c₁ := hfzN c₁ hc₁
      have h2 : ({w, fz c₁ hc₁} : Block13) ∈ N c₂ := by
        have : ({w, fz c₁ hc₁} : Block13) = {w, fz c₂ hc₂} := by rw [heq]
        rw [this]; exact hfzN c₂ hc₂
      exact Finset.disjoint_left.mp (hN_pdisj c₁ c₂ hne) h1 h2
    have hCw_le : Cw.card ≤ ((BAD.erase w).filter fun z => ({w, z} : Block13) ∈ L.filter fun e => e.card = 2).card :=
      Finset.card_le_card_of_injOn (fun c => if h : c ∈ Cw then fz c h else w) (fun c hc => by
        simp only [mem_coe] at hc ⊢
        rw [dif_pos hc]
        exact mem_filter.mpr ⟨hfzB c hc, hN_sub c (hfzN c hc)⟩) hinj
    omega
  exact ⟨hnbrU_card, hmax_ineq, hswap_ineq⟩

/-- Helper: in `k4 = 2` (`3×3` grid + `B12`), if every 3-block avoids `x1, x2, u`, hits `B12`,
    avoids `C0 \ {x2, u}`, and hits `R0 \ {x1, u}` in at most one common vertex `z*`, then `L3` is 7-colorable. -/
private lemma grid3x3_7col (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (_hn4 : (mkL4 L).card = 7)
    (B12 R0 R1 R2 C0 C1 C2 : Block13)
    (hL4_eq : mkL4 L = {B12, R0, R1, R2, C0, C1, C2})
    (hdist : ({B12, R0, R1, R2, C0, C1, C2} : Finset Block13).card = 7)
    (x1 x2 u : Fin 13)
    (hR_x1 : ∀ r ∈ ({R0, R1, R2} : Finset Block13), x1 ∈ r)
    (hC_x2 : ∀ c ∈ ({C0, C1, C2} : Finset Block13), x2 ∈ c)
    (hB_x12 : x1 ∈ B12 ∧ x2 ∈ B12)
    (hu_RC : u ∈ R0 ∧ u ∈ C0)
    (hG_cov : ∀ v : Fin 13, v ∉ B12 →
      (∃ r ∈ ({R0, R1, R2} : Finset Block13), v ∈ r) ∧
      (∃ c ∈ ({C0, C1, C2} : Finset Block13), v ∈ c))
    (hB_disj_R : ∀ r ∈ ({R0, R1, R2} : Finset Block13), r ∩ B12 = {x1})
    (hB_disj_C : ∀ c ∈ ({C0, C1, C2} : Finset Block13), c ∩ B12 = {x2})
    (ht_hits_B : ∀ t ∈ L.filter (fun b => b.card = 3), (t ∩ B12).Nonempty)
    (ht_no_x12u : ∀ t ∈ L.filter (fun b => b.card = 3), x1 ∉ t ∧ x2 ∉ t ∧ u ∉ t)
    (ht_disj_C0 : ∀ t ∈ L.filter (fun b => b.card = 3), Disjoint t C0)
    (hR0_le1 : ∃ z0 : Fin 13, ∀ t ∈ L.filter (fun b => b.card = 3), ∀ v ∈ t, v ∈ R0 → v = z0) :
    ∃ c3 : ↑(mkL3 L) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  have hmem7 : ∀ b ∈ ({B12, R0, R1, R2, C0, C1, C2} : Finset Block13), b ∈ L ∧ b.card = 4 := fun b hb => by
    have : b ∈ mkL4 L := hL4_eq ▸ hb; exact mem_filter.mp this
  let blks7 : Fin 7 → Block13 := fun i => match i.1 with
    | 0 => B12 | 1 => R0 | 2 => R1 | 3 => R2 | 4 => C0 | 5 => C1 | _ => C2
  have hblks7_img : Finset.univ.image blks7 = {B12, R0, R1, R2, C0, C1, C2} := by
    ext b; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      match i, hi with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl rfl)
      | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
      | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨3, by decide⟩, rfl⟩
      · exact ⟨⟨4, by decide⟩, rfl⟩
      · exact ⟨⟨5, by decide⟩, rfl⟩
      · exact ⟨⟨6, by decide⟩, rfl⟩
  have hblks7_inj : Function.Injective blks7 := by
    have hinjOn : Set.InjOn blks7 (Finset.univ : Finset (Fin 7)) :=
      (Finset.card_image_iff (s := (Finset.univ : Finset (Fin 7))) (f := blks7)).mp
        (by rw [hblks7_img, hdist, card_univ, Fintype.card_fin])
    exact fun a b h => hinjOn (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) h
  have hne_i : ∀ i j : Fin 7, i ≠ j → blks7 i ≠ blks7 j := fun i j hij h => hij (hblks7_inj h)
  have hR01 : R0 ≠ R1 := hne_i 1 2 (by decide)
  have hR02 : R0 ≠ R2 := hne_i 1 3 (by decide)
  have hR12_ne : R1 ≠ R2 := hne_i 2 3 (by decide)
  obtain ⟨z0, hz0⟩ := hR0_le1
  have hRC_unique : ∀ r ∈ ({R0, R1, R2} : Finset Block13), ∀ c ∈ ({C0, C1, C2} : Finset Block13),
      ∀ v1 v2 : Fin 13, v1 ∈ r → v1 ∈ c → v2 ∈ r → v2 ∈ c → v1 = v2 := by
    intro r hr c hc v1 v2 hv1r hv1c hv2r hv2c
    by_contra hne
    have hri : ∃ i : Fin 7, 1 ≤ i.1 ∧ i.1 ≤ 3 ∧ blks7 i = r := by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨⟨1, by decide⟩, by decide, by decide, rfl⟩
      · exact ⟨⟨2, by decide⟩, by decide, by decide, rfl⟩
      · exact ⟨⟨3, by decide⟩, by decide, by decide, rfl⟩
    have hci : ∃ j : Fin 7, 4 ≤ j.1 ∧ blks7 j = c := by
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨⟨4, by decide⟩, by decide, rfl⟩
      · exact ⟨⟨5, by decide⟩, by decide, rfl⟩
      · exact ⟨⟨6, by decide⟩, by decide, rfl⟩
    obtain ⟨i, _, hi3, rfl⟩ := hri; obtain ⟨j, hj4, rfl⟩ := hci
    have hrc_ne : blks7 i ≠ blks7 j := hne_i i j (fun h => by rw [h] at hi3; omega)
    have hsub : ({v1, v2} : Block13) ⊆ blks7 i ∩ blks7 j := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨hv1r, hv1c⟩
      · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hv2r, hv2c⟩
    have h2 : 2 ≤ (blks7 i ∩ blks7 j).card := (card_pair hne).symm.trans_le (card_le_card hsub)
    have h1 := hlin (blks7 i) (hmem7 _ (hblks7_img ▸ mem_image_of_mem blks7 (mem_univ i))).1
      (blks7 j) (hmem7 _ (hblks7_img ▸ mem_image_of_mem blks7 (mem_univ j))).1 hrc_ne
    omega
  have ht_grid : ∀ t ∈ L.filter (fun b => b.card = 3),
      (t \ B12).card = 2 ∧
      ∀ r ∈ ({R0, R1, R2} : Finset Block13), (t ∩ r).card ≤ 1 ∧
      ∀ c ∈ ({C0, C1, C2} : Finset Block13), (t ∩ c).card ≤ 1 := by
    intro t ht
    obtain ⟨htL, ht3⟩ := mem_filter.mp ht
    have hneB : t ≠ B12 := fun h => by rw [h, (hmem7 B12 (by simp)).2] at ht3; omega
    have hle1 : (t ∩ B12).card ≤ 1 := hlin t htL B12 (hmem7 B12 (by simp)).1 hneB
    have hge1 : 1 ≤ (t ∩ B12).card := Finset.card_pos.mpr (ht_hits_B t ht)
    have hsp := card_sdiff_add_card_inter t B12
    refine ⟨by omega, fun r hr => ⟨?_, fun c hc => ?_⟩⟩
    · have hr7 : r ∈ ({B12, R0, R1, R2, C0, C1, C2} : Finset Block13) := by
        simp only [mem_insert, mem_singleton] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp
      have hner : t ≠ r := fun h => by rw [h, (hmem7 r hr7).2] at ht3; omega
      exact hlin t htL r (hmem7 r hr7).1 hner
    · have hc7 : c ∈ ({B12, R0, R1, R2, C0, C1, C2} : Finset Block13) := by
        simp only [mem_insert, mem_singleton] at hc ⊢; rcases hc with rfl | rfl | rfl <;> simp
      have hnec : t ≠ c := fun h => by rw [h, (hmem7 c hc7).2] at ht3; omega
      exact hlin t htL c (hmem7 c hc7).1 hnec
  let col : Block13 → Fin 7 := fun b =>
    if b = B12 then 0
    else if b = R0 then 1
    else if b = R1 then 2
    else if b = R2 then 3
    else if b = C0 then 4
    else if b = C1 then 5
    else if b = C2 then 6
    else if (b ∩ R0).Nonempty then
      if (b ∩ R1).Nonempty then 3 else 2
    else
      if (b ∩ (R1 ∩ C1)).Nonempty then 1 else 4
  refine ⟨fun A => col A.1, fun A B hAB hne => ?_⟩
  have hA_cases : A.1 ∈ mkL4 L ∨ A.1 ∈ L.filter (fun b => b.card = 3) := by
    obtain ⟨hL, h3⟩ := mem_filter.mp A.2; have := hb4 A.1 hL
    by_cases h4 : A.1.card = 4; exact Or.inl (mem_filter.mpr ⟨hL, h4⟩); exact Or.inr (mem_filter.mpr ⟨hL, by omega⟩)
  have hB_cases : B.1 ∈ mkL4 L ∨ B.1 ∈ L.filter (fun b => b.card = 3) := by
    obtain ⟨hL, h3⟩ := mem_filter.mp B.2; have := hb4 B.1 hL
    by_cases h4 : B.1.card = 4; exact Or.inl (mem_filter.mpr ⟨hL, h4⟩); exact Or.inr (mem_filter.mpr ⟨hL, by omega⟩)
  have hcol4_at : ∀ i : Fin 7, col (blks7 i) = i := fun ⟨i, hi⟩ => by
    interval_cases i
    · simp only [col, blks7, if_pos rfl]; rfl
    · have h10 : R0 ≠ B12 := hne_i 1 0 (by decide)
      simp only [col, blks7, if_neg h10]; rfl
    · have h20 : R1 ≠ B12 := hne_i 2 0 (by decide)
      have h21 : R1 ≠ R0 := hne_i 2 1 (by decide)
      simp only [col, blks7, if_neg h20, if_neg h21]; rfl
    · have h30 : R2 ≠ B12 := hne_i 3 0 (by decide)
      have h31 : R2 ≠ R0 := hne_i 3 1 (by decide)
      have h32 : R2 ≠ R1 := hne_i 3 2 (by decide)
      simp only [col, blks7, if_neg h30, if_neg h31, if_neg h32]; rfl
    · have h40 : C0 ≠ B12 := hne_i 4 0 (by decide)
      have h41 : C0 ≠ R0 := hne_i 4 1 (by decide)
      have h42 : C0 ≠ R1 := hne_i 4 2 (by decide)
      have h43 : C0 ≠ R2 := hne_i 4 3 (by decide)
      simp only [col, blks7, if_neg h40, if_neg h41, if_neg h42, if_neg h43]; rfl
    · have h50 : C1 ≠ B12 := hne_i 5 0 (by decide)
      have h51 : C1 ≠ R0 := hne_i 5 1 (by decide)
      have h52 : C1 ≠ R1 := hne_i 5 2 (by decide)
      have h53 : C1 ≠ R2 := hne_i 5 3 (by decide)
      have h54 : C1 ≠ C0 := hne_i 5 4 (by decide)
      simp only [col, blks7, if_neg h50, if_neg h51, if_neg h52, if_neg h53, if_neg h54]; rfl
    · have h60 : C2 ≠ B12 := hne_i 6 0 (by decide)
      have h61 : C2 ≠ R0 := hne_i 6 1 (by decide)
      have h62 : C2 ≠ R1 := hne_i 6 2 (by decide)
      have h63 : C2 ≠ R2 := hne_i 6 3 (by decide)
      have h64 : C2 ≠ C0 := hne_i 6 4 (by decide)
      have h65 : C2 ≠ C1 := hne_i 6 5 (by decide)
      simp only [col, blks7, if_neg h60, if_neg h61, if_neg h62, if_neg h63, if_neg h64, if_neg h65]; rfl
  have hcol4 : ∀ b ∈ mkL4 L,
      (b = B12 ∧ col b = 0) ∨ (b = R0 ∧ col b = 1) ∨ (b = R1 ∧ col b = 2) ∨
      (b = R2 ∧ col b = 3) ∨ (b = C0 ∧ col b = 4) ∨ (b = C1 ∧ col b = 5) ∨ (b = C2 ∧ col b = 6) := by
    intro b hb; rw [hL4_eq, ← hblks7_img] at hb
    obtain ⟨⟨i, hi⟩, _, rfl⟩ := mem_image.mp hb
    interval_cases i
    · exact Or.inl ⟨rfl, hcol4_at 0⟩
    · exact Or.inr (Or.inl ⟨rfl, hcol4_at 1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hcol4_at 2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hcol4_at 3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hcol4_at 4⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hcol4_at 5⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hcol4_at 6⟩)))))
  have hcol4_inj : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, col a = col b → a = b := by
    intro a ha b hb hceq
    rw [hL4_eq, ← hblks7_img] at ha hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    rw [hcol4_at i, hcol4_at j] at hceq
    rw [hceq]
  have hcol3_val : ∀ t ∈ L.filter (fun b => b.card = 3),
      col t = if (t ∩ R0).Nonempty then (if (t ∩ R1).Nonempty then 3 else 2)
              else (if (t ∩ (R1 ∩ C1)).Nonempty then 1 else 4) := by
    intro t ht
    have ht3 := (mem_filter.mp ht).2
    have hne4 : t ≠ B12 ∧ t ≠ R0 ∧ t ≠ R1 ∧ t ≠ R2 ∧ t ≠ C0 ∧ t ≠ C1 ∧ t ≠ C2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at ht3
      · have := (hmem7 B12 (by simp)).2; omega
      · have := (hmem7 R0 (by simp)).2; omega
      · have := (hmem7 R1 (by simp)).2; omega
      · have := (hmem7 R2 (by simp)).2; omega
      · have := (hmem7 C0 (by simp)).2; omega
      · have := (hmem7 C1 (by simp)).2; omega
      · have := (hmem7 C2 (by simp)).2; omega
    simp only [col, if_neg hne4.1, if_neg hne4.2.1, if_neg hne4.2.2.1, if_neg hne4.2.2.2.1,
      if_neg hne4.2.2.2.2.1, if_neg hne4.2.2.2.2.2.1, if_neg hne4.2.2.2.2.2.2]
  have hdisj_34 : ∀ t ∈ L.filter (fun b => b.card = 3), ∀ b ∈ mkL4 L, col t = col b → Disjoint t b := by
    intro t ht b hb hceq
    rw [hcol3_val t ht] at hceq
    have h3g := (ht_grid t ht).1
    obtain ⟨g1, g2, hg12, hg_eq⟩ := Finset.card_eq_two.mp h3g
    have ht_R_sub : ∀ r ∈ ({R0, R1, R2} : Finset Block13), t ∩ r ⊆ t \ B12 := fun r hr z hz => by
      obtain ⟨hzt, hzr⟩ := mem_inter.mp hz
      refine mem_sdiff.mpr ⟨hzt, fun hzB => ?_⟩
      have hzx1 : z = x1 := mem_singleton.mp (hB_disj_R r hr ▸ mem_inter.mpr ⟨hzr, hzB⟩)
      exact (ht_no_x12u t ht).1 (hzx1 ▸ hzt)
    rcases hcol4 b hb with ⟨hb_eq, h0⟩ | ⟨hb_eq, h1⟩ | ⟨hb_eq, h2⟩ | ⟨hb_eq, h3⟩ | ⟨hb_eq, h4⟩ | ⟨hb_eq, h5⟩ | ⟨hb_eq, h6⟩
    · rw [hb_eq] at h0 hceq ⊢; rw [h0] at hceq; split_ifs at hceq <;> simp at hceq
    · rw [hb_eq] at h1 hceq ⊢; rw [h1] at hceq; split_ifs at hceq with hR0
      · simp at hceq
      · simp at hceq
      · exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hR0)
      · simp at hceq
    · rw [hb_eq] at h2 hceq ⊢; rw [h2] at hceq; split_ifs at hceq with hR0 hR1
      · simp at hceq
      · exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hR1)
      · simp at hceq
      · simp at hceq
    · rw [hb_eq] at h3 hceq ⊢; rw [h3] at hceq; split_ifs at hceq with hR0 hR1
      · rw [Finset.disjoint_left]; intro v hvt hvR2
        have hv_g : v ∈ t \ B12 := ht_R_sub R2 (by simp) (mem_inter.mpr ⟨hvt, hvR2⟩)
        obtain ⟨a, ha⟩ := hR0; obtain ⟨c, hc⟩ := hR1
        have ha_g : a ∈ t \ B12 := ht_R_sub R0 (by simp) ha
        have hc_g : c ∈ t \ B12 := ht_R_sub R1 (by simp) hc
        have hac : a ≠ c := fun h => by
          have haR0 := (mem_inter.mp ha).2; have haR1 := (mem_inter.mp (h ▸ hc)).2
          have hsub : ({x1, a} : Block13) ⊆ R0 ∩ R1 := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_inter.mpr ⟨hR_x1 R0 (by simp), hR_x1 R1 (by simp)⟩
            · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨haR0, haR1⟩
          have hax1 : a ≠ x1 := fun hx => (ht_no_x12u t ht).1 (hx ▸ (mem_inter.mp ha).1)
          have := (card_pair hax1.symm).symm.trans_le (card_le_card hsub)
          have := hlin R0 (hmem7 R0 (by simp)).1 R1 (hmem7 R1 (by simp)).1 hR01
          omega
        have hv_ac : v = a ∨ v = c := by
          rw [hg_eq] at hv_g ha_g hc_g
          simp only [mem_insert, mem_singleton] at hv_g ha_g hc_g
          rcases hv_g with rfl | rfl <;> rcases ha_g with h1' | h1' <;> rcases hc_g with h2' | h2'
          · exact Or.inl h1'.symm
          · exact Or.inl h1'.symm
          · exact Or.inr h2'.symm
          · exact absurd (h1'.trans h2'.symm) hac
          · exact absurd (h1'.trans h2'.symm) hac
          · exact Or.inr h2'.symm
          · exact Or.inl h1'.symm
          · exact Or.inl h1'.symm
        rcases hv_ac with rfl | rfl
        · have hax1 : v ≠ x1 := fun hx => (ht_no_x12u t ht).1 (hx ▸ hvt)
          have hsub : ({x1, v} : Block13) ⊆ R0 ∩ R2 := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_inter.mpr ⟨hR_x1 R0 (by simp), hR_x1 R2 (by simp)⟩
            · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_inter.mp ha).2, hvR2⟩
          have := (card_pair hax1.symm).symm.trans_le (card_le_card hsub)
          have := hlin R0 (hmem7 R0 (by simp)).1 R2 (hmem7 R2 (by simp)).1 hR02
          omega
        · have hcx1 : v ≠ x1 := fun hx => (ht_no_x12u t ht).1 (hx ▸ hvt)
          have hsub : ({x1, v} : Block13) ⊆ R1 ∩ R2 := fun z hz => by
            rcases mem_insert.mp hz with rfl | hz
            · exact mem_inter.mpr ⟨hR_x1 R1 (by simp), hR_x1 R2 (by simp)⟩
            · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_inter.mp hc).2, hvR2⟩
          have := (card_pair hcx1.symm).symm.trans_le (card_le_card hsub)
          have := hlin R1 (hmem7 R1 (by simp)).1 R2 (hmem7 R2 (by simp)).1 hR12_ne
          omega
      · simp at hceq
      · simp at hceq
      · simp at hceq
    · rw [hb_eq] at h4 hceq ⊢; rw [h4] at hceq; exact ht_disj_C0 t ht
    · rw [hb_eq] at h5 hceq ⊢; rw [h5] at hceq; split_ifs at hceq <;> simp at hceq
    · rw [hb_eq] at h6 hceq ⊢; rw [h6] at hceq; split_ifs at hceq <;> simp at hceq
  have hcol3_inj : ∀ t1 ∈ L.filter (fun b => b.card = 3), ∀ t2 ∈ L.filter (fun b => b.card = 3),
      col t1 = col t2 → t1 = t2 := by
    intro t1 ht1 t2 ht2 hceq
    have hget2 : ∀ t ∈ L.filter (fun b => b.card = 3),
        ∃ g1 g2 : Fin 13, g1 ≠ g2 ∧ t \ B12 = {g1, g2} ∧
        g1 ∈ t ∧ g2 ∈ t ∧ g1 ∉ B12 ∧ g2 ∉ B12 ∧ g1 ∉ C0 ∧ g2 ∉ C0 := fun t ht => by
      obtain ⟨g1, g2, hg12, heq⟩ := Finset.card_eq_two.mp (ht_grid t ht).1
      have h1 := mem_sdiff.mp (heq ▸ mem_insert_self g1 {g2})
      have h2 := mem_sdiff.mp (heq ▸ mem_insert_of_mem (mem_singleton_self g2))
      exact ⟨g1, g2, hg12, heq, h1.1, h2.1, h1.2, h2.2,
        Finset.disjoint_left.mp (ht_disj_C0 t ht) h1.1, Finset.disjoint_left.mp (ht_disj_C0 t ht) h2.1⟩
    have hdiff_R : ∀ t ∈ L.filter (fun b => b.card = 3), ∀ g1 g2, g1 ≠ g2 → g1 ∈ t → g2 ∈ t →
        ∀ r ∈ ({R0, R1, R2} : Finset Block13), g1 ∈ r → g2 ∉ r := by
      intro t ht g1 g2 h12 h1t h2t r hr h1r h2r
      have hsub : ({g1, g2} : Block13) ⊆ t ∩ r := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨h1t, h1r⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨h2t, h2r⟩
      have h2 := (card_pair h12).symm.trans_le (card_le_card hsub)
      have h1 := ((ht_grid t ht).2 r hr).1; omega
    have hdiff_C : ∀ t ∈ L.filter (fun b => b.card = 3), ∀ g1 g2, g1 ≠ g2 → g1 ∈ t → g2 ∈ t →
        ∀ c ∈ ({C0, C1, C2} : Finset Block13), g1 ∈ c → g2 ∉ c := by
      intro t ht g1 g2 h12 h1t h2t c hc h1c h2c
      have hsub : ({g1, g2} : Block13) ⊆ t ∩ c := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨h1t, h1c⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨h2t, h2c⟩
      have h2 := (card_pair h12).symm.trans_le (card_le_card hsub)
      have h1 := ((ht_grid t ht).2 R0 (by simp)).2 c hc; omega
    have heq_of_2 : ∀ g1 g2 : Fin 13, g1 ≠ g2 → g1 ∈ t1 → g2 ∈ t1 → g1 ∈ t2 → g2 ∈ t2 → t1 = t2 := by
      intro g1 g2 h12 h11 h21 h12' h22'
      by_contra hne'
      have hsub : ({g1, g2} : Block13) ⊆ t1 ∩ t2 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨h11, h12'⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨h21, h22'⟩
      have h2 := (card_pair h12).symm.trans_le (card_le_card hsub)
      have h1 := hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne'; omega
    rw [hcol3_val t1 ht1, hcol3_val t2 ht2] at hceq
    have hC12 : ∀ v : Fin 13, v ∉ B12 → v ∉ C0 → v ∈ C1 ∨ v ∈ C2 := fun v hvB hvC0 => by
      obtain ⟨c, hc, hvc⟩ := (hG_cov v hvB).2
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact absurd hvc hvC0
      · exact Or.inl hvc
      · exact Or.inr hvc
    have hR12 : ∀ v : Fin 13, v ∉ B12 → v ∉ R0 → v ∈ R1 ∨ v ∈ R2 := fun v hvB hvR0 => by
      obtain ⟨r, hr, hvr⟩ := (hG_cov v hvB).1
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact absurd hvr hvR0
      · exact Or.inl hvr
      · exact Or.inr hvr
    by_cases h1R0 : (t1 ∩ R0).Nonempty <;> by_cases h2R0 : (t2 ∩ R0).Nonempty
    · simp only [if_pos h1R0, if_pos h2R0] at hceq
      obtain ⟨a1, ha1⟩ := h1R0; obtain ⟨a2, ha2⟩ := h2R0
      have hz1 : z0 ∈ t1 := hz0 t1 ht1 a1 (mem_inter.mp ha1).1 (mem_inter.mp ha1).2 ▸ (mem_inter.mp ha1).1
      have hz2 : z0 ∈ t2 := hz0 t2 ht2 a2 (mem_inter.mp ha2).1 (mem_inter.mp ha2).2 ▸ (mem_inter.mp ha2).1
      have hzR0 : z0 ∈ R0 := hz0 t1 ht1 a1 (mem_inter.mp ha1).1 (mem_inter.mp ha1).2 ▸ (mem_inter.mp ha1).2
      have hz_notB : z0 ∉ B12 := fun hB =>
        (ht_no_x12u t1 ht1).1 (mem_singleton.mp (hB_disj_R R0 (by simp) ▸ mem_inter.mpr ⟨hzR0, hB⟩) ▸ hz1)
      have hz_notC0 : z0 ∉ C0 := Finset.disjoint_left.mp (ht_disj_C0 t1 ht1) hz1
      obtain ⟨g1a, g1b, hg1ab, heq1, h1at, h1bt, h1aB, h1bB, h1aC0, h1bC0⟩ := hget2 t1 ht1
      obtain ⟨g2a, g2b, hg2ab, heq2, h2at, h2bt, h2aB, h2bB, h2aC0, h2bC0⟩ := hget2 t2 ht2
      have hw1 : ∃ w1 : Fin 13, w1 ≠ z0 ∧ w1 ∈ t1 ∧ w1 ∉ B12 ∧ w1 ∉ R0 ∧ w1 ∉ C0 := by
        have hzm : z0 ∈ ({g1a, g1b} : Block13) := heq1 ▸ mem_sdiff.mpr ⟨hz1, hz_notB⟩
        rcases mem_insert.mp hzm with hze | h
        · exact ⟨g1b, hze ▸ hg1ab.symm, h1bt, h1bB, hdiff_R t1 ht1 g1a g1b hg1ab h1at h1bt R0 (by simp) (hze ▸ hzR0), h1bC0⟩
        · have hze := mem_singleton.mp h
          exact ⟨g1a, hze ▸ hg1ab, h1at, h1aB, hdiff_R t1 ht1 g1b g1a hg1ab.symm h1bt h1at R0 (by simp) (hze ▸ hzR0), h1aC0⟩
      have hw2 : ∃ w2 : Fin 13, w2 ≠ z0 ∧ w2 ∈ t2 ∧ w2 ∉ B12 ∧ w2 ∉ R0 ∧ w2 ∉ C0 := by
        have hzm : z0 ∈ ({g2a, g2b} : Block13) := heq2 ▸ mem_sdiff.mpr ⟨hz2, hz_notB⟩
        rcases mem_insert.mp hzm with hze | h
        · exact ⟨g2b, hze ▸ hg2ab.symm, h2bt, h2bB, hdiff_R t2 ht2 g2a g2b hg2ab h2at h2bt R0 (by simp) (hze ▸ hzR0), h2bC0⟩
        · have hze := mem_singleton.mp h
          exact ⟨g2a, hze ▸ hg2ab, h2at, h2aB, hdiff_R t2 ht2 g2b g2a hg2ab.symm h2bt h2at R0 (by simp) (hze ▸ hzR0), h2aC0⟩
      obtain ⟨w1, hw1ne, hw1t, hw1B, hw1R0, hw1C0⟩ := hw1
      obtain ⟨w2, hw2ne, hw2t, hw2B, hw2R0, hw2C0⟩ := hw2
      have hw_sameC : (w1 ∈ C1 ∧ w2 ∈ C1) ∨ (w1 ∈ C2 ∧ w2 ∈ C2) := by
        rcases hC12 z0 hz_notB hz_notC0 with hzC1 | hzC2
        · right
          exact ⟨(hC12 w1 hw1B hw1C0).resolve_left (hdiff_C t1 ht1 z0 w1 hw1ne.symm hz1 hw1t C1 (by simp) hzC1),
                 (hC12 w2 hw2B hw2C0).resolve_left (hdiff_C t2 ht2 z0 w2 hw2ne.symm hz2 hw2t C1 (by simp) hzC1)⟩
        · left
          exact ⟨(hC12 w1 hw1B hw1C0).resolve_right (hdiff_C t1 ht1 z0 w1 hw1ne.symm hz1 hw1t C2 (by simp) hzC2),
                 (hC12 w2 hw2B hw2C0).resolve_right (hdiff_C t2 ht2 z0 w2 hw2ne.symm hz2 hw2t C2 (by simp) hzC2)⟩
      have hw_sameR : (w1 ∈ R1 ∧ w2 ∈ R1) ∨ (w1 ∈ R2 ∧ w2 ∈ R2) := by
        by_cases h1R1 : (t1 ∩ R1).Nonempty <;> by_cases h2R1 : (t2 ∩ R1).Nonempty
        · left
          have h1in : w1 ∈ R1 := by
            obtain ⟨x, hx⟩ := h1R1; obtain ⟨hxt, hxR1⟩ := mem_inter.mp hx
            have hxB : x ∉ B12 := fun hB => (ht_no_x12u t1 ht1).1 (mem_singleton.mp (hB_disj_R R1 (by simp) ▸ mem_inter.mpr ⟨hxR1, hB⟩) ▸ hxt)
            have hxz : x ≠ z0 := fun h => by
              have hsub : ({x1, z0} : Block13) ⊆ R0 ∩ R1 := fun z hz => by
                rcases mem_insert.mp hz with rfl | hz
                · exact mem_inter.mpr ⟨hR_x1 R0 (by simp), hR_x1 R1 (by simp)⟩
                · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hzR0, h ▸ hxR1⟩
              have hne_xz : x1 ≠ z0 := fun h' => (ht_no_x12u t1 ht1).1 (h' ▸ hz1)
              have := (card_pair hne_xz).symm.trans_le (card_le_card hsub)
              have := hlin R0 (hmem7 R0 (by simp)).1 R1 (hmem7 R1 (by simp)).1 hR01; omega
            have hxm : x ∈ t1 \ B12 := mem_sdiff.mpr ⟨hxt, hxB⟩
            have hzm : z0 ∈ t1 \ B12 := mem_sdiff.mpr ⟨hz1, hz_notB⟩
            have hwm : w1 ∈ t1 \ B12 := mem_sdiff.mpr ⟨hw1t, hw1B⟩
            rw [heq1] at hxm hzm hwm; simp only [mem_insert, mem_singleton] at hxm hzm hwm
            have : x = w1 := by
              rcases hxm with rfl | rfl <;> rcases hzm with h' | h' <;> rcases hwm with h'' | h''
              · exact absurd h'.symm hxz
              · exact absurd h'.symm hxz
              · exact h''.symm
              · exact absurd (h''.trans h'.symm) hw1ne
              · exact absurd (h''.trans h'.symm) hw1ne
              · exact h''.symm
              · exact absurd h'.symm hxz
              · exact absurd h'.symm hxz
            exact this ▸ hxR1
          have h2in : w2 ∈ R1 := by
            obtain ⟨x, hx⟩ := h2R1; obtain ⟨hxt, hxR1⟩ := mem_inter.mp hx
            have hxB : x ∉ B12 := fun hB => (ht_no_x12u t2 ht2).1 (mem_singleton.mp (hB_disj_R R1 (by simp) ▸ mem_inter.mpr ⟨hxR1, hB⟩) ▸ hxt)
            have hxz : x ≠ z0 := fun h => by
              have hsub : ({x1, z0} : Block13) ⊆ R0 ∩ R1 := fun z hz => by
                rcases mem_insert.mp hz with rfl | hz
                · exact mem_inter.mpr ⟨hR_x1 R0 (by simp), hR_x1 R1 (by simp)⟩
                · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hzR0, h ▸ hxR1⟩
              have hne_xz : x1 ≠ z0 := fun h' => (ht_no_x12u t2 ht2).1 (h' ▸ hz2)
              have := (card_pair hne_xz).symm.trans_le (card_le_card hsub)
              have := hlin R0 (hmem7 R0 (by simp)).1 R1 (hmem7 R1 (by simp)).1 hR01; omega
            have hxm : x ∈ t2 \ B12 := mem_sdiff.mpr ⟨hxt, hxB⟩
            have hzm : z0 ∈ t2 \ B12 := mem_sdiff.mpr ⟨hz2, hz_notB⟩
            have hwm : w2 ∈ t2 \ B12 := mem_sdiff.mpr ⟨hw2t, hw2B⟩
            rw [heq2] at hxm hzm hwm; simp only [mem_insert, mem_singleton] at hxm hzm hwm
            have : x = w2 := by
              rcases hxm with rfl | rfl <;> rcases hzm with h' | h' <;> rcases hwm with h'' | h''
              · exact absurd h'.symm hxz
              · exact absurd h'.symm hxz
              · exact h''.symm
              · exact absurd (h''.trans h'.symm) hw2ne
              · exact absurd (h''.trans h'.symm) hw2ne
              · exact h''.symm
              · exact absurd h'.symm hxz
              · exact absurd h'.symm hxz
            exact this ▸ hxR1
          exact ⟨h1in, h2in⟩
        · simp [h1R1, h2R1] at hceq
        · simp [h1R1, h2R1] at hceq
        · right
          exact ⟨(hR12 w1 hw1B hw1R0).resolve_left (fun h => h1R1 ⟨w1, mem_inter.mpr ⟨hw1t, h⟩⟩),
                 (hR12 w2 hw2B hw2R0).resolve_left (fun h => h2R1 ⟨w2, mem_inter.mpr ⟨hw2t, h⟩⟩)⟩
      have hw_eq : w1 = w2 := by
        rcases hw_sameR with ⟨h1r, h2r⟩ | ⟨h1r, h2r⟩ <;> rcases hw_sameC with ⟨h1c, h2c⟩ | ⟨h1c, h2c⟩
        · exact hRC_unique R1 (by simp) C1 (by simp) w1 w2 h1r h1c h2r h2c
        · exact hRC_unique R1 (by simp) C2 (by simp) w1 w2 h1r h1c h2r h2c
        · exact hRC_unique R2 (by simp) C1 (by simp) w1 w2 h1r h1c h2r h2c
        · exact hRC_unique R2 (by simp) C2 (by simp) w1 w2 h1r h1c h2r h2c
      exact heq_of_2 z0 w1 hw1ne.symm hz1 hw1t hz2 (hw_eq ▸ hw2t)
    · simp only [if_pos h1R0, if_neg h2R0] at hceq; split_ifs at hceq <;> simp at hceq
    · simp only [if_neg h1R0, if_pos h2R0] at hceq; split_ifs at hceq <;> simp at hceq
    · simp only [if_neg h1R0, if_neg h2R0] at hceq
      have hW2_diag : ∀ t ∈ L.filter (fun b => b.card = 3), ¬ (t ∩ R0).Nonempty →
          ((t ∩ (R1 ∩ C1)).Nonempty → ∃ p q : Fin 13, p ∈ t ∧ q ∈ t ∧ p ∈ R1 ∧ p ∈ C1 ∧ q ∈ R2 ∧ q ∈ C2 ∧ p ≠ q) ∧
          (¬ (t ∩ (R1 ∩ C1)).Nonempty → ∃ p q : Fin 13, p ∈ t ∧ q ∈ t ∧ p ∈ R1 ∧ p ∈ C2 ∧ q ∈ R2 ∧ q ∈ C1 ∧ p ≠ q) := by
        intro t ht hnoR0
        obtain ⟨g1, g2, hg12, _, h1t, h2t, h1B, h2B, h1C0, h2C0⟩ := hget2 t ht
        have h1R0 : g1 ∉ R0 := fun h => hnoR0 ⟨g1, mem_inter.mpr ⟨h1t, h⟩⟩
        have h2R0 : g2 ∉ R0 := fun h => hnoR0 ⟨g2, mem_inter.mpr ⟨h2t, h⟩⟩
        have h1R := hR12 g1 h1B h1R0; have h2R := hR12 g2 h2B h2R0
        have h1C := hC12 g1 h1B h1C0; have h2C := hC12 g2 h2B h2C0
        have hab : ∃ a b : Fin 13, a ≠ b ∧ a ∈ t ∧ b ∈ t ∧ a ∈ R1 ∧ b ∈ R2 ∧ (a ∈ C1 ∧ b ∈ C2 ∨ a ∈ C2 ∧ b ∈ C1) := by
          rcases h1R with h1R1 | h1R2
          · have h2R2 : g2 ∈ R2 := h2R.resolve_left (hdiff_R t ht g1 g2 hg12 h1t h2t R1 (by simp) h1R1)
            rcases h1C with h1C1 | h1C2
            · exact ⟨g1, g2, hg12, h1t, h2t, h1R1, h2R2, Or.inl ⟨h1C1, h2C.resolve_left (hdiff_C t ht g1 g2 hg12 h1t h2t C1 (by simp) h1C1)⟩⟩
            · exact ⟨g1, g2, hg12, h1t, h2t, h1R1, h2R2, Or.inr ⟨h1C2, h2C.resolve_right (hdiff_C t ht g1 g2 hg12 h1t h2t C2 (by simp) h1C2)⟩⟩
          · have h2R1 : g2 ∈ R1 := h2R.resolve_right (hdiff_R t ht g1 g2 hg12 h1t h2t R2 (by simp) h1R2)
            rcases h2C with h2C1 | h2C2
            · exact ⟨g2, g1, hg12.symm, h2t, h1t, h2R1, h1R2, Or.inl ⟨h2C1, h1C.resolve_left (hdiff_C t ht g2 g1 hg12.symm h2t h1t C1 (by simp) h2C1)⟩⟩
            · exact ⟨g2, g1, hg12.symm, h2t, h1t, h2R1, h1R2, Or.inr ⟨h2C2, h1C.resolve_right (hdiff_C t ht g2 g1 hg12.symm h2t h1t C2 (by simp) h2C2)⟩⟩
        obtain ⟨a, b, hab_ne, hat, hbt, haR1, hbR2, hCpair⟩ := hab
        constructor
        · intro h11
          rcases hCpair with ⟨haC1, hbC2⟩ | ⟨haC2, hbC1⟩
          · exact ⟨a, b, hat, hbt, haR1, haC1, hbR2, hbC2, hab_ne⟩
          · exfalso; obtain ⟨x, hx⟩ := h11; obtain ⟨hxt, hx11⟩ := mem_inter.mp hx
            obtain ⟨hxR1, hxC1⟩ := mem_inter.mp hx11
            have hxa : x = a := by
              by_contra hne'
              exact hdiff_R t ht a x (Ne.symm hne') hat hxt R1 (by simp) haR1 hxR1
            have := hdiff_C t ht a b hab_ne hat hbt C1 (by simp) (hxa ▸ hxC1)
            exact this hbC1
        · intro hno11
          rcases hCpair with ⟨haC1, _⟩ | ⟨haC2, hbC1⟩
          · exact absurd ⟨a, mem_inter.mpr ⟨hat, mem_inter.mpr ⟨haR1, haC1⟩⟩⟩ hno11
          · exact ⟨a, b, hat, hbt, haR1, haC2, hbR2, hbC1, hab_ne⟩
      by_cases h11 : (t1 ∩ (R1 ∩ C1)).Nonempty <;> by_cases h21 : (t2 ∩ (R1 ∩ C1)).Nonempty
      · obtain ⟨p1, q1, hp1, hq1, hp1R, hp1C, hq1R, hq1C, hpq1⟩ := (hW2_diag t1 ht1 h1R0).1 h11
        obtain ⟨p2, q2, hp2, hq2, hp2R, hp2C, hq2R, hq2C, _⟩ := (hW2_diag t2 ht2 h2R0).1 h21
        have hp : p1 = p2 := hRC_unique R1 (by simp) C1 (by simp) p1 p2 hp1R hp1C hp2R hp2C
        have hq : q1 = q2 := hRC_unique R2 (by simp) C2 (by simp) q1 q2 hq1R hq1C hq2R hq2C
        exact heq_of_2 p1 q1 hpq1 hp1 hq1 (hp ▸ hp2) (hq ▸ hq2)
      · simp [h11, h21] at hceq
      · simp [h11, h21] at hceq
      · obtain ⟨p1, q1, hp1, hq1, hp1R, hp1C, hq1R, hq1C, hpq1⟩ := (hW2_diag t1 ht1 h1R0).2 h11
        obtain ⟨p2, q2, hp2, hq2, hp2R, hp2C, hq2R, hq2C, _⟩ := (hW2_diag t2 ht2 h2R0).2 h21
        have hp : p1 = p2 := hRC_unique R1 (by simp) C2 (by simp) p1 p2 hp1R hp1C hp2R hp2C
        have hq : q1 = q2 := hRC_unique R2 (by simp) C1 (by simp) q1 q2 hq1R hq1C hq2R hq2C
        exact heq_of_2 p1 q1 hpq1 hp1 hq1 (hp ▸ hp2) (hq ▸ hq2)
  intro hceq
  rcases hA_cases with hA4 | hA3 <;> rcases hB_cases with hB4 | hB3
  · exact hAB (Subtype.ext (hcol4_inj A.1 hA4 B.1 hB4 hceq))
  · exact Finset.not_disjoint_iff_nonempty_inter.mpr hne (hdisj_34 B.1 hB3 A.1 hA4 hceq.symm).symm
  · exact Finset.not_disjoint_iff_nonempty_inter.mpr hne (hdisj_34 A.1 hA3 B.1 hB4 hceq)
  · exact hAB (Subtype.ext (hcol3_inj A.1 hA3 B.1 hB3 hceq))

set_option maxHeartbeats 1200000 in
/-- Complete `no_over_k8` for `n_4 = 7, |L_3| ≤ 12, |P| ≤ 2, k4 ≠ 1, ¬ (∃ 7-col)`. -/
lemma no_over_k8 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
    (_hno34 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hP_le2 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card ≤ 2)
    (hk4_ne1 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card ≠ 1)
    (hno7 : ¬ ∃ c3 : ↑(mkL3 L) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(mkL3 L) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 N : Fin 8 → Finset Block13)
    (hVN :
      let P := Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1
      (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑(mkL3 L), ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
      (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card))
    (hNmin :
      let P := Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1
      ∀ N' : Fin 8 → Finset Block13,
      ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧
       (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
       (∀ A : ↑(mkL3 L), ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧
       (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
       (∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤
         ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card)) →
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card - (13 - 8))) +
        (78 - (Finset.univ.biUnion N).card) ≤
      100 * (∑ v : Fin 13, (((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card - (13 - 8))) +
        (78 - (Finset.univ.biUnion N').card)) :
    ∀ u : Fin 13,
      u ∉ Finset.univ.filter (fun v : Fin 13 => mkD4 L v ≤ 1) →
      ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card ≤ 13 - 8 := by
  let L4 := mkL4 L
  let L2 := L.filter fun e => e.card = 2
  let P := Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1
  let rem := fun v : Fin 13 => ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  intro u huP
  by_contra hgt
  have hu_over : 14 - 8 ≤ rem u := by change ¬ rem u ≤ 13 - 8 at hgt; omega
  have hd4u_ge2 : 2 ≤ mkD4 L u := by
    by_contra hlt; exact huP (mem_filter.mpr ⟨mem_univ u, by omega⟩)
  have h12u := deg_eq_12_gen L hsize hlin hcov hb4 u
  change mkD2 L u + 3 * mkD4 L u + 2 * mkD3 L u = 12 at h12u
  have hrem_le_d2u : rem u ≤ mkD2 L u := card_le_card sdiff_subset
  have hd4u : mkD4 L u = 2 := by omega
  have hd3u : mkD3 L u = 0 := by omega
  have hremu : rem u = 6 := by omega
  have hob := overload_bounds_L2 L hsize hlin hcov hb4 (by omega) c3 hc3 N0 N P hVN hNmin hu_over
  dsimp only at hob
  obtain ⟨hnbr_card, hmax_ineq, hswap_ineq⟩ := hob
  let W := Finset.univ.filter fun w : Fin 13 => ({u, w} : Block13) ∈ L2 \ Finset.univ.biUnion N
  let BAD := (P ∪ Finset.univ.filter fun z : Fin 13 => 13 - 8 ≤ rem z).erase u
  have hW_card : W.card = 6 := by change W.card = rem u at hnbr_card; omega
  have hW_rem1 : ∀ w ∈ W, 1 ≤ rem w := fun w hw => by
    obtain ⟨he2, henu⟩ := mem_sdiff.mp (mem_filter.mp hw).2
    obtain ⟨heL, hec2⟩ := mem_filter.mp he2
    exact Finset.card_pos.mpr ⟨{u, w}, mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2, mem_insert_of_mem (mem_singleton_self w)⟩, henu⟩⟩
  have hW_deg : ∀ w ∈ W, 2 * mkD4 L w + mkD3 L w ≤ 5 ∧ mkD4 L w ≤ 2 ∧ (mkD4 L w = 2 → rem w ≤ 2) := fun w hw => by
    have hm := hmax_ineq w hw
    have hr1 := hW_rem1 w hw
    change rem u + rem w + (2 * mkD4 L u + mkD3 L u) + (2 * mkD4 L w + mkD3 L w) ≤ 24 - 8 at hm
    exact ⟨by omega, by omega, fun h2 => by omega⟩
  have hL4u_card : (L4.filter fun b => u ∈ b).card = 2 := by
    have heq : L4.filter (fun b => u ∈ b) = L.filter fun b => b.card = 4 ∧ u ∈ b := by
      ext b; simp only [L4, mkL4, mem_filter]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq]; exact hd4u
  obtain ⟨bu1, bu2, hbu12, hL4u_eq⟩ := Finset.card_eq_two.mp hL4u_card
  have hbu1 : bu1 ∈ L4 ∧ u ∈ bu1 := mem_filter.mp (hL4u_eq ▸ mem_insert_self bu1 {bu2})
  have hbu2 : bu2 ∈ L4 ∧ u ∈ bu2 := mem_filter.mp (hL4u_eq ▸ mem_insert_of_mem (mem_singleton_self bu2))
  let Z := (bu1 ∪ bu2).erase u
  have hbu_inter : bu1 ∩ bu2 = {u} := by
    symm; refine eq_of_subset_of_card_le ?_ (by
      rw [card_singleton]; exact hlin bu1 (mem_filter.mp hbu1.1).1 bu2 (mem_filter.mp hbu2.1).1 hbu12)
    intro z hz; rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hbu1.2, hbu2.2⟩
  have hZ_card : Z.card = 6 := by
    have hcu := card_union_add_card_inter bu1 bu2
    rw [hbu_inter, card_singleton, (mem_filter.mp hbu1.1).2, (mem_filter.mp hbu2.1).2] at hcu
    rw [card_erase_of_mem (mem_union_left _ hbu1.2)]; omega
  have hW_eq_sdiff : W = (Finset.univ.erase u) \ Z := by
    refine eq_of_subset_of_card_le (fun w hw => ?_) (by
      have hZsub : Z ⊆ Finset.univ.erase u := fun z hz => mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_univ z⟩
      have hsp := card_sdiff_add_card_inter (Finset.univ.erase u) Z
      rw [Finset.inter_eq_right.mpr hZsub, hZ_card, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at hsp
      omega)
    obtain ⟨he2, _⟩ := mem_sdiff.mp (mem_filter.mp hw).2
    obtain ⟨heL, hec2⟩ := mem_filter.mp he2
    have hwu : w ≠ u := fun h => by rw [h, Finset.pair_eq_singleton, card_singleton] at hec2; omega
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwu, mem_univ w⟩, fun hwZ => ?_⟩
    rcases mem_union.mp (mem_erase.mp hwZ).2 with h1 | h2
    · have hne : ({u, w} : Block13) ≠ bu1 := fun h => by rw [h, (mem_filter.mp hbu1.1).2] at hec2; omega
      have hsub : ({u, w} : Block13) ⊆ ({u, w} : Block13) ∩ bu1 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨mem_insert_self _ _, hbu1.2⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), h1⟩
      have := (card_pair hwu.symm).symm.trans_le (card_le_card hsub)
      have := hlin {u, w} heL bu1 (mem_filter.mp hbu1.1).1 hne; omega
    · have hne : ({u, w} : Block13) ≠ bu2 := fun h => by rw [h, (mem_filter.mp hbu2.1).2] at hec2; omega
      have hsub : ({u, w} : Block13) ⊆ ({u, w} : Block13) ∩ bu2 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨mem_insert_self _ _, hbu2.2⟩
        · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), h2⟩
      have := (card_pair hwu.symm).symm.trans_le (card_le_card hsub)
      have := hlin {u, w} heL bu2 (mem_filter.mp hbu2.1).1 hne; omega
  have hdj_ZW : Disjoint Z W := by rw [hW_eq_sdiff]; exact disjoint_sdiff_self_right
  have hu_notZ : u ∉ Z := notMem_erase u _
  have hu_notW : u ∉ W := by rw [hW_eq_sdiff]; intro h; exact (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
  have huniv_eq : (Finset.univ : Finset (Fin 13)) = insert u (Z ∪ W) := by
    ext v; simp only [mem_univ, mem_insert, mem_union, true_iff]
    by_cases hv : v = u
    · exact Or.inl hv
    · right; by_cases hvZ : v ∈ Z
      · exact Or.inl hvZ
      · exact Or.inr (by rw [hW_eq_sdiff]; exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv, mem_univ v⟩, hvZ⟩)
  let L4' := (L4.erase bu1).erase bu2
  have hL4'_card : L4'.card = 5 := by
    change L4.card = 7 at hn4
    rw [card_erase_of_mem (mem_erase.mpr ⟨hbu12.symm, hbu2.1⟩), card_erase_of_mem hbu1.1]; omega
  have hL4'_nou : ∀ b ∈ L4', u ∉ b := fun b hb hub => by
    have hbL4 : b ∈ L4 := (mem_erase.mp (mem_erase.mp hb).2).2
    have hm : b ∈ ({bu1, bu2} : Finset Block13) := hL4u_eq ▸ mem_filter.mpr ⟨hbL4, hub⟩
    rcases mem_insert.mp hm with rfl | h
    · exact (mem_erase.mp (mem_erase.mp hb).2).1 rfl
    · exact (mem_erase.mp hb).1 (mem_singleton.mp h)
  have hL4'_ZW : ∀ b ∈ L4', (b ∩ Z).card ≤ 2 ∧ 2 ≤ (b ∩ W).card ∧ (b ∩ Z).card + (b ∩ W).card = 4 := by
    intro b hb
    have hbL4 : b ∈ L4 := (mem_erase.mp (mem_erase.mp hb).2).2
    have hbL : b ∈ L := (mem_filter.mp hbL4).1
    have hb4c : b.card = 4 := (mem_filter.mp hbL4).2
    have hne1 : b ≠ bu1 := (mem_erase.mp (mem_erase.mp hb).2).1
    have hne2 : b ≠ bu2 := (mem_erase.mp hb).1
    have h1 := hlin b hbL bu1 (mem_filter.mp hbu1.1).1 hne1
    have h2 := hlin b hbL bu2 (mem_filter.mp hbu2.1).1 hne2
    have hZle : (b ∩ Z).card ≤ 2 := by
      have hsub : b ∩ Z ⊆ (b ∩ bu1) ∪ (b ∩ bu2) := fun z hz => by
        obtain ⟨hzb, hzZ⟩ := mem_inter.mp hz
        rcases mem_union.mp (mem_erase.mp hzZ).2 with h | h
        · exact mem_union_left _ (mem_inter.mpr ⟨hzb, h⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hzb, h⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    have hb_eq : b = (b ∩ Z) ∪ (b ∩ W) := by
      ext z; simp only [mem_union, mem_inter]
      constructor
      · intro hzb
        have hzu : z ≠ u := fun h => hL4'_nou b hb (h ▸ hzb)
        by_cases hzZ : z ∈ Z
        · exact Or.inl ⟨hzb, hzZ⟩
        · exact Or.inr ⟨hzb, by rw [hW_eq_sdiff]; exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzu, mem_univ z⟩, hzZ⟩⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hsp : (b ∩ Z).card + (b ∩ W).card = 4 := by
      rw [← card_union_of_disjoint (hdj_ZW.mono inter_subset_right inter_subset_right), ← hb_eq, hb4c]
    exact ⟨hZle, by omega, hsp⟩
  let Z20 := Z.filter fun z => mkD4 L z = 2 ∧ mkD3 L z = 0
  have hBAD_sub : BAD ⊆ P ∪ Z20 := by
    intro z hz
    obtain ⟨hzu, hzU⟩ := mem_erase.mp hz
    rcases mem_union.mp hzU with hzP | hzR
    · exact mem_union_left _ hzP
    · by_cases hzP : z ∈ P
      · exact mem_union_left _ hzP
      · refine mem_union_right _ ?_
        have hrem5 : 5 ≤ rem z := (mem_filter.mp hzR).2
        have hdz2 : 2 ≤ mkD4 L z := by by_contra hlt; exact hzP (mem_filter.mpr ⟨mem_univ z, by omega⟩)
        have h12z := deg_eq_12_gen L hsize hlin hcov hb4 z
        change mkD2 L z + 3 * mkD4 L z + 2 * mkD3 L z = 12 at h12z
        have hle_d2 : rem z ≤ mkD2 L z := card_le_card sdiff_subset
        have hdz_eq2 : mkD4 L z = 2 := by omega
        have hdz3_0 : mkD3 L z = 0 := by omega
        have hzW : z ∉ W := fun h => by have := (hW_deg z h).2.2 hdz_eq2; omega
        have hzZ : z ∈ Z := by
          have : z ∈ insert u (Z ∪ W) := huniv_eq ▸ mem_univ z
          rcases mem_insert.mp this with rfl | h
          · exact absurd rfl hzu
          · exact (mem_union.mp h).resolve_right hzW
        exact mem_filter.mpr ⟨hzZ, hdz_eq2, hdz3_0⟩
  have hl2_no4 : ∀ w ∈ W, 6 - (mkD4 L w + mkD3 L w) ≤
      (((P ∪ Z20).erase w).filter fun z => ∀ b ∈ L4, w ∈ b → z ∉ b).card := by
    intro w hw
    have hs := hswap_ineq w hw
    change (rem u + 8 - 12 + (2 * mkD4 L u + mkD3 L u)) - (mkD4 L w + mkD3 L w) ≤
      ((BAD.erase w).filter fun z => ({w, z} : Block13) ∈ L2).card at hs
    have hsub : (BAD.erase w).filter (fun z => ({w, z} : Block13) ∈ L2) ⊆
        ((P ∪ Z20).erase w).filter fun z => ∀ b ∈ L4, w ∈ b → z ∉ b := by
      intro z hz
      obtain ⟨hzB, hwz2⟩ := mem_filter.mp hz
      obtain ⟨hzw, hzBAD⟩ := mem_erase.mp hzB
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨hzw, hBAD_sub hzBAD⟩, fun b hb hwb hzb => ?_⟩
      obtain ⟨heL, he2⟩ := mem_filter.mp hwz2
      obtain ⟨hbL, hb4c⟩ := mem_filter.mp hb
      have hne : ({w, z} : Block13) ≠ b := fun h => by rw [h, hb4c] at he2; omega
      have hsub2 : ({w, z} : Block13) ⊆ ({w, z} : Block13) ∩ b := fun y hy => by
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_inter.mpr ⟨mem_insert_self _ _, hwb⟩
        · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hzb⟩
      have := (card_pair hzw.symm).symm.trans_le (card_le_card hsub2)
      have := hlin {w, z} heL b hbL hne; omega
    have hle := card_le_card hsub
    omega
  have hk4_le2 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card ≤ 2 :=
    k4_le_two_of_n4_le_8 L hlin (by change (mkL4 L).card ≤ 8; omega)
  by_cases hk4_0 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 0
  · -- CASE 1: k4 = 0!
    have hd4_le3 : ∀ v : Fin 13, mkD4 L v ≤ 3 := fun v => by
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
      change mkD2 L v + 3 * mkD4 L v + 2 * mkD3 L v = 12 at h12
      by_contra hgt3
      have h4 : mkD4 L v = 4 := by omega
      have : 1 ≤ (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card :=
        Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4⟩⟩
      omega
    let W0 := W.filter fun w => mkD4 L w = 0
    let W1 := W.filter fun w => mkD4 L w = 1
    let W2 := W.filter fun w => mkD4 L w = 2
    let Z1 := Z.filter fun z => mkD4 L z = 1
    let Z2 := Z.filter fun z => mkD4 L z = 2
    let Z3 := Z.filter fun z => mkD4 L z = 3
    have hZ_d4_ge1 : ∀ z ∈ Z, 1 ≤ mkD4 L z := fun z hz => by
      rcases mem_union.mp (mem_erase.mp hz).2 with h1 | h2
      · exact Finset.card_pos.mpr ⟨bu1, mem_filter.mpr ⟨(mem_filter.mp hbu1.1).1, (mem_filter.mp hbu1.1).2, h1⟩⟩
      · exact Finset.card_pos.mpr ⟨bu2, mem_filter.mpr ⟨(mem_filter.mp hbu2.1).1, (mem_filter.mp hbu2.1).2, h2⟩⟩
    have hsum_d4_28 : ∑ v : Fin 13, mkD4 L v = 28 := by
      have := sum_d4_eq L; change ∑ v : Fin 13, mkD4 L v = 4 * (mkL4 L).card at this; omega
    have hsum_ZW : ∑ z ∈ Z, mkD4 L z + ∑ w ∈ W, mkD4 L w = 26 := by
      have h1 := hsum_d4_28
      rw [huniv_eq, sum_insert (fun h => by rcases mem_union.mp h with h | h; exact hu_notZ h; exact hu_notW h),
          sum_union hdj_ZW] at h1
      omega
    obtain ⟨hsum_W_val, hsum_W_cnt⟩ : ∑ w ∈ W, mkD4 L w = W1.card + 2 * W2.card ∧ W0.card + W1.card + W2.card = 6 := by
      have h1 : ∀ w ∈ W, mkD4 L w = (if mkD4 L w = 1 then 1 else 0) + (if mkD4 L w = 2 then 2 else 0) := fun w hw => by
        have := (hW_deg w hw).2.1; split_ifs <;> omega
      have h2 : ∀ w ∈ W, (1 : ℕ) = (if mkD4 L w = 0 then 1 else 0) + (if mkD4 L w = 1 then 1 else 0) + (if mkD4 L w = 2 then 1 else 0) := fun w hw => by
        have := (hW_deg w hw).2.1; split_ifs <;> omega
      constructor
      · rw [sum_congr rfl h1, sum_add_distrib]
        simp only [sum_ite, sum_const, smul_eq_mul, mul_zero, add_zero, mul_one]; ring
      · have h3 := sum_congr rfl h2
        rw [sum_const, smul_eq_mul, mul_one, hW_card, sum_add_distrib, sum_add_distrib] at h3
        simp only [sum_ite, sum_const, smul_eq_mul, mul_zero, add_zero, mul_one] at h3
        change 6 = W0.card + W1.card + W2.card at h3; omega
    obtain ⟨hsum_Z_val, hsum_Z_cnt⟩ : ∑ z ∈ Z, mkD4 L z = Z1.card + 2 * Z2.card + 3 * Z3.card ∧ Z1.card + Z2.card + Z3.card = 6 := by
      have h1 : ∀ z ∈ Z, mkD4 L z = (if mkD4 L z = 1 then 1 else 0) + (if mkD4 L z = 2 then 2 else 0) + (if mkD4 L z = 3 then 3 else 0) := fun z hz => by
        have := hZ_d4_ge1 z hz; have := hd4_le3 z; split_ifs <;> omega
      have h2 : ∀ z ∈ Z, (1 : ℕ) = (if mkD4 L z = 1 then 1 else 0) + (if mkD4 L z = 2 then 1 else 0) + (if mkD4 L z = 3 then 1 else 0) := fun z hz => by
        have := hZ_d4_ge1 z hz; have := hd4_le3 z; split_ifs <;> omega
      constructor
      · rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib]
        simp only [sum_ite, sum_const, smul_eq_mul, mul_zero, add_zero, mul_one]; ring
      · have h3 := sum_congr rfl h2
        rw [sum_const, smul_eq_mul, mul_one, hZ_card, sum_add_distrib, sum_add_distrib] at h3
        simp only [sum_ite, sum_const, smul_eq_mul, mul_zero, add_zero, mul_one] at h3
        change 6 = Z1.card + Z2.card + Z3.card at h3; omega
    have hsum_Z_le16 : ∑ z ∈ Z, mkD4 L z ≤ 16 := by
      have h1 : ∑ z ∈ Z, mkD4 L z = ∑ b ∈ L4, (b ∩ Z).card := by
        have hstep : ∀ z ∈ Z, mkD4 L z = ∑ b ∈ L4, if z ∈ b then 1 else 0 := fun z _ => by
          dsimp only [mkD4]; rw [sum_boole, Nat.cast_id]; congr 1; ext b; simp only [L4, mkL4, mem_filter]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
        rw [sum_congr rfl hstep, sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_boole, Nat.cast_id, Finset.inter_comm]
        congr 1
      rw [h1]
      have hsp : L4 = insert bu1 (insert bu2 L4') := by
        ext b; simp only [L4', mem_insert, mem_erase]
        by_cases h1' : b = bu1
        · subst h1'; simp [hbu1.1]
        · by_cases h2' : b = bu2
          · subst h2'; simp [hbu2.1, h1']
          · simp [h1', h2']
      rw [hsp, sum_insert (fun h => by
            rcases mem_insert.mp h with h | h
            · exact hbu12 h
            · exact (mem_erase.mp (mem_erase.mp h).2).1 rfl),
          sum_insert (fun h => (mem_erase.mp h).1 rfl)]
      have hbu1Z : (bu1 ∩ Z).card = 3 := by
        have heq : bu1 ∩ Z = bu1.erase u := by
          ext z; simp only [Z, mem_inter, mem_erase, mem_union]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, Or.inl h2⟩⟩
        rw [heq, card_erase_of_mem hbu1.2, (mem_filter.mp hbu1.1).2]
      have hbu2Z : (bu2 ∩ Z).card = 3 := by
        have heq : bu2 ∩ Z = bu2.erase u := by
          ext z; simp only [Z, mem_inter, mem_erase, mem_union]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, Or.inr h2⟩⟩
        rw [heq, card_erase_of_mem hbu2.2, (mem_filter.mp hbu2.1).2]
      have hL4'Z : ∑ b ∈ L4', (b ∩ Z).card ≤ 10 := by
        have := sum_le_sum (s := L4') fun b hb => (hL4'_ZW b hb).1
        rw [sum_const, smul_eq_mul, hL4'_card] at this; omega
      rw [hbu1Z, hbu2Z]; exact Nat.add_le_add_left (Nat.add_le_add_left hL4'Z 3) 3
    let BAD4 := P ∪ Z2
    have hP_eq_parts : P = (W0 ∪ W1) ∪ Z1 := by
      ext v; simp only [P, W0, W1, Z1, mem_filter, mem_union, mem_univ, true_and]
      constructor
      · intro hv
        have : v ∈ insert u (Z ∪ W) := huniv_eq ▸ mem_univ v
        rcases mem_insert.mp this with rfl | h
        · omega
        · rcases mem_union.mp h with hvZ | hvW
          · right; exact ⟨hvZ, by have := hZ_d4_ge1 v hvZ; omega⟩
          · left; by_cases h0 : mkD4 L v = 0; exact Or.inl ⟨hvW, h0⟩; exact Or.inr ⟨hvW, by omega⟩
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> omega
    have hBAD4_card : BAD4.card = 4 - W0.card - Z1.card := by
      have hdj1 : Disjoint P Z2 := by
        rw [Finset.disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hdj2 : Disjoint (W0 ∪ W1) Z1 :=
        hdj_ZW.symm.mono (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
      have hdj3 : Disjoint W0 W1 := by
        rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
      have hPcard : P.card = W0.card + W1.card + Z1.card := by
        rw [hP_eq_parts, card_union_of_disjoint hdj2, card_union_of_disjoint hdj3]
      have hBc : BAD4.card = P.card + Z2.card := card_union_of_disjoint hdj1
      omega
    have hW_share : ∀ w ∈ W,
        ((BAD4.erase w).filter fun z => ∃ b ∈ L4', w ∈ b ∧ z ∈ b).card + (mkD4 L w + 1) ≤ (BAD4.erase w).card := by
      intro w hw
      have h1 := hl2_no4 w hw
      have h2 := (hW_deg w hw).1
      have hsub1 : ((P ∪ Z20).erase w).filter (fun z => ∀ b ∈ L4, w ∈ b → z ∉ b) ⊆
          (BAD4.erase w).filter fun z => ∀ b ∈ L4', w ∈ b → z ∉ b := by
        intro z hz; obtain ⟨hz1, hno4⟩ := mem_filter.mp hz
        obtain ⟨hzw, hzU⟩ := mem_erase.mp hz1
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨hzw, ?_⟩, fun b hb hwb hzb =>
          hno4 b (mem_erase.mp (mem_erase.mp hb).2).2 hwb hzb⟩
        rcases mem_union.mp hzU with hp | hz20
        · exact mem_union_left _ hp
        · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hz20).1, (mem_filter.mp hz20).2.1⟩)
      have hsp := Finset.card_filter_add_card_filter_not (s := BAD4.erase w) (p := fun z => ∀ b ∈ L4', w ∈ b → z ∉ b)
      have heq : (BAD4.erase w).filter (fun z => ¬ ∀ b ∈ L4', w ∈ b → z ∉ b) =
          (BAD4.erase w).filter fun z => ∃ b ∈ L4', w ∈ b ∧ z ∈ b := by
        ext z; simp only [mem_filter, not_forall, Classical.not_not]
        exact ⟨fun ⟨h1, b, hb, hwb, hzb⟩ => ⟨h1, b, hb, hwb, hzb⟩, fun ⟨h1, b, hb, hwb, hzb⟩ => ⟨h1, b, hb, hwb, hzb⟩⟩
      rw [heq] at hsp
      have hle := card_le_card hsub1
      omega
    have hZ2_blk : ∀ z ∈ Z2, ∃ b ∈ L4', z ∈ b := fun z hz => by
      obtain ⟨hzZ, hdz2⟩ := mem_filter.mp hz
      have h1 : (L4.filter fun b => z ∈ b).card = 2 := by
        have heq : L4.filter (fun b => z ∈ b) = L.filter fun b => b.card = 4 ∧ z ∈ b := by
          ext b; simp only [L4, mkL4, mem_filter]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [heq]; exact hdz2
      have h12 : (({bu1, bu2} : Finset Block13).filter fun b => z ∈ b).card = 1 := by
        rcases mem_union.mp (mem_erase.mp hzZ).2 with hz1 | hz2
        · have hnot2 : z ∉ bu2 := fun h2 => (mem_erase.mp hzZ).1 (mem_singleton.mp (hbu_inter ▸ mem_inter.mpr ⟨hz1, h2⟩))
          rw [filter_insert, if_pos hz1, filter_singleton, if_neg hnot2]; rfl
        · have hnot1 : z ∉ bu1 := fun h1 => (mem_erase.mp hzZ).1 (mem_singleton.mp (hbu_inter ▸ mem_inter.mpr ⟨h1, hz2⟩))
          rw [filter_insert, if_neg hnot1, filter_singleton, if_pos hz2, card_singleton]
      have hpos : 0 < ((L4.filter fun b => z ∈ b) \ {bu1, bu2}).card := by
        have hsp := card_sdiff_add_card_inter (L4.filter fun b => z ∈ b) {bu1, bu2}
        have heq_i : (L4.filter fun b => z ∈ b) ∩ {bu1, bu2} = ({bu1, bu2} : Finset Block13).filter fun b => z ∈ b := by
          ext b; simp only [mem_inter, mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨⟨_, hzb⟩, h⟩; exact ⟨h, hzb⟩
          · rintro ⟨h | h, hzb⟩
            · exact ⟨⟨h ▸ hbu1.1, hzb⟩, Or.inl h⟩
            · exact ⟨⟨h ▸ hbu2.1, hzb⟩, Or.inr h⟩
        rw [heq_i, h1, h12] at hsp; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      obtain ⟨hb1, hb2⟩ := mem_sdiff.mp hb
      exact ⟨b, mem_erase.mpr ⟨fun h => hb2 (h.symm ▸ mem_insert_of_mem (mem_singleton_self bu2)),
        mem_erase.mpr ⟨fun h => hb2 (h.symm ▸ mem_insert_self bu1 {bu2}), (mem_filter.mp hb1).1⟩⟩, (mem_filter.mp hb1).2⟩
    have hW0_Z1_zero : W0.card = 0 ∧ Z1.card = 0 := by
      by_contra hne0
      have hB_le3 : BAD4.card ≤ 3 := by omega
      have hW2_pos : 0 < W2.card := by omega
      by_cases hB2 : BAD4.card ≤ 2
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp hW2_pos
        have hwW : w ∈ W := (mem_filter.mp hw).1
        have hw2 : mkD4 L w = 2 := (mem_filter.mp hw).2
        have hnw : w ∉ BAD4 := fun h => by
          rcases mem_union.mp h with hp | hz2
          · have := (mem_filter.mp hp).2; omega
          · exact Finset.disjoint_left.mp hdj_ZW (mem_filter.mp hz2).1 hwW
        have hs := hW_share w hwW
        rw [erase_eq_of_notMem hnw, hw2] at hs; omega
      · have hZ2_pos : 0 < Z2.card := by
          have hBc_le : BAD4.card ≤ P.card + Z2.card := card_union_le P Z2
          have hP_le2' : P.card ≤ 2 := hP_le2
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hZ2_pos
        obtain ⟨b, hbL4', hzb⟩ := hZ2_blk z hz
        have hbW2 : 2 ≤ (b ∩ W).card := (hL4'_ZW b hbL4').2.1
        have hWnotW2 : (W \ W2).card ≤ 1 := by
          have hsub : W \ W2 ⊆ W0 ∪ W1 := fun w hw => by
            obtain ⟨hwW, hnw2⟩ := mem_sdiff.mp hw
            have := (hW_deg w hwW).2.1
            have hne2 : mkD4 L w ≠ 2 := fun h => hnw2 (mem_filter.mpr ⟨hwW, h⟩)
            by_cases h0 : mkD4 L w = 0; exact mem_union_left _ (mem_filter.mpr ⟨hwW, h0⟩)
            exact mem_union_right _ (mem_filter.mpr ⟨hwW, by omega⟩)
          have hle := (card_le_card hsub).trans (card_union_le W0 W1)
          have hPcard : W0.card + W1.card + Z1.card ≤ 2 := by
            have hdj2 : Disjoint (W0 ∪ W1) Z1 :=
              hdj_ZW.symm.mono (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
            have hdj3 : Disjoint W0 W1 := by
              rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
            have hPc : P.card = W0.card + W1.card + Z1.card := by
              rw [hP_eq_parts, card_union_of_disjoint hdj2, card_union_of_disjoint hdj3]
            omega
          omega
        have hhit_W2 : ((b ∩ W) \ (W \ W2)).Nonempty := Finset.card_pos.mp (by
          have hsp := card_sdiff_add_card_inter (b ∩ W) (W \ W2)
          have hle := card_le_card (inter_subset_right (s₁ := b ∩ W) (s₂ := W \ W2))
          omega)
        obtain ⟨w, hw⟩ := hhit_W2
        obtain ⟨hbw, hnw⟩ := mem_sdiff.mp hw
        obtain ⟨hwb, hwW⟩ := mem_inter.mp hbw
        have hwW2 : w ∈ W2 := by by_contra h; exact hnw (mem_sdiff.mpr ⟨hwW, h⟩)
        have hw2 : mkD4 L w = 2 := (mem_filter.mp hwW2).2
        have hnwB : w ∉ BAD4 := fun h => by
          rcases mem_union.mp h with hp | hz2
          · have := (mem_filter.mp hp).2; omega
          · exact Finset.disjoint_left.mp hdj_ZW (mem_filter.mp hz2).1 hwW
        have hsh_pos : 1 ≤ ((BAD4.erase w).filter fun y => ∃ b' ∈ L4', w ∈ b' ∧ y ∈ b').card :=
          Finset.card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdj_ZW (mem_filter.mp hz).1 (h ▸ hwW),
            mem_union_right _ hz⟩, b, hbL4', hwb, hzb⟩⟩
        have hs := hW_share w hwW
        rw [erase_eq_of_notMem hnwB] at hsh_pos hs
        rw [hw2] at hs; omega
    have hBAD4_4 : BAD4.card = 4 := by omega
    have hBAD4_eq : BAD4 = W1 ∪ Z2 := by
      ext v; simp only [BAD4, hP_eq_parts, mem_union]
      have hW0e : W0 = ∅ := card_eq_zero.mp hW0_Z1_zero.1
      have hZ1e : Z1 = ∅ := card_eq_zero.mp hW0_Z1_zero.2
      rw [hW0e, hZ1e]; simp
    have hW2_sh1 : ∀ w ∈ W2, ((BAD4).filter fun z => ∃ b ∈ L4', w ∈ b ∧ z ∈ b).card ≤ 1 := fun w hw => by
      have hwW := (mem_filter.mp hw).1; have hw2 := (mem_filter.mp hw).2
      have hnwB : w ∉ BAD4 := fun h => by
        rw [hBAD4_eq] at h; rcases mem_union.mp h with h1 | h2
        · have := (mem_filter.mp h1).2; omega
        · exact Finset.disjoint_left.mp hdj_ZW (mem_filter.mp h2).1 hwW
      have hs := hW_share w hwW
      rw [erase_eq_of_notMem hnwB, hw2, hBAD4_4] at hs; omega
    have hBAD4_d4' : ∀ x ∈ BAD4, (L4'.filter fun b => x ∈ b).card = 1 := fun x hx => by
      rw [hBAD4_eq] at hx
      rcases mem_union.mp hx with hxW1 | hxZ2
      · have hdx1 : mkD4 L x = 1 := (mem_filter.mp hxW1).2
        have hxW : x ∈ W := (mem_filter.mp hxW1).1
        have heq : L4'.filter (fun b => x ∈ b) = L.filter fun b => b.card = 4 ∧ x ∈ b := by
          ext b; simp only [L4', L4, mkL4, mem_filter, mem_erase]
          constructor
          · rintro ⟨⟨_, _, hL, h4⟩, hxb⟩; exact ⟨hL, h4, hxb⟩
          · rintro ⟨hL, h4, hxb⟩
            refine ⟨⟨?_, ?_, hL, h4⟩, hxb⟩
            · intro h; subst h; exact Finset.disjoint_left.mp hdj_ZW
                (mem_erase.mpr ⟨fun h' => hu_notW (h' ▸ hxW), mem_union_right _ hxb⟩) hxW
            · intro h; subst h; exact Finset.disjoint_left.mp hdj_ZW
                (mem_erase.mpr ⟨fun h' => hu_notW (h' ▸ hxW), mem_union_left _ hxb⟩) hxW
        rw [heq]; exact hdx1
      · obtain ⟨hxZ, hdx2⟩ := mem_filter.mp hxZ2
        have h1 : (L4.filter fun b => x ∈ b).card = 2 := by
          have heq : L4.filter (fun b => x ∈ b) = L.filter fun b => b.card = 4 ∧ x ∈ b := by
            ext b; simp only [L4, mkL4, mem_filter]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
          rw [heq]; exact hdx2
        have h12 : (({bu1, bu2} : Finset Block13).filter fun b => x ∈ b).card = 1 := by
          rcases mem_union.mp (mem_erase.mp hxZ).2 with hx1 | hx2
          · have hnot2 : x ∉ bu2 := fun h2 => (mem_erase.mp hxZ).1 (mem_singleton.mp (hbu_inter ▸ mem_inter.mpr ⟨hx1, h2⟩))
            rw [filter_insert, if_pos hx1, filter_singleton, if_neg hnot2]; rfl
          · have hnot1 : x ∉ bu1 := fun h1 => (mem_erase.mp hxZ).1 (mem_singleton.mp (hbu_inter ▸ mem_inter.mpr ⟨h1, hx2⟩))
            rw [filter_insert, if_neg hnot1, filter_singleton, if_pos hx2, card_singleton]
        have hsp := card_sdiff_add_card_inter (L4.filter fun b => x ∈ b) {bu1, bu2}
        have heq_sd : (L4.filter fun b => x ∈ b) \ {bu1, bu2} = L4'.filter fun b => x ∈ b := by
          ext b; simp only [L4', mem_sdiff, mem_filter, mem_erase, mem_insert, mem_singleton]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨fun h => h3 (Or.inr h), fun h => h3 (Or.inl h), h1⟩, h2⟩,
            fun ⟨⟨h2, h1, hL⟩, hx⟩ => ⟨⟨hL, hx⟩, fun h => h.elim h1 h2⟩⟩
        have heq_in : (L4.filter fun b => x ∈ b) ∩ {bu1, bu2} = ({bu1, bu2} : Finset Block13).filter fun b => x ∈ b := by
          ext b; simp only [mem_inter, mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨⟨_, hxb⟩, h⟩; exact ⟨h, hxb⟩
          · rintro ⟨h | h, hxb⟩
            · exact ⟨⟨h ▸ hbu1.1, hxb⟩, Or.inl h⟩
            · exact ⟨⟨h ▸ hbu2.1, hxb⟩, Or.inr h⟩
        rw [heq_sd, heq_in, h1, h12] at hsp; omega
    have hb_W2_bad1 : ∀ b ∈ L4', (b ∩ W2).Nonempty → (b ∩ BAD4).card ≤ 1 := by
      intro b hb ⟨w, hw⟩
      obtain ⟨hwb, hwW2⟩ := mem_inter.mp hw
      have hsub : b ∩ BAD4 ⊆ BAD4.filter fun z => ∃ b' ∈ L4', w ∈ b' ∧ z ∈ b' := fun z hz =>
        mem_filter.mpr ⟨(mem_inter.mp hz).2, b, hb, hwb, (mem_inter.mp hz).1⟩
      exact (card_le_card hsub).trans (hW2_sh1 w hwW2)
    by_cases hex_b0 : ∃ b0 ∈ L4', Disjoint b0 W2
    · obtain ⟨b0, hb0L4', hb0_disjW2⟩ := hex_b0
      have hb0_W_sub : b0 ∩ W ⊆ W1 := fun w hw => by
        obtain ⟨hwb0, hwW⟩ := mem_inter.mp hw
        have hnw2 : w ∉ W2 := fun h => Finset.disjoint_left.mp hb0_disjW2 hwb0 h
        have hnw0 : w ∉ W0 := by rw [card_eq_zero.mp hW0_Z1_zero.1]; exact notMem_empty w
        have := (hW_deg w hwW).2.1
        have hne0 : mkD4 L w ≠ 0 := fun h => hnw0 (mem_filter.mpr ⟨hwW, h⟩)
        have hne2 : mkD4 L w ≠ 2 := fun h => hnw2 (mem_filter.mpr ⟨hwW, h⟩)
        exact mem_filter.mpr ⟨hwW, by omega⟩
      have hW1_2 : W1.card = 2 := by
        have h1 := (hL4'_ZW b0 hb0L4').2.1
        have h2 := card_le_card hb0_W_sub; omega
      have hb0_W_eq : b0 ∩ W = W1 := eq_of_subset_of_card_le hb0_W_sub (by have := (hL4'_ZW b0 hb0L4').2.1; omega)
      have hZ2_2 : Z2.card = 2 := by omega
      have hW2_4 : W2.card = 4 := by omega
      have hL4'_22 : ∀ b ∈ L4', (b ∩ Z).card = 2 ∧ (b ∩ W).card = 2 := by
        have hsum10 : ∑ b ∈ L4', (b ∩ Z).card = 10 := by
          have h1 : ∑ z ∈ Z, mkD4 L z = ∑ b ∈ L4, (b ∩ Z).card := by
            have hstep : ∀ z ∈ Z, mkD4 L z = ∑ b ∈ L4, if z ∈ b then 1 else 0 := fun z _ => by
              dsimp only [mkD4]; rw [sum_boole, Nat.cast_id]; congr 1; ext b; simp only [L4, mkL4, mem_filter]
              exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
            rw [sum_congr rfl hstep, sum_comm]
            refine sum_congr rfl fun b _ => ?_
            rw [sum_boole, Nat.cast_id, Finset.inter_comm]
            congr 1
          have hsp : L4 = insert bu1 (insert bu2 L4') := by
            ext b; simp only [L4', mem_insert, mem_erase]
            by_cases h1' : b = bu1
            · subst h1'; simp [hbu1.1]
            · by_cases h2' : b = bu2
              · subst h2'; simp [hbu2.1, h1']
              · simp [h1', h2']
          rw [hsp, sum_insert (fun h => by
                rcases mem_insert.mp h with h | h
                · exact hbu12 h
                · exact (mem_erase.mp (mem_erase.mp h).2).1 rfl),
              sum_insert (fun h => (mem_erase.mp h).1 rfl)] at h1
          have hbu1Z : (bu1 ∩ Z).card = 3 := by
            have heq : bu1 ∩ Z = bu1.erase u := by
              ext z; simp only [Z, mem_inter, mem_erase, mem_union]
              exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, Or.inl h2⟩⟩
            rw [heq, card_erase_of_mem hbu1.2, (mem_filter.mp hbu1.1).2]
          have hbu2Z : (bu2 ∩ Z).card = 3 := by
            have heq : bu2 ∩ Z = bu2.erase u := by
              ext z; simp only [Z, mem_inter, mem_erase, mem_union]
              exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, Or.inr h2⟩⟩
            rw [heq, card_erase_of_mem hbu2.2, (mem_filter.mp hbu2.1).2]
          have hZ1_0 := hW0_Z1_zero.2
          rw [hbu1Z, hbu2Z] at h1
          change ∑ z ∈ Z, mkD4 L z = 3 + (3 + ∑ b ∈ L4', (b ∩ Z).card) at h1
          omega
        intro b hb
        have hle := (hL4'_ZW b hb).1
        have hsum_er : (b ∩ Z).card + ∑ b' ∈ L4'.erase b, (b' ∩ Z).card = 10 := by
          rw [add_sum_erase L4' (fun a => (a ∩ Z).card) hb, hsum10]
        have her_le : ∑ b' ∈ L4'.erase b, (b' ∩ Z).card ≤ 8 := by
          have := sum_le_sum (s := L4'.erase b) fun b' hb' => (hL4'_ZW b' (mem_erase.mp hb').2).1
          rw [sum_const, smul_eq_mul, card_erase_of_mem hb, hL4'_card] at this; omega
        have hZ2b : (b ∩ Z).card = 2 := by omega
        exact ⟨hZ2b, by have := (hL4'_ZW b hb).2.2; omega⟩
      have hb0_noZ2 : Disjoint b0 Z2 := by
        rw [Finset.disjoint_left]; intro z hzb0 hzZ2
        obtain ⟨w1a, w1b, hw1ab, hW1_eq⟩ := Finset.card_eq_two.mp hW1_2
        have hw1a_in : w1a ∈ b0 ∩ W := hb0_W_eq.symm ▸ (hW1_eq ▸ mem_insert_self w1a {w1b})
        have hw1b_in : w1b ∈ b0 ∩ W := hb0_W_eq.symm ▸ (hW1_eq ▸ mem_insert_of_mem (mem_singleton_self w1b))
        have hw1a_W1 : w1a ∈ W1 := hW1_eq ▸ mem_insert_self w1a {w1b}
        have hw1b_W1 : w1b ∈ W1 := hW1_eq ▸ mem_insert_of_mem (mem_singleton_self w1b)
        have hsub : ({w1b, z} : Block13) ⊆ (BAD4.erase w1a).filter fun y => ∃ b ∈ L4', w1a ∈ b ∧ y ∈ b := by
          intro y hy; rcases mem_insert.mp hy with rfl | hy
          · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hw1ab.symm, hBAD4_eq ▸ mem_union_left _ hw1b_W1⟩,
              b0, hb0L4', (mem_inter.mp hw1a_in).1, (mem_inter.mp hw1b_in).1⟩
          · rw [mem_singleton.mp hy]
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdj_ZW (mem_filter.mp hzZ2).1 (h ▸ (mem_inter.mp hw1a_in).2),
              hBAD4_eq ▸ mem_union_right _ hzZ2⟩, b0, hb0L4', (mem_inter.mp hw1a_in).1, hzb0⟩
        have hne_bz : w1b ≠ z := fun h => Finset.disjoint_left.mp hdj_ZW (mem_filter.mp hzZ2).1 (h ▸ (mem_inter.mp hw1b_in).2)
        have h2 : 2 ≤ ((BAD4.erase w1a).filter fun y => ∃ b ∈ L4', w1a ∈ b ∧ y ∈ b).card :=
          (card_pair hne_bz).symm.trans_le (card_le_card hsub)
        have hs := hW_share w1a (mem_inter.mp hw1a_in).2
        rw [card_erase_of_mem (hBAD4_eq ▸ mem_union_left _ hw1a_W1), hBAD4_4, (mem_filter.mp hw1a_W1).2] at hs
        omega
      have hother_W2 : ∀ b ∈ L4'.erase b0, b ∩ W ⊆ W2 ∧ (b ∩ W2).card = 2 := by
        intro b hb
        have hbL4' := (mem_erase.mp hb).2; have hneb0 := (mem_erase.mp hb).1
        have hsub : b ∩ W ⊆ W2 := fun w hw => by
          obtain ⟨hwb, hwW⟩ := mem_inter.mp hw
          have hnw0 : w ∉ W0 := by rw [card_eq_zero.mp hW0_Z1_zero.1]; exact notMem_empty w
          have hnw1 : w ∉ W1 := fun hw1 => by
            have hwb0 : w ∈ b0 := (mem_inter.mp (hb0_W_eq.symm ▸ hw1)).1
            have h1 := hBAD4_d4' w (hBAD4_eq ▸ mem_union_left _ hw1)
            have h2 : 2 ≤ (L4'.filter fun a => w ∈ a).card := (card_pair hneb0).symm.trans_le (card_le_card (fun a ha => by
              rcases mem_insert.mp ha with rfl | ha
              · exact mem_filter.mpr ⟨hbL4', hwb⟩
              · rw [mem_singleton.mp ha]; exact mem_filter.mpr ⟨hb0L4', hwb0⟩))
            omega
          have := (hW_deg w hwW).2.1
          have hne0 : mkD4 L w ≠ 0 := fun h => hnw0 (mem_filter.mpr ⟨hwW, h⟩)
          have hne1 : mkD4 L w ≠ 1 := fun h => hnw1 (mem_filter.mpr ⟨hwW, h⟩)
          exact mem_filter.mpr ⟨hwW, by omega⟩
        have heq : b ∩ W2 = b ∩ W := eq_of_subset_of_card_le
          (fun w hw => mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_filter.mp (mem_inter.mp hw).2).1⟩)
          (card_le_card fun w hw => mem_inter.mpr ⟨(mem_inter.mp hw).1, hsub hw⟩)
        exact ⟨hsub, by rw [heq]; exact (hL4'_22 b hbL4').2⟩
      obtain ⟨z1, z2, hz12, hZ2_eq⟩ := Finset.card_eq_two.mp hZ2_2
      have hz1 : z1 ∈ Z2 := hZ2_eq ▸ mem_insert_self z1 {z2}
      have hz2 : z2 ∈ Z2 := hZ2_eq ▸ mem_insert_of_mem (mem_singleton_self z2)
      obtain ⟨b1, hb1L4', hz1b1⟩ := hZ2_blk z1 hz1
      obtain ⟨b2, hb2L4', hz2b2⟩ := hZ2_blk z2 hz2
      have hb1_ne0 : b1 ≠ b0 := fun h => Finset.disjoint_left.mp hb0_noZ2 (h ▸ hz1b1) hz1
      have hb2_ne0 : b2 ≠ b0 := fun h => Finset.disjoint_left.mp hb0_noZ2 (h ▸ hz2b2) hz2
      have hb12_ne : b1 ≠ b2 := fun h => by
        subst h
        have hneW2 : (b1 ∩ W2).Nonempty := Finset.card_pos.mp (by rw [(hother_W2 b1 (mem_erase.mpr ⟨hb1_ne0, hb1L4'⟩)).2]; decide)
        have h2 : 2 ≤ (b1 ∩ BAD4).card := (card_pair hz12).symm.trans_le (card_le_card fun y hy => by
          rcases mem_insert.mp hy with rfl | hy
          · exact mem_inter.mpr ⟨hz1b1, hBAD4_eq ▸ mem_union_right _ hz1⟩
          · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨hz2b2, hBAD4_eq ▸ mem_union_right _ hz2⟩)
        have := hb_W2_bad1 b1 hb1L4' hneW2; omega
      have hdj_b12W : Disjoint (b1 ∩ W2) (b2 ∩ W2) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have hwW2 := (mem_inter.mp hw1).2
        have h2 : 2 ≤ (BAD4.filter fun y => ∃ b ∈ L4', w ∈ b ∧ y ∈ b).card :=
          (card_pair hz12).symm.trans_le (card_le_card fun y hy => by
            rcases mem_insert.mp hy with rfl | hy
            · exact mem_filter.mpr ⟨hBAD4_eq ▸ mem_union_right _ hz1, b1, hb1L4', (mem_inter.mp hw1).1, hz1b1⟩
            · rw [mem_singleton.mp hy]
              exact mem_filter.mpr ⟨hBAD4_eq ▸ mem_union_right _ hz2, b2, hb2L4', (mem_inter.mp hw2).1, hz2b2⟩)
        have := hW2_sh1 w hwW2; omega
      have hW2_un : (b1 ∩ W2) ∪ (b2 ∩ W2) = W2 := eq_of_subset_of_card_le
        (union_subset inter_subset_right inter_subset_right)
        (by rw [card_union_of_disjoint hdj_b12W, (hother_W2 b1 (mem_erase.mpr ⟨hb1_ne0, hb1L4'⟩)).2,
                (hother_W2 b2 (mem_erase.mpr ⟨hb2_ne0, hb2L4'⟩)).2, hW2_4])
      let Lrem := ((L4'.erase b0).erase b1).erase b2
      have hLrem_2 : Lrem.card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hb12_ne.symm, mem_erase.mpr ⟨hb2_ne0, hb2L4'⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hb1_ne0, hb1L4'⟩), card_erase_of_mem hb0L4', hL4'_card]
      obtain ⟨b3, b4, hb34, hLrem_eq⟩ := Finset.card_eq_two.mp hLrem_2
      have hb34_disjZ : ∀ b ∈ ({b3, b4} : Finset Block13), Disjoint (b ∩ Z) ((b1 ∩ Z) ∪ (b2 ∩ Z)) := by
        intro b hb
        have hbL : b ∈ Lrem := hLrem_eq ▸ hb
        have hneb2 := (mem_erase.mp hbL).1
        have hneb1 := (mem_erase.mp (mem_erase.mp hbL).2).1
        have hneb0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hbL).2).2).1
        have hbL4' := (mem_erase.mp (mem_erase.mp (mem_erase.mp hbL).2).2).2
        have hbL_m : b ∈ L := (mem_filter.mp (mem_erase.mp (mem_erase.mp hbL4').2).2).1
        have hb1L : b1 ∈ L := (mem_filter.mp (mem_erase.mp (mem_erase.mp hb1L4').2).2).1
        have hb2L : b2 ∈ L := (mem_filter.mp (mem_erase.mp (mem_erase.mp hb2L4').2).2).1
        have hbW2 : (b ∩ W2).card = 2 := (hother_W2 b (mem_erase.mpr ⟨hneb0, hbL4'⟩)).2
        have hsp : (b ∩ (b1 ∩ W2)).card + (b ∩ (b2 ∩ W2)).card = 2 := by
          rw [← card_union_of_disjoint (hdj_b12W.mono inter_subset_right inter_subset_right),
              ← inter_union_distrib_left, hW2_un, hbW2]
        have hle1 : (b ∩ (b1 ∩ W2)).card ≤ 1 :=
          (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩)).trans (hlin b hbL_m b1 hb1L hneb1)
        have hle2 : (b ∩ (b2 ∩ W2)).card ≤ 1 :=
          (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩)).trans (hlin b hbL_m b2 hb2L hneb2)
        obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (show 0 < (b ∩ (b1 ∩ W2)).card by omega)
        obtain ⟨w2, hw2⟩ := Finset.card_pos.mp (show 0 < (b ∩ (b2 ∩ W2)).card by omega)
        rw [Finset.disjoint_left]; intro z hz hz12
        rcases mem_union.mp hz12 with hz1' | hz2'
        · have hne_zw : z ≠ w1 := fun h => Finset.disjoint_left.mp hdj_ZW (mem_inter.mp hz).2 (h ▸ (mem_filter.mp (mem_inter.mp (mem_inter.mp hw1).2).2).1)
          have h2 : 2 ≤ (b ∩ b1).card := (card_pair hne_zw).symm.trans_le (card_le_card fun y hy => by
            rcases mem_insert.mp hy with rfl | hy
            · exact mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp hz1').1⟩
            · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp (mem_inter.mp hw1).2).1⟩)
          have := hlin b hbL_m b1 hb1L hneb1; omega
        · have hne_zw : z ≠ w2 := fun h => Finset.disjoint_left.mp hdj_ZW (mem_inter.mp hz).2 (h ▸ (mem_filter.mp (mem_inter.mp (mem_inter.mp hw2).2).2).1)
          have h2 : 2 ≤ (b ∩ b2).card := (card_pair hne_zw).symm.trans_le (card_le_card fun y hy => by
            rcases mem_insert.mp hy with rfl | hy
            · exact mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp hz2').1⟩
            · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨(mem_inter.mp hw2).1, (mem_inter.mp (mem_inter.mp hw2).2).1⟩)
          have := hlin b hbL_m b2 hb2L hneb2; omega
      have hb3L4' : b3 ∈ L4' := (mem_erase.mp (mem_erase.mp (mem_erase.mp (hLrem_eq ▸ mem_insert_self b3 {b4})).2).2).2
      have hb4L4' : b4 ∈ L4' := (mem_erase.mp (mem_erase.mp (mem_erase.mp (hLrem_eq ▸ mem_insert_of_mem (mem_singleton_self b4))).2).2).2
      have hb1Z2 := (hL4'_22 b1 hb1L4').1; have hb2Z2 := (hL4'_22 b2 hb2L4').1
      have hU_ge3 : 3 ≤ ((b1 ∩ Z) ∪ (b2 ∩ Z)).card := by
        have h1 := card_union_add_card_inter (b1 ∩ Z) (b2 ∩ Z)
        have hi : ((b1 ∩ Z) ∩ (b2 ∩ Z)).card ≤ 1 := (card_le_card (fun x hx =>
          mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩)).trans
            (hlin b1 (mem_filter.mp (mem_erase.mp (mem_erase.mp hb1L4').2).2).1
                  b2 (mem_filter.mp (mem_erase.mp (mem_erase.mp hb2L4').2).2).1 hb12_ne)
        omega
      by_cases hU4 : ((b1 ∩ Z) ∪ (b2 ∩ Z)).card = 4
      · let Zrem := Z \ ((b1 ∩ Z) ∪ (b2 ∩ Z))
        have hZrem_2 : Zrem.card = 2 := by
          have hsub : (b1 ∩ Z) ∪ (b2 ∩ Z) ⊆ Z := union_subset inter_subset_right inter_subset_right
          have hsp := card_sdiff_add_card_inter Z ((b1 ∩ Z) ∪ (b2 ∩ Z))
          rw [Finset.inter_eq_right.mpr hsub, hZ_card, hU4] at hsp
          change Zrem.card + 4 = 6 at hsp; omega
        have h3eq : b3 ∩ Z = Zrem := eq_of_subset_of_card_le
          (fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
            Finset.disjoint_left.mp (hb34_disjZ b3 (mem_insert_self _ _)) hx⟩)
          (by rw [hZrem_2, (hL4'_22 b3 hb3L4').1])
        have h4eq : b4 ∩ Z = Zrem := eq_of_subset_of_card_le
          (fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
            Finset.disjoint_left.mp (hb34_disjZ b4 (mem_insert_of_mem (mem_singleton_self _))) hx⟩)
          (by rw [hZrem_2, (hL4'_22 b4 hb4L4').1])
        have h2 : 2 ≤ (b3 ∩ b4).card := by
          have hsub : Zrem ⊆ b3 ∩ b4 := fun x hx =>
            mem_inter.mpr ⟨(mem_inter.mp (h3eq.symm ▸ hx)).1, (mem_inter.mp (h4eq.symm ▸ hx)).1⟩
          exact hZrem_2 ▸ card_le_card hsub
        have h1 := hlin b3 (mem_filter.mp (mem_erase.mp (mem_erase.mp hb3L4').2).2).1
          b4 (mem_filter.mp (mem_erase.mp (mem_erase.mp hb4L4').2).2).1 hb34
        omega
      · have hU3 : ((b1 ∩ Z) ∪ (b2 ∩ Z)).card = 3 := by
          have := card_union_le (b1 ∩ Z) (b2 ∩ Z); omega
        have hi1 : ((b1 ∩ Z) ∩ (b2 ∩ Z)).card = 1 := by
          have := card_union_add_card_inter (b1 ∩ Z) (b2 ∩ Z); omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < ((b1 ∩ Z) ∩ (b2 ∩ Z)).card by omega)
        have hyb1 := (mem_inter.mp (mem_inter.mp hy).1).1
        have hyb2 := (mem_inter.mp (mem_inter.mp hy).2).1
        have hyZ := (mem_inter.mp (mem_inter.mp hy).1).2
        have hL4'_hit_bu : ∀ b ∈ L4', (b ∩ bu1.erase u).card = 1 ∧ (b ∩ bu2.erase u).card = 1 := by
          intro b hb
          have hne1 := (mem_erase.mp (mem_erase.mp hb).2).1
          have hne2 := (mem_erase.mp hb).1
          have hbL := (mem_filter.mp (mem_erase.mp (mem_erase.mp hb).2).2).1
          have h1 : (b ∩ bu1.erase u).card ≤ 1 := (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_erase.mp (mem_inter.mp hx).2).2⟩)).trans
            (hlin b hbL bu1 (mem_filter.mp hbu1.1).1 hne1)
          have h2 : (b ∩ bu2.erase u).card ≤ 1 := (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_erase.mp (mem_inter.mp hx).2).2⟩)).trans
            (hlin b hbL bu2 (mem_filter.mp hbu2.1).1 hne2)
          have hdj : Disjoint (bu1.erase u) (bu2.erase u) := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            exact (mem_erase.mp hz1).1 (mem_singleton.mp (hbu_inter ▸ mem_inter.mpr ⟨(mem_erase.mp hz1).2, (mem_erase.mp hz2).2⟩))
          have hun : (bu1.erase u) ∪ (bu2.erase u) = Z := by
            ext z; simp only [Z, mem_union, mem_erase]
            exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩),
              fun ⟨h1, h2⟩ => h2.elim (fun h => Or.inl ⟨h1, h⟩) (fun h => Or.inr ⟨h1, h⟩)⟩
          have hsp : (b ∩ bu1.erase u).card + (b ∩ bu2.erase u).card = 2 := by
            rw [← card_union_of_disjoint (hdj.mono inter_subset_right inter_subset_right),
                ← inter_union_distrib_left, hun, (hL4'_22 b hb).1]
          omega
        have hkill_bu : ∀ bu : Block13, bu ∈ L4 → u ∈ bu → z1 ∈ bu.erase u → z2 ∈ bu.erase u →
            (∀ b ∈ L4', (b ∩ bu.erase u).card = 1) → False := by
          intro bu hbuL4 hubu hz1bu hz2bu hhit
          have hbu3 : (bu.erase u).card = 3 := by rw [card_erase_of_mem hubu, (mem_filter.mp hbuL4).2]
          have hrem1 : ((bu.erase u) \ {z1, z2}).card = 1 := by
            have hsub : ({z1, z2} : Block13) ⊆ bu.erase u := insert_subset hz1bu (singleton_subset_iff.mpr hz2bu)
            have hsp := card_sdiff_add_card_inter (bu.erase u) {z1, z2}
            rw [Finset.inter_eq_right.mpr hsub, card_pair hz12, hbu3] at hsp; omega
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hrem1
          have hxbu : x ∈ bu := (mem_erase.mp (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).1).2
          have hxin : ∀ b ∈ ({b0, b3, b4} : Finset Block13), x ∈ b := fun b hb => by
            have hbL4' : b ∈ L4' := by
              rcases mem_insert.mp hb with rfl | hb'
              · exact hb0L4'
              · rcases mem_insert.mp hb' with rfl | hb''
                · exact hb3L4'
                · rw [mem_singleton.mp hb'']; exact hb4L4'
            obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (b ∩ bu.erase u).card by rw [hhit b hbL4']; decide)
            obtain ⟨hqb, hqbu⟩ := mem_inter.mp hq
            have hq_notZ2 : q ∉ ({z1, z2} : Block13) := fun hq12 => by
              have hqZ2 : q ∈ Z2 := hZ2_eq.symm ▸ hq12
              rcases mem_insert.mp hb with rfl | hb'
              · exact Finset.disjoint_left.mp hb0_noZ2 hqb hqZ2
              · have hqZ : q ∈ Z := (mem_filter.mp hqZ2).1
                have hq12' : q ∈ (b1 ∩ Z) ∪ (b2 ∩ Z) := by
                  rcases mem_insert.mp hq12 with rfl | h'
                  · exact mem_union_left _ (mem_inter.mpr ⟨hz1b1, hqZ⟩)
                  · have hqz2 := mem_singleton.mp h'; subst hqz2
                    exact mem_union_right _ (mem_inter.mpr ⟨hz2b2, hqZ⟩)
                exact Finset.disjoint_left.mp (hb34_disjZ b hb') (mem_inter.mpr ⟨hqb, hqZ⟩) hq12'
            have hqx : q = x := mem_singleton.mp (hx_eq ▸ mem_sdiff.mpr ⟨hqbu, hq_notZ2⟩)
            exact hqx ▸ hqb
          have h4blks : ({bu, b0, b3, b4} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ x ∈ b := by
            intro b hb
            rcases mem_insert.mp hb with rfl | hb'
            · exact mem_filter.mpr ⟨(mem_filter.mp hbuL4).1, (mem_filter.mp hbuL4).2, hxbu⟩
            · have hbL4' : b ∈ L4' := by
                rcases mem_insert.mp hb' with rfl | hb''
                · exact hb0L4'
                · rcases mem_insert.mp hb'' with rfl | hb'''
                  · exact hb3L4'
                  · rw [mem_singleton.mp hb''']; exact hb4L4'
              have hbL4 := (mem_erase.mp (mem_erase.mp hbL4').2).2
              exact mem_filter.mpr ⟨(mem_filter.mp hbL4).1, (mem_filter.mp hbL4).2, hxin b hb'⟩
          have hb0_ne3 : b0 ≠ b3 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (hLrem_eq ▸ mem_insert_self b3 {b4})).2).2).1.symm
          have hb0_ne4 : b0 ≠ b4 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (hLrem_eq ▸ mem_insert_of_mem (mem_singleton_self b4))).2).2).1.symm
          have hbu_notL4' : bu ∉ L4' := fun h => hL4'_nou bu h hubu
          have hcard4 : ({bu, b0, b3, b4} : Finset Block13).card = 4 := by
            rw [card_insert_of_notMem (fun h => by
                  rcases mem_insert.mp h with rfl | h; exact hbu_notL4' hb0L4'
                  rcases mem_insert.mp h with rfl | h; exact hbu_notL4' hb3L4'
                  rw [mem_singleton.mp h] at hbu_notL4'; exact hbu_notL4' hb4L4'),
                card_insert_of_notMem (fun h => by
                  rcases mem_insert.mp h with h | h; exact hb0_ne3 h; exact hb0_ne4 (mem_singleton.mp h)),
                card_pair hb34]
          have hdx4 : 4 ≤ mkD4 L x := hcard4 ▸ card_le_card h4blks
          have := hd4_le3 x; omega
        have hz1_ney : z1 ≠ y := fun h => by
          subst h; have h1 := hBAD4_d4' z1 (hBAD4_eq ▸ mem_union_right _ hz1)
          have h2 : 2 ≤ (L4'.filter fun b => z1 ∈ b).card := (card_pair hb12_ne).symm.trans_le (card_le_card fun b hb => by
            rcases mem_insert.mp hb with rfl | hb
            · exact mem_filter.mpr ⟨hb1L4', hyb1⟩
            · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨hb2L4', hyb2⟩)
          omega
        have hz2_ney : z2 ≠ y := fun h => by
          subst h; have h1 := hBAD4_d4' z2 (hBAD4_eq ▸ mem_union_right _ hz2)
          have h2 : 2 ≤ (L4'.filter fun b => z2 ∈ b).card := (card_pair hb12_ne).symm.trans_le (card_le_card fun b hb => by
            rcases mem_insert.mp hb with rfl | hb
            · exact mem_filter.mpr ⟨hb1L4', hyb1⟩
            · rw [mem_singleton.mp hb]; exact mem_filter.mpr ⟨hb2L4', hyb2⟩)
          omega
        rcases mem_union.mp (mem_erase.mp hyZ).2 with hy1 | hy2
        · have hz1_bu2 : z1 ∈ bu2.erase u := by
            rcases mem_union.mp (mem_erase.mp (mem_filter.mp hz1).1).2 with h1 | h2
            · exfalso; have h2c : 2 ≤ (b1 ∩ bu1.erase u).card := (card_pair hz1_ney).symm.trans_le (card_le_card fun q hq => by
                rcases mem_insert.mp hq with rfl | hq
                · exact mem_inter.mpr ⟨hz1b1, mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hz1).1).1, h1⟩⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hyb1, mem_erase.mpr ⟨(mem_erase.mp hyZ).1, hy1⟩⟩)
              have := (hL4'_hit_bu b1 hb1L4').1; omega
            · exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hz1).1).1, h2⟩
          have hz2_bu2 : z2 ∈ bu2.erase u := by
            rcases mem_union.mp (mem_erase.mp (mem_filter.mp hz2).1).2 with h1 | h2
            · exfalso; have h2c : 2 ≤ (b2 ∩ bu1.erase u).card := (card_pair hz2_ney).symm.trans_le (card_le_card fun q hq => by
                rcases mem_insert.mp hq with rfl | hq
                · exact mem_inter.mpr ⟨hz2b2, mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hz2).1).1, h1⟩⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hyb2, mem_erase.mpr ⟨(mem_erase.mp hyZ).1, hy1⟩⟩)
              have := (hL4'_hit_bu b2 hb2L4').1; omega
            · exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hz2).1).1, h2⟩
          exact hkill_bu bu2 hbu2.1 hbu2.2 hz1_bu2 hz2_bu2 fun b hb => (hL4'_hit_bu b hb).2
        · have hz1_bu1 : z1 ∈ bu1.erase u := by
            rcases mem_union.mp (mem_erase.mp (mem_filter.mp hz1).1).2 with h1 | h2
            · exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hz1).1).1, h1⟩
            · exfalso; have h2c : 2 ≤ (b1 ∩ bu2.erase u).card := (card_pair hz1_ney).symm.trans_le (card_le_card fun q hq => by
                rcases mem_insert.mp hq with rfl | hq
                · exact mem_inter.mpr ⟨hz1b1, mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hz1).1).1, h2⟩⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hyb1, mem_erase.mpr ⟨(mem_erase.mp hyZ).1, hy2⟩⟩)
              have := (hL4'_hit_bu b1 hb1L4').2; omega
          have hz2_bu1 : z2 ∈ bu1.erase u := by
            rcases mem_union.mp (mem_erase.mp (mem_filter.mp hz2).1).2 with h1 | h2
            · exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hz2).1).1, h1⟩
            · exfalso; have h2c : 2 ≤ (b2 ∩ bu2.erase u).card := (card_pair hz2_ney).symm.trans_le (card_le_card fun q hq => by
                rcases mem_insert.mp hq with rfl | hq
                · exact mem_inter.mpr ⟨hz2b2, mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hz2).1).1, h2⟩⟩
                · rw [mem_singleton.mp hq]; exact mem_inter.mpr ⟨hyb2, mem_erase.mpr ⟨(mem_erase.mp hyZ).1, hy2⟩⟩)
              have := (hL4'_hit_bu b2 hb2L4').2; omega
          exact hkill_bu bu1 hbu1.1 hbu1.2 hz1_bu1 hz2_bu1 fun b hb => (hL4'_hit_bu b hb).1
    · have hall_bad1 : ∀ b ∈ L4', (b ∩ BAD4).card ≤ 1 := fun b hb =>
        hb_W2_bad1 b hb (Finset.not_disjoint_iff_nonempty_inter.mp fun hdj => hex_b0 ⟨b, hb, hdj⟩)
      have hlhs : ∑ w ∈ W2, (BAD4.filter fun x => ∃ b ∈ L4', w ∈ b ∧ x ∈ b).card ≤ W2.card := by
        have := sum_le_sum hW2_sh1; rwa [sum_const, smul_eq_mul, mul_one] at this
      have hW_eq_12 : W = W1 ∪ W2 := by
        ext w; simp only [W1, W2, mem_union, mem_filter]
        constructor
        · intro hw
          have hnw0 : w ∉ W0 := by rw [card_eq_zero.mp hW0_Z1_zero.1]; exact notMem_empty w
          have hne0 : mkD4 L w ≠ 0 := fun h => hnw0 (mem_filter.mpr ⟨hw, h⟩)
          have := (hW_deg w hw).2.1
          by_cases h1 : mkD4 L w = 1; exact Or.inl ⟨hw, h1⟩; exact Or.inr ⟨hw, by omega⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdj_W12 : Disjoint W1 W2 := by
        rw [Finset.disjoint_left]; intro w h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hx_w2_ge : ∀ x ∈ BAD4, (if x ∈ Z2 then 2 else 1) ≤ (W2.filter fun w => ∃ b ∈ L4', w ∈ b ∧ x ∈ b).card := by
        intro x hx
        obtain ⟨bx, hbx_eq⟩ := Finset.card_eq_one.mp (hBAD4_d4' x hx)
        have hbx_m := mem_filter.mp (hbx_eq ▸ mem_singleton_self bx)
        have hbxL4' := hbx_m.1; have hxbx := hbx_m.2
        have hsub : bx ∩ W2 ⊆ W2.filter fun w => ∃ b ∈ L4', w ∈ b ∧ x ∈ b := fun w hw =>
          mem_filter.mpr ⟨(mem_inter.mp hw).2, bx, hbxL4', (mem_inter.mp hw).1, hxbx⟩
        have hle := card_le_card hsub
        have hsp : (bx ∩ W1).card + (bx ∩ W2).card = (bx ∩ W).card := by
          rw [← card_union_of_disjoint (hdj_W12.mono inter_subset_right inter_subset_right),
              ← inter_union_distrib_left, ← hW_eq_12]
        have hbxW := (hL4'_ZW bx hbxL4').2.1
        have hbxW1_le : (bx ∩ W1).card ≤ (if x ∈ Z2 then 0 else 1) := by
          split_ifs with hxZ2
          · refine Nat.le_of_eq (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => ?_))
            obtain ⟨hwbx, hwW1⟩ := mem_inter.mp hw
            have hne : x ≠ w := fun h => Finset.disjoint_left.mp hdj_ZW (mem_filter.mp hxZ2).1 (h ▸ (mem_filter.mp hwW1).1)
            have h2 : 2 ≤ (bx ∩ BAD4).card := (card_pair hne).symm.trans_le (card_le_card fun y hy => by
              rcases mem_insert.mp hy with rfl | hy
              · exact mem_inter.mpr ⟨hxbx, hx⟩
              · rw [mem_singleton.mp hy]; exact mem_inter.mpr ⟨hwbx, hBAD4_eq ▸ mem_union_left _ hwW1⟩)
            have := hall_bad1 bx hbxL4'; omega
          · exact (card_le_card fun w hw =>
              mem_inter.mpr ⟨(mem_inter.mp hw).1, hBAD4_eq ▸ mem_union_left _ (mem_inter.mp hw).2⟩).trans (hall_bad1 bx hbxL4')
        split_ifs at hbxW1_le ⊢ <;> omega
      have hswap : ∑ w ∈ W2, (BAD4.filter fun x => ∃ b ∈ L4', w ∈ b ∧ x ∈ b).card =
          ∑ x ∈ BAD4, (W2.filter fun w => ∃ b ∈ L4', w ∈ b ∧ x ∈ b).card := by
        have h1 : ∀ w ∈ W2, (BAD4.filter fun x => ∃ b ∈ L4', w ∈ b ∧ x ∈ b).card =
            ∑ x ∈ BAD4, if ∃ b ∈ L4', w ∈ b ∧ x ∈ b then 1 else 0 := fun _ _ => by rw [sum_boole, Nat.cast_id]
        have h2 : ∀ x ∈ BAD4, (W2.filter fun w => ∃ b ∈ L4', w ∈ b ∧ x ∈ b).card =
            ∑ w ∈ W2, if ∃ b ∈ L4', w ∈ b ∧ x ∈ b then 1 else 0 := fun _ _ => by rw [sum_boole, Nat.cast_id]
        rw [sum_congr rfl h1, sum_comm, sum_congr rfl fun x hx => (h2 x hx).symm]
      have hrhs : 2 * Z2.card + W1.card ≤ ∑ x ∈ BAD4, (W2.filter fun w => ∃ b ∈ L4', w ∈ b ∧ x ∈ b).card := by
        have hdj_WZ : Disjoint W1 Z2 := hdj_ZW.symm.mono (filter_subset _ _) (filter_subset _ _)
        have hle : ∑ x ∈ W1 ∪ Z2, (if x ∈ Z2 then 2 else 1) ≤ ∑ x ∈ BAD4, (W2.filter fun w => ∃ b ∈ L4', w ∈ b ∧ x ∈ b).card := by
          rw [← hBAD4_eq]; exact sum_le_sum hx_w2_ge
        have hW1s : ∑ x ∈ W1, (if x ∈ Z2 then 2 else 1) = W1.card := by
          rw [sum_congr rfl fun x hx => if_neg (Finset.disjoint_left.mp hdj_WZ hx), sum_const, smul_eq_mul, mul_one]
        have hZ2s : ∑ x ∈ Z2, (if x ∈ Z2 then 2 else 1) = 2 * Z2.card := by
          rw [sum_congr rfl fun x hx => if_pos hx, sum_const, smul_eq_mul, mul_comm]
        rw [sum_union hdj_WZ, hW1s, hZ2s] at hle; omega
      omega
  · -- CASE 2: k4 = 2!
    have hk4_2 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card = 2 := by omega
    obtain ⟨x1, x2, hx12, hK4_eq⟩ := Finset.card_eq_two.mp hk4_2
    have hx1_in : x1 ∈ Finset.univ.filter (fun v : Fin 13 => mkD4 L v = 4) := hK4_eq.symm ▸ mem_insert_self x1 {x2}
    have hx2_in : x2 ∈ Finset.univ.filter (fun v : Fin 13 => mkD4 L v = 4) := hK4_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x2)
    have hx1_4 : mkD4 L x1 = 4 := (mem_filter.mp hx1_in).2
    have hx2_4 : mkD4 L x2 = 4 := (mem_filter.mp hx2_in).2
    have hx1_d30 : mkD3 L x1 = 0 := by have := deg_eq_12_gen L hsize hlin hcov hb4 x1; change mkD2 L x1 + 3 * mkD4 L x1 + 2 * mkD3 L x1 = 12 at this; omega
    have hx2_d30 : mkD3 L x2 = 0 := by have := deg_eq_12_gen L hsize hlin hcov hb4 x2; change mkD2 L x2 + 3 * mkD4 L x2 + 2 * mkD3 L x2 = 12 at this; omega
    let Lx1 := L4.filter fun b => x1 ∈ b
    let Lx2 := L4.filter fun b => x2 ∈ b
    have hLx1_4 : Lx1.card = 4 := by
      have heq : Lx1 = L.filter fun b => b.card = 4 ∧ x1 ∈ b := by
        ext b; simp only [Lx1, L4, mkL4, mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq]; exact hx1_4
    have hLx2_4 : Lx2.card = 4 := by
      have heq : Lx2 = L.filter fun b => b.card = 4 ∧ x2 ∈ b := by
        ext b; simp only [Lx2, L4, mkL4, mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq]; exact hx2_4
    have hLx12_1 : (Lx1 ∩ Lx2).card = 1 := by
      have hge1 : 1 ≤ (Lx1 ∩ Lx2).card := by
        have h1 := card_union_add_card_inter Lx1 Lx2
        have h2 : (Lx1 ∪ Lx2).card ≤ 7 := hn4 ▸ card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        omega
      have hle1 : (Lx1 ∩ Lx2).card ≤ 1 := by
        by_contra hgt1
        obtain ⟨S, hSs, hSc⟩ := Finset.exists_subset_card_eq (show 2 ≤ (Lx1 ∩ Lx2).card by omega)
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hSc
        have ha := mem_inter.mp (hSs (mem_insert_self a {b}))
        have hb := mem_inter.mp (hSs (mem_insert_of_mem (mem_singleton_self b)))
        have hsub : ({x1, x2} : Block13) ⊆ a ∩ b := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨(mem_filter.mp ha.1).2, (mem_filter.mp hb.1).2⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp ha.2).2, (mem_filter.mp hb.2).2⟩
        have h2 := (card_pair hx12).symm.trans_le (card_le_card hsub)
        have h1 := hlin a (mem_filter.mp (mem_filter.mp ha.1).1).1 b (mem_filter.mp (mem_filter.mp hb.1).1).1 hab
        omega
      omega
    obtain ⟨B12, hB12_eq⟩ := Finset.card_eq_one.mp hLx12_1
    have hB12_m := mem_inter.mp (hB12_eq ▸ mem_singleton_self B12)
    have hB12_L4 : B12 ∈ L4 := (mem_filter.mp hB12_m.1).1
    have hB12_x12 : x1 ∈ B12 ∧ x2 ∈ B12 := ⟨(mem_filter.mp hB12_m.1).2, (mem_filter.mp hB12_m.2).2⟩
    let Rset := Lx1.erase B12
    let Cset := Lx2.erase B12
    have hR3 : Rset.card = 3 := by rw [card_erase_of_mem hB12_m.1, hLx1_4]
    have hC3 : Cset.card = 3 := by rw [card_erase_of_mem hB12_m.2, hLx2_4]
    have hdj_RC : Disjoint Rset Cset := by
      rw [Finset.disjoint_left]; intro b hbR hbC
      have hm : b ∈ ({B12} : Finset Block13) := hB12_eq ▸ mem_inter.mpr ⟨(mem_erase.mp hbR).2, (mem_erase.mp hbC).2⟩
      exact (mem_erase.mp hbR).1 (mem_singleton.mp hm)
    have hL4_part : L4 = insert B12 (Rset ∪ Cset) := by
      refine (eq_of_subset_of_card_le (insert_subset hB12_L4 (union_subset
        ((erase_subset _ _).trans (filter_subset _ _)) ((erase_subset _ _).trans (filter_subset _ _)))) ?_).symm
      rw [card_insert_of_notMem (fun h => by rcases mem_union.mp h with h | h; exact (mem_erase.mp h).1 rfl; exact (mem_erase.mp h).1 rfl),
          card_union_of_disjoint hdj_RC, hR3, hC3, hn4]
    have hB12_rem2 : (B12 \ {x1, x2}).card = 2 := by
      have hsub : ({x1, x2} : Block13) ⊆ B12 := insert_subset hB12_x12.1 (singleton_subset_iff.mpr hB12_x12.2)
      have hsp := card_sdiff_add_card_inter B12 {x1, x2}
      rw [Finset.inter_eq_right.mpr hsub, card_pair hx12, (mem_filter.mp hB12_L4).2] at hsp; omega
    obtain ⟨p1, p2, hp12, hB12_p⟩ := Finset.card_eq_two.mp hB12_rem2
    have hp1_B : p1 ∈ B12 ∧ p1 ≠ x1 ∧ p1 ≠ x2 := by
      have hm := mem_sdiff.mp (hB12_p ▸ mem_insert_self p1 {p2})
      exact ⟨hm.1, fun h => hm.2 (h ▸ mem_insert_self _ _), fun h => hm.2 (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
    have hp2_B : p2 ∈ B12 ∧ p2 ≠ x1 ∧ p2 ≠ x2 := by
      have hm := mem_sdiff.mp (hB12_p ▸ mem_insert_of_mem (mem_singleton_self p2))
      exact ⟨hm.1, fun h => hm.2 (h ▸ mem_insert_self _ _), fun h => hm.2 (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
    have hB_disj_R : ∀ r ∈ Rset, r ∩ B12 = {x1} := fun r hr => by
      have hr1 := (mem_erase.mp hr).2; have hne := (mem_erase.mp hr).1
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hr1).2, hB12_x12.1⟩)) (by
        rw [card_singleton]; exact hlin r (mem_filter.mp (mem_filter.mp hr1).1).1 B12 (mem_filter.mp hB12_L4).1 hne)).symm
    have hB_disj_C : ∀ c ∈ Cset, c ∩ B12 = {x2} := fun c hc => by
      have hc1 := (mem_erase.mp hc).2; have hne := (mem_erase.mp hc).1
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hc1).2, hB12_x12.2⟩)) (by
        rw [card_singleton]; exact hlin c (mem_filter.mp (mem_filter.mp hc1).1).1 B12 (mem_filter.mp hB12_L4).1 hne)).symm
    have hR_cov_G : Rset.biUnion (fun r => r.erase x1) = Finset.univ \ B12 := by
      have hsub : Rset.biUnion (fun r => r.erase x1) ⊆ Finset.univ \ B12 := fun v hv => by
        obtain ⟨r, hr, hvr⟩ := mem_biUnion.mp hv
        refine mem_sdiff.mpr ⟨mem_univ v, fun hvB => (mem_erase.mp hvr).1
          (mem_singleton.mp (hB_disj_R r hr ▸ mem_inter.mpr ⟨(mem_erase.mp hvr).2, hvB⟩))⟩
      have hdj : (Rset : Set Block13).PairwiseDisjoint (fun r => r.erase x1) := fun r1 hr1 r2 hr2 hne => by
        rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
        have hsub2 : ({x1, v} : Block13) ⊆ r1 ∩ r2 := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨(mem_filter.mp (mem_erase.mp hr1).2).2, (mem_filter.mp (mem_erase.mp hr2).2).2⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        have := (card_pair (mem_erase.mp h1).1.symm).symm.trans_le (card_le_card hsub2)
        have := hlin r1 (mem_filter.mp (mem_filter.mp (mem_erase.mp hr1).2).1).1
          r2 (mem_filter.mp (mem_filter.mp (mem_erase.mp hr2).2).1).1 hne; omega
      have hcard_bi : (Rset.biUnion fun r => r.erase x1).card = 9 := by
        rw [card_biUnion hdj]
        have h3 : ∀ r ∈ Rset, (r.erase x1).card = 3 := fun r hr => by
          rw [card_erase_of_mem (mem_filter.mp (mem_erase.mp hr).2).2, (mem_filter.mp (mem_filter.mp (mem_erase.mp hr).2).1).2]
        rw [sum_congr rfl h3, sum_const, smul_eq_mul, hR3]
      refine eq_of_subset_of_card_le hsub ?_
      have hsp := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 13)) B12
      rw [univ_inter, card_univ, Fintype.card_fin, (mem_filter.mp hB12_L4).2] at hsp; omega
    have hC_cov_G : Cset.biUnion (fun c => c.erase x2) = Finset.univ \ B12 := by
      have hsub : Cset.biUnion (fun c => c.erase x2) ⊆ Finset.univ \ B12 := fun v hv => by
        obtain ⟨c, hc, hvc⟩ := mem_biUnion.mp hv
        refine mem_sdiff.mpr ⟨mem_univ v, fun hvB => (mem_erase.mp hvc).1
          (mem_singleton.mp (hB_disj_C c hc ▸ mem_inter.mpr ⟨(mem_erase.mp hvc).2, hvB⟩))⟩
      have hdj : (Cset : Set Block13).PairwiseDisjoint (fun c => c.erase x2) := fun c1 hc1 c2 hc2 hne => by
        rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
        have hsub2 : ({x2, v} : Block13) ⊆ c1 ∩ c2 := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨(mem_filter.mp (mem_erase.mp hc1).2).2, (mem_filter.mp (mem_erase.mp hc2).2).2⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        have := (card_pair (mem_erase.mp h1).1.symm).symm.trans_le (card_le_card hsub2)
        have := hlin c1 (mem_filter.mp (mem_filter.mp (mem_erase.mp hc1).2).1).1
          c2 (mem_filter.mp (mem_filter.mp (mem_erase.mp hc2).2).1).1 hne; omega
      have hcard_bi : (Cset.biUnion fun c => c.erase x2).card = 9 := by
        rw [card_biUnion hdj]
        have h3 : ∀ c ∈ Cset, (c.erase x2).card = 3 := fun c hc => by
          rw [card_erase_of_mem (mem_filter.mp (mem_erase.mp hc).2).2, (mem_filter.mp (mem_filter.mp (mem_erase.mp hc).2).1).2]
        rw [sum_congr rfl h3, sum_const, smul_eq_mul, hC3]
      refine eq_of_subset_of_card_le hsub ?_
      have hsp := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 13)) B12
      rw [univ_inter, card_univ, Fintype.card_fin, (mem_filter.mp hB12_L4).2] at hsp; omega
    have hp_d4 : mkD4 L p1 = 1 ∧ mkD4 L p2 = 1 := by
      have h1 : ∀ p ∈ ({p1, p2} : Block13), mkD4 L p = 1 := fun p hp => by
        have hpB : p ∈ B12 ∧ p ≠ x1 ∧ p ≠ x2 := by
          rcases mem_insert.mp hp with rfl | hp'
          · exact hp1_B
          · rw [mem_singleton.mp hp']; exact hp2_B
        have heq : L.filter (fun b => b.card = 4 ∧ p ∈ b) = {B12} := by
          ext b; simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hbL, hb4c, hpb⟩
            have hbL4 : b ∈ L4 := mem_filter.mpr ⟨hbL, hb4c⟩
            rw [hL4_part] at hbL4
            rcases mem_insert.mp hbL4 with rfl | hrc
            · rfl
            · rcases mem_union.mp hrc with hr | hc
              · exact absurd (mem_singleton.mp (hB_disj_R b hr ▸ mem_inter.mpr ⟨hpb, hpB.1⟩)) hpB.2.1
              · exact absurd (mem_singleton.mp (hB_disj_C b hc ▸ mem_inter.mpr ⟨hpb, hpB.1⟩)) hpB.2.2
          · rintro rfl; exact ⟨(mem_filter.mp hB12_L4).1, (mem_filter.mp hB12_L4).2, hpB.1⟩
        change (L.filter fun b => b.card = 4 ∧ p ∈ b).card = 1; rw [heq, card_singleton]
      exact ⟨h1 p1 (mem_insert_self _ _), h1 p2 (mem_insert_of_mem (mem_singleton_self _))⟩
    have hP_eq_p12 : P = {p1, p2} := by
      symm; refine eq_of_subset_of_card_le (fun v hv => by
        rcases mem_insert.mp hv with rfl | hv'
        · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
        · rw [mem_singleton.mp hv']; exact mem_filter.mpr ⟨mem_univ _, by omega⟩) (by rw [card_pair hp12]; exact hP_le2)
    have hu_notB12 : u ∉ B12 := fun huB => by
      have hu_m : u ∈ ({x1, x2} : Block13) ∪ (B12 \ {x1, x2}) := by
        by_cases h : u ∈ ({x1, x2} : Block13); exact mem_union_left _ h; exact mem_union_right _ (mem_sdiff.mpr ⟨huB, h⟩)
      rw [hB12_p] at hu_m
      rcases mem_union.mp hu_m with h | h <;> rcases mem_insert.mp h with rfl | h'
      · omega
      · rw [mem_singleton.mp h'] at hd4u; omega
      · omega
      · rw [mem_singleton.mp h'] at hd4u; omega
    obtain ⟨R0, hR0_m, huR0⟩ := mem_biUnion.mp (hR_cov_G.symm ▸ mem_sdiff.mpr ⟨mem_univ u, hu_notB12⟩)
    obtain ⟨C0, hC0_m, huC0⟩ := mem_biUnion.mp (hC_cov_G.symm ▸ mem_sdiff.mpr ⟨mem_univ u, hu_notB12⟩)
    have hbu_eq_RC : ({bu1, bu2} : Finset Block13) = {R0, C0} := by
      have hneRC : R0 ≠ C0 := fun h => Finset.disjoint_left.mp hdj_RC hR0_m (h ▸ hC0_m)
      rw [← hL4u_eq]; symm
      refine eq_of_subset_of_card_le (fun b hb => ?_) (by rw [card_pair hneRC, hL4u_card])
      rcases mem_insert.mp hb with rfl | hb'
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp hR0_m).2).1, (mem_erase.mp huR0).2⟩
      · rw [mem_singleton.mp hb']; exact mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp hC0_m).2).1, (mem_erase.mp huC0).2⟩
    have hZ_eq_RC : Z = (R0 ∪ C0).erase u := by
      have hun : bu1 ∪ bu2 = R0 ∪ C0 := by
        have h1 := congrArg (fun S : Finset Block13 => S.biUnion id) hbu_eq_RC
        simpa [Finset.biUnion_insert, Finset.singleton_biUnion] using h1
      dsimp only [Z]; rw [hun]
    have hp_in_W : p1 ∈ W ∧ p2 ∈ W := by
      have h1 : ∀ p ∈ ({p1, p2} : Block13), p ∈ W := fun p hp => by
        have hpB : p ∈ B12 ∧ p ≠ x1 ∧ p ≠ x2 := by
          rcases mem_insert.mp hp with rfl | hp'
          · exact hp1_B
          · rw [mem_singleton.mp hp']; exact hp2_B
        rw [hW_eq_sdiff]; refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hu_notB12 (h ▸ hpB.1), mem_univ p⟩, fun hpZ => ?_⟩
        rw [hZ_eq_RC] at hpZ
        rcases mem_union.mp (mem_erase.mp hpZ).2 with hR | hC
        · exact hpB.2.1 (mem_singleton.mp (hB_disj_R R0 hR0_m ▸ mem_inter.mpr ⟨hR, hpB.1⟩))
        · exact hpB.2.2 (mem_singleton.mp (hB_disj_C C0 hC0_m ▸ mem_inter.mpr ⟨hC, hpB.1⟩))
      exact ⟨h1 p1 (mem_insert_self _ _), h1 p2 (mem_insert_of_mem (mem_singleton_self _))⟩
    have hp_Z20 : 5 - mkD3 L p1 ≤ Z20.card ∧ 5 - mkD3 L p2 ≤ Z20.card := by
      have h1 : ∀ p ∈ ({p1, p2} : Block13), p ∈ W → mkD4 L p = 1 → 5 - mkD3 L p ≤ Z20.card := fun p hp hpW hdp1 => by
        have hl := hl2_no4 p hpW
        rw [hdp1] at hl
        have hsub : ((P ∪ Z20).erase p).filter (fun z => ∀ b ∈ L4, p ∈ b → z ∉ b) ⊆ Z20 := by
          intro z hz; obtain ⟨hz1, hno4⟩ := mem_filter.mp hz
          obtain ⟨hzp, hzU⟩ := mem_erase.mp hz1
          rcases mem_union.mp hzU with hzP | hz20
          · exfalso; rw [hP_eq_p12] at hzP
            have hpB : p ∈ B12 := by rcases mem_insert.mp hp with rfl | h'; exact hp1_B.1; rw [mem_singleton.mp h']; exact hp2_B.1
            have hzB : z ∈ B12 := by rcases mem_insert.mp hzP with rfl | h'; exact hp1_B.1; rw [mem_singleton.mp h']; exact hp2_B.1
            exact hno4 B12 hB12_L4 hpB hzB
          · exact hz20
        have := card_le_card hsub; omega
      exact ⟨h1 p1 (mem_insert_self _ _) hp_in_W.1 hp_d4.1, h1 p2 (mem_insert_of_mem (mem_singleton_self _)) hp_in_W.2 hp_d4.2⟩
    have hn3_le5 : (L.filter fun b => b.card = 3).card ≤ 5 := by
      have hsp : mkL3 L = L4 ∪ L.filter (fun b => b.card = 3) := by
        ext b; simp only [mkL3, L4, mkL4, mem_filter, mem_union]
        constructor
        · rintro ⟨hL, h3⟩; have := hb4 b hL; by_cases h4 : b.card = 4; exact Or.inl ⟨hL, h4⟩; exact Or.inr ⟨hL, by omega⟩
        · rintro (⟨hL, h4⟩ | ⟨hL, h3⟩) <;> exact ⟨hL, by omega⟩
      have hdj : Disjoint L4 (L.filter fun b => b.card = 3) := by
        rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
      rw [hsp, card_union_of_disjoint hdj, hn4] at hL3_12; omega
    have hd3_p12_le5 : mkD3 L p1 + mkD3 L p2 ≤ 5 := by
      have hdj : Disjoint (L.filter fun b => b.card = 3 ∧ p1 ∈ b) (L.filter fun b => b.card = 3 ∧ p2 ∈ b) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        have htL := (mem_filter.mp ht1).1; have ht3 := (mem_filter.mp ht1).2.1
        have hne : t ≠ B12 := fun h => by rw [h, (mem_filter.mp hB12_L4).2] at ht3; omega
        have hsub : ({p1, p2} : Block13) ⊆ t ∩ B12 := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨(mem_filter.mp ht1).2.2, hp1_B.1⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp ht2).2.2, hp2_B.1⟩
        have := (card_pair hp12).symm.trans_le (card_le_card hsub)
        have := hlin t htL B12 (mem_filter.mp hB12_L4).1 hne; omega
      have hsub : (L.filter fun b => b.card = 3 ∧ p1 ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ p2 ∈ b) ⊆
          L.filter fun b => b.card = 3 := union_subset (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.1⟩)
            (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.1⟩)
      have := card_le_card hsub; rw [card_union_of_disjoint hdj] at this
      change mkD3 L p1 + mkD3 L p2 ≤ (L.filter fun b => b.card = 3).card at this; omega
    have hZ20_ge3 : 3 ≤ Z20.card := by omega
    let Zg := Z \ {x1, x2}
    have hx12_inZ : ({x1, x2} : Block13) ⊆ Z := by
      rw [hZ_eq_RC]; intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_erase.mpr ⟨fun h => hu_notB12 (h ▸ hB12_x12.1), mem_union_left _ (mem_filter.mp (mem_erase.mp hR0_m).2).2⟩
      · rw [mem_singleton.mp hz]
        exact mem_erase.mpr ⟨fun h => hu_notB12 (h ▸ hB12_x12.2), mem_union_right _ (mem_filter.mp (mem_erase.mp hC0_m).2).2⟩
    have hZg_4 : Zg.card = 4 := by
      have hsp := card_sdiff_add_card_inter Z {x1, x2}
      rw [Finset.inter_eq_right.mpr hx12_inZ, card_pair hx12, hZ_card] at hsp
      change Zg.card + 2 = 6 at hsp; omega
    have hZ20_sub_Zg : Z20 ⊆ Zg := fun z hz => by
      obtain ⟨hzZ, hdz2, _⟩ := mem_filter.mp hz
      refine mem_sdiff.mpr ⟨hzZ, fun h12 => ?_⟩
      rcases mem_insert.mp h12 with rfl | h
      · omega
      · rw [mem_singleton.mp h] at hdz2; omega
    have hZg_d3pos_le1 : (Zg.filter fun z => 1 ≤ mkD3 L z).card ≤ 1 := by
      have hsub : Zg.filter (fun z => 1 ≤ mkD3 L z) ⊆ Zg \ Z20 := fun z hz =>
        mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun h20 => by have := (mem_filter.mp hz).2; have := (mem_filter.mp h20).2.2; omega⟩
      have hsp := card_sdiff_add_card_inter Zg Z20
      rw [Finset.inter_eq_right.mpr hZ20_sub_Zg, hZg_4] at hsp
      exact (card_le_card hsub).trans (by omega)
    have ht_no_x12u : ∀ t ∈ L.filter (fun b => b.card = 3), x1 ∉ t ∧ x2 ∉ t ∧ u ∉ t := fun t ht => by
      obtain ⟨htL, ht3⟩ := mem_filter.mp ht
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have : 1 ≤ mkD3 L x1 := Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨htL, ht3, h⟩⟩; omega
      · have : 1 ≤ mkD3 L x2 := Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨htL, ht3, h⟩⟩; omega
      · have : 1 ≤ mkD3 L u := Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨htL, ht3, h⟩⟩; omega
    have ht_hits_B : ∀ t ∈ L.filter (fun b => b.card = 3), (t ∩ B12).Nonempty := by
      intro t ht; by_contra hno
      have hdjB : Disjoint t B12 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hno)
      obtain ⟨htL, ht3⟩ := mem_filter.mp ht
      have hhit_R0 : ∃ v ∈ t, v ∈ R0 := by
        have hsub : ∀ v ∈ t, ∃ r ∈ Rset, v ∈ r := fun v hv => by
          obtain ⟨r, hr, hvr⟩ := mem_biUnion.mp (hR_cov_G.symm ▸ mem_sdiff.mpr ⟨mem_univ v, Finset.disjoint_left.mp hdjB hv⟩)
          exact ⟨r, hr, (mem_erase.mp hvr).2⟩
        choose fr hfrR hfrv using hsub
        have hinj : Set.InjOn (fun v => if h : v ∈ t then fr v h else ∅) (t : Set (Fin 13)) := by
          intro a ha b hb heq; simp only [mem_coe] at ha hb; simp only [dif_pos ha, dif_pos hb] at heq
          by_contra hne
          have hsub2 : ({a, b} : Block13) ⊆ t ∩ fr a ha := fun z hz => by
            rcases mem_insert.mp hz with hza | hz
            · rw [hza]; exact mem_inter.mpr ⟨ha, hfrv a ha⟩
            · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hb, heq ▸ hfrv b hb⟩
          have hne_tr : t ≠ fr a ha := fun h => by
            rw [h, (mem_filter.mp (mem_filter.mp (mem_erase.mp (hfrR a ha)).2).1).2] at ht3; omega
          have := (card_pair hne).symm.trans_le (card_le_card hsub2)
          have := hlin t htL (fr a ha) (mem_filter.mp (mem_filter.mp (mem_erase.mp (hfrR a ha)).2).1).1 hne_tr; omega
        have himg : t.image (fun v => if h : v ∈ t then fr v h else ∅) = Rset := eq_of_subset_of_card_le
          (fun r hr => by obtain ⟨v, hv, rfl⟩ := mem_image.mp hr; rw [dif_pos hv]; exact hfrR v hv)
          (by rw [card_image_of_injOn hinj, ht3, hR3])
        obtain ⟨v, hv, heq⟩ := mem_image.mp (himg.symm ▸ hR0_m)
        rw [dif_pos hv] at heq; exact ⟨v, hv, heq ▸ hfrv v hv⟩
      have hhit_C0 : ∃ v ∈ t, v ∈ C0 := by
        have hsub : ∀ v ∈ t, ∃ c ∈ Cset, v ∈ c := fun v hv => by
          obtain ⟨c, hc, hvc⟩ := mem_biUnion.mp (hC_cov_G.symm ▸ mem_sdiff.mpr ⟨mem_univ v, Finset.disjoint_left.mp hdjB hv⟩)
          exact ⟨c, hc, (mem_erase.mp hvc).2⟩
        choose fc hfcC hfcv using hsub
        have hinj : Set.InjOn (fun v => if h : v ∈ t then fc v h else ∅) (t : Set (Fin 13)) := by
          intro a ha b hb heq; simp only [mem_coe] at ha hb; simp only [dif_pos ha, dif_pos hb] at heq
          by_contra hne
          have hsub2 : ({a, b} : Block13) ⊆ t ∩ fc a ha := fun z hz => by
            rcases mem_insert.mp hz with hza | hz
            · rw [hza]; exact mem_inter.mpr ⟨ha, hfcv a ha⟩
            · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hb, heq ▸ hfcv b hb⟩
          have hne_tc : t ≠ fc a ha := fun h => by
            rw [h, (mem_filter.mp (mem_filter.mp (mem_erase.mp (hfcC a ha)).2).1).2] at ht3; omega
          have := (card_pair hne).symm.trans_le (card_le_card hsub2)
          have := hlin t htL (fc a ha) (mem_filter.mp (mem_filter.mp (mem_erase.mp (hfcC a ha)).2).1).1 hne_tc; omega
        have himg : t.image (fun v => if h : v ∈ t then fc v h else ∅) = Cset := eq_of_subset_of_card_le
          (fun c hc => by obtain ⟨v, hv, rfl⟩ := mem_image.mp hc; rw [dif_pos hv]; exact hfcC v hv)
          (by rw [card_image_of_injOn hinj, ht3, hC3])
        obtain ⟨v, hv, heq⟩ := mem_image.mp (himg.symm ▸ hC0_m)
        rw [dif_pos hv] at heq; exact ⟨v, hv, heq ▸ hfcv v hv⟩
      obtain ⟨vr, hvrt, hvrR0⟩ := hhit_R0
      obtain ⟨vc, hvct, hvcC0⟩ := hhit_C0
      have hne_rc : vr ≠ vc := fun h => by
        subst h
        have hne_RC0 : R0 ≠ C0 := fun h' => Finset.disjoint_left.mp hdj_RC hR0_m (h' ▸ hC0_m)
        have hsub : ({u, vr} : Block13) ⊆ R0 ∩ C0 := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨(mem_erase.mp huR0).2, (mem_erase.mp huC0).2⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hvrR0, hvcC0⟩
        have huvr : u ≠ vr := fun h' => (ht_no_x12u t ht).2.2 (h' ▸ hvrt)
        have := (card_pair huvr).symm.trans_le (card_le_card hsub)
        have := hlin R0 (mem_filter.mp (mem_filter.mp (mem_erase.mp hR0_m).2).1).1
          C0 (mem_filter.mp (mem_filter.mp (mem_erase.mp hC0_m).2).1).1 hne_RC0; omega
      have h2 : 2 ≤ (Zg.filter fun z => 1 ≤ mkD3 L z).card := (card_pair hne_rc).symm.trans_le (card_le_card fun z hz => by
        rcases mem_insert.mp hz with rfl | hz
        · refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hZ_eq_RC.symm ▸ mem_erase.mpr ⟨fun h => (ht_no_x12u t ht).2.2 (h ▸ hvrt),
            mem_union_left _ hvrR0⟩, fun h12 => by
              rcases mem_insert.mp h12 with rfl | h; exact (ht_no_x12u t ht).1 hvrt
              rw [mem_singleton.mp h] at hvrt; exact (ht_no_x12u t ht).2.1 hvrt⟩,
            Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨htL, ht3, hvrt⟩⟩⟩
        · rw [mem_singleton.mp hz]
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hZ_eq_RC.symm ▸ mem_erase.mpr ⟨fun h => (ht_no_x12u t ht).2.2 (h ▸ hvct),
            mem_union_right _ hvcC0⟩, fun h12 => by
              rcases mem_insert.mp h12 with rfl | h; exact (ht_no_x12u t ht).1 hvct
              rw [mem_singleton.mp h] at hvct; exact (ht_no_x12u t ht).2.1 hvct⟩,
            Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨htL, ht3, hvct⟩⟩⟩)
      omega
    obtain ⟨R1, R2, hR12, hR_er⟩ := Finset.card_eq_two.mp (show (Rset.erase R0).card = 2 by rw [card_erase_of_mem hR0_m, hR3])
    obtain ⟨C1, C2, hC12, hC_er⟩ := Finset.card_eq_two.mp (show (Cset.erase C0).card = 2 by rw [card_erase_of_mem hC0_m, hC3])
    have hRset_eq : Rset = {R0, R1, R2} := by rw [← insert_erase hR0_m, hR_er]
    have hCset_eq : Cset = {C0, C1, C2} := by rw [← insert_erase hC0_m, hC_er]
    have hL4_7 : L4 = {B12, R0, R1, R2, C0, C1, C2} := by
      rw [hL4_part, hRset_eq, hCset_eq]; ext b; simp only [mem_insert, mem_union, mem_singleton, or_assoc]
    have hL4_7c : ({B12, R0, R1, R2, C0, C1, C2} : Finset Block13).card = 7 := by rw [← hL4_7]; exact hn4
    have hG_cov : ∀ v : Fin 13, v ∉ B12 →
        (∃ r ∈ ({R0, R1, R2} : Finset Block13), v ∈ r) ∧ (∃ c ∈ ({C0, C1, C2} : Finset Block13), v ∈ c) := fun v hvB => by
      obtain ⟨r, hr, hvr⟩ := mem_biUnion.mp (hR_cov_G.symm ▸ mem_sdiff.mpr ⟨mem_univ v, hvB⟩)
      obtain ⟨c, hc, hvc⟩ := mem_biUnion.mp (hC_cov_G.symm ▸ mem_sdiff.mpr ⟨mem_univ v, hvB⟩)
      exact ⟨⟨r, hRset_eq ▸ hr, (mem_erase.mp hvr).2⟩, ⟨c, hCset_eq ▸ hc, (mem_erase.mp hvc).2⟩⟩
    by_cases hC0_free : ∀ t ∈ L.filter (fun b => b.card = 3), Disjoint t C0
    · apply hno7
      refine grid3x3_7col L hlin hb4 hn4 B12 R0 R1 R2 C0 C1 C2 hL4_7 hL4_7c x1 x2 u
        (fun r hr => by have hr' : r ∈ Rset := hRset_eq.symm ▸ hr; exact (mem_filter.mp (mem_erase.mp hr').2).2)
        (fun c hc => by have hc' : c ∈ Cset := hCset_eq.symm ▸ hc; exact (mem_filter.mp (mem_erase.mp hc').2).2)
        hB12_x12 ⟨(mem_erase.mp huR0).2, (mem_erase.mp huC0).2⟩ hG_cov
        (fun r hr => hB_disj_R r (hRset_eq.symm ▸ hr))
        (fun c hc => hB_disj_C c (hCset_eq.symm ▸ hc))
        ht_hits_B ht_no_x12u hC0_free ?_
      by_cases hex : (Zg.filter fun z => 1 ≤ mkD3 L z).Nonempty
      · obtain ⟨z0, hz0⟩ := hex
        refine ⟨z0, fun t ht v hvt hvR0 => ?_⟩
        have hvZg : v ∈ Zg.filter fun z => 1 ≤ mkD3 L z := mem_filter.mpr ⟨mem_sdiff.mpr ⟨
          hZ_eq_RC.symm ▸ mem_erase.mpr ⟨fun h => (ht_no_x12u t ht).2.2 (h ▸ hvt), mem_union_left _ hvR0⟩,
          fun h12 => by rcases mem_insert.mp h12 with rfl | h; exact (ht_no_x12u t ht).1 hvt; rw [mem_singleton.mp h] at hvt; exact (ht_no_x12u t ht).2.1 hvt⟩,
          Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, hvt⟩⟩⟩
        by_contra hne
        have h2 : 2 ≤ (Zg.filter fun z => 1 ≤ mkD3 L z).card :=
          (card_pair hne).symm.trans_le (card_le_card (insert_subset hvZg (singleton_subset_iff.mpr hz0)))
        omega
      · refine ⟨u, fun t ht v hvt hvR0 => False.elim ?_⟩
        have hvZg : v ∈ Zg.filter fun z => 1 ≤ mkD3 L z := mem_filter.mpr ⟨mem_sdiff.mpr ⟨
          hZ_eq_RC.symm ▸ mem_erase.mpr ⟨fun h => (ht_no_x12u t ht).2.2 (h ▸ hvt), mem_union_left _ hvR0⟩,
          fun h12 => by rcases mem_insert.mp h12 with rfl | h; exact (ht_no_x12u t ht).1 hvt; rw [mem_singleton.mp h] at hvt; exact (ht_no_x12u t ht).2.1 hvt⟩,
          Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, hvt⟩⟩⟩
        exact hex ⟨v, hvZg⟩
    · have hex_C0 : ∃ t0 ∈ L.filter (fun b => b.card = 3), ∃ z0 ∈ t0, z0 ∈ C0 := by
        by_contra hno; apply hC0_free; intro t ht; rw [Finset.disjoint_left]; intro z hzt hzC0
        exact hno ⟨t, ht, z, hzt, hzC0⟩
      obtain ⟨t0, ht0, z0, hz0t, hz0C0⟩ := hex_C0
      have hz0Zg : z0 ∈ Zg.filter fun z => 1 ≤ mkD3 L z := mem_filter.mpr ⟨mem_sdiff.mpr ⟨
        hZ_eq_RC.symm ▸ mem_erase.mpr ⟨fun h => (ht_no_x12u t0 ht0).2.2 (h ▸ hz0t), mem_union_right _ hz0C0⟩,
        fun h12 => by rcases mem_insert.mp h12 with rfl | h; exact (ht_no_x12u t0 ht0).1 hz0t; rw [mem_singleton.mp h] at hz0t; exact (ht_no_x12u t0 ht0).2.1 hz0t⟩,
        Finset.card_pos.mpr ⟨t0, mem_filter.mpr ⟨(mem_filter.mp ht0).1, (mem_filter.mp ht0).2, hz0t⟩⟩⟩
      have huniq_z0 : ∀ t ∈ L.filter (fun b => b.card = 3), ∀ v ∈ t, v ∈ R0 ∨ v ∈ C0 → v = z0 := fun t ht v hvt hvRC => by
        have hvZg : v ∈ Zg.filter fun z => 1 ≤ mkD3 L z := mem_filter.mpr ⟨mem_sdiff.mpr ⟨
          hZ_eq_RC.symm ▸ mem_erase.mpr ⟨fun h => (ht_no_x12u t ht).2.2 (h ▸ hvt),
            by rcases hvRC with h | h; exact mem_union_left _ h; exact mem_union_right _ h⟩,
          fun h12 => by rcases mem_insert.mp h12 with rfl | h; exact (ht_no_x12u t ht).1 hvt; rw [mem_singleton.mp h] at hvt; exact (ht_no_x12u t ht).2.1 hvt⟩,
          Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, hvt⟩⟩⟩
        by_contra hne
        have h2 : 2 ≤ (Zg.filter fun z => 1 ≤ mkD3 L z).card :=
          (card_pair hne).symm.trans_le (card_le_card (insert_subset hvZg (singleton_subset_iff.mpr hz0Zg)))
        omega
      have hz0_notR0 : z0 ∉ R0 := fun hz0R0 => by
        have hne_RC0 : R0 ≠ C0 := fun h' => Finset.disjoint_left.mp hdj_RC hR0_m (h' ▸ hC0_m)
        have hsub : ({u, z0} : Block13) ⊆ R0 ∩ C0 := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨(mem_erase.mp huR0).2, (mem_erase.mp huC0).2⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨hz0R0, hz0C0⟩
        have huz0 : u ≠ z0 := fun h' => (ht_no_x12u t0 ht0).2.2 (h' ▸ hz0t)
        have := (card_pair huz0).symm.trans_le (card_le_card hsub)
        have := hlin R0 (mem_filter.mp (mem_filter.mp (mem_erase.mp hR0_m).2).1).1
          C0 (mem_filter.mp (mem_filter.mp (mem_erase.mp hC0_m).2).1).1 hne_RC0; omega
      have hR0_free : ∀ t ∈ L.filter (fun b => b.card = 3), Disjoint t R0 := fun t ht => by
        rw [Finset.disjoint_left]; intro v hvt hvR0
        exact hz0_notR0 (huniq_z0 t ht v hvt (Or.inl hvR0) ▸ hvR0)
      have hL4_7_sw : L4 = {B12, C0, C1, C2, R0, R1, R2} := by
        rw [hL4_7]; ext b; simp only [mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      have hL4_7c_sw : ({B12, C0, C1, C2, R0, R1, R2} : Finset Block13).card = 7 := by rw [← hL4_7_sw]; exact hn4
      apply hno7
      exact grid3x3_7col L hlin hb4 hn4 B12 C0 C1 C2 R0 R1 R2 hL4_7_sw hL4_7c_sw x2 x1 u
        (fun c hc => by have hc' : c ∈ Cset := hCset_eq.symm ▸ hc; exact (mem_filter.mp (mem_erase.mp hc').2).2)
        (fun r hr => by have hr' : r ∈ Rset := hRset_eq.symm ▸ hr; exact (mem_filter.mp (mem_erase.mp hr').2).2)
        ⟨hB12_x12.2, hB12_x12.1⟩ ⟨(mem_erase.mp huC0).2, (mem_erase.mp huR0).2⟩
        (fun v hvB => ⟨(hG_cov v hvB).2, (hG_cov v hvB).1⟩)
        (fun c hc => hB_disj_C c (hCset_eq.symm ▸ hc))
        (fun r hr => hB_disj_R r (hRset_eq.symm ▸ hr))
        ht_hits_B (fun t ht => ⟨(ht_no_x12u t ht).2.1, (ht_no_x12u t ht).1, (ht_no_x12u t ht).2.2⟩)
        hR0_free ⟨z0, fun t ht v hvt hvC0 => huniq_z0 t ht v hvt (Or.inr hvC0)⟩

end E19H44H2R1Sec4
end

section
open Finset
open scoped Classical
open E19H44Core

namespace E19H44H2R1Glue

private abbrev Block13 := Finset (Fin 13)
private abbrev mkL3 (L : Finset Block13) := L.filter fun b => 3 ≤ b.card
private abbrev mkL4 (L : Finset Block13) := L.filter fun b => b.card = 4
private abbrev mkD4 (L : Finset Block13) (v : Fin 13) := (L.filter fun b => b.card = 4 ∧ v ∈ b).card

private lemma precover_of_P_eq_0 {k : ℕ} (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (mkL4 L).card = 7)
    (hk8 : k ≤ 8)
    (c3 : ↑(mkL3 L) → Fin k)
    (hP0 : (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card = 0) :
    ∃ (m : ℕ) (hm : 0 < m) (xs : Fin m → Fin 13) (N0 : Fin k → Finset Block13),
      (∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin m, xs i = v) ∧
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ b : ↑(mkL3 L), ∀ e ∈ N0 (c3 b), Disjoint b.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e).card - (13 - k) ≤
        ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm⟩ ∈ e) ∩ Finset.univ.biUnion N0).card) ∧
      (∀ i : Fin m, i ≠ ⟨0, hm⟩ →
        (L.filter fun e => e.card = 2 ∧ xs i ∈ e).card - (12 - k) ≤
        ((L.filter fun e => e.card = 2 ∧ xs i ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  have hex_hi : ∃ v0 : Fin 13, 3 ≤ mkD4 L v0 := by
    by_contra hno
    have hle2 : ∀ v : Fin 13, mkD4 L v ≤ 2 := fun v => by
      by_contra hgt; exact hno ⟨v, by omega⟩
    have hsum_le : ∑ v : Fin 13, mkD4 L v ≤ 26 := by
      have h1 := sum_le_sum (s := (Finset.univ : Finset (Fin 13))) fun v _ => hle2 v
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1; omega
    have hsum_eq := sum_d4_eq L
    change ∑ v : Fin 13, mkD4 L v = 4 * (mkL4 L).card at hsum_eq
    omega
  obtain ⟨v0, hv0⟩ := hex_hi
  have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v0
  change (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card + 3 * mkD4 L v0 +
    2 * (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card = 12 at h12
  refine ⟨1, by decide, fun _ => v0, fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have : 1 ≤ (Finset.univ.filter fun w : Fin 13 => mkD4 L w ≤ 1).card :=
      Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
    omega
  · intro _; exact empty_subset _
  · intro _ _ he; exact absurd he (notMem_empty _)
  · intro _ _ he; exact absurd he (notMem_empty _)
  · intro _ _ _; exact disjoint_empty_left _
  · change (L.filter fun e => e.card = 2 ∧ v0 ∈ e).card - (13 - k) ≤ _; omega
  · intro i hi; exact absurd (Fin.ext (by have hi1 : i.1 < 1 := i.2; omega)) hi

private lemma close_P_le_2_k7 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL3_10 : 10 ≤ (mkL3 L).card) (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
    (hno34 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hP_le2 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card ≤ 2)
    (c3 : ↑(mkL3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hcard : 7 ≤ Fintype.card ↑(mkL3 L) := by rw [Fintype.card_coe]; omega
  obtain ⟨k', hk', c', hc', hs'⟩ := E19H44H2R1.shrink_surj_col
    (fun A B : ↑(mkL3 L) => (A.1 ∩ B.1).Nonempty) c3 hc3
  obtain ⟨c7, hc7, hsurj⟩ := E19H44H2R1.inflate_surj_col
    (fun A B : ↑(mkL3 L) => (A.1 ∩ B.1).Nonempty) 7 hcard hk' c' hc' hs'
  by_cases hPpos : 0 < (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card
  · obtain ⟨m, hm, xs, N0, hxs_cov, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hcov_star, hcov_rest⟩ :=
      E19H44H2R1.precover_of_P_le_2 L hsize hlin hcov hb4 hL3_12 hn4 hno34 (Or.inl rfl)
        c7 hc7 hsurj hPpos hP_le2
    exact close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm c7 hc7 xs hxs_cov
      N0 hN0_sub hN0_match hN0_disjB hN0_pdisj hcov_star hcov_rest
      (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
  · have hP0 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card = 0 := by omega
    obtain ⟨m, hm, xs, N0, hxs_cov, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hcov_star, hcov_rest⟩ :=
      precover_of_P_eq_0 L hsize hlin hcov hb4 hn4 (by omega) c7 hP0
    exact close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm c7 hc7 xs hxs_cov
      N0 hN0_sub hN0_match hN0_disjB hN0_pdisj hcov_star hcov_rest
      (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)

private lemma close_P_le_2_k8 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL3_10 : 10 ≤ (mkL3 L).card) (hL3_12 : (mkL3 L).card ≤ 12) (hn4 : (mkL4 L).card = 7)
    (hno34 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hP_le2 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card ≤ 2)
    (hk4_ne1 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v = 4).card ≠ 1)
    (hno7 : ¬ ∃ c3 : ↑(mkL3 L) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(mkL3 L) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  rcases E19H44H2R1.surj_7_or_8_of_le_8 L hL3_10 (by omega) c3 hc3 with ⟨c7, hc7, _⟩ | ⟨c8, hc8, hsurj⟩
  · exact hno7 ⟨c7, hc7⟩
  · by_cases hPpos : 0 < (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card
    · obtain ⟨m, hm, xs, N0, hxs_cov, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hcov_star, hcov_rest⟩ :=
        E19H44H2R1.precover_of_P_le_2 L hsize hlin hcov hb4 hL3_12 hn4 hno34 (Or.inr rfl)
          c8 hc8 hsurj hPpos hP_le2
      exact close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm c8 hc8 xs hxs_cov
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj hcov_star hcov_rest
        (fun N hVN hNmin => E19H44H2R1Sec4.no_over_k8 L hsize hlin hcov hb4 hL3_12 hn4 hno34
          hP_le2 hk4_ne1 hno7 c8 hc8 N0 N hVN hNmin)
    · have hP0 : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1).card = 0 := by omega
      obtain ⟨m, hm, xs, N0, hxs_cov, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hcov_star, hcov_rest⟩ :=
        precover_of_P_eq_0 L hsize hlin hcov hb4 hn4 (by omega) c8 hP0
      exact close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm c8 hc8 xs hxs_cov
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj hcov_star hcov_rest
        (fun N hVN hNmin => E19H44H2R1Sec4.no_over_k8 L hsize hlin hcov hb4 hL3_12 hn4 hno34
          hP_le2 hk4_ne1 hno7 c8 hc8 N0 N hVN hNmin)

end E19H44H2R1Glue

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  10 ≤ L3.card → L3.card ≤ 12 → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 7 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 7,
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    5 ≤ (Finset.univ.filter fun j : Fin 7 =>
      ∃ b ∈ L.filter (fun a => a.card = 4), (∃ A : ↑L3, c3 A = j) ∧ ∀ A : ↑L3, c3 A = j → A.1 = b).card) →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1).card ≤ 2 →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card = 1 →
  ∃ c3 : ↑L3 → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  10 ≤ L3.card → L3.card ≤ 12 → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 7 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 7,
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    5 ≤ (Finset.univ.filter fun j : Fin 7 =>
      ∃ b ∈ L.filter (fun a => a.card = 4), (∃ A : ↑L3, c3 A = j) ∧ ∀ A : ↑L3, c3 A = j → A.1 = b).card) →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1).card ≤ 2 →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card ≠ 1 →
  (¬ ∃ c3 : ↑L3 → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c3 : ↑L3 → Fin 8, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore h10 h12 _hLlo _hLhi _hW12 hb4 hn4 hno34 hk7 hP_le2
  by_cases h7 : ∃ c3 : ↑L3 → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · obtain ⟨c3, hc3⟩ := h7
    exact (E19H44H2R1Glue.close_P_le_2_k7 L hsize hlin hcov hb4 hMcore h10 h12 hn4 hno34 hP_le2 c3 hc3).elim
  · by_cases hk4 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card = 1
    · exact (h7 (h1 L hsize hlin hcov h10 h12 hb4 hn4 hno34 hk7 hP_le2 hk4)).elim
    · obtain ⟨c8, hc8⟩ := h2 L hsize hlin hcov h10 h12 hb4 hn4 hno34 hk7 hP_le2 hk4 h7
      exact (E19H44H2R1Glue.close_P_le_2_k8 L hsize hlin hcov hb4 hMcore h10 h12 hn4 hno34 hP_le2 hk4 h7 c8 hc8).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
end
