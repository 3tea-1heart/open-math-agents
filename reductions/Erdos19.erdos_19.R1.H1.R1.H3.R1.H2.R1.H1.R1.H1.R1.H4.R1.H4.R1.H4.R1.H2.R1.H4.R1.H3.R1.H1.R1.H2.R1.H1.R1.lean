import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Choose.Basic

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1` (`n = 13`, `n_4 = 6`, `|W_0| ≠ 2`, `χ(L_3) ≤ 7`)

Exports the `E19W01K7` `k = 7` pre-cover lemmas, `E_bad` 7-coloring engine, reachability
closure, and Lemma B swap helpers, and splits `|W_0| ≠ 2` (via `magic_w0_w1_bound`:
`3 |W_0| + |W_1| ≤ 6`) into:
- `H1`: `|W_0| = 0`;
- `H2`: `|W_0| = 1`.
-/

namespace E19W01K7

namespace Priv

private abbrev Block13 := Finset (Fin 13)

section
open Finset E19H43Core
open scoped Classical

/-- Blocks of `S` receiving color `c`. -/
private noncomputable def colorBc {S : Finset (Finset (Fin 13))}
    (c3 : ↑S → Fin 7) (c : Fin 7) : Finset ↑S :=
  S.attach.filter fun A => c3 A = c

/-- Vertices covered by color `c` under a 7-coloring `c3` of `S`. -/
private noncomputable def colorU {S : Finset (Finset (Fin 13))}
    (c3 : ↑S → Fin 7) (c : Fin 7) : Finset (Fin 13) :=
  (colorBc c3 c).biUnion fun A => A.1

/-
# Core helpers for `n = 13`, `n_4 = 6`, `|W_0| ≤ 1`, `∃ 7-coloring` (`H2.R1.H1`)
-/

/- ## Part 1: `E_bad` Extremal Closure (`k = 7`, target `6` for all `v ∈ P`) -/

/-- Local copy of `contradict_hMcore_of_L2` (private in `E19H43Core`). -/
private lemma contradict_hMcore_of_L2 (L : Finset Block13)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hNmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNdisj : ∀ A e, e ∈ N (c3 A) → Disjoint A.1 e)
    (hdeg : ∀ v, k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13)
    (hacyc : ∀ B, B ⊆ Finset.univ.filter (fun v =>
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
      B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    False := by
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  apply hno
  refine ⟨k, c3, N, hc3, hNmatch, hNdisj, ?_, ?_⟩
  · intro v
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
      sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl
    have hle := card_le_card hsub
    have := hdeg v
    omega
  · intro B hB hBne
    have hBsub : B ⊆ Finset.univ.filter (fun v =>
        k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) := by
      intro v hvB
      have hvM := (mem_filter.mp (hB hvB)).2
      have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
        sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl
      have hle := card_le_card hsub
      have hdv := hdeg v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    obtain ⟨x, hxB, hdegx⟩ := hacyc B hBsub hBne
    refine ⟨x, hxB, ?_⟩
    have hsub : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B) ⊆
        (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B) :=
      filter_subset_filter _ (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
    exact (card_le_card hsub).trans hdegx

/-- Star acyclicity: if every edge of `E` of size `2` lying inside `T` contains `s`,
then `E` is acyclic on `T`. -/
private lemma star_acyclic_of_center (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Finset (Fin 13)) (s : Fin 13)
    (hstar : ∀ e ∈ E, e ⊆ T → s ∈ e) :
    ∀ B, B ⊆ T → B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  by_cases hother : ∃ x ∈ B, x ≠ s
  · obtain ⟨x, hxB, hxs⟩ := hother
    refine ⟨x, hxB, ?_⟩
    have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, s}} := by
      intro e he
      obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
      have hse : s ∈ e := hstar e heE (heB.trans hBT)
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE2 e heE)
      rw [mem_singleton]
      simp only [mem_insert, mem_singleton] at hxe hse
      rcases hxe with rfl | rfl <;> rcases hse with rfl | rfl
      · exact absurd rfl hxs
      · rfl
      · exact pair_comm _ _
      · exact absurd rfl hxs
    exact (card_le_card hsub).trans (by simp)
  · push Not at hother
    obtain ⟨x, hxB⟩ := hBne
    have hxs : x = s := hother x hxB
    refine ⟨x, hxB, ?_⟩
    have hemp : (E.filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heE, _, heB⟩ := mem_filter.mp he
      have hle : e.card ≤ B.card := card_le_card heB
      have hB1 : B.card ≤ 1 := by
        have hBs : B ⊆ {x} := fun y hy => mem_singleton.mpr ((hother y hy).trans hxs.symm)
        exact (card_le_card hBs).trans (by simp)
      have := hE2 e heE
      omega
    rw [hemp, card_empty]; omega

set_option maxHeartbeats 600000 in
/-- Extremal `k = 7` closure with `E_bad` covered and `rem N0 v ≤ 6` for all `v ∈ P`.
Since `d4(v) ≥ 2 ⇒ d2(v) ≤ 6`, EVERY vertex automatically has `rem N v ≤ 6` when `N` extends `N0`.
Maximizing `|⋃ N|` over valid extensions forces every uncovered `H`-edge avoiding `s1` to lie in `E_bad`,
contradicting `E_bad ⊆ ⋃ N0 ⊆ ⋃ N`. -/
private lemma extremal_close_k7_ebad (L : Finset Block13)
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
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (s1 : Fin 13)
    (hW0_le1 : ∀ v : Fin 13, v ≠ s1 → 1 ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card)
    (N0 : Fin 7 → Finset Block13)
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A, ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (hN0_rem : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hN0_ebad : ∀ e ∈ L.filter fun e => e.card = 2, s1 ∉ e →
      (∀ u ∈ e, (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1) →
      (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) →
      (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0) →
      e ∈ Finset.univ.biUnion N0) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let Valid := fun (F : Fin 7 → Finset Block13) =>
    (∀ c, F c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
    (∀ c, N0 c ⊆ F c)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ => Subset.rfl⟩
  have hL2_card : L2.card ≤ 78 := by
    have h78 := count_4_3_eq_78 L hsize hlin hcov hb4
    have hsub : L2.card ≤ L.card := card_le_card (filter_subset _ L)
    omega
  let key := fun (F : Fin 7 → Finset Block13) => 78 - (Finset.univ.biUnion F).card
  have hQex : ∃ m, ∃ F, Valid F ∧ key F = m := ⟨key N0, N0, hV0, rfl⟩
  obtain ⟨N, hVN, hNkey⟩ := Nat.find_spec hQex
  have hNmin : ∀ F, Valid F → key N ≤ key F := fun F hVF => by
    rw [hNkey]; exact Nat.find_min' hQex ⟨F, hVF, rfl⟩
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_ext⟩ := hVN
  have hU_sub : Finset.univ.biUnion N0 ⊆ Finset.univ.biUnion N :=
    biUnion_subset.mpr fun c _ => (hN_ext c).trans (subset_biUnion_of_mem N (mem_univ c))
  have hrem_le : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 6 := fun v =>
    (card_le_card (sdiff_subset_sdiff Subset.rfl hU_sub)).trans (hN0_rem v)
  have hfree_card : ∀ v : Fin 13,
      (Finset.univ.filter fun c : Fin 7 =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card +
        (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ v ∈ b).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = 7 := by
    intro v
    let freeC := Finset.univ.filter fun c : Fin 7 =>
      (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
    let Cb := Finset.univ.filter fun c : Fin 7 => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let Cm := Finset.univ.filter fun c : Fin 7 => ∃ e ∈ N c, v ∈ e
    have hdisj_bm : Disjoint Cb Cm := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc1).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc2).2
      exact Finset.disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hpart : freeC.card + Cb.card + Cm.card = 7 := by
      have hu : freeC ∪ (Cb ∪ Cm) = Finset.univ := by
        ext c; simp only [freeC, Cb, Cm, mem_union, mem_filter, mem_univ, true_and]
        by_cases h1 : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
        · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl h1)⟩
        · by_cases h2 : ∃ e ∈ N c, v ∈ e
          · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr h2)⟩
          · exact ⟨fun _ => trivial, fun _ => Or.inl ⟨fun A hA hvA => h1 ⟨A, hA, hvA⟩, fun e he hve => h2 ⟨e, he, hve⟩⟩⟩
      have hd1 : Disjoint freeC (Cb ∪ Cm) := by
        rw [Finset.disjoint_left]; intro c hc1 hc2
        obtain ⟨hnb, hne⟩ := (mem_filter.mp hc1).2
        rcases mem_union.mp hc2 with h | h
        · obtain ⟨A, hA, hvA⟩ := (mem_filter.mp h).2; exact hnb A hA hvA
        · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h).2; exact hne e heN hve
      have hcard := congrArg Finset.card hu
      rw [card_union_of_disjoint hd1, card_union_of_disjoint hdisj_bm, card_univ, Fintype.card_fin] at hcard
      omega
    have hCb_eq : Cb.card = (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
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
        · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨⟨hbL, by omega⟩, hvb⟩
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
    have hfc_eq : freeC.card = (Finset.univ.filter fun c : Fin 7 =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card := rfl
    omega
  have hstar : ∀ e ∈ (L2 \ Finset.univ.biUnion N),
      e ⊆ Finset.univ.filter (fun v =>
        7 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
      s1 ∈ e := by
    intro e he hsubT
    obtain ⟨he2, henu⟩ := mem_sdiff.mp he
    obtain ⟨heL, hec2⟩ := mem_filter.mp he2
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp hec2
    by_contra hsne
    have hus : u ≠ s1 := fun h => hsne (h ▸ mem_insert_self u {w})
    have hws : w ≠ s1 := fun h => hsne (h ▸ mem_insert_of_mem (mem_singleton_self w))
    have huT : ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N).card = 6 := by
      have := (mem_filter.mp (hsubT (mem_insert_self u {w}))).2; omega
    have hwT : ((L.filter fun e => e.card = 2 ∧ w ∈ e) \ Finset.univ.biUnion N).card = 6 := by
      have := (mem_filter.mp (hsubT (mem_insert_of_mem (mem_singleton_self w)))).2; omega
    let freeU := Finset.univ.filter fun c : Fin 7 =>
      (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ f ∈ N c, u ∉ f)
    let freeW := Finset.univ.filter fun c : Fin 7 =>
      (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ f ∈ N c, w ∉ f)
    have hfu := hfree_card u
    have hfw := hfree_card w
    have h12u : (L.filter fun b => b.card = 2 ∧ u ∈ b).card +
        3 * (L.filter fun b => b.card = 4 ∧ u ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 12 := by
      convert deg_eq_12_gen L hsize hlin hcov hb4 u
    have h12w : (L.filter fun b => b.card = 2 ∧ w ∈ b).card +
        3 * (L.filter fun b => b.card = 4 ∧ w ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 12 := by
      convert deg_eq_12_gen L hsize hlin hcov hb4 w
    have hru : ((L.filter fun b => b.card = 2 ∧ u ∈ b) \ Finset.univ.biUnion N).card +
        ((L.filter fun b => b.card = 2 ∧ u ∈ b) ∩ Finset.univ.biUnion N).card =
        (L.filter fun b => b.card = 2 ∧ u ∈ b).card := card_sdiff_add_card_inter _ _
    have hrw : ((L.filter fun b => b.card = 2 ∧ w ∈ b) \ Finset.univ.biUnion N).card +
        ((L.filter fun b => b.card = 2 ∧ w ∈ b) ∩ Finset.univ.biUnion N).card =
        (L.filter fun b => b.card = 2 ∧ w ∈ b).card := card_sdiff_add_card_inter _ _
    have hdisj_fw : Disjoint freeU freeW := by
      rw [Finset.disjoint_left]; intro c hcU hcW
      obtain ⟨hnbU, hneU⟩ := (mem_filter.mp hcU).2
      obtain ⟨hnbW, hneW⟩ := (mem_filter.mp hcW).2
      let N' : Fin 7 → Finset Block13 := fun c' => if c' = c then insert {u, w} (N c) else N c'
      have hVN' : Valid N' := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro c'; dsimp only [N']; split_ifs
          · exact insert_subset_iff.mpr ⟨he2, hN_sub c⟩
          · exact hN_sub c'
        · intro c' e₁ he₁ e₂ he₂ hne; dsimp only [N'] at he₁ he₂; split_ifs at he₁ he₂
          · rcases mem_insert.mp he₁ with rfl | h1 <;> rcases mem_insert.mp he₂ with rfl | h2
            · exact absurd rfl hne
            · rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [mem_insert, mem_singleton] at hx1
              rcases hx1 with rfl | rfl
              · exact hneU e₂ h2 hx2
              · exact hneW e₂ h2 hx2
            · rw [Finset.disjoint_right]; intro x hx1 hx2
              simp only [mem_insert, mem_singleton] at hx1
              rcases hx1 with rfl | rfl
              · exact hneU e₁ h1 hx2
              · exact hneW e₁ h1 hx2
            · exact hN_match c e₁ h1 e₂ h2 hne
          · exact hN_match c' e₁ he₁ e₂ he₂ hne
        · intro A f hf; dsimp only [N'] at hf; split_ifs at hf with hAc
          · rcases mem_insert.mp hf with rfl | hfN
            · rw [Finset.disjoint_right]; intro x hxu hxA
              simp only [mem_insert, mem_singleton] at hxu
              rcases hxu with rfl | rfl
              · exact hnbU A hAc hxA
              · exact hnbW A hAc hxA
            · exact hN_disjB A f (hAc ▸ hfN)
          · exact hN_disjB A f hf
        · intro c₁ c₂ hne; dsimp only [N']
          by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c <;> simp only [h1, h2, ↓reduceIte]
          · exact absurd (h1.trans h2.symm) hne
          · rw [Finset.disjoint_insert_left]
            exact ⟨fun hm => henu (mem_biUnion.mpr ⟨c₂, mem_univ c₂, hm⟩), hN_pdisj c c₂ (h1 ▸ hne)⟩
          · rw [Finset.disjoint_insert_right]
            exact ⟨fun hm => henu (mem_biUnion.mpr ⟨c₁, mem_univ c₁, hm⟩), hN_pdisj c₁ c (h2 ▸ hne)⟩
          · exact hN_pdisj c₁ c₂ hne
        · intro c'; dsimp only [N']; split_ifs with hc'
          · rw [hc']; exact (hN_ext c).trans (subset_insert _ _)
          · exact hN_ext c'
      have hU_eq : Finset.univ.biUnion N' = insert {u, w} (Finset.univ.biUnion N) := by
        ext f; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
        constructor
        · rintro ⟨c', hf⟩; split_ifs at hf with hc'
          · rcases mem_insert.mp hf with rfl | h
            · exact Or.inl rfl
            · exact Or.inr ⟨c, h⟩
          · exact Or.inr ⟨c', hf⟩
        · rintro (rfl | ⟨c', hf⟩)
          · exact ⟨c, by simp⟩
          · refine ⟨c', ?_⟩; split_ifs with hc'
            · exact mem_insert_of_mem (hc' ▸ hf)
            · exact hf
      have hU_subL2 : Finset.univ.biUnion N' ⊆ L2 :=
        biUnion_subset.mpr (fun c' _ => hVN'.1 c')
      have hcardN' : (Finset.univ.biUnion N').card = (Finset.univ.biUnion N).card + 1 := by
        rw [hU_eq, card_insert_of_notMem henu]
      have hcard_le : (Finset.univ.biUnion N').card ≤ 78 := (card_le_card hU_subL2).trans hL2_card
      have hmin := hNmin N' hVN'
      dsimp only [key] at hmin
      omega
    have hsum_le : freeU.card + freeW.card ≤ 7 := by
      have h1 := card_union_of_disjoint hdisj_fw
      have h2 : (freeU ∪ freeW).card ≤ 7 := (card_le_univ _).trans (by simp)
      omega
    have hfu_eq : freeU.card = (Finset.univ.filter fun c : Fin 7 =>
        (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ e ∈ N c, u ∉ e)).card := rfl
    have hfw_eq : freeW.card = (Finset.univ.filter fun c : Fin 7 =>
        (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ e ∈ N c, w ∉ e)).card := rfl
    have hdu1 := hW0_le1 u hus
    have hdw1 := hW0_le1 w hws
    -- 2*d4(u) + d3(u) + 2*d4(w) + d3(w) ≤ 5, and d4(u), d4(w) ≥ 1 => d4(u)=d4(w)=1, d3(u)+d3(w) ≤ 1!
    have hdu_eq : (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1 := by omega
    have hdw_eq : (L.filter fun b => b.card = 4 ∧ w ∈ b).card = 1 := by omega
    have hd3_sum : (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ w ∈ b).card ≤ 1 := by omega
    have hin_N0 : ({u, w} : Block13) ∈ Finset.univ.biUnion N0 := by
      apply hN0_ebad {u, w} he2 hsne
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
      · by_cases hu0 : (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0
        · exact ⟨u, mem_insert_self u {w}, hu0⟩
        · exact ⟨w, mem_insert_of_mem (mem_singleton_self w), by omega⟩
    exact henu (hU_sub hin_N0)
  exact contradict_hMcore_of_L2 L hMcore 7 c3 N hc3 hN_match hN_disjB
    (fun v => by have := hrem_le v; omega)
    (star_acyclic_of_center (L2 \ Finset.univ.biUnion N)
      (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2)
      (Finset.univ.filter fun v =>
        7 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13)
      s1 hstar)

/- ## Part 2: Minimum-Sum-of-Squares 7-Coloring, `single_t0`, `no_size_11`, and Per-Color Bounds -/

/-- Pick a proper 7-coloring `c3` of `L3` minimizing `∑ c, (colorU c3 c).card ^ 2`. -/
private lemma exists_min_sum_sq_col7 (L : Finset Block13)
    (hc7 : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∃ c3 : ↑L3 → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      ∀ c3' : ↑L3 → Fin 7,
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
        ∑ c : Fin 7, (colorU c3 c).card ^ 2 ≤ ∑ c : Fin 7, (colorU c3' c).card ^ 2 := by
  intro L3
  let score := fun (f : ↑L3 → Fin 7) => ∑ c : Fin 7, (colorU f c).card ^ 2
  have hex : ∃ m, ∃ f : ↑L3 → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B) ∧ score f = m := by
    obtain ⟨f, hf⟩ := hc7; exact ⟨score f, f, hf, rfl⟩
  obtain ⟨f, hf, hfm⟩ := Nat.find_spec hex
  exact ⟨f, hf, fun f' hf' => by
    change score f ≤ score f'; rw [hfm]; exact Nat.find_min' hex ⟨f', hf', rfl⟩⟩

/-- Basic properties of color classes `U c` of a proper 7-coloring `c3` of `L3`:
pairwise disjointness of blocks in color `c`, exact size `|U c| = 4 * c4 + 3 * c3`,
and `c4 ≤ 2` (from `hno3`). -/
private lemma color_class_basics (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c : Fin 7) :
    let Bc := colorBc c3 c
    let B4c := Bc.filter fun A => A.1.card = 4
    let B3c := Bc.filter fun A => A.1.card = 3
    let Uc := colorU c3 c
    (∀ A ∈ Bc, ∀ B ∈ Bc, A ≠ B → Disjoint A.1 B.1) ∧
    Bc.card = B4c.card + B3c.card ∧
    Uc.card = 4 * B4c.card + 3 * B3c.card ∧
    B4c.card ≤ 2 := by
  intro Bc B4c B3c Uc
  have hdisj : ∀ A ∈ Bc, ∀ B ∈ Bc, A ≠ B → Disjoint A.1 B.1 := by
    intro A hA B hB hne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    have h1 := (mem_filter.mp hA).2
    have h2 := (mem_filter.mp hB).2
    exact hc3 A B hne (nonempty_iff_ne_empty.mpr hne_int) (h1.trans h2.symm)
  have hpart : Bc = B4c ∪ B3c := by
    ext A; simp only [B4c, B3c, mem_union, mem_filter]
    constructor
    · intro hA
      have hL3 := mem_filter.mp A.2
      have h4 := hb4 A.1 hL3.1
      have h3 := hL3.2
      by_cases h : A.1.card = 4
      · exact Or.inl ⟨hA, h⟩
      · exact Or.inr ⟨hA, by omega⟩
    · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
  have hdisj43 : Disjoint B4c B3c := by
    rw [Finset.disjoint_left]; intro A h4 h3
    have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hcard_bc : Bc.card = B4c.card + B3c.card := by
    rw [hpart, card_union_of_disjoint hdisj43]
  have hcard_Uc : Uc.card = 4 * B4c.card + 3 * B3c.card := by
    rw [show Uc = Bc.biUnion fun A => A.1 from rfl, card_biUnion (fun A hA B hB hne => hdisj A hA B hB hne)]
    rw [hpart, sum_union hdisj43]
    have h4s : ∑ A ∈ B4c, A.1.card = 4 * B4c.card := by
      rw [sum_congr rfl (fun A hA => (mem_filter.mp hA).2), sum_const, smul_eq_mul, mul_comm]
    have h3s : ∑ A ∈ B3c, A.1.card = 3 * B3c.card := by
      rw [sum_congr rfl (fun A hA => (mem_filter.mp hA).2), sum_const, smul_eq_mul, mul_comm]
    rw [h4s, h3s]
  have hc4_le2 : B4c.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ B4c.card := by omega
    obtain ⟨s3, hs3sub, hs3card⟩ := exists_subset_card_eq hge3
    obtain ⟨A1, A2, A3, h12, h13, h23, hs3eq⟩ := card_eq_three.mp hs3card
    have hA1 : A1 ∈ B4c := hs3sub (hs3eq ▸ by simp)
    have hA2 : A2 ∈ B4c := hs3sub (hs3eq ▸ by simp)
    have hA3 : A3 ∈ B4c := hs3sub (hs3eq ▸ by simp)
    apply hno3
    refine ⟨A1.1, (mem_filter.mp A1.2).1, A2.1, (mem_filter.mp A2.2).1, A3.1, (mem_filter.mp A3.2).1,
      (mem_filter.mp hA1).2, (mem_filter.mp hA2).2, (mem_filter.mp hA3).2,
      hdisj A1 (mem_filter.mp hA1).1 A2 (mem_filter.mp hA2).1 h12,
      hdisj A1 (mem_filter.mp hA1).1 A3 (mem_filter.mp hA3).1 h13,
      hdisj A2 (mem_filter.mp hA2).1 A3 (mem_filter.mp hA3).1 h23⟩
  exact ⟨hdisj, hcard_bc, hcard_Uc, hc4_le2⟩

/-- In a min-sum-of-squares 7-coloring with `|L3| ≥ 8`, every color class is nonempty (`c4 + c3 ≥ 1`). -/
private lemma min_sum_sq_nonempty_class (L : Finset Block13)
    (hlo : 8 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmin : ∀ c3' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 7, (colorU c3 c).card ^ 2 ≤ ∑ c : Fin 7, (colorU c3' c).card ^ 2)
    (c0 : Fin 7) :
    1 ≤ (colorBc c3 c0).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  by_contra hlt
  have h0 : (colorBc c3 c0).card = 0 := by omega
  have hemp : colorBc c3 c0 = ∅ := card_eq_zero.mp h0
  have hbc_eq : ∀ c : Fin 7, colorBc c3 c = L3.attach.filter fun A => c3 A = c := fun _ => rfl
  -- By pigeonhole, since ∑_c |Bc| = |L3| ≥ 8 > 7, some color c1 has ≥ 2 blocks!
  have hsum_card : ∑ c : Fin 7, (colorBc c3 c).card = L3.card := by
    rw [← card_biUnion]
    · have hu : Finset.univ.biUnion (fun c => colorBc c3 c) = L3.attach := by
        ext A; simp [colorBc, L3]
      rw [hu, card_attach]
    · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro A h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hex_ge2 : ∃ c1 : Fin 7, 2 ≤ (colorBc c3 c1).card := by
    by_contra hall
    push Not at hall
    have hle7 : ∑ c : Fin 7, (colorBc c3 c).card ≤ ∑ _c : Fin 7, 1 :=
      sum_le_sum fun c _ => Nat.le_of_lt_succ (hall c)
    simp at hle7
    change 8 ≤ L3.card at hlo
    omega
  obtain ⟨c1, hc1_ge2⟩ := hex_ge2
  have hc1_ne : c1 ≠ c0 := fun h => by rw [h, h0] at hc1_ge2; omega
  obtain ⟨A0, hA0⟩ := card_pos.mp (by omega : 0 < (colorBc c3 c1).card)
  have hA0_c : c3 A0 = c1 := (mem_filter.mp hA0).2
  let c3' : ↑L3 → Fin 7 := fun A => if A = A0 then c0 else c3 A
  have hc3' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := by
    intro A B hne hint
    dsimp only [c3']
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hne
    · intro h; have : B ∈ colorBc c3 c0 := mem_filter.mpr ⟨mem_attach _ B, h.symm⟩
      rw [hemp] at this; exact notMem_empty _ this
    · intro h; have : A ∈ colorBc c3 c0 := mem_filter.mpr ⟨mem_attach _ A, h⟩
      rw [hemp] at this; exact notMem_empty _ this
    · exact hc3 A B hne hint
  have hle := hmin c3' hc3'
  let U := @colorU L3
  have hother : ∀ c : Fin 7, c ≠ c0 → c ≠ c1 → U c3' c = U c3 c := by
    intro c hc0 hc1
    simp only [U, colorU, colorBc]
    congr 1; ext A; simp only [mem_filter, mem_attach, true_and, c3']
    by_cases hA : A = A0
    · subst hA; simp [hc0.symm, hA0_c, hc1.symm]
    · simp [hA]
  have hU_c0 : U c3 c0 = ∅ := by simp [U, colorU, hemp]
  have hU'_c0 : U c3' c0 = A0.1 := by
    have hfilt : colorBc c3' c0 = {A0} := by
      ext A; simp only [colorBc, mem_filter, mem_attach, true_and, mem_singleton, c3']
      constructor
      · intro h; by_cases hA : A = A0
        · exact hA
        · rw [if_neg hA] at h
          have : A ∈ colorBc c3 c0 := mem_filter.mpr ⟨mem_attach _ A, h⟩
          rw [hemp] at this; exact absurd this (notMem_empty _)
      · rintro rfl; simp
    simp [U, colorU, hfilt]
  have hU'_c1 : (U c3' c1).card + A0.1.card = (U c3 c1).card := by
    have hdisj_c1 : ∀ A ∈ colorBc c3 c1, ∀ B ∈ colorBc c3 c1, A ≠ B → Disjoint A.1 B.1 := by
      intro A hA B hB hne
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      exact hc3 A B hne (nonempty_iff_ne_empty.mpr hne_int) ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    have hfilt : colorBc c3' c1 = (colorBc c3 c1).erase A0 := by
      ext A; simp only [colorBc, mem_filter, mem_attach, true_and, mem_erase, c3']
      by_cases hA : A = A0
      · subst hA; simp [hc1_ne.symm]
      · simp [hA]
    have hcard1 : (U c3 c1).card = ∑ A ∈ colorBc c3 c1, A.1.card :=
      card_biUnion (fun A hA B hB hne => hdisj_c1 A hA B hB hne)
    have hcard1' : (U c3' c1).card = ∑ A ∈ (colorBc c3 c1).erase A0, A.1.card := by
      rw [show U c3' c1 = (colorBc c3' c1).biUnion fun A => A.1 from rfl, hfilt]
      exact card_biUnion (fun A hA B hB hne => hdisj_c1 A (erase_subset _ _ hA) B (erase_subset _ _ hB) hne)
    rw [hcard1, hcard1', sum_erase_add _ _ hA0]
  have hU'_c1_pos : 3 ≤ (U c3' c1).card := by
    have hne : ((colorBc c3 c1).erase A0).Nonempty := by
      rw [← card_pos, card_erase_of_mem hA0]; omega
    obtain ⟨B0, hB0⟩ := hne
    have hB0_c3' : c3' B0 = c1 := by
      have hneB : B0 ≠ A0 := (mem_erase.mp hB0).1
      have hB0c : c3 B0 = c1 := (mem_filter.mp (mem_erase.mp hB0).2).2
      simp [c3', hneB, hB0c]
    have hsub : B0.1 ⊆ U c3' c1 :=
      subset_biUnion_of_mem (fun A : ↑L3 => A.1) (mem_filter.mpr ⟨mem_attach _ B0, hB0_c3'⟩)
    exact ((mem_filter.mp B0.2).2).trans (card_le_card hsub)
  have hA0_pos : 3 ≤ A0.1.card := (mem_filter.mp A0.2).2
  -- Compare sums at c0, c1, and other colors
  have hsplit : ∀ f : ↑L3 → Fin 7,
      ∑ c : Fin 7, (U f c).card ^ 2 =
        (U f c0).card ^ 2 + (U f c1).card ^ 2 +
        ∑ c ∈ (Finset.univ.erase c0).erase c1, (U f c).card ^ 2 := by
    intro f
    have hc1_mem : c1 ∈ Finset.univ.erase c0 := mem_erase.mpr ⟨hc1_ne, mem_univ c1⟩
    rw [← add_sum_erase Finset.univ (fun c => (U f c).card ^ 2) (mem_univ c0)]
    rw [← add_sum_erase (Finset.univ.erase c0) (fun c => (U f c).card ^ 2) hc1_mem]
    ring
  rw [hsplit c3, hsplit c3'] at hle
  have hrest_eq : ∑ c ∈ (Finset.univ.erase c0).erase c1, (U c3' c).card ^ 2 =
      ∑ c ∈ (Finset.univ.erase c0).erase c1, (U c3 c).card ^ 2 := by
    refine sum_congr rfl fun c hc => ?_
    have hc1 := (mem_erase.mp hc).1
    have hc0 := (mem_erase.mp (mem_erase.mp hc).2).1
    rw [hother c hc0 hc1]
  rw [hrest_eq, hU_c0, hU'_c0, card_empty] at hle
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Lemma A (`min_sum_sq_single_t0`)**: If `c3` minimizes `∑ |U c|^2`, and `c0` has ONLY ONE block
`t0` (of size `3`), then for any other color `c ≠ c0` and any block `A` in `c`, if `A` is disjoint
from `t0`, then `(U c).card ≤ 3 + A.1.card`.
Consequently, summing over blocks in `c`, the number `k4 + k3` of vertices of `U c` outside `t0`
satisfies `k4 + k3 ≤ 2 * c4 + 2 * c3 + 2`! -/
private lemma single_t0_block_inter (L : Finset Block13)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmin : ∀ c3' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 7, (colorU c3 c).card ^ 2 ≤ ∑ c : Fin 7, (colorU c3' c).card ^ 2)
    (c0 c : Fin 7) (hne : c ≠ c0)
    (t0 : ↑(L.filter fun b => 3 ≤ b.card)) (ht0_card : t0.1.card = 3)
    (hc0_only : ∀ X, c3 X = c0 ↔ X = t0)
    (A : ↑(L.filter fun b => 3 ≤ b.card)) (hAc : c3 A = c)
    (hdisj : Disjoint A.1 t0.1) :
    (colorU c3 c).card ≤ 3 + A.1.card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let c3' : ↑L3 → Fin 7 := fun X => if X = A then c0 else c3 X
  have hc3' : ∀ X Y, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c3' X ≠ c3' Y := by
    intro X Y hXY hint
    dsimp only [c3']
    by_cases h1 : X = A <;> by_cases h2 : Y = A <;> simp only [h1, h2, ↓reduceIte]
    · exact absurd (h1.trans h2.symm) hXY
    · intro h
      have hY0 : Y = t0 := (hc0_only Y).mp h.symm
      subst h1; subst hY0
      exact absurd (Finset.disjoint_iff_inter_eq_empty.mp hdisj) (nonempty_iff_ne_empty.mp hint)
    · intro h
      have hX0 : X = t0 := (hc0_only X).mp h
      subst h2; subst hX0
      exact absurd (Finset.disjoint_iff_inter_eq_empty.mp hdisj.symm) (nonempty_iff_ne_empty.mp hint)
    · exact hc3 X Y hXY hint
  have hle := hmin c3' hc3'
  let U := @colorU L3
  have hA_ne_t0 : A ≠ t0 := fun h => hne (hAc.symm.trans (h ▸ (hc0_only t0).mpr rfl))
  have hother : ∀ k : Fin 7, k ≠ c0 → k ≠ c → U c3' k = U c3 k := by
    intro k hk0 hkc
    simp only [U, colorU, colorBc]
    congr 1; ext X; simp only [mem_filter, mem_attach, true_and, c3']
    by_cases hX : X = A
    · subst hX; simp [hk0.symm, hAc, hkc.symm]
    · simp [hX]
  have hc0_eq : colorBc c3 c0 = {t0} := by
    ext X; simp only [colorBc, mem_filter, mem_attach, true_and, mem_singleton]
    exact hc0_only X
  have hU_c0 : (U c3 c0).card = 3 := by
    rw [show U c3 c0 = (colorBc c3 c0).biUnion fun X => X.1 from rfl, hc0_eq, singleton_biUnion, ht0_card]
  have hU'_c0 : (U c3' c0).card = 3 + A.1.card := by
    have hfilt : colorBc c3' c0 = {A, t0} := by
      ext X; simp only [colorBc, mem_filter, mem_attach, true_and, mem_insert, mem_singleton, c3']
      constructor
      · intro h; by_cases hX : X = A
        · exact Or.inl hX
        · rw [if_neg hX] at h; exact Or.inr ((hc0_only X).mp h)
      · rintro (rfl | rfl)
        · simp
        · simp [hA_ne_t0.symm, (hc0_only X).mpr rfl]
    rw [show U c3' c0 = (colorBc c3' c0).biUnion fun X => X.1 from rfl,
        hfilt, biUnion_insert, singleton_biUnion, card_union_of_disjoint hdisj, ht0_card, add_comm]
  have hU'_c : (U c3' c).card + A.1.card = (U c3 c).card := by
    have hdisj_c : ∀ X ∈ colorBc c3 c, ∀ Y ∈ colorBc c3 c, X ≠ Y → Disjoint X.1 Y.1 := by
      intro X hX Y hY hXY
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      exact hc3 X Y hXY (nonempty_iff_ne_empty.mpr hne_int) ((mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm)
    have hfilt : colorBc c3' c = (colorBc c3 c).erase A := by
      ext X; simp only [colorBc, mem_filter, mem_attach, true_and, mem_erase, c3']
      by_cases hX : X = A
      · subst hX; simp [hne.symm]
      · simp [hX]
    have hA_mem : A ∈ colorBc c3 c := mem_filter.mpr ⟨mem_attach _ A, hAc⟩
    have h1 : (U c3 c).card = ∑ X ∈ colorBc c3 c, X.1.card :=
      card_biUnion (fun X hX Y hY hXY => hdisj_c X hX Y hY hXY)
    have h2 : (U c3' c).card = ∑ X ∈ (colorBc c3 c).erase A, X.1.card := by
      rw [show U c3' c = (colorBc c3' c).biUnion fun X => X.1 from rfl, hfilt]
      exact card_biUnion (fun X hX Y hY hXY => hdisj_c X (erase_subset _ _ hX) Y (erase_subset _ _ hY) hXY)
    rw [h1, h2, sum_erase_add _ _ hA_mem]
  have hsplit : ∀ f : ↑L3 → Fin 7,
      ∑ k : Fin 7, (U f k).card ^ 2 =
        (U f c0).card ^ 2 + (U f c).card ^ 2 +
        ∑ k ∈ (Finset.univ.erase c0).erase c, (U f k).card ^ 2 := by
    intro f
    have hc_mem : c ∈ Finset.univ.erase c0 := mem_erase.mpr ⟨hne, mem_univ c⟩
    rw [← add_sum_erase Finset.univ (fun k => (U f k).card ^ 2) (mem_univ c0)]
    rw [← add_sum_erase (Finset.univ.erase c0) (fun k => (U f k).card ^ 2) hc_mem]
    ring
  rw [hsplit c3, hsplit c3'] at hle
  have hrest_eq : ∑ k ∈ (Finset.univ.erase c0).erase c, (U c3' k).card ^ 2 =
      ∑ k ∈ (Finset.univ.erase c0).erase c, (U c3 k).card ^ 2 := by
    refine sum_congr rfl fun k hk => ?_
    rw [hother k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  rw [hrest_eq, hU_c0, hU'_c0] at hle
  have hA_pos : 0 < A.1.card := by have := (mem_filter.mp A.2).2; omega
  nlinarith

/-- Linear corollary of `single_t0_block_inter`: if `c0` has only one block `t0` of size `3`,
then for any `c ≠ c0`, the number of vertices of `U c` outside `t0` is at most `2*c4 + 2*c3 + 2`. -/
private lemma single_t0_linear_bound (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmin : ∀ c3' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 7, (colorU c3 c).card ^ 2 ≤ ∑ c : Fin 7, (colorU c3' c).card ^ 2)
    (c0 c : Fin 7) (hne : c ≠ c0)
    (t0 : ↑(L.filter fun b => 3 ≤ b.card)) (ht0_card : t0.1.card = 3)
    (hc0_only : ∀ X, c3 X = c0 ↔ X = t0) :
    let Bc := colorBc c3 c
    let B4c := Bc.filter fun A => A.1.card = 4
    let B3c := Bc.filter fun A => A.1.card = 3
    let Uc := colorU c3 c
    (Uc \ t0.1).card ≤ 2 * B4c.card + 2 * B3c.card + 2 := by
  intro Bc B4c B3c Uc
  obtain ⟨hdisj, _, hUc, hc4_le2⟩ := color_class_basics L hb4 hno3 c3 hc3 c
  change Uc.card = 4 * B4c.card + 3 * B3c.card at hUc
  change B4c.card ≤ 2 at hc4_le2
  have hUc_le13 : Uc.card ≤ 13 := (card_le_univ _).trans (by simp)
  by_cases hle6 : Uc.card ≤ 6
  · have h1 : (Uc \ t0.1).card ≤ Uc.card := card_le_card sdiff_subset
    omega
  · -- Uc.card ≥ 7
    have hdisj_sdiff : (Uc \ t0.1).card = ∑ A ∈ Bc, (A.1 \ t0.1).card := by
      have heq : Uc \ t0.1 = Bc.biUnion fun A => A.1 \ t0.1 := by
        rw [show Uc = Bc.biUnion fun A => A.1 from rfl]
        ext x; simp only [mem_sdiff, mem_biUnion]
        exact ⟨fun ⟨⟨A, hA, hxA⟩, hxt⟩ => ⟨A, hA, hxA, hxt⟩,
          fun ⟨A, hA, hxA, hxt⟩ => ⟨⟨A, hA, hxA⟩, hxt⟩⟩
      rw [heq, card_biUnion]
      intro A hA B hB hAB
      exact (hdisj A hA B hB hAB).mono sdiff_subset sdiff_subset
    have hpart : Bc = B4c ∪ B3c := by
      ext A; simp only [B4c, B3c, mem_union, mem_filter]
      constructor
      · intro hA
        have h4 := hb4 A.1 (mem_filter.mp A.2).1
        have h3 := (mem_filter.mp A.2).2
        by_cases h : A.1.card = 4
        · exact Or.inl ⟨hA, h⟩
        · exact Or.inr ⟨hA, by omega⟩
      · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
    have hdisj43 : Disjoint B4c B3c := by
      rw [Finset.disjoint_left]; intro A h4 h3
      have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
    have h3_hit : ∀ A ∈ B3c, (A.1 \ t0.1).card ≤ 2 := by
      intro A hA
      have hAc : c3 A = c := (mem_filter.mp (mem_filter.mp hA).1).2
      have hA3 : A.1.card = 3 := (mem_filter.mp hA).2
      have hnotd : ¬ Disjoint A.1 t0.1 := fun hd => by
        have hle_t0 : Uc.card ≤ 3 + A.1.card := single_t0_block_inter L c3 hc3 hmin c0 c hne t0 ht0_card hc0_only A hAc hd
        omega
      rw [Finset.not_disjoint_iff] at hnotd
      obtain ⟨x, hxA, hxt⟩ := hnotd
      have hsub : A.1 \ t0.1 ⊆ A.1.erase x := fun y hy =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp hy).2 (h ▸ hxt), (mem_sdiff.mp hy).1⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem hxA, hA3] at hle; omega
    have h4_hit : Uc.card ≥ 8 → ∀ A ∈ B4c, (A.1 \ t0.1).card ≤ 3 := by
      intro hge8 A hA
      have hAc : c3 A = c := (mem_filter.mp (mem_filter.mp hA).1).2
      have hA4 : A.1.card = 4 := (mem_filter.mp hA).2
      have hnotd : ¬ Disjoint A.1 t0.1 := fun hd => by
        have hle_t0 : Uc.card ≤ 3 + A.1.card := single_t0_block_inter L c3 hc3 hmin c0 c hne t0 ht0_card hc0_only A hAc hd
        omega
      rw [Finset.not_disjoint_iff] at hnotd
      obtain ⟨x, hxA, hxt⟩ := hnotd
      have hsub : A.1 \ t0.1 ⊆ A.1.erase x := fun y hy =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp hy).2 (h ▸ hxt), (mem_sdiff.mp hy).1⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem hxA, hA4] at hle; omega
    rw [hdisj_sdiff, hpart, sum_union hdisj43]
    have hs3 : ∑ A ∈ B3c, (A.1 \ t0.1).card ≤ 2 * B3c.card :=
      (sum_le_sum h3_hit).trans (by simp [mul_comm])
    by_cases hge8 : Uc.card ≥ 8
    · have hs4 : ∑ A ∈ B4c, (A.1 \ t0.1).card ≤ 3 * B4c.card :=
        (sum_le_sum (h4_hit hge8)).trans (by simp [mul_comm])
      omega
    · -- Uc.card = 7 => B4c.card = 1, B3c.card = 1
      have hs4 : ∑ A ∈ B4c, (A.1 \ t0.1).card ≤ 4 * B4c.card :=
        (sum_le_sum fun A hA => (card_le_card sdiff_subset).trans (by rw [(mem_filter.mp hA).2])).trans
          (by simp [mul_comm])
      omega

/-- **`no_size_11_of_W0_1`**: If `u0` has `d4(u0) = 0` and `u0 ∉ U c`, then `|U c| ≠ 11`,
hence `2 * c4 + c3 ≤ 4`! (Because `|U c| = 11` requires `c4 = 2, c3 = 1`, leaving only 2 vertices
outside `U c`, namely `u0` and one other vertex `z`, so all 4 remaining 4-blocks cannot avoid `u0`
while meeting `U c` in `≤ 3` vertices each — wait: each remaining 4-block `b` has `|b ∩ U c| ≤ 3`
since `b` meets each of the 3 blocks in `c` in `≤ 1` vertex, so `b` must contain `z` (and NOT `u0`),
so ALL 4 remaining 4-blocks pass through `z`, giving `d4(z) ≥ 4`, and since `|b ∩ b'| ≤ 1`,
the remaining `3 * 4 = 12` vertices of those 4 blocks are distinct and disjoint from `{u0, z}`,
impossible in `11` vertices!) -/
private lemma two_c4_add_c3_le_four_of_u0_not_mem (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (u0 : Fin 13) (hu0_d4 : (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card = 0)
    (c : Fin 7)
    (hu0_not : u0 ∉ colorU c3 c) :
    let Bc := colorBc c3 c
    2 * (Bc.filter fun A => A.1.card = 4).card + (Bc.filter fun A => A.1.card = 3).card ≤ 4 := by
  intro Bc
  let B4c := Bc.filter fun A => A.1.card = 4
  let B3c := Bc.filter fun A => A.1.card = 3
  let Uc := colorU c3 c
  obtain ⟨_, hBc_eq, hUc, hc4_le2⟩ := color_class_basics L hb4 hno3 c3 hc3 c
  change Bc.card = B4c.card + B3c.card at hBc_eq
  change Uc.card = 4 * B4c.card + 3 * B3c.card at hUc
  change B4c.card ≤ 2 at hc4_le2
  have hUc_le12 : Uc.card ≤ 12 := by
    have hsub : Uc ⊆ Finset.univ.erase u0 := fun x hx =>
      mem_erase.mpr ⟨fun h => hu0_not (h ▸ hx), mem_univ x⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_univ u0), card_univ, Fintype.card_fin] at this
    exact this
  by_contra hgt
  change ¬ (2 * B4c.card + B3c.card ≤ 4) at hgt
  -- Since c4 ≤ 2 and 4*c4 + 3*c3 ≤ 12 and 2*c4 + c3 ≥ 5, we MUST have c4 = 2 and c3 = 1 (Uc.card = 11)!
  have hc4_eq2 : B4c.card = 2 := by omega
  have hc3_eq1 : B3c.card = 1 := by omega
  have hUc_eq11 : Uc.card = 11 := by omega
  have hBc_card : Bc.card = 3 := by omega
  -- So Finset.univ \ Uc has size 2, containing u0 and one other vertex z!
  have hcomp_card : (Finset.univ \ Uc).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ Uc), card_univ, Fintype.card_fin, hUc_eq11]
  obtain ⟨z, hz_mem, hz_ne⟩ : ∃ z ∈ Finset.univ \ Uc, z ≠ u0 := by
    have hu0_comp : u0 ∈ Finset.univ \ Uc := mem_sdiff.mpr ⟨mem_univ u0, hu0_not⟩
    have hpos : 0 < ((Finset.univ \ Uc).erase u0).card := by
      rw [card_erase_of_mem hu0_comp, hcomp_card]; omega
    obtain ⟨z, hz⟩ := card_pos.mp hpos
    exact ⟨z, (mem_erase.mp hz).2, (mem_erase.mp hz).1⟩
  have hcomp_eq : Finset.univ \ Uc = {u0, z} := by
    symm; refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_sdiff.mpr ⟨mem_univ x, hu0_not⟩
      · exact hz_mem
    · rw [hcomp_card, card_pair hz_ne.symm]
  -- Every 4-block b in L4 \ B4c.image Subtype.val has |b ∩ Uc| ≤ 3, u0 ∉ b, so z ∈ b!
  let L4 := L.filter fun b => b.card = 4
  let R4 := L4 \ (B4c.image Subtype.val)
  have hB4_sub : B4c.image Subtype.val ⊆ L4 := by
    intro b hb; obtain ⟨A, hA, rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp hA).2⟩
  have hR4_card : R4.card = 4 := by
    rw [card_sdiff_of_subset hB4_sub, hn4, card_image_of_injective _ Subtype.val_injective, hc4_eq2]
  have hR4_z : ∀ b ∈ R4, z ∈ b := by
    intro b hb
    obtain ⟨hbL4, hb_not⟩ := mem_sdiff.mp hb
    obtain ⟨hbL, hb4c⟩ := mem_filter.mp hbL4
    have hu0_nb : u0 ∉ b := fun h => by
      have : b ∈ L.filter fun x => x.card = 4 ∧ u0 ∈ x := mem_filter.mpr ⟨hbL, hb4c, h⟩
      have := card_pos.mpr ⟨b, this⟩; omega
    have hb_not_Bc : ∀ A ∈ Bc, b ≠ A.1 := fun A hA heq => by
      apply hb_not; rw [mem_image]
      exact ⟨A, mem_filter.mpr ⟨hA, heq ▸ hb4c⟩, heq.symm⟩
    have hcap_le3 : (b ∩ Uc).card ≤ 3 := by
      have heq : b ∩ Uc = Bc.biUnion fun A => b ∩ A.1 := by
        rw [show Uc = Bc.biUnion fun A => A.1 from rfl]
        ext x; simp only [mem_inter, mem_biUnion]
        exact ⟨fun ⟨hxb, A, hA, hxA⟩ => ⟨A, hA, hxb, hxA⟩,
          fun ⟨A, hA, hxb, hxA⟩ => ⟨hxb, A, hA, hxA⟩⟩
      rw [heq]
      calc (Bc.biUnion fun A => b ∩ A.1).card
          ≤ ∑ A ∈ Bc, (b ∩ A.1).card := card_biUnion_le
        _ ≤ ∑ _A ∈ Bc, 1 := sum_le_sum fun A hA =>
            hlin b hbL A.1 (mem_filter.mp A.2).1 (hb_not_Bc A hA)
        _ = 3 := by simp [hBc_card]
    have hdiff_pos : 0 < (b \ Uc).card := by
      have := card_sdiff_add_card_inter b Uc; omega
    obtain ⟨w, hw⟩ := card_pos.mp hdiff_pos
    obtain ⟨hwb, hwnu⟩ := mem_sdiff.mp hw
    have hw_comp : w ∈ ({u0, z} : Finset (Fin 13)) := hcomp_eq ▸ mem_sdiff.mpr ⟨mem_univ w, hwnu⟩
    simp only [mem_insert, mem_singleton] at hw_comp
    rcases hw_comp with rfl | rfl
    · exact absurd hwb hu0_nb
    · exact hwb
  -- Now the 4 sets `b.erase z` for `b ∈ R4` are pairwise disjoint subsets of `Uc` of size 3 -> 12 ≤ 11!
  have hR4_disj : (R4 : Set Block13).PairwiseDisjoint (fun b => b.erase z) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have hxz : x ≠ z := (mem_erase.mp hx1).1
    have hxb1 : x ∈ b₁ := (mem_erase.mp hx1).2
    have hxb2 : x ∈ b₂ := (mem_erase.mp hx2).2
    have hzb1 : z ∈ b₁ := hR4_z b₁ hb₁
    have hzb2 : z ∈ b₂ := hR4_z b₂ hb₂
    have h2 : 2 ≤ (b₁ ∩ b₂).card := by
      have hsub : ({x, z} : Finset (Fin 13)) ⊆ b₁ ∩ b₂ := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
      exact (card_pair hxz) ▸ card_le_card hsub
    have hle1 := hlin b₁ (mem_filter.mp (mem_sdiff.mp hb₁).1).1
      b₂ (mem_filter.mp (mem_sdiff.mp hb₂).1).1 hne
    omega
  have hR4_in_Uc : (R4.biUnion fun b => b.erase z) ⊆ Uc := by
    intro x hx
    obtain ⟨b, hbR4, hxb⟩ := mem_biUnion.mp hx
    obtain ⟨hxz, hxb'⟩ := mem_erase.mp hxb
    have hbL4 := (mem_sdiff.mp hbR4).1
    have hu0_nb : u0 ∉ b := fun h => by
      have : b ∈ L.filter fun y => y.card = 4 ∧ u0 ∈ y :=
        mem_filter.mpr ⟨(mem_filter.mp hbL4).1, (mem_filter.mp hbL4).2, h⟩
      have := card_pos.mpr ⟨b, this⟩; omega
    by_contra hnotUc
    have hx_comp : x ∈ ({u0, z} : Finset (Fin 13)) := hcomp_eq ▸ mem_sdiff.mpr ⟨mem_univ x, hnotUc⟩
    simp only [mem_insert, mem_singleton] at hx_comp
    rcases hx_comp with rfl | rfl
    · exact hu0_nb hxb'
    · exact hxz rfl
  have h12_le : 12 ≤ Uc.card := by
    have hcard := card_le_card hR4_in_Uc
    rw [card_biUnion hR4_disj] at hcard
    have hsum : ∑ b ∈ R4, (b.erase z).card = 12 := by
      have hterm : ∀ b ∈ R4, (b.erase z).card = 3 := fun b hb => by
        rw [card_erase_of_mem (hR4_z b hb), (mem_filter.mp (mem_sdiff.mp hb).1).2]
      rw [sum_congr rfl hterm, sum_const, hR4_card]; simp
    omega
  omega

/-- Per-block convex lower bounds on `C(k, 2)`: for any `k : ℕ`,
`C(k, 2) ≥ 0`, `C(k, 2) ≥ k - 1`, `C(k, 2) ≥ 2*k - 3`, `C(k, 2) ≥ 3*k - 6`. -/
private lemma choose2_linear_lbs (k : ℕ) :
    k ≤ k.choose 2 + 1 ∧
    2 * k ≤ k.choose 2 + 3 ∧
    3 * k ≤ k.choose 2 + 6 := by
  have hch : 2 * k.choose 2 = k * (k - 1) := by
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have heven : 2 ∣ (m + 1) * m := Nat.even_mul_pred_self (m + 1) |>.two_dvd
      exact Nat.mul_div_cancel' heven
  rcases k with _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp
  · have hge : 6 * (k + 4) ≤ (k + 4) * (k + 3) + 12 := by nlinarith
    have hch' : 2 * (k + 4).choose 2 = (k + 4) * (k + 3) := by simpa using hch
    have hge1 : 2 * (k + 4) ≤ (k + 4) * (k + 3) + 2 := by nlinarith
    have hge2 : 4 * (k + 4) ≤ (k + 4) * (k + 3) + 6 := by nlinarith
    change k + 4 ≤ (k + 4).choose 2 + 1 ∧ 2 * (k + 4) ≤ (k + 4).choose 2 + 3 ∧ 3 * (k + 4) ≤ (k + 4).choose 2 + 6
    omega

/-- Total disjoint-pair budget: in any proper 7-coloring `c3` of `L3` when `n4 = 6`,
if `S_pair = {c : c4(c) = 2}` and `S_bv = {c : ∃ b ∈ B4(c), Disjoint b b_v}` (for a fixed 4-block `b_v`),
then `|S_pair| + |S_bv| ≤ dp_budget` when `c_0 = c(b_v) ∉ S_pair ∪ S_bv` — wait: even stronger,
every unordered disjoint pair of 4-blocks `{b1, b2}` in `L4` contributes `2` to `30 - c2`,
so the total number of unordered disjoint pairs of 4-blocks is `(30 - c2) / 2 ≤ 6 - 3*W0 - W1`!
And the disjoint pairs `{b1, b2}` with `c3 b1 = c3 b2 = c` (for `c ∈ S_pair`, `c ≠ c(b_v)`)
are ALL disjoint from the disjoint pairs `{b, b_v}` (for `b ∈ B4(c)`, `Disjoint b b_v`),
because `b_v` has color `c(b_v) ≠ c`! -/
private lemma dpc_pair_add_bv_le_dp_budget (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (C : Finset (Fin 7))
    (bv : Block13) (hbv_L4 : bv ∈ L.filter fun b => b.card = 4)
    (hc_ne_bv : ∀ c ∈ C, ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c → A.1 ≠ bv) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let B4c := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4)
    let dpc_p := fun c => if (B4c c).card = 2 then 1 else 0
    let dpc_b := fun c => if ∃ A ∈ B4c c, Disjoint A.1 bv then 1 else 0
    (∑ c ∈ C, (dpc_p c + dpc_b c)) +
      3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≤ 6 := by
  intro L3 B4c dpc_p dpc_b
  let L4 := L.filter fun b => b.card = 4
  have hmag : 6 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card +
      2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card +
      16 * 6 = 78 + (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ∧
      (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 6 * (6 - 1) := by
    have hm := magic_w0_w1_bound L hsize hlin hcov hb4
    rw [hn4] at hm
    convert hm using 2
  -- Count ordered disjoint pairs in L4.offDiag: card = 30 - c2
  let D := L4.offDiag.filter fun p => Disjoint p.1 p.2
  have hD_card : D.card + (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 30 := by
    have hdisj : Disjoint D (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have hd := (mem_filter.mp h1).2
      have hne := (mem_filter.mp h2).2
      exact absurd (Finset.disjoint_iff_inter_eq_empty.mp hd) (nonempty_iff_ne_empty.mp hne)
    have hun : D ∪ (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) = L4.offDiag := by
      ext p; simp only [D, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hd : Disjoint p.1 p.2
        · exact Or.inl ⟨h, hd⟩
        · exact Or.inr ⟨h, by rw [Finset.not_disjoint_iff] at hd; obtain ⟨x, h1, h2⟩ := hd; exact ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩⟩
    have hoff : L4.offDiag.card = 30 := by rw [offDiag_card, hn4]
    rw [← card_union_of_disjoint hdisj, hun, hoff]
  -- For each c ∈ C:
  --   if dpc_p c = 1, pick the 2 ordered pairs (A1, A2), (A2, A1) in B4c c (both have color c ≠ c(bv))
  --   if dpc_b c = 1, pick (A, bv) and (bv, A) for some A ∈ B4c c with Disjoint A.1 bv
  -- All these pairs are pairwise distinct across c ∈ C and between p and b!
  let P_p : Fin 7 → Finset (Block13 × Block13) := fun c =>
    (B4c c).biUnion fun A => ((B4c c).erase A).image fun B => (A.1, B.1)
  have hPp_sub : ∀ c ∈ C, P_p c ⊆ D := by
    intro c _ p hp
    obtain ⟨A, hA, hp'⟩ := mem_biUnion.mp hp
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hp'
    have hAB : A ≠ B := (mem_erase.mp hB).1.symm
    have hB' := (mem_erase.mp hB).2
    have hAc := (mem_filter.mp hA).2
    have hBc := (mem_filter.mp hB').2
    have hAL4 : A.1 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp A.2).1, hAc.2⟩
    have hBL4 : B.1 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp B.2).1, hBc.2⟩
    have hdisj : Disjoint A.1 B.1 := by
      rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
      exact hc3 A B hAB (nonempty_iff_ne_empty.mpr hne) (hAc.1.trans hBc.1.symm)
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hAL4, hBL4, fun h => hAB (Subtype.ext h)⟩, hdisj⟩
  have hPp_card : ∀ c ∈ C, 2 * dpc_p c ≤ (P_p c).card := by
    intro c _; dsimp only [dpc_p]; split_ifs with h2
    · obtain ⟨A, B, hAB, heq⟩ := card_eq_two.mp h2
      have h1 : (A.1, B.1) ∈ P_p c := mem_biUnion.mpr ⟨A, heq ▸ mem_insert_self _ _,
        mem_image.mpr ⟨B, mem_erase.mpr ⟨hAB.symm, heq ▸ mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩⟩
      have h2' : (B.1, A.1) ∈ P_p c := mem_biUnion.mpr ⟨B, heq ▸ mem_insert_of_mem (mem_singleton_self _),
        mem_image.mpr ⟨A, mem_erase.mpr ⟨hAB, heq ▸ mem_insert_self _ _⟩, rfl⟩⟩
      have hne : (A.1, B.1) ≠ (B.1, A.1) := fun h => hAB (Subtype.ext (Prod.mk.inj h).1)
      have hsub : ({(A.1, B.1), (B.1, A.1)} : Finset _) ⊆ P_p c := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := card_le_card hsub; rw [card_pair hne] at hle; omega
    · omega
  let P_b : Fin 7 → Finset (Block13 × Block13) := fun c =>
    ((B4c c).filter fun A => Disjoint A.1 bv).biUnion fun A => {(A.1, bv), (bv, A.1)}
  have hPb_sub : ∀ c ∈ C, P_b c ⊆ D := by
    intro c hc p hp
    obtain ⟨A, hA, hp'⟩ := mem_biUnion.mp hp
    obtain ⟨hAB4, hdisj⟩ := mem_filter.mp hA
    have hAL4 : A.1 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp hAB4).2.2⟩
    have hne : A.1 ≠ bv := hc_ne_bv c hc A (mem_filter.mp hAB4).2.1
    simp only [mem_insert, mem_singleton] at hp'
    rcases hp' with rfl | rfl
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hAL4, hbv_L4, hne⟩, hdisj⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbv_L4, hAL4, hne.symm⟩, hdisj.symm⟩
  have hPb_card : ∀ c ∈ C, 2 * dpc_b c ≤ (P_b c).card := by
    intro c hc; dsimp only [dpc_b]; split_ifs with hex
    · obtain ⟨A, hA, hdisj⟩ := hex
      have hne : A.1 ≠ bv := hc_ne_bv c hc A (mem_filter.mp hA).2.1
      have hne_p : (A.1, bv) ≠ (bv, A.1) := fun h => hne (Prod.mk.inj h).1
      have hsub : ({(A.1, bv), (bv, A.1)} : Finset _) ⊆ P_b c :=
        subset_biUnion_of_mem (fun X : ↑L3 => {(X.1, bv), (bv, X.1)}) (mem_filter.mpr ⟨hA, hdisj⟩)
      have hle := card_le_card hsub; rw [card_pair hne_p] at hle; omega
    · omega
  -- Pairwise disjointness of (P_p c ∪ P_b c) across c ∈ C, and P_p c disjoint from P_b c:
  have hP_disj_pb : ∀ c ∈ C, Disjoint (P_p c) (P_b c) := by
    intro c hc; rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨A, hA, hp1'⟩ := mem_biUnion.mp hp1
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hp1'
    have hAne : A.1 ≠ bv := hc_ne_bv c hc A (mem_filter.mp hA).2.1
    have hBne : B.1 ≠ bv := hc_ne_bv c hc B (mem_filter.mp (mem_erase.mp hB).2).2.1
    obtain ⟨X, _, hp2'⟩ := mem_biUnion.mp hp2
    simp only [mem_insert, mem_singleton] at hp2'
    rcases hp2' with h | h
    · exact hBne (Prod.mk.inj h).2
    · exact hAne (Prod.mk.inj h).1
  have hC_disj : (C : Set (Fin 7)).PairwiseDisjoint (fun c => P_p c ∪ P_b c) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
    -- Extract the color of the non-bv entry of p!
    have hcol : ∀ c ∈ C, p ∈ P_p c ∪ P_b c →
        ∃ A : ↑L3, c3 A = c ∧ (A.1 = p.1 ∨ A.1 = p.2) ∧ A.1 ≠ bv := by
      intro c hc hp
      rcases mem_union.mp hp with h1 | h2
      · obtain ⟨A, hA, h1'⟩ := mem_biUnion.mp h1
        obtain ⟨B, _, hp_eq⟩ := mem_image.mp h1'
        have hAc := (mem_filter.mp hA).2.1
        exact ⟨A, hAc, Or.inl (congrArg Prod.fst hp_eq), hc_ne_bv c hc A hAc⟩
      · obtain ⟨A, hA, h2'⟩ := mem_biUnion.mp h2
        have hAc := (mem_filter.mp (mem_filter.mp hA).1).2.1
        simp only [mem_insert, mem_singleton] at h2'
        rcases h2' with rfl | rfl
        · exact ⟨A, hAc, Or.inl rfl, hc_ne_bv c hc A hAc⟩
        · exact ⟨A, hAc, Or.inr rfl, hc_ne_bv c hc A hAc⟩
    -- Even better: for p ∈ P_p c, BOTH p.1 and p.2 have color c (and ≠ bv);
    -- for p ∈ P_b c, ONE of p.1, p.2 is bv and the OTHER has color c!
    rcases mem_union.mp hp1 with h1p | h1b <;> rcases mem_union.mp hp2 with h2p | h2b
    · obtain ⟨A1, hA1, h1'⟩ := mem_biUnion.mp h1p
      obtain ⟨_, _, hp_eq1⟩ := mem_image.mp h1'
      obtain ⟨A2, hA2, h2'⟩ := mem_biUnion.mp h2p
      obtain ⟨_, _, hp_eq2⟩ := mem_image.mp h2'
      have hAeq : A1 = A2 := Subtype.ext ((congrArg Prod.fst hp_eq1).trans (congrArg Prod.fst hp_eq2).symm)
      exact hne ((mem_filter.mp hA1).2.1.symm.trans (hAeq ▸ (mem_filter.mp hA2).2.1))
    · obtain ⟨A1, hA1, h1'⟩ := mem_biUnion.mp h1p
      obtain ⟨B1, hB1, hp_eq1⟩ := mem_image.mp h1'
      obtain ⟨X2, _, h2'⟩ := mem_biUnion.mp h2b
      simp only [mem_insert, mem_singleton] at h2'
      rcases h2' with hp_eq2 | hp_eq2
      · exact hc_ne_bv c₁ hc₁ B1 (mem_filter.mp (mem_erase.mp hB1).2).2.1
          ((congrArg Prod.snd hp_eq1).trans (congrArg Prod.snd hp_eq2))
      · exact hc_ne_bv c₁ hc₁ A1 (mem_filter.mp hA1).2.1
          ((congrArg Prod.fst hp_eq1).trans (congrArg Prod.fst hp_eq2))
    · obtain ⟨X1, _, h1'⟩ := mem_biUnion.mp h1b
      obtain ⟨A2, hA2, h2'⟩ := mem_biUnion.mp h2p
      obtain ⟨B2, hB2, hp_eq2⟩ := mem_image.mp h2'
      simp only [mem_insert, mem_singleton] at h1'
      rcases h1' with hp_eq1 | hp_eq1
      · exact hc_ne_bv c₂ hc₂ B2 (mem_filter.mp (mem_erase.mp hB2).2).2.1
          ((congrArg Prod.snd hp_eq2).trans (congrArg Prod.snd hp_eq1))
      · exact hc_ne_bv c₂ hc₂ A2 (mem_filter.mp hA2).2.1
          ((congrArg Prod.fst hp_eq2).trans (congrArg Prod.fst hp_eq1))
    · obtain ⟨A1, hA1, h1'⟩ := mem_biUnion.mp h1b
      obtain ⟨A2, hA2, h2'⟩ := mem_biUnion.mp h2b
      have hA1c := (mem_filter.mp (mem_filter.mp hA1).1).2.1
      have hA2c := (mem_filter.mp (mem_filter.mp hA2).1).2.1
      simp only [mem_insert, mem_singleton] at h1' h2'
      rcases h1' with rfl | rfl <;> rcases h2' with h | h
      · exact hne (hA1c.symm.trans ((Subtype.ext (Prod.mk.inj h).1) ▸ hA2c))
      · exact hc_ne_bv c₁ hc₁ A1 hA1c (Prod.mk.inj h).1
      · exact hc_ne_bv c₁ hc₁ A1 hA1c (Prod.mk.inj h).2
      · exact hne (hA1c.symm.trans ((Subtype.ext (Prod.mk.inj h).2) ▸ hA2c))
  have htot_sub : C.biUnion (fun c => P_p c ∪ P_b c) ⊆ D :=
    biUnion_subset.mpr fun c hc => union_subset (hPp_sub c hc) (hPb_sub c hc)
  have h2sum : 2 * ∑ c ∈ C, (dpc_p c + dpc_b c) ≤ D.card := by
    rw [mul_sum]
    calc ∑ c ∈ C, 2 * (dpc_p c + dpc_b c)
        ≤ ∑ c ∈ C, (P_p c ∪ P_b c).card := sum_le_sum fun c hc => by
          rw [card_union_of_disjoint (hP_disj_pb c hc)]
          have := hPp_card c hc; have := hPb_card c hc; omega
      _ = (C.biUnion fun c => P_p c ∪ P_b c).card := (card_biUnion hC_disj).symm
      _ ≤ D.card := card_le_card htot_sub
  omega

/-- Pure `dpc_p` version (no `bv` needed, for `d4(v) = 0`). -/
private lemma dpc_pair_le_dp_budget (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (C : Finset (Fin 7)) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let B4c := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4)
    let dpc_p := fun c => if (B4c c).card = 2 then 1 else 0
    (∑ c ∈ C, dpc_p c) +
      3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≤ 6 := by
  intro L3 B4c dpc_p
  let L4 := L.filter fun b => b.card = 4
  have hmag : 6 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card +
      2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card +
      16 * 6 = 78 + (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ∧
      (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 6 * (6 - 1) := by
    have hm := magic_w0_w1_bound L hsize hlin hcov hb4
    rw [hn4] at hm
    convert hm using 2
  let D := L4.offDiag.filter fun p => Disjoint p.1 p.2
  have hD_card : D.card + (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 30 := by
    have hdisj : Disjoint D (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact absurd (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp h1).2)
        (nonempty_iff_ne_empty.mp (mem_filter.mp h2).2)
    have hun : D ∪ (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) = L4.offDiag := by
      ext p; simp only [D, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hd : Disjoint p.1 p.2
        · exact Or.inl ⟨h, hd⟩
        · exact Or.inr ⟨h, by rw [Finset.not_disjoint_iff] at hd; obtain ⟨x, h1, h2⟩ := hd; exact ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩⟩
    have hoff : L4.offDiag.card = 30 := by rw [offDiag_card, hn4]
    rw [← card_union_of_disjoint hdisj, hun, hoff]
  let P_p : Fin 7 → Finset (Block13 × Block13) := fun c =>
    (B4c c).biUnion fun A => ((B4c c).erase A).image fun B => (A.1, B.1)
  have hPp_sub : ∀ c ∈ C, P_p c ⊆ D := by
    intro c _ p hp
    obtain ⟨A, hA, hp'⟩ := mem_biUnion.mp hp
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hp'
    have hAB : A ≠ B := (mem_erase.mp hB).1.symm
    have hAc := (mem_filter.mp hA).2
    have hBc := (mem_filter.mp (mem_erase.mp hB).2).2
    have hdisj : Disjoint A.1 B.1 := by
      rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
      exact hc3 A B hAB (nonempty_iff_ne_empty.mpr hne) (hAc.1.trans hBc.1.symm)
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp A.2).1, hAc.2⟩,
      mem_filter.mpr ⟨(mem_filter.mp B.2).1, hBc.2⟩, fun h => hAB (Subtype.ext h)⟩, hdisj⟩
  have hPp_card : ∀ c ∈ C, 2 * dpc_p c ≤ (P_p c).card := by
    intro c _; dsimp only [dpc_p]; split_ifs with h2
    · obtain ⟨A, B, hAB, heq⟩ := card_eq_two.mp h2
      have h1 : (A.1, B.1) ∈ P_p c := mem_biUnion.mpr ⟨A, heq ▸ mem_insert_self _ _,
        mem_image.mpr ⟨B, mem_erase.mpr ⟨hAB.symm, heq ▸ mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩⟩
      have h2' : (B.1, A.1) ∈ P_p c := mem_biUnion.mpr ⟨B, heq ▸ mem_insert_of_mem (mem_singleton_self _),
        mem_image.mpr ⟨A, mem_erase.mpr ⟨hAB, heq ▸ mem_insert_self _ _⟩, rfl⟩⟩
      have hne : (A.1, B.1) ≠ (B.1, A.1) := fun h => hAB (Subtype.ext (Prod.mk.inj h).1)
      have hsub : ({(A.1, B.1), (B.1, A.1)} : Finset _) ⊆ P_p c := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hle := card_le_card hsub; rw [card_pair hne] at hle; omega
    · omega
  have hC_disj : (C : Set (Fin 7)).PairwiseDisjoint P_p := by
    intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨A1, hA1, h1'⟩ := mem_biUnion.mp hp1; obtain ⟨_, _, hp_eq1⟩ := mem_image.mp h1'
    obtain ⟨A2, hA2, h2'⟩ := mem_biUnion.mp hp2; obtain ⟨_, _, hp_eq2⟩ := mem_image.mp h2'
    have hAeq : A1 = A2 := Subtype.ext ((congrArg Prod.fst hp_eq1).trans (congrArg Prod.fst hp_eq2).symm)
    exact hne ((mem_filter.mp hA1).2.1.symm.trans (hAeq ▸ (mem_filter.mp hA2).2.1))
  have h2sum : 2 * ∑ c ∈ C, dpc_p c ≤ D.card := by
    rw [mul_sum]
    calc ∑ c ∈ C, 2 * dpc_p c
        ≤ ∑ c ∈ C, (P_p c).card := sum_le_sum hPp_card
      _ = (C.biUnion P_p).card := (card_biUnion hC_disj).symm
      _ ≤ D.card := card_le_card (biUnion_subset.mpr hPp_sub)
  omega

/- ## Part 3: Direct, Zero-`decide` `E_bad` 7-Coloring (`exists_ebad_coloring`) -/

/-- Greedy edge-coloring step: given a valid 7-matching `N` on `S ⊆ L2` and an edge `e = {u, w} ∈ L2 \ S`
whose list of available colors (disjoint from `U c` and from edges of `N c`) is nonempty,
we can insert `e` into `N`. -/
private lemma greedy_insert_edge (L : Finset Block13)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N : Fin 7 → Finset Block13)
    (hsub : ∀ c, N c ⊆ L.filter fun e => e.card = 2)
    (hmatch : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hdisjB : ∀ A, ∀ e ∈ N (c3 A), Disjoint A.1 e)
    (hpdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))
    (e : Block13) (heL2 : e ∈ L.filter fun f => f.card = 2) (henot : e ∉ Finset.univ.biUnion N)
    (c : Fin 7) (hcB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c → Disjoint A.1 e)
    (hcN : ∀ f ∈ N c, Disjoint f e) :
    let N' : Fin 7 → Finset Block13 := fun c' => if c' = c then insert e (N c) else N c'
    (∀ c', N' c' ⊆ L.filter fun f => f.card = 2) ∧
    (∀ c', ∀ e₁ ∈ N' c', ∀ e₂ ∈ N' c', e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A, ∀ f ∈ N' (c3 A), Disjoint A.1 f) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
    Finset.univ.biUnion N' = insert e (Finset.univ.biUnion N) := by
  intro N'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c'; dsimp only [N']; split_ifs
    · exact insert_subset_iff.mpr ⟨heL2, hsub c⟩
    · exact hsub c'
  · intro c' e₁ he₁ e₂ he₂ hne; dsimp only [N'] at he₁ he₂; split_ifs at he₁ he₂
    · rcases mem_insert.mp he₁ with rfl | h1 <;> rcases mem_insert.mp he₂ with rfl | h2
      · exact absurd rfl hne
      · exact (hcN e₂ h2).symm
      · exact hcN e₁ h1
      · exact hmatch c e₁ h1 e₂ h2 hne
    · exact hmatch c' e₁ he₁ e₂ he₂ hne
  · intro A f hf; dsimp only [N'] at hf; split_ifs at hf with hAc
    · rcases mem_insert.mp hf with rfl | hfN
      · exact hcB A hAc
      · exact hdisjB A f (hAc ▸ hfN)
    · exact hdisjB A f hf
  · intro c₁ c₂ hne; dsimp only [N']
    by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c <;> simp only [h1, h2, ↓reduceIte]
    · exact absurd (h1.trans h2.symm) hne
    · rw [Finset.disjoint_insert_left]
      exact ⟨fun hm => henot (mem_biUnion.mpr ⟨c₂, mem_univ c₂, hm⟩), hpdisj c c₂ (h1 ▸ hne)⟩
    · rw [Finset.disjoint_insert_right]
      exact ⟨fun hm => henot (mem_biUnion.mpr ⟨c₁, mem_univ c₁, hm⟩), hpdisj c₁ c (h2 ▸ hne)⟩
    · exact hpdisj c₁ c₂ hne
  · ext f; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
    constructor
    · rintro ⟨c', hf⟩; split_ifs at hf with hc'
      · rcases mem_insert.mp hf with rfl | h
        · exact Or.inl rfl
        · exact Or.inr ⟨c, h⟩
      · exact Or.inr ⟨c', hf⟩
    · rintro (rfl | ⟨c', hf⟩)
      · exact ⟨c, by simp⟩
      · refine ⟨c', ?_⟩; split_ifs with hc'
        · exact mem_insert_of_mem (hc' ▸ hf)
        · exact hf

/-- Counting forbidden colors for an edge `e = {u, w}` given an existing partial matching `N` on `S`:
at most `d4(u) + d3(u) + d4(w) + d3(w) + #{f ∈ S : (f ∩ e).Nonempty}` colors are unavailable! -/
private lemma exists_avail_color_of_count (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N : Fin 7 → Finset Block13)
    (hpdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))
    (u w : Fin 13)
    (hcnt : (L.filter fun b => b.card = 4 ∧ u ∈ b).card + (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
            (L.filter fun b => b.card = 4 ∧ w ∈ b).card + (L.filter fun b => b.card = 3 ∧ w ∈ b).card +
            ((Finset.univ.biUnion N).filter fun f => u ∈ f ∨ w ∈ f).card < 7) :
    ∃ c : Fin 7,
      (∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c → Disjoint A.1 {u, w}) ∧
      (∀ f ∈ N c, Disjoint f {u, w}) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Bu := L3.attach.filter fun A => u ∈ A.1
  let Bw := L3.attach.filter fun A => w ∈ A.1
  let Fc := (Finset.univ.biUnion N).filter fun f => u ∈ f ∨ w ∈ f
  let badB := (Bu ∪ Bw).image c3
  let badN := Finset.univ.filter fun c : Fin 7 => ∃ f ∈ N c, u ∈ f ∨ w ∈ f
  have hBu : Bu.card = (L.filter fun b => b.card = 4 ∧ u ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ u ∈ b).card := by
    have h1 : Bu.card = (L3.filter fun b => u ∈ b).card := by
      refine Finset.card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
    rw [h1]
    have hsp : (L3.filter fun b => u ∈ b) = (L.filter fun b => b.card = 4 ∧ u ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ u ∈ b) := by
      ext b; simp only [L3, mem_filter, mem_union]
      constructor
      · rintro ⟨⟨hbL, hb3⟩, hub⟩; have := hb4 b hbL
        by_cases h4 : b.card = 4
        · exact Or.inl ⟨hbL, h4, hub⟩
        · exact Or.inr ⟨hbL, by omega, hub⟩
      · rintro (⟨hbL, h4, hub⟩ | ⟨hbL, h3, hub⟩) <;> exact ⟨⟨hbL, by omega⟩, hub⟩
    have hd : Disjoint (L.filter fun b => b.card = 4 ∧ u ∈ b) (L.filter fun b => b.card = 3 ∧ u ∈ b) := by
      rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
    rw [hsp, card_union_of_disjoint hd]
  have hBw : Bw.card = (L.filter fun b => b.card = 4 ∧ w ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ w ∈ b).card := by
    have h1 : Bw.card = (L3.filter fun b => w ∈ b).card := by
      refine Finset.card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
    rw [h1]
    have hsp : (L3.filter fun b => w ∈ b) = (L.filter fun b => b.card = 4 ∧ w ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ w ∈ b) := by
      ext b; simp only [L3, mem_filter, mem_union]
      constructor
      · rintro ⟨⟨hbL, hb3⟩, hwb⟩; have := hb4 b hbL
        by_cases h4 : b.card = 4
        · exact Or.inl ⟨hbL, h4, hwb⟩
        · exact Or.inr ⟨hbL, by omega, hwb⟩
      · rintro (⟨hbL, h4, hwb⟩ | ⟨hbL, h3, hwb⟩) <;> exact ⟨⟨hbL, by omega⟩, hwb⟩
    have hd : Disjoint (L.filter fun b => b.card = 4 ∧ w ∈ b) (L.filter fun b => b.card = 3 ∧ w ∈ b) := by
      rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
    rw [hsp, card_union_of_disjoint hd]
  have hbadB_le : badB.card ≤ Bu.card + Bw.card :=
    (card_image_le).trans (card_union_le Bu Bw)
  have hbadN_le : badN.card ≤ Fc.card := by
    have hex : ∀ c ∈ badN, ∃ f ∈ Fc, f ∈ N c := by
      intro c hc; obtain ⟨f, hfN, hfuw⟩ := (mem_filter.mp hc).2
      exact ⟨f, mem_filter.mpr ⟨mem_biUnion.mpr ⟨c, mem_univ c, hfN⟩, hfuw⟩, hfN⟩
    choose ff hffFc hffN using hex
    exact Finset.card_le_card_of_injOn (fun c => if h : c ∈ badN then ff c h else ∅)
      (fun c hc => by
        have hc' : c ∈ badN := Finset.mem_coe.mp hc
        simp only [Finset.mem_coe, dif_pos hc']; exact hffFc c hc')
      (fun c₁ hc₁ c₂ hc₂ heq => by
        have hc₁' : c₁ ∈ badN := Finset.mem_coe.mp hc₁
        have hc₂' : c₂ ∈ badN := Finset.mem_coe.mp hc₂
        simp only [dif_pos hc₁', dif_pos hc₂'] at heq
        by_contra hne
        exact Finset.disjoint_left.mp (hpdisj c₁ c₂ hne) (hffN c₁ hc₁') (heq ▸ hffN c₂ hc₂'))
  have hbad_lt : (badB ∪ badN).card < 7 := by
    have h1 := card_union_le badB badN
    have hFc_eq : Fc.card = ((Finset.univ.biUnion N).filter fun f => u ∈ f ∨ w ∈ f).card := rfl
    omega
  have hne : (Finset.univ \ (badB ∪ badN)).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨c, hc⟩ := hne
  have hnot := (mem_sdiff.mp hc).2
  refine ⟨c, ?_, ?_⟩
  · intro A hAc
    rw [Finset.disjoint_right]; intro x hx hxA
    apply hnot; apply mem_union_left
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_image.mpr ⟨A, mem_union_left _ (mem_filter.mpr ⟨mem_attach _ A, hxA⟩), hAc⟩
    · exact mem_image.mpr ⟨A, mem_union_right _ (mem_filter.mpr ⟨mem_attach _ A, hxA⟩), hAc⟩
  · intro f hfN
    rw [Finset.disjoint_right]; intro x hx hxf
    apply hnot; apply mem_union_right
    simp only [mem_insert, mem_singleton] at hx
    exact mem_filter.mpr ⟨mem_univ c, f, hfN, by rcases hx with rfl | rfl; exact Or.inl hxf; exact Or.inr hxf⟩

/-- Helper: greedily extend a valid 7-matching `N` over a subset `S ⊆ E` whenever every `e ∈ S`
has strictly fewer than `7` forbidden colors (blocks + already-colored adjacent edges in `E0 ∪ S`). -/
private lemma greedy_extend_set (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N0 : Fin 7 → Finset Block13)
    (hsub0 : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hmatch0 : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hdisjB0 : ∀ A, ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hpdisj0 : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (S : Finset Block13) (hS_sub : S ⊆ L.filter fun e => e.card = 2)
    (hS_disj : Disjoint S (Finset.univ.biUnion N0))
    (hdeg_ok : ∀ e ∈ S, ∀ u w : Fin 13, e = {u, w} → u ≠ w →
      (L.filter fun b => b.card = 4 ∧ u ∈ b).card + (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
      (L.filter fun b => b.card = 4 ∧ w ∈ b).card + (L.filter fun b => b.card = 3 ∧ w ∈ b).card +
      (((Finset.univ.biUnion N0 ∪ S).erase e).filter fun f => u ∈ f ∨ w ∈ f).card < 7) :
    ∃ N : Fin 7 → Finset Block13,
      (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
      Finset.univ.biUnion N = Finset.univ.biUnion N0 ∪ S ∧
      (∀ c, N0 c ⊆ N c) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨N0, hsub0, hmatch0, hdisjB0, hpdisj0, by simp, fun _ => Subset.rfl⟩
  | @insert e S' heS' ih =>
    have hS'_sub : S' ⊆ L.filter fun f => f.card = 2 := (subset_insert e S').trans hS_sub
    have hS'_disj : Disjoint S' (Finset.univ.biUnion N0) := hS_disj.mono_left (subset_insert e S')
    obtain ⟨N1, h1, h2, h3, h4, hU1, hExt1⟩ := ih hS'_sub hS'_disj (fun f hf u w hfw huw => by
      have hle : (((Finset.univ.biUnion N0 ∪ S').erase f).filter fun g => u ∈ g ∨ w ∈ g).card ≤
          (((Finset.univ.biUnion N0 ∪ insert e S').erase f).filter fun g => u ∈ g ∨ w ∈ g).card :=
        card_le_card (filter_subset_filter _ (erase_subset_erase f (union_subset_union_right (subset_insert e S'))))
      have := hdeg_ok f (mem_insert_of_mem hf) u w hfw huw
      omega)
    have heL2 : e ∈ L.filter fun f => f.card = 2 := hS_sub (mem_insert_self e S')
    have he_not_N1 : e ∉ Finset.univ.biUnion N1 := by
      rw [hU1, mem_union]; push Not
      exact ⟨Finset.disjoint_left.mp hS_disj (mem_insert_self e S'), heS'⟩
    obtain ⟨u, w, huw, heuw⟩ := card_eq_two.mp (mem_filter.mp heL2).2
    have hsub_N1 : (Finset.univ.biUnion N1).filter (fun f => u ∈ f ∨ w ∈ f) ⊆
        ((Finset.univ.biUnion N0 ∪ insert e S').erase e).filter (fun f => u ∈ f ∨ w ∈ f) := by
      intro f hf
      obtain ⟨hfU, hfuw⟩ := mem_filter.mp hf
      have hfne : f ≠ e := fun h => he_not_N1 (h ▸ hfU)
      rw [hU1] at hfU
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hfne, union_subset_union_right (subset_insert e S') hfU⟩, hfuw⟩
    have hcnt : (L.filter fun b => b.card = 4 ∧ u ∈ b).card + (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
        (L.filter fun b => b.card = 4 ∧ w ∈ b).card + (L.filter fun b => b.card = 3 ∧ w ∈ b).card +
        ((Finset.univ.biUnion N1).filter fun f => u ∈ f ∨ w ∈ f).card < 7 := by
      have := card_le_card hsub_N1
      have := hdeg_ok e (mem_insert_self e S') u w heuw huw
      omega
    obtain ⟨c, hcB, hcN⟩ := exists_avail_color_of_count L hb4 c3 N1 h4 u w hcnt
    have hres := greedy_insert_edge L c3 N1 h1 h2 h3 h4 e heL2 he_not_N1 c
      (fun A hAc => heuw ▸ hcB A hAc) (fun f hf => heuw ▸ hcN f hf)
    refine ⟨_, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, ?_, fun c' => ?_⟩
    · rw [hres.2.2.2.2, hU1]; ext f; simp
    · split_ifs with hc'
      · rw [hc']; exact (hExt1 c).trans (subset_insert _ _)
      · exact hExt1 c'

private lemma biUnion_empty_fin7 :
    Finset.univ.biUnion (fun _ : Fin 7 => (∅ : Finset Block13)) = ∅ := by
  ext x; simp

private lemma fin5_k5_idx (a b : Fin 5) (hab : a ≠ b) :
    3 * (a + b) ≠ a ∧ 3 * (a + b) ≠ b ∧ a + b = 2 * (3 * (a + b)) := by
  revert a b hab; decide

private lemma ebad_col_le4 (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (R : Finset (Fin 13))
    (hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hR_le4 : R.card ≤ 4) :
    let E_bad := (L.filter fun e => e.card = 2).filter fun e =>
      e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
        (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0)
    ∃ N_base : Fin 7 → Finset Block13,
      (∀ c, N_base c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A, ∀ e ∈ N_base (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      Finset.univ.biUnion N_base = E_bad := by
  intro E_bad
  let L2 := L.filter fun e => e.card = 2
  have hE_sub : E_bad ⊆ L2 := filter_subset _ _
  -- Helper: adjacent edges in any subset F of edges inside R
  have hadj_le_R : ∀ (F : Finset Block13), (∀ f ∈ F, f.card = 2 ∧ f ⊆ R) →
      ∀ (e : Block13) (u w : Fin 13), e = {u, w} → u ∈ R → w ∈ R → u ≠ w →
      ((F.erase e).filter fun f => u ∈ f ∨ w ∈ f).card ≤ 2 * (R.card - 2) := by
    intro F hFR e u w heuw huR hwR huw
    let Fu := (F.erase e).filter fun f => u ∈ f
    let Fw := (F.erase e).filter fun f => w ∈ f
    have hun : ((F.erase e).filter fun f => u ∈ f ∨ w ∈ f) ⊆ Fu ∪ Fw := by
      intro f hf; obtain ⟨hfe, h | h⟩ := mem_filter.mp hf
      · exact mem_union_left _ (mem_filter.mpr ⟨hfe, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hfe, h⟩)
    have hFu_le : Fu.card ≤ R.card - 2 := by
      have hsub_u : Fu ⊆ ((R.erase u).erase w).image fun z => ({u, z} : Block13) := by
        intro f hf
        obtain ⟨hfe, huf⟩ := mem_filter.mp hf
        obtain ⟨hfne, hfF⟩ := mem_erase.mp hfe
        obtain ⟨hf2, hfR⟩ := hFR f hfF
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hf2
        simp only [mem_insert, mem_singleton] at huf
        rcases huf with rfl | rfl
        · have hbw : b ≠ w := fun h => hfne (by rw [heuw, h])
          exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hbw, mem_erase.mpr ⟨hab.symm, hfR (by simp)⟩⟩, rfl⟩
        · have haw : a ≠ w := fun h => hfne (by rw [heuw, h, pair_comm])
          exact mem_image.mpr ⟨a, mem_erase.mpr ⟨haw, mem_erase.mpr ⟨hab, hfR (by simp)⟩⟩, pair_comm _ _⟩
      have h1 := (card_le_card hsub_u).trans card_image_le
      rw [card_erase_of_mem (mem_erase.mpr ⟨huw.symm, hwR⟩), card_erase_of_mem huR] at h1
      exact h1
    have hFw_le : Fw.card ≤ R.card - 2 := by
      have hsub_w : Fw ⊆ ((R.erase w).erase u).image fun z => ({w, z} : Block13) := by
        intro f hf
        obtain ⟨hfe, hwf⟩ := mem_filter.mp hf
        obtain ⟨hfne, hfF⟩ := mem_erase.mp hfe
        obtain ⟨hf2, hfR⟩ := hFR f hfF
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hf2
        simp only [mem_insert, mem_singleton] at hwf
        rcases hwf with rfl | rfl
        · have hbu : b ≠ u := fun h => hfne (by rw [heuw, h, pair_comm])
          exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hbu, mem_erase.mpr ⟨hab.symm, hfR (by simp)⟩⟩, rfl⟩
        · have hau : a ≠ u := fun h => hfne (by rw [heuw, h])
          exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hau, mem_erase.mpr ⟨hab, hfR (by simp)⟩⟩, pair_comm _ _⟩
      have h1 := (card_le_card hsub_w).trans card_image_le
      rw [card_erase_of_mem (mem_erase.mpr ⟨huw, huR⟩), card_erase_of_mem hwR] at h1
      exact h1
    exact (card_le_card hun).trans ((card_union_le Fu Fw).trans (by omega))
  by_cases hR3 : R.card ≤ 3
  · -- Case |R| ≤ 3: greedy on all of E_bad! (d4+d3 ≤ 3, adj ≤ 2*(3-2) = 2 -> 3 + 2 < 7!)
    obtain ⟨N, h1, h2, h3, h4, hU, _⟩ := greedy_extend_set L hb4 c3 (fun _ => ∅)
      (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
      E_bad hE_sub (by rw [biUnion_empty_fin7]; exact disjoint_empty_right _) (fun e he u w heuw huw => by
        obtain ⟨he2, heR, hd3le1, hd30⟩ := mem_filter.mp he
        have huR : u ∈ R := heR (heuw ▸ mem_insert_self u {w})
        have hwR : w ∈ R := heR (heuw ▸ mem_insert_of_mem (mem_singleton_self w))
        have hd4u := hR_W1 u huR
        have hd4w := hR_W1 w hwR
        have hd3u := hd3le1 u (heuw ▸ mem_insert_self u {w})
        have hd3w := hd3le1 w (heuw ▸ mem_insert_of_mem (mem_singleton_self w))
        have h0sum : (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
            (L.filter fun b => b.card = 3 ∧ w ∈ b).card ≤ 1 := by
          obtain ⟨x, hxe, hx0⟩ := hd30
          rw [heuw] at hxe; simp only [mem_insert, mem_singleton] at hxe
          rcases hxe with rfl | rfl <;> omega
        have hadj := hadj_le_R E_bad (fun f hf => ⟨(mem_filter.mp (mem_filter.mp hf).1).2, (mem_filter.mp hf).2.1⟩)
          e u w heuw huR hwR huw
        rw [biUnion_empty_fin7, empty_union]
        omega)
    exact ⟨N, h1, h2, h3, h4, by rw [biUnion_empty_fin7, empty_union] at hU; exact hU⟩
  by_cases hR4 : R.card = 4
  · -- Case |R| = 4: 2-phase greedy!
    -- Phase 1: E1 = edges in E_bad with a d3=1 endpoint (bipartite subgraph of K_4 -> every edge has ≤ 2 adj edges in E1 -> 3+2 < 7!)
    -- Phase 2: E0 = remaining edges in E_bad (both endpoints have d3=0 -> d4+d3 = 2, adj in E_bad ≤ 2*(4-2) = 4 -> 2+4 < 7!)
    let E1 := E_bad.filter fun e => ∃ x ∈ e, (L.filter fun b => b.card = 3 ∧ x ∈ b).card = 1
    let E0 := E_bad \ E1
    have hE1_sub : E1 ⊆ L2 := (filter_subset _ _).trans hE_sub
    obtain ⟨N1, h1, h2, h3, h4, hU1, _⟩ := greedy_extend_set L hb4 c3 (fun _ => ∅)
      (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
      E1 hE1_sub (by rw [biUnion_empty_fin7]; exact disjoint_empty_right _) (fun e he u w heuw huw => by
        obtain ⟨heE, hex1⟩ := mem_filter.mp he
        obtain ⟨he2, heR, hd3le1, hd30⟩ := mem_filter.mp heE
        have huR : u ∈ R := heR (heuw ▸ mem_insert_self u {w})
        have hwR : w ∈ R := heR (heuw ▸ mem_insert_of_mem (mem_singleton_self w))
        have hd4u := hR_W1 u huR
        have hd4w := hR_W1 w hwR
        have hd3u := hd3le1 u (heuw ▸ mem_insert_self u {w})
        have hd3w := hd3le1 w (heuw ▸ mem_insert_of_mem (mem_singleton_self w))
        have h0sum : (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
            (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 1 := by
          obtain ⟨x0, hx0e, hx0⟩ := hd30
          obtain ⟨x1, hx1e, hx1⟩ := hex1
          rw [heuw] at hx0e hx1e; simp only [mem_insert, mem_singleton] at hx0e hx1e
          rcases hx0e with rfl | rfl <;> rcases hx1e with rfl | rfl <;> omega
        -- Every f ∈ E1.erase e hitting {u, w} has its other vertex z in R \ {u, w};
        -- if z has d3=0 then {z, v_1} is valid (not {z, v_0}); if z has d3=1 then {z, v_0} is valid (not {z, v_1})!
        -- So EACH of the 2 vertices z ∈ R \ {u, w} gives AT MOST ONE edge in E1.erase e hitting {u, w}!
        have hsub_z : ((E1.erase e).filter fun f => u ∈ f ∨ w ∈ f).card ≤ ((R.erase u).erase w).card := by
          -- Map each f ∈ adj to its unique vertex z ∈ (R.erase u).erase w!
          have hexz : ∀ f ∈ (E1.erase e).filter fun f => u ∈ f ∨ w ∈ f,
              ∃ z ∈ (R.erase u).erase w, z ∈ f := by
            intro f hf
            obtain ⟨hfe, hfuw⟩ := mem_filter.mp hf
            obtain ⟨hfne, hfE1⟩ := mem_erase.mp hfe
            have hfE := (mem_filter.mp hfE1).1
            obtain ⟨hfL2, hfR, _, _⟩ := mem_filter.mp hfE
            obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp hfL2).2
            rcases hfuw with huf | hwf
            · simp only [mem_insert, mem_singleton] at huf
              rcases huf with rfl | rfl
              · exact ⟨b, mem_erase.mpr ⟨fun h => hfne (by rw [heuw, h]), mem_erase.mpr ⟨hab.symm, hfR (by simp)⟩⟩, by simp⟩
              · exact ⟨a, mem_erase.mpr ⟨fun h => hfne (by rw [heuw, h, pair_comm]), mem_erase.mpr ⟨hab, hfR (by simp)⟩⟩, by simp⟩
            · simp only [mem_insert, mem_singleton] at hwf
              rcases hwf with rfl | rfl
              · exact ⟨b, mem_erase.mpr ⟨hab.symm, mem_erase.mpr ⟨fun h => hfne (by rw [heuw, h, pair_comm]), hfR (by simp)⟩⟩, by simp⟩
              · exact ⟨a, mem_erase.mpr ⟨hab, mem_erase.mpr ⟨fun h => hfne (by rw [heuw, h]), hfR (by simp)⟩⟩, by simp⟩
          choose gz hgzR hgzf using hexz
          refine Finset.card_le_card_of_injOn (fun f => if h : f ∈ (E1.erase e).filter fun f => u ∈ f ∨ w ∈ f then gz f h else u)
            (fun f hf => by
              have hf' : f ∈ (E1.erase e).filter fun f => u ∈ f ∨ w ∈ f := Finset.mem_coe.mp hf
              simp only [Finset.mem_coe, dif_pos hf']; exact hgzR f hf')
            (fun f1 hf1 f2 hf2 heq => ?_)
          have hf1' : f1 ∈ (E1.erase e).filter fun f => u ∈ f ∨ w ∈ f := Finset.mem_coe.mp hf1
          have hf2' : f2 ∈ (E1.erase e).filter fun f => u ∈ f ∨ w ∈ f := Finset.mem_coe.mp hf2
          simp only [dif_pos hf1', dif_pos hf2'] at heq
          set z := gz f1 hf1'
          have hz_ne_u : z ≠ u := (mem_erase.mp (mem_erase.mp (hgzR f1 hf1')).2).1
          have hz_ne_w : z ≠ w := (mem_erase.mp (hgzR f1 hf1')).1
          have hzf1 : z ∈ f1 := hgzf f1 hf1'
          have hzf2 : z ∈ f2 := heq ▸ hgzf f2 hf2'
          -- Each f_i ∈ E1 has 1 vertex of d3=0 and 1 vertex of d3=1, AND contains z and one of {u, w}!
          -- Since d3(u) + d3(w) = 1, only ONE of u, w has d3 ≠ d3(z), so both f1 and f2 equal {z, that vertex}!
          have hpair : ∀ f, f ∈ (E1.erase e).filter (fun g => u ∈ g ∨ w ∈ g) → z ∈ f →
              (f = {z, u} ∧ (L.filter fun b => b.card = 3 ∧ z ∈ b).card + (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 1) ∨
              (f = {z, w} ∧ (L.filter fun b => b.card = 3 ∧ z ∈ b).card + (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 1) := by
            intro f hf hzf
            obtain ⟨hfe, hfuw⟩ := mem_filter.mp hf
            obtain ⟨hfE, hf1x⟩ := mem_filter.mp (mem_erase.mp hfe).2
            obtain ⟨hfL2, _, hf_le1, hf_0⟩ := mem_filter.mp hfE
            obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp hfL2).2
            have hsum_ab : (L.filter fun c => c.card = 3 ∧ a ∈ c).card + (L.filter fun c => c.card = 3 ∧ b ∈ c).card = 1 := by
              have h1 := hf_le1 a (by simp); have h2 := hf_le1 b (by simp)
              obtain ⟨x0, hx0, h0⟩ := hf_0; obtain ⟨x1, hx1, h1'⟩ := hf1x
              simp only [mem_insert, mem_singleton] at hx0 hx1
              rcases hx0 with rfl | rfl <;> rcases hx1 with rfl | rfl <;> omega
            simp only [mem_insert, mem_singleton] at hzf
            rcases hfuw with huf | hwf
            · simp only [mem_insert, mem_singleton] at huf
              rcases hzf with hza | hzb <;> rcases huf with hua | hub
              · exact absurd (hza.trans hua.symm) hz_ne_u
              · rw [← hza, ← hub] at hsum_ab; exact Or.inl ⟨by rw [← hza, ← hub], hsum_ab⟩
              · rw [← hzb, ← hua] at hsum_ab; exact Or.inl ⟨by rw [← hzb, ← hua, pair_comm], by omega⟩
              · exact absurd (hzb.trans hub.symm) hz_ne_u
            · simp only [mem_insert, mem_singleton] at hwf
              rcases hzf with hza | hzb <;> rcases hwf with hwa | hwb
              · exact absurd (hza.trans hwa.symm) hz_ne_w
              · rw [← hza, ← hwb] at hsum_ab; exact Or.inr ⟨by rw [← hza, ← hwb], hsum_ab⟩
              · rw [← hzb, ← hwa] at hsum_ab; exact Or.inr ⟨by rw [← hzb, ← hwa, pair_comm], by omega⟩
              · exact absurd (hzb.trans hwb.symm) hz_ne_w
          rcases hpair f1 hf1' hzf1 with ⟨hf1_eq, h1s⟩ | ⟨hf1_eq, h1s⟩ <;>
          rcases hpair f2 hf2' hzf2 with ⟨hf2_eq, h2s⟩ | ⟨hf2_eq, h2s⟩
          · exact hf1_eq.trans hf2_eq.symm
          · omega
          · omega
          · exact hf1_eq.trans hf2_eq.symm
        have hR2 : ((R.erase u).erase w).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨huw.symm, hwR⟩), card_erase_of_mem huR, hR4]
        rw [biUnion_empty_fin7, empty_union]
        exact lt_of_le_of_lt (Nat.add_le_add_left ((by convert hsub_z : _ ≤ ((R.erase u).erase w).card)) _) (by omega))
    have hU1' : Finset.univ.biUnion N1 = E1 := by rw [biUnion_empty_fin7, empty_union] at hU1; exact hU1
    -- Phase 2: greedy on E0!
    obtain ⟨N2, g1, g2, g3, g4, hU2, _⟩ := greedy_extend_set L hb4 c3 N1 h1 h2 h3 h4
      E0 (sdiff_subset.trans hE_sub) (by rw [hU1']; exact disjoint_sdiff_self_left)
      (fun e he u w heuw huw => by
        obtain ⟨heE, henot1⟩ := mem_sdiff.mp he
        obtain ⟨he2, heR, hd3le1, _⟩ := mem_filter.mp heE
        have huR : u ∈ R := heR (heuw ▸ mem_insert_self u {w})
        have hwR : w ∈ R := heR (heuw ▸ mem_insert_of_mem (mem_singleton_self w))
        have hd4u := hR_W1 u huR
        have hd4w := hR_W1 w hwR
        have hd3u0 : (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0 := by
          have := hd3le1 u (heuw ▸ mem_insert_self u {w})
          by_contra h; exact henot1 (mem_filter.mpr ⟨heE, u, heuw ▸ mem_insert_self u {w}, by omega⟩)
        have hd3w0 : (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 0 := by
          have := hd3le1 w (heuw ▸ mem_insert_of_mem (mem_singleton_self w))
          by_contra h; exact henot1 (mem_filter.mpr ⟨heE, w, heuw ▸ mem_insert_of_mem (mem_singleton_self w), by omega⟩)
        have hun : Finset.univ.biUnion N1 ∪ E0 = E_bad := by
          rw [hU1']; exact union_sdiff_of_subset (filter_subset _ _)
        rw [hun]
        have hadj := hadj_le_R E_bad (fun f hf => ⟨(mem_filter.mp (mem_filter.mp hf).1).2, (mem_filter.mp hf).2.1⟩)
          e u w heuw huR hwR huw
        omega)
    exact ⟨N2, g1, g2, g3, g4, by rw [hU2, hU1']; exact union_sdiff_of_subset (filter_subset _ _)⟩
  · exfalso; omega

private lemma ebad_col_r5_r0_le1 (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (R : Finset (Fin 13))
    (hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hR5 : R.card = 5)
    (hall_inter : ∀ a ∈ L.filter fun b => b.card = 4, ∀ b ∈ L.filter fun b => b.card = 4, a ≠ b → (a ∩ b).Nonempty)
    (hw1_le1 : ∀ b ∈ L.filter fun b => b.card = 4,
      (b.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1).card ≤ 1)
    (hR0_le1 : (R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card ≤ 1) :
    let E_bad := (L.filter fun e => e.card = 2).filter fun e =>
      e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
        (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0)
    ∃ N_base : Fin 7 → Finset Block13,
      (∀ c, N_base c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A, ∀ e ∈ N_base (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      Finset.univ.biUnion N_base = E_bad := by
  intro E_bad
  let L2 := L.filter fun e => e.card = 2
  have hE_sub : E_bad ⊆ L2 := filter_subset _ _
  let L3 := L.filter fun b => 3 ≤ b.card
  -- For each v ∈ R, pick its unique 4-block b4 v ∈ L3 and its color col4 v : Fin 7
  have hb4_ex : ∀ v ∈ R, ∃ b ∈ L, b.card = 4 ∧ v ∈ b := fun v hv => by
    have hpos : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by rw [hR_W1 v hv]; omega
    obtain ⟨b, hb⟩ := card_pos.mp hpos
    exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2.1, (mem_filter.mp hb).2.2⟩
  choose b4 hb4L hb4c4 hb4mem using hb4_ex
  have hb4_uniq : ∀ v (hv : v ∈ R), ∀ b ∈ L, b.card = 4 → v ∈ b → b = b4 v hv := by
    intro v hv b hbL hbc hvb
    have hcard1 := hR_W1 v hv
    have hm1 : b ∈ L.filter fun a => a.card = 4 ∧ v ∈ a := mem_filter.mpr ⟨hbL, hbc, hvb⟩
    have hm2 : b4 v hv ∈ L.filter fun a => a.card = 4 ∧ v ∈ a := mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv, hb4mem v hv⟩
    exact (card_le_one.mp (by omega : (L.filter fun a => a.card = 4 ∧ v ∈ a).card ≤ 1)) _ hm1 _ hm2
  let col4 : ∀ v ∈ R, Fin 7 := fun v hv =>
    c3 ⟨b4 v hv, mem_filter.mpr ⟨hb4L v hv, by have := hb4c4 v hv; omega⟩⟩
  have hb4_inj : ∀ v (hv : v ∈ R) w (hw : w ∈ R), b4 v hv = b4 w hw → v = w := by
    intro v hv w hw heq
    by_contra hne
    have hsub : ({v, w} : Finset (Fin 13)) ⊆
        (b4 v hv).filter fun x => (L.filter fun a => a.card = 4 ∧ x ∈ a).card = 1 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with hxv | hxw
      · rw [hxv]; exact mem_filter.mpr ⟨hb4mem v hv, hR_W1 v hv⟩
      · rw [hxw]; exact mem_filter.mpr ⟨heq ▸ hb4mem w hw, hR_W1 w hw⟩
    have h2 : 2 ≤ ((b4 v hv).filter fun x => (L.filter fun a => a.card = 4 ∧ x ∈ a).card = 1).card :=
      (card_pair hne) ▸ card_le_card hsub
    have h1 := hw1_le1 (b4 v hv) (mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv⟩)
    omega
  have hcol4_inj : ∀ v (hv : v ∈ R) w (hw : w ∈ R), col4 v hv = col4 w hw → v = w := by
    intro v hv w hw heq
    by_contra hne
    have hbne : b4 v hv ≠ b4 w hw := fun h => hne (hb4_inj v hv w hw h)
    have hint := hall_inter (b4 v hv) (mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv⟩)
      (b4 w hw) (mem_filter.mpr ⟨hb4L w hw, hb4c4 w hw⟩) hbne
    exact hc3 ⟨b4 v hv, mem_filter.mpr ⟨hb4L v hv, by have := hb4c4 v hv; omega⟩⟩
      ⟨b4 w hw, mem_filter.mpr ⟨hb4L w hw, by have := hb4c4 w hw; omega⟩⟩
      (fun h => hbne (congrArg Subtype.val h)) hint heq
  have h4blk_in_col4 : ∀ v (hv : v ∈ R) (A : ↑L3), A.1.card = 4 → c3 A = col4 v hv → A.1 = b4 v hv := by
    intro v hv A hA4 hAc
    by_contra hne
    have hint := hall_inter A.1 (mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA4⟩)
      (b4 v hv) (mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv⟩) hne
    exact hc3 A ⟨b4 v hv, mem_filter.mpr ⟨hb4L v hv, by have := hb4c4 v hv; omega⟩⟩
      (fun h => hne (congrArg Subtype.val h)) hint hAc
  let R0 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0
  let R1 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1
  obtain ⟨N, h1, h2, h3, h4, hU, _⟩ := greedy_extend_set L hb4 c3 (fun _ => ∅)
    (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
    (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
    E_bad hE_sub (by rw [biUnion_empty_fin7]; exact disjoint_empty_right _) (fun e he u w heuw huw => by
      obtain ⟨he2, heR, hd3le1, hd30⟩ := mem_filter.mp he
      have huR : u ∈ R := heR (heuw ▸ mem_insert_self u {w})
      have hwR : w ∈ R := heR (heuw ▸ mem_insert_of_mem (mem_singleton_self w))
      have hd4u := hR_W1 u huR; have hd4w := hR_W1 w hwR
      have hd3u := hd3le1 u (heuw ▸ mem_insert_self u {w})
      have hd3w := hd3le1 w (heuw ▸ mem_insert_of_mem (mem_singleton_self w))
      obtain ⟨x0, hx0e, hx0_d3⟩ := hd30
      have hx0R0 : x0 ∈ R0 := mem_filter.mpr ⟨heR hx0e, hx0_d3⟩
      have h0sum : (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
          (L.filter fun b => b.card = 3 ∧ w ∈ b).card ≤ 1 := by
        rw [heuw] at hx0e; simp only [mem_insert, mem_singleton] at hx0e
        rcases hx0e with rfl | rfl <;> omega
      -- Every edge f ∈ E_bad contains x0 (the unique vertex of R0)! So |E_bad| ≤ |R \ {x0}| = 4!
      have hE_le4 : E_bad.card ≤ 4 := by
        have hsub : E_bad ⊆ (R.erase x0).image fun y => ({x0, y} : Block13) := by
          intro f hf
          obtain ⟨hf2, hfR, _, ⟨y0, hy0f, hy0d3⟩⟩ := mem_filter.mp hf
          have hy0R0 : y0 ∈ R0 := mem_filter.mpr ⟨hfR hy0f, hy0d3⟩
          have hy0_eq : y0 = x0 := card_le_one.mp (hR0_le1 : R0.card ≤ 1) _ hy0R0 _ hx0R0
          subst hy0_eq
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp hf2).2
          simp only [mem_insert, mem_singleton] at hy0f
          rcases hy0f with rfl | rfl
          · exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hab.symm, hfR (by simp)⟩, rfl⟩
          · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab, hfR (by simp)⟩, pair_comm _ _⟩
        have hle := (card_le_card hsub).trans card_image_le
        rw [card_erase_of_mem (heR hx0e), hR5] at hle; exact hle
      rw [biUnion_empty_fin7, empty_union]
      have hadj_le3 : (E_bad.erase e).card ≤ 3 := by rw [card_erase_of_mem he]; omega
      exact lt_of_le_of_lt (Nat.add_le_add_left ((card_le_card (filter_subset _ _)).trans hadj_le3) _) (by omega))
  exact ⟨N, h1, h2, h3, h4, by rw [biUnion_empty_fin7, empty_union] at hU; exact hU⟩

set_option maxHeartbeats 600000 in
private lemma ebad_col_r5_r0_eq2 (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (R : Finset (Fin 13))
    (hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hR5 : R.card = 5)
    (hall_inter : ∀ a ∈ L.filter fun b => b.card = 4, ∀ b ∈ L.filter fun b => b.card = 4, a ≠ b → (a ∩ b).Nonempty)
    (hw1_le1 : ∀ b ∈ L.filter fun b => b.card = 4,
      (b.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1).card ≤ 1)
    (hR0_eq2 : (R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card = 2) :
    let E_bad := (L.filter fun e => e.card = 2).filter fun e =>
      e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
        (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0)
    ∃ N_base : Fin 7 → Finset Block13,
      (∀ c, N_base c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A, ∀ e ∈ N_base (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      Finset.univ.biUnion N_base = E_bad := by
  intro E_bad
  let L2 := L.filter fun e => e.card = 2
  have hE_sub : E_bad ⊆ L2 := filter_subset _ _
  let L3 := L.filter fun b => 3 ≤ b.card
  -- For each v ∈ R, pick its unique 4-block b4 v ∈ L3 and its color col4 v : Fin 7
  have hb4_ex : ∀ v ∈ R, ∃ b ∈ L, b.card = 4 ∧ v ∈ b := fun v hv => by
    have hpos : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by rw [hR_W1 v hv]; omega
    obtain ⟨b, hb⟩ := card_pos.mp hpos
    exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2.1, (mem_filter.mp hb).2.2⟩
  choose b4 hb4L hb4c4 hb4mem using hb4_ex
  have hb4_uniq : ∀ v (hv : v ∈ R), ∀ b ∈ L, b.card = 4 → v ∈ b → b = b4 v hv := by
    intro v hv b hbL hbc hvb
    have hcard1 := hR_W1 v hv
    have hm1 : b ∈ L.filter fun a => a.card = 4 ∧ v ∈ a := mem_filter.mpr ⟨hbL, hbc, hvb⟩
    have hm2 : b4 v hv ∈ L.filter fun a => a.card = 4 ∧ v ∈ a := mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv, hb4mem v hv⟩
    exact (card_le_one.mp (by omega : (L.filter fun a => a.card = 4 ∧ v ∈ a).card ≤ 1)) _ hm1 _ hm2
  let col4 : ∀ v ∈ R, Fin 7 := fun v hv =>
    c3 ⟨b4 v hv, mem_filter.mpr ⟨hb4L v hv, by have := hb4c4 v hv; omega⟩⟩
  have hb4_inj : ∀ v (hv : v ∈ R) w (hw : w ∈ R), b4 v hv = b4 w hw → v = w := by
    intro v hv w hw heq
    by_contra hne
    have hsub : ({v, w} : Finset (Fin 13)) ⊆
        (b4 v hv).filter fun x => (L.filter fun a => a.card = 4 ∧ x ∈ a).card = 1 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with hxv | hxw
      · rw [hxv]; exact mem_filter.mpr ⟨hb4mem v hv, hR_W1 v hv⟩
      · rw [hxw]; exact mem_filter.mpr ⟨heq ▸ hb4mem w hw, hR_W1 w hw⟩
    have h2 : 2 ≤ ((b4 v hv).filter fun x => (L.filter fun a => a.card = 4 ∧ x ∈ a).card = 1).card :=
      (card_pair hne) ▸ card_le_card hsub
    have h1 := hw1_le1 (b4 v hv) (mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv⟩)
    omega
  have hcol4_inj : ∀ v (hv : v ∈ R) w (hw : w ∈ R), col4 v hv = col4 w hw → v = w := by
    intro v hv w hw heq
    by_contra hne
    have hbne : b4 v hv ≠ b4 w hw := fun h => hne (hb4_inj v hv w hw h)
    have hint := hall_inter (b4 v hv) (mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv⟩)
      (b4 w hw) (mem_filter.mpr ⟨hb4L w hw, hb4c4 w hw⟩) hbne
    exact hc3 ⟨b4 v hv, mem_filter.mpr ⟨hb4L v hv, by have := hb4c4 v hv; omega⟩⟩
      ⟨b4 w hw, mem_filter.mpr ⟨hb4L w hw, by have := hb4c4 w hw; omega⟩⟩
      (fun h => hbne (congrArg Subtype.val h)) hint heq
  have h4blk_in_col4 : ∀ v (hv : v ∈ R) (A : ↑L3), A.1.card = 4 → c3 A = col4 v hv → A.1 = b4 v hv := by
    intro v hv A hA4 hAc
    by_contra hne
    have hint := hall_inter A.1 (mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA4⟩)
      (b4 v hv) (mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv⟩) hne
    exact hc3 A ⟨b4 v hv, mem_filter.mpr ⟨hb4L v hv, by have := hb4c4 v hv; omega⟩⟩
      (fun h => hne (congrArg Subtype.val h)) hint hAc
  let R0 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0
  let R1 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1
  obtain ⟨w1, w2, hw12, hR0_eq⟩ := card_eq_two.mp hR0_eq2
  have hw1R0 : w1 ∈ R0 := by show w1 ∈ R.filter _; rw [hR0_eq]; exact mem_insert_self _ _
  have hw2R0 : w2 ∈ R0 := by show w2 ∈ R.filter _; rw [hR0_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hw1R : w1 ∈ R := (mem_filter.mp hw1R0).1
  have hw2R : w2 ∈ R := (mem_filter.mp hw2R0).1
  have hw1_d3 : (L.filter fun b => b.card = 3 ∧ w1 ∈ b).card = 0 := (mem_filter.mp hw1R0).2
  have hw2_d3 : (L.filter fun b => b.card = 3 ∧ w2 ∈ b).card = 0 := (mem_filter.mp hw2R0).2
  have hR1_disj : Disjoint R1 R0 := by
    rw [Finset.disjoint_left]; intro x h1 h0
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h0).2; omega
  have hR1_le3 : R1.card ≤ 3 := by
    have hsub : R1 ∪ R0 ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
    have := card_le_card hsub; rw [card_union_of_disjoint hR1_disj, hR0_eq2, hR5] at this; omega
  -- Helper: every edge f ∈ E_bad.erase {w1, w2} is {w1, z} or {w2, z} for some z ∈ R1!
  have hE_bip : ∀ f ∈ E_bad, f ≠ {w1, w2} →
      ∃ z ∈ R1, (f = {w1, z} ∨ f = {w2, z}) := by
    intro f hf hfne
    obtain ⟨hf2, hfR, hfle1, ⟨x0, hx0f, hx0d3⟩⟩ := mem_filter.mp hf
    have hx0_in : x0 ∈ ({w1, w2} : Finset (Fin 13)) := hR0_eq ▸ mem_filter.mpr ⟨hfR hx0f, hx0d3⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp hf2).2
    have hy_out : ∀ y, y ∈ ({a, b} : Block13) → y ≠ x0 → y ∈ R1 := by
      intro y hy hyne
      have hyR : y ∈ R := hfR hy
      have hyd3_le1 : (L.filter fun c => c.card = 3 ∧ y ∈ c).card ≤ 1 := hfle1 y hy
      have hyd3_ne0 : (L.filter fun c => c.card = 3 ∧ y ∈ c).card ≠ 0 := by
        intro h0
        have hy_in : y ∈ ({w1, w2} : Finset (Fin 13)) := hR0_eq ▸ mem_filter.mpr ⟨hyR, h0⟩
        have hset_eq : ({a, b} : Block13) = {w1, w2} := by
          have hsub2 : ({a, b} : Block13) ⊆ {w1, w2} := by
            intro t ht; simp only [mem_insert, mem_singleton] at ht hx0f hy
            rcases ht with rfl | rfl
            · rcases hx0f with rfl | rfl
              · exact hx0_in
              · rcases hy with rfl | rfl
                · exact hy_in
                · exact absurd rfl hyne
            · rcases hx0f with rfl | rfl
              · rcases hy with rfl | rfl
                · exact absurd rfl hyne
                · exact hy_in
              · exact hx0_in
          exact eq_of_subset_of_card_le hsub2 (by rw [card_pair hab, card_pair hw12])
        exact hfne hset_eq
      exact mem_filter.mpr ⟨hyR, by omega⟩
    simp only [mem_insert, mem_singleton] at hx0f hx0_in
    rcases hx0f with rfl | rfl <;> rcases hx0_in with rfl | rfl
    · exact ⟨b, hy_out b (by simp) hab.symm, Or.inl rfl⟩
    · exact ⟨b, hy_out b (by simp) hab.symm, Or.inr rfl⟩
    · exact ⟨a, hy_out a (by simp) hab, Or.inl (pair_comm _ _)⟩
    · exact ⟨a, hy_out a (by simp) hab, Or.inr (pair_comm _ _)⟩
  by_cases h12_mem : ({w1, w2} : Block13) ∈ E_bad
  · by_cases hR1_emp : R1 = ∅
    · -- Only edge in E_bad is {w1, w2}!
      have hE_eq : E_bad = {{w1, w2}} := by
        ext f; simp only [mem_singleton]
        constructor
        · intro hf; by_contra hne
          obtain ⟨z, hz, _⟩ := hE_bip f hf hne; rw [hR1_emp] at hz; exact notMem_empty _ hz
        · rintro rfl; exact h12_mem
      obtain ⟨N, h1, h2, h3, h4, hU, _⟩ := greedy_extend_set L hb4 c3 (fun _ => ∅)
        (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
        (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
        E_bad hE_sub (by rw [biUnion_empty_fin7]; exact disjoint_empty_right _) (fun e he u w heuw huw => by
          have he12 : e = {w1, w2} := by rw [hE_eq] at he; exact mem_singleton.mp he
          have hpair : ({u, w} : Block13) = {w1, w2} := heuw.symm.trans he12
          have huR : u ∈ R := (mem_filter.mp h12_mem).2.1 (hpair ▸ mem_insert_self u {w})
          have hwR : w ∈ R := (mem_filter.mp h12_mem).2.1 (hpair ▸ mem_insert_of_mem (mem_singleton_self w))
          have hd4u := hR_W1 u huR; have hd4w := hR_W1 w hwR
          have hd3u := (mem_filter.mp h12_mem).2.2.1 u (hpair ▸ mem_insert_self u {w})
          have hd3w := (mem_filter.mp h12_mem).2.2.1 w (hpair ▸ mem_insert_of_mem (mem_singleton_self w))
          have h0 : ((Finset.univ.biUnion (fun _ : Fin 7 => (∅ : Finset Block13)) ∪ E_bad).erase e).card = 0 := by
            rw [biUnion_empty_fin7, empty_union, hE_eq, he12, erase_singleton, card_empty]
          have hle0 : (((Finset.univ.biUnion (fun _ : Fin 7 => (∅ : Finset Block13)) ∪ E_bad).erase e).filter fun f => u ∈ f ∨ w ∈ f).card ≤
              ((Finset.univ.biUnion (fun _ : Fin 7 => (∅ : Finset Block13)) ∪ E_bad).erase e).card :=
            card_le_card (filter_subset _ _)
          omega)
      exact ⟨N, h1, h2, h3, h4, by rw [biUnion_empty_fin7, empty_union] at hU; exact hU⟩
    · -- R1.Nonempty: pick u1 ∈ R1, place {w1, w2} in c0 = col4 u1!
      obtain ⟨u1, hu1R1⟩ := nonempty_iff_ne_empty.mpr hR1_emp
      have hu1R : u1 ∈ R := (mem_filter.mp hu1R1).1
      have hu1_d3 : (L.filter fun b => b.card = 3 ∧ u1 ∈ b).card = 1 := (mem_filter.mp hu1R1).2
      have hu1_ne_w1 : u1 ≠ w1 := fun h => by rw [h] at hu1_d3; omega
      have hu1_ne_w2 : u1 ≠ w2 := fun h => by rw [h] at hu1_d3; omega
      let c0 : Fin 7 := col4 u1 hu1R
      have hc0_disj : ∀ A : ↑L3, c3 A = c0 → Disjoint A.1 {w1, w2} := by
        intro A hAc
        rw [Finset.disjoint_right]; intro x hx hxA
        simp only [mem_insert, mem_singleton] at hx
        have hAL := (mem_filter.mp A.2).1
        have hA3 := (mem_filter.mp A.2).2
        have hA4 := hb4 A.1 hAL
        rcases hx with hxw1 | hxw2
        · rw [hxw1] at hxA
          by_cases h4 : A.1.card = 4
          · have h1 := h4blk_in_col4 u1 hu1R A h4 hAc
            have h2 := hb4_uniq w1 hw1R A.1 hAL h4 hxA
            exact hu1_ne_w1 (hb4_inj u1 hu1R w1 hw1R (h1.symm.trans h2))
          · have : A.1 ∈ L.filter fun b => b.card = 3 ∧ w1 ∈ b := mem_filter.mpr ⟨hAL, by omega, hxA⟩
            have := card_pos.mpr ⟨A.1, this⟩; omega
        · rw [hxw2] at hxA
          by_cases h4 : A.1.card = 4
          · have h1 := h4blk_in_col4 u1 hu1R A h4 hAc
            have h2 := hb4_uniq w2 hw2R A.1 hAL h4 hxA
            exact hu1_ne_w2 (hb4_inj u1 hu1R w2 hw2R (h1.symm.trans h2))
          · have : A.1 ∈ L.filter fun b => b.card = 3 ∧ w2 ∈ b := mem_filter.mpr ⟨hAL, by omega, hxA⟩
            have := card_pos.mpr ⟨A.1, this⟩; omega
      -- Step 0: N0 puts {w1, w2} in c0
      let N0 : Fin 7 → Finset Block13 := fun c' => if c' = c0 then insert {w1, w2} ∅ else ∅
      have hN0 := greedy_insert_edge L c3 (fun _ => ∅)
        (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
        (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
        {w1, w2} (hE_sub h12_mem) (by rw [biUnion_empty_fin7]; exact notMem_empty _) c0 hc0_disj (fun _ h => absurd h (notMem_empty _))
      have hU0 : Finset.univ.biUnion N0 = {{w1, w2}} := by
        have hU0' := hN0.2.2.2.2
        rw [biUnion_empty_fin7] at hU0'
        exact hU0'
      -- Step 1: S1 = edges in E_bad.erase {w1, w2} containing w1 (size ≤ 3)
      let S1 := (E_bad.erase {w1, w2}).filter fun f => w1 ∈ f
      have hS1_le3 : S1.card ≤ 3 := by
        have hsub : S1 ⊆ R1.image fun z => ({w1, z} : Block13) := by
          intro f hf
          obtain ⟨hfe, hw1f⟩ := mem_filter.mp hf
          obtain ⟨hfne, hfE⟩ := mem_erase.mp hfe
          obtain ⟨z, hzR1, rfl | rfl⟩ := hE_bip f hfE hfne
          · exact mem_image.mpr ⟨z, hzR1, rfl⟩
          · simp only [mem_insert, mem_singleton] at hw1f
            rcases hw1f with h | h
            · exact absurd h hw12
            · exfalso; have := (mem_filter.mp hzR1).2; rw [← h] at this; omega
        exact (card_le_card hsub).trans (card_image_le.trans hR1_le3)
      have hS1_disj : Disjoint S1 (Finset.univ.biUnion N0) := by
        rw [hU0, Finset.disjoint_singleton_right]; intro h; exact (mem_erase.mp (mem_filter.mp h).1).1 rfl
      obtain ⟨N1, h1_1, h1_2, h1_3, h1_4, hU1, hExt1⟩ := greedy_extend_set L hb4 c3 N0
        hN0.1 hN0.2.1 hN0.2.2.1 hN0.2.2.2.1 S1 ((filter_subset _ _).trans ((erase_subset _ _).trans hE_sub))
        hS1_disj (fun e he u w heuw huw => by
          have heE := (mem_erase.mp (mem_filter.mp he).1).2
          have huR : u ∈ R := (mem_filter.mp heE).2.1 (heuw ▸ by simp)
          have hwR : w ∈ R := (mem_filter.mp heE).2.1 (heuw ▸ by simp)
          have hd4u := hR_W1 u huR; have hd4w := hR_W1 w hwR
          have hd3u := (mem_filter.mp heE).2.2.1 u (heuw ▸ by simp)
          have hd3w := (mem_filter.mp heE).2.2.1 w (heuw ▸ by simp)
          have h0sum : (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
              (L.filter fun b => b.card = 3 ∧ w ∈ b).card ≤ 1 := by
            obtain ⟨x0, hx0, h0⟩ := (mem_filter.mp heE).2.2.2
            rw [heuw] at hx0; simp only [mem_insert, mem_singleton] at hx0
            rcases hx0 with rfl | rfl <;> omega
          have hcard_tot : ((Finset.univ.biUnion N0 ∪ S1).erase e).card ≤ 3 := by
            rw [card_erase_of_mem (mem_union_right _ he), card_union_of_disjoint hS1_disj.symm, hU0, card_singleton]
            omega
          exact lt_of_le_of_lt (Nat.add_le_add_left ((card_le_card (filter_subset _ _)).trans hcard_tot) _) (by omega))
      -- Step 2: S2 = edges in E_bad.erase {w1, w2} containing w2 EXCEPT {w2, u1} (size ≤ 2)
      let S2 := ((E_bad.erase {w1, w2}).erase {w2, u1}).filter fun f => w2 ∈ f
      have hS2_sub_R1 : S2 ⊆ (R1.erase u1).image fun z => ({w2, z} : Block13) := by
        intro f hf
        obtain ⟨hfe2, hw2f⟩ := mem_filter.mp hf
        obtain ⟨hfne2, hfe1⟩ := mem_erase.mp hfe2
        obtain ⟨hfne1, hfE⟩ := mem_erase.mp hfe1
        obtain ⟨z, hzR1, rfl | rfl⟩ := hE_bip f hfE hfne1
        · simp only [mem_insert, mem_singleton] at hw2f
          rcases hw2f with h | h
          · exact absurd h.symm hw12
          · exfalso; have := (mem_filter.mp hzR1).2; rw [← h] at this; omega
        · exact mem_image.mpr ⟨z, mem_erase.mpr ⟨fun h => hfne2 (h ▸ rfl), hzR1⟩, rfl⟩
      have hS2_le2 : S2.card ≤ 2 := by
        have hle := (card_le_card hS2_sub_R1).trans card_image_le
        rw [card_erase_of_mem hu1R1] at hle; omega
      have hS2_disj : Disjoint S2 (Finset.univ.biUnion N1) := by
        rw [hU1, hU0, Finset.disjoint_left]; intro f hf hU
        obtain ⟨z, hz, rfl⟩ := mem_image.mp (hS2_sub_R1 hf)
        have hzR1 : z ∈ R1 := (mem_erase.mp hz).2
        have hz_ne_w1 : z ≠ w1 := fun h => by have := (mem_filter.mp hzR1).2; rw [h] at this; omega
        rcases mem_union.mp hU with h0 | h1
        · rw [mem_singleton] at h0
          have : w1 ∈ ({w2, z} : Block13) := h0 ▸ mem_insert_self w1 {w2}
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h
          · exact hw12 h
          · exact hz_ne_w1 h.symm
        · have : w1 ∈ ({w2, z} : Block13) := (mem_filter.mp h1).2
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h
          · exact hw12 h
          · exact hz_ne_w1 h.symm
      obtain ⟨N2, h2_1, h2_2, h2_3, h2_4, hU2, hExt2⟩ := greedy_extend_set L hb4 c3 N1
        h1_1 h1_2 h1_3 h1_4 S2 ((filter_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans hE_sub)))
        hS2_disj (fun e he u w heuw huw => by
          have heE := (mem_erase.mp (mem_erase.mp (mem_filter.mp he).1).2).2
          obtain ⟨z, hz, hez⟩ := mem_image.mp (hS2_sub_R1 he)
          have hzR1 : z ∈ R1 := (mem_erase.mp hz).2
          have hz_ne_w1 : z ≠ w1 := fun h => by have := (mem_filter.mp hzR1).2; rw [h] at this; omega
          have hz_ne_w2 : z ≠ w2 := fun h => by have := (mem_filter.mp hzR1).2; rw [h] at this; omega
          have huR : u ∈ R := (mem_filter.mp heE).2.1 (heuw ▸ by simp)
          have hwR : w ∈ R := (mem_filter.mp heE).2.1 (heuw ▸ by simp)
          have hd4u := hR_W1 u huR; have hd4w := hR_W1 w hwR
          have hd3u := (mem_filter.mp heE).2.2.1 u (heuw ▸ by simp)
          have hd3w := (mem_filter.mp heE).2.2.1 w (heuw ▸ by simp)
          have h0sum : (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
              (L.filter fun b => b.card = 3 ∧ w ∈ b).card ≤ 1 := by
            obtain ⟨x0, hx0, h0⟩ := (mem_filter.mp heE).2.2.2
            rw [heuw] at hx0; simp only [mem_insert, mem_singleton] at hx0
            rcases hx0 with rfl | rfl <;> omega
          -- Adjacent edges in (N1 U S2).erase e hitting {u, w} = {w2, z}:
          --   from N0: {w1, w2} (1)
          --   from S1: only {w1, z} (at most 1!)
          --   from S2.erase e: at most 1 (since |S2| ≤ 2)!
          -- Total ≤ 3!
          have hsub_adj : (((Finset.univ.biUnion N1 ∪ S2).erase e).filter fun f => u ∈ f ∨ w ∈ f) ⊆
              ({{w1, w2}, {w1, z}} : Finset Block13) ∪ S2.erase e := by
            intro f hf
            obtain ⟨hfe, hfuw⟩ := mem_filter.mp hf
            obtain ⟨hfne, hfU⟩ := mem_erase.mp hfe
            have hfw2z : w2 ∈ f ∨ z ∈ f := by
              have hpair : ({u, w} : Block13) = {w2, z} := heuw.symm.trans hez.symm
              rcases hfuw with h | h
              · have : u ∈ ({w2, z} : Block13) := hpair ▸ mem_insert_self u {w}
                simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact Or.inl h; exact Or.inr h
              · have : w ∈ ({w2, z} : Block13) := hpair ▸ mem_insert_of_mem (mem_singleton_self w)
                simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact Or.inl h; exact Or.inr h
            rcases mem_union.mp hfU with hfN1 | hfS2
            · rw [hU1, hU0] at hfN1
              rcases mem_union.mp hfN1 with hf0 | hf1
              · rw [mem_singleton.mp hf0]; exact mem_union_left _ (mem_insert_self _ _)
              · obtain ⟨z', hz'R1, rfl | rfl⟩ := hE_bip f (mem_erase.mp (mem_filter.mp hf1).1).2 (mem_erase.mp (mem_filter.mp hf1).1).1
                · rcases hfw2z with h | h
                  · simp only [mem_insert, mem_singleton] at h
                    rcases h with h | h
                    · exact absurd h.symm hw12
                    · exfalso; have := (mem_filter.mp hz'R1).2; rw [← h] at this; omega
                  · simp only [mem_insert, mem_singleton] at h
                    rcases h with h | h
                    · exact absurd h hz_ne_w1
                    · rw [← h]; exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
                · exfalso
                  have hw1f := (mem_filter.mp hf1).2
                  simp only [mem_insert, mem_singleton] at hw1f
                  rcases hw1f with h | h
                  · exact hw12 h
                  · have := (mem_filter.mp hz'R1).2; rw [← h] at this; omega
            · exact mem_union_right _ (mem_erase.mpr ⟨hfne, hfS2⟩)
          have hadj_le3 : (((Finset.univ.biUnion N1 ∪ S2).erase e).filter fun f => u ∈ f ∨ w ∈ f).card ≤ 3 := by
            have h1 := (card_le_card hsub_adj).trans (card_union_le _ _)
            have h2 : ({{w1, w2}, {w1, z}} : Finset Block13).card ≤ 2 := card_le_two
            have h3 : (S2.erase e).card ≤ 1 := by rw [card_erase_of_mem he]; omega
            omega
          omega)
      -- Step 3: Check if {w2, u1} ∈ E_bad!
      have hU2_eq : Finset.univ.biUnion N2 = E_bad.erase {w2, u1} := by
        rw [hU2, hU1, hU0]
        ext f; simp only [mem_union, mem_singleton, mem_erase, S1, S2, mem_filter]
        constructor
        · rintro ((rfl | ⟨⟨hfne, hfE⟩, hw1f⟩) | ⟨⟨hfne2, hfne1, hfE⟩, _⟩)
          · refine ⟨?_, h12_mem⟩
            intro h; have : u1 ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self u1)
            simp only [mem_insert, mem_singleton] at this
            rcases this with h' | h'; exact hu1_ne_w1 h'; exact hu1_ne_w2 h'
          · refine ⟨?_, hfE⟩
            intro h; rw [h] at hw1f; simp only [mem_insert, mem_singleton] at hw1f
            rcases hw1f with h' | h'; exact hw12 h'; exact hu1_ne_w1 h'.symm
          · exact ⟨hfne2, hfE⟩
        · rintro ⟨hfne2, hfE⟩
          by_cases h12 : f = {w1, w2}
          · exact Or.inl (Or.inl h12)
          · obtain ⟨z, _, rfl | rfl⟩ := hE_bip f hfE h12
            · exact Or.inl (Or.inr ⟨⟨h12, hfE⟩, by simp⟩)
            · exact Or.inr ⟨⟨hfne2, h12, hfE⟩, by simp⟩
      by_cases h2u1 : ({w2, u1} : Block13) ∈ E_bad
      · -- Color {w2, u1} using the key trick: {w1, w2} is in color c0 = col4 u1, which is ALREADY in badB!
        have hnot_in : ({w2, u1} : Block13) ∉ Finset.univ.biUnion N2 := by rw [hU2_eq]; simp
        let Bu := L3.attach.filter fun A => w2 ∈ A.1
        let Bw := L3.attach.filter fun A => u1 ∈ A.1
        let badB := (Bu ∪ Bw).image c3
        let badN := Finset.univ.filter fun c : Fin 7 => ∃ f ∈ N2 c, (w2 ∈ f ∨ u1 ∈ f) ∧ f ≠ {w1, w2}
        -- Note: {w1, w2} ∈ N2 c0 (since N0 c0 ⊆ N2 c0? Actually check: c0 ∈ badB since b4 u1 has color c0!)
        have hc0_in_badB : c0 ∈ badB := by
          refine mem_image.mpr ⟨⟨b4 u1 hu1R, mem_filter.mpr ⟨hb4L u1 hu1R, by have := hb4c4 u1 hu1R; omega⟩⟩,
            mem_union_right _ (mem_filter.mpr ⟨mem_attach _ _, hb4mem u1 hu1R⟩), rfl⟩
        have h12_in_N2 : ({w1, w2} : Block13) ∈ N2 c0 := hExt2 c0 (hExt1 c0 (by simp [N0]))
        have h12_only_c0 : ∀ c : Fin 7, ({w1, w2} : Block13) ∈ N2 c → c = c0 := by
          intro c hc; by_contra hne
          exact Finset.disjoint_left.mp (h2_4 c c0 hne) hc h12_in_N2
        -- Count |badB| ≤ 3 and |badN| ≤ 3 (only S2 and {w1, u1} in S1)!
        have hBu_le1 : Bu.card = 1 := by
          have h1 : Bu.card = (L.filter fun b => b.card = 4 ∧ w2 ∈ b).card + (L.filter fun b => b.card = 3 ∧ w2 ∈ b).card := by
            have hb : Bu.card = (L3.filter fun b => w2 ∈ b).card :=
              Finset.card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
                (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
            rw [hb]
            have hsp : (L3.filter fun b => w2 ∈ b) = (L.filter fun b => b.card = 4 ∧ w2 ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ w2 ∈ b) := by
              ext b; simp only [L3, mem_filter, mem_union]
              constructor
              · rintro ⟨⟨hbL, hb3⟩, hwb⟩; have := hb4 b hbL
                by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hwb⟩; exact Or.inr ⟨hbL, by omega, hwb⟩
              · rintro (⟨hbL, h4, hwb⟩ | ⟨hbL, h3, hwb⟩) <;> exact ⟨⟨hbL, by omega⟩, hwb⟩
            have hd : Disjoint (L.filter fun b => b.card = 4 ∧ w2 ∈ b) (L.filter fun b => b.card = 3 ∧ w2 ∈ b) := by
              rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
            rw [hsp, card_union_of_disjoint hd]
          have := hR_W1 w2 hw2R; omega
        have hBw_le2 : Bw.card = 2 := by
          have h1 : Bw.card = (L.filter fun b => b.card = 4 ∧ u1 ∈ b).card + (L.filter fun b => b.card = 3 ∧ u1 ∈ b).card := by
            have hb : Bw.card = (L3.filter fun b => u1 ∈ b).card :=
              Finset.card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
                (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
            rw [hb]
            have hsp : (L3.filter fun b => u1 ∈ b) = (L.filter fun b => b.card = 4 ∧ u1 ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ u1 ∈ b) := by
              ext b; simp only [L3, mem_filter, mem_union]
              constructor
              · rintro ⟨⟨hbL, hb3⟩, hub⟩; have := hb4 b hbL
                by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hub⟩; exact Or.inr ⟨hbL, by omega, hub⟩
              · rintro (⟨hbL, h4, hub⟩ | ⟨hbL, h3, hub⟩) <;> exact ⟨⟨hbL, by omega⟩, hub⟩
            have hd : Disjoint (L.filter fun b => b.card = 4 ∧ u1 ∈ b) (L.filter fun b => b.card = 3 ∧ u1 ∈ b) := by
              rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
            rw [hsp, card_union_of_disjoint hd]
          have := hR_W1 u1 hu1R; omega
        have hbadB_le3 : badB.card ≤ 3 :=
          card_image_le.trans ((card_union_le Bu Bw).trans (by omega))
        -- Every f ∈ ⋃ N2 with (w2 ∈ f ∨ u1 ∈ f) and f ≠ {w1, w2} is in insert {w1, u1} S2 (card ≤ 3)!
        let Fc := (Finset.univ.biUnion N2).filter fun f => (w2 ∈ f ∨ u1 ∈ f) ∧ f ≠ {w1, w2}
        have hFc_le3 : Fc.card ≤ 3 := by
          have hsub : Fc ⊆ insert {w1, u1} S2 := by
            intro f hf
            obtain ⟨hfU, hfwu, hfne12⟩ := mem_filter.mp hf
            rw [hU2, hU1, hU0] at hfU
            rcases mem_union.mp hfU with hfN1 | hfS2
            · rcases mem_union.mp hfN1 with hf0 | hf1
              · exact absurd (mem_singleton.mp hf0) hfne12
              · obtain ⟨z', hz'R1, rfl | rfl⟩ := hE_bip f (mem_erase.mp (mem_filter.mp hf1).1).2 (mem_erase.mp (mem_filter.mp hf1).1).1
                · rcases hfwu with hw2f | hu1f
                  · simp only [mem_insert, mem_singleton] at hw2f
                    rcases hw2f with h | h
                    · exact absurd h.symm hw12
                    · exfalso; have := (mem_filter.mp hz'R1).2; rw [← h] at this; omega
                  · simp only [mem_insert, mem_singleton] at hu1f
                    rcases hu1f with h | h
                    · exact absurd h hu1_ne_w1
                    · rw [← h]; exact mem_insert_self _ _
                · exfalso
                  have hw1f := (mem_filter.mp hf1).2
                  simp only [mem_insert, mem_singleton] at hw1f
                  rcases hw1f with h | h
                  · exact hw12 h
                  · have := (mem_filter.mp hz'R1).2; rw [← h] at this; omega
            · exact mem_insert_of_mem hfS2
          have h1 := (card_le_card hsub).trans (card_insert_le _ _)
          omega
        have hbadN_le3 : badN.card ≤ 3 := by
          have hex : ∀ c ∈ badN, ∃ f ∈ Fc, f ∈ N2 c := by
            intro c hc; obtain ⟨f, hfN, hfuw, hfne⟩ := (mem_filter.mp hc).2
            exact ⟨f, mem_filter.mpr ⟨mem_biUnion.mpr ⟨c, mem_univ c, hfN⟩, hfuw, hfne⟩, hfN⟩
          choose ff hffFc hffN using hex
          exact (Finset.card_le_card_of_injOn (fun c => if h : c ∈ badN then ff c h else ∅)
            (fun c hc => by
              have hc' : c ∈ badN := Finset.mem_coe.mp hc
              simp only [Finset.mem_coe, dif_pos hc']; exact hffFc c hc')
            (fun c₁ hc₁ c₂ hc₂ heq => by
              have hc₁' : c₁ ∈ badN := Finset.mem_coe.mp hc₁
              have hc₂' : c₂ ∈ badN := Finset.mem_coe.mp hc₂
              simp only [dif_pos hc₁', dif_pos hc₂'] at heq
              by_contra hne
              exact Finset.disjoint_left.mp (h2_4 c₁ c₂ hne) (hffN c₁ hc₁') (heq ▸ hffN c₂ hc₂'))).trans hFc_le3
        have hfree : (Finset.univ \ (badB ∪ badN)).Nonempty := by
          rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
          have := card_union_le badB badN; omega
        obtain ⟨c, hc⟩ := hfree
        have hcnot := (mem_sdiff.mp hc).2
        have hcB : ∀ A : ↑L3, c3 A = c → Disjoint A.1 {w2, u1} := by
          intro A hAc; rw [Finset.disjoint_right]; intro x hx hxA
          apply hcnot; apply mem_union_left
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_image.mpr ⟨A, mem_union_left _ (mem_filter.mpr ⟨mem_attach _ A, hxA⟩), hAc⟩
          · exact mem_image.mpr ⟨A, mem_union_right _ (mem_filter.mpr ⟨mem_attach _ A, hxA⟩), hAc⟩
        have hcN : ∀ f ∈ N2 c, Disjoint f {w2, u1} := by
          intro f hfN; rw [Finset.disjoint_right]; intro x hx hxf
          by_cases hf12 : f = {w1, w2}
          · have hc_eq : c = c0 := h12_only_c0 c (hf12 ▸ hfN)
            exact hcnot (mem_union_left _ (hc_eq ▸ hc0_in_badB))
          · apply hcnot; apply mem_union_right
            simp only [mem_insert, mem_singleton] at hx
            exact mem_filter.mpr ⟨mem_univ c, f, hfN, (by rcases hx with rfl | rfl; exact Or.inl hxf; exact Or.inr hxf), hf12⟩
        have hres := greedy_insert_edge L c3 N2 h2_1 h2_2 h2_3 h2_4 {w2, u1} (hE_sub h2u1) hnot_in c hcB hcN
        refine ⟨_, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, ?_⟩
        rw [hres.2.2.2.2, hU2_eq, insert_erase h2u1]
      · exact ⟨N2, h2_1, h2_2, h2_3, h2_4, by rw [hU2_eq, erase_eq_of_notMem h2u1]⟩
  · -- {w1, w2} ∉ E_bad: bipartite with |R0| = 2, |R1| ≤ 3 -> every edge has ≤ 3 adj edges! Greedy!
    obtain ⟨N, h1, h2, h3, h4, hU, _⟩ := greedy_extend_set L hb4 c3 (fun _ => ∅)
      (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
      E_bad hE_sub (by rw [biUnion_empty_fin7]; exact disjoint_empty_right _) (fun e he u w heuw huw => by
        have hene : e ≠ {w1, w2} := fun h => h12_mem (h ▸ he)
        obtain ⟨z, hzR1, hez⟩ := hE_bip e he hene
        have hz_ne_w1 : z ≠ w1 := fun h => by have := (mem_filter.mp hzR1).2; rw [h] at this; omega
        have hz_ne_w2 : z ≠ w2 := fun h => by have := (mem_filter.mp hzR1).2; rw [h] at this; omega
        have huR : u ∈ R := (mem_filter.mp he).2.1 (heuw ▸ by simp)
        have hwR : w ∈ R := (mem_filter.mp he).2.1 (heuw ▸ by simp)
        have hd4u := hR_W1 u huR; have hd4w := hR_W1 w hwR
        have hd3u := (mem_filter.mp he).2.2.1 u (heuw ▸ by simp)
        have hd3w := (mem_filter.mp he).2.2.1 w (heuw ▸ by simp)
        have h0sum : (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
            (L.filter fun b => b.card = 3 ∧ w ∈ b).card ≤ 1 := by
          obtain ⟨x0, hx0, h0⟩ := (mem_filter.mp he).2.2.2
          rw [heuw] at hx0; simp only [mem_insert, mem_singleton] at hx0
          rcases hx0 with rfl | rfl <;> omega
        -- Adjacent edges in E_bad.erase e: ≤ 2 at the R0-endpoint + ≤ 1 at z = 3!
        have hadj_le3 : ((E_bad.erase e).filter fun f => u ∈ f ∨ w ∈ f).card ≤ 3 := by
          rcases hez with rfl | rfl
          · have hsub : ((E_bad.erase {w1, z}).filter fun f => u ∈ f ∨ w ∈ f) ⊆
                ((R1.erase z).image fun z' => ({w1, z'} : Block13)) ∪ {{w2, z}} := by
              intro f hf
              obtain ⟨hfe, hfuw⟩ := mem_filter.mp hf
              obtain ⟨hfne, hfE⟩ := mem_erase.mp hfe
              obtain ⟨z', hz'R1, rfl | rfl⟩ := hE_bip f hfE (fun h => h12_mem (h ▸ hfE))
              · exact mem_union_left _ (mem_image.mpr ⟨z', mem_erase.mpr ⟨fun h => hfne (h ▸ rfl), hz'R1⟩, rfl⟩)
              · have hfw1z : w1 ∈ ({w2, z'} : Block13) ∨ z ∈ ({w2, z'} : Block13) := by
                  rcases hfuw with h | h
                  · have : u ∈ ({w1, z} : Block13) := heuw ▸ mem_insert_self u {w}
                    simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact Or.inl h; exact Or.inr h
                  · have : w ∈ ({w1, z} : Block13) := heuw ▸ mem_insert_of_mem (mem_singleton_self w)
                    simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact Or.inl h; exact Or.inr h
                rcases hfw1z with h | h
                · simp only [mem_insert, mem_singleton] at h; rcases h with h | h
                  · exact absurd h hw12
                  · exfalso; have := (mem_filter.mp hz'R1).2; rw [← h] at this; omega
                · simp only [mem_insert, mem_singleton] at h; rcases h with h | h
                  · exact absurd h hz_ne_w2
                  · rw [← h]; exact mem_union_right _ (mem_singleton_self _)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have h2 : ((R1.erase z).image fun z' => ({w1, z'} : Block13)).card ≤ 2 :=
              card_image_le.trans (by rw [card_erase_of_mem hzR1]; omega)
            simp only [card_singleton] at h1; omega
          · have hsub : ((E_bad.erase {w2, z}).filter fun f => u ∈ f ∨ w ∈ f) ⊆
                ((R1.erase z).image fun z' => ({w2, z'} : Block13)) ∪ {{w1, z}} := by
              intro f hf
              obtain ⟨hfe, hfuw⟩ := mem_filter.mp hf
              obtain ⟨hfne, hfE⟩ := mem_erase.mp hfe
              obtain ⟨z', hz'R1, rfl | rfl⟩ := hE_bip f hfE (fun h => h12_mem (h ▸ hfE))
              · have hfw2z : w2 ∈ ({w1, z'} : Block13) ∨ z ∈ ({w1, z'} : Block13) := by
                  rcases hfuw with h | h
                  · have : u ∈ ({w2, z} : Block13) := heuw ▸ mem_insert_self u {w}
                    simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact Or.inl h; exact Or.inr h
                  · have : w ∈ ({w2, z} : Block13) := heuw ▸ mem_insert_of_mem (mem_singleton_self w)
                    simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact Or.inl h; exact Or.inr h
                rcases hfw2z with h | h
                · simp only [mem_insert, mem_singleton] at h; rcases h with h | h
                  · exact absurd h.symm hw12
                  · exfalso; have := (mem_filter.mp hz'R1).2; rw [← h] at this; omega
                · simp only [mem_insert, mem_singleton] at h; rcases h with h | h
                  · exact absurd h hz_ne_w1
                  · rw [← h]; exact mem_union_right _ (mem_singleton_self _)
              · exact mem_union_left _ (mem_image.mpr ⟨z', mem_erase.mpr ⟨fun h => hfne (h ▸ rfl), hz'R1⟩, rfl⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have h2 : ((R1.erase z).image fun z' => ({w2, z'} : Block13)).card ≤ 2 :=
              card_image_le.trans (by rw [card_erase_of_mem hzR1]; omega)
            simp only [card_singleton] at h1; omega
        rw [biUnion_empty_fin7, empty_union]
        exact lt_of_le_of_lt (Nat.add_le_add_left (by convert hadj_le3 : _ ≤ 3) _) (by omega))
    exact ⟨N, h1, h2, h3, h4, by rw [biUnion_empty_fin7, empty_union] at hU; exact hU⟩

set_option maxHeartbeats 600000 in
private lemma ebad_col_r5_r0_ge3 (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (R : Finset (Fin 13))
    (hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hR5 : R.card = 5)
    (hall_inter : ∀ a ∈ L.filter fun b => b.card = 4, ∀ b ∈ L.filter fun b => b.card = 4, a ≠ b → (a ∩ b).Nonempty)
    (hw1_le1 : ∀ b ∈ L.filter fun b => b.card = 4,
      (b.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1).card ≤ 1)
    (hR0_ge3 : 3 ≤ (R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card) :
    let E_bad := (L.filter fun e => e.card = 2).filter fun e =>
      e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
        (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0)
    ∃ N_base : Fin 7 → Finset Block13,
      (∀ c, N_base c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A, ∀ e ∈ N_base (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      Finset.univ.biUnion N_base = E_bad := by
  intro E_bad
  let L2 := L.filter fun e => e.card = 2
  have hE_sub : E_bad ⊆ L2 := filter_subset _ _
  let L3 := L.filter fun b => 3 ≤ b.card
  -- For each v ∈ R, pick its unique 4-block b4 v ∈ L3 and its color col4 v : Fin 7
  have hb4_ex : ∀ v ∈ R, ∃ b ∈ L, b.card = 4 ∧ v ∈ b := fun v hv => by
    have hpos : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by rw [hR_W1 v hv]; omega
    obtain ⟨b, hb⟩ := card_pos.mp hpos
    exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2.1, (mem_filter.mp hb).2.2⟩
  choose b4 hb4L hb4c4 hb4mem using hb4_ex
  have hb4_uniq : ∀ v (hv : v ∈ R), ∀ b ∈ L, b.card = 4 → v ∈ b → b = b4 v hv := by
    intro v hv b hbL hbc hvb
    have hcard1 := hR_W1 v hv
    have hm1 : b ∈ L.filter fun a => a.card = 4 ∧ v ∈ a := mem_filter.mpr ⟨hbL, hbc, hvb⟩
    have hm2 : b4 v hv ∈ L.filter fun a => a.card = 4 ∧ v ∈ a := mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv, hb4mem v hv⟩
    exact (card_le_one.mp (by omega : (L.filter fun a => a.card = 4 ∧ v ∈ a).card ≤ 1)) _ hm1 _ hm2
  let col4 : ∀ v ∈ R, Fin 7 := fun v hv =>
    c3 ⟨b4 v hv, mem_filter.mpr ⟨hb4L v hv, by have := hb4c4 v hv; omega⟩⟩
  have hb4_inj : ∀ v (hv : v ∈ R) w (hw : w ∈ R), b4 v hv = b4 w hw → v = w := by
    intro v hv w hw heq
    by_contra hne
    have hsub : ({v, w} : Finset (Fin 13)) ⊆
        (b4 v hv).filter fun x => (L.filter fun a => a.card = 4 ∧ x ∈ a).card = 1 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with hxv | hxw
      · rw [hxv]; exact mem_filter.mpr ⟨hb4mem v hv, hR_W1 v hv⟩
      · rw [hxw]; exact mem_filter.mpr ⟨heq ▸ hb4mem w hw, hR_W1 w hw⟩
    have h2 : 2 ≤ ((b4 v hv).filter fun x => (L.filter fun a => a.card = 4 ∧ x ∈ a).card = 1).card :=
      (card_pair hne) ▸ card_le_card hsub
    have h1 := hw1_le1 (b4 v hv) (mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv⟩)
    omega
  have hcol4_inj : ∀ v (hv : v ∈ R) w (hw : w ∈ R), col4 v hv = col4 w hw → v = w := by
    intro v hv w hw heq
    by_contra hne
    have hbne : b4 v hv ≠ b4 w hw := fun h => hne (hb4_inj v hv w hw h)
    have hint := hall_inter (b4 v hv) (mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv⟩)
      (b4 w hw) (mem_filter.mpr ⟨hb4L w hw, hb4c4 w hw⟩) hbne
    exact hc3 ⟨b4 v hv, mem_filter.mpr ⟨hb4L v hv, by have := hb4c4 v hv; omega⟩⟩
      ⟨b4 w hw, mem_filter.mpr ⟨hb4L w hw, by have := hb4c4 w hw; omega⟩⟩
      (fun h => hbne (congrArg Subtype.val h)) hint heq
  have h4blk_in_col4 : ∀ v (hv : v ∈ R) (A : ↑L3), A.1.card = 4 → c3 A = col4 v hv → A.1 = b4 v hv := by
    intro v hv A hA4 hAc
    by_contra hne
    have hint := hall_inter A.1 (mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA4⟩)
      (b4 v hv) (mem_filter.mpr ⟨hb4L v hv, hb4c4 v hv⟩) hne
    exact hc3 A ⟨b4 v hv, mem_filter.mpr ⟨hb4L v hv, by have := hb4c4 v hv; omega⟩⟩
      (fun h => hne (congrArg Subtype.val h)) hint hAc
  let R0 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0
  let R1 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1
  have hR1_le2 : R1.card ≤ 2 := by
    have hdisj : Disjoint R1 R0 := by
      rw [Finset.disjoint_left]; intro x h1 h0
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h0).2; omega
    have hsub : R1 ∪ R0 ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
    have hR0_ge3' : 3 ≤ R0.card := hR0_ge3
    have := card_le_card hsub; rw [card_union_of_disjoint hdisj, hR5] at this; omega
  -- Enumerate R ≃ Fin 5 via `equivFinOfCardEq hR5`!
  let eR : Fin 5 ≃ R := (R.equivFinOfCardEq hR5).symm
  let vr : Fin 5 → Fin 13 := fun k => (eR k).1
  have hvr_mem : ∀ k : Fin 5, vr k ∈ R := fun k => (eR k).2
  have hvr_inj : Function.Injective vr := fun a b h => eR.injective (Subtype.ext h)
  -- 5 distinct 4-block colors cR k = col4 (vr k)
  let cR : Fin 5 → Fin 7 := fun k => col4 (vr k) (hvr_mem k)
  have hcR_inj : Function.Injective cR := fun a b h => hvr_inj (hcol4_inj _ _ _ _ h)
  let colSet : Finset (Fin 7) := Finset.univ.image cR
  have hcolSet_card : colSet.card = 5 := by
    rw [card_image_of_injective _ hcR_inj, card_univ, Fintype.card_fin]
  have hspare_card : (Finset.univ \ colSet).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcolSet_card]
  obtain ⟨sp1, sp2, hsp12, hspare_eq⟩ := card_eq_two.mp hspare_card
  have hsp1_not : sp1 ∉ colSet := (mem_sdiff.mp (hspare_eq ▸ mem_insert_self sp1 {sp2})).2
  have hsp2_not : sp2 ∉ colSet := (mem_sdiff.mp (hspare_eq ▸ mem_insert_of_mem (mem_singleton_self sp2))).2
  -- Assign each edge e = {vr a, vr b} ∈ E_bad (a ≠ b) its base K_5-matching index k = 3*(a + b) : Fin 5!
  -- Note: in Fin 5, 2 * (3 * (a + b)) = a + b, so k ≠ a and k ≠ b!
  have hK5_idx : ∀ a b : Fin 5, a ≠ b →
      let k : Fin 5 := 3 * (a + b)
      k ≠ a ∧ k ≠ b ∧ a + b = 2 * k := fun a b hab => fin5_k5_idx a b hab
  -- Assign each u ∈ R1 to sp1 or sp2 (injectively, since |R1| ≤ 2)!
  have hsp_R1 : ∃ f : Fin 13 → Fin 7,
      (∀ u ∈ R1, f u = sp1 ∨ f u = sp2) ∧
      (∀ u ∈ R1, ∀ w ∈ R1, f u = f w → u = w) := by
    by_cases hle1 : R1.card ≤ 1
    · refine ⟨fun _ => sp1, fun _ _ => Or.inl rfl, fun u hu w hw _ => card_le_one.mp hle1 _ hu _ hw⟩
    · have h2 : R1.card = 2 := by omega
      obtain ⟨u1, u2, hu12, hR1_eq⟩ := card_eq_two.mp h2
      refine ⟨fun x => if x = u1 then sp1 else sp2, ?_, ?_⟩
      · intro u _; by_cases hu : u = u1 <;> simp [hu]
      · intro u hu w hw heq
        rw [hR1_eq] at hu hw; simp only [mem_insert, mem_singleton] at hu hw
        rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
        · rfl
        · simp [hu12.symm] at heq; exact absurd heq hsp12
        · simp [hu12.symm] at heq; exact absurd heq.symm hsp12
        · rfl
  obtain ⟨spOf, hspOf_mem, hspOf_inj⟩ := hsp_R1
  -- For each edge e ∈ E_bad, define its assigned color `ecol e : Fin 7`:
  -- Let k(e) be the unique k : Fin 5 such that e ⊆ R \ {vr k} and e = {vr a, vr b} with a + b = 2k.
  -- If `∀ A : ↑L3, c3 A = cR k → Disjoint A.1 e`, put `e` in `cR k`.
  -- Otherwise, `e` has a unique endpoint `u ∈ R1` (whose unique 3-block has color `cR k`), and we put `e` in `spOf u`!
  have he_k : ∀ e ∈ E_bad, ∃ k : Fin 5, ∃ a b : Fin 5,
      a ≠ b ∧ e = {vr a, vr b} ∧ k ≠ a ∧ k ≠ b ∧ a + b = 2 * k := by
    intro e he
    obtain ⟨he2, heR, _, _⟩ := mem_filter.mp he
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_filter.mp he2).2
    let a := eR.symm ⟨x, heR (by simp)⟩
    let b := eR.symm ⟨y, heR (by simp)⟩
    have hab : a ≠ b := fun h => hxy (congrArg Subtype.val (eR.symm.injective h))
    have hx_eq : vr a = x := congrArg Subtype.val (eR.apply_symm_apply ⟨x, heR (by simp)⟩)
    have hy_eq : vr b = y := congrArg Subtype.val (eR.apply_symm_apply ⟨y, heR (by simp)⟩)
    have hk := hK5_idx a b hab
    exact ⟨3 * (a + b), a, b, hab, by rw [hx_eq, hy_eq], hk.1, hk.2.1, hk.2.2⟩
  choose kOf aOf bOf habOf heqOf hkaOf hkbOf hsumOf using he_k
  -- Crucial helper: if e ∈ E_bad is NOT disjoint from some block A in color cR (kOf e he),
  -- then A is a 3-block containing a UNIQUE endpoint u ∈ e ∩ R1, and A is the UNIQUE 3-block containing u!
  have hkick_R1 : ∀ e (he : e ∈ E_bad),
      (∃ A : ↑L3, c3 A = cR (kOf e he) ∧ ¬ Disjoint A.1 e) →
      ∃ u ∈ e, u ∈ R1 ∧ (∀ A : ↑L3, u ∈ A.1 → A.1.card = 3 → c3 A = cR (kOf e he)) := by
    intro e he ⟨A, hAc, hnd⟩
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨u, huA, hue⟩ := hnd
    have huR : u ∈ R := (mem_filter.mp he).2.1 hue
    have hA_ne_4 : A.1.card ≠ 4 := by
      intro h4
      have hAeq : A.1 = b4 (vr (kOf e he)) (hvr_mem (kOf e he)) := h4blk_in_col4 _ _ A h4 hAc
      have hu_eq : u = vr (kOf e he) := hb4_inj u huR (vr (kOf e he)) (hvr_mem (kOf e he))
        ((hb4_uniq u huR A.1 (mem_filter.mp A.2).1 h4 huA).symm.trans hAeq)
      rw [heqOf e he] at hue; simp only [mem_insert, mem_singleton] at hue
      rcases hue with rfl | rfl
      · exact hkaOf e he (hvr_inj hu_eq.symm)
      · exact hkbOf e he (hvr_inj hu_eq.symm)
    have hA3 : A.1.card = 3 := by
      have := hb4 A.1 (mem_filter.mp A.2).1; have := (mem_filter.mp A.2).2; omega
    have hud3_le1 : (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1 := (mem_filter.mp he).2.2.1 u hue
    have hud3_pos : 0 < (L.filter fun b => b.card = 3 ∧ u ∈ b).card :=
      card_pos.mpr ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA3, huA⟩⟩
    have hud3_eq1 : (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 1 := by omega
    refine ⟨u, hue, mem_filter.mpr ⟨huR, hud3_eq1⟩, fun B huB hB3 => ?_⟩
    have hBeq : B.1 = A.1 := card_le_one.mp (by omega : (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1)
      _ (mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB3, huB⟩)
      _ (mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA3, huA⟩)
    exact (congrArg c3 (Subtype.ext hBeq)).trans hAc
  let ecol : ∀ e ∈ E_bad, Fin 7 := fun e he =>
    if h : ∃ A : ↑L3, c3 A = cR (kOf e he) ∧ ¬ Disjoint A.1 e
    then spOf (hkick_R1 e he h).choose
    else cR (kOf e he)
  let N : Fin 7 → Finset Block13 := fun c => E_bad.attach.filter (fun e => ecol e.1 e.2 = c) |>.image Subtype.val
  refine ⟨N, ?_, ?_, ?_, ?_, ?_⟩
  · intro c e he; obtain ⟨x, _, rfl⟩ := mem_image.mp he; exact hE_sub x.2
  · -- Matching property per color c!
    intro c e₁ he₁ e₂ he₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp he₁
    obtain ⟨x₂, hx₂, rfl⟩ := mem_image.mp he₂
    have hc1 : ecol x₁.1 x₁.2 = c := (mem_filter.mp hx₁).2
    have hc2 : ecol x₂.1 x₂.2 = c := (mem_filter.mp hx₂).2
    have heq_c : ecol x₁.1 x₁.2 = ecol x₂.1 x₂.2 := hc1.trans hc2.symm
    dsimp only [ecol] at heq_c
    by_cases h1 : ∃ A : ↑L3, c3 A = cR (kOf x₁.1 x₁.2) ∧ ¬ Disjoint A.1 x₁.1 <;>
    by_cases h2 : ∃ A : ↑L3, c3 A = cR (kOf x₂.1 x₂.2) ∧ ¬ Disjoint A.1 x₂.1 <;>
    simp only [h1, h2, ↓reduceDIte] at heq_c
    · -- Both kicked to spare colors! Since spOf is injective on R1, they have the SAME R1 vertex u,
      -- hence the SAME unique 3-block color cR (k1) = cR (k2) -> k1 = k2 -> SAME edge in M k -> contradiction!
      obtain ⟨hu1e, hu1R1, hu1_3⟩ := (hkick_R1 x₁.1 x₁.2 h1).choose_spec
      obtain ⟨hu2e, hu2R1, hu2_3⟩ := (hkick_R1 x₂.1 x₂.2 h2).choose_spec
      set u1 := (hkick_R1 x₁.1 x₁.2 h1).choose
      set u2 := (hkick_R1 x₂.1 x₂.2 h2).choose
      have hu_eq : u1 = u2 := hspOf_inj u1 hu1R1 u2 hu2R1 heq_c
      rw [← hu_eq] at hu2e hu2R1 hu2_3
      -- Get the unique 3-block of u1 -> cR (k1) = cR (k2) -> k1 = k2!
      have hpos : 0 < (L.filter fun b => b.card = 3 ∧ u1 ∈ b).card := by rw [(mem_filter.mp hu1R1).2]; omega
      obtain ⟨B, hB⟩ := card_pos.mp hpos
      have hBL := (mem_filter.mp hB).1; have hB3 := (mem_filter.mp hB).2.1; have huB := (mem_filter.mp hB).2.2
      let B' : ↑L3 := ⟨B, mem_filter.mpr ⟨hBL, by omega⟩⟩
      have hk_eq : kOf x₁.1 x₁.2 = kOf x₂.1 x₂.2 :=
        hcR_inj ((hu1_3 B' huB hB3).symm.trans (hu2_3 B' huB hB3))
      -- Now both x₁.1 and x₂.1 contain u1 and belong to M (kOf x₁.1 x₁.2) -> x₁.1 = x₂.1!
      exfalso; apply hne
      rw [heqOf x₁.1 x₁.2] at hu1e; rw [heqOf x₂.1 x₂.2] at hu2e
      simp only [mem_insert, mem_singleton] at hu1e hu2e
      have hs1 := hsumOf x₁.1 x₁.2; have hs2 := hsumOf x₂.1 x₂.2
      rw [← hk_eq] at hs2
      rw [heqOf x₁.1 x₁.2, heqOf x₂.1 x₂.2]
      rcases hu1e with h1' | h1' <;> rcases hu2e with h2' | h2'
      · have ha : aOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 := hvr_inj (h1'.symm.trans h2')
        have hb : bOf x₁.1 x₁.2 = bOf x₂.1 x₂.2 := by
          have : aOf x₁.1 x₁.2 + bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 + bOf x₂.1 x₂.2 := hs1.trans hs2.symm
          rw [ha] at this; exact add_left_cancel this
        rw [ha, hb]
      · have ha : aOf x₁.1 x₁.2 = bOf x₂.1 x₂.2 := hvr_inj (h1'.symm.trans h2')
        have hb : bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 := by
          have : aOf x₁.1 x₁.2 + bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 + bOf x₂.1 x₂.2 := hs1.trans hs2.symm
          rw [ha, add_comm (aOf x₂.1 x₂.2)] at this; exact add_left_cancel this
        rw [ha, hb, pair_comm]
      · have ha : bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 := hvr_inj (h1'.symm.trans h2')
        have hb : aOf x₁.1 x₁.2 = bOf x₂.1 x₂.2 := by
          have : aOf x₁.1 x₁.2 + bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 + bOf x₂.1 x₂.2 := hs1.trans hs2.symm
          rw [ha, add_comm (aOf x₁.1 x₁.2)] at this; exact add_left_cancel this
        rw [ha, hb, pair_comm]
      · have hb : bOf x₁.1 x₁.2 = bOf x₂.1 x₂.2 := hvr_inj (h1'.symm.trans h2')
        have ha : aOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 := by
          have : aOf x₁.1 x₁.2 + bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 + bOf x₂.1 x₂.2 := hs1.trans hs2.symm
          rw [hb] at this; exact add_right_cancel this
        rw [ha, hb]
    · exfalso
      have hmem : spOf (hkick_R1 x₁.1 x₁.2 h1).choose ∈ colSet :=
        heq_c ▸ mem_image.mpr ⟨kOf x₂.1 x₂.2, mem_univ _, rfl⟩
      rcases hspOf_mem _ (hkick_R1 x₁.1 x₁.2 h1).choose_spec.2.1 with hsp | hsp
      · exact hsp1_not (hsp ▸ hmem)
      · exact hsp2_not (hsp ▸ hmem)
    · exfalso
      have hmem : spOf (hkick_R1 x₂.1 x₂.2 h2).choose ∈ colSet :=
        heq_c.symm ▸ mem_image.mpr ⟨kOf x₁.1 x₁.2, mem_univ _, rfl⟩
      rcases hspOf_mem _ (hkick_R1 x₂.1 x₂.2 h2).choose_spec.2.1 with hsp | hsp
      · exact hsp1_not (hsp ▸ hmem)
      · exact hsp2_not (hsp ▸ hmem)
    · -- Both in cR (k1) = cR (k2) -> k1 = k2 -> distinct edges in M k are disjoint!
      have hk_eq : kOf x₁.1 x₁.2 = kOf x₂.1 x₂.2 := hcR_inj heq_c
      rw [Finset.disjoint_left]; intro z hz1 hz2
      apply hne
      rw [heqOf x₁.1 x₁.2] at hz1; rw [heqOf x₂.1 x₂.2] at hz2
      simp only [mem_insert, mem_singleton] at hz1 hz2
      have hs1 := hsumOf x₁.1 x₁.2; have hs2 := hsumOf x₂.1 x₂.2
      rw [← hk_eq] at hs2
      rw [heqOf x₁.1 x₁.2, heqOf x₂.1 x₂.2]
      rcases hz1 with h1' | h1' <;> rcases hz2 with h2' | h2'
      · have ha : aOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 := hvr_inj (h1'.symm.trans h2')
        have hb : bOf x₁.1 x₁.2 = bOf x₂.1 x₂.2 := by
          have : aOf x₁.1 x₁.2 + bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 + bOf x₂.1 x₂.2 := hs1.trans hs2.symm
          rw [ha] at this; exact add_left_cancel this
        rw [ha, hb]
      · have ha : aOf x₁.1 x₁.2 = bOf x₂.1 x₂.2 := hvr_inj (h1'.symm.trans h2')
        have hb : bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 := by
          have : aOf x₁.1 x₁.2 + bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 + bOf x₂.1 x₂.2 := hs1.trans hs2.symm
          rw [ha, add_comm (aOf x₂.1 x₂.2)] at this; exact add_left_cancel this
        rw [ha, hb, pair_comm]
      · have ha : bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 := hvr_inj (h1'.symm.trans h2')
        have hb : aOf x₁.1 x₁.2 = bOf x₂.1 x₂.2 := by
          have : aOf x₁.1 x₁.2 + bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 + bOf x₂.1 x₂.2 := hs1.trans hs2.symm
          rw [ha, add_comm (aOf x₁.1 x₁.2)] at this; exact add_left_cancel this
        rw [ha, hb, pair_comm]
      · have hb : bOf x₁.1 x₁.2 = bOf x₂.1 x₂.2 := hvr_inj (h1'.symm.trans h2')
        have ha : aOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 := by
          have : aOf x₁.1 x₁.2 + bOf x₁.1 x₁.2 = aOf x₂.1 x₂.2 + bOf x₂.1 x₂.2 := hs1.trans hs2.symm
          rw [hb] at this; exact add_right_cancel this
        rw [ha, hb]
  · -- Disjointness from blocks A in color c3 A!
    intro A e he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    have hc : ecol x.1 x.2 = c3 A := (mem_filter.mp hx).2
    dsimp only [ecol] at hc
    split_ifs at hc with hkick
    · -- e was put in spOf u (which is sp1 or sp2, NOT in colSet)!
      obtain ⟨hue, huR1, hu_3⟩ := (hkick_R1 x.1 x.2 hkick).choose_spec
      set u := (hkick_R1 x.1 x.2 hkick).choose
      have hsp_not : c3 A ∉ colSet := by
        rw [← hc]
        rcases hspOf_mem u huR1 with hsp | hsp
        · exact hsp ▸ hsp1_not
        · exact hsp ▸ hsp2_not
      rw [Finset.disjoint_right]; intro z hzx hzA
      have hzR : z ∈ R := (mem_filter.mp x.2).2.1 hzx
      have hAL := (mem_filter.mp A.2).1; have hA3 := (mem_filter.mp A.2).2; have hA4 := hb4 A.1 hAL
      by_cases h4 : A.1.card = 4
      · -- Unique 4-block of z has color col4 z ∈ colSet!
        have hAeq := hb4_uniq z hzR A.1 hAL h4 hzA
        have hcA_eq : c3 A = col4 z hzR := congrArg c3 (Subtype.ext hAeq)
        let kz := eR.symm ⟨z, hzR⟩
        have hkz_eq : vr kz = z := congrArg Subtype.val (eR.apply_symm_apply ⟨z, hzR⟩)
        apply hsp_not; rw [hcA_eq]
        refine mem_image.mpr ⟨kz, mem_univ _, ?_⟩
        dsimp only [cR]; congr 1
      · -- A is a 3-block containing z ∈ x.1!
        have hA3' : A.1.card = 3 := by omega
        have hzd3_pos : 0 < (L.filter fun b => b.card = 3 ∧ z ∈ b).card :=
          card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, hA3', hzA⟩⟩
        have hzd3_le1 := (mem_filter.mp x.2).2.2.1 z hzx
        -- Since x.1 ∈ E_bad has a d3=0 endpoint and u ∈ x.1 has d3=1, z MUST equal u!
        have hzu : z = u := by
          obtain ⟨w0, hw0x, hw0_d3⟩ := (mem_filter.mp x.2).2.2.2
          obtain ⟨p, q, hpq, hx_eq⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp x.2).1).2
          have hzx' : z ∈ ({p, q} : Block13) := hx_eq ▸ hzx
          have hue' : u ∈ ({p, q} : Block13) := hx_eq ▸ hue
          have hw0x' : w0 ∈ ({p, q} : Block13) := hx_eq ▸ hw0x
          simp only [mem_insert, mem_singleton] at hzx' hue' hw0x'
          have hu_d3 := (mem_filter.mp huR1).2
          rcases hzx' with hzp | hzq <;> rcases hue' with hup | huq <;> rcases hw0x' with hw0p | hw0q
          · exact hzp.trans hup.symm
          · exact hzp.trans hup.symm
          · rw [hzp, ← hw0p] at hzd3_pos; omega
          · rw [huq, ← hw0q] at hu_d3; omega
          · rw [hup, ← hw0p] at hu_d3; omega
          · rw [hzq, ← hw0q] at hzd3_pos; omega
          · exact hzq.trans huq.symm
          · exact hzq.trans huq.symm
        subst hzu
        have hcA_in : c3 A = cR (kOf x.1 x.2) := hu_3 A hzA hA3'
        exact hsp_not (hcA_in ▸ mem_image.mpr ⟨kOf x.1 x.2, mem_univ _, rfl⟩)
    · -- e was NOT kicked, so `¬ ∃ A, c3 A = cR k ∧ ¬ Disjoint A.1 e`!
      push Not at hkick
      exact hkick A hc.symm
  · -- Pairwise disjointness across colors!
    intro c₁ c₂ hne; rw [Finset.disjoint_left]; intro e he1 he2
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp he1
    obtain ⟨x₂, hx₂, heq⟩ := mem_image.mp he2
    have hx_eq : x₁ = x₂ := Subtype.ext heq.symm
    subst hx_eq
    exact hne ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)
  · -- Union equals E_bad!
    ext e; simp only [N, mem_biUnion, mem_univ, true_and, mem_image, mem_filter, mem_attach]
    constructor
    · rintro ⟨_, x, _, rfl⟩; exact x.2
    · intro he; exact ⟨ecol e he, ⟨e, he⟩, rfl, rfl⟩

/-- Direct, zero-`decide` `E_bad` 7-coloring! -/
private lemma exists_ebad_coloring (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (R : Finset (Fin 13))
    (hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hR_le5 : R.card ≤ 5)
    (hR5_W1 : R.card = 5 →
      6 ≤ (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card) :
    let E_bad := (L.filter fun e => e.card = 2).filter fun e =>
      e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
        (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0)
    ∃ N_base : Fin 7 → Finset Block13,
      (∀ c, N_base c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A, ∀ e ∈ N_base (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      Finset.univ.biUnion N_base = E_bad := by
  by_cases hR4 : R.card ≤ 4
  · exact ebad_col_le4 L hb4 c3 R hR_W1 hR4
  · have hR5 : R.card = 5 := by omega
    have hW1_ge6 := hR5_W1 hR5
    have hmag : 6 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
        2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card +
        2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card +
        16 * 6 = 78 + ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ∧
        ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 6 * (6 - 1) := by
      have hm := magic_w0_w1_bound L hsize hlin hcov hb4
      rw [hn4] at hm; convert hm using 2
    have hc2_eq : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 30 := by omega
    have hW0_eq0 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0 := by omega
    have hW1_eq6 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = 6 := by omega
    have hall_inter : ∀ a ∈ L.filter fun b => b.card = 4, ∀ b ∈ L.filter fun b => b.card = 4,
        a ≠ b → (a ∩ b).Nonempty := all_L4_inter_of_c2_eq L (by rw [hn4]; convert hc2_eq)
    have hw1_le1 : ∀ b ∈ L.filter fun b => b.card = 4,
        (b.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1).card ≤ 1 := by
      convert w1_per_4block_le_1_of_n4_6_c2_30 L hsize hlin hcov hb4 hn4 (by convert hc2_eq)
        (by convert hW0_eq0) (by convert hW1_eq6)
    by_cases hR0_le1 : (R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card ≤ 1
    · exact ebad_col_r5_r0_le1 L hb4 c3 hc3 R hR_W1 hR5 hall_inter hw1_le1 hR0_le1
    · by_cases hR0_eq2 : (R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card = 2
      · exact ebad_col_r5_r0_eq2 L hb4 c3 hc3 R hR_W1 hR5 hall_inter hw1_le1 hR0_eq2
      · exact ebad_col_r5_r0_ge3 L hb4 c3 hc3 R hR_W1 hR5 hall_inter hw1_le1 (by omega)
end

section
open Finset E19H43Core
open scoped Classical

/-
# Elementary graph bounds for `n = 13`, `n_4 = 6`, `|W_0| ≤ 1`, `∃ 7-coloring`
-/

/-- If `n_4 = 6` and `dp_budget = 6 - 3*W_0 - W_1 ≤ 2` (i.e. `3*W_0 + W_1 ≥ 4`),
then every 4-block contains at most 2 vertices of `W_1`. -/
private lemma w1_per_4block_le_2_of_dp_le_2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hdp : 4 ≤ 3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card) :
    ∀ a ∈ L.filter fun b => b.card = 4,
      (a.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≤ 2 := by
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  change 4 ≤ 3 * (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card +
      (Finset.univ.filter fun v : Fin 13 => d4 v = 1).card at hdp
  have hmag : 6 * (Finset.univ.filter fun v : Fin 13 => d4 v = 0).card +
      2 * (Finset.univ.filter fun v : Fin 13 => d4 v = 1).card +
      2 * (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card + 16 * 6 =
      78 + (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ∧
      (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 30 := by
    have hm := magic_w0_w1_bound L hsize hlin hcov hb4
    rw [hn4] at hm; convert hm using 2
  have hd4_le4 : ∀ v : Fin 13, d4 v ≤ 4 := fun v => by
    have h12 : (L.filter fun b => b.card = 2 ∧ v ∈ b).card + 3 * d4 v +
        2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 12 := by
      convert deg_eq_12_gen L hsize hlin hcov hb4 v
    omega
  intro a ha
  have haL : a ∈ L := (mem_filter.mp ha).1
  have ha4 : a.card = 4 := (mem_filter.mp ha).2
  by_contra hgt
  change ¬ (a.filter fun v => d4 v = 1).card ≤ 2 at hgt
  have hge3 : 3 ≤ (a.filter fun v => d4 v = 1).card := by omega
  let A2 := a.filter fun v => d4 v ≠ 1
  have hA2_le1 : A2.card ≤ 1 := by
    have hdisj : Disjoint (a.filter fun v => d4 v = 1) A2 :=
      Finset.disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hun : (a.filter fun v => d4 v = 1) ∪ A2 = a := by
      ext v; simp only [A2, mem_union, mem_filter]; tauto
    have := card_union_of_disjoint hdisj; rw [hun, ha4] at this; omega
  -- Every b ∈ L4.erase a intersecting a must meet a at some v ∈ A2!
  let I := (L4.erase a).filter fun b => (b ∩ a).Nonempty
  have hI_le : I.card ≤ ∑ v ∈ A2, (d4 v - 1) := by
    have hsub : I ⊆ A2.biUnion fun v => (L4.erase a).filter fun b => v ∈ b := by
      intro b hb
      obtain ⟨hba, ⟨v, hv⟩⟩ := mem_filter.mp hb
      obtain ⟨hne, hbL4⟩ := mem_erase.mp hba
      obtain ⟨hvb, hva⟩ := mem_inter.mp hv
      have hdv_ge2 : 2 ≤ d4 v := by
        have hsub2 : ({a, b} : Finset Block13) ⊆ L.filter fun x => x.card = 4 ∧ v ∈ x := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨haL, ha4, hva⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp hbL4).1, (mem_filter.mp hbL4).2, hvb⟩
        exact (card_pair hne.symm) ▸ card_le_card hsub2
      exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hva, by omega⟩, mem_filter.mpr ⟨hba, hvb⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    refine h1.trans (le_of_eq (sum_congr rfl fun v hv => ?_))
    have heq : (L4.erase a).filter (fun b => v ∈ b) = (L.filter fun b => b.card = 4 ∧ v ∈ b).erase a := by
      ext b; simp only [L4, mem_filter, mem_erase]; tauto
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨haL, ha4, (mem_filter.mp hv).1⟩)]
  -- Disjoint 4-blocks from a: each gives 2 ordered disjoint pairs in L4.offDiag!
  let D := L4.offDiag.filter fun p => Disjoint p.1 p.2
  have hD_card : D.card + (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 30 := by
    have hdisj : Disjoint D (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact absurd (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp h1).2)
        (nonempty_iff_ne_empty.mp (mem_filter.mp h2).2)
    have hun : D ∪ (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) = L4.offDiag := by
      ext p; simp only [D, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hd : Disjoint p.1 p.2
        · exact Or.inl ⟨h, hd⟩
        · exact Or.inr ⟨h, by rw [Finset.not_disjoint_iff] at hd; obtain ⟨x, h1, h2⟩ := hd; exact ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩⟩
    have hoff : L4.offDiag.card = 30 := by rw [offDiag_card, hn4]
    rw [← card_union_of_disjoint hdisj, hun, hoff]
  let Da := (L4.erase a).filter fun b => Disjoint b a
  have hDa_card : Da.card + I.card = 5 := by
    have hdisj : Disjoint Da I := by
      rw [Finset.disjoint_left]; intro b h1 h2
      exact absurd (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp h1).2)
        (nonempty_iff_ne_empty.mp (mem_filter.mp h2).2)
    have hun : Da ∪ I = L4.erase a := by
      ext b; simp only [Da, I, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hd : Disjoint b a
        · exact Or.inl ⟨h, hd⟩
        · exact Or.inr ⟨h, by rw [Finset.not_disjoint_iff] at hd; obtain ⟨x, h1, h2⟩ := hd; exact ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩⟩
    have hcard : (L4.erase a).card = 5 := by rw [card_erase_of_mem ha, hn4]
    rw [← card_union_of_disjoint hdisj, hun, hcard]
  have h2Da_le_D : 2 * Da.card ≤ D.card := by
    let P1 := Da.image fun b => (b, a)
    let P2 := Da.image fun b => (a, b)
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      obtain ⟨b1, hb1, rfl⟩ := mem_image.mp h1
      obtain ⟨b2, _, heq⟩ := mem_image.mp h2
      exact (mem_erase.mp (mem_filter.mp hb1).1).1 (Prod.mk.inj heq).1.symm
    have hsub : P1 ∪ P2 ⊆ D := by
      refine union_subset ?_ ?_
      · intro p hp; obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        obtain ⟨hba, hdisj⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_erase.mp hba).2, ha, (mem_erase.mp hba).1⟩, hdisj⟩
      · intro p hp; obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
        obtain ⟨hba, hdisj⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha, (mem_erase.mp hba).2, (mem_erase.mp hba).1.symm⟩, hdisj.symm⟩
    have h1 : P1.card = Da.card := card_image_of_injective _ fun x y h => (Prod.mk.inj h).1
    have h2 : P2.card = Da.card := card_image_of_injective _ fun x y h => (Prod.mk.inj h).2
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, h1, h2] at hle; omega
  -- Now split on A2 = ∅ vs A2 = {u}:
  by_cases hA2_0 : A2.card = 0
  · rw [card_eq_zero.mp hA2_0, sum_empty] at hI_le
    omega
  · have hA2_1 : A2.card = 1 := by omega
    obtain ⟨u, huA2⟩ := card_eq_one.mp hA2_1
    rw [huA2, sum_singleton] at hI_le
    have hdu4 := hd4_le4 u
    by_cases hu4 : d4 u = 4
    · have hW4_pos : 1 ≤ (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card :=
        card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, hu4⟩⟩
      omega
    · omega

/-- Shared-4-block pair bounds inside `R ⊆ W_1`:
- Every vertex `v ∈ R` shares its unique 4-block with at most `sh_v` other vertices of `R`
  (`0` if `dp_budget = 0 ∨ |R| ≤ 1`, else `1`).
- The total number of unordered pairs `{x, y} ⊆ R` sharing a 4-block is at most `m_sh_max`
  (`0` if `dp_budget = 0 ∨ |R| ≤ 1`, `1` if `|R| ≤ 3`, `2` if `|R| = 4`). -/
private lemma shared_4block_bounds_in_R (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (R : Finset (Fin 13))
    (hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hR_le5 : R.card ≤ 5)
    (hR5_dp0 : R.card = 5 →
      3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = 6)
    (hR_dp : 3 ≤ R.card →
      4 ≤ 3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card) :
    let W0 := (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card
    let W1 := (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card
    let sh_v := if 3 * W0 + W1 = 6 ∨ R.card ≤ 1 then 0 else 1
    let m_sh_max := if 3 * W0 + W1 = 6 ∨ R.card ≤ 1 then 0 else if R.card ≤ 3 then 1 else 2
    (∀ b ∈ L.filter fun b => b.card = 4, (b ∩ R).card ≤ sh_v + 1) ∧
    (R.powersetCard 2 |>.filter fun p => ∃ b ∈ L, b.card = 4 ∧ p ⊆ b).card ≤ m_sh_max := by
  intro W0 W1 sh_v m_sh_max
  have hmag : 6 * W0 + 2 * W1 +
      2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card + 16 * 6 =
      78 + ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ∧
      ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 30 := by
    have hm := magic_w0_w1_bound L hsize hlin hcov hb4
    rw [hn4] at hm; convert hm using 2
  have hcap_bound : ∀ b ∈ L.filter fun b => b.card = 4, (b ∩ R).card ≤ sh_v + 1 := by
    intro b hb
    by_cases hR1 : R.card ≤ 1
    · have hsh : sh_v = 0 := by simp [sh_v, hR1]
      rw [hsh]; exact (card_le_card inter_subset_right).trans hR1
    · by_cases hdp0 : 3 * W0 + W1 = 6
      · have hsh : sh_v = 0 := by simp [sh_v, hdp0]
        rw [hsh]
        have hc2_eq : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 30 := by omega
        -- Check W0 = 0, W1 = 6 OR W0 = 1, W1 = 3!
        -- Actually in BOTH cases c2 = 30 and W4 = 0, wait: w1_per_4block_le_1_of_n4_6_c2_30 requires W0=0, W1=6!
        -- Wait: what if W0 = 1, W1 = 3 (dp_budget = 0, c2 = 30, W4 = 0)?
        -- In that case STILL sum_{v in b} (d4(v) - 1) = 5 and ∀ v, d4(v) ≤ 3 -> |b ∩ W1| ≤ 1!!
        have hW4_0 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 4).card = 0 := by omega
        have hd4_le3 : ∀ v : Fin 13, (L.filter fun a => a.card = 4 ∧ v ∈ a).card ≤ 3 := fun v => by
          have h12 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
              3 * (L.filter fun a => a.card = 4 ∧ v ∈ a).card +
              2 * (L.filter fun a => a.card = 3 ∧ v ∈ a).card = 12 := by
            convert deg_eq_12_gen L hsize hlin hcov hb4 v
          by_contra hgt
          have h4 : (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 4 := by omega
          have hpos : 0 < (Finset.univ.filter fun u : Fin 13 => (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 4).card :=
            card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4⟩⟩
          omega
        have hall := all_L4_inter_of_c2_eq L (by rw [hn4]; convert hc2_eq)
        have hbL := (mem_filter.mp hb).1; have hb4c := (mem_filter.mp hb).2
        let L4 := L.filter fun a => a.card = 4
        have hsum5 : ∑ v ∈ b, ((L.filter fun a => a.card = 4 ∧ v ∈ a).card - 1) = 5 := by
          have hdisj : (b : Set (Fin 13)).PairwiseDisjoint (fun v => (L4.erase b).filter fun a => v ∈ a) := by
            intro x hx y hy hxy; show Disjoint _ _
            rw [Finset.disjoint_left]; intro a hax hay
            have hne := (mem_erase.mp (mem_filter.mp hax).1).1
            have haL := (mem_filter.mp (mem_erase.mp (mem_filter.mp hax).1).2).1
            have h2 : 2 ≤ (a ∩ b).card := by
              have hsub : ({x, y} : Block13) ⊆ a ∩ b := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact mem_inter.mpr ⟨(mem_filter.mp hax).2, hx⟩
                · exact mem_inter.mpr ⟨(mem_filter.mp hay).2, hy⟩
              exact (card_pair hxy) ▸ card_le_card hsub
            have := hlin a haL b hbL hne; omega
          have hunion : b.biUnion (fun v => (L4.erase b).filter fun a => v ∈ a) = L4.erase b := by
            ext a; rw [mem_biUnion]; constructor
            · rintro ⟨_, _, ha⟩; exact (mem_filter.mp ha).1
            · intro ha; obtain ⟨hne, haL4⟩ := mem_erase.mp ha
              obtain ⟨v, hv⟩ := hall a haL4 b hb hne
              exact ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨ha, (mem_inter.mp hv).1⟩⟩
          have hc := card_biUnion hdisj
          rw [hunion, card_erase_of_mem hb] at hc
          have hterm : ∀ v ∈ b, ((L4.erase b).filter fun a => v ∈ a).card =
              (L.filter fun a => a.card = 4 ∧ v ∈ a).card - 1 := fun v hv => by
            have heq : (L4.erase b).filter (fun a => v ∈ a) = (L.filter fun a => a.card = 4 ∧ v ∈ a).erase b := by
              ext a; simp only [L4, mem_filter, mem_erase]; tauto
            rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hbL, hb4c, hv⟩)]
          rw [sum_congr rfl hterm] at hc
          have : L4.card = 6 := hn4
          omega
        have hsum_le : ∑ v ∈ b, ((L.filter fun a => a.card = 4 ∧ v ∈ a).card - 1) ≤ 2 * (b \ R).card := by
          have hsp : b = (b ∩ R) ∪ (b \ R) := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
          have hd : Disjoint (b ∩ R) (b \ R) := disjoint_sdiff_inter _ _ |>.symm
          have h0 : ∑ v ∈ b ∩ R, ((L.filter fun a => a.card = 4 ∧ v ∈ a).card - 1) = 0 :=
            sum_eq_zero fun v hv => by have := hR_W1 v (mem_inter.mp hv).2; omega
          have h2 : ∑ v ∈ b \ R, ((L.filter fun a => a.card = 4 ∧ v ∈ a).card - 1) ≤ 2 * (b \ R).card := by
            calc ∑ v ∈ b \ R, ((L.filter fun a => a.card = 4 ∧ v ∈ a).card - 1)
                ≤ ∑ _v ∈ b \ R, 2 := sum_le_sum fun v _ => by have := hd4_le3 v; omega
              _ = 2 * (b \ R).card := by rw [sum_const, smul_eq_mul, mul_comm]
          have htot : ∑ v ∈ b, ((L.filter fun a => a.card = 4 ∧ v ∈ a).card - 1) =
              ∑ v ∈ b ∩ R, ((L.filter fun a => a.card = 4 ∧ v ∈ a).card - 1) +
              ∑ v ∈ b \ R, ((L.filter fun a => a.card = 4 ∧ v ∈ a).card - 1) := by
            conv_lhs => rw [hsp]
            exact sum_union hd
          omega
        have hcs := card_sdiff_add_card_inter b R
        omega
      · have hsh : sh_v = 1 := by simp [sh_v, hR1, hdp0]
        rw [hsh]
        by_cases hR2 : R.card ≤ 2
        · exact (card_le_card inter_subset_right).trans hR2
        · have hdp4 : 4 ≤ 3 * W0 + W1 := hR_dp (by omega)
          have hsub_W1 : b ∩ R ⊆ b.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1 := fun v hv =>
            mem_filter.mpr ⟨(mem_inter.mp hv).1, hR_W1 v (mem_inter.mp hv).2⟩
          exact (card_le_card hsub_W1).trans (w1_per_4block_le_2_of_dp_le_2 L hsize hlin hcov hb4 hn4 hdp4 b hb)
  refine ⟨hcap_bound, ?_⟩
  -- Total shared pairs inside R: map each shared pair p ⊆ b to its unique 4-block b;
  -- since every v ∈ R has d4(v) = 1, the sets `b ∩ R` for `b ∈ L4` are pairwise disjoint subsets of R
  -- of size ≤ sh_v + 1!
  let S := R.powersetCard 2 |>.filter fun p => ∃ b ∈ L, b.card = 4 ∧ p ⊆ b
  let L4 := L.filter fun b => b.card = 4
  have hS_sub : S ⊆ L4.biUnion fun b => (b ∩ R).powersetCard 2 := by
    intro p hp
    obtain ⟨hp2, b, hbL, hb4c, hpb⟩ := mem_filter.mp hp
    obtain ⟨hpR, hpc2⟩ := mem_powersetCard.mp hp2
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbL, hb4c⟩,
      mem_powersetCard.mpr ⟨subset_inter hpb hpR, hpc2⟩⟩
  have hS_le : S.card ≤ ∑ b ∈ L4, ((b ∩ R).card).choose 2 := by
    calc S.card ≤ (L4.biUnion fun b => (b ∩ R).powersetCard 2).card := card_le_card hS_sub
      _ ≤ ∑ b ∈ L4, ((b ∩ R).powersetCard 2).card := card_biUnion_le
      _ = ∑ b ∈ L4, ((b ∩ R).card).choose 2 := sum_congr rfl fun b _ => card_powersetCard 2 _
  have hsum_cap : ∑ b ∈ L4, (b ∩ R).card = R.card := by
    have hdisj : (L4 : Set Block13).PairwiseDisjoint (fun b => b ∩ R) := by
      intro b₁ hb₁ b₂ hb₂ hne; show Disjoint _ _
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have h1 : b₁ ∈ L.filter fun a => a.card = 4 ∧ v ∈ a :=
        mem_filter.mpr ⟨(mem_filter.mp hb₁).1, (mem_filter.mp hb₁).2, (mem_inter.mp hv1).1⟩
      have h2 : b₂ ∈ L.filter fun a => a.card = 4 ∧ v ∈ a :=
        mem_filter.mpr ⟨(mem_filter.mp hb₂).1, (mem_filter.mp hb₂).2, (mem_inter.mp hv2).1⟩
      exact hne (card_le_one.mp (by rw [hR_W1 v (mem_inter.mp hv1).2]) _ h1 _ h2)
    have hun : L4.biUnion (fun b => b ∩ R) = R := by
      ext v; simp only [mem_biUnion, mem_inter]
      constructor
      · rintro ⟨_, _, _, hvR⟩; exact hvR
      · intro hvR
        have hpos : 0 < (L.filter fun a => a.card = 4 ∧ v ∈ a).card := by rw [hR_W1 v hvR]; omega
        obtain ⟨b, hb⟩ := card_pos.mp hpos
        exact ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩, (mem_filter.mp hb).2.2, hvR⟩
    rw [← card_biUnion hdisj, hun]
  by_cases h0 : 3 * W0 + W1 = 6 ∨ R.card ≤ 1
  · have hsh : sh_v = 0 := by simp [sh_v, h0]
    have hm : m_sh_max = 0 := by simp [m_sh_max, h0]
    rw [hm]
    have hzero : ∑ b ∈ L4, ((b ∩ R).card).choose 2 = 0 := sum_eq_zero fun b hb => by
      have hle1 : (b ∩ R).card ≤ 1 := by have := hcap_bound b hb; omega
      interval_cases (b ∩ R).card <;> simp
    change S.card ≤ 0; omega
  · have hsh : sh_v = 1 := by simp [sh_v, h0]
    have h2S : 2 * ∑ b ∈ L4, ((b ∩ R).card).choose 2 ≤ ∑ b ∈ L4, (b ∩ R).card := by
      rw [mul_sum]
      refine sum_le_sum fun b hb => ?_
      have hle2 : (b ∩ R).card ≤ 2 := by have := hcap_bound b hb; omega
      interval_cases (b ∩ R).card <;> simp
    have hR_le4 : R.card ≤ 4 := by
      by_contra hgt
      have hR5 : R.card = 5 := by omega
      exact h0 (Or.inl (hR5_dp0 hR5))
    dsimp only [m_sh_max]; simp only [h0, ↓reduceIte]
    change S.card ≤ _
    split_ifs <;> omega

/-- `d2_ge_d3zero_outside`: for any `z ∈ W_1` with unique 4-block `b_z`, and any set `S` of vertices
outside `b_z` with `d3(y) = 0`, every `{z, y}` (`y ∈ S`) is a 2-block in `L`, so `d2(z) ≥ |S|`. -/
private lemma d2_ge_d3zero_outside (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (z : Fin 13) (bz : Block13) (hbzL : bz ∈ L) (hbz4 : bz.card = 4) (hzbz : z ∈ bz)
    (hdz1 : (L.filter fun b => b.card = 4 ∧ z ∈ b).card = 1)
    (S : Finset (Fin 13))
    (hS : ∀ y ∈ S, y ∉ bz ∧ (L.filter fun b => b.card = 3 ∧ y ∈ b).card = 0) :
    S.card ≤ (L.filter fun e => e.card = 2 ∧ z ∈ e).card := by
  have hsub : S.image (fun y => ({z, y} : Block13)) ⊆ L.filter fun e => e.card = 2 ∧ z ∈ e := by
    intro e he
    obtain ⟨y, hyS, rfl⟩ := mem_image.mp he
    obtain ⟨hyn, hyd3⟩ := hS y hyS
    have hzy : z ≠ y := fun h => hyn (h ▸ hzbz)
    obtain ⟨b, hbL, hzb, hyb⟩ := hcov z y hzy
    have hb_ge2 := hsize b hbL; have hb_le4 := hb4 b hbL
    have hb_ne4 : b.card ≠ 4 := fun h4 => by
      have hbeq : b = bz := card_le_one.mp (by omega : (L.filter fun a => a.card = 4 ∧ z ∈ a).card ≤ 1)
        _ (mem_filter.mpr ⟨hbL, h4, hzb⟩) _ (mem_filter.mpr ⟨hbzL, hbz4, hzbz⟩)
      exact hyn (hbeq ▸ hyb)
    have hb_ne3 : b.card ≠ 3 := fun h3 => by
      have hpos : 0 < (L.filter fun a => a.card = 3 ∧ y ∈ a).card :=
        card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h3, hyb⟩⟩
      omega
    have hb2 : b.card = 2 := by omega
    have hbeq : b = {z, y} := by
      symm; refine eq_of_subset_of_card_le ?_ (by rw [hb2, card_pair hzy])
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact mem_filter.mpr ⟨hbeq ▸ hbL, card_pair hzy, mem_insert_self z {y}⟩
  have hinj : Set.InjOn (fun y => ({z, y} : Block13)) (S : Set (Fin 13)) := by
    intro y1 hy1 y2 hy2 heq
    dsimp only at heq
    have h1 : y1 ∈ ({z, y2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl
    · exact absurd hzbz (hS y1 hy1).1
    · rfl
  rw [← card_image_of_injOn hinj]
  exact card_le_card hsub

/-- `t0_pair_count_S`: counting 3-blocks by `|b ∩ P| ∈ {0, 1, 2, 3}` gives the linear system on
`(t0, t1, t2, t3)` with `3*t0 + t1 ≤ C(13 - |P|, 2) - (36 - 3*W1)` and `t2 + 3*t3 ≤ C(|P_pos|, 2)`. -/
private lemma t0_pair_count_S (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (P : Finset (Fin 13))
    (hP_def : ∀ v ∈ P, (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1) :
    let T := L.filter fun b => b.card = 3
    let W1_P := (P.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card
    let P_pos := P.filter fun v => 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let t0 := (T.filter fun b => (b ∩ P).card = 0).card
    let t1 := (T.filter fun b => (b ∩ P).card = 1).card
    let t2 := (T.filter fun b => (b ∩ P).card = 2).card
    let t3 := (T.filter fun b => (b ∩ P).card = 3).card
    t0 + t1 + t2 + t3 = T.card ∧
    t1 + 2 * t2 + 3 * t3 = ∑ v ∈ P, (L.filter fun b => b.card = 3 ∧ v ∈ b).card ∧
    3 * t0 + t1 + 36 ≤ (13 - P.card).choose 2 + 3 * W1_P ∧
    t2 + 3 * t3 ≤ P_pos.card.choose 2 ∧
    (∀ v ∈ P, (L.filter fun b => b.card = 3 ∧ v ∈ b).card + t0 ≤ T.card) ∧
    (∀ u ∈ P, ∀ w ∈ P, u ≠ w →
      (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ w ∈ b).card + t0 ≤ T.card + 1) := by
  intro T W1_P P_pos t0 t1 t2 t3
  let Tk := fun k => T.filter fun b => (b ∩ P).card = k
  have hdisj_T : ∀ i j : ℕ, i ≠ j → Disjoint (Tk i) (Tk j) := fun i j hij =>
    Finset.disjoint_left.mpr fun b h1 h2 => hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_part : T = Tk 0 ∪ Tk 1 ∪ Tk 2 ∪ Tk 3 := by
    ext b; simp only [Tk, mem_union, mem_filter]
    constructor
    · intro hb
      have hle3 : (b ∩ P).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [(mem_filter.mp hb).2])
      interval_cases h : (b ∩ P).card
      · exact Or.inl (Or.inl (Or.inl ⟨hb, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hb, rfl⟩))
      · exact Or.inl (Or.inr ⟨hb, rfl⟩)
      · exact Or.inr ⟨hb, rfl⟩
    · rintro (((⟨hb, _⟩ | ⟨hb, _⟩) | ⟨hb, _⟩) | ⟨hb, _⟩) <;> exact hb
  have h1 : t0 + t1 + t2 + t3 = T.card := by
    have hcard := congrArg Finset.card hT_part
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_T 0 3 (by omega), hdisj_T 1 3 (by omega)⟩, hdisj_T 2 3 (by omega)⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_T 0 2 (by omega), hdisj_T 1 2 (by omega)⟩),
        card_union_of_disjoint (hdisj_T 0 1 (by omega))] at hcard
    exact hcard.symm
  have h2 : t1 + 2 * t2 + 3 * t3 = ∑ v ∈ P, (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
    have hswap : ∑ v ∈ P, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = ∑ b ∈ T, (b ∩ P).card := by
      have hl : ∑ v ∈ P, (L.filter fun b => b.card = 3 ∧ v ∈ b).card =
          ∑ v ∈ P, ∑ b ∈ T, if v ∈ b then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [← card_filter]; congr 1; ext b; simp only [T, mem_filter]; tauto
      have hr : ∑ b ∈ T, (b ∩ P).card = ∑ b ∈ T, ∑ v ∈ P, if v ∈ b then 1 else 0 := by
        refine sum_congr rfl fun b _ => ?_
        rw [← card_filter]; congr 1; ext v; simp only [mem_inter, mem_filter]; tauto
      rw [hl, hr, sum_comm]
    rw [hswap, hT_part]
    rw [sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_T 0 3 (by omega), hdisj_T 1 3 (by omega)⟩, hdisj_T 2 3 (by omega)⟩),
        sum_union (disjoint_union_left.mpr ⟨hdisj_T 0 2 (by omega), hdisj_T 1 2 (by omega)⟩),
        sum_union (hdisj_T 0 1 (by omega))]
    have hs : ∀ k, ∑ b ∈ Tk k, (b ∩ P).card = k * (Tk k).card := fun k => by
      rw [sum_congr rfl (fun b hb => (mem_filter.mp hb).2), sum_const, smul_eq_mul, mul_comm]
    rw [hs 0, hs 1, hs 2, hs 3]; ring
  -- Pair counting inside S = univ \ P
  let S := Finset.univ \ P
  have hS_card : S.card = 13 - P.card := by
    rw [card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_fin]
  let L4 := L.filter fun b => b.card = 4
  have hdisj_43 : Disjoint L4 T := Finset.disjoint_left.mpr fun b h4 h3 => by
    have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hpair_S : ∑ b ∈ L4, (b ∩ S).card.choose 2 + ∑ b ∈ T, (b ∩ S).card.choose 2 ≤ S.card.choose 2 := by
    have hdisj_p : ((L4 ∪ T : Finset Block13) : Set Block13).PairwiseDisjoint (fun b => (b ∩ S).powersetCard 2) := by
      intro a ha b hb hab; show Disjoint _ _
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨hpa, hp2c⟩ := mem_powersetCard.mp hp1
      obtain ⟨hpb, _⟩ := mem_powersetCard.mp hp2
      have hsub : p ⊆ a ∩ b := subset_inter (hpa.trans inter_subset_left) (hpb.trans inter_subset_left)
      have haL : a ∈ L := by rcases mem_union.mp ha with h | h <;> exact (mem_filter.mp h).1
      have hbL : b ∈ L := by rcases mem_union.mp hb with h | h <;> exact (mem_filter.mp h).1
      have h1 := hlin a haL b hbL hab
      have h2 := card_le_card hsub
      omega
    have hsub : ((L4 ∪ T).biUnion fun b => (b ∩ S).powersetCard 2) ⊆ S.powersetCard 2 :=
      biUnion_subset.mpr fun b _ p hp =>
        mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans inter_subset_right, (mem_powersetCard.mp hp).2⟩
    have hle := card_le_card hsub
    rw [card_biUnion hdisj_p, sum_union hdisj_43, card_powersetCard] at hle
    have hcongr : ∀ F : Finset Block13, ∑ b ∈ F, ((b ∩ S).powersetCard 2).card = ∑ b ∈ F, (b ∩ S).card.choose 2 :=
      fun F => sum_congr rfl fun b _ => card_powersetCard 2 _
    rw [hcongr L4, hcongr T] at hle
    exact hle
  -- Bound ∑_{b ∈ L4} C(|b ∩ S|, 2) + 3*W1_P ≥ 36:
  have hL4_S : 36 ≤ ∑ b ∈ L4, (b ∩ S).card.choose 2 + 3 * W1_P := by
    have hsum_P4 : ∑ b ∈ L4, (b ∩ P).card = W1_P := by
      have hswap : ∑ b ∈ L4, (b ∩ P).card = ∑ v ∈ P, (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by
        have hl : ∑ b ∈ L4, (b ∩ P).card = ∑ b ∈ L4, ∑ v ∈ P, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun b _ => by rw [← card_filter]; congr 1; ext v; simp only [mem_inter, mem_filter]; tauto
        have hr : ∑ v ∈ P, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = ∑ v ∈ P, ∑ b ∈ L4, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun v _ => by rw [← card_filter]; congr 1; ext b; simp only [L4, mem_filter]; tauto
        rw [hl, hr, sum_comm]
      rw [hswap]
      have hterm : ∀ v ∈ P, (L.filter fun b => b.card = 4 ∧ v ∈ b).card =
          if (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 then 1 else 0 := fun v hv => by
        have := hP_def v hv; split_ifs <;> omega
      rw [sum_congr rfl hterm, sum_boole]; rfl
    have hper : ∀ b ∈ L4, 6 ≤ (b ∩ S).card.choose 2 + 3 * (b ∩ P).card := fun b hb => by
      have hb4c : b.card = 4 := (mem_filter.mp hb).2
      have hpart : (b ∩ S).card + (b ∩ P).card = 4 := by
        have hd : Disjoint (b ∩ S) (b ∩ P) := Finset.disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        have hu : (b ∩ S) ∪ (b ∩ P) = b := by
          ext x; simp only [S, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
        rw [← card_union_of_disjoint hd, hu, hb4c]
      have hle4 : (b ∩ P).card ≤ 4 := by omega
      interval_cases (b ∩ P).card
      · have hs : (b ∩ S).card = 4 := by omega
        rw [hs]; decide
      · have hs : (b ∩ S).card = 3 := by omega
        rw [hs]; decide
      · have hs : (b ∩ S).card = 2 := by omega
        rw [hs]; decide
      · have hs : (b ∩ S).card = 1 := by omega
        rw [hs]; decide
      · have hs : (b ∩ S).card = 0 := by omega
        rw [hs]; decide
    have hsum6 := sum_le_sum hper
    rw [sum_const, hn4, sum_add_distrib, ← mul_sum, hsum_P4] at hsum6
    simpa using hsum6
  -- Bound ∑_{b ∈ T} C(|b ∩ S|, 2) ≥ 3*t0 + t1:
  have hT_S : 3 * t0 + t1 ≤ ∑ b ∈ T, (b ∩ S).card.choose 2 := by
    have hsub : Tk 0 ∪ Tk 1 ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
    have hle := sum_le_sum_of_subset hsub (f := fun b => (b ∩ S).card.choose 2)
    rw [sum_union (hdisj_T 0 1 (by omega))] at hle
    have h0 : ∑ b ∈ Tk 0, (b ∩ S).card.choose 2 = 3 * t0 := by
      have ht : ∀ b ∈ Tk 0, (b ∩ S).card.choose 2 = 3 := fun b hb => by
        have hb3 := (mem_filter.mp (mem_filter.mp hb).1).2
        have hbp := (mem_filter.mp hb).2
        have hpart : (b ∩ S).card + (b ∩ P).card = 3 := by
          have hd : Disjoint (b ∩ S) (b ∩ P) := Finset.disjoint_left.mpr fun x h1 h2 =>
            (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
          have hu : (b ∩ S) ∪ (b ∩ P) = b := by
            ext x; simp only [S, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          rw [← card_union_of_disjoint hd, hu, hb3]
        have hs : (b ∩ S).card = 3 := by omega
        rw [hs]; decide
      rw [sum_congr rfl ht, sum_const, smul_eq_mul, mul_comm]
    have h1' : ∑ b ∈ Tk 1, (b ∩ S).card.choose 2 = t1 := by
      have ht : ∀ b ∈ Tk 1, (b ∩ S).card.choose 2 = 1 := fun b hb => by
        have hb3 := (mem_filter.mp (mem_filter.mp hb).1).2
        have hbp := (mem_filter.mp hb).2
        have hpart : (b ∩ S).card + (b ∩ P).card = 3 := by
          have hd : Disjoint (b ∩ S) (b ∩ P) := Finset.disjoint_left.mpr fun x h1 h2 =>
            (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
          have hu : (b ∩ S) ∪ (b ∩ P) = b := by
            ext x; simp only [S, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          rw [← card_union_of_disjoint hd, hu, hb3]
        have hs : (b ∩ S).card = 2 := by omega
        rw [hs]; decide
      rw [sum_congr rfl ht, sum_const, smul_eq_mul, mul_one]
    rw [h0, h1'] at hle; exact hle
  have h3 : 3 * t0 + t1 + 36 ≤ (13 - P.card).choose 2 + 3 * W1_P := by
    rw [hS_card] at hpair_S; omega
  -- Pair counting inside P_pos for t2 + 3*t3 ≤ C(|P_pos|, 2):
  have h4 : t2 + 3 * t3 ≤ P_pos.card.choose 2 := by
    have hdisj_p : ((Tk 2 ∪ Tk 3 : Finset Block13) : Set Block13).PairwiseDisjoint (fun b => (b ∩ P_pos).powersetCard 2) := by
      intro a ha b hb hab; show Disjoint _ _
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨hpa, hp2c⟩ := mem_powersetCard.mp hp1
      obtain ⟨hpb, _⟩ := mem_powersetCard.mp hp2
      have hsub : p ⊆ a ∩ b := subset_inter (hpa.trans inter_subset_left) (hpb.trans inter_subset_left)
      have haL : a ∈ L := by rcases mem_union.mp ha with h | h <;> exact (mem_filter.mp (mem_filter.mp h).1).1
      have hbL : b ∈ L := by rcases mem_union.mp hb with h | h <;> exact (mem_filter.mp (mem_filter.mp h).1).1
      have := hlin a haL b hbL hab; have := card_le_card hsub; omega
    have hsub : ((Tk 2 ∪ Tk 3).biUnion fun b => (b ∩ P_pos).powersetCard 2) ⊆ P_pos.powersetCard 2 :=
      biUnion_subset.mpr fun b _ p hp =>
        mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans inter_subset_right, (mem_powersetCard.mp hp).2⟩
    have hle := card_le_card hsub
    rw [card_biUnion hdisj_p, sum_union (hdisj_T 2 3 (by omega)), card_powersetCard] at hle
    have hcap_eq : ∀ b ∈ T, b ∩ P_pos = b ∩ P := fun b hb => by
      ext v; simp only [P_pos, mem_inter, mem_filter]
      exact ⟨fun ⟨hvb, hvP, _⟩ => ⟨hvb, hvP⟩, fun ⟨hvb, hvP⟩ =>
        ⟨hvb, hvP, card_pos.mpr ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hvb⟩⟩⟩⟩
    have hs2 : ∑ b ∈ Tk 2, ((b ∩ P_pos).powersetCard 2).card = t2 := by
      have ht : ∀ b ∈ Tk 2, ((b ∩ P_pos).powersetCard 2).card = 1 := fun b hb => by
        rw [card_powersetCard, hcap_eq b (mem_filter.mp hb).1, (mem_filter.mp hb).2]; decide
      rw [sum_congr rfl ht, sum_const, smul_eq_mul, mul_one]
    have hs3 : ∑ b ∈ Tk 3, ((b ∩ P_pos).powersetCard 2).card = 3 * t3 := by
      have ht : ∀ b ∈ Tk 3, ((b ∩ P_pos).powersetCard 2).card = 3 := fun b hb => by
        rw [card_powersetCard, hcap_eq b (mem_filter.mp hb).1, (mem_filter.mp hb).2]; decide
      rw [sum_congr rfl ht, sum_const, smul_eq_mul, mul_comm]
    omega
  -- d3(v) + t0 ≤ T.card for v ∈ P:
  have h5 : ∀ v ∈ P, (L.filter fun b => b.card = 3 ∧ v ∈ b).card + t0 ≤ T.card := by
    intro v hvP
    let Tv := L.filter fun b => b.card = 3 ∧ v ∈ b
    have hdisj : Disjoint Tv (Tk 0) := Finset.disjoint_left.mpr fun b h1 h2 => by
      have hpos : 0 < (b ∩ P).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2.2, hvP⟩⟩
      have := (mem_filter.mp h2).2; omega
    have hsub : Tv ∪ Tk 0 ⊆ T := union_subset (fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩) (filter_subset _ _)
    have := card_le_card hsub; rw [card_union_of_disjoint hdisj] at this; exact this
  -- d3(u) + d3(w) + t0 ≤ T.card + 1 for u ≠ w in P:
  have h6 : ∀ u ∈ P, ∀ w ∈ P, u ≠ w →
      (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ w ∈ b).card + t0 ≤ T.card + 1 := by
    intro u huP w hwP huw
    let Tu := L.filter fun b => b.card = 3 ∧ u ∈ b
    let Tw := L.filter fun b => b.card = 3 ∧ w ∈ b
    have hinter_le1 : (Tu ∩ Tw).card ≤ 1 := card_le_one.mpr fun b1 hb1 b2 hb2 => by
      by_contra hne
      have h1 := mem_inter.mp hb1; have h2 := mem_inter.mp hb2
      have hsub : ({u, w} : Block13) ⊆ b1 ∩ b2 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp h1.1).2.2, (mem_filter.mp h2.1).2.2⟩
        · exact mem_inter.mpr ⟨(mem_filter.mp h1.2).2.2, (mem_filter.mp h2.2).2.2⟩
      have := hlin b1 (mem_filter.mp h1.1).1 b2 (mem_filter.mp h2.1).1 hne
      have := card_le_card hsub; rw [card_pair huw] at this; omega
    have hdisj : Disjoint (Tu ∪ Tw) (Tk 0) := Finset.disjoint_left.mpr fun b h1 h2 => by
      have h0 := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with hu | hw
      · have : 0 < (b ∩ P).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_filter.mp hu).2.2, huP⟩⟩; omega
      · have : 0 < (b ∩ P).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨(mem_filter.mp hw).2.2, hwP⟩⟩; omega
    have hsub : (Tu ∪ Tw) ∪ Tk 0 ⊆ T := union_subset
      (union_subset (fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩)
        (fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩))
      (filter_subset _ _)
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at h1
    have h2 := card_union_add_card_inter Tu Tw
    change Tu.card + Tw.card + (Tk 0).card ≤ T.card + 1
    omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Pair counting on ANY subset `A ⊆ Finset.univ` (`A = N_2''(v_i)`):
`∑ b ∈ L4, C(|b ∩ A|, 2) + ∑ b ∈ T, C(|b ∩ A|, 2) ≤ C(|A|, 2)`. -/
private lemma pair_count_on_subset (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (A : Finset (Fin 13)) :
    ∑ b ∈ L.filter fun b => b.card = 4, (b ∩ A).card.choose 2 +
    ∑ b ∈ L.filter fun b => b.card = 3, (b ∩ A).card.choose 2 ≤ A.card.choose 2 := by
  let L4 := L.filter fun b => b.card = 4
  let T := L.filter fun b => b.card = 3
  have hdisj_43 : Disjoint L4 T := Finset.disjoint_left.mpr fun b h4 h3 => by
    have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hdisj_p : ((L4 ∪ T : Finset Block13) : Set Block13).PairwiseDisjoint (fun b => (b ∩ A).powersetCard 2) := by
    intro a ha b hb hab; show Disjoint _ _
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := mem_powersetCard.mp hp2
    have hsub : p ⊆ a ∩ b := subset_inter (hpa.trans inter_subset_left) (hpb.trans inter_subset_left)
    have haL : a ∈ L := by rcases mem_union.mp ha with h | h <;> exact (mem_filter.mp h).1
    have hbL : b ∈ L := by rcases mem_union.mp hb with h | h <;> exact (mem_filter.mp h).1
    have := hlin a haL b hbL hab; have := card_le_card hsub; omega
  have hsub : ((L4 ∪ T).biUnion fun b => (b ∩ A).powersetCard 2) ⊆ A.powersetCard 2 :=
    biUnion_subset.mpr fun b _ p hp =>
      mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans inter_subset_right, (mem_powersetCard.mp hp).2⟩
  have hle := card_le_card hsub
  rw [card_biUnion hdisj_p, sum_union hdisj_43, card_powersetCard] at hle
  have hcongr : ∀ F : Finset Block13, ∑ b ∈ F, ((b ∩ A).powersetCard 2).card = ∑ b ∈ F, (b ∩ A).card.choose 2 :=
    fun F => sum_congr rfl fun b _ => card_powersetCard 2 _
  rw [hcongr L4, hcongr T] at hle
  exact hle

/-- Lower bound on `|b ∩ N_2(v)|` for any block `b ∈ L` not containing `v`:
every block of `L_3` containing `v` meets `b` in at most `1` vertex, and all other vertices of `b`
form 2-blocks with `v`, so `b.card ≤ |b ∩ N_2(v)| + d4(v) + d3(v)`. -/
private lemma block_inter_N2_lb (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (v : Fin 13) (b : Block13) (hbL : b ∈ L) (hvnb : v ∉ b) :
    let N2v := Finset.univ.filter fun u : Fin 13 => {v, u} ∈ L.filter fun e => e.card = 2
    b.card ≤ (b ∩ N2v).card +
      (L.filter fun a => a.card = 4 ∧ v ∈ a).card +
      (L.filter fun a => a.card = 3 ∧ v ∈ a).card := by
  intro N2v
  let Bv := (L.filter fun a => 3 ≤ a.card) |>.filter fun a => v ∈ a
  have hBv_card : Bv.card = (L.filter fun a => a.card = 4 ∧ v ∈ a).card +
      (L.filter fun a => a.card = 3 ∧ v ∈ a).card := by
    have hsp : Bv = (L.filter fun a => a.card = 4 ∧ v ∈ a) ∪ (L.filter fun a => a.card = 3 ∧ v ∈ a) := by
      ext a; simp only [Bv, mem_filter, mem_union]
      constructor
      · rintro ⟨⟨haL, ha3⟩, hva⟩; have := hb4 a haL
        by_cases h4 : a.card = 4
        · exact Or.inl ⟨haL, h4, hva⟩
        · exact Or.inr ⟨haL, by omega, hva⟩
      · rintro (⟨haL, h4, hva⟩ | ⟨haL, h3, hva⟩) <;> exact ⟨⟨haL, by omega⟩, hva⟩
    have hd : Disjoint (L.filter fun a => a.card = 4 ∧ v ∈ a) (L.filter fun a => a.card = 3 ∧ v ∈ a) :=
      Finset.disjoint_left.mpr fun a h4 h3 => by have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
    rw [hsp, card_union_of_disjoint hd]
  have hsub : b \ N2v ⊆ Bv.biUnion fun a => a ∩ b := by
    intro u hu
    obtain ⟨hub, hun⟩ := mem_sdiff.mp hu
    have hvu : v ≠ u := fun h => hvnb (h ▸ hub)
    obtain ⟨a, haL, hva, hua⟩ := hcov v u hvu
    have ha_ge2 := hsize a haL
    have ha_ne2 : a.card ≠ 2 := fun h2 => by
      have haeq : a = {v, u} := by
        symm; refine eq_of_subset_of_card_le ?_ (by rw [h2, card_pair hvu])
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact hun (mem_filter.mpr ⟨mem_univ u, mem_filter.mpr ⟨haeq ▸ haL, card_pair hvu⟩⟩)
    exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_filter.mpr ⟨haL, by omega⟩, hva⟩, mem_inter.mpr ⟨hua, hub⟩⟩
  have hle : (b \ N2v).card ≤ Bv.card := by
    calc (b \ N2v).card ≤ (Bv.biUnion fun a => a ∩ b).card := card_le_card hsub
      _ ≤ ∑ a ∈ Bv, (a ∩ b).card := card_biUnion_le
      _ ≤ ∑ _a ∈ Bv, 1 := sum_le_sum fun a ha => by
          have haL := (mem_filter.mp (mem_filter.mp ha).1).1
          have hva := (mem_filter.mp ha).2
          exact hlin a haL b hbL (fun h => hvnb (h ▸ hva))
      _ = Bv.card := by simp
  have hcs := card_sdiff_add_card_inter b N2v
  omega

/-- Linear pair lower bound for remaining 4-blocks and 3-blocks outside `C`:
given `k ≤ m + h` where `m` is the base intersection size (`4 - d4v - d3v` or `3 - d4v - d3v`)
and `h` is the number of excluded vertices in `b`, `m.choose 2 ≤ k.choose 2 + (m - 1) * h`! -/
private lemma choose2_loss_bound (m k h : ℕ) (hmk : m ≤ k + h) :
    m.choose 2 ≤ k.choose 2 + (m - 1) * h := by
  have hstep : ∀ a b : ℕ, a ≤ b + 1 → a.choose 2 ≤ b.choose 2 + (a - 1) := by
    intro a b hab
    rcases a with _ | a'
    · simp
    · have hle : a' ≤ b := by omega
      have h1 : a'.choose 2 ≤ b.choose 2 := Nat.choose_le_choose 2 hle
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel, add_comm]
      exact Nat.add_le_add_right h1 a'
  induction h generalizing m with
  | zero =>
    simp only [mul_zero, add_zero]
    exact Nat.choose_le_choose 2 (by omega)
  | succ h' ih =>
    by_cases hm0 : m ≤ 1
    · interval_cases m <;> simp
    · have h1 := hstep m (m - 1) (by omega)
      have h2 := ih (m - 1) (by omega)
      have h3 : (m - 1 - 1) * h' ≤ (m - 1) * h' := Nat.mul_le_mul_right h' (by omega)
      have h4 : (m - 1) * (h' + 1) = (m - 1) * h' + (m - 1) := by ring
      rw [h4]
      calc m.choose 2 ≤ (m - 1).choose 2 + (m - 1) := h1
        _ ≤ (k.choose 2 + (m - 1 - 1) * h') + (m - 1) := Nat.add_le_add_right h2 _
        _ ≤ (k.choose 2 + (m - 1) * h') + (m - 1) := Nat.add_le_add_right (Nat.add_le_add_left h3 _) _
        _ = k.choose 2 + ((m - 1) * h' + (m - 1)) := by ring

/-- `sk4_upper_bound`: when `d4(v) = 1` with unique 4-block `bv`, and `A ⊆ N_2(v) \ N_eb`
(where `N_eb ⊆ W_1 \ bv`), for any subset `C ⊆ Fin 7` not containing `c3 bv`:
1. `sk4 + sdpc_p + N_eb.card ≤ 15 + dp_budget`
2. `sk4 + (3 - d3v) * (5 - sc4) + sdpc_p ≤ 15 + dp_budget`. -/
private lemma sk4_upper_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (v : Fin 13) (bv : Block13) (hbvL : bv ∈ L) (hbv4 : bv.card = 4) (hvbv : v ∈ bv)
    (hd4v : (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (N_eb : Finset (Fin 13))
    (hNeb_W1 : ∀ z ∈ N_eb, (L.filter fun b => b.card = 4 ∧ z ∈ b).card = 1 ∧ z ∉ bv)
    (A : Finset (Fin 13))
    (hA_sub : A ⊆ (Finset.univ.filter fun u : Fin 13 => {v, u} ∈ L.filter fun e => e.card = 2) \ N_eb)
    (hA_eq_on_L4 : ∀ b ∈ (L.filter fun b => b.card = 4).erase bv,
      b ∩ ((Finset.univ.filter fun u : Fin 13 => {v, u} ∈ L.filter fun e => e.card = 2) \ N_eb) ⊆ A)
    (C : Finset (Fin 7))
    (hc_ne_bv : ∀ c ∈ C, ∀ X : ↑(L.filter fun b => 3 ≤ b.card), c3 X = c → X.1 ≠ bv) :
    let L4 := L.filter fun b => b.card = 4
    let L3 := L.filter fun b => 3 ≤ b.card
    let B4c := fun c => (colorBc c3 c).filter fun X => X.1.card = 4
    let sc4 := ∑ c ∈ C, (B4c c).card
    let sk4 := ∑ c ∈ C, ∑ X ∈ B4c c, (X.1 ∩ A).card
    let sdpc_p := ∑ c ∈ C, if (B4c c).card = 2 then 1 else 0
    let W0 := (Finset.univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 0).card
    let W1 := (Finset.univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1).card
    let d3v := (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    sk4 + sdpc_p + N_eb.card + 3 * W0 + W1 ≤ 21 ∧
    sk4 + (3 - d3v) * (5 - sc4) + sdpc_p + 3 * W0 + W1 ≤ 21 := by
  intro L4 L3 B4c sc4 sk4 sdpc_p W0 W1 d3v
  have hbvL4 : bv ∈ L4 := mem_filter.mpr ⟨hbvL, hbv4⟩
  let R4 := L4.erase bv
  have hR4_card : R4.card = 5 := by rw [card_erase_of_mem hbvL4, hn4]
  -- Count disjoint 4-blocks from bv + sdpc_p ≤ dp_budget = 6 - 3*W0 - W1!
  have hmag : 6 * W0 + 2 * W1 +
      2 * (Finset.univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 4).card + 16 * 6 =
      78 + (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ∧
      (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 30 := by
    have hm := magic_w0_w1_bound L hsize hlin hcov hb4
    rw [hn4] at hm; convert hm using 2
  let D := L4.offDiag.filter fun p => Disjoint p.1 p.2
  have hD_card : D.card + (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 30 := by
    have hdisj : Disjoint D (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        absurd (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp h1).2) (nonempty_iff_ne_empty.mp (mem_filter.mp h2).2)
    have hun : D ∪ (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) = L4.offDiag := by
      ext p; simp only [D, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hd : Disjoint p.1 p.2
        · exact Or.inl ⟨h, hd⟩
        · exact Or.inr ⟨h, by rw [Finset.not_disjoint_iff] at hd; obtain ⟨x, h1, h2⟩ := hd; exact ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩⟩
    have hoff : L4.offDiag.card = 30 := by rw [offDiag_card, hn4]
    rw [← card_union_of_disjoint hdisj, hun, hoff]
  let Dbv := R4.filter fun b => Disjoint b bv
  -- Disjoint ordered pairs: 2*Dbv.card (involving bv) + 2*sdpc_p (inside C, avoiding bv) ≤ D.card!
  have hdisj_budget : Dbv.card + sdpc_p + 3 * W0 + W1 ≤ 6 := by
    let P_bv := Dbv.biUnion fun b => ({(b, bv), (bv, b)} : Finset (Block13 × Block13))
    let P_p : Fin 7 → Finset (Block13 × Block13) := fun c =>
      (B4c c).biUnion fun X => ((B4c c).erase X).image fun Y => (X.1, Y.1)
    have hPbv_sub : P_bv ⊆ D := by
      intro p hp; obtain ⟨b, hb, hp'⟩ := mem_biUnion.mp hp
      obtain ⟨hbR4, hdisj⟩ := mem_filter.mp hb
      obtain ⟨hne, hbL4⟩ := mem_erase.mp hbR4
      simp only [mem_insert, mem_singleton] at hp'
      rcases hp' with rfl | rfl
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbL4, hbvL4, hne⟩, hdisj⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hbvL4, hbL4, hne.symm⟩, hdisj.symm⟩
    have hPbv_card : P_bv.card = 2 * Dbv.card := by
      have hd : (Dbv : Set Block13).PairwiseDisjoint (fun b => ({(b, bv), (bv, b)} : Finset _)) := by
        intro b1 hb1 b2 hb2 hne; show Disjoint _ _
        have h1ne : b1 ≠ bv := (mem_erase.mp (mem_filter.mp hb1).1).1
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [mem_insert, mem_singleton] at hp1 hp2
        rcases hp1 with rfl | rfl <;> rcases hp2 with h | h
        · exact hne (Prod.mk.inj h).1
        · exact h1ne (Prod.mk.inj h).1
        · exact h1ne (Prod.mk.inj h).2
        · exact hne (Prod.mk.inj h).2
      rw [card_biUnion hd]
      have ht : ∀ b ∈ Dbv, ({(b, bv), (bv, b)} : Finset (Block13 × Block13)).card = 2 := fun b hb =>
        card_pair (fun h => (mem_erase.mp (mem_filter.mp hb).1).1 (Prod.mk.inj h).1)
      rw [sum_congr rfl ht, sum_const, smul_eq_mul, mul_comm]
    have hPp_sub : ∀ c ∈ C, P_p c ⊆ D := by
      intro c _ p hp
      obtain ⟨X, hX, hp'⟩ := mem_biUnion.mp hp; obtain ⟨Y, hY, rfl⟩ := mem_image.mp hp'
      have hXY : X ≠ Y := (mem_erase.mp hY).1.symm
      have hXc := (mem_filter.mp (mem_filter.mp hX).1).2
      have hYc := (mem_filter.mp (mem_filter.mp (mem_erase.mp hY).2).1).2
      have hXL4 : X.1 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp X.2).1, (mem_filter.mp hX).2⟩
      have hYL4 : Y.1 ∈ L4 := mem_filter.mpr ⟨(mem_filter.mp Y.2).1, (mem_filter.mp (mem_erase.mp hY).2).2⟩
      have hdisj : Disjoint X.1 Y.1 := by
        rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
        exact hc3 X Y hXY (nonempty_iff_ne_empty.mpr hne) (hXc.trans hYc.symm)
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hXL4, hYL4, fun h => hXY (Subtype.ext h)⟩, hdisj⟩
    have hPp_card : ∀ c ∈ C, 2 * (if (B4c c).card = 2 then 1 else 0) ≤ (P_p c).card := by
      intro c _; split_ifs with h2
      · obtain ⟨X, Y, hXY, heq⟩ := card_eq_two.mp h2
        have h1 : (X.1, Y.1) ∈ P_p c := mem_biUnion.mpr ⟨X, heq ▸ mem_insert_self _ _,
          mem_image.mpr ⟨Y, mem_erase.mpr ⟨hXY.symm, heq ▸ mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩⟩
        have h2' : (Y.1, X.1) ∈ P_p c := mem_biUnion.mpr ⟨Y, heq ▸ mem_insert_of_mem (mem_singleton_self _),
          mem_image.mpr ⟨X, mem_erase.mpr ⟨hXY, heq ▸ mem_insert_self _ _⟩, rfl⟩⟩
        have hne : (X.1, Y.1) ≠ (Y.1, X.1) := fun h => hXY (Subtype.ext (Prod.mk.inj h).1)
        have hsub : ({(X.1, Y.1), (Y.1, X.1)} : Finset _) ⊆ P_p c := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hle := card_le_card hsub; rw [card_pair hne] at hle; omega
      · omega
    have hC_disj : (C : Set (Fin 7)).PairwiseDisjoint P_p := by
      intro c1 _ c2 _ hne; show Disjoint _ _
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨X1, hX1, h1'⟩ := mem_biUnion.mp hp1; obtain ⟨_, _, heq1⟩ := mem_image.mp h1'
      obtain ⟨X2, hX2, h2'⟩ := mem_biUnion.mp hp2; obtain ⟨_, _, heq2⟩ := mem_image.mp h2'
      have hXeq : X1 = X2 := Subtype.ext ((congrArg Prod.fst heq1).trans (congrArg Prod.fst heq2).symm)
      exact hne ((mem_filter.mp (mem_filter.mp hX1).1).2.symm.trans (hXeq ▸ (mem_filter.mp (mem_filter.mp hX2).1).2))
    have hdisj_all : Disjoint P_bv (C.biUnion P_p) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨c, hcC, hp2'⟩ := mem_biUnion.mp hp2
      obtain ⟨X, hX, hp2''⟩ := mem_biUnion.mp hp2'
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hp2''
      have hXne : X.1 ≠ bv := hc_ne_bv c hcC X (mem_filter.mp (mem_filter.mp hX).1).2
      have hYne : Y.1 ≠ bv := hc_ne_bv c hcC Y (mem_filter.mp (mem_filter.mp (mem_erase.mp hY).2).1).2
      obtain ⟨_, _, hp1'⟩ := mem_biUnion.mp hp1
      simp only [mem_insert, mem_singleton] at hp1'
      rcases hp1' with h | h
      · exact hYne (Prod.mk.inj h).2
      · exact hXne (Prod.mk.inj h).1
    have htot := card_le_card (union_subset hPbv_sub (biUnion_subset.mpr hPp_sub))
    rw [card_union_of_disjoint hdisj_all, hPbv_card, card_biUnion hC_disj] at htot
    have h2sp : 2 * sdpc_p ≤ ∑ c ∈ C, (P_p c).card := by
      dsimp only [sdpc_p]; rw [mul_sum]; exact sum_le_sum hPp_card
    omega
  -- Now sum |b ∩ A| over b ∈ R4:
  -- Each b ∈ R4 has b ∩ A ⊆ (b \ bv) \ N_eb (since A ⊆ N2(v) \ N_eb and bv ∩ N2(v) = ∅)!
  have hA_disj_bv : Disjoint A bv := by
    rw [Finset.disjoint_left]; intro u huA hubv
    have huN2 := (mem_sdiff.mp (hA_sub huA)).1
    have hvu_L2 := (mem_filter.mp huN2).2
    have hvu_ne : v ≠ u := fun h => by
      have := (mem_filter.mp hvu_L2).2; rw [h, pair_eq_singleton, card_singleton] at this; omega
    have h2 : 2 ≤ ({v, u} ∩ bv).card := by
      have hsub : ({v, u} : Block13) ⊆ {v, u} ∩ bv := subset_inter Subset.rfl (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      exact (card_pair hvu_ne) ▸ card_le_card hsub
    have hne : ({v, u} : Block13) ≠ bv := fun h => by
      have := (mem_filter.mp hvu_L2).2; rw [h, hbv4] at this; omega
    have := hlin {v, u} (mem_filter.mp hvu_L2).1 bv hbvL hne
    omega
  have hsum_R4_le : ∑ b ∈ R4, (b ∩ A).card + N_eb.card ≤ 15 + Dbv.card := by
    -- Every z ∈ N_eb belongs to a unique b ∈ R4!
    have hNeb_sum : ∑ b ∈ R4, (b ∩ N_eb).card = N_eb.card := by
      have hdisj : (R4 : Set Block13).PairwiseDisjoint (fun b => b ∩ N_eb) := by
        intro b1 hb1 b2 hb2 hne; show Disjoint _ _
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have h1 : b1 ∈ L.filter fun a => a.card = 4 ∧ z ∈ a :=
          mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp hb1).2).1, (mem_filter.mp (mem_erase.mp hb1).2).2, (mem_inter.mp hz1).1⟩
        have h2 : b2 ∈ L.filter fun a => a.card = 4 ∧ z ∈ a :=
          mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp hb2).2).1, (mem_filter.mp (mem_erase.mp hb2).2).2, (mem_inter.mp hz2).1⟩
        exact hne (card_le_one.mp (by rw [(hNeb_W1 z (mem_inter.mp hz1).2).1]) _ h1 _ h2)
      have hun : R4.biUnion (fun b => b ∩ N_eb) = N_eb := by
        ext z; simp only [mem_biUnion, mem_inter]
        constructor
        · rintro ⟨_, _, _, hz⟩; exact hz
        · intro hz
          obtain ⟨hd1, hznbv⟩ := hNeb_W1 z hz
          have hpos : 0 < (L.filter fun a => a.card = 4 ∧ z ∈ a).card := by rw [hd1]; omega
          obtain ⟨b, hb⟩ := card_pos.mp hpos
          have hbne : b ≠ bv := fun h => hznbv (h ▸ (mem_filter.mp hb).2.2)
          exact ⟨b, mem_erase.mpr ⟨hbne, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩⟩, (mem_filter.mp hb).2.2, hz⟩
      rw [← card_biUnion hdisj, hun]
    have hper : ∀ b ∈ R4, (b ∩ A).card + (b ∩ N_eb).card + (if Disjoint b bv then 0 else 1) ≤ 4 := by
      intro b hb
      have hb4c : b.card = 4 := (mem_filter.mp (mem_erase.mp hb).2).2
      have hdisj_AN : Disjoint (b ∩ A) (b ∩ N_eb) := Finset.disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (hA_sub (mem_inter.mp h1).2)).2 (mem_inter.mp h2).2
      have hdisj_bv : Disjoint ((b ∩ A) ∪ (b ∩ N_eb)) (b ∩ bv) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have hxbv := (mem_inter.mp h2).2
        rcases mem_union.mp h1 with hA | hN
        · exact Finset.disjoint_left.mp hA_disj_bv (mem_inter.mp hA).2 hxbv
        · exact (hNeb_W1 x (mem_inter.mp hN).2).2 hxbv
      have hsub : ((b ∩ A) ∪ (b ∩ N_eb)) ∪ (b ∩ bv) ⊆ b :=
        union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisj_bv, card_union_of_disjoint hdisj_AN, hb4c] at hle
      split_ifs with hd
      · omega
      · rw [Finset.not_disjoint_iff] at hd; obtain ⟨x, hxb, hxbv⟩ := hd
        have hpos : 1 ≤ (b ∩ bv).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxb, hxbv⟩⟩
        omega
    have hsum := sum_le_sum hper
    rw [sum_add_distrib, sum_add_distrib, hNeb_sum, sum_const, hR4_card] at hsum
    have hite : ∑ b ∈ R4, (if Disjoint b bv then 0 else 1) = 5 - Dbv.card := by
      have h1 : ∑ b ∈ R4, (if Disjoint b bv then 0 else 1) = (R4.filter fun b => ¬ Disjoint b bv).card := by
        calc ∑ b ∈ R4, (if Disjoint b bv then 0 else 1)
            = ∑ b ∈ R4, (if ¬ Disjoint b bv then 1 else 0) := sum_congr rfl fun b _ => by split_ifs <;> simp
          _ = (R4.filter fun b => ¬ Disjoint b bv).card := by rw [sum_boole]; simp
      have hd : Disjoint Dbv (R4.filter fun b => ¬ Disjoint b bv) :=
        Finset.disjoint_left.mpr fun b h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hu : Dbv ∪ (R4.filter fun b => ¬ Disjoint b bv) = R4 := by
        ext b; simp only [Dbv, mem_union, mem_filter]; tauto
      have hc := card_union_of_disjoint hd; rw [hu, hR4_card] at hc
      omega
    rw [hite] at hsum
    have hDbv_le5 : Dbv.card ≤ 5 := (card_le_card (filter_subset _ _)).trans (le_of_eq hR4_card)
    simp only [smul_eq_mul] at hsum
    omega
  -- Split R4 into B4_in_C (image of B4c over C) and R4_out = R4 \ B4_in_C!
  let B4_in_C : Finset Block13 := C.biUnion fun c => (B4c c).image Subtype.val
  have hB4_sub_R4 : B4_in_C ⊆ R4 := by
    intro b hb
    obtain ⟨c, hcC, hb'⟩ := mem_biUnion.mp hb
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hb'
    exact mem_erase.mpr ⟨hc_ne_bv c hcC X (mem_filter.mp (mem_filter.mp hX).1).2,
      mem_filter.mpr ⟨(mem_filter.mp X.2).1, (mem_filter.mp hX).2⟩⟩
  have hB4_disj : (C : Set (Fin 7)).PairwiseDisjoint (fun c => (B4c c).image Subtype.val) := by
    intro c1 _ c2 _ hne; show Disjoint _ _
    rw [Finset.disjoint_left]; intro b hb1 hb2
    obtain ⟨X1, hX1, rfl⟩ := mem_image.mp hb1
    obtain ⟨X2, hX2, heq⟩ := mem_image.mp hb2
    have hXeq : X1 = X2 := Subtype.ext heq.symm
    exact hne ((mem_filter.mp (mem_filter.mp hX1).1).2.symm.trans (hXeq ▸ (mem_filter.mp (mem_filter.mp hX2).1).2))
  have hB4_card : B4_in_C.card = sc4 := by
    rw [card_biUnion hB4_disj]
    exact sum_congr rfl fun c _ => card_image_of_injective _ Subtype.val_injective
  have hB4_sum : ∑ b ∈ B4_in_C, (b ∩ A).card = sk4 := by
    rw [sum_biUnion hB4_disj]
    exact sum_congr rfl fun c _ => sum_image fun _ _ _ _ h => Subtype.ext h
  have hR4_split : ∑ b ∈ R4, (b ∩ A).card = sk4 + ∑ b ∈ R4 \ B4_in_C, (b ∩ A).card := by
    rw [← hB4_sum, ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hB4_sub_R4]
  -- Bound 1: immediate since ∑_{R4 \ B4_in_C} ≥ 0!
  have hbound1 : sk4 + sdpc_p + N_eb.card + 3 * W0 + W1 ≤ 21 := by omega
  -- Bound 2: every b ∈ R4 \ B4_in_C has (b ∩ A).card + (b ∩ N_eb).card ≥ 3 - d3v!
  have hout_lb : (3 - d3v) * (5 - sc4) ≤ ∑ b ∈ R4 \ B4_in_C, (b ∩ A).card + N_eb.card := by
    have hper : ∀ b ∈ R4 \ B4_in_C, 3 - d3v ≤ (b ∩ A).card + (b ∩ N_eb).card := by
      intro b hb
      have hbR4 := (mem_sdiff.mp hb).1
      have hbne := (mem_erase.mp hbR4).1
      have hbL4 := (mem_erase.mp hbR4).2
      have hbL := (mem_filter.mp hbL4).1
      have hb4c := (mem_filter.mp hbL4).2
      have hvnb : v ∉ b := fun hvb => hbne (card_le_one.mp (by omega : (L.filter fun a => a.card = 4 ∧ v ∈ a).card ≤ 1)
        _ (mem_filter.mpr ⟨hbL, hb4c, hvb⟩) _ (mem_filter.mpr ⟨hbvL, hbv4, hvbv⟩))
      let N2v := Finset.univ.filter fun u : Fin 13 => {v, u} ∈ L.filter fun e => e.card = 2
      have hlb : b.card ≤ (b ∩ N2v).card +
          (L.filter fun a => a.card = 4 ∧ v ∈ a).card +
          (L.filter fun a => a.card = 3 ∧ v ∈ a).card :=
        block_inter_N2_lb L hsize hlin hcov hb4 v b hbL hvnb
      have hsub_u : b ∩ N2v ⊆ (b ∩ A) ∪ (b ∩ N_eb) := by
        intro u hu
        obtain ⟨hub, huN2⟩ := mem_inter.mp hu
        by_cases huN : u ∈ N_eb
        · exact mem_union_right _ (mem_inter.mpr ⟨hub, huN⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hub, hA_eq_on_L4 b hbR4 (mem_inter.mpr ⟨hub, mem_sdiff.mpr ⟨huN2, huN⟩⟩)⟩)
      have hle := (card_le_card hsub_u).trans (card_union_le _ _)
      omega
    have hsum := sum_le_sum hper
    rw [sum_const, card_sdiff_of_subset hB4_sub_R4, hR4_card, hB4_card, smul_eq_mul, mul_comm, sum_add_distrib] at hsum
    have hNeb_le : ∑ b ∈ R4 \ B4_in_C, (b ∩ N_eb).card ≤ N_eb.card := by
      have hdisj : ((R4 \ B4_in_C : Finset Block13) : Set Block13).PairwiseDisjoint (fun b => b ∩ N_eb) := by
        intro b1 hb1 b2 hb2 hne; show Disjoint _ _
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have h1 : b1 ∈ L.filter fun a => a.card = 4 ∧ z ∈ a :=
          mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp (mem_sdiff.mp hb1).1).2).1,
            (mem_filter.mp (mem_erase.mp (mem_sdiff.mp hb1).1).2).2, (mem_inter.mp hz1).1⟩
        have h2 : b2 ∈ L.filter fun a => a.card = 4 ∧ z ∈ a :=
          mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp (mem_sdiff.mp hb2).1).2).1,
            (mem_filter.mp (mem_erase.mp (mem_sdiff.mp hb2).1).2).2, (mem_inter.mp hz2).1⟩
        exact hne (card_le_one.mp (by rw [(hNeb_W1 z (mem_inter.mp hz1).2).1]) _ h1 _ h2)
      rw [← card_biUnion hdisj]
      exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
    omega
  exact ⟨hbound1, by omega⟩
end

section
open Finset E19H43Core
open scoped Classical

/-
# Score-minimality, `C_reach` closure, `Q_6` blocking, and Lemma B (`c0_swap_u0`)
-/

private def ValidOn (L : Finset Block13)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N_base : Fin 7 → Finset Block13)
    (Q : Finset (Fin 13))
    (N : Fin 7 → Finset Block13) : Prop :=
  (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
  (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
  (∀ c, N_base c ⊆ N c) ∧
  (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card ≤ 6)

private def remN (L : Finset Block13) (N : Fin 7 → Finset Block13) (x : Fin 13) : ℕ :=
  ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card

private def scoreN (L : Finset Block13) (v_i : Fin 13) (N : Fin 7 → Finset Block13) : ℕ :=
  100 * remN L N v_i + (Finset.univ.biUnion N).card

/-- Existence of a `scoreN`-minimizing `N` satisfying `ValidOn L c3 N_base Q N`. -/
private lemma exists_min_score_valid (L : Finset Block13)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N_base : Fin 7 → Finset Block13)
    (Q : Finset (Fin 13)) (v_i : Fin 13)
    (hex : ∃ N, ValidOn L c3 N_base Q N) :
    ∃ N, ValidOn L c3 N_base Q N ∧
      ∀ N', ValidOn L c3 N_base Q N' → scoreN L v_i N ≤ scoreN L v_i N' := by
  have hex_m : ∃ m : ℕ, ∃ N, ValidOn L c3 N_base Q N ∧ scoreN L v_i N = m := by
    obtain ⟨N, hN⟩ := hex; exact ⟨scoreN L v_i N, N, hN, rfl⟩
  let m0 := Nat.find hex_m
  obtain ⟨N, hN, hNm⟩ := Nat.find_spec hex_m
  refine ⟨N, hN, fun N' hN' => ?_⟩
  rw [hNm]
  exact Nat.find_min' hex_m ⟨N', hN', rfl⟩

/-- Since `|⋃ N| ≤ |L_2| ≤ 78 < 100`, `scoreN`-minimality gives lexicographic minimality on
`(remN L N v_i, |⋃ N|)`. -/
private lemma biUnion_card_lt_100 (L : Finset Block13) (N : Fin 7 → Finset Block13)
    (hsub : ∀ c, N c ⊆ L.filter fun e => e.card = 2) :
    (Finset.univ.biUnion N).card < 100 := by
  have h1 : Finset.univ.biUnion N ⊆ (Finset.univ : Finset (Fin 13)).powersetCard 2 := by
    intro e he
    obtain ⟨c, _, hec⟩ := mem_biUnion.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp (hsub c hec)).2⟩
  have h2 := card_le_card h1
  rw [card_powersetCard, card_univ, Fintype.card_fin] at h2
  have h78 : (13 : ℕ).choose 2 = 78 := by decide
  omega

/-- Helper: removing a single edge `e ∈ N c` from color `c` updates `Finset.univ.biUnion N` to `(⋃ N).erase e`. -/
private lemma biUnion_erase_edge (N : Fin 7 → Finset Block13)
    (hpdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))
    (c0 : Fin 7) (e : Block13) (he : e ∈ N c0) :
    let N' : Fin 7 → Finset Block13 := fun c => if c = c0 then (N c0).erase e else N c
    Finset.univ.biUnion N' = (Finset.univ.biUnion N).erase e := by
  intro N'
  ext f; simp only [N', mem_biUnion, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨c, hc⟩
    split_ifs at hc with hcc
    · subst hcc
      exact ⟨(mem_erase.mp hc).1, c, (mem_erase.mp hc).2⟩
    · refine ⟨fun hfe => Finset.disjoint_left.mp (hpdisj c c0 hcc) hc (hfe ▸ he), c, hc⟩
  · rintro ⟨hfne, c, hfc⟩
    refine ⟨c, ?_⟩
    split_ifs with hcc
    · subst hcc; exact mem_erase.mpr ⟨hfne, hfc⟩
    · exact hfc

/-- Helper: replacing an edge `e_old ∈ N c0` by a fresh edge `e_new ∉ ⋃ N` in color `c0`. -/
private lemma biUnion_swap_edge (N : Fin 7 → Finset Block13)
    (hpdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))
    (c0 : Fin 7) (e_old e_new : Block13) (he_old : e_old ∈ N c0) (he_new : e_new ∉ Finset.univ.biUnion N) :
    let N' : Fin 7 → Finset Block13 := fun c => if c = c0 then insert e_new ((N c0).erase e_old) else N c
    Finset.univ.biUnion N' = insert e_new ((Finset.univ.biUnion N).erase e_old) := by
  intro N'
  ext f; simp only [N', mem_biUnion, mem_univ, true_and, mem_insert, mem_erase]
  constructor
  · rintro ⟨c, hc⟩
    split_ifs at hc with hcc
    · subst hcc
      rcases mem_insert.mp hc with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr ⟨(mem_erase.mp h').1, c, (mem_erase.mp h').2⟩
    · refine Or.inr ⟨fun hfe => Finset.disjoint_left.mp (hpdisj c c0 hcc) hc (hfe ▸ he_old), c, hc⟩
  · rintro (rfl | ⟨hfne, c, hfc⟩)
    · exact ⟨c0, by simp⟩
    · refine ⟨c, ?_⟩
      split_ifs with hcc
      · subst hcc; exact mem_insert_of_mem (mem_erase.mpr ⟨hfne, hfc⟩)
      · exact hfc

/-- Helper: how `remN` changes when an edge `e` is erased from `⋃ N`. -/
private lemma remN_erase_edge (L : Finset Block13) (N N' : Fin 7 → Finset Block13)
    (e : Block13) (heU : e ∈ Finset.univ.biUnion N) (heL2 : e ∈ L.filter fun f => f.card = 2)
    (hU' : Finset.univ.biUnion N' = (Finset.univ.biUnion N).erase e) (x : Fin 13) :
    remN L N' x = remN L N x + (if x ∈ e then 1 else 0) := by
  unfold remN; rw [hU']
  let Ex := L.filter fun f => f.card = 2 ∧ x ∈ f
  by_cases hxe : x ∈ e
  · simp only [hxe, ↓reduceIte]
    have heEx : e ∈ Ex := mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hxe⟩
    have heq : Ex \ (Finset.univ.biUnion N).erase e = insert e (Ex \ Finset.univ.biUnion N) := by
      ext f; simp only [mem_sdiff, mem_erase, mem_insert]
      constructor
      · intro ⟨hfEx, hnot⟩
        by_cases hfe : f = e
        · exact Or.inl hfe
        · exact Or.inr ⟨hfEx, fun hU => hnot ⟨hfe, hU⟩⟩
      · rintro (rfl | ⟨hfEx, hnot⟩)
        · exact ⟨heEx, fun ⟨hne, _⟩ => hne rfl⟩
        · exact ⟨hfEx, fun ⟨_, hU⟩ => hnot hU⟩
    rw [heq, card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 heU)]
  · simp only [hxe, ↓reduceIte, add_zero]
    congr 1; ext f; simp only [mem_sdiff, mem_erase]
    constructor
    · intro ⟨hfEx, hnot⟩
      refine ⟨hfEx, fun hU => hnot ⟨?_, hU⟩⟩
      intro hfe; exact hxe (hfe ▸ (mem_filter.mp hfEx).2.2)
    · intro ⟨hfEx, hnot⟩; exact ⟨hfEx, fun ⟨_, hU⟩ => hnot hU⟩

/-- Helper: how `remN` changes when a fresh edge `e_new ∉ ⋃ N` is inserted into `⋃ N`. -/
private lemma remN_insert_edge (L : Finset Block13) (N N' : Fin 7 → Finset Block13)
    (e : Block13) (heNot : e ∉ Finset.univ.biUnion N) (heL2 : e ∈ L.filter fun f => f.card = 2)
    (hU' : Finset.univ.biUnion N' = insert e (Finset.univ.biUnion N)) (x : Fin 13) :
    remN L N' x + (if x ∈ e then 1 else 0) = remN L N x := by
  unfold remN; rw [hU']
  let Ex := L.filter fun f => f.card = 2 ∧ x ∈ f
  by_cases hxe : x ∈ e
  · simp only [hxe, ↓reduceIte]
    have heEx : e ∈ Ex := mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hxe⟩
    have heq : Ex \ insert e (Finset.univ.biUnion N) = (Ex \ Finset.univ.biUnion N).erase e := by
      ext f; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    rw [heq, card_erase_add_one (mem_sdiff.mpr ⟨heEx, heNot⟩)]
  · simp only [hxe, ↓reduceIte, add_zero]
    congr 1; ext f; simp only [mem_sdiff, mem_insert]
    constructor
    · intro ⟨hfEx, hnot⟩; exact ⟨hfEx, fun hU => hnot (Or.inr hU)⟩
    · intro ⟨hfEx, hnot⟩; refine ⟨hfEx, ?_⟩
      rintro (rfl | hU)
      · exact hxe (mem_filter.mp hfEx).2.2
      · exact hnot hU

/-- Edge deletion lemma: at a `scoreN`-minimal `N`, every non-`N_base` edge `e ∈ (⋃ N) \ (⋃ N_base)`
either contains `v_i` or hits `Q_6 := {x ∈ Q : remN L N x = 6}`. -/
private lemma edge_hits_Q6_or_vi (L : Finset Block13)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N_base : Fin 7 → Finset Block13)
    (Q : Finset (Fin 13)) (v_i : Fin 13)
    (N : Fin 7 → Finset Block13)
    (hV : ValidOn L c3 N_base Q N)
    (hmin : ∀ N', ValidOn L c3 N_base Q N' → scoreN L v_i N ≤ scoreN L v_i N')
    (c0 : Fin 7) (e : Block13) (he : e ∈ N c0) (he_not_base : e ∉ N_base c0) (hvi_not : v_i ∉ e) :
    ∃ x ∈ Q.filter fun x => remN L N x = 6, x ∈ e := by
  by_contra hnone
  push Not at hnone
  let N' : Fin 7 → Finset Block13 := fun c => if c = c0 then (N c0).erase e else N c
  have hU' : Finset.univ.biUnion N' = (Finset.univ.biUnion N).erase e :=
    biUnion_erase_edge N hV.2.2.2.1 c0 e he
  have heU : e ∈ Finset.univ.biUnion N := mem_biUnion.mpr ⟨c0, mem_univ c0, he⟩
  have heL2 : e ∈ L.filter fun f => f.card = 2 := hV.1 c0 he
  have hV' : ValidOn L c3 N_base Q N' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N']; split_ifs with hcc
      · subst hcc; exact (erase_subset _ _).trans (hV.1 c)
      · exact hV.1 c
    · intro c e₁ he₁ e₂ he₂ hne; dsimp only [N'] at he₁ he₂
      split_ifs at he₁ he₂ with hcc
      · subst hcc; exact hV.2.1 c e₁ (mem_erase.mp he₁).2 e₂ (mem_erase.mp he₂).2 hne
      · exact hV.2.1 c e₁ he₁ e₂ he₂ hne
    · intro A f hf; dsimp only [N'] at hf; split_ifs at hf with hcc
      · exact hV.2.2.1 A f (hcc ▸ (mem_erase.mp hf).2)
      · exact hV.2.2.1 A f hf
    · intro c₁ c₂ hne; dsimp only [N']
      by_cases h1 : c₁ = c0 <;> by_cases h2 : c₂ = c0 <;> simp only [h1, h2, ↓reduceIte]
      · exact absurd (h1.trans h2.symm) hne
      · exact (hV.2.2.2.1 c₁ c₂ hne).mono_left (h1 ▸ erase_subset _ _)
      · exact (hV.2.2.2.1 c₁ c₂ hne).mono_right (h2 ▸ erase_subset _ _)
      · exact hV.2.2.2.1 c₁ c₂ hne
    · intro c; dsimp only [N']; split_ifs with hcc
      · subst hcc; intro f hf; exact mem_erase.mpr ⟨fun h => he_not_base (h ▸ hf), hV.2.2.2.2.1 c hf⟩
      · exact hV.2.2.2.2.1 c
    · intro x hxQ
      have hrem := remN_erase_edge L N N' e heU heL2 hU' x
      have hx_le6 : remN L N x ≤ 6 := hV.2.2.2.2.2 x hxQ
      by_cases hxe : x ∈ e
      · have hne6 : remN L N x ≠ 6 := fun h6 => hnone x (mem_filter.mpr ⟨hxQ, h6⟩) hxe
        change remN L N' x ≤ 6; simp only [hxe, ↓reduceIte] at hrem; omega
      · change remN L N' x ≤ 6; simp only [hxe, ↓reduceIte] at hrem; omega
  have hsc := hmin N' hV'
  unfold scoreN at hsc
  have hrv := remN_erase_edge L N N' e heU heL2 hU' v_i
  simp only [hvi_not, ↓reduceIte, add_zero] at hrv
  have hcard : (Finset.univ.biUnion N').card < (Finset.univ.biUnion N).card := by
    rw [hU', card_erase_of_mem heU]
    have hpos : 0 < (Finset.univ.biUnion N).card := card_pos.mpr ⟨e, heU⟩
    omega
  omega

/-- When `W0 = 1`, `|Q| ≤ 3`, `u0 ∈ Q`, `d4(u0) = 0`, `d3(u0) ≤ 1`, and no edge of `N_base` contains `u0`,
a `scoreN`-minimal `N` satisfies `remN L N u0 = 6` (so `u0 ∈ Q_6` always!). -/
private lemma u0_in_Q6_of_d3_le1 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N_base : Fin 7 → Finset Block13)
    (Q : Finset (Fin 13)) (v_i u0 : Fin 13)
    (hu0Q : u0 ∈ Q) (hQ_le3 : Q.card ≤ 3) (hvi_notQ : v_i ∉ Q)
    (hd4_u0 : (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card = 0)
    (hd3_u0 : (L.filter fun b => b.card = 3 ∧ u0 ∈ b).card ≤ 1)
    (hNbase_no_u0 : ∀ c, ∀ e ∈ N_base c, u0 ∉ e)
    (N : Fin 7 → Finset Block13)
    (hV : ValidOn L c3 N_base Q N)
    (hmin : ∀ N', ValidOn L c3 N_base Q N' → scoreN L v_i N ≤ scoreN L v_i N') :
    remN L N u0 = 6 := by
  have hle6 : remN L N u0 ≤ 6 := hV.2.2.2.2.2 u0 hu0Q
  by_contra hne6
  have hle5 : remN L N u0 ≤ 5 := by omega
  have h12 : (L.filter fun e => e.card = 2 ∧ u0 ∈ e).card +
      3 * (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card +
      2 * (L.filter fun b => b.card = 3 ∧ u0 ∈ b).card = 12 := by
    convert deg_eq_12_gen L hsize hlin hcov hb4 u0
  let Eu0 := L.filter fun e => e.card = 2 ∧ u0 ∈ e
  let Nu0 := (Finset.univ.biUnion N).filter fun e => u0 ∈ e
  have hNu0_sub : Nu0 ⊆ Eu0 := fun e he => by
    obtain ⟨heU, hu0e⟩ := mem_filter.mp he
    obtain ⟨c, _, hec⟩ := mem_biUnion.mp heU
    exact mem_filter.mpr ⟨(mem_filter.mp (hV.1 c hec)).1, (mem_filter.mp (hV.1 c hec)).2, hu0e⟩
  have hNu0_eq : Nu0 = Eu0 ∩ Finset.univ.biUnion N := by
    ext e; simp only [Nu0, Eu0, mem_filter, mem_inter]
    exact ⟨fun ⟨hU, hu0⟩ => ⟨mem_filter.mp (hNu0_sub (mem_filter.mpr ⟨hU, hu0⟩)), hU⟩, fun ⟨hE, hU⟩ => ⟨hU, hE.2.2⟩⟩
  have hcs := card_sdiff_add_card_inter Eu0 (Finset.univ.biUnion N)
  have hNu0_ge5 : 5 ≤ Nu0.card := by
    have hrem5 : (Eu0 \ Finset.univ.biUnion N).card ≤ 5 := hle5
    have hEu0_eq : Eu0.card + 3 * (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ u0 ∈ b).card = 12 := h12
    rw [← hNu0_eq] at hcs; omega
  -- At most 1 edge in Nu0 hits v_i, and at most |Q.erase u0| ≤ 2 edges hit Q.erase u0!
  let Bad := (insert v_i (Q.erase u0)).image fun w => ({u0, w} : Block13)
  have hBad_le3 : Bad.card ≤ 3 := by
    have h1 : Bad.card ≤ (insert v_i (Q.erase u0)).card := card_image_le
    have h2 : (insert v_i (Q.erase u0)).card ≤ 3 := by
      rw [card_insert_of_notMem (fun h => hvi_notQ (mem_erase.mp h).2), card_erase_of_mem hu0Q]; omega
    omega
  have hrem_pos : 0 < (Nu0 \ Bad).card := by
    have h1 := card_sdiff_add_card_inter Nu0 Bad
    have h2 : (Nu0 ∩ Bad).card ≤ Bad.card := card_le_card inter_subset_right
    omega
  obtain ⟨e, he⟩ := card_pos.mp hrem_pos
  obtain ⟨heNu0, heNotBad⟩ := mem_sdiff.mp he
  obtain ⟨heU, hu0e⟩ := mem_filter.mp heNu0
  obtain ⟨c0, _, hec0⟩ := mem_biUnion.mp heU
  have he_not_base : e ∉ N_base c0 := fun h => hNbase_no_u0 c0 e h hu0e
  have he2 : e.card = 2 := (mem_filter.mp (hV.1 c0 hec0)).2
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
  have hvi_not : v_i ∉ ({a, b} : Block13) := fun hvi => by
    apply heNotBad; refine mem_image.mpr ⟨v_i, mem_insert_self _ _, ?_⟩
    simp only [mem_insert, mem_singleton] at hu0e hvi
    rcases hu0e with hu0a | hu0b <;> rcases hvi with hvia | hvib
    · exact absurd (hu0a.trans hvia.symm ▸ hu0Q) hvi_notQ
    · rw [← hu0a, ← hvib]
    · rw [← hu0b, ← hvia, pair_comm]
    · exact absurd (hu0b.trans hvib.symm ▸ hu0Q) hvi_notQ
  have hQ_only_u0 : ∀ x ∈ Q, x ∈ ({a, b} : Block13) → x = u0 := fun x hxQ hxe => by
    by_contra hxne
    apply heNotBad; refine mem_image.mpr ⟨x, mem_insert_of_mem (mem_erase.mpr ⟨hxne, hxQ⟩), ?_⟩
    simp only [mem_insert, mem_singleton] at hu0e hxe
    rcases hu0e with rfl | rfl <;> rcases hxe with rfl | rfl
    · exact absurd rfl hxne
    · rfl
    · exact pair_comm _ _
    · exact absurd rfl hxne
  obtain ⟨x, hxQ6, hxe⟩ := edge_hits_Q6_or_vi L c3 N_base Q v_i N hV hmin c0 {a, b} hec0 he_not_base hvi_not
  have hxu0 : x = u0 := hQ_only_u0 x (mem_filter.mp hxQ6).1 hxe
  have hrem6 := (mem_filter.mp hxQ6).2
  rw [hxu0] at hrem6
  omega

/-- Helper: moving a single edge `e = {v_i, z}` from color `c_src` to color `c_dst` (`c_src ≠ c_dst`). -/
private lemma move_vi_edge_valid (L : Finset Block13)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N_base : Fin 7 → Finset Block13)
    (Q : Finset (Fin 13)) (v_i z : Fin 13)
    (N : Fin 7 → Finset Block13)
    (hV : ValidOn L c3 N_base Q N)
    (c_src c_dst : Fin 7) (hne : c_src ≠ c_dst)
    (he_src : ({v_i, z} : Block13) ∈ N c_src)
    (hnot_base : ({v_i, z} : Block13) ∉ N_base c_src)
    (hvi_free_U : v_i ∉ colorU c3 c_dst)
    (hz_free_U : z ∉ colorU c3 c_dst)
    (hvi_free_N : ∀ f ∈ N c_dst, v_i ∉ f)
    (hz_free_N : ∀ f ∈ N c_dst, z ∉ f) :
    let N' : Fin 7 → Finset Block13 := fun c =>
      if c = c_src then (N c_src).erase {v_i, z}
      else if c = c_dst then insert {v_i, z} (N c_dst)
      else N c
    ValidOn L c3 N_base Q N' ∧
    Finset.univ.biUnion N' = Finset.univ.biUnion N ∧
    (∀ f ∈ N' c_src, v_i ∉ f) ∧
    (∀ c, (N' c).filter (fun f => v_i ∉ f) = (N c).filter (fun f => v_i ∉ f)) ∧
    (∀ c, c ≠ c_src → c ≠ c_dst → N' c = N c) := by
  intro N'
  have hU : Finset.univ.biUnion N' = Finset.univ.biUnion N := by
    ext f; simp only [N', mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨c, hc⟩; split_ifs at hc with h1 h2
      · subst h1; exact ⟨c, (mem_erase.mp hc).2⟩
      · subst h2; rcases mem_insert.mp hc with rfl | h'; exact ⟨c_src, he_src⟩; exact ⟨c, h'⟩
      · exact ⟨c, hc⟩
    · rintro ⟨c, hc⟩
      by_cases hf : f = {v_i, z}
      · subst hf; exact ⟨c_dst, by simp [hne.symm]⟩
      · refine ⟨c, ?_⟩; split_ifs with h1 h2
        · subst h1; exact mem_erase.mpr ⟨hf, hc⟩
        · subst h2; exact mem_insert_of_mem hc
        · exact hc
  have hV' : ValidOn L c3 N_base Q N' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N']; split_ifs with h1 h2
      · subst h1; exact (erase_subset _ _).trans (hV.1 c)
      · subst h2; exact insert_subset (hV.1 c_src he_src) (hV.1 c)
      · exact hV.1 c
    · intro c e₁ he₁ e₂ he₂ h12; dsimp only [N'] at he₁ he₂
      split_ifs at he₁ he₂ with h1 h2
      · subst h1; exact hV.2.1 c e₁ (mem_erase.mp he₁).2 e₂ (mem_erase.mp he₂).2 h12
      · subst h2
        rcases mem_insert.mp he₁ with rfl | h1' <;> rcases mem_insert.mp he₂ with rfl | h2'
        · exact absurd rfl h12
        · rw [Finset.disjoint_left]; intro x hx hx2
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hvi_free_N e₂ h2' hx2
          · exact hz_free_N e₂ h2' hx2
        · rw [Finset.disjoint_right]; intro x hx hx1
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hvi_free_N e₁ h1' hx1
          · exact hz_free_N e₁ h1' hx1
        · exact hV.2.1 c e₁ h1' e₂ h2' h12
      · exact hV.2.1 c e₁ he₁ e₂ he₂ h12
    · intro A f hf; dsimp only [N'] at hf; split_ifs at hf with h1 h2
      · exact hV.2.2.1 A f (h1 ▸ (mem_erase.mp hf).2)
      · rcases mem_insert.mp hf with rfl | hf'
        · rw [Finset.disjoint_right]; intro x hx hxA
          simp only [mem_insert, mem_singleton] at hx
          have hA_in : A ∈ colorBc c3 c_dst := mem_filter.mpr ⟨mem_attach _ A, h2⟩
          rcases hx with rfl | rfl
          · exact hvi_free_U (mem_biUnion.mpr ⟨A, hA_in, hxA⟩)
          · exact hz_free_U (mem_biUnion.mpr ⟨A, hA_in, hxA⟩)
        · exact hV.2.2.1 A f (h2 ▸ hf')
      · exact hV.2.2.1 A f hf
    · intro c₁ c₂ h12; rw [Finset.disjoint_left]; intro f hf1 hf2
      dsimp only [N'] at hf1 hf2
      have hsrc : ∀ c, f ∈ N' c → (f = {v_i, z} ∧ c = c_dst) ∨ (f ≠ {v_i, z} ∧ f ∈ N c) := by
        intro c hc; dsimp only [N'] at hc; split_ifs at hc with ha hb
        · subst ha; exact Or.inr ⟨(mem_erase.mp hc).1, (mem_erase.mp hc).2⟩
        · subst hb; rcases mem_insert.mp hc with rfl | hc'
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨fun h => Finset.disjoint_left.mp (hV.2.2.2.1 c c_src hne.symm) hc' (h ▸ he_src), hc'⟩
        · exact Or.inr ⟨fun h => Finset.disjoint_left.mp (hV.2.2.2.1 c c_src ha) hc (h ▸ he_src), hc⟩
      rcases hsrc c₁ hf1 with ⟨rfl, rfl⟩ | ⟨hfne, h1'⟩ <;>
      rcases hsrc c₂ hf2 with ⟨hfeq, rfl⟩ | ⟨hfne2, h2'⟩
      · exact h12 rfl
      · exact hfne2 rfl
      · exact hfne hfeq
      · exact Finset.disjoint_left.mp (hV.2.2.2.1 c₁ c₂ h12) h1' h2'
    · intro c; dsimp only [N']; split_ifs with h1 h2
      · subst h1; intro f hf; exact mem_erase.mpr ⟨fun h => hnot_base (h ▸ hf), hV.2.2.2.2.1 c hf⟩
      · subst h2; exact (hV.2.2.2.2.1 c).trans (subset_insert _ _)
      · exact hV.2.2.2.2.1 c
    · intro x hxQ; rw [hU]; exact hV.2.2.2.2.2 x hxQ
  refine ⟨hV', hU, ?_, ?_, ?_⟩
  · intro f hf; dsimp only [N'] at hf; rw [if_pos rfl] at hf
    obtain ⟨hfne, hfc⟩ := mem_erase.mp hf
    intro hvi
    exact Finset.disjoint_left.mp (hV.2.1 c_src f hfc {v_i, z} he_src hfne) hvi (mem_insert_self _ _)
  · intro c; ext f; simp only [N', mem_filter]
    split_ifs with h1 h2
    · subst h1; simp only [mem_erase]
      exact ⟨fun ⟨⟨_, hfc⟩, hnv⟩ => ⟨hfc, hnv⟩, fun ⟨hfc, hnv⟩ => ⟨⟨fun h => hnv (h ▸ mem_insert_self _ _), hfc⟩, hnv⟩⟩
    · subst h2; simp only [mem_insert]
      exact ⟨fun ⟨h, hnv⟩ => h.elim (fun heq => absurd (heq ▸ mem_insert_self _ _) hnv) (fun hfc => ⟨hfc, hnv⟩),
             fun ⟨hfc, hnv⟩ => ⟨Or.inr hfc, hnv⟩⟩
    · rfl
  · intro c h1 h2; dsimp only [N']; rw [if_neg h1, if_neg h2]

set_option maxHeartbeats 400000 in
private lemma insert_edge_reach (L : Finset Block13)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N : Fin 7 → Finset Block13)
    (hN_sub : ∀ c, N c ⊆ L.filter fun e => e.card = 2)
    (hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N (c3 A), Disjoint A.1 e)
    (hN_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))
    (e : Block13) (heL2 : e ∈ L.filter fun f => f.card = 2)
    (he_notU : e ∉ Finset.univ.biUnion N) (c0 : Fin 7)
    (hdisjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c0 → Disjoint A.1 e)
    (hdisjN : ∀ f ∈ N c0, Disjoint f e) :
    let N' : Fin 7 → Finset Block13 := fun c => if c = c0 then insert e (N c0) else N c
    (∀ c, N' c ⊆ L.filter fun f => f.card = 2) ∧
    (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ f ∈ N' (c3 A), Disjoint A.1 f) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
    Finset.univ.biUnion N' = insert e (Finset.univ.biUnion N) := by
  intro N'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c; dsimp only [N']; split_ifs with h
    · subst h; exact insert_subset heL2 (hN_sub c)
    · exact hN_sub c
  · intro c e₁ he₁ e₂ he₂ hne; dsimp only [N'] at he₁ he₂; split_ifs at he₁ he₂ with h
    · subst h; rcases mem_insert.mp he₁ with rfl | h1 <;> rcases mem_insert.mp he₂ with rfl | h2
      · exact absurd rfl hne
      · exact (hdisjN e₂ h2).symm
      · exact hdisjN e₁ h1
      · exact hN_match c e₁ h1 e₂ h2 hne
    · exact hN_match c e₁ he₁ e₂ he₂ hne
  · intro A f hf; dsimp only [N'] at hf; split_ifs at hf with h
    · rcases mem_insert.mp hf with rfl | hf'
      · exact hdisjB A h
      · exact hN_disjB A f (h ▸ hf')
    · exact hN_disjB A f hf
  · intro c₁ c₂ hne; rw [Finset.disjoint_left]; intro f hf1 hf2
    dsimp only [N'] at hf1 hf2
    have hsrc : ∀ c, f ∈ (if c = c0 then insert e (N c0) else N c) → (f = e ∧ c = c0) ∨ f ∈ N c := fun c hc => by
      split_ifs at hc with h
      · subst h; rcases mem_insert.mp hc with rfl | h'; exact Or.inl ⟨rfl, rfl⟩; exact Or.inr h'
      · exact Or.inr hc
    rcases hsrc c₁ hf1 with ⟨rfl, rfl⟩ | h1 <;> rcases hsrc c₂ hf2 with ⟨h2, rfl⟩ | h2
    · exact hne rfl
    · exact he_notU (mem_biUnion.mpr ⟨c₂, mem_univ _, h2⟩)
    · exact he_notU (mem_biUnion.mpr ⟨c₁, mem_univ _, h2 ▸ h1⟩)
    · exact Finset.disjoint_left.mp (hN_pdisj c₁ c₂ hne) h1 h2
  · ext f; simp only [N', mem_biUnion, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨c, hc⟩; split_ifs at hc with h
      · subst h; rcases mem_insert.mp hc with rfl | h'; exact Or.inl rfl; exact Or.inr ⟨c, h'⟩
      · exact Or.inr ⟨c, hc⟩
    · rintro (rfl | ⟨c, hc⟩)
      · exact ⟨c0, by rw [if_pos rfl]; exact mem_insert_self _ _⟩
      · refine ⟨c, ?_⟩; split_ifs with h; exact mem_insert_of_mem (h ▸ hc); exact hc

set_option maxHeartbeats 800000 in
/-- Core `C_reach` closure and `Q_6` zero-kickout blocking theorem! -/
private lemma reach_closure_props (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N_base : Fin 7 → Finset Block13)
    (hNb_sub : ∀ c, N_base c ⊆ L.filter fun e => e.card = 2)
    (hNb_match : ∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNb_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N_base (c3 A), Disjoint A.1 e)
    (hNb_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂))
    (Q : Finset (Fin 13)) (v_i : Fin 13)
    (N : Fin 7 → Finset Block13)
    (hV : ValidOn L c3 N_base Q N)
    (hmin : ∀ N', ValidOn L c3 N_base Q N' → scoreN L v_i N ≤ scoreN L v_i N')
    (hrem_ge7 : 7 ≤ remN L N v_i) :
    let av : Finset (Fin 7) := Finset.univ.filter fun c => v_i ∉ colorU c3 c ∧ ∀ e ∈ N_base c, v_i ∉ e
    let C0 : Finset (Fin 7) := av.filter fun c => ∀ e ∈ N c, v_i ∉ e
    let step : Finset (Fin 7) → Finset (Fin 7) := fun S =>
      S ∪ av.filter fun c' => ∃ z : Fin 13, ({v_i, z} : Block13) ∈ N c' ∧
        ∃ c ∈ S, z ∉ colorU c3 c ∧ ∀ f ∈ N c, z ∉ f
    let C_reach : Finset (Fin 7) := (step^[7]) C0
    let A_uncov : Finset (Fin 13) := Finset.univ.filter fun w =>
      ({v_i, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
    let A_cov : Finset (Fin 13) := Finset.univ.filter fun w =>
      ∃ c' ∈ av \ C_reach, ({v_i, w} : Block13) ∈ N c'
    let Q_6 : Finset (Fin 13) := Q.filter fun x => remN L N x = 6
    let N_noVi : Fin 7 → Finset Block13 := fun c => (N c).filter fun e => v_i ∉ e
    let N_nonBase : Fin 7 → Finset Block13 := fun c => N_noVi c \ N_base c
    av.card + (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card +
      ((Finset.univ.biUnion N_base).filter fun e => v_i ∈ e).card = 7 ∧
    C0 ⊆ C_reach ∧ C_reach ⊆ av ∧ 1 ≤ C_reach.card ∧
    A_uncov.card = remN L N v_i ∧
    A_cov.card = (av \ C_reach).card ∧
    Disjoint A_uncov A_cov ∧
    (∀ w ∈ A_uncov ∪ A_cov, ({v_i, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N_base) ∧
    (∀ c ∈ C_reach, ∃ N', ValidOn L c3 N_base Q N' ∧ Finset.univ.biUnion N' = Finset.univ.biUnion N ∧
      (∀ f ∈ N' c, v_i ∉ f) ∧ (∀ c', (N' c').filter (fun f => v_i ∉ f) = N_noVi c')) ∧
    (∀ c ∈ C_reach, ∀ y ∈ A_uncov, y ∈ colorU c3 c ∨ ∃ e ∈ N_noVi c, y ∈ e) ∧
    (∀ c ∈ C_reach, ∀ z ∈ A_cov, z ∈ colorU c3 c ∨ ∃ e ∈ N_noVi c, z ∈ e) ∧
    (∀ c ∈ C_reach, ∀ e ∈ N_nonBase c, ∀ y ∈ e, y ∈ A_uncov → ∃ w ∈ e, w ≠ y ∧ w ∈ Q_6) := by
  intro av C0 step C_reach A_uncov A_cov Q_6 N_noVi N_nonBase
  -- 1. Count |av|: forbidden colors = blocks at v_i + N_base edges at v_i (all pairwise distinct!)
  have hav_card : av.card + (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card +
      ((Finset.univ.biUnion N_base).filter fun e => v_i ∈ e).card = 7 := by
    let L3 := L.filter fun b => 3 ≤ b.card
    let Bvi := L3.attach.filter fun A => v_i ∈ A.1
    let Evi := (Finset.univ.biUnion N_base).filter fun e => v_i ∈ e
    let F_B := Bvi.image c3
    let F_E := Finset.univ.filter fun c : Fin 7 => ∃ e ∈ N_base c, v_i ∈ e
    have hFB_card : F_B.card = (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card := by
      have hinj : Set.InjOn c3 (Bvi : Set ↑L3) := fun A hA B hB heq => by
        by_contra hne
        exact hc3 A B hne ⟨v_i, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ heq
      rw [card_image_of_injOn hinj]
      have hb : Bvi.card = (L3.filter fun b => v_i ∈ b).card :=
        Finset.card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
      rw [hb]
      have hsp : L3.filter (fun b => v_i ∈ b) =
          (L.filter fun b => b.card = 4 ∧ v_i ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ v_i ∈ b) := by
        ext b; simp only [L3, mem_filter, mem_union]
        constructor
        · rintro ⟨⟨hbL, hb3⟩, hvb⟩; have := hb4 b hbL
          by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
        · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨⟨hbL, by omega⟩, hvb⟩
      have hd : Disjoint (L.filter fun b => b.card = 4 ∧ v_i ∈ b) (L.filter fun b => b.card = 3 ∧ v_i ∈ b) :=
        Finset.disjoint_left.mpr fun b h4 h3 => by have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
      rw [hsp, card_union_of_disjoint hd]
    have hFE_card : F_E.card = Evi.card := by
      have hex : ∀ c ∈ F_E, ∃ e ∈ Evi, e ∈ N_base c := fun c hc => by
        obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
        exact ⟨e, mem_filter.mpr ⟨mem_biUnion.mpr ⟨c, mem_univ c, heN⟩, hve⟩, heN⟩
      choose ff hffE hffN using hex
      refine le_antisymm ?_ ?_
      · exact Finset.card_le_card_of_injOn (fun c => if h : c ∈ F_E then ff c h else ∅)
          (fun c hc => by have hc' := Finset.mem_coe.mp hc; simp only [Finset.mem_coe, dif_pos hc']; exact hffE c hc')
          (fun c₁ hc₁ c₂ hc₂ heq => by
            have hc₁' := Finset.mem_coe.mp hc₁; have hc₂' := Finset.mem_coe.mp hc₂
            simp only [dif_pos hc₁', dif_pos hc₂'] at heq
            by_contra hne
            exact Finset.disjoint_left.mp (hNb_pdisj c₁ c₂ hne) (hffN c₁ hc₁') (heq ▸ hffN c₂ hc₂'))
      · have hex2 : ∀ e ∈ Evi, ∃ c ∈ F_E, e ∈ N_base c := fun e he => by
          obtain ⟨heU, hve⟩ := mem_filter.mp he
          obtain ⟨c, _, heN⟩ := mem_biUnion.mp heU
          exact ⟨c, mem_filter.mpr ⟨mem_univ c, e, heN, hve⟩, heN⟩
        choose cc hccF hccN using hex2
        exact Finset.card_le_card_of_injOn (fun e => if h : e ∈ Evi then cc e h else 0)
          (fun e he => by have he' := Finset.mem_coe.mp he; simp only [Finset.mem_coe, dif_pos he']; exact hccF e he')
          (fun e₁ he₁ e₂ he₂ heq => by
            have he₁' := Finset.mem_coe.mp he₁; have he₂' := Finset.mem_coe.mp he₂
            simp only [dif_pos he₁', dif_pos he₂'] at heq
            by_contra hne
            exact Finset.disjoint_left.mp (hNb_match _ e₁ (hccN e₁ he₁') e₂ (heq ▸ hccN e₂ he₂') hne)
              (mem_filter.mp he₁').2 (mem_filter.mp he₂').2)
    have hdisj_FE : Disjoint F_B F_E := Finset.disjoint_left.mpr fun c hB hE => by
      obtain ⟨A, hAB, rfl⟩ := mem_image.mp hB
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp hE).2
      exact Finset.disjoint_left.mp (hNb_disjB A e heN) (mem_filter.mp hAB).2 hve
    have hav_eq : av = Finset.univ \ (F_B ∪ F_E) := by
      ext c
      simp only [av, mem_filter, mem_sdiff, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨hU, hE⟩; push Not
        refine ⟨fun hB => ?_, fun hF => ?_⟩
        · obtain ⟨A, hAB, rfl⟩ := mem_image.mp hB
          exact hU (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ A, rfl⟩, (mem_filter.mp hAB).2⟩)
        · obtain ⟨e, heN, hve⟩ := (mem_filter.mp hF).2
          exact hE e heN hve
      · intro hnot; push Not at hnot
        refine ⟨fun hU => ?_, fun e heN hve => hnot.2 (mem_filter.mpr ⟨mem_univ c, e, heN, hve⟩)⟩
        obtain ⟨A, hA, hAv⟩ := mem_biUnion.mp hU
        exact hnot.1 (mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ A, hAv⟩, (mem_filter.mp hA).2⟩)
    have hcard_sdiff := card_sdiff_of_subset (subset_univ (F_B ∪ F_E))
    rw [← hav_eq, card_union_of_disjoint hdisj_FE, card_univ, Fintype.card_fin] at hcard_sdiff
    have hle7 : F_B.card + F_E.card ≤ 7 := by
      rw [← card_union_of_disjoint hdisj_FE]
      exact (card_le_card (subset_univ _)).trans (by simp)
    change av.card + (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card + Evi.card = 7
    omega
  -- 2. Basic properties of step and C_reach
  have hstep_mono : ∀ S, S ⊆ step S := fun _ => subset_union_left
  have hstep_sub : ∀ S, S ⊆ av → step S ⊆ av := fun S hS => union_subset hS (filter_subset _ _)
  have hiter_sub : ∀ k, (step^[k]) C0 ⊆ av := fun k => by
    induction k with
    | zero => exact filter_subset _ _
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep_sub _ ih
  have hiter_mono : ∀ k, (step^[k]) C0 ⊆ (step^[k + 1]) C0 := fun k => by
    rw [Function.iterate_succ_apply']; exact hstep_mono _
  have hC0_sub : C0 ⊆ C_reach := by
    have hmono : ∀ k, C0 ⊆ (step^[k]) C0 := fun k => by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih => exact ih.trans (hiter_mono k)
    exact hmono 7
  have hCr_sub : C_reach ⊆ av := hiter_sub 7
  -- 3. C0 is nonempty (so 1 ≤ C_reach.card)!
  have hC0_pos : 1 ≤ C0.card := by
    -- Every c ∈ av \ C0 has an edge of (⋃ N \ ⋃ N_base) containing v_i!
    -- Count: |(L2 at v_i) \ ⋃ N_base| = d2(v_i) - debv, and remN L N v_i ≥ 7,
    -- so |av \ C0| ≤ d2(v_i) - debv - 7 < 7 - d4v - d3v - debv = av.card!
    have h12 : (L.filter fun e => e.card = 2 ∧ v_i ∈ e).card +
        3 * (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 12 := by
      convert deg_eq_12_gen L hsize hlin hcov hb4 v_i
    let Evi_all := L.filter fun e => e.card = 2 ∧ v_i ∈ e
    let Evi_nb := (Finset.univ.biUnion N_base).filter fun e => v_i ∈ e
    let Evi_av := ((Finset.univ.biUnion N) \ Finset.univ.biUnion N_base).filter fun e => v_i ∈ e
    have hcov_card : (av \ C0).card ≤ Evi_av.card := by
      have hex : ∀ c ∈ av \ C0, ∃ e ∈ Evi_av, e ∈ N c := fun c hc => by
        obtain ⟨hc_av, hc_not⟩ := mem_sdiff.mp hc
        have hnot_all : ¬ ∀ e ∈ N c, v_i ∉ e := fun h => hc_not (mem_filter.mpr ⟨hc_av, h⟩)
        push Not at hnot_all
        obtain ⟨e, heN, hve⟩ := hnot_all
        have he_not_nb : e ∉ Finset.univ.biUnion N_base := by
          intro hU; obtain ⟨c', _, he'⟩ := mem_biUnion.mp hU
          by_cases hcc : c' = c
          · exact (mem_filter.mp hc_av).2.2 e (hcc ▸ he') hve
          · exact Finset.disjoint_left.mp (hV.2.2.2.1 c c' (Ne.symm hcc)) heN (hV.2.2.2.2.1 c' he')
        exact ⟨e, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨c, mem_univ c, heN⟩, he_not_nb⟩, hve⟩, heN⟩
      choose ff hffE hffN using hex
      exact Finset.card_le_card_of_injOn (fun c => if h : c ∈ av \ C0 then ff c h else ∅)
        (fun c hc => by have hc' := Finset.mem_coe.mp hc; simp only [Finset.mem_coe, dif_pos hc']; exact hffE c hc')
        (fun c₁ hc₁ c₂ hc₂ heq => by
          have hc₁' := Finset.mem_coe.mp hc₁; have hc₂' := Finset.mem_coe.mp hc₂
          simp only [dif_pos hc₁', dif_pos hc₂'] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hV.2.2.2.1 c₁ c₂ hne) (hffN c₁ hc₁') (heq ▸ hffN c₂ hc₂'))
    have hEvi_part : Evi_av.card + Evi_nb.card + remN L N v_i ≤ Evi_all.card := by
      have hdisj1 : Disjoint Evi_av Evi_nb :=
        Finset.disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      have hdisj2 : Disjoint (Evi_av ∪ Evi_nb) (Evi_all \ Finset.univ.biUnion N) :=
        Finset.disjoint_left.mpr fun e h1 h2 => by
          have hnotU := (mem_sdiff.mp h2).2
          rcases mem_union.mp h1 with ha | hb
          · exact hnotU (mem_sdiff.mp (mem_filter.mp ha).1).1
          · obtain ⟨c, _, hec⟩ := mem_biUnion.mp (mem_filter.mp hb).1
            exact hnotU (mem_biUnion.mpr ⟨c, mem_univ c, hV.2.2.2.2.1 c hec⟩)
      have hsub : (Evi_av ∪ Evi_nb) ∪ (Evi_all \ Finset.univ.biUnion N) ⊆ Evi_all := by
        refine union_subset (union_subset ?_ ?_) sdiff_subset
        · intro e he
          obtain ⟨c, _, hec⟩ := mem_biUnion.mp (mem_sdiff.mp (mem_filter.mp he).1).1
          exact mem_filter.mpr ⟨(mem_filter.mp (hV.1 c hec)).1, (mem_filter.mp (hV.1 c hec)).2, (mem_filter.mp he).2⟩
        · intro e he
          obtain ⟨c, _, hec⟩ := mem_biUnion.mp (mem_filter.mp he).1
          exact mem_filter.mpr ⟨(mem_filter.mp (hNb_sub c hec)).1, (mem_filter.mp (hNb_sub c hec)).2, (mem_filter.mp he).2⟩
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1] at hle
      exact hle
    have hcs := card_sdiff_add_card_eq_card (filter_subset (fun c => ∀ e ∈ N c, v_i ∉ e) av)
    change (av \ C0).card + C0.card = av.card at hcs
    change Evi_all.card + 3 * (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card +
      2 * (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 12 at h12
    have hav' : av.card + (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card + Evi_nb.card = 7 := hav_card
    omega
  have hCr_pos : 1 ≤ C_reach.card := hC0_pos.trans (card_le_card hC0_sub)
  -- 4. Fixed point of step at C_reach!
  have hfix : step C_reach = C_reach := by
    by_contra hne
    -- If step (step^[k] C0) = step^[k] C0 for some k < 7, then C_reach is already a fixed point!
    have hstrict : ∀ k < 7, ((step^[k]) C0).card < ((step^[k + 1]) C0).card := by
      intro k hk
      apply card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hiter_mono k, fun heq => hne ?_⟩
      -- If step (step^[k] C0) = step^[k] C0, then step^[m] C0 = step^[k] C0 for all m ≥ k!
      have hconst : ∀ d, (step^[k + d]) C0 = (step^[k]) C0 := fun d => by
        induction d with
        | zero => rfl
        | succ d ih =>
          rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply', ih]
          rw [← Function.iterate_succ_apply' step k C0]; exact heq.symm
      have h7 : C_reach = (step^[k]) C0 := by
        have := hconst (7 - k); rw [show k + (7 - k) = 7 by omega] at this; exact this
      rw [h7, ← Function.iterate_succ_apply' step k C0]; exact heq.symm
    have hge : ∀ k ≤ 7, C0.card + k ≤ ((step^[k]) C0).card := fun k hk => by
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (by omega); have h2 := hstrict k (by omega); omega
    have h8 : 8 ≤ C_reach.card := by
      have := hge 7 (le_refl 7)
      change 8 ≤ ((step^[7]) C0).card
      omega
    have hle7 : C_reach.card ≤ 7 := (card_le_card (subset_univ _)).trans (by simp)
    omega
  -- 5. Reachability induction: for every k and c ∈ step^[k] C0, there is a valid N' freeing v_i in c!
  have hreach_ind : ∀ k, ∀ c ∈ (step^[k]) C0,
      ∃ N', ValidOn L c3 N_base Q N' ∧
        Finset.univ.biUnion N' = Finset.univ.biUnion N ∧
        (∀ f ∈ N' c, v_i ∉ f) ∧
        (∀ c', (N' c').filter (fun f => v_i ∉ f) = N_noVi c') ∧
        (∀ c', c' ∉ (step^[k]) C0 → N' c' = N c') := by
    intro k; induction k with
    | zero =>
      intro c hc
      exact ⟨N, hV, rfl, (mem_filter.mp hc).2, fun _ => rfl, fun _ _ => rfl⟩
    | succ k ih =>
      intro c' hc'
      rw [Function.iterate_succ_apply'] at hc'
      by_cases hprev : c' ∈ (step^[k]) C0
      · obtain ⟨N', h1, h2, h3, h4, h5⟩ := ih c' hprev
        exact ⟨N', h1, h2, h3, h4, fun c'' hc'' => h5 c'' (fun h => hc'' (hiter_mono k h))⟩
      · have hfilt : c' ∈ av.filter fun c' => ∃ z : Fin 13, ({v_i, z} : Block13) ∈ N c' ∧
            ∃ c ∈ (step^[k]) C0, z ∉ colorU c3 c ∧ ∀ f ∈ N c, z ∉ f := by
          rcases mem_union.mp hc' with h | h; exact absurd h hprev; exact h
        obtain ⟨hc'_av, z, hez, c, hc_prev, hzU, hzN⟩ := mem_filter.mp hfilt
        obtain ⟨N1, hV1, hU1, hfree1, hnoVi1, hkeep1⟩ := ih c hc_prev
        have hne : c' ≠ c := fun h => hprev (h ▸ hc_prev)
        have hez1 : ({v_i, z} : Block13) ∈ N1 c' := (hkeep1 c' hprev).symm ▸ hez
        have hnot_base : ({v_i, z} : Block13) ∉ N_base c' :=
          fun h => (mem_filter.mp hc'_av).2.2 {v_i, z} h (mem_insert_self _ _)
        have hvi_U_c : v_i ∉ colorU c3 c := (mem_filter.mp (hiter_sub k hc_prev)).2.1
        have hz_free_N1 : ∀ f ∈ N1 c, z ∉ f := fun f hf => by
          have hf_noVi : f ∈ (N1 c).filter fun g => v_i ∉ g := mem_filter.mpr ⟨hf, hfree1 f hf⟩
          rw [hnoVi1 c] at hf_noVi
          exact hzN f (mem_filter.mp hf_noVi).1
        obtain ⟨hV2, hU2, hfree2, hnoVi2, hkeep2⟩ :=
          move_vi_edge_valid L c3 N_base Q v_i z N1 hV1 c' c hne hez1 hnot_base hvi_U_c hzU hfree1 hz_free_N1
        refine ⟨_, hV2, hU2.trans hU1, hfree2, fun c'' => (hnoVi2 c'').trans (hnoVi1 c''), fun c'' hc'' => ?_⟩
        have hc''_ne1 : c'' ≠ c' := fun h => by
          rw [Function.iterate_succ_apply'] at hc''
          exact hc'' (h ▸ hc')
        have hc''_ne2 : c'' ≠ c := fun h => hc'' (h ▸ hiter_mono k hc_prev)
        have hc''_not_prev : c'' ∉ (step^[k]) C0 := fun h => hc'' (hiter_mono k h)
        exact (hkeep2 c'' hc''_ne1 hc''_ne2).trans (hkeep1 c'' hc''_not_prev)
  have hreach : ∀ c ∈ C_reach, ∃ N', ValidOn L c3 N_base Q N' ∧ Finset.univ.biUnion N' = Finset.univ.biUnion N ∧
      (∀ f ∈ N' c, v_i ∉ f) ∧ (∀ c', (N' c').filter (fun f => v_i ∉ f) = N_noVi c') :=
    fun c hc => by obtain ⟨N', h1, h2, h3, h4, _⟩ := hreach_ind 7 c hc; exact ⟨N', h1, h2, h3, h4⟩
  -- 6. Cardinalities of A_uncov and A_cov
  have hAu_card : A_uncov.card = remN L N v_i := by
    unfold remN
    refine Finset.card_bij (fun w _ => ({v_i, w} : Block13)) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hL2, hnotU⟩ := mem_sdiff.mp (mem_filter.mp hw).2
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hL2).1, (mem_filter.mp hL2).2, mem_insert_self _ _⟩, hnotU⟩
    · intro w1 hw1 w2 hw2 heq
      have h2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw1).2).1).2
      have hne1 : v_i ≠ w1 := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
      have hm : w1 ∈ ({v_i, w2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self w1)
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h; exact absurd h.symm hne1; exact h
    · intro e he
      obtain ⟨heL2, hnotU⟩ := mem_sdiff.mp he
      obtain ⟨heL, he2, hve⟩ := mem_filter.mp heL2
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
      simp only [mem_insert, mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, mem_filter.mpr ⟨mem_univ b, mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, card_pair hab⟩, hnotU⟩⟩, rfl⟩
      · exact ⟨a, mem_filter.mpr ⟨mem_univ a, mem_sdiff.mpr ⟨mem_filter.mpr ⟨pair_comm a v_i ▸ heL, by rw [pair_comm]; exact card_pair hab⟩,
          by rw [pair_comm]; exact hnotU⟩⟩, pair_comm _ _⟩
  have hAc_card : A_cov.card = (av \ C_reach).card := by
    -- Every c' ∈ av \ C_reach has a unique w ∈ A_cov with {v_i, w} ∈ N c' (since C0 ⊆ C_reach)!
    have hex_w : ∀ c' ∈ av \ C_reach, ∃ w : Fin 13, ({v_i, w} : Block13) ∈ N c' := fun c' hc' => by
      obtain ⟨hc'_av, hc'_not⟩ := mem_sdiff.mp hc'
      have hc'_not0 : c' ∉ C0 := fun h => hc'_not (hC0_sub h)
      have hnot_all : ¬ ∀ e ∈ N c', v_i ∉ e := fun h => hc'_not0 (mem_filter.mpr ⟨hc'_av, h⟩)
      push Not at hnot_all
      obtain ⟨e, heN, hve⟩ := hnot_all
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (hV.1 c' heN)).2
      simp only [mem_insert, mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, heN⟩
      · exact ⟨a, pair_comm v_i a ▸ heN⟩
    choose wOf hwOf using hex_w
    symm
    refine Finset.card_bij (fun c' hc' => wOf c' hc') ?_ ?_ ?_
    · intro c' hc'; exact mem_filter.mpr ⟨mem_univ _, c', hc', hwOf c' hc'⟩
    · intro c1 hc1 c2 hc2 heq
      by_contra hne
      have h1 := hwOf c1 hc1; have h2 := hwOf c2 hc2; rw [← heq] at h2
      exact Finset.disjoint_left.mp (hV.2.2.2.1 c1 c2 hne) h1 h2
    · intro w hw
      obtain ⟨c', hc', hwc'⟩ := (mem_filter.mp hw).2
      refine ⟨c', hc', ?_⟩
      have h1 := hwOf c' hc'
      have hne_w : v_i ≠ w := fun h => by
        have := (mem_filter.mp (hV.1 c' hwc')).2; rw [h, pair_eq_singleton, card_singleton] at this; omega
      have heq_e : ({v_i, wOf c' hc'} : Block13) = {v_i, w} := by
        by_contra hne_e
        exact Finset.disjoint_left.mp (hV.2.1 c' _ h1 _ hwc' hne_e) (mem_insert_self _ _) (mem_insert_self _ _)
      have hm : wOf c' hc' ∈ ({v_i, w} : Block13) := heq_e ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exfalso; have := (mem_filter.mp (hV.1 c' h1)).2; rw [h, pair_eq_singleton, card_singleton] at this; omega
      · exact h
  have hdisj_AC : Disjoint A_uncov A_cov := Finset.disjoint_left.mpr fun w hu hc => by
    obtain ⟨c', _, hwc'⟩ := (mem_filter.mp hc).2
    exact (mem_sdiff.mp (mem_filter.mp hu).2).2 (mem_biUnion.mpr ⟨c', mem_univ c', hwc'⟩)
  have hAC_sub : ∀ w ∈ A_uncov ∪ A_cov, ({v_i, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N_base := by
    intro w hw; rcases mem_union.mp hw with hu | hc
    · obtain ⟨hL2, hnotU⟩ := mem_sdiff.mp (mem_filter.mp hu).2
      refine mem_sdiff.mpr ⟨hL2, fun hNb => hnotU ?_⟩
      obtain ⟨c, _, hec⟩ := mem_biUnion.mp hNb
      exact mem_biUnion.mpr ⟨c, mem_univ c, hV.2.2.2.2.1 c hec⟩
    · obtain ⟨c', hc', hwc'⟩ := (mem_filter.mp hc).2
      refine mem_sdiff.mpr ⟨hV.1 c' hwc', fun hNb => ?_⟩
      obtain ⟨c, _, hec⟩ := mem_biUnion.mp hNb
      by_cases hcc : c = c'
      · exact (mem_filter.mp (mem_sdiff.mp hc').1).2.2 {v_i, w} (hcc ▸ hec) (mem_insert_self _ _)
      · exact Finset.disjoint_left.mp (hV.2.2.2.1 c c' hcc) (hV.2.2.2.2.1 c hec) hwc'
  -- 7. Blocking on A_uncov for every c ∈ C_reach!
  have hblock_u : ∀ c ∈ C_reach, ∀ y ∈ A_uncov, y ∈ colorU c3 c ∨ ∃ e ∈ N_noVi c, y ∈ e := by
    intro c hc y hy
    by_contra hfree; push Not at hfree
    obtain ⟨hyU, hyN⟩ := hfree
    obtain ⟨N', hV', hU', hfree', hnoVi'⟩ := hreach c hc
    have hviU : v_i ∉ colorU c3 c := (mem_filter.mp (hCr_sub hc)).2.1
    have hy_L2 : ({v_i, y} : Block13) ∈ L.filter fun e => e.card = 2 := (mem_sdiff.mp (mem_filter.mp hy).2).1
    have hy_notU : ({v_i, y} : Block13) ∉ Finset.univ.biUnion N' := by
      rw [hU']; exact (mem_sdiff.mp (mem_filter.mp hy).2).2
    have hdisjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c → Disjoint A.1 {v_i, y} := fun A hAc => by
      rw [Finset.disjoint_right]; intro x hx hxA
      have hA_in : A ∈ colorBc c3 c := mem_filter.mpr ⟨mem_attach _ A, hAc⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hviU (mem_biUnion.mpr ⟨A, hA_in, hxA⟩)
      · exact hyU (mem_biUnion.mpr ⟨A, hA_in, hxA⟩)
    have hdisjN : ∀ f ∈ N' c, Disjoint f {v_i, y} := fun f hf => by
      rw [Finset.disjoint_right]; intro x hx hxf
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hfree' f hf hxf
      · have hf_nv : f ∈ N_noVi c := by rw [← hnoVi' c]; exact mem_filter.mpr ⟨hf, hfree' f hf⟩
        exact hyN f hf_nv hxf
    have hins := insert_edge_reach L c3 N' hV'.1 hV'.2.1 hV'.2.2.1 hV'.2.2.2.1 {v_i, y} hy_L2 hy_notU c hdisjB hdisjN
    let N'' : Fin 7 → Finset Block13 := fun c' => if c' = c then insert {v_i, y} (N' c) else N' c'
    have hV'' : ValidOn L c3 N_base Q N'' := by
      refine ⟨hins.1, hins.2.1, hins.2.2.1, hins.2.2.2.1, fun c' => ?_, fun x hxQ => ?_⟩
      · dsimp only [N'']; split_ifs with hcc
        · subst hcc; exact (hV'.2.2.2.2.1 c').trans (subset_insert _ _)
        · exact hV'.2.2.2.2.1 c'
      · have hrem := remN_insert_edge L N' N'' {v_i, y} hy_notU hy_L2 hins.2.2.2.2 x
        have hx' := hV'.2.2.2.2.2 x hxQ
        change remN L N'' x ≤ 6; change remN L N' x ≤ 6 at hx'; omega
    have hsc := hmin N'' hV''
    unfold scoreN at hsc
    have hrv_eq : remN L N' v_i = remN L N v_i := by unfold remN; rw [hU']
    have hrv'' := remN_insert_edge L N' N'' {v_i, y} hy_notU hy_L2 hins.2.2.2.2 v_i
    simp only [mem_insert_self, ↓reduceIte] at hrv''
    have hlt100 := biUnion_card_lt_100 L N'' hV''.1
    omega
  -- 8. Blocking on A_cov for every c ∈ C_reach!
  have hblock_c : ∀ c ∈ C_reach, ∀ z ∈ A_cov, z ∈ colorU c3 c ∨ ∃ e ∈ N_noVi c, z ∈ e := by
    intro c hc z hz
    obtain ⟨c', hc', hzc'⟩ := (mem_filter.mp hz).2
    obtain ⟨hc'_av, hc'_not⟩ := mem_sdiff.mp hc'
    by_contra hfree; push Not at hfree
    obtain ⟨hzU, hz_noVi⟩ := hfree
    have hz_allN : ∀ f ∈ N c, z ∉ f := fun f hf hzf => by
      by_cases hvf : v_i ∈ f
      · have hfeq : f = {v_i, z} := by
          have hf2 : f.card = 2 := (mem_filter.mp (hV.1 c hf)).2
          have hne_vz : v_i ≠ z := fun h => by
            have := (mem_filter.mp (hV.1 c' hzc')).2; rw [h, pair_eq_singleton, card_singleton] at this; omega
          symm; refine eq_of_subset_of_card_le ?_ (by rw [hf2, card_pair hne_vz])
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hcc : c ≠ c' := fun h => hc'_not (h ▸ hc)
        exact Finset.disjoint_left.mp (hV.2.2.2.1 c c' hcc) (hfeq ▸ hf) hzc'
      · exact hz_noVi f (mem_filter.mpr ⟨hf, hvf⟩) hzf
    have hc'_in_step : c' ∈ step C_reach :=
      mem_union_right _ (mem_filter.mpr ⟨hc'_av, z, hzc', c, hc, hzU, hz_allN⟩)
    rw [hfix] at hc'_in_step
    exact hc'_not hc'_in_step
  -- 9. Zero-kickout swap lemma on A_uncov for every c ∈ C_reach and e ∈ N_nonBase c!
  have hswap : ∀ c ∈ C_reach, ∀ e ∈ N_nonBase c, ∀ y ∈ e, y ∈ A_uncov → ∃ w ∈ e, w ≠ y ∧ w ∈ Q_6 := by
    intro c hc e he y hye hyA
    obtain ⟨he_nv, he_not_nb⟩ := mem_sdiff.mp he
    obtain ⟨heN, hvi_not_e⟩ := mem_filter.mp he_nv
    obtain ⟨a, b, hab, he_eq⟩ := card_eq_two.mp (mem_filter.mp (hV.1 c heN)).2
    have hy_ab : y ∈ ({a, b} : Block13) := he_eq ▸ hye
    simp only [mem_insert, mem_singleton] at hy_ab
    -- Let w be the other endpoint of e!
    have hex_w : ∃ w : Fin 13, w ≠ y ∧ e = {y, w} := by
      rcases hy_ab with rfl | rfl
      · exact ⟨b, hab.symm, he_eq⟩
      · exact ⟨a, hab, he_eq.trans (pair_comm _ _)⟩
    obtain ⟨w, hwy, he_yw⟩ := hex_w
    refine ⟨w, he_yw ▸ mem_insert_of_mem (mem_singleton_self w), hwy, ?_⟩
    by_contra hw_not_Q6
    obtain ⟨N', hV', hU', hfree', hnoVi'⟩ := hreach c hc
    have heN' : e ∈ N' c := by
      have h1 : e ∈ (N' c).filter fun f => v_i ∉ f := by rw [hnoVi' c]; exact he_nv
      exact (mem_filter.mp h1).1
    have hviU : v_i ∉ colorU c3 c := (mem_filter.mp (hCr_sub hc)).2.1
    have hyU : y ∉ colorU c3 c := fun hyU => by
      obtain ⟨A, hA, hyA'⟩ := mem_biUnion.mp hyU
      exact Finset.disjoint_left.mp (hV'.2.2.1 A e ((mem_filter.mp hA).2.symm ▸ heN')) hyA' hye
    have hviy_L2 : ({v_i, y} : Block13) ∈ L.filter fun f => f.card = 2 := (mem_sdiff.mp (mem_filter.mp hyA).2).1
    have hviy_notU : ({v_i, y} : Block13) ∉ Finset.univ.biUnion N' := by
      rw [hU']; exact (mem_sdiff.mp (mem_filter.mp hyA).2).2
    let N'' : Fin 7 → Finset Block13 := fun c' => if c' = c then insert {v_i, y} ((N' c).erase e) else N' c'
    have hU'' : Finset.univ.biUnion N'' = insert {v_i, y} ((Finset.univ.biUnion N').erase e) :=
      biUnion_swap_edge N' hV'.2.2.2.1 c e {v_i, y} heN' hviy_notU
    have hV'' : ValidOn L c3 N_base Q N'' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c'; dsimp only [N'']; split_ifs with hcc
        · subst hcc; exact insert_subset hviy_L2 ((erase_subset _ _).trans (hV'.1 c'))
        · exact hV'.1 c'
      · intro c' e₁ he₁ e₂ he₂ h12; dsimp only [N''] at he₁ he₂
        split_ifs at he₁ he₂ with hcc
        · subst hcc
          rcases mem_insert.mp he₁ with rfl | h1' <;> rcases mem_insert.mp he₂ with rfl | h2'
          · exact absurd rfl h12
          · rw [Finset.disjoint_left]; intro x hx hx2
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hfree' e₂ (mem_erase.mp h2').2 hx2
            · exact Finset.disjoint_left.mp (hV'.2.1 c' e heN' e₂ (mem_erase.mp h2').2 (mem_erase.mp h2').1.symm) hye hx2
          · rw [Finset.disjoint_right]; intro x hx hx1
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hfree' e₁ (mem_erase.mp h1').2 hx1
            · exact Finset.disjoint_left.mp (hV'.2.1 c' e heN' e₁ (mem_erase.mp h1').2 (mem_erase.mp h1').1.symm) hye hx1
          · exact hV'.2.1 c' e₁ (mem_erase.mp h1').2 e₂ (mem_erase.mp h2').2 h12
        · exact hV'.2.1 c' e₁ he₁ e₂ he₂ h12
      · intro A f hf; dsimp only [N''] at hf; split_ifs at hf with hcc
        · rcases mem_insert.mp hf with rfl | hf'
          · rw [Finset.disjoint_right]; intro x hx hxA
            have hA_in : A ∈ colorBc c3 c := mem_filter.mpr ⟨mem_attach _ A, hcc⟩
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hviU (mem_biUnion.mpr ⟨A, hA_in, hxA⟩)
            · exact hyU (mem_biUnion.mpr ⟨A, hA_in, hxA⟩)
          · exact hV'.2.2.1 A f (hcc ▸ (mem_erase.mp hf').2)
        · exact hV'.2.2.1 A f hf
      · intro c₁ c₂ h12; rw [Finset.disjoint_left]; intro f hf1 hf2
        dsimp only [N''] at hf1 hf2
        have hsrc : ∀ c', f ∈ N'' c' → (f = {v_i, y} ∧ c' = c) ∨ (f ≠ {v_i, y} ∧ f ∈ N' c') := fun c' hc' => by
          dsimp only [N''] at hc'; split_ifs at hc' with hcc
          · subst hcc; rcases mem_insert.mp hc' with rfl | h'
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨fun h => hviy_notU (mem_biUnion.mpr ⟨c', mem_univ _, h ▸ (mem_erase.mp h').2⟩), (mem_erase.mp h').2⟩
          · exact Or.inr ⟨fun h => hviy_notU (mem_biUnion.mpr ⟨c', mem_univ _, h ▸ hc'⟩), hc'⟩
        rcases hsrc c₁ hf1 with ⟨rfl, rfl⟩ | ⟨h1, h1'⟩ <;>
        rcases hsrc c₂ hf2 with ⟨h2, rfl⟩ | ⟨h2, h2'⟩
        · exact h12 rfl
        · exact h2 rfl
        · exact h1 h2
        · exact Finset.disjoint_left.mp (hV'.2.2.2.1 c₁ c₂ h12) h1' h2'
      · intro c'; dsimp only [N'']; split_ifs with hcc
        · subst hcc; intro f hf
          exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => he_not_nb (h ▸ hf), hV'.2.2.2.2.1 c' hf⟩)
        · exact hV'.2.2.2.2.1 c'
      · intro x hxQ
        -- Compare remN L N'' x with remN L N' x via intermediate N_mid (erased e)!
        let N_mid : Fin 7 → Finset Block13 := fun c' => if c' = c then (N' c).erase e else N' c'
        have hU_mid : Finset.univ.biUnion N_mid = (Finset.univ.biUnion N').erase e :=
          biUnion_erase_edge N' hV'.2.2.2.1 c e heN'
        have h1 := remN_erase_edge L N' N_mid e (mem_biUnion.mpr ⟨c, mem_univ c, heN'⟩) (hV'.1 c heN') hU_mid x
        have hviy_not_mid : ({v_i, y} : Block13) ∉ Finset.univ.biUnion N_mid := by
          rw [hU_mid]; exact fun h => hviy_notU (mem_erase.mp h).2
        have h2 := remN_insert_edge L N_mid N'' {v_i, y} hviy_not_mid hviy_L2 (hU''.trans (by rw [hU_mid])) x
        have hrx_eq : remN L N' x = remN L N x := by unfold remN; rw [hU']
        have hle6 : remN L N x ≤ 6 := hV.2.2.2.2.2 x hxQ
        change remN L N'' x ≤ 6
        by_cases hxe : x ∈ e
        · rw [he_yw] at hxe; simp only [mem_insert, mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · have hxy : x ∈ ({v_i, x} : Block13) := mem_insert_of_mem (mem_singleton_self x)
            simp only [he_yw, mem_insert_self, hxy, ↓reduceIte] at h1 h2; omega
          · have hne6 : remN L N x ≠ 6 := fun h6 => hw_not_Q6 (mem_filter.mpr ⟨hxQ, h6⟩)
            have hxx : x ∈ ({y, x} : Block13) := mem_insert_of_mem (mem_singleton_self x)
            simp only [he_yw, hxx, ↓reduceIte] at h1; omega
        · simp only [hxe, ↓reduceIte, add_zero] at h1; omega
    have hsc := hmin N'' hV''
    unfold scoreN at hsc
    let N_mid : Fin 7 → Finset Block13 := fun c' => if c' = c then (N' c).erase e else N' c'
    have hU_mid : Finset.univ.biUnion N_mid = (Finset.univ.biUnion N').erase e :=
      biUnion_erase_edge N' hV'.2.2.2.1 c e heN'
    have h1 := remN_erase_edge L N' N_mid e (mem_biUnion.mpr ⟨c, mem_univ c, heN'⟩) (hV'.1 c heN') hU_mid v_i
    have hviy_not_mid : ({v_i, y} : Block13) ∉ Finset.univ.biUnion N_mid := by
      rw [hU_mid]; exact fun h => hviy_notU (mem_erase.mp h).2
    have h2 := remN_insert_edge L N_mid N'' {v_i, y} hviy_not_mid hviy_L2 (hU''.trans (by rw [hU_mid])) v_i
    have hrv_eq : remN L N' v_i = remN L N v_i := by unfold remN; rw [hU']
    simp only [hvi_not_e, mem_insert_self, ↓reduceIte, add_zero] at h1 h2
    have hlt100 := biUnion_card_lt_100 L N'' hV''.1
    omega
  exact ⟨hav_card, hC0_sub, hCr_sub, hCr_pos, hAu_card, hAc_card, hdisj_AC, hAC_sub,
    hreach, hblock_u, hblock_c, hswap⟩

set_option maxHeartbeats 800000 in
/-- Lemma B (`c0_swap_u0`): for `W0 = 1`, `v_i ∈ R`, `d4(v_i) = 1`, `d3(v_i) = 0`, `u0 ∈ Q_6`, `d3(u0) ≤ 1`:
let `c0 = c3(b_{v_i})`. Then one of the 5 modes holds:
  - `modeB = 0`: `u0` is matched in `N c0`
  - `modeB = 1`: `u0 ∈ colorU c3 c0` (implies `d3(u0) = 1`)
  - `modeB = 2`: `∀ c ∈ C_reach, ∀ e ∈ N_nonBase c, u0 ∈ e → Disjoint e A_uncov`
  - `modeB = 3`: `2 ≤ (colorBc c3 c0).card` (`extra_blk_c0 = 1`)
  - `modeB = 4`: `3 + debv ≤ Q_6.card + E_bad.card ∧ 3 ≤ Q_6.card + (R.card - 1) / 2 ∧ 2 ≤ E_bad.card ∧ 2 ≤ debv + (R.card - 1) / 2`! -/
private lemma lemma_B_c0_swap_u0 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N_base : Fin 7 → Finset Block13)
    (R : Finset (Fin 13))
    (hNb_eq : Finset.univ.biUnion N_base =
      (L.filter fun e => e.card = 2).filter fun e =>
        e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
          (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0))
    (Q : Finset (Fin 13)) (v_i u0 : Fin 13)
    (hv_R : v_i ∈ R) (hu0_notR : u0 ∉ R)
    (hu0Q : u0 ∈ Q) (hQ_sub : ∀ x ∈ Q, x = u0 ∨ (x ∈ R ∧ (L.filter fun b => b.card = 3 ∧ x ∈ b).card ≤ 1))
    (hd4_u0 : (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card = 0)
    (hd3_u0 : (L.filter fun b => b.card = 3 ∧ u0 ∈ b).card ≤ 1)
    (bv : Block13) (hbvL : bv ∈ L) (hbv4 : bv.card = 4) (hvbv : v_i ∈ bv)
    (hd4_vi : (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card = 1)
    (hd3_vi : (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 0)
    (N : Fin 7 → Finset Block13)
    (hV : ValidOn L c3 N_base Q N)
    (hmin : ∀ N', ValidOn L c3 N_base Q N' → scoreN L v_i N ≤ scoreN L v_i N')
    (hu0_rem6 : remN L N u0 = 6)
    (C_reach : Finset (Fin 7))
    (hCr_av : ∀ c ∈ C_reach, v_i ∉ colorU c3 c ∧ ∀ e ∈ N_base c, v_i ∉ e)
    (hreach : ∀ c ∈ C_reach, ∃ N', ValidOn L c3 N_base Q N' ∧ Finset.univ.biUnion N' = Finset.univ.biUnion N ∧
      (∀ f ∈ N' c, v_i ∉ f) ∧ (∀ c', (N' c').filter (fun f => v_i ∉ f) = (N c').filter (fun f => v_i ∉ f))) :
    let c0 : Fin 7 := c3 ⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩
    let Q_6 : Finset (Fin 13) := Q.filter fun x => remN L N x = 6
    let A_uncov : Finset (Fin 13) := Finset.univ.filter fun w =>
      ({v_i, w} : Block13) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
    let E_bad := Finset.univ.biUnion N_base
    let debv := (E_bad.filter fun e => v_i ∈ e).card
    (∃ e ∈ N c0, u0 ∈ e) ∨
    (u0 ∈ colorU c3 c0 ∧ (L.filter fun b => b.card = 3 ∧ u0 ∈ b).card = 1) ∨
    (∀ c ∈ C_reach, ∀ e ∈ ((N c).filter fun f => v_i ∉ f) \ N_base c, u0 ∈ e → Disjoint (e.erase u0) A_uncov) ∨
    (2 ≤ (colorBc c3 c0).card) ∨
    (3 + debv ≤ Q_6.card + E_bad.card ∧ 3 ≤ Q_6.card + (R.card - 1) / 2 ∧
     2 ≤ E_bad.card ∧ 2 ≤ debv + (R.card - 1) / 2) := by
  intro c0 Q_6 A_uncov E_bad debv
  by_cases h0 : ∃ e ∈ N c0, u0 ∈ e
  · exact Or.inl h0
  by_cases h1 : u0 ∈ colorU c3 c0
  · refine Or.inr (Or.inl ⟨h1, ?_⟩)
    obtain ⟨A, hA, hu0A⟩ := mem_biUnion.mp h1
    have hAL := (mem_filter.mp A.2).1; have hA3 := (mem_filter.mp A.2).2; have hA4 := hb4 A.1 hAL
    have hne4 : A.1.card ≠ 4 := fun h4 => by
      have hpos : 0 < (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card :=
        card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, h4, hu0A⟩⟩
      omega
    have hpos3 : 0 < (L.filter fun b => b.card = 3 ∧ u0 ∈ b).card :=
      card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, by omega, hu0A⟩⟩
    omega
  by_cases h2 : ∀ c ∈ C_reach, ∀ e ∈ ((N c).filter fun f => v_i ∉ f) \ N_base c, u0 ∈ e → Disjoint (e.erase u0) A_uncov
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : 2 ≤ (colorBc c3 c0).card
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  push Not at h0 h2
  obtain ⟨c, hcC, e, he_nb, hu0e, hnd⟩ := h2
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨y, hye_er, hyA⟩ := hnd
  obtain ⟨hy_ne_u0, hye⟩ := mem_erase.mp hye_er
  have he_nv := (mem_sdiff.mp he_nb).1
  have heN := (mem_filter.mp he_nv).1
  have hvi_not_e := (mem_filter.mp he_nv).2
  have he_not_nb := (mem_sdiff.mp he_nb).2
  have he2 : e.card = 2 := (mem_filter.mp (hV.1 c heN)).2
  have he_eq : e = {u0, y} := by
    symm; refine eq_of_subset_of_card_le ?_ (by rw [he2, card_pair hy_ne_u0.symm])
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have hbv_in_c0 : (⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩ : ↑(L.filter fun b => 3 ≤ b.card)) ∈ colorBc c3 c0 :=
    mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hvi_in_Uc0 : v_i ∈ colorU c3 c0 := mem_biUnion.mpr ⟨_, hbv_in_c0, hvbv⟩
  have hc_ne_c0 : c ≠ c0 := fun hcc => (hCr_av c hcC).1 (hcc ▸ hvi_in_Uc0)
  have hu0_ne_vi : u0 ≠ v_i := fun h => hu0_notR (h ▸ hv_R)
  obtain ⟨N', hV', hU', hfree', hnoVi'⟩ := hreach c hcC
  have hNc0_eq : N' c0 = N c0 := by
    have hno1 : ∀ f ∈ N' c0, v_i ∉ f := fun f hf hvf =>
      Finset.disjoint_left.mp (hV'.2.2.1 ⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩ f hf) hvbv hvf
    have hno2 : ∀ f ∈ N c0, v_i ∉ f := fun f hf hvf =>
      Finset.disjoint_left.mp (hV.2.2.1 ⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩ f hf) hvbv hvf
    have h1 : (N' c0).filter (fun f => v_i ∉ f) = N' c0 := filter_true_of_mem hno1
    have h2' : (N c0).filter (fun f => v_i ∉ f) = N c0 := filter_true_of_mem hno2
    rw [← h1, hnoVi' c0, h2']
  have heN' : ({u0, y} : Block13) ∈ N' c := by
    have h1 : e ∈ (N' c).filter fun f => v_i ∉ f := by rw [hnoVi' c]; exact he_nv
    exact he_eq ▸ (mem_filter.mp h1).1
  -- Build S_elig ⊆ N2(u0).erase v_i of size ≥ 6!
  let N2_u0 : Finset (Fin 13) := Finset.univ.filter fun w => ({u0, w} : Block13) ∈ L.filter fun f => f.card = 2
  have h12_u0 : (L.filter fun f => f.card = 2 ∧ u0 ∈ f).card +
      3 * (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card +
      2 * (L.filter fun b => b.card = 3 ∧ u0 ∈ b).card = 12 := by
    convert deg_eq_12_gen L hsize hlin hcov hb4 u0
  have hN2_card : N2_u0.card = (L.filter fun f => f.card = 2 ∧ u0 ∈ f).card := by
    refine Finset.card_bij (fun w _ => ({u0, w} : Block13)) ?_ ?_ ?_
    · intro w hw; have h := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2, mem_insert_self _ _⟩
    · intro w1 hw1 w2 hw2 heq
      have h2 := (mem_filter.mp (mem_filter.mp hw1).2).2
      have hne1 : u0 ≠ w1 := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
      have hm : w1 ∈ ({u0, w2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h; exact absurd h.symm hne1; exact h
    · intro f hf; obtain ⟨hfL, hf2, hu0f⟩ := mem_filter.mp hf
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hf2
      simp only [mem_insert, mem_singleton] at hu0f
      rcases hu0f with rfl | rfl
      · exact ⟨b, mem_filter.mpr ⟨mem_univ b, mem_filter.mpr ⟨hfL, card_pair hab⟩⟩, rfl⟩
      · exact ⟨a, mem_filter.mpr ⟨mem_univ a, mem_filter.mpr ⟨pair_comm a u0 ▸ hfL, by rw [pair_comm]; exact card_pair hab⟩⟩, pair_comm _ _⟩
  have hvi_in_N2 : v_i ∈ N2_u0 := by
    obtain ⟨b, hbL, hu0b, hvib⟩ := hcov u0 v_i hu0_ne_vi
    have hb_ge2 := hsize b hbL; have hb_le4 := hb4 b hbL
    have hb_ne4 : b.card ≠ 4 := fun h4 => by
      have : 0 < (L.filter fun a => a.card = 4 ∧ u0 ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h4, hu0b⟩⟩
      omega
    have hb_ne3 : b.card ≠ 3 := fun h3 => by
      have : 0 < (L.filter fun a => a.card = 3 ∧ v_i ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h3, hvib⟩⟩
      omega
    have hbeq : b = {u0, v_i} := by
      symm; refine eq_of_subset_of_card_le ?_ (by rw [card_pair hu0_ne_vi]; omega)
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    exact mem_filter.mpr ⟨mem_univ v_i, mem_filter.mpr ⟨hbeq ▸ hbL, card_pair hu0_ne_vi⟩⟩
  let Used_u0 : Finset (Fin 13) := Finset.univ.filter fun w => w ≠ y ∧ ({u0, w} : Block13) ∈ Finset.univ.biUnion N
  have hUsed_card : Used_u0.card + 1 + 6 = (L.filter fun f => f.card = 2 ∧ u0 ∈ f).card := by
    let Eu0 := L.filter fun f => f.card = 2 ∧ u0 ∈ f
    let Nu0 := (Finset.univ.biUnion N).filter fun f => u0 ∈ f
    have hNu0_eq : Nu0 = Eu0 ∩ Finset.univ.biUnion N := by
      ext f; simp only [Nu0, Eu0, mem_filter, mem_inter]
      constructor
      · intro ⟨hU, hu0⟩; obtain ⟨c', _, hfc'⟩ := mem_biUnion.mp hU
        exact ⟨⟨(mem_filter.mp (hV.1 c' hfc')).1, (mem_filter.mp (hV.1 c' hfc')).2, hu0⟩, hU⟩
      · intro ⟨hE, hU⟩; exact ⟨hU, hE.2.2⟩
    have hcs := card_sdiff_add_card_inter Eu0 (Finset.univ.biUnion N)
    have hrem6 : (Eu0 \ Finset.univ.biUnion N).card = 6 := hu0_rem6
    have he_in_Nu0 : ({u0, y} : Block13) ∈ Nu0 :=
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨c, mem_univ c, he_eq ▸ heN⟩, mem_insert_self _ _⟩
    have hbij : Used_u0.card = (Nu0.erase {u0, y}).card := by
      refine Finset.card_bij (fun w _ => ({u0, w} : Block13)) ?_ ?_ ?_
      · intro w hw; obtain ⟨hwy, hwU⟩ := (mem_filter.mp hw).2
        refine mem_erase.mpr ⟨fun heq => hwy ?_, mem_filter.mpr ⟨hwU, mem_insert_self _ _⟩⟩
        have hm : w ∈ ({u0, y} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | h
        · exfalso; obtain ⟨c', _, hfc'⟩ := mem_biUnion.mp hwU
          have := (mem_filter.mp (hV.1 c' hfc')).2; rw [pair_eq_singleton, card_singleton] at this; omega
        · exact h
      · intro w1 hw1 w2 hw2 heq
        obtain ⟨c', _, hfc'⟩ := mem_biUnion.mp (mem_filter.mp hw1).2.2
        have h2 := (mem_filter.mp (hV.1 c' hfc')).2
        have hne1 : u0 ≠ w1 := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
        have hm : w1 ∈ ({u0, w2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with h | h; exact absurd h.symm hne1; exact h
      · intro f hf; obtain ⟨hfne, hfNu0⟩ := mem_erase.mp hf
        obtain ⟨hfU, hu0f⟩ := mem_filter.mp hfNu0
        obtain ⟨c', _, hfc'⟩ := mem_biUnion.mp hfU
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (hV.1 c' hfc')).2
        simp only [mem_insert, mem_singleton] at hu0f
        rcases hu0f with rfl | rfl
        · exact ⟨b, mem_filter.mpr ⟨mem_univ b, fun h => hfne (h ▸ rfl), hfU⟩, rfl⟩
        · exact ⟨a, mem_filter.mpr ⟨mem_univ a, fun h => hfne (by rw [h, pair_comm]), by rw [pair_comm]; exact hfU⟩, pair_comm _ _⟩
    change Used_u0.card + 1 + 6 = Eu0.card
    rw [hbij, card_erase_of_mem he_in_Nu0]
    have hpos : 0 < Nu0.card := card_pos.mpr ⟨_, he_in_Nu0⟩
    rw [← hNu0_eq] at hcs; omega
  let S_elig : Finset (Fin 13) := (N2_u0.erase v_i) \ Used_u0
  have hSelig_ge6 : 6 ≤ S_elig.card := by
    have h1 := card_sdiff_add_card_inter (N2_u0.erase v_i) Used_u0
    have h2 : ((N2_u0.erase v_i) ∩ Used_u0).card ≤ Used_u0.card := card_le_card inter_subset_right
    rw [card_erase_of_mem hvi_in_N2] at h1
    change S_elig.card + ((N2_u0.erase v_i) ∩ Used_u0).card = N2_u0.card - 1 at h1
    omega
  -- Every w ∈ S_elig MUST lie in (colorU c3 c0).erase v_i ∪ (N c0).biUnion id!
  have hSelig_sub : S_elig ⊆ (colorU c3 c0).erase v_i ∪ (N c0).biUnion id := by
    intro w hw
    obtain ⟨hw_N2er, hw_notUsed⟩ := mem_sdiff.mp hw
    obtain ⟨hw_ne_vi, hw_N2⟩ := mem_erase.mp hw_N2er
    by_contra hfree
    rw [mem_union, mem_erase, mem_biUnion] at hfree; push Not at hfree
    have hw_not_Uc0 : w ∉ colorU c3 c0 := fun h => hfree.1 hw_ne_vi h
    have hw_not_Nc0 : ∀ f ∈ N c0, w ∉ f := fun f hf hwf => hfree.2 f hf hwf
    have hw_L2 : ({u0, w} : Block13) ∈ L.filter fun f => f.card = 2 := (mem_filter.mp hw_N2).2
    have hviy_L2 : ({v_i, y} : Block13) ∈ L.filter fun f => f.card = 2 := (mem_sdiff.mp (mem_filter.mp hyA).2).1
    have hviy_notU : ({v_i, y} : Block13) ∉ Finset.univ.biUnion N' := by
      rw [hU']; exact (mem_sdiff.mp (mem_filter.mp hyA).2).2
    have hu0w_not_er : ({u0, w} : Block13) ∉ (Finset.univ.biUnion N').erase {u0, y} := by
      intro h; obtain ⟨hne_uy, hU⟩ := mem_erase.mp h
      rw [hU'] at hU
      have hwy : w ≠ y := fun h => hne_uy (h ▸ rfl)
      exact hw_notUsed (mem_filter.mpr ⟨mem_univ w, hwy, hU⟩)
    have hviy_ne_u0w : ({v_i, y} : Block13) ≠ {u0, w} := fun h => by
      have hm : v_i ∈ ({u0, w} : Block13) := h ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h'; exact hu0_ne_vi h'.symm; exact hw_ne_vi h'.symm
    -- Step 1: swap {u0, y} -> {v_i, y} in N' c to get N1!
    let N1 : Fin 7 → Finset Block13 := fun c' => if c' = c then insert {v_i, y} ((N' c).erase {u0, y}) else N' c'
    have hU1 : Finset.univ.biUnion N1 = insert {v_i, y} ((Finset.univ.biUnion N').erase {u0, y}) :=
      biUnion_swap_edge N' hV'.2.2.2.1 c {u0, y} {v_i, y} heN' hviy_notU
    -- Step 2: insert {u0, w} into N1 c0 = N' c0 = N c0 to get N2!
    let N2 : Fin 7 → Finset Block13 := fun c' => if c' = c0 then insert {u0, w} (N1 c0) else N1 c'
    have hN1c0 : N1 c0 = N c0 := by dsimp only [N1]; rw [if_neg hc_ne_c0.symm, hNc0_eq]
    have hu0w_notU1 : ({u0, w} : Block13) ∉ Finset.univ.biUnion N1 := by
      rw [hU1, mem_insert]; push Not; exact ⟨hviy_ne_u0w.symm, hu0w_not_er⟩
    have hU2 : Finset.univ.biUnion N2 = insert {u0, w} (Finset.univ.biUnion N1) := by
      ext f; simp only [N2, mem_biUnion, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨c', hc'⟩; split_ifs at hc' with hcc
        · subst hcc; rcases mem_insert.mp hc' with rfl | h'; exact Or.inl rfl; exact Or.inr ⟨c0, h'⟩
        · exact Or.inr ⟨c', hc'⟩
      · rintro (rfl | ⟨c', hc'⟩)
        · exact ⟨c0, by rw [if_pos rfl]; exact mem_insert_self _ _⟩
        · refine ⟨c', ?_⟩; split_ifs with hcc; subst hcc; exact mem_insert_of_mem hc'; exact hc'
    have hviU_c : v_i ∉ colorU c3 c := (hCr_av c hcC).1
    have hyU_c : y ∉ colorU c3 c := fun hyU => by
      obtain ⟨A, hA, hyA'⟩ := mem_biUnion.mp hyU
      exact Finset.disjoint_left.mp (hV'.2.2.1 A {u0, y} ((mem_filter.mp hA).2.symm ▸ heN')) hyA' (mem_insert_of_mem (mem_singleton_self y))
    have hV2 : ValidOn L c3 N_base Q N2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c'; dsimp only [N2]; split_ifs with hcc0
        · subst hcc0; rw [hN1c0]; exact insert_subset hw_L2 (hV.1 c0)
        · dsimp only [N1]; split_ifs with hcc
          · subst hcc; exact insert_subset hviy_L2 ((erase_subset _ _).trans (hV'.1 c'))
          · exact hV'.1 c'
      · intro c' e₁ he₁ e₂ he₂ h12; dsimp only [N2] at he₁ he₂
        split_ifs at he₁ he₂ with hcc0
        · subst hcc0; rw [hN1c0] at he₁ he₂
          rcases mem_insert.mp he₁ with rfl | h1' <;> rcases mem_insert.mp he₂ with rfl | h2'
          · exact absurd rfl h12
          · rw [Finset.disjoint_left]; intro x hx hx2; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl; exact h0 e₂ h2' hx2; exact hw_not_Nc0 e₂ h2' hx2
          · rw [Finset.disjoint_right]; intro x hx hx1; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl; exact h0 e₁ h1' hx1; exact hw_not_Nc0 e₁ h1' hx1
          · exact hV.2.1 c0 e₁ h1' e₂ h2' h12
        · dsimp only [N1] at he₁ he₂; split_ifs at he₁ he₂ with hcc
          · subst hcc
            rcases mem_insert.mp he₁ with rfl | h1' <;> rcases mem_insert.mp he₂ with rfl | h2'
            · exact absurd rfl h12
            · rw [Finset.disjoint_left]; intro x hx hx2; simp only [mem_insert, mem_singleton] at hx
              rcases hx with hxv | hxy
              · exact hfree' e₂ (mem_erase.mp h2').2 (hxv ▸ hx2)
              · exact Finset.disjoint_left.mp (hV'.2.1 c' {u0, y} heN' e₂ (mem_erase.mp h2').2 (mem_erase.mp h2').1.symm)
                  (mem_insert_of_mem (mem_singleton_self y)) (hxy ▸ hx2)
            · rw [Finset.disjoint_right]; intro x hx hx1; simp only [mem_insert, mem_singleton] at hx
              rcases hx with hxv | hxy
              · exact hfree' e₁ (mem_erase.mp h1').2 (hxv ▸ hx1)
              · exact Finset.disjoint_left.mp (hV'.2.1 c' {u0, y} heN' e₁ (mem_erase.mp h1').2 (mem_erase.mp h1').1.symm)
                  (mem_insert_of_mem (mem_singleton_self y)) (hxy ▸ hx1)
            · exact hV'.2.1 c' e₁ (mem_erase.mp h1').2 e₂ (mem_erase.mp h2').2 h12
          · exact hV'.2.1 c' e₁ he₁ e₂ he₂ h12
      · intro A f hf; dsimp only [N2] at hf; split_ifs at hf with hcc0
        · rw [hN1c0] at hf; rcases mem_insert.mp hf with rfl | hf'
          · rw [Finset.disjoint_right]; intro x hx hxA
            have hA_in : A ∈ colorBc c3 c0 := mem_filter.mpr ⟨mem_attach _ A, hcc0⟩
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact h1 (mem_biUnion.mpr ⟨A, hA_in, hxA⟩)
            · exact hw_not_Uc0 (mem_biUnion.mpr ⟨A, hA_in, hxA⟩)
          · exact hV.2.2.1 A f (hcc0 ▸ hf')
        · dsimp only [N1] at hf; split_ifs at hf with hcc
          · rcases mem_insert.mp hf with rfl | hf'
            · rw [Finset.disjoint_right]; intro x hx hxA
              have hA_in : A ∈ colorBc c3 c := mem_filter.mpr ⟨mem_attach _ A, hcc⟩
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hviU_c (mem_biUnion.mpr ⟨A, hA_in, hxA⟩)
              · exact hyU_c (mem_biUnion.mpr ⟨A, hA_in, hxA⟩)
            · exact hV'.2.2.1 A f (hcc ▸ (mem_erase.mp hf').2)
          · exact hV'.2.2.1 A f hf
      · intro c₁ c₂ h12; rw [Finset.disjoint_left]; intro f hf1 hf2
        have hsrc : ∀ c', f ∈ N2 c' → (f = {u0, w} ∧ c' = c0) ∨ (f ≠ {u0, w} ∧ f ∈ N1 c') := fun c' hc' => by
          dsimp only [N2] at hc'; split_ifs at hc' with hcc0
          · subst hcc0; rcases mem_insert.mp hc' with rfl | h'
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨fun h => hu0w_notU1 (mem_biUnion.mpr ⟨c0, mem_univ _, h ▸ h'⟩), h'⟩
          · exact Or.inr ⟨fun h => hu0w_notU1 (mem_biUnion.mpr ⟨c', mem_univ _, h ▸ hc'⟩), hc'⟩
        have hsrc1 : ∀ c', f ∈ N1 c' → (f = {v_i, y} ∧ c' = c) ∨ (f ≠ {v_i, y} ∧ f ∈ N' c') := fun c' hc' => by
          dsimp only [N1] at hc'; split_ifs at hc' with hcc
          · subst hcc; rcases mem_insert.mp hc' with rfl | h'
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨fun h => hviy_notU (mem_biUnion.mpr ⟨c', mem_univ _, h ▸ (mem_erase.mp h').2⟩), (mem_erase.mp h').2⟩
          · exact Or.inr ⟨fun h => hviy_notU (mem_biUnion.mpr ⟨c', mem_univ _, h ▸ hc'⟩), hc'⟩
        rcases hsrc c₁ hf1 with ⟨rfl, rfl⟩ | ⟨h1a, h1b⟩ <;>
        rcases hsrc c₂ hf2 with ⟨h2a, rfl⟩ | ⟨h2a, h2b⟩
        · exact h12 rfl
        · exact h2a rfl
        · exact h1a h2a
        · rcases hsrc1 c₁ h1b with ⟨rfl, rfl⟩ | ⟨h1c, h1d⟩ <;>
          rcases hsrc1 c₂ h2b with ⟨h2c, rfl⟩ | ⟨h2c, h2d⟩
          · exact h12 rfl
          · exact h2c rfl
          · exact h1c h2c
          · exact Finset.disjoint_left.mp (hV'.2.2.2.1 c₁ c₂ h12) h1d h2d
      · intro c'; dsimp only [N2]; split_ifs with hcc0
        · subst hcc0; rw [hN1c0]; exact (hV.2.2.2.2.1 c0).trans (subset_insert _ _)
        · dsimp only [N1]; split_ifs with hcc
          · subst hcc; intro f hf
            exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => he_not_nb (he_eq ▸ (h ▸ hf)), hV'.2.2.2.2.1 c' hf⟩)
          · exact hV'.2.2.2.2.1 c'
      · intro x hxQ
        let N0 : Fin 7 → Finset Block13 := fun c' => if c' = c then (N' c).erase {u0, y} else N' c'
        have hU0 : Finset.univ.biUnion N0 = (Finset.univ.biUnion N').erase {u0, y} :=
          biUnion_erase_edge N' hV'.2.2.2.1 c {u0, y} heN'
        have hr0 := remN_erase_edge L N' N0 {u0, y} (mem_biUnion.mpr ⟨c, mem_univ c, heN'⟩) (hV'.1 c heN') hU0 x
        have hviy_notU0 : ({v_i, y} : Block13) ∉ Finset.univ.biUnion N0 := by
          rw [hU0]; exact fun h => hviy_notU (mem_erase.mp h).2
        have hr1 := remN_insert_edge L N0 N1 {v_i, y} hviy_notU0 hviy_L2 (hU1.trans (by rw [hU0])) x
        have hr2 := remN_insert_edge L N1 N2 {u0, w} hu0w_notU1 hw_L2 hU2 x
        have hrx_eq : remN L N' x = remN L N x := by unfold remN; rw [hU']
        have hle6 : remN L N x ≤ 6 := hV.2.2.2.2.2 x hxQ
        change remN L N2 x ≤ 6
        by_cases hxu : x = u0
        · subst hxu; simp only [mem_insert_self, ↓reduceIte] at hr0 hr2; omega
        · by_cases hxy : x = y
          · subst hxy; simp only [mem_insert_of_mem (mem_singleton_self x), ↓reduceIte] at hr0 hr1; omega
          · have hnot : x ∉ ({u0, y} : Block13) := by simp [hxu, hxy]
            simp only [hnot, ↓reduceIte, add_zero] at hr0; omega
    -- Contradiction to hmin N2 hV2!
    have hsc := hmin N2 hV2
    unfold scoreN at hsc
    let N0 : Fin 7 → Finset Block13 := fun c' => if c' = c then (N' c).erase {u0, y} else N' c'
    have hU0 : Finset.univ.biUnion N0 = (Finset.univ.biUnion N').erase {u0, y} :=
      biUnion_erase_edge N' hV'.2.2.2.1 c {u0, y} heN'
    have hr0 := remN_erase_edge L N' N0 {u0, y} (mem_biUnion.mpr ⟨c, mem_univ c, heN'⟩) (hV'.1 c heN') hU0 v_i
    have hviy_notU0 : ({v_i, y} : Block13) ∉ Finset.univ.biUnion N0 := by
      rw [hU0]; exact fun h => hviy_notU (mem_erase.mp h).2
    have hr1 := remN_insert_edge L N0 N1 {v_i, y} hviy_notU0 hviy_L2 (hU1.trans (by rw [hU0])) v_i
    have hr2 := remN_insert_edge L N1 N2 {u0, w} hu0w_notU1 hw_L2 hU2 v_i
    have hrv_eq : remN L N' v_i = remN L N v_i := by unfold remN; rw [hU']
    have hvi_not_uy : v_i ∉ ({u0, y} : Block13) := he_eq ▸ hvi_not_e
    simp only [hvi_not_uy, mem_insert_self, ↓reduceIte, add_zero] at hr0 hr1
    have hlt100 := biUnion_card_lt_100 L N2 hV2.1
    omega
  -- Now count sizes: |colorU c3 c0| = 4 (since ¬h3), so |(colorU c3 c0).erase v_i| = 3!
  have hUc0_eq : colorU c3 c0 = bv := by
    have hbc_eq : colorBc c3 c0 = {⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩} := by
      have hle1 : (colorBc c3 c0).card ≤ 1 := by omega
      ext A; simp only [mem_singleton]
      exact ⟨fun hA => card_le_one.mp hle1 _ hA _ hbv_in_c0, fun h => h ▸ hbv_in_c0⟩
    unfold colorU; rw [hbc_eq, singleton_biUnion]
  have hNc0_ge2 : 2 ≤ (N c0).card := by
    have h1 := (card_le_card hSelig_sub).trans (card_union_le _ _)
    have h2 : ((colorU c3 c0).erase v_i).card = 3 := by rw [hUc0_eq, card_erase_of_mem hvbv, hbv4]
    have h3' : ((N c0).biUnion id).card ≤ 2 * (N c0).card := by
      calc ((N c0).biUnion id).card ≤ ∑ f ∈ N c0, f.card := card_biUnion_le
        _ = ∑ _f ∈ N c0, 2 := sum_congr rfl fun f hf => (mem_filter.mp (hV.1 c0 hf)).2
        _ = 2 * (N c0).card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  -- Split N c0 into non-base A0 and base B0!
  let A0 := N c0 \ N_base c0
  let B0 := N c0 ∩ N_base c0
  have hAB_sum : A0.card + B0.card = (N c0).card := card_sdiff_add_card_inter (N c0) (N_base c0)
  have hA0_le_Q6 : A0.card + 1 ≤ Q_6.card := by
    have hex_x : ∀ f ∈ A0, ∃ x ∈ Q_6.erase u0, x ∈ f := fun f hf => by
      obtain ⟨hfN, hf_not_nb⟩ := mem_sdiff.mp hf
      have hvi_not_f : v_i ∉ f := fun hvf =>
        Finset.disjoint_left.mp (hV.2.2.1 ⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩ f hfN) hvbv hvf
      obtain ⟨x, hxQ6, hxf⟩ := edge_hits_Q6_or_vi L c3 N_base Q v_i N hV hmin c0 f hfN hf_not_nb hvi_not_f
      have hxne : x ≠ u0 := fun h => h0 f hfN (h ▸ hxf)
      exact ⟨x, mem_erase.mpr ⟨hxne, hxQ6⟩, hxf⟩
    choose gx hgxQ hgxF using hex_x
    have hle : A0.card ≤ (Q_6.erase u0).card :=
      Finset.card_le_card_of_injOn (fun f => if h : f ∈ A0 then gx f h else u0)
        (fun f hf => by have hf' := Finset.mem_coe.mp hf; simp only [Finset.mem_coe, dif_pos hf']; exact hgxQ f hf')
        (fun f1 hf1 f2 hf2 heq => by
          have hf1' := Finset.mem_coe.mp hf1; have hf2' := Finset.mem_coe.mp hf2
          simp only [dif_pos hf1', dif_pos hf2'] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hV.2.1 c0 f1 (mem_sdiff.mp hf1').1 f2 (mem_sdiff.mp hf2').1 hne)
            (hgxF f1 hf1') (heq ▸ hgxF f2 hf2'))
    have hu0Q6 : u0 ∈ Q_6 := mem_filter.mpr ⟨hu0Q, hu0_rem6⟩
    rw [card_erase_of_mem hu0Q6] at hle
    have hpos : 0 < Q_6.card := card_pos.mpr ⟨u0, hu0Q6⟩
    omega
  have hA0_le_debv : A0.card ≤ debv := by
    have hex_e : ∀ f ∈ A0, ∃ g ∈ E_bad.filter fun g => v_i ∈ g, ∃ x ∈ f, g = {v_i, x} := fun f hf => by
      obtain ⟨hfN, hf_not_nb⟩ := mem_sdiff.mp hf
      have hvi_not_f : v_i ∉ f := fun hvf =>
        Finset.disjoint_left.mp (hV.2.2.1 ⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩ f hfN) hvbv hvf
      obtain ⟨x, hxQ6, hxf⟩ := edge_hits_Q6_or_vi L c3 N_base Q v_i N hV hmin c0 f hfN hf_not_nb hvi_not_f
      have hxne_u0 : x ≠ u0 := fun h => h0 f hfN (h ▸ hxf)
      have hxQ : x ∈ Q := (mem_filter.mp hxQ6).1
      rcases hQ_sub x hxQ with h | ⟨hxR, hxd3⟩
      · exact absurd h hxne_u0
      · have hx_not_bv : x ∉ bv := fun hxbv =>
          Finset.disjoint_left.mp (hV.2.2.1 ⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩ f hfN) hxbv hxf
        have hvx : v_i ≠ x := fun h => hx_not_bv (h ▸ hvbv)
        obtain ⟨b, hbL, hvib, hxb⟩ := hcov v_i x hvx
        have hb_ge2 := hsize b hbL; have hb_le4 := hb4 b hbL
        have hb_ne4 : b.card ≠ 4 := fun h4 => by
          have hbeq : b = bv := card_le_one.mp (by omega : (L.filter fun a => a.card = 4 ∧ v_i ∈ a).card ≤ 1)
            _ (mem_filter.mpr ⟨hbL, h4, hvib⟩) _ (mem_filter.mpr ⟨hbvL, hbv4, hvbv⟩)
          exact hx_not_bv (hbeq ▸ hxb)
        have hb_ne3 : b.card ≠ 3 := fun h3 => by
          have : 0 < (L.filter fun a => a.card = 3 ∧ v_i ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h3, hvib⟩⟩
          omega
        have hbeq : b = {v_i, x} := by
          symm; refine eq_of_subset_of_card_le ?_ (by rw [card_pair hvx]; omega)
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have hg_eb : ({v_i, x} : Block13) ∈ E_bad := by
          show ({v_i, x} : Block13) ∈ Finset.univ.biUnion N_base
          rw [hNb_eq]
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨hbeq ▸ hbL, card_pair hvx⟩, ?_, ?_, ⟨v_i, mem_insert_self _ _, hd3_vi⟩⟩
          · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hv_R; exact hxR
          · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; omega; exact hxd3
        exact ⟨{v_i, x}, mem_filter.mpr ⟨hg_eb, mem_insert_self _ _⟩, x, hxf, rfl⟩
    choose gg hggE gx hgxF hgg_eq using hex_e
    exact Finset.card_le_card_of_injOn (fun f => if h : f ∈ A0 then gg f h else ∅)
      (fun f hf => by have hf' := Finset.mem_coe.mp hf; simp only [Finset.mem_coe, dif_pos hf']; exact hggE f hf')
      (fun f1 hf1 f2 hf2 heq => by
        have hf1' := Finset.mem_coe.mp hf1; have hf2' := Finset.mem_coe.mp hf2
        simp only [dif_pos hf1', dif_pos hf2'] at heq
        have hpair : ({v_i, gx f1 hf1'} : Block13) = {v_i, gx f2 hf2'} :=
          (hgg_eq f1 hf1').symm.trans (heq.trans (hgg_eq f2 hf2'))
        have hvi_ne1 : v_i ≠ gx f1 hf1' := fun h =>
          Finset.disjoint_left.mp (hV.2.2.1 ⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩ f1 (mem_sdiff.mp hf1').1)
            hvbv (h ▸ hgxF f1 hf1')
        have hm : gx f1 hf1' ∈ ({v_i, gx f2 hf2'} : Block13) := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hm
        have hxg : gx f1 hf1' = gx f2 hf2' := by rcases hm with h | h; exact absurd h.symm hvi_ne1; exact h
        by_contra hne
        exact Finset.disjoint_left.mp (hV.2.1 c0 f1 (mem_sdiff.mp hf1').1 f2 (mem_sdiff.mp hf2').1 hne)
          (hgxF f1 hf1') (hxg ▸ hgxF f2 hf2'))
  have hB0_le_rem : B0.card + debv ≤ E_bad.card := by
    have hdisj : Disjoint B0 (E_bad.filter fun g => v_i ∈ g) :=
      Finset.disjoint_left.mpr fun f hf1 hf2 =>
        Finset.disjoint_left.mp (hV.2.2.1 ⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩ f (mem_inter.mp hf1).1)
          hvbv (mem_filter.mp hf2).2
    have hsub : B0 ∪ (E_bad.filter fun g => v_i ∈ g) ⊆ E_bad :=
      union_subset (fun f hf => mem_biUnion.mpr ⟨c0, mem_univ c0, (mem_inter.mp hf).2⟩) (filter_subset _ _)
    have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj] at hle; exact hle
  have hB0_le_half : 2 * B0.card ≤ R.card - 1 := by
    have hdisj : (B0 : Set Block13).PairwiseDisjoint id := fun f1 hf1 f2 hf2 hne =>
      hV.2.1 c0 f1 (mem_inter.mp hf1).1 f2 (mem_inter.mp hf2).1 hne
    have hsub : B0.biUnion id ⊆ R.erase v_i := by
      intro x hx; obtain ⟨f, hfB0, hxf⟩ := mem_biUnion.mp hx
      have hfEb : f ∈ E_bad := mem_biUnion.mpr ⟨c0, mem_univ c0, (mem_inter.mp hfB0).2⟩
      have hfR : f ⊆ R := by change f ∈ Finset.univ.biUnion N_base at hfEb; rw [hNb_eq] at hfEb; exact (mem_filter.mp hfEb).2.1
      have hxne : x ≠ v_i := fun h =>
        Finset.disjoint_left.mp (hV.2.2.1 ⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩ f (mem_inter.mp hfB0).1) hvbv (h ▸ hxf)
      exact mem_erase.mpr ⟨hxne, hfR hxf⟩
    have hle := card_le_card hsub
    rw [card_biUnion hdisj, card_erase_of_mem hv_R] at hle
    have h2 : ∑ f ∈ B0, f.card = 2 * B0.card := by
      rw [sum_congr rfl fun f hf => (mem_filter.mp (hV.1 c0 (mem_inter.mp hf).1)).2, sum_const, smul_eq_mul, mul_comm]
    change ∑ f ∈ B0, f.card ≤ R.card - 1 at hle
    omega
  omega
end

section
open Finset E19H43Core
open scoped Classical

/-
# `E_bad` counting bounds and per-color blocking / packing / convex pair bounds
-/

set_option maxHeartbeats 800000 in
private lemma ebad_counting_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (R : Finset (Fin 13))
    (hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hR_le5 : R.card ≤ 5)
    (hR5_dp0 : R.card = 5 →
      3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = 6)
    (hR_dp : 3 ≤ R.card →
      4 ≤ 3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card) :
    let W0 := (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card
    let W1 := (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card
    let sh_v := if 3 * W0 + W1 = 6 ∨ R.card ≤ 1 then 0 else 1
    let m_sh := if 3 * W0 + W1 = 6 ∨ R.card ≤ 1 then 0 else if R.card ≤ 3 then 1 else 2
    let R0 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0
    let R1 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1
    let E_bad := (L.filter fun e => e.card = 2).filter fun e =>
      e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
        (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0)
    let deg_eb := fun v : Fin 13 => (E_bad.filter fun e => v ∈ e).card
    let sum_deb_r0 := ∑ v ∈ R0, deg_eb v
    R0.card.choose 2 + R0.card * R1.card ≤ E_bad.card + m_sh ∧
    E_bad.card ≤ R0.card.choose 2 + R0.card * R1.card ∧
    2 * R0.card.choose 2 + R0.card * R1.card ≤ sum_deb_r0 + 2 * m_sh ∧
    2 * E_bad.card ≤ sum_deb_r0 + R0.card * R1.card ∧
    E_bad.card + R0.card.choose 2 ≤ sum_deb_r0 + m_sh ∧
    E_bad.card ≤ sum_deb_r0 ∧
    sum_deb_r0 ≤ 2 * E_bad.card ∧
    (∀ S1 ⊆ R1, (∀ y ∈ S1, deg_eb y = 0) →
      E_bad.card + R0.card * S1.card ≤ R0.card.choose 2 + R0.card * R1.card) ∧
    (∀ v ∈ R0, deg_eb v + 1 ≤ R0.card + R1.card ∧ R0.card + R1.card ≤ deg_eb v + 1 + sh_v ∧
      let eb_d3 := ((E_bad.filter fun e => v ∈ e).filter fun e => ∃ y ∈ e, (L.filter fun b => b.card = 3 ∧ y ∈ b).card = 1).card
      eb_d3 ≤ deg_eb v ∧ eb_d3 ≤ R1.card ∧ deg_eb v + 1 ≤ eb_d3 + R0.card) ∧
    (∀ v ∈ R1, deg_eb v = 0 → R0.card ≤ sh_v) ∧
    (R0.card + R1.card ≤ 4 → ∀ v ∈ R0, deg_eb v ≤ 3) ∧
    (R0.card + R1.card = 5 → 1 ≤ R0.card → (∀ v ∈ R0, deg_eb v = 4) ∧ (∀ v ∈ R1, 1 ≤ deg_eb v)) := by
  intro W0 W1 sh_v m_sh R0 R1 E_bad deg_eb sum_deb_r0
  obtain ⟨hcap_sh, hm_sh⟩ := shared_4block_bounds_in_R L hsize hlin hcov hb4 hn4 R hR_W1 hR_le5 hR5_dp0 hR_dp
  change ∀ b ∈ L.filter fun b => b.card = 4, (b ∩ R).card ≤ sh_v + 1 at hcap_sh
  change (R.powersetCard 2 |>.filter fun p => ∃ b ∈ L, b.card = 4 ∧ p ⊆ b).card ≤ m_sh at hm_sh
  have hdisj_R01 : Disjoint R0 R1 := Finset.disjoint_left.mpr fun v h0 h1 => by
    have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  -- Helper: any pair {x, y} with x ∈ R0, y ∈ R0 ∪ R1, x ≠ y is EITHER in E_bad OR contained in a 4-block!
  have hpair_dich : ∀ x ∈ R0, ∀ y ∈ R0 ∪ R1, x ≠ y →
      ({x, y} : Block13) ∈ E_bad ∨ ∃ b ∈ L, b.card = 4 ∧ ({x, y} : Block13) ⊆ b := by
    intro x hx y hy hxy
    obtain ⟨b, hbL, hxb, hyb⟩ := hcov x y hxy
    have hb2 := hsize b hbL; have hb4' := hb4 b hbL
    have hne3 : b.card ≠ 3 := fun h3 => by
      have : 0 < (L.filter fun a => a.card = 3 ∧ x ∈ a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h3, hxb⟩⟩
      have := (mem_filter.mp hx).2; omega
    by_cases h4 : b.card = 4
    · refine Or.inr ⟨b, hbL, h4, ?_⟩
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    · left
      have hbeq : b = {x, y} := by
        symm; refine eq_of_subset_of_card_le ?_ (by rw [card_pair hxy]; omega)
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hbeq ▸ hbL, card_pair hxy⟩, ?_, ?_, ⟨x, mem_insert_self _ _, (mem_filter.mp hx).2⟩⟩
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_filter.mp hx).1
        · rcases mem_union.mp hy with h | h <;> exact (mem_filter.mp h).1
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · have := (mem_filter.mp hx).2; omega
        · rcases mem_union.mp hy with h | h <;> (have := (mem_filter.mp h).2; omega)
  -- Partition E_bad into E00 (both in R0) and E01 (one in R0, one in R1)!
  let E00 := E_bad.filter fun e => e ⊆ R0
  let E01 := E_bad \ E00
  have hE_part : E00.card + E01.card = E_bad.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card (filter_subset _ _)
  let P00 := R0.powersetCard 2
  let P01 := (R0 ×ˢ R1).image fun p => ({p.1, p.2} : Block13)
  have hP00_card : P00.card = R0.card.choose 2 := card_powersetCard 2 R0
  have hP01_card : P01.card = R0.card * R1.card := by
    have hinj : Set.InjOn (fun p : Fin 13 × Fin 13 => ({p.1, p.2} : Block13)) ((R0 ×ˢ R1 : Finset _) : Set _) := by
      intro p1 hp1 p2 hp2 heq; dsimp only at heq
      obtain ⟨h1a, h1b⟩ := mem_product.mp (Finset.mem_coe.mp hp1)
      obtain ⟨h2a, h2b⟩ := mem_product.mp (Finset.mem_coe.mp hp2)
      have hm1 : p1.1 ∈ ({p2.1, p2.2} : Block13) := heq ▸ mem_insert_self _ _
      have hm2 : p1.2 ∈ ({p2.1, p2.2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hm1 hm2
      have h1 : p1.1 = p2.1 := hm1.elim id (fun h => absurd (h ▸ h1a) (Finset.disjoint_right.mp hdisj_R01 h2b))
      have h2 : p1.2 = p2.2 := hm2.elim (fun h => absurd (h ▸ h1b) (Finset.disjoint_left.mp hdisj_R01 h2a)) id
      exact Prod.ext h1 h2
    rw [card_image_of_injOn hinj, card_product]
  have hdisj_P : Disjoint P00 P01 := Finset.disjoint_left.mpr fun e h0 h1 => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
    have hp2R0 : p.2 ∈ R0 := (mem_powersetCard.mp h0).1 (mem_insert_of_mem (mem_singleton_self _))
    exact Finset.disjoint_left.mp hdisj_R01 hp2R0 (mem_product.mp hp).2
  have hE00_sub : E00 ⊆ P00 := fun e he =>
    mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2⟩
  have hE01_sub : E01 ⊆ P01 := fun e he => by
    obtain ⟨heE, he_not00⟩ := mem_sdiff.mp he
    obtain ⟨heL2, heR, hle1, ⟨x0, hx0e, hx0d3⟩⟩ := mem_filter.mp heE
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp heL2).2
    have h_other : ∀ x y : Fin 13, ({a, b} : Block13) = {x, y} → x ∈ R0 → y ∈ R1 := fun x y heq hxR0 => by
      have hy_in : y ∈ ({a, b} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hyR : y ∈ R := heR hy_in
      have hyd3_le1 := hle1 y hy_in
      have hy_ne0 : (L.filter fun c => c.card = 3 ∧ y ∈ c).card ≠ 0 := fun h0 => by
        apply he_not00; refine mem_filter.mpr ⟨heE, fun z hz => ?_⟩
        rw [heq] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact hxR0; exact mem_filter.mpr ⟨hyR, h0⟩
      exact mem_filter.mpr ⟨hyR, by omega⟩
    simp only [mem_insert, mem_singleton] at hx0e
    rcases hx0e with rfl | rfl
    · have ha0 : x0 ∈ R0 := mem_filter.mpr ⟨heR (by simp), hx0d3⟩
      exact mem_image.mpr ⟨(x0, b), mem_product.mpr ⟨ha0, h_other x0 b rfl ha0⟩, rfl⟩
    · have hb0 : x0 ∈ R0 := mem_filter.mpr ⟨heR (by simp), hx0d3⟩
      exact mem_image.mpr ⟨(x0, a), mem_product.mpr ⟨hb0, h_other x0 a (pair_comm _ _) hb0⟩, pair_comm _ _⟩
  have hE00_le : E00.card ≤ R0.card.choose 2 := hP00_card ▸ card_le_card hE00_sub
  have hE01_le : E01.card ≤ R0.card * R1.card := hP01_card ▸ card_le_card hE01_sub
  -- Missing pairs (P00 ∪ P01) \ E_bad are all shared 4-block pairs inside R (size ≤ m_sh)!
  let S_sh := R.powersetCard 2 |>.filter fun p => ∃ b ∈ L, b.card = 4 ∧ p ⊆ b
  have hmiss_sub : (P00 ∪ P01) \ E_bad ⊆ S_sh := by
    intro e he
    obtain ⟨heP, heNotE⟩ := mem_sdiff.mp he
    rcases mem_union.mp heP with h00 | h01
    · obtain ⟨heR0, he2⟩ := mem_powersetCard.mp h00
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
      have hx0 : x ∈ R0 := heR0 (by simp); have hy0 : y ∈ R0 := heR0 (by simp)
      rcases hpair_dich x hx0 y (mem_union_left _ hy0) hxy with hE | hb
      · exact absurd hE heNotE
      · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨heR0.trans (filter_subset _ _), card_pair hxy⟩, hb⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h01
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hdisj_R01 h1 (h ▸ h2)
      rcases hpair_dich p.1 h1 p.2 (mem_union_right _ h2) hne with hE | hb
      · exact absurd hE heNotE
      · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩, hb⟩
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact (mem_filter.mp h1).1; exact (mem_filter.mp h2).1
  have hmiss_le : ((P00 ∪ P01) \ E_bad).card ≤ m_sh := (card_le_card hmiss_sub).trans hm_sh
  have hE_sub_P : E_bad ⊆ P00 ∪ P01 := by
    have hu : E_bad = E00 ∪ E01 := (union_sdiff_of_subset (filter_subset _ _)).symm
    rw [hu]; exact union_subset_union hE00_sub hE01_sub
  have hcs_tot := card_sdiff_add_card_eq_card hE_sub_P
  rw [card_union_of_disjoint hdisj_P, hP00_card, hP01_card] at hcs_tot
  have hP00_miss : (P00 \ E00).card ≤ m_sh := by
    have hsub : P00 \ E00 ⊆ (P00 ∪ P01) \ E_bad := by
      intro e he; obtain ⟨h1, h2⟩ := mem_sdiff.mp he
      refine mem_sdiff.mpr ⟨mem_union_left _ h1, fun hE => h2 (mem_filter.mpr ⟨hE, (mem_powersetCard.mp h1).1⟩)⟩
    exact (card_le_card hsub).trans hmiss_le
  have hcs_00 := card_sdiff_add_card_eq_card hE00_sub
  rw [hP00_card] at hcs_00
  -- Double count sum_deb_r0 = 2 * E00.card + E01.card!
  have hsum_eq : sum_deb_r0 = 2 * E00.card + E01.card := by
    have hswap : sum_deb_r0 = ∑ e ∈ E_bad, (e ∩ R0).card := by
      have hl : sum_deb_r0 = ∑ v ∈ R0, ∑ e ∈ E_bad, if v ∈ e then 1 else 0 :=
        sum_congr rfl fun v _ => by rw [← card_filter]
      have hr : ∑ e ∈ E_bad, (e ∩ R0).card = ∑ e ∈ E_bad, ∑ v ∈ R0, if v ∈ e then 1 else 0 :=
        sum_congr rfl fun e _ => by rw [← card_filter]; congr 1; ext v; simp only [mem_inter, mem_filter]; exact and_comm
      rw [hl, hr, sum_comm]
    rw [hswap, ← union_sdiff_of_subset (filter_subset _ _ : E00 ⊆ E_bad), sum_union disjoint_sdiff_self_right]
    have hs00 : ∑ e ∈ E00, (e ∩ R0).card = 2 * E00.card := by
      have ht : ∀ e ∈ E00, (e ∩ R0).card = 2 := fun e he => by
        rw [inter_eq_left.mpr (mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2]
      rw [sum_congr rfl ht, sum_const, smul_eq_mul, mul_comm]
    have hs01 : ∑ e ∈ E01, (e ∩ R0).card = E01.card := by
      have ht : ∀ e ∈ E01, (e ∩ R0).card = 1 := fun e he => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp (hE01_sub he)
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        have hnot : p.2 ∉ R0 := Finset.disjoint_right.mp hdisj_R01 h2
        have heq : ({p.1, p.2} : Block13) ∩ R0 = {p.1} := by
          ext z; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hz⟩ => h.elim id (fun h' => absurd (h' ▸ hz) hnot),
                 fun h => ⟨Or.inl h, h ▸ h1⟩⟩
        rw [heq, card_singleton]
      rw [sum_congr rfl ht, sum_const, smul_eq_mul, mul_one]
    rw [hs00, hs01]
  -- Wait: fix tiny `heq` proof above cleanly (check `h | h`!). Let's check the remaining 4 clauses!
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · -- S1 ⊆ R1 with deg_eb = 0 => E01 ⊆ (R0 ×ˢ (R1 \ S1)).image ...
    intro S1 hS1 hS1_0
    have hsub : E01 ⊆ (R0 ×ˢ (R1 \ S1)).image fun p => ({p.1, p.2} : Block13) := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp (hE01_sub he)
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      refine mem_image.mpr ⟨p, mem_product.mpr ⟨h1, mem_sdiff.mpr ⟨h2, fun hp2S1 => ?_⟩⟩, rfl⟩
      have hpos : 0 < deg_eb p.2 := card_pos.mpr ⟨{p.1, p.2}, mem_filter.mpr ⟨(mem_sdiff.mp he).1, by simp⟩⟩
      have := hS1_0 p.2 hp2S1; omega
    have hle : E01.card ≤ R0.card * (R1 \ S1).card :=
      (card_le_card hsub).trans (card_image_le.trans (by rw [card_product]))
    have hcs := card_sdiff_add_card_eq_card hS1
    have hmul : R0.card * (R1 \ S1).card + R0.card * S1.card = R0.card * R1.card := by
      rw [← mul_add, hcs]
    omega
  · -- Per v ∈ R0 bounds!
    intro v hvR0
    have hvR : v ∈ R := (mem_filter.mp hvR0).1
    have hpos4 : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by rw [hR_W1 v hvR]; omega
    obtain ⟨bv, hbv⟩ := card_pos.mp hpos4
    have hbvL4 : bv ∈ L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp hbv).1, (mem_filter.mp hbv).2.1⟩
    have hvbv : v ∈ bv := (mem_filter.mp hbv).2.2
    let Nv := Finset.univ.filter fun u : Fin 13 => ({v, u} : Block13) ∈ E_bad
    have hNv_card : Nv.card = deg_eb v := by
      refine Finset.card_bij (fun u _ => ({v, u} : Block13)) ?_ ?_ ?_
      · intro u hu; exact mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_self _ _⟩
      · intro u1 hu1 u2 hu2 heq
        have h2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hu1).2).1).2
        have hne1 : v ≠ u1 := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
        have hm : u1 ∈ ({v, u2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact absurd h.symm hne1; exact h
      · intro e he; obtain ⟨heE, hve⟩ := mem_filter.mp he
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp heE).1).2
        simp only [mem_insert, mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact ⟨b, mem_filter.mpr ⟨mem_univ b, heE⟩, rfl⟩
        · exact ⟨a, mem_filter.mpr ⟨mem_univ a, pair_comm v a ▸ heE⟩, pair_comm _ _⟩
    have hNv_sub : Nv ⊆ (R0.erase v) ∪ R1 := by
      intro u hu
      have heE := (mem_filter.mp hu).2
      have h2 := (mem_filter.mp (mem_filter.mp heE).1).2
      have hne : u ≠ v := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
      have huR : u ∈ R := (mem_filter.mp heE).2.1 (by simp)
      have hud3 : (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1 := (mem_filter.mp heE).2.2.1 u (by simp)
      by_cases h0 : (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0
      · exact mem_union_left _ (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨huR, h0⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨huR, by omega⟩)
    have hmiss_v : ((R0.erase v) ∪ R1) \ Nv ⊆ (bv ∩ R).erase v := by
      intro u hu
      obtain ⟨huU, huNot⟩ := mem_sdiff.mp hu
      have hne : u ≠ v := by
        rcases mem_union.mp huU with h | h
        · exact (mem_erase.mp h).1
        · exact fun heq => Finset.disjoint_left.mp hdisj_R01 hvR0 (heq ▸ h)
      have huU' : u ∈ R0 ∪ R1 := union_subset_union_left (erase_subset _ _) huU
      rcases hpair_dich v hvR0 u huU' hne.symm with hE | ⟨b, hbL, hb4c, hsub⟩
      · exact absurd (mem_filter.mpr ⟨mem_univ u, hE⟩) huNot
      · have hbeq : b = bv := card_le_one.mp (show (L.filter fun a => a.card = 4 ∧ v ∈ a).card ≤ 1 by rw [hR_W1 v hvR])
          _ (mem_filter.mpr ⟨hbL, hb4c, hsub (by simp)⟩)
          _ (mem_filter.mpr ⟨(mem_filter.mp hbv).1, (mem_filter.mp hbv).2.1, hvbv⟩)
        have huR : u ∈ R := by rcases mem_union.mp huU' with h | h <;> exact (mem_filter.mp h).1
        exact mem_erase.mpr ⟨hne, mem_inter.mpr ⟨hbeq ▸ hsub (by simp), huR⟩⟩
    have hdisj_v : Disjoint (R0.erase v) R1 := hdisj_R01.mono_left (erase_subset _ _)
    have hU_card : ((R0.erase v) ∪ R1).card = R0.card - 1 + R1.card := by
      rw [card_union_of_disjoint hdisj_v, card_erase_of_mem hvR0]
    have hbv_er : ((bv ∩ R).erase v).card ≤ sh_v := by
      have hv_in : v ∈ bv ∩ R := mem_inter.mpr ⟨hvbv, hvR⟩
      rw [card_erase_of_mem hv_in]; have := hcap_sh bv hbvL4; omega
    have hcs_v := card_sdiff_add_card_eq_card hNv_sub
    have hmiss_le_v := (card_le_card hmiss_v).trans hbv_er
    have hR0_pos : 1 ≤ R0.card := card_pos.mpr ⟨v, hvR0⟩
    -- eb_d3 = (Nv ∩ R1).card!
    let E_d3 := (E_bad.filter fun e => v ∈ e).filter fun e => ∃ y ∈ e, (L.filter fun b => b.card = 3 ∧ y ∈ b).card = 1
    have hEd3_eq : E_d3.card = (Nv ∩ R1).card := by
      symm; refine Finset.card_bij (fun u _ => ({v, u} : Block13)) ?_ ?_ ?_
      · intro u hu; obtain ⟨huN, huR1⟩ := mem_inter.mp hu
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp huN).2, mem_insert_self _ _⟩, u, by simp, (mem_filter.mp huR1).2⟩
      · intro u1 hu1 u2 hu2 heq
        have h2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_inter.mp hu1).1).2).1).2
        have hne1 : v ≠ u1 := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
        have hm : u1 ∈ ({v, u2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact absurd h.symm hne1; exact h
      · intro e he; obtain ⟨he1, y, hye, hyd3⟩ := mem_filter.mp he
        obtain ⟨heE, hve⟩ := mem_filter.mp he1
        have hvy : v ≠ y := fun h => by have := (mem_filter.mp hvR0).2; rw [h] at this; omega
        have he_eq : e = {v, y} := by
          symm; refine eq_of_subset_of_card_le ?_ (by rw [card_pair hvy, (mem_filter.mp (mem_filter.mp heE).1).2])
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        exact ⟨y, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ y, he_eq ▸ heE⟩, mem_filter.mpr ⟨(mem_filter.mp heE).2.1 hye, hyd3⟩⟩, he_eq.symm⟩
    have hEd3_le1 : E_d3.card ≤ deg_eb v := card_le_card (filter_subset _ _)
    have hEd3_le2 : E_d3.card ≤ R1.card := hEd3_eq ▸ card_le_card inter_subset_right
    have hNv_sdiff : Nv \ R1 ⊆ R0.erase v := fun u hu => by
      obtain ⟨huN, huNot1⟩ := mem_sdiff.mp hu
      rcases mem_union.mp (hNv_sub huN) with h0 | h1; exact h0; exact absurd h1 huNot1
    have hcs_nv := card_sdiff_add_card_inter Nv R1
    have hle_r0 : (Nv \ R1).card ≤ R0.card - 1 := (card_le_card hNv_sdiff).trans (by rw [card_erase_of_mem hvR0])
    change ((E_bad.filter fun e => v ∈ e).filter fun e => ∃ y ∈ e, (L.filter fun b => b.card = 3 ∧ y ∈ b).card = 1).card = (Nv ∩ R1).card at hEd3_eq
    refine ⟨by omega, by omega, hEd3_le1, hEd3_le2, by omega⟩
  · -- Per v ∈ R1 with deg_eb v = 0 => R0.card ≤ sh_v!
    intro v hvR1 hdeg0
    have hvR : v ∈ R := (mem_filter.mp hvR1).1
    have hpos4 : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by rw [hR_W1 v hvR]; omega
    obtain ⟨bv, hbv⟩ := card_pos.mp hpos4
    have hbvL4 : bv ∈ L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp hbv).1, (mem_filter.mp hbv).2.1⟩
    have hvbv : v ∈ bv := (mem_filter.mp hbv).2.2
    have hsub : R0 ⊆ (bv ∩ R).erase v := by
      intro x hxR0
      have hxv : x ≠ v := fun h => Finset.disjoint_left.mp hdisj_R01 hxR0 (h ▸ hvR1)
      rcases hpair_dich x hxR0 v (mem_union_right _ hvR1) hxv with hE | ⟨b, hbL, hb4c, hsub⟩
      · exfalso; have : 0 < deg_eb v := card_pos.mpr ⟨{x, v}, mem_filter.mpr ⟨hE, by simp⟩⟩; omega
      · have hbeq : b = bv := card_le_one.mp (show (L.filter fun a => a.card = 4 ∧ v ∈ a).card ≤ 1 by rw [hR_W1 v hvR])
          _ (mem_filter.mpr ⟨hbL, hb4c, hsub (by simp)⟩)
          _ (mem_filter.mpr ⟨(mem_filter.mp hbv).1, (mem_filter.mp hbv).2.1, hvbv⟩)
        exact mem_erase.mpr ⟨hxv, mem_inter.mpr ⟨hbeq ▸ hsub (by simp), (mem_filter.mp hxR0).1⟩⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_inter.mpr ⟨hvbv, hvR⟩)] at hle
    have := hcap_sh bv hbvL4; omega
  · -- R0.card + R1.card ≤ 4 => ∀ v ∈ R0, deg_eb v ≤ 3!
    intro hle4 v hvR0
    have hvR : v ∈ R := (mem_filter.mp hvR0).1
    let Nv := Finset.univ.filter fun u : Fin 13 => ({v, u} : Block13) ∈ E_bad
    have hNv_card : Nv.card = deg_eb v := by
      refine Finset.card_bij (fun u _ => ({v, u} : Block13)) ?_ ?_ ?_
      · intro u hu; exact mem_filter.mpr ⟨(mem_filter.mp hu).2, mem_insert_self _ _⟩
      · intro u1 hu1 u2 hu2 heq
        have h2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hu1).2).1).2
        have hne1 : v ≠ u1 := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
        have hm : u1 ∈ ({v, u2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact absurd h.symm hne1; exact h
      · intro e he; obtain ⟨heE, hve⟩ := mem_filter.mp he
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp heE).1).2
        simp only [mem_insert, mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact ⟨b, mem_filter.mpr ⟨mem_univ b, heE⟩, rfl⟩
        · exact ⟨a, mem_filter.mpr ⟨mem_univ a, pair_comm v a ▸ heE⟩, pair_comm _ _⟩
    have hNv_sub : Nv ⊆ (R0.erase v) ∪ R1 := by
      intro u hu; have heE := (mem_filter.mp hu).2
      have h2 := (mem_filter.mp (mem_filter.mp heE).1).2
      have hne : u ≠ v := fun h => by rw [h, pair_eq_singleton, card_singleton] at h2; omega
      have huR : u ∈ R := (mem_filter.mp heE).2.1 (by simp)
      have hud3 := (mem_filter.mp heE).2.2.1 u (by simp)
      by_cases h0 : (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0
      · exact mem_union_left _ (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨huR, h0⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨huR, by omega⟩)
    have hle := card_le_card hNv_sub
    rw [card_union_of_disjoint (hdisj_R01.mono_left (erase_subset _ _)), card_erase_of_mem hvR0] at hle
    have hpos : 1 ≤ R0.card := card_pos.mpr ⟨v, hvR0⟩
    omega
  · -- R0.card + R1.card = 5, 1 ≤ R0.card => R.card = 5 => sh_v = 0 => ∀ v ∈ R0, deg_eb v = 4 and ∀ v ∈ R1, 1 ≤ deg_eb v!
    intro heq5 hR0_pos
    have hsubR : R0 ∪ R1 ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
    have hR5 : R.card = 5 := by
      have := card_le_card hsubR; rw [card_union_of_disjoint hdisj_R01] at this; omega
    have hdp6 : 3 * W0 + W1 = 6 := hR5_dp0 hR5
    have hsh0 : sh_v = 0 := by simp [sh_v, hdp6]
    constructor
    · intro v hvR0
      have hvR : v ∈ R := (mem_filter.mp hvR0).1
      have hpos4 : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card := by rw [hR_W1 v hvR]; omega
      obtain ⟨bv, hbv⟩ := card_pos.mp hpos4
      have hbvL4 : bv ∈ L.filter fun b => b.card = 4 := mem_filter.mpr ⟨(mem_filter.mp hbv).1, (mem_filter.mp hbv).2.1⟩
      have hvbv : v ∈ bv := (mem_filter.mp hbv).2.2
      -- Every u ∈ (R0.erase v) ∪ R1 is NOT in bv (since |bv ∩ R| ≤ 1), so {v, u} ∈ E_bad!
      have hcard_bv : (bv ∩ R).card ≤ 1 := by have := hcap_sh bv hbvL4; omega
      have hbij : deg_eb v = ((R0.erase v) ∪ R1).card := by
        symm; refine Finset.card_bij (fun u _ => ({v, u} : Block13)) ?_ ?_ ?_
        · intro u hu
          have hne : u ≠ v := by
            rcases mem_union.mp hu with h | h; exact (mem_erase.mp h).1
            exact fun heq => Finset.disjoint_left.mp hdisj_R01 hvR0 (heq ▸ h)
          have huU' : u ∈ R0 ∪ R1 := union_subset_union_left (erase_subset _ _) hu
          rcases hpair_dich v hvR0 u huU' hne.symm with hE | ⟨b, hbL, hb4c, hsub⟩
          · exact mem_filter.mpr ⟨hE, mem_insert_self _ _⟩
          · exfalso
            have hbeq : b = bv := card_le_one.mp (show (L.filter fun a => a.card = 4 ∧ v ∈ a).card ≤ 1 by rw [hR_W1 v hvR])
              _ (mem_filter.mpr ⟨hbL, hb4c, hsub (by simp)⟩)
              _ (mem_filter.mpr ⟨(mem_filter.mp hbv).1, (mem_filter.mp hbv).2.1, hvbv⟩)
            have huR : u ∈ R := by rcases mem_union.mp huU' with h | h <;> exact (mem_filter.mp h).1
            exact hne (card_le_one.mp hcard_bv _ (mem_inter.mpr ⟨hbeq ▸ hsub (by simp), huR⟩) _ (mem_inter.mpr ⟨hvbv, hvR⟩))
        · intro u1 hu1 u2 hu2 heq
          have hne1 : u1 ≠ v := by
            rcases mem_union.mp hu1 with h | h; exact (mem_erase.mp h).1
            exact fun heq => Finset.disjoint_left.mp hdisj_R01 hvR0 (heq ▸ h)
          have hm : u1 ∈ ({v, u2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h; exact absurd h hne1; exact h
        · intro e he; obtain ⟨heE, hve⟩ := mem_filter.mp he
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_filter.mp heE).1).2
          have hmem : ∀ u : Fin 13, u ∈ ({a, b} : Block13) → u ≠ v → u ∈ (R0.erase v) ∪ R1 := fun u hu hne => by
            have huR := (mem_filter.mp heE).2.1 hu
            have hud3 := (mem_filter.mp heE).2.2.1 u hu
            by_cases h0 : (L.filter fun c => c.card = 3 ∧ u ∈ c).card = 0
            · exact mem_union_left _ (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨huR, h0⟩⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨huR, by omega⟩)
          simp only [mem_insert, mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact ⟨b, hmem b (by simp) hab.symm, rfl⟩
          · exact ⟨a, hmem a (by simp) hab, pair_comm _ _⟩
      rw [hbij, card_union_of_disjoint (hdisj_R01.mono_left (erase_subset _ _)), card_erase_of_mem hvR0]; omega
    · intro v hvR1
      by_contra h0; push Not at h0
      have hdeg0 : deg_eb v = 0 := by omega
      have hvR : v ∈ R := (mem_filter.mp hvR1).1
      obtain ⟨x0, hx0R0⟩ := card_pos.mp hR0_pos
      have hxv : x0 ≠ v := fun h => Finset.disjoint_left.mp hdisj_R01 hx0R0 (h ▸ hvR1)
      rcases hpair_dich x0 hx0R0 v (mem_union_right _ hvR1) hxv with hE | ⟨b, hbL, hb4c, hsub⟩
      · have : 0 < deg_eb v := card_pos.mpr ⟨{x0, v}, mem_filter.mpr ⟨hE, by simp⟩⟩; omega
      · have hcard_b : (b ∩ R).card ≤ 1 := by have := hcap_sh b (mem_filter.mpr ⟨hbL, hb4c⟩); omega
        exact hxv (card_le_one.mp hcard_b _ (mem_inter.mpr ⟨hsub (by simp), (mem_filter.mp hx0R0).1⟩)
          _ (mem_inter.mpr ⟨hsub (by simp), hvR⟩))

set_option maxHeartbeats 800000 in
/-- Per-color blocking, packing, and convex pair lower bounds for any single `c ∈ C_reach`. -/
private lemma per_color_bounds (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N_base : Fin 7 → Finset Block13)
    (R : Finset (Fin 13))
    (hNb_subR : ∀ c, ∀ e ∈ N_base c, e ⊆ R)
    (Q : Finset (Fin 13)) (v_i : Fin 13)
    (N : Fin 7 → Finset Block13)
    (hV : ValidOn L c3 N_base Q N)
    (hmin : ∀ N', ValidOn L c3 N_base Q N' → scoreN L v_i N ≤ scoreN L v_i N')
    (A_uncov A_cov : Finset (Fin 13))
    (hdisj_AC : Disjoint A_uncov A_cov)
    (N2p : Finset (Fin 13))
    (hN2p_no_vi : v_i ∉ N2p)
    (hAC_sub : A_uncov ∪ A_cov ⊆ N2p)
    (hN2p_no_eb : ∀ w ∈ N2p, ({v_i, w} : Block13) ∉ Finset.univ.biUnion N_base)
    (drop_u0 : Bool) (u0 : Fin 13)
    (hdrop_props : drop_u0 = true → u0 ∈ N2p ∧ (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card = 0)
    (c : Fin 7)
    (hviU : v_i ∉ colorU c3 c)
    (hviNb : ∀ e ∈ N_base c, v_i ∉ e)
    (hblock_u : ∀ y ∈ A_uncov, y ∈ colorU c3 c ∨ ∃ e ∈ (N c).filter (fun f => v_i ∉ f), y ∈ e)
    (hblock_c : ∀ z ∈ A_cov, z ∈ colorU c3 c ∨ ∃ e ∈ (N c).filter (fun f => v_i ∉ f), z ∈ e)
    (hswap : ∀ e ∈ ((N c).filter fun f => v_i ∉ f) \ N_base c, ∀ y ∈ e, y ∈ A_uncov →
      ∃ w ∈ e, w ≠ y ∧ w ∈ Q.filter fun x => remN L N x = 6) :
    let Q_6 := Q.filter fun x => remN L N x = 6
    let Q_cov6 := Q_6 ∩ A_cov
    let Q_oth6 := Q_6 \ A_cov
    let N_noVi := (N c).filter fun f => v_i ∉ f
    let N_nonBase := N_noVi \ N_base c
    let N2pp := if drop_u0 then N2p.erase u0 else N2p
    let R_unadj := (R.erase v_i).filter fun w => ({v_i, w} : Block13) ∉ Finset.univ.biUnion N_base
    let B4 := (colorBc c3 c).filter fun X => X.1.card = 4
    let B3 := (colorBc c3 c).filter fun X => X.1.card = 3
    let c4 := B4.card
    let c3c := B3.card
    let k4 := ∑ X ∈ B4, (X.1 ∩ N2pp).card
    let k3 := ∑ X ∈ B3, (X.1 ∩ N2pp).card
    let pr := ∑ X ∈ colorBc c3 c, (X.1 ∩ N2pp).card.choose 2
    let eb := (N c ∩ N_base c).card
    let mc := (Q_cov6.filter fun x => ∃ e ∈ N_nonBase, x ∈ e).card
    let mo := (Q_oth6.filter fun x => ∃ e ∈ N_nonBase, x ∈ e).card
    let u0h := if drop_u0 = true ∧ u0 ∈ colorU c3 c then 1 else 0
    (colorU c3 c ∩ N2p).card = k4 + k3 + u0h ∧
    u0h ≤ c3c ∧
    k4 ≤ 4 * c4 ∧ k3 + u0h ≤ 3 * c3c ∧ k4 + k3 ≤ N2pp.card ∧
    4 * c4 + 3 * c3c ≤ k4 + k3 + u0h + (12 - N2p.card) ∧
    4 * c4 + 3 * c3c + 2 * eb + mc + mo ≤ 12 ∧
    A_uncov.card ≤ k4 + k3 + u0h + mc + mo + 2 * eb ∧
    A_uncov.card ≤ k4 + k3 + u0h + mc + mo + R_unadj.card ∧
    A_uncov.card + A_cov.card ≤ k4 + k3 + u0h + 2 * mc + mo + 2 * eb ∧
    A_uncov.card + A_cov.card ≤ k4 + k3 + u0h + 2 * mc + mo + R_unadj.card ∧
    (drop_u0 = true → u0 ∈ Q_cov6 → (∀ e ∈ N_nonBase, u0 ∈ e → Disjoint (e.erase u0) A_uncov) →
      (∀ e ∈ N_base c, u0 ∉ e) →
      A_uncov.card + 1 ≤ k4 + k3 + mc + u0h + mo + 2 * eb ∧
      (A_cov.card = 1 → A_uncov.card + 1 ≤ k4 + k3 + u0h + mc + mo + 2 * eb)) ∧
    (k4 + k3 ≤ pr + c4 + c3c ∧ 2 * k4 + k3 ≤ pr + 3 * c4 + c3c ∧
     2 * k4 + 2 * k3 ≤ pr + 3 * c4 + 3 * c3c ∧ 3 * k4 + 2 * k3 ≤ pr + 6 * c4 + 3 * c3c ∧
     k4 ≤ pr + c4 ∧ 2 * k4 ≤ pr + 3 * c4 ∧ 3 * k4 ≤ pr + 6 * c4 ∧
     k3 ≤ pr + c3c ∧ 2 * k3 ≤ pr + 3 * c3c ∧
     k4 + 2 * k3 ≤ pr + c4 + 3 * c3c ∧ 3 * k4 + k3 ≤ pr + 6 * c4 + c3c) := by
  intro Q_6 Q_cov6 Q_oth6 N_noVi N_nonBase N2pp R_unadj B4 B3 c4 c3c k4 k3 pr eb mc mo u0h
  have hdisj_Bc : (colorBc c3 c : Set ↑(L.filter fun b => 3 ≤ b.card)).PairwiseDisjoint (fun X => X.1) := fun A hA B hB hne => by
    show Disjoint A.1 B.1
    rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne'
    exact hc3 A B hne (nonempty_iff_ne_empty.mpr hne') ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hdisj_B43 : Disjoint B4 B3 := Finset.disjoint_left.mpr fun X h4 h3 => by
    have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hun_B43 : B4 ∪ B3 = colorBc c3 c := by
    ext X; simp only [B4, B3, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; have h3 := (mem_filter.mp X.2).2; have h4 := hb4 X.1 (mem_filter.mp X.2).1
      by_cases h4' : X.1.card = 4; exact Or.inl ⟨h, h4'⟩; exact Or.inr ⟨h, by omega⟩
  -- 1. (colorU c3 c ∩ N2pp).card = k4 + k3 and (colorU c3 c ∩ N2p).card = k4 + k3 + u0h!
  have hU_pp : (colorU c3 c ∩ N2pp).card = k4 + k3 := by
    have heq : colorU c3 c ∩ N2pp = (colorBc c3 c).biUnion fun X => X.1 ∩ N2pp := by
      ext x; simp only [colorU, mem_inter, mem_biUnion]; tauto
    rw [heq, card_biUnion (fun A hA B hB hne => (hdisj_Bc hA hB hne).mono inter_subset_left inter_subset_left),
      ← hun_B43, sum_union hdisj_B43]
  have hU_p : (colorU c3 c ∩ N2p).card = k4 + k3 + u0h := by
    by_cases hd : drop_u0 = true
    · obtain ⟨hu0N2p, _⟩ := hdrop_props hd
      have hpp : N2pp = N2p.erase u0 := by simp [N2pp, hd]
      by_cases hu0U : u0 ∈ colorU c3 c
      · have hu0h : u0h = 1 := by simp [u0h, hd, hu0U]
        have heq : colorU c3 c ∩ N2p = insert u0 (colorU c3 c ∩ N2pp) := by
          rw [hpp]; ext x; simp only [mem_inter, mem_insert, mem_erase]
          constructor
          · intro ⟨hxU, hxP⟩; by_cases hx : x = u0; exact Or.inl hx; exact Or.inr ⟨hxU, hx, hxP⟩
          · rintro (rfl | ⟨hxU, _, hxP⟩); exact ⟨hu0U, hu0N2p⟩; exact ⟨hxU, hxP⟩
        rw [heq, card_insert_of_notMem (by rw [hpp]; simp), hU_pp, hu0h]
      · have hu0h : u0h = 0 := by simp [u0h, hd, hu0U]
        have heq : colorU c3 c ∩ N2p = colorU c3 c ∩ N2pp := by
          rw [hpp]; ext x; simp only [mem_inter, mem_erase]
          exact ⟨fun ⟨hxU, hxP⟩ => ⟨hxU, fun h => hu0U (h ▸ hxU), hxP⟩, fun ⟨hxU, _, hxP⟩ => ⟨hxU, hxP⟩⟩
        rw [heq, hU_pp, hu0h, add_zero]
    · have hpp : N2pp = N2p := by simp [N2pp, hd]
      have hu0h : u0h = 0 := by simp [u0h, hd]
      rw [← hpp, hU_pp, hu0h, add_zero]
  have hu0h_le_c3 : u0h ≤ c3c := by
    by_cases h : drop_u0 = true ∧ u0 ∈ colorU c3 c
    · simp only [u0h, h, and_self, ↓reduceIte]
      obtain ⟨_, hd4u0⟩ := hdrop_props h.1
      obtain ⟨X, hXc, hu0X⟩ := mem_biUnion.mp h.2
      have hXL := (mem_filter.mp X.2).1; have hX3 := (mem_filter.mp X.2).2; have hX4 := hb4 X.1 hXL
      have hne4 : X.1.card ≠ 4 := fun h4 => by
        have : 0 < (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card := card_pos.mpr ⟨X.1, mem_filter.mpr ⟨hXL, h4, hu0X⟩⟩
        omega
      exact card_pos.mpr ⟨X, mem_filter.mpr ⟨hXc, by omega⟩⟩
    · simp [u0h, h]
  have hk4_le : k4 ≤ 4 * c4 := by
    calc k4 ≤ ∑ _X ∈ B4, 4 := sum_le_sum fun X hX => (card_le_card inter_subset_left).trans (le_of_eq (mem_filter.mp hX).2)
      _ = 4 * c4 := by rw [sum_const, smul_eq_mul, mul_comm]
  have hk3_u0h_le : k3 + u0h ≤ 3 * c3c := by
    have hper : ∀ X ∈ B3, (X.1 ∩ N2pp).card + (if drop_u0 = true ∧ u0 ∈ X.1 then 1 else 0) ≤ 3 := fun X hX => by
      have hX3 : X.1.card = 3 := (mem_filter.mp hX).2
      by_cases h : drop_u0 = true ∧ u0 ∈ X.1
      · simp only [h, and_self, ↓reduceIte]
        have hsub : X.1 ∩ N2pp ⊆ X.1.erase u0 := fun x hx => by
          have hpp : N2pp = N2p.erase u0 := by simp [N2pp, h.1]
          rw [hpp] at hx; exact mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hx).2).1, (mem_inter.mp hx).1⟩
        have hle := card_le_card hsub; rw [card_erase_of_mem h.2, hX3] at hle; omega
      · simp only [h, ↓reduceIte, add_zero]
        exact (card_le_card inter_subset_left).trans (le_of_eq hX3)
    have hsum := sum_le_sum hper
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at hsum
    have hu0_le_sum : u0h ≤ ∑ X ∈ B3, if drop_u0 = true ∧ u0 ∈ X.1 then 1 else 0 := by
      by_cases h : drop_u0 = true ∧ u0 ∈ colorU c3 c
      · obtain ⟨_, hd4u0⟩ := hdrop_props h.1
        obtain ⟨X, hXc, hu0X⟩ := mem_biUnion.mp h.2
        have hXL := (mem_filter.mp X.2).1; have hX3 := (mem_filter.mp X.2).2; have hX4 := hb4 X.1 hXL
        have hne4 : X.1.card ≠ 4 := fun h4 => by
          have : 0 < (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card := card_pos.mpr ⟨X.1, mem_filter.mpr ⟨hXL, h4, hu0X⟩⟩
          omega
        have hXB3 : X ∈ B3 := mem_filter.mpr ⟨hXc, by omega⟩
        have h1 : u0h = 1 := if_pos h
        rw [h1]
        calc 1 = (if drop_u0 = true ∧ u0 ∈ X.1 then 1 else 0) := by simp [h.1, hu0X]
          _ ≤ ∑ Y ∈ B3, if drop_u0 = true ∧ u0 ∈ Y.1 then 1 else 0 :=
            Finset.single_le_sum (f := fun Y => if drop_u0 = true ∧ u0 ∈ Y.1 then 1 else 0) (fun _ _ => Nat.zero_le _) hXB3
      · simp [u0h, h]
    omega
  have hk_eff : k4 + k3 ≤ N2pp.card := hU_pp ▸ card_le_card inter_subset_right
  have hu_card : (colorU c3 c).card = 4 * c4 + 3 * c3c := by
    unfold colorU
    rw [card_biUnion hdisj_Bc, ← hun_B43, sum_union hdisj_B43]
    have h4 : ∑ X ∈ B4, X.1.card = 4 * c4 := by
      rw [sum_congr rfl fun X hX => (mem_filter.mp hX).2, sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ X ∈ B3, X.1.card = 3 * c3c := by
      rw [sum_congr rfl fun X hX => (mem_filter.mp hX).2, sum_const, smul_eq_mul, mul_comm]
    rw [h4, h3]
  have hsk_u : 4 * c4 + 3 * c3c ≤ k4 + k3 + u0h + (12 - N2p.card) := by
    have hsub : colorU c3 c \ N2p ⊆ (Finset.univ.erase v_i) \ N2p := fun x hx =>
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hviU (h ▸ (mem_sdiff.mp hx).1), mem_univ x⟩, (mem_sdiff.mp hx).2⟩
    have hle := card_le_card hsub
    have hN2p_sub : N2p ⊆ Finset.univ.erase v_i := fun x hx => mem_erase.mpr ⟨fun h => hN2p_no_vi (h ▸ hx), mem_univ x⟩
    rw [card_sdiff_of_subset hN2p_sub, card_erase_of_mem (mem_univ v_i), card_univ, Fintype.card_fin] at hle
    have hcs := card_sdiff_add_card_inter (colorU c3 c) N2p
    omega
  -- 2. Packing bound: colorU c3 c, V(N c ∩ N_base c), Q_cov6_m, Q_oth6_m are pairwise disjoint subsets of univ.erase v_i!
  let Qcm := Q_cov6.filter fun x => ∃ e ∈ N_nonBase, x ∈ e
  let Qom := Q_oth6.filter fun x => ∃ e ∈ N_nonBase, x ∈ e
  let Veb := (N c ∩ N_base c).biUnion id
  have hdisj_Qc_Qo : Disjoint Qcm Qom := Finset.disjoint_left.mpr fun x h1 h2 =>
    (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp (mem_filter.mp h1).1).2
  have hVeb_card : Veb.card = 2 * eb := by
    have hd : ((N c ∩ N_base c : Finset Block13) : Set Block13).PairwiseDisjoint id := fun e1 he1 e2 he2 hne =>
      hV.2.1 c e1 (mem_inter.mp he1).1 e2 (mem_inter.mp he2).1 hne
    rw [card_biUnion hd]
    change ∑ e ∈ N c ∩ N_base c, e.card = 2 * eb
    rw [sum_congr rfl fun e he => (mem_filter.mp (hV.1 c (mem_inter.mp he).1)).2,
      sum_const, smul_eq_mul, mul_comm]
  have hpack : 4 * c4 + 3 * c3c + 2 * eb + mc + mo ≤ 12 := by
    have hsub_all : colorU c3 c ∪ Veb ∪ (Qcm ∪ Qom) ⊆ Finset.univ.erase v_i := by
      refine union_subset (union_subset ?_ ?_) (union_subset ?_ ?_)
      · intro x hx; exact mem_erase.mpr ⟨fun h => hviU (h ▸ hx), mem_univ x⟩
      · intro x hx; obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
        exact mem_erase.mpr ⟨fun h => hviNb e (mem_inter.mp he).2 (h ▸ hxe), mem_univ x⟩
      · intro x hx; obtain ⟨e, he, hxe⟩ := (mem_filter.mp hx).2
        exact mem_erase.mpr ⟨fun h => (mem_filter.mp (mem_sdiff.mp he).1).2 (h ▸ hxe), mem_univ x⟩
      · intro x hx; obtain ⟨e, he, hxe⟩ := (mem_filter.mp hx).2
        exact mem_erase.mpr ⟨fun h => (mem_filter.mp (mem_sdiff.mp he).1).2 (h ▸ hxe), mem_univ x⟩
    have hd1 : Disjoint (colorU c3 c) Veb := Finset.disjoint_left.mpr fun x hxU hxV => by
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hxU
      obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hxV
      exact Finset.disjoint_left.mp (hV.2.2.1 A e ((mem_filter.mp hA).2.symm ▸ (mem_inter.mp he).1)) hxA hxe
    have hd2 : Disjoint (colorU c3 c ∪ Veb) (Qcm ∪ Qom) := Finset.disjoint_left.mpr fun x h1 h2 => by
      have hex : ∃ e ∈ N_nonBase, x ∈ e := by
        rcases mem_union.mp h2 with h | h <;> exact (mem_filter.mp h).2
      obtain ⟨e, he, hxe⟩ := hex
      have heN : e ∈ N c := (mem_filter.mp (mem_sdiff.mp he).1).1
      rcases mem_union.mp h1 with hxU | hxV
      · obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hxU
        exact Finset.disjoint_left.mp (hV.2.2.1 A e ((mem_filter.mp hA).2.symm ▸ heN)) hxA hxe
      · obtain ⟨f, hf, hxf⟩ := mem_biUnion.mp hxV
        have hne : e ≠ f := fun h => (mem_sdiff.mp he).2 (h ▸ (mem_inter.mp hf).2)
        exact Finset.disjoint_left.mp (hV.2.1 c e heN f (mem_inter.mp hf).1 hne) hxe hxf
    have hle := card_le_card hsub_all
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_union_of_disjoint hdisj_Qc_Qo,
      hu_card, hVeb_card, card_erase_of_mem (mem_univ v_i), card_univ, Fintype.card_fin] at hle
    change 4 * c4 + 3 * c3c + 2 * eb + (mc + mo) ≤ 13 - 1 at hle
    omega
  -- 3. Per-edge inequalities on N_nonBase and blocking bounds!
  have hmc_sum : mc = ∑ e ∈ N_nonBase, (e ∩ Q_cov6).card := by
    have hd : (N_nonBase : Set Block13).PairwiseDisjoint (fun e => e ∩ Q_cov6) := fun e1 h1 e2 h2 hne =>
      (hV.2.1 c e1 (mem_filter.mp (mem_sdiff.mp h1).1).1 e2 (mem_filter.mp (mem_sdiff.mp h2).1).1 hne).mono
        inter_subset_left inter_subset_left
    have heq : Qcm = N_nonBase.biUnion fun e => e ∩ Q_cov6 := by
      ext x; simp only [Qcm, mem_filter, mem_biUnion, mem_inter]; tauto
    rw [show mc = Qcm.card from rfl, heq, card_biUnion hd]
  have hmo_sum : mo = ∑ e ∈ N_nonBase, (e ∩ Q_oth6).card := by
    have hd : (N_nonBase : Set Block13).PairwiseDisjoint (fun e => e ∩ Q_oth6) := fun e1 h1 e2 h2 hne =>
      (hV.2.1 c e1 (mem_filter.mp (mem_sdiff.mp h1).1).1 e2 (mem_filter.mp (mem_sdiff.mp h2).1).1 hne).mono
        inter_subset_left inter_subset_left
    have heq : Qom = N_nonBase.biUnion fun e => e ∩ Q_oth6 := by
      ext x; simp only [Qom, mem_filter, mem_biUnion, mem_inter]; tauto
    rw [show mo = Qom.card from rfl, heq, card_biUnion hd]
  have hper_e_u : ∀ e ∈ N_nonBase, (e ∩ A_uncov).card ≤ (e ∩ Q_cov6).card + (e ∩ Q_oth6).card := fun e he => by
    have heN := (mem_filter.mp (mem_sdiff.mp he).1).1
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp (hV.1 c heN)).2
    have hq_part : ({a, b} ∩ Q_cov6).card + ({a, b} ∩ Q_oth6).card = ({a, b} ∩ Q_6).card := by
      rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp (mem_inter.mp h1).2).2)]
      congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    rw [hq_part]
    by_cases ha : a ∈ A_uncov <;> by_cases hb : b ∈ A_uncov
    · obtain ⟨w1, hw1e, hw1a, hw1Q⟩ := hswap {a, b} he a (by simp) ha
      obtain ⟨w2, hw2e, hw2b, hw2Q⟩ := hswap {a, b} he b (by simp) hb
      have hbQ : b ∈ Q_6 := by
        simp only [mem_insert, mem_singleton] at hw1e; rcases hw1e with rfl | rfl; exact absurd rfl hw1a; exact hw1Q
      have haQ : a ∈ Q_6 := by
        simp only [mem_insert, mem_singleton] at hw2e; rcases hw2e with rfl | rfl; exact hw2Q; exact absurd rfl hw2b
      have hsub : ({a, b} : Block13) ∩ A_uncov ⊆ {a, b} ∩ Q_6 := fun x hx => by
        have hxe := (mem_inter.mp hx).1; simp only [mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl <;> exact mem_inter.mpr ⟨by simp, by assumption⟩
      exact card_le_card hsub
    · obtain ⟨w1, hw1e, hw1a, hw1Q⟩ := hswap {a, b} he a (by simp) ha
      have h1 : ({a, b} ∩ A_uncov).card ≤ 1 := by
        have hsub : ({a, b} : Block13) ∩ A_uncov ⊆ {a} := fun x hx => by
          have hxe := (mem_inter.mp hx).1; simp only [mem_insert, mem_singleton] at hxe
          rcases hxe with rfl | rfl; exact mem_singleton_self _; exact absurd (mem_inter.mp hx).2 hb
        exact (card_le_card hsub).trans (by simp)
      have h2 : 1 ≤ ({a, b} ∩ Q_6).card := card_pos.mpr ⟨w1, mem_inter.mpr ⟨hw1e, hw1Q⟩⟩
      omega
    · obtain ⟨w2, hw2e, hw2b, hw2Q⟩ := hswap {a, b} he b (by simp) hb
      have h1 : ({a, b} ∩ A_uncov).card ≤ 1 := by
        have hsub : ({a, b} : Block13) ∩ A_uncov ⊆ {b} := fun x hx => by
          have hxe := (mem_inter.mp hx).1; simp only [mem_insert, mem_singleton] at hxe
          rcases hxe with rfl | rfl; exact absurd (mem_inter.mp hx).2 ha; exact mem_singleton_self _
        exact (card_le_card hsub).trans (by simp)
      have h2 : 1 ≤ ({a, b} ∩ Q_6).card := card_pos.mpr ⟨w2, mem_inter.mpr ⟨hw2e, hw2Q⟩⟩
      omega
    · have h0 : ({a, b} ∩ A_uncov).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx
        have hxe := (mem_inter.mp hx).1; simp only [mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl; exact ha (mem_inter.mp hx).2; exact hb (mem_inter.mp hx).2
      omega
  have hper_e_uc : ∀ e ∈ N_nonBase, (e ∩ (A_uncov ∪ A_cov)).card ≤ 2 * (e ∩ Q_cov6).card + (e ∩ Q_oth6).card := fun e he => by
    have heN := (mem_filter.mp (mem_sdiff.mp he).1).1
    have hvi_not := (mem_filter.mp (mem_sdiff.mp he).1).2
    have hnot_nb := (mem_sdiff.mp he).2
    have he2 : e.card = 2 := (mem_filter.mp (hV.1 c heN)).2
    by_cases hqc : 1 ≤ (e ∩ Q_cov6).card
    · have hle : (e ∩ (A_uncov ∪ A_cov)).card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq he2)
      omega
    · have hqc0 : (e ∩ Q_cov6).card = 0 := by omega
      obtain ⟨x0, hx0Q6, hx0e⟩ := edge_hits_Q6_or_vi L c3 N_base Q v_i N hV hmin c e heN hnot_nb hvi_not
      have hx0_not_Ac : x0 ∉ A_cov := fun hAc => by
        have : 0 < (e ∩ Q_cov6).card := card_pos.mpr ⟨x0, mem_inter.mpr ⟨hx0e, mem_inter.mpr ⟨hx0Q6, hAc⟩⟩⟩
        omega
      have hx0Qo : x0 ∈ Q_oth6 := mem_sdiff.mpr ⟨hx0Q6, hx0_not_Ac⟩
      have hqo_pos : 1 ≤ (e ∩ Q_oth6).card := card_pos.mpr ⟨x0, mem_inter.mpr ⟨hx0e, hx0Qo⟩⟩
      by_cases hqo2 : 2 ≤ (e ∩ Q_oth6).card
      · have hle : (e ∩ (A_uncov ∪ A_cov)).card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq he2)
        omega
      · -- Exactly 1 vertex x0 ∈ e ∩ Q_6 (and it's in Q_oth6), other vertex w ∉ Q_6!
        -- So x0 ∉ A_uncov (by hswap!) and x0 ∉ A_cov, hence x0 ∉ A_uncov ∪ A_cov -> |e ∩ (A_uncov ∪ A_cov)| ≤ 1!
        have hx0_not_Au : x0 ∉ A_uncov := fun hAu => by
          obtain ⟨w, hwe, hwx0, hwQ6⟩ := hswap e he x0 hx0e hAu
          have hw_not_Ac : w ∉ A_cov := fun hAc => by
            have : 0 < (e ∩ Q_cov6).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwe, mem_inter.mpr ⟨hwQ6, hAc⟩⟩⟩
            omega
          have hsub2 : ({x0, w} : Block13) ⊆ e ∩ Q_oth6 := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_inter.mpr ⟨hx0e, hx0Qo⟩
            · exact mem_inter.mpr ⟨hwe, mem_sdiff.mpr ⟨hwQ6, hw_not_Ac⟩⟩
          have h2 : 2 ≤ (e ∩ Q_oth6).card := (card_pair hwx0.symm) ▸ card_le_card hsub2
          omega
        have hsub : e ∩ (A_uncov ∪ A_cov) ⊆ e.erase x0 := fun z hz => by
          obtain ⟨hze, hzU⟩ := mem_inter.mp hz
          refine mem_erase.mpr ⟨fun h => ?_, hze⟩
          rw [h] at hzU; rcases mem_union.mp hzU with h' | h'; exact hx0_not_Au h'; exact hx0_not_Ac h'
        have hle := card_le_card hsub; rw [card_erase_of_mem hx0e, he2] at hle; omega
  -- Helper: Veb ∩ (A_uncov ∪ A_cov) ⊆ R_unadj!
  have hVeb_sub_Runadj : Veb ∩ (A_uncov ∪ A_cov) ⊆ R_unadj := by
    intro w hw
    obtain ⟨hwV, hwAC⟩ := mem_inter.mp hw
    obtain ⟨e, he, hwe⟩ := mem_biUnion.mp hwV
    have hwR : w ∈ R := hNb_subR c e (mem_inter.mp he).2 hwe
    have hw_ne_vi : w ≠ v_i := fun h => hviNb e (mem_inter.mp he).2 (h ▸ hwe)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hw_ne_vi, hwR⟩, hN2p_no_eb w (hAC_sub hwAC)⟩
  -- Covering of A_uncov and A_uncov ∪ A_cov!
  have hcov_u : A_uncov ⊆ (colorU c3 c ∩ N2p) ∪ (N_nonBase.biUnion fun e => e ∩ A_uncov) ∪ (Veb ∩ (A_uncov ∪ A_cov)) := by
    intro y hy
    rcases hblock_u y hy with hyU | ⟨e, he_nv, hye⟩
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hyU, hAC_sub (mem_union_left _ hy)⟩))
    · by_cases hnb : e ∈ N_base c
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨e, mem_inter.mpr ⟨(mem_filter.mp he_nv).1, hnb⟩, hye⟩, mem_union_left _ hy⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨e, mem_sdiff.mpr ⟨he_nv, hnb⟩, mem_inter.mpr ⟨hye, hy⟩⟩))
  have hcov_uc : A_uncov ∪ A_cov ⊆ (colorU c3 c ∩ N2p) ∪ (N_nonBase.biUnion fun e => e ∩ (A_uncov ∪ A_cov)) ∪ (Veb ∩ (A_uncov ∪ A_cov)) := by
    intro w hw
    have hbl : w ∈ colorU c3 c ∨ ∃ e ∈ N_noVi, w ∈ e := by
      rcases mem_union.mp hw with hu | hc; exact hblock_u w hu; exact hblock_c w hc
    rcases hbl with hwU | ⟨e, he_nv, hwe⟩
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hwU, hAC_sub hw⟩))
    · by_cases hnb : e ∈ N_base c
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨e, mem_inter.mpr ⟨(mem_filter.mp he_nv).1, hnb⟩, hwe⟩, hw⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨e, mem_sdiff.mpr ⟨he_nv, hnb⟩, mem_inter.mpr ⟨hwe, hw⟩⟩))
  have hVeb_inter_le1 : (Veb ∩ (A_uncov ∪ A_cov)).card ≤ 2 * eb := hVeb_card ▸ card_le_card inter_subset_left
  have hVeb_inter_le2 : (Veb ∩ (A_uncov ∪ A_cov)).card ≤ R_unadj.card := card_le_card hVeb_sub_Runadj
  have hsum_u_nb : (N_nonBase.biUnion fun e => e ∩ A_uncov).card ≤ mc + mo := by
    calc (N_nonBase.biUnion fun e => e ∩ A_uncov).card
        ≤ ∑ e ∈ N_nonBase, (e ∩ A_uncov).card := card_biUnion_le
      _ ≤ ∑ e ∈ N_nonBase, ((e ∩ Q_cov6).card + (e ∩ Q_oth6).card) := sum_le_sum hper_e_u
      _ = mc + mo := by rw [sum_add_distrib, ← hmc_sum, ← hmo_sum]
  have hsum_uc_nb : (N_nonBase.biUnion fun e => e ∩ (A_uncov ∪ A_cov)).card ≤ 2 * mc + mo := by
    calc (N_nonBase.biUnion fun e => e ∩ (A_uncov ∪ A_cov)).card
        ≤ ∑ e ∈ N_nonBase, (e ∩ (A_uncov ∪ A_cov)).card := card_biUnion_le
      _ ≤ ∑ e ∈ N_nonBase, (2 * (e ∩ Q_cov6).card + (e ∩ Q_oth6).card) := sum_le_sum hper_e_uc
      _ = 2 * mc + mo := by rw [sum_add_distrib, ← mul_sum, ← hmc_sum, ← hmo_sum]
  have hbl_u_base : A_uncov.card ≤ k4 + k3 + u0h + mc + mo + (Veb ∩ (A_uncov ∪ A_cov)).card := by
    have h1 := (card_le_card hcov_u).trans (card_union_le _ _)
    have h2 := card_union_le (colorU c3 c ∩ N2p) (N_nonBase.biUnion fun e => e ∩ A_uncov)
    omega
  have hbl_uc_base : A_uncov.card + A_cov.card ≤ k4 + k3 + u0h + 2 * mc + mo + (Veb ∩ (A_uncov ∪ A_cov)).card := by
    have h1 := (card_le_card hcov_uc).trans (card_union_le _ _)
    have h2 := card_union_le (colorU c3 c ∩ N2p) (N_nonBase.biUnion fun e => e ∩ (A_uncov ∪ A_cov))
    rw [card_union_of_disjoint hdisj_AC] at h1
    omega
  -- 4. ModeB = 2 strengthened blocking when drop_u0 = true, u0 ∈ Q_cov6, u0_no_Auncov!
  have hmodeB2 : drop_u0 = true → u0 ∈ Q_cov6 →
      (∀ e ∈ N_nonBase, u0 ∈ e → Disjoint (e.erase u0) A_uncov) →
      (∀ e ∈ N_base c, u0 ∉ e) →
      A_uncov.card + 1 ≤ k4 + k3 + mc + u0h + mo + 2 * eb ∧
      (A_cov.card = 1 → A_uncov.card + 1 ≤ k4 + k3 + u0h + mc + mo + 2 * eb) := by
    intro hdrop hu0Qc hnoAu hu0Nb
    have hu0Ac : u0 ∈ A_cov := (mem_inter.mp hu0Qc).2
    have hu0_not_Au : u0 ∉ A_uncov := Finset.disjoint_right.mp hdisj_AC hu0Ac
    have hcov_u_pp : A_uncov ⊆ (colorU c3 c ∩ N2pp) ∪ (N_nonBase.biUnion fun e => e ∩ A_uncov) ∪ (Veb ∩ (A_uncov ∪ A_cov)) := by
      intro y hy
      rcases hblock_u y hy with hyU | ⟨e, he_nv, hye⟩
      · have hypp : y ∈ N2pp := by
          simp only [N2pp, hdrop, ↓reduceIte]
          exact mem_erase.mpr ⟨fun h => hu0_not_Au (h ▸ hy), hAC_sub (mem_union_left _ hy)⟩
        exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hyU, hypp⟩))
      · by_cases hnb : e ∈ N_base c
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨e, mem_inter.mpr ⟨(mem_filter.mp he_nv).1, hnb⟩, hye⟩, mem_union_left _ hy⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨e, mem_sdiff.mpr ⟨he_nv, hnb⟩, mem_inter.mpr ⟨hye, hy⟩⟩))
    -- Note: u0 ∈ A_cov is covered in c by U_c (u0h = 1) OR by some e ∈ N_nonBase (since u0 ∉ e for e ∈ N_base c)!
    have hu0_cov : u0h = 1 ∨ ∃ e ∈ N_nonBase, u0 ∈ e := by
      rcases hblock_c u0 hu0Ac with hu0U | ⟨e, he_nv, hu0e⟩
      · exact Or.inl (by simp [u0h, hdrop, hu0U])
      · exact Or.inr ⟨e, mem_sdiff.mpr ⟨he_nv, fun hnb => hu0Nb e hnb hu0e⟩, hu0e⟩
    have h1 : A_uncov.card + 1 ≤ k4 + k3 + mc + u0h + mo + 2 * eb := by
      rcases hu0_cov with hu01 | ⟨e0, he0, hu0e0⟩
      · have ha := (card_le_card hcov_u_pp).trans (card_union_le _ _)
        have hb := card_union_le (colorU c3 c ∩ N2pp) (N_nonBase.biUnion fun e => e ∩ A_uncov)
        omega
      · -- e0 ∈ N_nonBase has u0 ∈ e0 ∩ Q_cov6 AND e0 ∩ A_uncov = ∅!
        have he0_Au0 : (e0 ∩ A_uncov).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro y hy
          obtain ⟨hye0, hyAu⟩ := mem_inter.mp hy
          have hne : y ≠ u0 := fun h => hu0_not_Au (h ▸ hyAu)
          exact Finset.disjoint_left.mp (hnoAu e0 he0 hu0e0) (mem_erase.mpr ⟨hne, hye0⟩) hyAu
        have he0_Qc_pos : 1 ≤ (e0 ∩ Q_cov6).card := card_pos.mpr ⟨u0, mem_inter.mpr ⟨hu0e0, hu0Qc⟩⟩
        have hsum_drop : (N_nonBase.biUnion fun e => e ∩ A_uncov).card + 1 ≤ mc + mo := by
          have hper' : ∀ e ∈ N_nonBase, (e ∩ A_uncov).card + (if e = e0 then 1 else 0) ≤ (e ∩ Q_cov6).card + (e ∩ Q_oth6).card := fun e he => by
            split_ifs with hee
            · subst hee; omega
            · exact hper_e_u e he
          have hs := sum_le_sum hper'
          rw [sum_add_distrib, sum_add_distrib, ← hmc_sum, ← hmo_sum] at hs
          have hite : ∑ e ∈ N_nonBase, (if e = e0 then 1 else 0) = 1 := by
            rw [sum_ite_eq' N_nonBase e0 (fun _ => 1), if_pos he0]
          have hbi := card_biUnion_le (s := N_nonBase) (t := fun e => e ∩ A_uncov)
          omega
        have ha := (card_le_card hcov_u_pp).trans (card_union_le _ _)
        have hb := card_union_le (colorU c3 c ∩ N2pp) (N_nonBase.biUnion fun e => e ∩ A_uncov)
        omega
    refine ⟨h1, fun hAc1 => ?_⟩
    -- If A_cov.card = 1, then A_cov = {u0}, so EVERY e ∈ N_nonBase has (e ∩ (A_uncov ∪ A_cov)).card ≤ (e ∩ Q_cov6).card + (e ∩ Q_oth6).card!
    have hAc_eq : A_cov = {u0} := by
      ext z; simp only [mem_singleton]
      exact ⟨fun hz => card_le_one.mp (by omega : A_cov.card ≤ 1) _ hz _ hu0Ac, fun h => h ▸ hu0Ac⟩
    have hper_1 : ∀ e ∈ N_nonBase, (e ∩ (A_uncov ∪ A_cov)).card ≤ (e ∩ Q_cov6).card + (e ∩ Q_oth6).card := fun e he => by
      by_cases hu0e : u0 ∈ e
      · have hsub : e ∩ (A_uncov ∪ A_cov) ⊆ {u0} := fun z hz => by
          obtain ⟨hze, hzU⟩ := mem_inter.mp hz
          rcases mem_union.mp hzU with hAu | hAc
          · by_contra hne
            have hzne : z ≠ u0 := fun h => hne (h ▸ mem_singleton_self u0)
            exact Finset.disjoint_left.mp (hnoAu e he hu0e) (mem_erase.mpr ⟨hzne, hze⟩) hAu
          · rw [hAc_eq] at hAc; exact hAc
        have hle1 : (e ∩ (A_uncov ∪ A_cov)).card ≤ 1 := (card_le_card hsub).trans (by simp)
        have hpos : 1 ≤ (e ∩ Q_cov6).card := card_pos.mpr ⟨u0, mem_inter.mpr ⟨hu0e, hu0Qc⟩⟩
        omega
      · have heq' : e ∩ (A_uncov ∪ A_cov) = e ∩ A_uncov := by
          ext z; simp only [mem_inter, mem_union, hAc_eq, mem_singleton]
          constructor
          · rintro ⟨hze, hAu | rfl⟩; exact ⟨hze, hAu⟩; exact absurd hze hu0e
          · rintro ⟨hze, hAu⟩; exact ⟨hze, Or.inl hAu⟩
        rw [heq']; exact hper_e_u e he
    have hsum_1 : (N_nonBase.biUnion fun e => e ∩ (A_uncov ∪ A_cov)).card ≤ mc + mo := by
      calc (N_nonBase.biUnion fun e => e ∩ (A_uncov ∪ A_cov)).card
          ≤ ∑ e ∈ N_nonBase, (e ∩ (A_uncov ∪ A_cov)).card := card_biUnion_le
        _ ≤ ∑ e ∈ N_nonBase, ((e ∩ Q_cov6).card + (e ∩ Q_oth6).card) := sum_le_sum hper_1
        _ = mc + mo := by rw [sum_add_distrib, ← hmc_sum, ← hmo_sum]
    have ha := (card_le_card hcov_uc).trans (card_union_le _ _)
    have hb := card_union_le (colorU c3 c ∩ N2p) (N_nonBase.biUnion fun e => e ∩ (A_uncov ∪ A_cov))
    rw [card_union_of_disjoint hdisj_AC, hAc1] at ha
    omega
  -- 5. Convex pr bounds (all 11 linear lower bounds from choose2_linear_lbs)!
  have hpr_split : pr = (∑ X ∈ B4, (X.1 ∩ N2pp).card.choose 2) + (∑ X ∈ B3, (X.1 ∩ N2pp).card.choose 2) := by
    show ∑ X ∈ colorBc c3 c, _ = _
    rw [← hun_B43, sum_union hdisj_B43]
  let pr4 := ∑ X ∈ B4, (X.1 ∩ N2pp).card.choose 2
  let pr3 := ∑ X ∈ B3, (X.1 ∩ N2pp).card.choose 2
  have hpr4_1 : k4 ≤ pr4 + c4 := by
    have hs := sum_le_sum fun X (_ : X ∈ B4) => (choose2_linear_lbs (X.1 ∩ N2pp).card).1
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hs; exact hs
  have hpr4_2 : 2 * k4 ≤ pr4 + 3 * c4 := by
    have hs := sum_le_sum fun X (_ : X ∈ B4) => (choose2_linear_lbs (X.1 ∩ N2pp).card).2.1
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hs; change 2 * k4 ≤ pr4 + c4 * 3 at hs; omega
  have hpr4_3 : 3 * k4 ≤ pr4 + 6 * c4 := by
    have hs := sum_le_sum fun X (_ : X ∈ B4) => (choose2_linear_lbs (X.1 ∩ N2pp).card).2.2
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hs; change 3 * k4 ≤ pr4 + c4 * 6 at hs; omega
  have hpr3_1 : k3 ≤ pr3 + c3c := by
    have hs := sum_le_sum fun X (_ : X ∈ B3) => (choose2_linear_lbs (X.1 ∩ N2pp).card).1
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hs; exact hs
  have hpr3_2 : 2 * k3 ≤ pr3 + 3 * c3c := by
    have hs := sum_le_sum fun X (_ : X ∈ B3) => (choose2_linear_lbs (X.1 ∩ N2pp).card).2.1
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hs; change 2 * k3 ≤ pr3 + c3c * 3 at hs; omega
  refine ⟨hU_p, hu0h_le_c3, hk4_le, hk3_u0h_le, hk_eff, hsk_u, hpack,
    by omega, by omega, by omega, by omega, hmodeB2,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
end

end Priv

section
open Finset E19H43Core
open scoped Classical

lemma extremal_close_k7_ebad (L : Finset (Finset (Fin 13)))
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
    (s1 : Fin 13)
    (hW0_le1 : ∀ v : Fin 13, v ≠ s1 → 1 ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card)
    (N0 : Fin 7 → Finset (Finset (Fin 13)))
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A, ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (hN0_rem : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hN0_ebad : ∀ e ∈ L.filter fun e => e.card = 2, s1 ∉ e →
      (∀ u ∈ e, (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1) →
      (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) →
      (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0) →
      e ∈ Finset.univ.biUnion N0) :
    False :=
  Priv.extremal_close_k7_ebad L hsize hlin hcov hb4 hMcore c3 hc3 s1 hW0_le1 N0 hN0_sub hN0_match hN0_disjB hN0_pdisj hN0_rem hN0_ebad

lemma exists_min_sum_sq_col7 (L : Finset (Finset (Fin 13)))
    (hc7 : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∃ c3 : ↑L3 → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      ∀ c3' : ↑L3 → Fin 7,
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
        ∑ c : Fin 7, ((((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1)).card ^ 2 ≤ ∑ c : Fin 7, ((((Finset.attach _).filter fun A => c3' A = c).biUnion fun A => A.1)).card ^ 2 :=
  Priv.exists_min_sum_sq_col7 L hc7

lemma color_class_basics (L : Finset (Finset (Fin 13)))
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c : Fin 7) :
    let Bc := ((Finset.attach _).filter fun A => c3 A = c)
    let B4c := Bc.filter fun A => A.1.card = 4
    let B3c := Bc.filter fun A => A.1.card = 3
    let Uc := (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1)
    (∀ A ∈ Bc, ∀ B ∈ Bc, A ≠ B → Disjoint A.1 B.1) ∧
    Bc.card = B4c.card + B3c.card ∧
    Uc.card = 4 * B4c.card + 3 * B3c.card ∧
    B4c.card ≤ 2 :=
  Priv.color_class_basics L hb4 hno3 c3 hc3 c

lemma min_sum_sq_nonempty_class (L : Finset (Finset (Fin 13)))
    (hlo : 8 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmin : ∀ c3' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 7, ((((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1)).card ^ 2 ≤ ∑ c : Fin 7, ((((Finset.attach _).filter fun A => c3' A = c).biUnion fun A => A.1)).card ^ 2)
    (c0 : Fin 7) :
    1 ≤ (((Finset.attach _).filter fun A => c3 A = c0)).card :=
  Priv.min_sum_sq_nonempty_class L hlo c3 hc3 hmin c0

lemma single_t0_linear_bound (L : Finset (Finset (Fin 13)))
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmin : ∀ c3' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 7, ((((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1)).card ^ 2 ≤ ∑ c : Fin 7, ((((Finset.attach _).filter fun A => c3' A = c).biUnion fun A => A.1)).card ^ 2)
    (c0 c : Fin 7) (hne : c ≠ c0)
    (t0 : ↑(L.filter fun b => 3 ≤ b.card)) (ht0_card : t0.1.card = 3)
    (hc0_only : ∀ X, c3 X = c0 ↔ X = t0) :
    let Bc := ((Finset.attach _).filter fun A => c3 A = c)
    let B4c := Bc.filter fun A => A.1.card = 4
    let B3c := Bc.filter fun A => A.1.card = 3
    let Uc := (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1)
    (Uc \ t0.1).card ≤ 2 * B4c.card + 2 * B3c.card + 2 :=
  Priv.single_t0_linear_bound L hb4 hno3 c3 hc3 hmin c0 c hne t0 ht0_card hc0_only

lemma two_c4_add_c3_le_four_of_u0_not_mem (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (u0 : Fin 13) (hu0_d4 : (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card = 0)
    (c : Fin 7)
    (hu0_not : u0 ∉ (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1)) :
    let Bc := ((Finset.attach _).filter fun A => c3 A = c)
    2 * (Bc.filter fun A => A.1.card = 4).card + (Bc.filter fun A => A.1.card = 3).card ≤ 4 :=
  Priv.two_c4_add_c3_le_four_of_u0_not_mem L hlin hb4 hn4 hno3 c3 hc3 u0 hu0_d4 c hu0_not

lemma dpc_pair_add_bv_le_dp_budget (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (C : Finset (Fin 7))
    (bv : (Finset (Fin 13))) (hbv_L4 : bv ∈ L.filter fun b => b.card = 4)
    (hc_ne_bv : ∀ c ∈ C, ∀ A, c3 A = c → A.1 ≠ bv) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let B4c := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4)
    let dpc_p := fun c => if (B4c c).card = 2 then 1 else 0
    let dpc_b := fun c => if ∃ A ∈ B4c c, Disjoint A.1 bv then 1 else 0
    (∑ c ∈ C, (dpc_p c + dpc_b c)) +
      3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≤ 6 :=
  Priv.dpc_pair_add_bv_le_dp_budget L hsize hlin hcov hb4 hn4 c3 hc3 C bv hbv_L4 hc_ne_bv

lemma dpc_pair_le_dp_budget (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (C : Finset (Fin 7)) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let B4c := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4)
    let dpc_p := fun c => if (B4c c).card = 2 then 1 else 0
    (∑ c ∈ C, dpc_p c) +
      3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≤ 6 :=
  Priv.dpc_pair_le_dp_budget L hsize hlin hcov hb4 hn4 c3 hc3 C

lemma exists_ebad_coloring (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (R : Finset (Fin 13))
    (hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hR_le5 : R.card ≤ 5)
    (hR5_W1 : R.card = 5 →
      6 ≤ (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card) :
    let E_bad := (L.filter fun e => e.card = 2).filter fun e =>
      e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
        (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0)
    ∃ N_base : Fin 7 → Finset (Finset (Fin 13)),
      (∀ c, N_base c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A, ∀ e ∈ N_base (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      Finset.univ.biUnion N_base = E_bad :=
  Priv.exists_ebad_coloring L hsize hlin hcov hb4 hn4 c3 hc3 R hR_W1 hR_le5 hR5_W1

lemma w1_per_4block_le_2_of_dp_le_2 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hdp : 4 ≤ 3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card) :
    ∀ a ∈ L.filter fun b => b.card = 4,
      (a.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≤ 2 :=
  Priv.w1_per_4block_le_2_of_dp_le_2 L hsize hlin hcov hb4 hn4 hdp

lemma d2_ge_d3zero_outside (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (z : Fin 13) (bz : (Finset (Fin 13))) (hbzL : bz ∈ L) (hbz4 : bz.card = 4) (hzbz : z ∈ bz)
    (hdz1 : (L.filter fun b => b.card = 4 ∧ z ∈ b).card = 1)
    (S : Finset (Fin 13))
    (hS : ∀ y ∈ S, y ∉ bz ∧ (L.filter fun b => b.card = 3 ∧ y ∈ b).card = 0) :
    S.card ≤ (L.filter fun e => e.card = 2 ∧ z ∈ e).card :=
  Priv.d2_ge_d3zero_outside L hsize hcov hb4 z bz hbzL hbz4 hzbz hdz1 S hS

lemma t0_pair_count_S (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (P : Finset (Fin 13))
    (hP_def : ∀ v ∈ P, (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1) :
    let T := L.filter fun b => b.card = 3
    let W1_P := (P.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card
    let P_pos := P.filter fun v => 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let t0 := (T.filter fun b => (b ∩ P).card = 0).card
    let t1 := (T.filter fun b => (b ∩ P).card = 1).card
    let t2 := (T.filter fun b => (b ∩ P).card = 2).card
    let t3 := (T.filter fun b => (b ∩ P).card = 3).card
    t0 + t1 + t2 + t3 = T.card ∧
    t1 + 2 * t2 + 3 * t3 = ∑ v ∈ P, (L.filter fun b => b.card = 3 ∧ v ∈ b).card ∧
    3 * t0 + t1 + 36 ≤ (13 - P.card).choose 2 + 3 * W1_P ∧
    t2 + 3 * t3 ≤ P_pos.card.choose 2 ∧
    (∀ v ∈ P, (L.filter fun b => b.card = 3 ∧ v ∈ b).card + t0 ≤ T.card) ∧
    (∀ u ∈ P, ∀ w ∈ P, u ≠ w →
      (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ w ∈ b).card + t0 ≤ T.card + 1) :=
  Priv.t0_pair_count_S L hlin hn4 P hP_def

lemma pair_count_on_subset (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (A : Finset (Fin 13)) :
    ∑ b ∈ L.filter fun b => b.card = 4, (b ∩ A).card.choose 2 +
    ∑ b ∈ L.filter fun b => b.card = 3, (b ∩ A).card.choose 2 ≤ A.card.choose 2 :=
  Priv.pair_count_on_subset L hlin A

lemma block_inter_N2_lb (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (v : Fin 13) (b : (Finset (Fin 13))) (hbL : b ∈ L) (hvnb : v ∉ b) :
    let N2v := Finset.univ.filter fun u : Fin 13 => {v, u} ∈ L.filter fun e => e.card = 2
    b.card ≤ (b ∩ N2v).card +
      (L.filter fun a => a.card = 4 ∧ v ∈ a).card +
      (L.filter fun a => a.card = 3 ∧ v ∈ a).card :=
  Priv.block_inter_N2_lb L hsize hlin hcov hb4 v b hbL hvnb

lemma choose2_loss_bound (m k h : ℕ) (hmk : m ≤ k + h) :
    m.choose 2 ≤ k.choose 2 + (m - 1) * h :=
  Priv.choose2_loss_bound m k h hmk

lemma sk4_upper_bounds (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (v : Fin 13) (bv : (Finset (Fin 13))) (hbvL : bv ∈ L) (hbv4 : bv.card = 4) (hvbv : v ∈ bv)
    (hd4v : (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (N_eb : Finset (Fin 13))
    (hNeb_W1 : ∀ z ∈ N_eb, (L.filter fun b => b.card = 4 ∧ z ∈ b).card = 1 ∧ z ∉ bv)
    (A : Finset (Fin 13))
    (hA_sub : A ⊆ (Finset.univ.filter fun u : Fin 13 => {v, u} ∈ L.filter fun e => e.card = 2) \ N_eb)
    (hA_eq_on_L4 : ∀ b ∈ (L.filter fun b => b.card = 4).erase bv,
      b ∩ ((Finset.univ.filter fun u : Fin 13 => {v, u} ∈ L.filter fun e => e.card = 2) \ N_eb) ⊆ A)
    (C : Finset (Fin 7))
    (hc_ne_bv : ∀ c ∈ C, ∀ X, c3 X = c → X.1 ≠ bv) :
    let L4 := L.filter fun b => b.card = 4
    let L3 := L.filter fun b => 3 ≤ b.card
    let B4c := fun c => (((Finset.attach _).filter fun A => c3 A = c)).filter fun X => X.1.card = 4
    let sc4 := ∑ c ∈ C, (B4c c).card
    let sk4 := ∑ c ∈ C, ∑ X ∈ B4c c, (X.1 ∩ A).card
    let sdpc_p := ∑ c ∈ C, if (B4c c).card = 2 then 1 else 0
    let W0 := (Finset.univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 0).card
    let W1 := (Finset.univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1).card
    let d3v := (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    sk4 + sdpc_p + N_eb.card + 3 * W0 + W1 ≤ 21 ∧
    sk4 + (3 - d3v) * (5 - sc4) + sdpc_p + 3 * W0 + W1 ≤ 21 :=
  Priv.sk4_upper_bounds L hsize hlin hcov hb4 hn4 c3 hc3 v bv hbvL hbv4 hvbv hd4v N_eb hNeb_W1 A hA_sub hA_eq_on_L4 C hc_ne_bv

lemma exists_min_score_valid (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N_base : Fin 7 → Finset (Finset (Fin 13)))
    (Q : Finset (Fin 13)) (v_i : Fin 13)
    (hex : ∃ N, ((∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧ (∀ c, N_base c ⊆ N c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card ≤ 6))) :
    ∃ N, ((∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧ (∀ c, N_base c ⊆ N c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card ≤ 6)) ∧
      ∀ N', ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧ (∀ c, N_base c ⊆ N' c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N').card ≤ 6)) → (100 * ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N).card + (Finset.univ.biUnion N).card) ≤ (100 * ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N').card + (Finset.univ.biUnion N').card) :=
  Priv.exists_min_score_valid L c3 N_base Q v_i hex

lemma u0_in_Q6_of_d3_le1 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N_base : Fin 7 → Finset (Finset (Fin 13)))
    (Q : Finset (Fin 13)) (v_i u0 : Fin 13)
    (hu0Q : u0 ∈ Q) (hQ_le3 : Q.card ≤ 3) (hvi_notQ : v_i ∉ Q)
    (hd4_u0 : (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card = 0)
    (hd3_u0 : (L.filter fun b => b.card = 3 ∧ u0 ∈ b).card ≤ 1)
    (hNbase_no_u0 : ∀ c, ∀ e ∈ N_base c, u0 ∉ e)
    (N : Fin 7 → Finset (Finset (Fin 13)))
    (hV : ((∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧ (∀ c, N_base c ⊆ N c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card ≤ 6)))
    (hmin : ∀ N', ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧ (∀ c, N_base c ⊆ N' c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N').card ≤ 6)) → (100 * ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N).card + (Finset.univ.biUnion N).card) ≤ (100 * ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N').card + (Finset.univ.biUnion N').card)) :
    ((L.filter fun e => e.card = 2 ∧ u0 ∈ e) \ Finset.univ.biUnion N).card = 6 :=
  Priv.u0_in_Q6_of_d3_le1 L hsize hlin hcov hb4 c3 N_base Q v_i u0 hu0Q hQ_le3 hvi_notQ hd4_u0 hd3_u0 hNbase_no_u0 N hV hmin

lemma reach_closure_props (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N_base : Fin 7 → Finset (Finset (Fin 13)))
    (hNb_sub : ∀ c, N_base c ⊆ L.filter fun e => e.card = 2)
    (hNb_match : ∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNb_disjB : ∀ A, ∀ e ∈ N_base (c3 A), Disjoint A.1 e)
    (hNb_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂))
    (Q : Finset (Fin 13)) (v_i : Fin 13)
    (N : Fin 7 → Finset (Finset (Fin 13)))
    (hV : ((∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧ (∀ c, N_base c ⊆ N c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card ≤ 6)))
    (hmin : ∀ N', ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧ (∀ c, N_base c ⊆ N' c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N').card ≤ 6)) → (100 * ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N).card + (Finset.univ.biUnion N).card) ≤ (100 * ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N').card + (Finset.univ.biUnion N').card))
    (hrem_ge7 : 7 ≤ ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N).card) :
    let av : Finset (Fin 7) := Finset.univ.filter fun c => v_i ∉ (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1) ∧ ∀ e ∈ N_base c, v_i ∉ e
    let C0 : Finset (Fin 7) := av.filter fun c => ∀ e ∈ N c, v_i ∉ e
    let step : Finset (Fin 7) → Finset (Fin 7) := fun S =>
      S ∪ av.filter fun c' => ∃ z : Fin 13, ({v_i, z} : (Finset (Fin 13))) ∈ N c' ∧
        ∃ c ∈ S, z ∉ (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1) ∧ ∀ f ∈ N c, z ∉ f
    let C_reach : Finset (Fin 7) := (step^[7]) C0
    let A_uncov : Finset (Fin 13) := Finset.univ.filter fun w =>
      ({v_i, w} : (Finset (Fin 13))) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
    let A_cov : Finset (Fin 13) := Finset.univ.filter fun w =>
      ∃ c' ∈ av \ C_reach, ({v_i, w} : (Finset (Fin 13))) ∈ N c'
    let Q_6 : Finset (Fin 13) := Q.filter fun x => ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card = 6
    let N_noVi : Fin 7 → Finset (Finset (Fin 13)) := fun c => (N c).filter fun e => v_i ∉ e
    let N_nonBase : Fin 7 → Finset (Finset (Fin 13)) := fun c => N_noVi c \ N_base c
    av.card + (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card +
      (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card +
      ((Finset.univ.biUnion N_base).filter fun e => v_i ∈ e).card = 7 ∧
    C0 ⊆ C_reach ∧ C_reach ⊆ av ∧ 1 ≤ C_reach.card ∧
    A_uncov.card = ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N).card ∧
    A_cov.card = (av \ C_reach).card ∧
    Disjoint A_uncov A_cov ∧
    (∀ w ∈ A_uncov ∪ A_cov, ({v_i, w} : (Finset (Fin 13))) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N_base) ∧
    (∀ c ∈ C_reach, ∃ N', ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧ (∀ c, N_base c ⊆ N' c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N').card ≤ 6)) ∧ Finset.univ.biUnion N' = Finset.univ.biUnion N ∧
      (∀ f ∈ N' c, v_i ∉ f) ∧ (∀ c', (N' c').filter (fun f => v_i ∉ f) = N_noVi c')) ∧
    (∀ c ∈ C_reach, ∀ y ∈ A_uncov, y ∈ (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1) ∨ ∃ e ∈ N_noVi c, y ∈ e) ∧
    (∀ c ∈ C_reach, ∀ z ∈ A_cov, z ∈ (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1) ∨ ∃ e ∈ N_noVi c, z ∈ e) ∧
    (∀ c ∈ C_reach, ∀ e ∈ N_nonBase c, ∀ y ∈ e, y ∈ A_uncov → ∃ w ∈ e, w ≠ y ∧ w ∈ Q_6) :=
  Priv.reach_closure_props L hsize hlin hcov hb4 c3 hc3 N_base hNb_sub hNb_match hNb_disjB hNb_pdisj Q v_i N hV hmin hrem_ge7

lemma lemma_B_c0_swap_u0 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (N_base : Fin 7 → Finset (Finset (Fin 13)))
    (R : Finset (Fin 13))
    (hNb_eq : Finset.univ.biUnion N_base =
      (L.filter fun e => e.card = 2).filter fun e =>
        e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
          (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0))
    (Q : Finset (Fin 13)) (v_i u0 : Fin 13)
    (hv_R : v_i ∈ R) (hu0_notR : u0 ∉ R)
    (hu0Q : u0 ∈ Q) (hQ_sub : ∀ x ∈ Q, x = u0 ∨ (x ∈ R ∧ (L.filter fun b => b.card = 3 ∧ x ∈ b).card ≤ 1))
    (hd4_u0 : (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card = 0)
    (hd3_u0 : (L.filter fun b => b.card = 3 ∧ u0 ∈ b).card ≤ 1)
    (bv : (Finset (Fin 13))) (hbvL : bv ∈ L) (hbv4 : bv.card = 4) (hvbv : v_i ∈ bv)
    (hd4_vi : (L.filter fun b => b.card = 4 ∧ v_i ∈ b).card = 1)
    (hd3_vi : (L.filter fun b => b.card = 3 ∧ v_i ∈ b).card = 0)
    (N : Fin 7 → Finset (Finset (Fin 13)))
    (hV : ((∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧ (∀ c, N_base c ⊆ N c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card ≤ 6)))
    (hmin : ∀ N', ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧ (∀ c, N_base c ⊆ N' c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N').card ≤ 6)) → (100 * ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N).card + (Finset.univ.biUnion N).card) ≤ (100 * ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N').card + (Finset.univ.biUnion N').card))
    (hu0_rem6 : ((L.filter fun e => e.card = 2 ∧ u0 ∈ e) \ Finset.univ.biUnion N).card = 6)
    (C_reach : Finset (Fin 7))
    (hCr_av : ∀ c ∈ C_reach, v_i ∉ (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1) ∧ ∀ e ∈ N_base c, v_i ∉ e)
    (hreach : ∀ c ∈ C_reach, ∃ N', ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧ (∀ c, N_base c ⊆ N' c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N').card ≤ 6)) ∧ Finset.univ.biUnion N' = Finset.univ.biUnion N ∧
      (∀ f ∈ N' c, v_i ∉ f) ∧ (∀ c', (N' c').filter (fun f => v_i ∉ f) = (N c').filter (fun f => v_i ∉ f))) :
    let c0 : Fin 7 := c3 ⟨bv, mem_filter.mpr ⟨hbvL, by omega⟩⟩
    let Q_6 : Finset (Fin 13) := Q.filter fun x => ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card = 6
    let A_uncov : Finset (Fin 13) := Finset.univ.filter fun w =>
      ({v_i, w} : (Finset (Fin 13))) ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N
    let E_bad := Finset.univ.biUnion N_base
    let debv := (E_bad.filter fun e => v_i ∈ e).card
    (∃ e ∈ N c0, u0 ∈ e) ∨
    (u0 ∈ (((Finset.attach _).filter fun A => c3 A = c0).biUnion fun A => A.1) ∧ (L.filter fun b => b.card = 3 ∧ u0 ∈ b).card = 1) ∨
    (∀ c ∈ C_reach, ∀ e ∈ ((N c).filter fun f => v_i ∉ f) \ N_base c, u0 ∈ e → Disjoint (e.erase u0) A_uncov) ∨
    (2 ≤ (((Finset.attach _).filter fun A => c3 A = c0)).card) ∨
    (3 + debv ≤ Q_6.card + E_bad.card ∧ 3 ≤ Q_6.card + (R.card - 1) / 2 ∧
     2 ≤ E_bad.card ∧ 2 ≤ debv + (R.card - 1) / 2) :=
  Priv.lemma_B_c0_swap_u0 L hsize hlin hcov hb4 c3 N_base R hNb_eq Q v_i u0 hv_R hu0_notR hu0Q hQ_sub hd4_u0 hd3_u0 bv hbvL hbv4 hvbv hd4_vi hd3_vi N hV hmin hu0_rem6 C_reach hCr_av hreach

lemma ebad_counting_bounds (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (R : Finset (Fin 13))
    (hR_W1 : ∀ v ∈ R, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hR_le5 : R.card ≤ 5)
    (hR5_dp0 : R.card = 5 →
      3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = 6)
    (hR_dp : 3 ≤ R.card →
      4 ≤ 3 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card) :
    let W0 := (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card
    let W1 := (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card
    let sh_v := if 3 * W0 + W1 = 6 ∨ R.card ≤ 1 then 0 else 1
    let m_sh := if 3 * W0 + W1 = 6 ∨ R.card ≤ 1 then 0 else if R.card ≤ 3 then 1 else 2
    let R0 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0
    let R1 := R.filter fun v => (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1
    let E_bad := (L.filter fun e => e.card = 2).filter fun e =>
      e ⊆ R ∧ (∀ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card ≤ 1) ∧
        (∃ u ∈ e, (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0)
    let deg_eb := fun v : Fin 13 => (E_bad.filter fun e => v ∈ e).card
    let sum_deb_r0 := ∑ v ∈ R0, deg_eb v
    R0.card.choose 2 + R0.card * R1.card ≤ E_bad.card + m_sh ∧
    E_bad.card ≤ R0.card.choose 2 + R0.card * R1.card ∧
    2 * R0.card.choose 2 + R0.card * R1.card ≤ sum_deb_r0 + 2 * m_sh ∧
    2 * E_bad.card ≤ sum_deb_r0 + R0.card * R1.card ∧
    E_bad.card + R0.card.choose 2 ≤ sum_deb_r0 + m_sh ∧
    E_bad.card ≤ sum_deb_r0 ∧
    sum_deb_r0 ≤ 2 * E_bad.card ∧
    (∀ S1 ⊆ R1, (∀ y ∈ S1, deg_eb y = 0) →
      E_bad.card + R0.card * S1.card ≤ R0.card.choose 2 + R0.card * R1.card) ∧
    (∀ v ∈ R0, deg_eb v + 1 ≤ R0.card + R1.card ∧ R0.card + R1.card ≤ deg_eb v + 1 + sh_v ∧
      let eb_d3 := ((E_bad.filter fun e => v ∈ e).filter fun e => ∃ y ∈ e, (L.filter fun b => b.card = 3 ∧ y ∈ b).card = 1).card
      eb_d3 ≤ deg_eb v ∧ eb_d3 ≤ R1.card ∧ deg_eb v + 1 ≤ eb_d3 + R0.card) ∧
    (∀ v ∈ R1, deg_eb v = 0 → R0.card ≤ sh_v) ∧
    (R0.card + R1.card ≤ 4 → ∀ v ∈ R0, deg_eb v ≤ 3) ∧
    (R0.card + R1.card = 5 → 1 ≤ R0.card → (∀ v ∈ R0, deg_eb v = 4) ∧ (∀ v ∈ R1, 1 ≤ deg_eb v)) :=
  Priv.ebad_counting_bounds L hsize hlin hcov hb4 hn4 R hR_W1 hR_le5 hR5_dp0 hR_dp

lemma per_color_bounds (L : Finset (Finset (Fin 13)))
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N_base : Fin 7 → Finset (Finset (Fin 13)))
    (R : Finset (Fin 13))
    (hNb_subR : ∀ c, ∀ e ∈ N_base c, e ⊆ R)
    (Q : Finset (Fin 13)) (v_i : Fin 13)
    (N : Fin 7 → Finset (Finset (Fin 13)))
    (hV : ((∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧ (∀ c, N_base c ⊆ N c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card ≤ 6)))
    (hmin : ∀ N', ((∀ c, N' c ⊆ L.filter fun e => e.card = 2) ∧ (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ (∀ A, ∀ e ∈ N' (c3 A), Disjoint A.1 e) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧ (∀ c, N_base c ⊆ N' c) ∧ (∀ x ∈ Q, ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N').card ≤ 6)) → (100 * ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N).card + (Finset.univ.biUnion N).card) ≤ (100 * ((L.filter fun e => e.card = 2 ∧ v_i ∈ e) \ Finset.univ.biUnion N').card + (Finset.univ.biUnion N').card))
    (A_uncov A_cov : Finset (Fin 13))
    (hdisj_AC : Disjoint A_uncov A_cov)
    (N2p : Finset (Fin 13))
    (hN2p_no_vi : v_i ∉ N2p)
    (hAC_sub : A_uncov ∪ A_cov ⊆ N2p)
    (hN2p_no_eb : ∀ w ∈ N2p, ({v_i, w} : (Finset (Fin 13))) ∉ Finset.univ.biUnion N_base)
    (drop_u0 : Bool) (u0 : Fin 13)
    (hdrop_props : drop_u0 = true → u0 ∈ N2p ∧ (L.filter fun b => b.card = 4 ∧ u0 ∈ b).card = 0)
    (c : Fin 7)
    (hviU : v_i ∉ (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1))
    (hviNb : ∀ e ∈ N_base c, v_i ∉ e)
    (hblock_u : ∀ y ∈ A_uncov, y ∈ (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1) ∨ ∃ e ∈ (N c).filter (fun f => v_i ∉ f), y ∈ e)
    (hblock_c : ∀ z ∈ A_cov, z ∈ (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1) ∨ ∃ e ∈ (N c).filter (fun f => v_i ∉ f), z ∈ e)
    (hswap : ∀ e ∈ ((N c).filter fun f => v_i ∉ f) \ N_base c, ∀ y ∈ e, y ∈ A_uncov →
      ∃ w ∈ e, w ≠ y ∧ w ∈ Q.filter fun x => ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card = 6) :
    let Q_6 := Q.filter fun x => ((L.filter fun e => e.card = 2 ∧ x ∈ e) \ Finset.univ.biUnion N).card = 6
    let Q_cov6 := Q_6 ∩ A_cov
    let Q_oth6 := Q_6 \ A_cov
    let N_noVi := (N c).filter fun f => v_i ∉ f
    let N_nonBase := N_noVi \ N_base c
    let N2pp := if drop_u0 then N2p.erase u0 else N2p
    let R_unadj := (R.erase v_i).filter fun w => ({v_i, w} : (Finset (Fin 13))) ∉ Finset.univ.biUnion N_base
    let B4 := (((Finset.attach _).filter fun A => c3 A = c)).filter fun X => X.1.card = 4
    let B3 := (((Finset.attach _).filter fun A => c3 A = c)).filter fun X => X.1.card = 3
    let c4 := B4.card
    let c3c := B3.card
    let k4 := ∑ X ∈ B4, (X.1 ∩ N2pp).card
    let k3 := ∑ X ∈ B3, (X.1 ∩ N2pp).card
    let pr := ∑ X ∈ ((Finset.attach _).filter fun A => c3 A = c), (X.1 ∩ N2pp).card.choose 2
    let eb := (N c ∩ N_base c).card
    let mc := (Q_cov6.filter fun x => ∃ e ∈ N_nonBase, x ∈ e).card
    let mo := (Q_oth6.filter fun x => ∃ e ∈ N_nonBase, x ∈ e).card
    let u0h := if drop_u0 = true ∧ u0 ∈ (((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1) then 1 else 0
    ((((Finset.attach _).filter fun A => c3 A = c).biUnion fun A => A.1) ∩ N2p).card = k4 + k3 + u0h ∧
    u0h ≤ c3c ∧
    k4 ≤ 4 * c4 ∧ k3 + u0h ≤ 3 * c3c ∧ k4 + k3 ≤ N2pp.card ∧
    4 * c4 + 3 * c3c ≤ k4 + k3 + u0h + (12 - N2p.card) ∧
    4 * c4 + 3 * c3c + 2 * eb + mc + mo ≤ 12 ∧
    A_uncov.card ≤ k4 + k3 + u0h + mc + mo + 2 * eb ∧
    A_uncov.card ≤ k4 + k3 + u0h + mc + mo + R_unadj.card ∧
    A_uncov.card + A_cov.card ≤ k4 + k3 + u0h + 2 * mc + mo + 2 * eb ∧
    A_uncov.card + A_cov.card ≤ k4 + k3 + u0h + 2 * mc + mo + R_unadj.card ∧
    (drop_u0 = true → u0 ∈ Q_cov6 → (∀ e ∈ N_nonBase, u0 ∈ e → Disjoint (e.erase u0) A_uncov) →
      (∀ e ∈ N_base c, u0 ∉ e) →
      A_uncov.card + 1 ≤ k4 + k3 + mc + u0h + mo + 2 * eb ∧
      (A_cov.card = 1 → A_uncov.card + 1 ≤ k4 + k3 + u0h + mc + mo + 2 * eb)) ∧
    (k4 + k3 ≤ pr + c4 + c3c ∧ 2 * k4 + k3 ≤ pr + 3 * c4 + c3c ∧
     2 * k4 + 2 * k3 ≤ pr + 3 * c4 + 3 * c3c ∧ 3 * k4 + 2 * k3 ≤ pr + 6 * c4 + 3 * c3c ∧
     k4 ≤ pr + c4 ∧ 2 * k4 ≤ pr + 3 * c4 ∧ 3 * k4 ≤ pr + 6 * c4 ∧
     k3 ≤ pr + c3c ∧ 2 * k3 ≤ pr + 3 * c3c ∧
     k4 + 2 * k3 ≤ pr + c4 + 3 * c3c ∧ 3 * k4 + k3 ≤ pr + 6 * c4 + c3c) :=
  Priv.per_color_bounds L hb4 c3 hc3 N_base R hNb_subR Q v_i N hV hmin A_uncov A_cov hdisj_AC N2p hN2p_no_vi hAC_sub hN2p_no_eb drop_u0 u0 hdrop_props c hviU hviNb hblock_u hblock_c hswap

end

end E19W01K7

section

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-- H1: parent `H1` with `|W_0| = 0`. -/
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
  8 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 44 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 6 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0 →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: parent `H1` with `|W_0| = 1`. -/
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
  8 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 44 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 6 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1 →
  (∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hlo hhi hLlo hLhi hW12 hb4 hn4 hno3 hWne2 hc7
  have hm := E19H43Core.magic_w0_w1_bound L hsize hlin hcov hb4
  rw [hn4] at hm
  have hW_le : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≤ 2 := by
    have h6 : ∀ a b c d : ℕ, 6 * a + 2 * b + 2 * c + 16 * 6 = 78 + d → d ≤ 6 * (6 - 1) → a ≤ 2 := by omega
    convert h6 _ _ _ _ hm.1 hm.2
  have hW_eq : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0 ∨
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1 := by omega
  rcases hW_eq with hW0 | hW1
  · exact h1 L hsize hlin hcov hMcore hlo hhi hLlo hLhi hW12 hb4 hn4 hno3 hW0 hc7
  · exact h2 L hsize hlin hcov hMcore hlo hhi hLlo hLhi hW12 hb4 hn4 hno3 hW1 hc7

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1

end
