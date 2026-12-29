import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.List.Sublists


/-! Checked saturated Case 5 schedules and exact layout exclusions. -/
section
/- Engine lemmas for `BASE.R1.H2.R1.H3.R1.H3.R1.H3` (`|L_3| = 11`, sizes `[6,6,6,6,3,3]`). -/

open Finset
open scoped Classical
open E19H3Bal6Engine

namespace E19H3Proof

/-- Close `hMcore` directly at `k = 5` from a proper 5-coloring `c3` and matchings `N0` leaving
at most `8` residual pairs on `insert s_out b₁` and at most `7` outside `insert s_out b₁`. -/
theorem close_of_k5_star_precover (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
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
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 : Fin 5 → Finset (Finset (Fin 13)))
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (s_out : Fin 13)
    (hP8 : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 8)
    (hP7 : ∀ v : Fin 13, v ∉ insert s_out b₁ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 7) :
    False := by
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  refine hno ⟨5, c3, N0, hc3, hN0_match, hN0_disjB, ?_, ?_⟩
  · intro v
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0 ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0 :=
      sdiff_subset_sdiff (filter_subset_filter _ hML) subset_rfl
    have := (card_le_card hsub).trans (hP8 v); omega
  · intro B hBT hBne
    have hBsub : B ⊆ insert s_out b₁ := fun v hv => by
      by_contra hnot
      have hvT := (mem_filter.mp (hBT hv)).2
      have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0 ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0 :=
        sdiff_subset_sdiff (filter_subset_filter _ hML) subset_rfl
      have := (card_le_card hsub).trans (hP7 v hnot); omega
    let E := (M.filter fun e => e.card = 2) \ univ.biUnion N0
    have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2
    have hstar : ∀ e ∈ E, e ⊆ insert s_out b₁ → s_out ∈ e := by
      intro e heE hesub
      by_contra hnot
      have heb1 : e ⊆ b₁ := fun x hx => by
        rcases mem_insert.mp (hesub hx) with rfl | hxb
        · exact absurd hx hnot
        · exact hxb
      have heL : e ∈ L := hML (mem_filter.mp (mem_sdiff.mp heE).1).1
      have he2 : e.card = 2 := hE2 e heE
      have hne : e ≠ b₁ := fun h => by rw [h] at he2; omega
      have hle := hlin e heL b₁ hb₁L hne
      rw [inter_eq_left.mpr heb1, he2] at hle; omega
    exact star_acyclic E hE2 (insert s_out b₁) s_out hstar B hBsub hBne

set_option maxHeartbeats 800000 in
/-- Close `hMcore` at `k = 7` when color `6` holds `b₁` and an isolated triple `t_iso`,
`N0 6 = ∅`, every vertex has `rem ≤ 6`, and every vertex in `(b₁ ∪ t_iso) \ {s}` has `rem ≤ 5`. -/
theorem close_of_k7_iso_precover (L : Finset (Finset (Fin 13)))
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ t_iso : Finset (Fin 13)) (_hb₁L : b₁ ∈ L) (_hb₁4 : b₁.card = 4)
    (_hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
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
    (hc6 : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = 6 → A.1 = b₁ ∨ A.1 = t_iso)
    (N0 : Fin 7 → Finset (Finset (Fin 13)))
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (hN0_6 : N0 6 = ∅)
    (s : Fin 13)
    (hP6 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hP5 : ∀ v : Fin 13, v ≠ s → v ∈ b₁ ∪ t_iso →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let rem (F : Fin 7 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
  let Valid (F : Fin 7 → Finset (Finset (Fin 13))) : Prop :=
    (∀ c, F c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
    (∀ v : Fin 13, rem F v ≤ rem N0 v) ∧
    (∀ v : Fin 13, v ∉ b₁ ∪ t_iso → (∃ e ∈ F 6, v ∈ e) → rem F v ≤ 5)
  have hL2_le78 : L2.card ≤ 78 := by
    have hsub : L2 ⊆ (univ : Finset (Fin 13)).powersetCard 2 := fun e he =>
      mem_powersetCard.mpr ⟨subset_univ e, (mem_filter.mp he).2⟩
    exact (card_le_card hsub).trans (by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ => le_rfl,
    fun v _ ⟨e, he, _⟩ => by rw [hN0_6] at he; exact absurd he (notMem_empty e)⟩
  let Q (m : ℕ) : Prop := ∃ F, Valid F ∧ 78 - (Finset.univ.biUnion F).card = m
  have hQex : ∃ m, Q m := ⟨78 - (Finset.univ.biUnion N0).card, N0, hV0, rfl⟩
  obtain ⟨N, hVN, hNkey⟩ := Nat.find_spec hQex
  have hNmax : ∀ F, Valid F → (Finset.univ.biUnion F).card ≤ (Finset.univ.biUnion N).card := by
    intro F hVF
    have hF78 : (Finset.univ.biUnion F).card ≤ 78 :=
      (card_le_card (biUnion_subset.mpr fun c _ => hVF.1 c)).trans hL2_le78
    have hN78 : (Finset.univ.biUnion N).card ≤ 78 :=
      (card_le_card (biUnion_subset.mpr fun c _ => hVN.1 c)).trans hL2_le78
    have hle : 78 - (Finset.univ.biUnion N).card ≤ 78 - (Finset.univ.biUnion F).card := by
      rw [hNkey]; exact Nat.find_min' hQex ⟨F, hVF, rfl⟩
    omega
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P, hN_6⟩ := hVN
  have hrem_le6 : ∀ v : Fin 13, rem N v ≤ 6 := fun v => (hN_P v).trans (hP6 v)
  have hfree : ∀ x : Fin 13, rem N x = 6 → x ≠ s → x ∉ b₁ ∪ t_iso ∧ ∀ e' ∈ N 6, x ∉ e' := by
    intro x hx6 hxs
    have hxb : x ∉ b₁ ∪ t_iso := fun hx => by
      have := (hN_P x).trans (hP5 x hxs hx); change rem N x ≤ 5 at this; omega
    exact ⟨hxb, fun e' he' hxe' => by have := hN_6 x hxb ⟨e', he', hxe'⟩; omega⟩
  have hstar_L : ∀ e ∈ L2 \ Finset.univ.biUnion N,
      e ⊆ Finset.univ.filter (fun v : Fin 13 => rem N v = 6) → s ∈ e := by
    intro e he hesub
    by_contra hsnot
    obtain ⟨heL2, henotN⟩ := mem_sdiff.mp he
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp (mem_filter.mp heL2).2
    have hu6 : rem N u = 6 := (mem_filter.mp (hesub (mem_insert_self u {w}))).2
    have hw6 : rem N w = 6 := (mem_filter.mp (hesub (mem_insert_of_mem (mem_singleton_self w)))).2
    have hus : u ≠ s := fun h => hsnot (h ▸ mem_insert_self u {w})
    have hws : w ≠ s := fun h => hsnot (h ▸ mem_insert_of_mem (mem_singleton_self w))
    obtain ⟨hub, huE⟩ := hfree u hu6 hus
    obtain ⟨hwb, hwE⟩ := hfree w hw6 hws
    let N' : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
      if c = 6 then insert ({u, w} : Finset (Fin 13)) (N 6) else N c
    have hbi' : Finset.univ.biUnion N' = insert ({u, w} : Finset (Fin 13)) (Finset.univ.biUnion N) := by
      ext e'; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
      constructor
      · rintro ⟨c, hc⟩; split_ifs at hc with h
        · rcases mem_insert.mp hc with rfl | hc'
          · exact Or.inl rfl
          · exact Or.inr ⟨6, hc'⟩
        · exact Or.inr ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨6, by simp⟩
        · by_cases h : c = 6
          · subst h; exact ⟨6, by simp [hc]⟩
          · exact ⟨c, by simp [h, hc]⟩
    have hremN' : ∀ v : Fin 13, rem N' v ≤ rem N v := fun v => by
      have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N' ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
        rw [hbi']; exact sdiff_subset_sdiff Subset.rfl (subset_insert _ _)
      exact card_le_card hsub
    have hrem5 : ∀ v : Fin 13, v ∈ ({u, w} : Finset (Fin 13)) → rem N v = 6 → rem N' v ≤ 5 := by
      intro v hv hv6
      have hmem : ({u, w} : Finset (Fin 13)) ∈
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hv⟩, henotN⟩
      have heq : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N' =
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).erase {u, w} := by
        rw [hbi', sdiff_insert]
      change ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤ 5
      rw [heq, card_erase_of_mem hmem]; change rem N v - 1 ≤ 5; omega
    have hVN' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs with h
        · exact insert_subset heL2 (hN_sub 6)
        · exact hN_sub c
      · intro c e₁ h1 e₂ h2 hne; dsimp only [N'] at h1 h2; split_ifs at h1 h2 with h
        · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact disjoint_left.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₂ h2' hxe; exact hwE e₂ h2' hxe
          · exact disjoint_right.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₁ h1' hxe; exact hwE e₁ h1' hxe
          · exact hN_match 6 e₁ h1' e₂ h2' hne
        · exact hN_match c e₁ h1 e₂ h2 hne
      · intro A e' he'; dsimp only [N'] at he'; split_ifs at he' with h
        · rcases mem_insert.mp he' with rfl | he''
          · refine disjoint_right.mpr fun x hx hxA => ?_
            have hxU : x ∈ b₁ ∪ t_iso := by
              rcases hc6 A h with hA | hA
              · exact mem_union_left _ (hA ▸ hxA)
              · exact mem_union_right _ (hA ▸ hxA)
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl; exact hub hxU; exact hwb hxU
          · exact hN_disjB A e' (h ▸ he'')
        · exact hN_disjB A e' he'
      · intro c₁ c₂ hne; dsimp only [N']; split_ifs with h1 h2 h3
        · exact absurd (h1.trans h2.symm) hne
        · subst h1
          exact disjoint_insert_left.mpr
            ⟨fun h => henotN (mem_biUnion.mpr ⟨c₂, mem_univ _, h⟩), hN_pdisj 6 c₂ hne⟩
        · subst h3
          exact disjoint_insert_right.mpr
            ⟨fun h => henotN (mem_biUnion.mpr ⟨c₁, mem_univ _, h⟩), hN_pdisj c₁ 6 hne⟩
        · exact hN_pdisj c₁ c₂ hne
      · intro v; exact (hremN' v).trans (hN_P v)
      · rintro v hvb ⟨e', he', hve'⟩
        have he'' : e' ∈ insert ({u, w} : Finset (Fin 13)) (N 6) := by simpa [N'] using he'
        rcases mem_insert.mp he'' with rfl | he6
        · have hv6 : rem N v = 6 := by
            simp only [mem_insert, mem_singleton] at hve'
            rcases hve' with rfl | rfl; exact hu6; exact hw6
          exact hrem5 v hve' hv6
        · exact (hremN' v).trans (hN_6 v hvb ⟨e', he6, hve'⟩)
    have hle := hNmax N' hVN'
    rw [hbi', card_insert_of_notMem henotN] at hle; omega
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ rem N v := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨7, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem_le6 v; omega
  · let TM := Finset.univ.filter fun v : Fin 13 =>
      7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
    have hTM_sub : TM ⊆ Finset.univ.filter fun v : Fin 13 => rem N v = 6 := fun v hv => by
      have h13 := (mem_filter.mp hv).2; have := hM_le v; have := hrem_le6 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    exact star_acyclic _ (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) TM s fun e he heTM =>
      hstar_L e (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl he) (heTM.trans hTM_sub)

/-- Ordinary Hall's Marriage Theorem for assigning each vertex `v ∈ G` to one free color `f v ∈ free v ⊆ Fin m`
respecting capacities `cap : Fin m → ℕ`. -/
lemma hall1_matching {m : ℕ} (hm : 0 < m) (G : Finset (Fin 13)) (free : Fin 13 → Finset (Fin m)) (cap : Fin m → ℕ)
    (hhall : ∀ C : Finset (Fin m), (G.filter fun v => free v ⊆ C).card ≤ ∑ c ∈ C, cap c) :
    ∃ f : Fin 13 → Fin m, (∀ v ∈ G, f v ∈ free v) ∧ ∀ c : Fin m, (G.filter fun v => f v = c).card ≤ cap c := by
  let t : ↑G → Finset (Σ c : Fin m, Fin (cap c)) := fun v => (free v.1).sigma fun c => univ
  have hall_t : ∀ U : Finset ↑G, U.card ≤ (U.biUnion t).card := by
    intro U
    let C : Finset (Fin m) := U.biUnion fun v => free v.1
    have hbi_eq : U.biUnion t = C.sigma fun c => univ := by
      ext ⟨c, k⟩
      simp only [mem_biUnion, mem_sigma, mem_univ, and_true, t, C]
    rw [hbi_eq, card_sigma]
    simp_rw [card_univ, Fintype.card_fin]
    have hsub : U.image Subtype.val ⊆ G.filter fun v => free v ⊆ C := by
      intro v hv
      obtain ⟨u, huU, rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨u.2, fun c hc => mem_biUnion.mpr ⟨u, huU, hc⟩⟩
    calc U.card = (U.image Subtype.val).card := (card_image_of_injective U Subtype.val_injective).symm
      _ ≤ (G.filter fun v => free v ⊆ C).card := card_le_card hsub
      _ ≤ ∑ c ∈ C, cap c := hhall C
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall_t
  let f : Fin 13 → Fin m := fun v => if hv : v ∈ G then (g ⟨v, hv⟩).1 else ⟨0, hm⟩
  refine ⟨f, fun v hv => ?_, fun c => ?_⟩
  · simp only [f, dif_pos hv]
    exact (mem_sigma.mp (hgmem ⟨v, hv⟩)).1
  · let F := G.filter fun v => f v = c
    by_cases hcap0 : cap c = 0
    · have hemp : F = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro u huF
        have huG : u ∈ G := (mem_filter.mp huF).1
        have huc : (g ⟨u, huG⟩).1 = c := by
          have := (mem_filter.mp huF).2; simp only [f, dif_pos huG] at this; exact this
        have hlt := (g ⟨u, huG⟩).2.2
        have h0 : cap (g ⟨u, huG⟩).1 = 0 := huc ▸ hcap0
        omega
      change F.card ≤ cap c; rw [hemp, card_empty]; exact Nat.zero_le _
    · have hcap_pos : 0 < cap c := Nat.pos_of_ne_zero hcap0
      let idx : Fin 13 → Fin (cap c) := fun v =>
        if h : v ∈ F then
          have hvG : v ∈ G := (mem_filter.mp h).1
          have hfc : (g ⟨v, hvG⟩).1 = c := by
            have := (mem_filter.mp h).2; simp only [f, dif_pos hvG] at this; exact this
          hfc ▸ (g ⟨v, hvG⟩).2
        else ⟨0, hcap_pos⟩
      have hinj : Set.InjOn idx F := by
        intro a ha b hb hab
        have haF : a ∈ F := mem_coe.mp ha
        have hbF : b ∈ F := mem_coe.mp hb
        have haG : a ∈ G := (mem_filter.mp haF).1
        have hbG : b ∈ G := (mem_filter.mp hbF).1
        have hac : (g ⟨a, haG⟩).1 = c := by have := (mem_filter.mp haF).2; simp only [f, dif_pos haG] at this; exact this
        have hbc : (g ⟨b, hbG⟩).1 = c := by have := (mem_filter.mp hbF).2; simp only [f, dif_pos hbG] at this; exact this
        have hval : (idx a).val = (idx b).val := congrArg Fin.val hab
        dsimp only [idx] at hval; rw [dif_pos haF, dif_pos hbF] at hval
        have hcast_val : ∀ {c1 c2 : Fin m} (h : c1 = c2) (x : Fin (cap c1)), (h ▸ x).val = x.val := by
          intro c1 c2 h x; subst h; rfl
        rw [hcast_val, hcast_val] at hval
        have hgeq : g ⟨a, haG⟩ = g ⟨b, hbG⟩ := by
          cases hga : g ⟨a, haG⟩ with
          | mk ca ka =>
            cases hgb : g ⟨b, hbG⟩ with
            | mk cb kb =>
              simp only [hga] at hac
              simp only [hgb] at hbc
              rw [hga, hgb] at hval
              subst hac; subst hbc
              exact congrArg (Sigma.mk cb) (Fin.ext hval)
        exact congrArg Subtype.val (hginj hgeq)
      have hle := card_le_card_of_injOn idx (fun _ _ => mem_univ _) hinj
      rwa [card_univ, Fintype.card_fin] at hle

/-- Universal `Fin 4` Hall sufficiency theorem: given sorted blocked counts `s 0 ≤ s 1 ≤ s 2 ≤ s 3`
for `G` (each vertex blocked in `≤ 2` colors of `Fin 4`) and explicit upper bounds `su : Fin 4 → ℕ`
with `s x ≤ su x` and `∀ x < y, min 4 (su x) ≤ cap_sum - cap x - cap y`, ordinary Hall holds! -/
lemma hall1_4_of_bounds (G : Finset (Fin 13)) (free : Fin 13 → Finset (Fin 4)) (cap : Fin 4 → ℕ)
    (hfree2 : ∀ v ∈ G, 2 ≤ (free v).card)
    (hpair4 : ∀ x y : Fin 4, x ≠ y → (G.filter fun v => x ∉ free v ∧ y ∉ free v).card ≤ 4)
    (su : Fin 4 → ℕ)
    (hsu : ∀ x : Fin 4, (G.filter fun v => x ∉ free v).card ≤ su x)
    (htot : G.card ≤ cap 0 + cap 1 + cap 2 + cap 3)
    (h3 : ∀ x : Fin 4, su x ≤ (cap 0 + cap 1 + cap 2 + cap 3) - cap x)
    (h2 : ∀ x y : Fin 4, x.1 < y.1 → min 4 (su x) ≤ (cap 0 + cap 1 + cap 2 + cap 3) - cap x - cap y) :
    ∀ C : Finset (Fin 4), (G.filter fun v => free v ⊆ C).card ≤ ∑ c ∈ C, cap c := by
  intro C
  have hsum4 : ∑ c : Fin 4, cap c = cap 0 + cap 1 + cap 2 + cap 3 := by
    rw [Fin.sum_univ_four]
  have hcompl : (∑ c ∈ C, cap c) + (∑ c ∈ univ \ C, cap c) = cap 0 + cap 1 + cap 2 + cap 3 := by
    rw [← sum_union (disjoint_sdiff), union_sdiff_of_subset (subset_univ C), hsum4]
  by_cases hC0 : C.card ≤ 1
  · have hemp : G.filter (fun v => free v ⊆ C) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      have h2v := hfree2 v (mem_filter.mp hv).1
      have hle := card_le_card (mem_filter.mp hv).2; omega
    rw [hemp, card_empty]; exact Nat.zero_le _
  · by_cases hC4 : C.card = 4
    · have hCu : C = univ := eq_univ_of_card C (by rw [Fintype.card_fin]; exact hC4)
      rw [hCu, hsum4]; exact (card_le_card (filter_subset _ G)).trans htot
    · by_cases hC3 : C.card = 3
      · have hcomp1 : (univ \ C).card = 1 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hcomp1
        have hxnot : x ∉ C := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2
        have hsub : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => x ∉ free v := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, fun hxv => hxnot ((mem_filter.mp hv).2 hxv)⟩
        have hsum_c : ∑ c ∈ univ \ C, cap c = cap x := by rw [hx, sum_singleton]
        have h1 := (card_le_card hsub).trans (hsu x)
        have h2' := h3 x
        omega
      · have hC2 : C.card = 2 := by
          have : C.card ≤ 4 := (card_le_card (subset_univ C)).trans (by rw [card_univ, Fintype.card_fin])
          omega
        have hcomp2 : (univ \ C).card = 2 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
        obtain ⟨a, b, hab, hcompeq⟩ := card_eq_two.mp hcomp2
        have hsum_c : ∑ c ∈ univ \ C, cap c = cap a + cap b := by rw [hcompeq, sum_pair hab]
        have hanot : a ∉ C := (mem_sdiff.mp (hcompeq.symm ▸ mem_insert_self a {b})).2
        have hbnot : b ∉ C := (mem_sdiff.mp (hcompeq.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
        have hsub : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => a ∉ free v ∧ b ∉ free v := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1,
            fun ha => hanot ((mem_filter.mp hv).2 ha), fun hb => hbnot ((mem_filter.mp hv).2 hb)⟩
        have hsub_a : G.filter (fun v => a ∉ free v ∧ b ∉ free v) ⊆ G.filter fun v => a ∉ free v :=
          fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
        have hsub_b : G.filter (fun v => a ∉ free v ∧ b ∉ free v) ⊆ G.filter fun v => b ∉ free v :=
          fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
        have hle4 := (card_le_card hsub).trans (hpair4 a b hab)
        have hlea := (card_le_card (hsub.trans hsub_a)).trans (hsu a)
        have hleb := (card_le_card (hsub.trans hsub_b)).trans (hsu b)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · have h2' := h2 a b hlt; omega
        · have h2' := h2 b a hgt; omega

/-- Linearity bound for two disjoint sets of triples in `L`. -/
lemma card_inter_color_classes_le (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (T : Finset (Finset (Fin 13))) (hTL : T ⊆ L)
    (C1 C2 : Finset (Finset (Fin 13))) (hC1 : C1 ⊆ T) (hC2 : C2 ⊆ T)
    (hdisj : Disjoint C1 C2) :
    (C1.biUnion id ∩ C2.biUnion id).card ≤ C1.card * C2.card := by
  have hsub : C1.biUnion id ∩ C2.biUnion id ⊆ (C1 ×ˢ C2).biUnion fun p => p.1 ∩ p.2 := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv1
    obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp hv2
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr ⟨hA, hB⟩, mem_inter.mpr ⟨hvA, hvB⟩⟩
  calc (C1.biUnion id ∩ C2.biUnion id).card
      ≤ ((C1 ×ˢ C2).biUnion fun p => p.1 ∩ p.2).card := card_le_card hsub
    _ ≤ ∑ p ∈ C1 ×ˢ C2, (p.1 ∩ p.2).card := card_biUnion_le
    _ ≤ ∑ _p ∈ C1 ×ˢ C2, 1 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        exact hlin p.1 (hTL (hC1 hp1)) p.2 (hTL (hC2 hp2)) (fun h => disjoint_left.mp hdisj hp1 (h ▸ hp2))
    _ = C1.card * C2.card := by rw [sum_const, smul_eq_mul, mul_one, card_product]

/-- Sum of deficits `∑ v, (4 - d3 v) = 48 - 3 * T.card`. -/
lemma sum_deficit_n4_one (L : Finset (Finset (Fin 13)))
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hΔ : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4) :
    ∑ v : Fin 13, (4 - ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card) =
      48 - 3 * ((L.filter fun b => 3 ≤ b.card).erase b₁).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let T := L3.erase b₁
  have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hsum_deg : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4 + 3 * T.card := by
    have h1 : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = ∑ b ∈ L3, b.card := by
      simp_rw [card_filter]; rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_; rw [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [h1, ← add_sum_erase L3 (fun b => b.card) hb₁3, hb₁4]
    have hT3 : ∑ b ∈ T, b.card = ∑ _b ∈ T, 3 := sum_congr rfl fun b hb => by
      obtain ⟨hne, hbL3⟩ := mem_erase.mp hb; obtain ⟨hbL, h3⟩ := mem_filter.mp hbL3
      have hle := hb3 b hbL hne; omega
    rw [hT3, sum_const, smul_eq_mul, mul_comm]
  have h52 : ∑ v : Fin 13, (4 - (L3.filter fun b => v ∈ b).card) +
      ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 52 := by
    rw [← sum_add_distrib]
    have h4 : ∀ v : Fin 13, (4 - (L3.filter fun b => v ∈ b).card) +
        (L3.filter fun b => v ∈ b).card = 4 := fun v => Nat.sub_add_cancel (hΔ v)
    simp_rw [h4, sum_const, card_univ, Fintype.card_fin]; decide
  change ∑ v : Fin 13, (4 - (L3.filter fun b => v ∈ b).card) = 48 - 3 * T.card
  omega

/-- Deficit inside `b₁` is at least `12 - |T| + |{A ∈ T | Disjoint b₁ A}|` by linearity. -/
lemma b1_deficit_ge (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hΔ : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (hT12 : ((L.filter fun b => 3 ≤ b.card).erase b₁).card ≤ 12) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let T := L3.erase b₁
    (T.filter fun A => Disjoint b₁ A).card + (12 - T.card) ≤
      ∑ v ∈ b₁, (4 - (L3.filter fun b => v ∈ b).card) := by
  intro L3 T
  have hT12' : T.card ≤ 12 := hT12
  have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hsum_T : ∑ v ∈ b₁, (T.filter fun A => v ∈ A).card ≤ (T.filter fun A => ¬ Disjoint b₁ A).card := by
    have h1 : ∑ v ∈ b₁, (T.filter fun A => v ∈ A).card = ∑ A ∈ T, (b₁ ∩ A).card := by
      simp_rw [card_filter]; rw [sum_comm]
      refine sum_congr rfl fun A _ => ?_; rw [← card_filter, filter_mem_eq_inter]
    rw [h1]
    calc ∑ A ∈ T, (b₁ ∩ A).card
        = ∑ A ∈ T.filter (fun A => ¬ Disjoint b₁ A), (b₁ ∩ A).card := by
            symm; refine sum_subset (filter_subset _ T) fun A hAT hnot => ?_
            have hdj : Disjoint b₁ A := by
              by_contra h; exact hnot (mem_filter.mpr ⟨hAT, h⟩)
            rw [Finset.disjoint_iff_inter_eq_empty.mp hdj, card_empty]
      _ ≤ ∑ _A ∈ T.filter (fun A => ¬ Disjoint b₁ A), 1 := by
            refine sum_le_sum fun A hA => ?_
            obtain ⟨hne, hAL3⟩ := mem_erase.mp (mem_filter.mp hA).1
            exact hlin b₁ hb₁L A (mem_filter.mp hAL3).1 hne.symm
      _ = (T.filter fun A => ¬ Disjoint b₁ A).card := by rw [sum_const, smul_eq_mul, mul_one]
  have hpart : (T.filter fun A => Disjoint b₁ A).card + (T.filter fun A => ¬ Disjoint b₁ A).card = T.card :=
    card_filter_add_card_filter_not _
  have hdeg_b1 : ∀ v ∈ b₁, (4 - (L3.filter fun b => v ∈ b).card) + (T.filter fun A => v ∈ A).card = 3 := by
    intro v hvb
    have h1 : (L3.filter fun b => v ∈ b).card = (T.filter fun A => v ∈ A).card + 1 := by
      have heq : T.filter (fun A => v ∈ A) = (L3.filter fun b => v ∈ b).erase b₁ := by
        ext A; simp only [T, mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hb₁3, hvb⟩)]
      have hpos : 1 ≤ (L3.filter fun b => v ∈ b).card := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁3, hvb⟩⟩
      omega
    have h4 : (L3.filter fun b => v ∈ b).card ≤ 4 := hΔ v
    omega
  have h12 : (∑ v ∈ b₁, (4 - (L3.filter fun b => v ∈ b).card)) +
      (∑ v ∈ b₁, (T.filter fun A => v ∈ A).card) = 12 := by
    rw [← sum_add_distrib, sum_congr rfl hdeg_b1, sum_const, hb₁4]; decide
  omega

/-- If every `v ∈ G` has at least `2` free colors in `Fin 4`, then vertices blocked in both `x` and `y`
are disjoint from vertices blocked in any third color `z ∉ {x, y}`. -/
lemma card_pair_add_third_le (G : Finset (Fin 13)) (free : Fin 13 → Finset (Fin 4))
    (hfree2 : ∀ v ∈ G, 2 ≤ (free v).card)
    (x y z : Fin 4) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    (G.filter fun v => x ∉ free v ∧ y ∉ free v).card + (G.filter fun v => z ∉ free v).card ≤ G.card := by
  have hdisj : Disjoint (G.filter fun v => x ∉ free v ∧ y ∉ free v) (G.filter fun v => z ∉ free v) := by
    rw [disjoint_left]; intro v hv1 hv2
    obtain ⟨hvG, hnx, hny⟩ := mem_filter.mp hv1
    have hnz : z ∉ free v := (mem_filter.mp hv2).2
    have hsub : free v ⊆ univ \ ({x, y, z} : Finset (Fin 4)) := fun c hc => by
      refine mem_sdiff.mpr ⟨mem_univ c, fun hmem => ?_⟩
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hnx hc
      · exact hny hc
      · exact hnz hc
    have h3 : ({x, y, z} : Finset (Fin 4)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hzy.symm]
      · simp [hxy, hzx.symm]
    have hle := card_le_card hsub
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, h3] at hle
    have h2 := hfree2 v hvG
    omega
  rw [← card_union_of_disjoint hdisj]
  exact card_le_card (union_subset (filter_subset _ G) (filter_subset _ G))

/-- Extended `Fin 4` Hall sufficiency theorem allowing custom pair upper bounds `pub x y`. -/
lemma hall1_4_of_bounds_ex (G : Finset (Fin 13)) (free : Fin 13 → Finset (Fin 4)) (cap : Fin 4 → ℕ)
    (hfree2 : ∀ v ∈ G, 2 ≤ (free v).card)
    (su : Fin 4 → ℕ) (hsu : ∀ x : Fin 4, (G.filter fun v => x ∉ free v).card ≤ su x)
    (pub : Fin 4 → Fin 4 → ℕ)
    (hpub : ∀ x y : Fin 4, x.1 < y.1 → (G.filter fun v => x ∉ free v ∧ y ∉ free v).card ≤ pub x y)
    (htot : G.card ≤ cap 0 + cap 1 + cap 2 + cap 3)
    (h3 : ∀ x : Fin 4, su x ≤ (cap 0 + cap 1 + cap 2 + cap 3) - cap x)
    (h2 : ∀ x y : Fin 4, x.1 < y.1 → pub x y ≤ (cap 0 + cap 1 + cap 2 + cap 3) - cap x - cap y) :
    ∀ C : Finset (Fin 4), (G.filter fun v => free v ⊆ C).card ≤ ∑ c ∈ C, cap c := by
  intro C
  have hsum4 : ∑ c : Fin 4, cap c = cap 0 + cap 1 + cap 2 + cap 3 := by rw [Fin.sum_univ_four]
  have hcompl : (∑ c ∈ C, cap c) + (∑ c ∈ univ \ C, cap c) = cap 0 + cap 1 + cap 2 + cap 3 := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ C), hsum4]
  by_cases hC0 : C.card ≤ 1
  · have hemp : G.filter (fun v => free v ⊆ C) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      have h2v := hfree2 v (mem_filter.mp hv).1
      have hle := card_le_card (mem_filter.mp hv).2; omega
    rw [hemp, card_empty]; exact Nat.zero_le _
  · by_cases hC4 : C.card = 4
    · have hCu : C = univ := eq_univ_of_card C (by rw [Fintype.card_fin]; exact hC4)
      rw [hCu, hsum4]; exact (card_le_card (filter_subset _ G)).trans htot
    · by_cases hC3 : C.card = 3
      · have hcomp1 : (univ \ C).card = 1 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hcomp1
        have hxnot : x ∉ C := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2
        have hsub : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => x ∉ free v := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, fun hxv => hxnot ((mem_filter.mp hv).2 hxv)⟩
        have hsum_c : ∑ c ∈ univ \ C, cap c = cap x := by rw [hx, sum_singleton]
        have h1 := (card_le_card hsub).trans (hsu x)
        have h2' := h3 x; omega
      · have hC2 : C.card = 2 := by
          have : C.card ≤ 4 := (card_le_card (subset_univ C)).trans (by rw [card_univ, Fintype.card_fin])
          omega
        have hcomp2 : (univ \ C).card = 2 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
        obtain ⟨a, b, hab, hcompeq⟩ := card_eq_two.mp hcomp2
        have hsum_c : ∑ c ∈ univ \ C, cap c = cap a + cap b := by rw [hcompeq, sum_pair hab]
        have hanot : a ∉ C := (mem_sdiff.mp (hcompeq.symm ▸ mem_insert_self a {b})).2
        have hbnot : b ∉ C := (mem_sdiff.mp (hcompeq.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
        have hsub : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => a ∉ free v ∧ b ∉ free v := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1,
            fun ha => hanot ((mem_filter.mp hv).2 ha), fun hb => hbnot ((mem_filter.mp hv).2 hb)⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · have h1 := (card_le_card hsub).trans (hpub a b hlt)
          have h2' := h2 a b hlt; omega
        · have hsub' : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => b ∉ free v ∧ a ∉ free v := fun v hv => by
            have := hsub hv; exact mem_filter.mpr ⟨(mem_filter.mp this).1, (mem_filter.mp this).2.2, (mem_filter.mp this).2.1⟩
          have h1 := (card_le_card hsub').trans (hpub b a hgt)
          have h2' := h2 b a hgt; omega

/-- `Fin 3` Hall sufficiency theorem from singleton-free counts `q` and blocked counts `s`. -/
lemma hall1_3_of_bounds (G : Finset (Fin 13)) (free : Fin 13 → Finset (Fin 3)) (cap : Fin 3 → ℕ)
    (hfree1 : ∀ v ∈ G, (free v).Nonempty)
    (hq : ∀ t : Fin 3, (G.filter fun v => free v ⊆ {t}).card ≤ cap t)
    (hs : ∀ t : Fin 3, (G.filter fun v => t ∉ free v).card ≤ (cap 0 + cap 1 + cap 2) - cap t)
    (htot : G.card ≤ cap 0 + cap 1 + cap 2) :
    ∀ C : Finset (Fin 3), (G.filter fun v => free v ⊆ C).card ≤ ∑ c ∈ C, cap c := by
  intro C
  have hsum3 : ∑ c : Fin 3, cap c = cap 0 + cap 1 + cap 2 := by rw [Fin.sum_univ_three]
  have hcompl : (∑ c ∈ C, cap c) + (∑ c ∈ univ \ C, cap c) = cap 0 + cap 1 + cap 2 := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ C), hsum3]
  by_cases hC0 : C.card = 0
  · have hemp : G.filter (fun v => free v ⊆ C) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨c, hc⟩ := hfree1 v (mem_filter.mp hv).1
      have hmem := (mem_filter.mp hv).2 hc
      rw [card_eq_zero.mp hC0] at hmem; exact notMem_empty c hmem
    rw [hemp, card_empty]; exact Nat.zero_le _
  · by_cases hC1 : C.card = 1
    · obtain ⟨t, rfl⟩ := card_eq_one.mp hC1
      rw [sum_singleton]; exact hq t
    · by_cases hC3 : C.card = 3
      · have hCu : C = univ := eq_univ_of_card C (by rw [Fintype.card_fin]; exact hC3)
        rw [hCu, hsum3]; exact (card_le_card (filter_subset _ G)).trans htot
      · have hC2 : C.card = 2 := by
          have : C.card ≤ 3 := (card_le_card (subset_univ C)).trans (by rw [card_univ, Fintype.card_fin])
          omega
        have hcomp1 : (univ \ C).card = 1 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hcomp1
        have hxnot : x ∉ C := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2
        have hsub : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => x ∉ free v := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, fun hxv => hxnot ((mem_filter.mp hv).2 hxv)⟩
        have hsum_c : ∑ c ∈ univ \ C, cap c = cap x := by rw [hx, sum_singleton]
        have h1 := (card_le_card hsub).trans (hs x); omega

/-- Exact size of `(C.biUnion id) \ b₁` for a pairwise-disjoint set `C` of triples in `L \ {b₁}`. -/
lemma card_biUnion_sdiff_b1 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L)
    (C : Finset (Finset (Fin 13)))
    (hC_sub : ∀ A ∈ C, A ∈ L ∧ A ≠ b₁ ∧ A.card = 3)
    (hC_disj : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B) :
    (C.biUnion id \ b₁).card = 2 * C.card + (C.filter fun A => Disjoint b₁ A).card := by
  have heq : C.biUnion id \ b₁ = C.biUnion fun A => A \ b₁ := by
    ext v; simp only [mem_sdiff, mem_biUnion, id_eq]; tauto
  rw [heq, card_biUnion (fun A hA B hB hne => (hC_disj A hA B hB hne).mono sdiff_subset sdiff_subset)]
  have hterm : ∀ A ∈ C, (A \ b₁).card = 2 + if Disjoint b₁ A then 1 else 0 := by
    intro A hA
    obtain ⟨hAL, hAne, hA3⟩ := hC_sub A hA
    have hcard : (A \ b₁).card + (A ∩ b₁).card = 3 := by rw [card_sdiff_add_card_inter, hA3]
    have hle1 : (A ∩ b₁).card ≤ 1 := hlin A hAL b₁ hb₁L hAne
    split_ifs with hdj
    · have : A ∩ b₁ = ∅ := by rw [inter_comm]; exact disjoint_iff_inter_eq_empty.mp hdj
      rw [this, card_empty] at hcard; omega
    · have hne : (b₁ ∩ A).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro he; exact hdj (disjoint_iff_inter_eq_empty.mpr he)
      have hpos : 0 < (A ∩ b₁).card := by rw [inter_comm]; exact card_pos.mpr hne
      omega
  rw [sum_congr rfl hterm, sum_add_distrib, sum_const, smul_eq_mul, mul_comm C.card 2, ← card_filter]

/-- Generic wrapper around `build_precover_dynamic_future` + `exists_staircase_enum` + `avail_lb_hit_n4_one`.
Also guarantees `N0 c = ∅` for every color `c` outside the range of `cols`. -/
lemma build_precover_of_margin_counts (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    {k m : ℕ} (S : Fin k → Finset (Fin 13))
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → Finset (Fin 13))
    (hA_free : ∀ t : Fin m, ∀ v ∈ A t, v ∉ S (cols t))
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin m => v ∈ A t).card)
    (margin : Fin m → Fin 13 → ℕ)
    (hmargin : ∀ t : Fin m, ∀ v ∈ A t,
      margin t v + (need v - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card) +
        (S (cols t)).card + 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
        (if v ∈ b₁ then 1 else 0) ≤ 12)
    (hcnt : ∀ t : Fin m, ∀ b : ℕ, ((A t).filter fun v => margin t v ≤ b).card ≤ b) :
    ∃ N0 : Fin k → Finset (Finset (Fin 13)),
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ c, (∀ t : Fin m, cols t ≠ c) → N0 c = ∅) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  have hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t
    obtain ⟨r, f, hfinj, hfimg, hfi⟩ := exists_staircase_enum (A t) (margin t) (hcnt t)
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hvA : f i ∈ A t := hfimg ▸ mem_image_of_mem f (mem_univ i)
    have hvfree : f i ∉ S (cols t) := hA_free t (f i) hvA
    have hav := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) (f i) hvfree
    have hmg := hmargin t (f i) hvA
    have hle := hfi i
    have hmin : min
        (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
        (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
        need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card :=
      Nat.min_le_right _ _
    omega
  have hstair' : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ (S ∘ cols) t').card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e ((S ∘ cols) t)).card := hstair
  obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcovM⟩ :=
    build_precover_dynamic_future L (S ∘ cols) id Function.injective_id need A hneed hstair'
  let N0 : Fin k → Finset (Finset (Fin 13)) := fun c =>
    if h : ∃ t : Fin m, cols t = c then M h.choose else ∅
  have hN0_eq : ∀ t : Fin m, N0 (cols t) = M t := fun t => by
    have hex : ∃ t' : Fin m, cols t' = cols t := ⟨t, rfl⟩
    simp only [N0, dif_pos hex]
    exact congrArg M (hcols_inj hex.choose_spec)
  have hbi_eq : Finset.univ.biUnion N0 = Finset.univ.biUnion M := by
    ext e; simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨c, hc⟩; dsimp only [N0] at hc; split_ifs at hc with hex
      · exact ⟨hex.choose, hc⟩
      · exact absurd hc (notMem_empty e)
    · rintro ⟨t, ht⟩; exact ⟨cols t, by rw [hN0_eq t]; exact ht⟩
  refine ⟨N0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; dsimp only [N0]; split_ifs with hex
    · exact hsub hex.choose
    · exact empty_subset _
  · intro c e₁ h1 e₂ h2 hne; dsimp only [N0] at h1 h2; split_ifs at h1 h2 with hex
    · exact hmatch hex.choose e₁ h1 e₂ h2 hne
    · exact absurd h1 (notMem_empty e₁)
  · intro c e he; dsimp only [N0] at he; split_ifs at he with hex
    · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
    · exact absurd he (notMem_empty e)
  · intro c₁ c₂ hne; dsimp only [N0]; split_ifs with h1 h2
    · exact hpdisj h1.choose h2.choose (fun heq => hne (by rw [← h1.choose_spec, ← h2.choose_spec, heq]))
    · exact disjoint_empty_right _
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _
  · intro c hnone; dsimp only [N0]; rw [dif_neg]; rintro ⟨t, ht⟩; exact hnone t ht
  · intro v; rw [hbi_eq]; exact hcovM v

/-- Fast power of `2` for small bit indices `t < 6`. -/
private def pow2 (t : ℕ) : ℕ :=
  match t with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | _ => 64

/-- Bit `t` of natural number `x` is set (uses GMP kernel primitives `div`/`mod`). -/
private def bitOn (x t : ℕ) : Bool := (x / pow2 t) % 2 == 1

/-- Number of bits `< m` set in `x`. -/
private def popcnt (m x : ℕ) : ℕ := (List.range m).countP fun t => bitOn x t

/-- Number of bits `q` with `t < q < m` set in `x`. -/
private def futcnt (m t x : ℕ) : ℕ := (List.range m).countP fun q => decide (t < q) && bitOn x q

lemma popcnt_eq_card (m x : ℕ) :
    popcnt m x = (Finset.univ.filter fun t : Fin m => bitOn x t.1 = true).card := by
  unfold popcnt
  rw [List.countP_eq_length_filter]
  have hnodup : (List.range m).Nodup := List.nodup_range
  have h1 : ((List.range m).filter fun t => bitOn x t).length =
      ((List.range m).filter fun t => bitOn x t).toFinset.card :=
    (List.toFinset_card_of_nodup (hnodup.filter _)).symm
  rw [h1]
  refine Finset.card_bij (fun a ha => ⟨a, by
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha; exact ha.1⟩) ?_ ?_ ?_
  · intro a ha
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha
    exact mem_filter.mpr ⟨mem_univ _, ha.2⟩
  · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
  · intro b hb
    refine ⟨b.1, ?_, Fin.ext rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨b.2, (mem_filter.mp hb).2⟩

lemma futcnt_eq_card (m t x : ℕ) :
    futcnt m t x = (Finset.univ.filter fun q : Fin m => t < q.1 ∧ bitOn x q.1 = true).card := by
  unfold futcnt
  rw [List.countP_eq_length_filter]
  have hnodup : (List.range m).Nodup := List.nodup_range
  have h1 : ((List.range m).filter fun q => decide (t < q) && bitOn x q).length =
      ((List.range m).filter fun q => decide (t < q) && bitOn x q).toFinset.card :=
    (List.toFinset_card_of_nodup (hnodup.filter _)).symm
  rw [h1]
  refine Finset.card_bij (fun a ha => ⟨a, by
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha; exact ha.1⟩) ?_ ?_ ?_
  · intro a ha
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact mem_filter.mpr ⟨mem_univ _, ha.2⟩
  · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
  · intro b hb
    refine ⟨b.1, ?_, Fin.ext rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨b.2, (mem_filter.mp hb).2⟩

/-- Combine `hi` vertices (with staircase margins leaving `cap_lo` residual capacity for margin-`2` vertices)
and a disjoint set `lo` of margin-`2` vertices of size `≤ cap_lo` into one valid staircase column. -/
lemma staircase_union_lo (Hi Lo : Finset (Fin 13)) (hdisj : Disjoint Hi Lo)
    (margin : Fin 13 → ℕ) (cap_lo : ℕ)
    (hlo_card : Lo.card ≤ cap_lo)
    (hlo_m2 : ∀ v ∈ Lo, 2 ≤ margin v)
    (hhi_0 : (Hi.filter fun v => margin v ≤ 0).card = 0)
    (hhi_1 : (Hi.filter fun v => margin v ≤ 1).card ≤ 1)
    (hhi_ge2 : ∀ b : ℕ, 2 ≤ b → (Hi.filter fun v => margin v ≤ b).card + cap_lo ≤ b) :
    ∀ b : ℕ, ((Hi ∪ Lo).filter fun v => margin v ≤ b).card ≤ b := by
  intro b
  rw [filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
  by_cases hb0 : b = 0
  · subst hb0
    have hlo0 : (Lo.filter fun v => margin v ≤ 0) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      have := hlo_m2 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
    rw [hhi_0, hlo0, card_empty]
  · by_cases hb1 : b = 1
    · subst hb1
      have hlo1 : (Lo.filter fun v => margin v ≤ 1) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro v hv
        have := hlo_m2 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
      rw [hlo1, card_empty, add_zero]; exact hhi_1
    · have hb2 : 2 ≤ b := by omega
      have hlo_le : (Lo.filter fun v => margin v ≤ b).card ≤ cap_lo :=
        (card_le_card (filter_subset _ Lo)).trans hlo_card
      have := hhi_ge2 b hb2
      omega

/-- Soundness of bitmask-list schedule for `Fin r → Fin 13`: builds `N0` directly via
`build_precover_of_margin_counts`. -/
lemma build_precover_of_bitmask_fin (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    {k m r : ℕ} (S : Fin k → Finset (Fin 13))
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (sz : Fin m → ℕ) (hsz : ∀ t : Fin m, (S (cols t)).card ≤ sz t)
    (need : Fin 13 → ℕ)
    (vs : Fin r → Fin 13) (hvs_inj : Function.Injective vs)
    (hcov_need : ∀ v : Fin 13, 0 < need v → ∃ i : Fin r, vs i = v)
    (deg2_lb : Fin r → ℕ)
    (hdeg2 : ∀ i : Fin r, deg2_lb i + 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => vs i ∈ b).card +
      (if vs i ∈ b₁ then 1 else 0) ≤ 12)
    (assign : Fin r → ℕ)
    (hfree : ∀ i : Fin r, ∀ t : Fin m, bitOn (assign i) t.1 = true → vs i ∉ S (cols t))
    (hneed_ok : ∀ i : Fin r, need (vs i) ≤ popcnt m (assign i))
    (hpos : ∀ i : Fin r, ∀ t : Fin m, bitOn (assign i) t.1 = true →
      sz t + (need (vs i) - 1 - futcnt m t.1 (assign i)) + 1 ≤ deg2_lb i)
    (hcnt : ∀ t : Fin m, ∀ b : ℕ, b < 14 →
      (Finset.univ.filter fun i : Fin r =>
        bitOn (assign i) t.1 = true ∧
        deg2_lb i - sz t - (need (vs i) - 1 - futcnt m t.1 (assign i)) ≤ b).card ≤ b) :
    ∃ N0 : Fin k → Finset (Finset (Fin 13)),
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ c, (∀ t : Fin m, cols t ≠ c) → N0 c = ∅) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let A : Fin m → Finset (Fin 13) := fun t =>
    (Finset.univ.filter fun i : Fin r => bitOn (assign i) t.1 = true).image vs
  have hmemA : ∀ (t : Fin m) (i : Fin r), vs i ∈ A t ↔ bitOn (assign i) t.1 = true := by
    intro t i
    simp only [A, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hji⟩; rw [← hvs_inj hji]; exact hj
    · intro hi; exact ⟨i, hi, rfl⟩
  let margin : Fin m → Fin 13 → ℕ := fun t v =>
    if h : ∃ i : Fin r, vs i = v then
      deg2_lb h.choose - sz t - (need (vs h.choose) - 1 - futcnt m t.1 (assign h.choose))
    else 1
  have hmargin_eq : ∀ (t : Fin m) (i : Fin r),
      margin t (vs i) = deg2_lb i - sz t - (need (vs i) - 1 - futcnt m t.1 (assign i)) := by
    intro t i
    have hex : ∃ j : Fin r, vs j = vs i := ⟨i, rfl⟩
    simp only [margin, dif_pos hex]
    have hch : hex.choose = i := hvs_inj hex.choose_spec
    rw [hch]
  refine build_precover_of_margin_counts L hsize hlin hcov b₁ hb₁L hb₁4 hb3 S cols hcols_inj need A ?_ ?_ margin ?_ ?_
  · intro t v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact hfree i t (mem_filter.mp hi).2
  · intro v
    by_cases h0 : need v = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨i, rfl⟩ := hcov_need v (by omega)
      have heq : (Finset.univ.filter fun t : Fin m => vs i ∈ A t) =
          (Finset.univ.filter fun t : Fin m => bitOn (assign i) t.1 = true) := by
        ext t; simp only [mem_filter, mem_univ, true_and, hmemA]
      rw [heq, ← popcnt_eq_card]
      exact hneed_ok i
  · intro t v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    have hbit : bitOn (assign i) t.1 = true := (mem_filter.mp hi).2
    have hfut : (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ vs i ∈ A t').card =
        futcnt m t.1 (assign i) := by
      rw [futcnt_eq_card]
      congr 1; ext t'; simp only [mem_filter, mem_univ, true_and, hmemA]
    rw [hmargin_eq t i, hfut]
    have hp := hpos i t hbit
    have hd := hdeg2 i
    have hs := hsz t
    omega
  · intro t b
    by_cases hb14 : b < 14
    · have hcard : ((A t).filter fun v => margin t v ≤ b).card =
          (Finset.univ.filter fun i : Fin r =>
            bitOn (assign i) t.1 = true ∧
            deg2_lb i - sz t - (need (vs i) - 1 - futcnt m t.1 (assign i)) ≤ b).card := by
        refine Finset.card_bij (fun v hv => by
          have hvA : v ∈ A t := (mem_filter.mp hv).1
          exact (mem_image.mp hvA).choose) ?_ ?_ ?_
        · intro v hv
          have hvA : v ∈ A t := (mem_filter.mp hv).1
          have hmb : margin t v ≤ b := (mem_filter.mp hv).2
          have hspec := (mem_image.mp hvA).choose_spec
          refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hspec.1).2, ?_⟩
          rw [← hspec.2, hmargin_eq] at hmb; exact hmb
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 := (mem_image.mp (mem_filter.mp hv₁).1).choose_spec.2
          have h2 := (mem_image.mp (mem_filter.mp hv₂).1).choose_spec.2
          rw [← h1, ← h2, heq]
        · intro i hi
          obtain ⟨hbit, hle⟩ := (mem_filter.mp hi).2
          refine ⟨vs i, mem_filter.mpr ⟨(hmemA t i).mpr hbit, by rw [hmargin_eq]; exact hle⟩, ?_⟩
          exact hvs_inj (mem_image.mp ((hmemA t i).mpr hbit)).choose_spec.2
      rw [hcard]
      exact hcnt t b hb14
    · have h13 : ((A t).filter fun v => margin t v ≤ b).card ≤ 13 :=
        (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      omega

end E19H3Proof
end
section
/- Blazing-fast verified witness lists for H3 Cases 1a, 1b, 0, and 4. -/

open Finset E19H3Proof

namespace E19H3SmallTables

private def bOn (x t : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div x (pow2 t)) 2) 1

private def popM (m x : ℕ) : ℕ :=
  (if bOn x 0 then 1 else 0) + (if bOn x 1 then 1 else 0) +
  (if bOn x 2 then 1 else 0) + (if bOn x 3 then 1 else 0) +
  (if Nat.ble 5 m && bOn x 4 then 1 else 0) + (if Nat.ble 6 m && bOn x 5 then 1 else 0)

private def futM (m t x : ℕ) : ℕ :=
  (if Nat.ble 1 m && Nat.ble (t + 1) 0 && bOn x 0 then 1 else 0) +
  (if Nat.ble 2 m && Nat.ble (t + 1) 1 && bOn x 1 then 1 else 0) +
  (if Nat.ble 3 m && Nat.ble (t + 1) 2 && bOn x 2 then 1 else 0) +
  (if Nat.ble 4 m && Nat.ble (t + 1) 3 && bOn x 3 then 1 else 0) +
  (if Nat.ble 5 m && Nat.ble (t + 1) 4 && bOn x 4 then 1 else 0) +
  (if Nat.ble 6 m && Nat.ble (t + 1) 5 && bOn x 5 then 1 else 0)

private def checkOneVert (m : ℕ) (sz0 sz1 sz2 sz3 sz4 sz5 deg2 mask need x : ℕ) : Bool :=
  Nat.ble need (popM m x) &&
  (!bOn x 0 || (!bOn mask 0 && Nat.ble (sz0 + (need - 1 - futM m 0 x) + 1) deg2)) &&
  (!bOn x 1 || (!bOn mask 1 && Nat.ble (sz1 + (need - 1 - futM m 1 x) + 1) deg2)) &&
  (!bOn x 2 || (!bOn mask 2 && Nat.ble (sz2 + (need - 1 - futM m 2 x) + 1) deg2)) &&
  (!bOn x 3 || (!bOn mask 3 && Nat.ble (sz3 + (need - 1 - futM m 3 x) + 1) deg2)) &&
  (Nat.ble m 4 || !bOn x 4 || (!bOn mask 4 && Nat.ble (sz4 + (need - 1 - futM m 4 x) + 1) deg2)) &&
  (Nat.ble m 5 || !bOn x 5 || (!bOn mask 5 && Nat.ble (sz5 + (need - 1 - futM m 5 x) + 1) deg2))

private def checkVerts (m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | (d, (msk, nd)) :: vs, x :: xs => checkOneVert m sz0 sz1 sz2 sz3 sz4 sz5 d msk nd x && checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs
  | _, _ => false

private def cntLe (m t szt b : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → ℕ
  | (d, (_, nd)) :: vs, x :: xs =>
    (if bOn x t && Nat.ble (d - szt - (nd - 1 - futM m t x)) b then 1 else 0) + cntLe m t szt b vs xs
  | _, _ => 0

private def checkCol (m t szt : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
  Nat.ble (cntLe m t szt 0 vs xs) 0 && Nat.ble (cntLe m t szt 1 vs xs) 1 &&
  Nat.ble (cntLe m t szt 2 vs xs) 2 && Nat.ble (cntLe m t szt 3 vs xs) 3 &&
  Nat.ble (cntLe m t szt 4 vs xs) 4 && Nat.ble (cntLe m t szt 5 vs xs) 5 &&
  Nat.ble (cntLe m t szt 6 vs xs) 6 && Nat.ble (cntLe m t szt 7 vs xs) 7

private def checkFast (m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
  checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs &&
  checkCol m 0 sz0 vs xs && checkCol m 1 sz1 vs xs && checkCol m 2 sz2 vs xs && checkCol m 3 sz3 vs xs &&
  (Nat.ble m 4 || checkCol m 4 sz4 vs xs) && (Nat.ble m 5 || checkCol m 5 sz5 vs xs)

private def zipAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipAll f as bs
  | _, _ => false

end E19H3SmallTables
end
section
/- Soundness bridge and complete Lean proofs for H3 Cases 1, 0, and 4. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallTables

namespace E19H3SmallCases

lemma zipAll_exists {α β : Type} (f : α → β → Bool) (as : List α) (bs : List β)
    (h : zipAll f as bs = true) {a : α} (ha : a ∈ as) : ∃ b, f a b = true := by
  induction as generalizing bs with
  | nil => cases ha
  | cons x xs ih =>
    cases bs with
    | nil => simp [zipAll] at h
    | cons y ys =>
      simp only [zipAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact ⟨y, h.1⟩
      · exact ih ys h.2 hmem

lemma bOn_eq_bitOn (x t : ℕ) : bOn x t = bitOn x t := by
  unfold bOn bitOn
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq]; rfl

lemma popM_eq_popcnt (m x : ℕ) (hm5 : m = 5 ∨ m = 6) : popM m x = popcnt m x := by
  rcases hm5 with rfl | rfl <;>
    simp [popM, popcnt, List.range_succ, List.countP_cons, List.countP_nil, bOn_eq_bitOn, Nat.ble] <;> omega

lemma futM_eq_futcnt (m t x : ℕ) (hm5 : m = 5 ∨ m = 6) (ht : t < m) : futM m t x = futcnt m t x := by
  rcases hm5 with rfl | rfl
  · interval_cases t <;> simp [futM, futcnt, List.range_succ, List.countP_cons, List.countP_nil, bOn_eq_bitOn, Nat.ble] <;> omega
  · interval_cases t <;> simp [futM, futcnt, List.range_succ, List.countP_cons, List.countP_nil, bOn_eq_bitOn, Nat.ble] <;> omega

lemma checkVerts_len {m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ} (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ)
    (h : checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs = true) : xs.length = vs.length := by
  induction vs generalizing xs with
  | nil => cases xs <;> simp [checkVerts] at h ⊢
  | cons v vs ih =>
    cases xs with
    | nil => simp [checkVerts] at h
    | cons x xs =>
      simp only [checkVerts, Bool.and_eq_true] at h
      simp [ih xs h.2]

lemma checkVerts_get {m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ} (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ)
    (h : checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs = true) (i : ℕ) (hi : i < vs.length) :
    let v := vs[i]
    checkOneVert m sz0 sz1 sz2 sz3 sz4 sz5 v.1 v.2.1 v.2.2 (xs.getD i 0) = true := by
  induction vs generalizing xs i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons v vs ih =>
    cases xs with
    | nil => simp [checkVerts] at h
    | cons x xs =>
      simp only [checkVerts, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih xs h.2 i (Nat.lt_of_succ_lt_succ hi)

lemma cntLe_eq_card {r m t szt b : ℕ} (vf : Fin r → ℕ × ℕ × ℕ) (xs : List ℕ) (hlen : xs.length = r) :
    cntLe m t szt b (List.ofFn vf) xs =
      (Finset.univ.filter fun i : Fin r =>
        bOn (xs.getD i.1 0) t = true ∧ (vf i).1 - szt - ((vf i).2.2 - 1 - futM m t (xs.getD i.1 0)) ≤ b).card := by
  induction r generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [cntLe]
    | cons _ _ => simp at hlen
  | succ r ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.ofFn_succ, cntLe]
      have hih := ih (fun i : Fin r => vf i.succ) xs hlen
      rw [hih]
      have hcard : (Finset.univ.filter fun i : Fin (r + 1) =>
          bOn ((x :: xs).getD i.1 0) t = true ∧
          (vf i).1 - szt - ((vf i).2.2 - 1 - futM m t ((x :: xs).getD i.1 0)) ≤ b).card =
        (if bOn x t = true ∧ (vf 0).1 - szt - ((vf 0).2.2 - 1 - futM m t x) ≤ b then 1 else 0) +
        (Finset.univ.filter fun i : Fin r =>
          bOn (xs.getD i.1 0) t = true ∧
          (vf i.succ).1 - szt - ((vf i.succ).2.2 - 1 - futM m t (xs.getD i.1 0)) ≤ b).card := by
        rw [Fin.card_filter_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
        split_ifs <;> omega
      rw [hcard]
      congr 1
      by_cases h1 : bOn x t = true <;> by_cases h2 : (vf 0).1 - szt - ((vf 0).2.2 - 1 - futM m t x) ≤ b <;>
        simp [h1, h2, Nat.ble_eq]

/-- Bridge from `checkFast = true` to all hypotheses of `build_precover_of_bitmask_fin`. -/
lemma checkFast_sound {m r : ℕ} (hm5 : m = 5 ∨ m = 6) (hr : r ≤ 8)
    (sz : Fin m → ℕ) (sz0 sz1 sz2 sz3 sz4 sz5 : ℕ)
    (hsz0 : sz ⟨0, by omega⟩ = sz0) (hsz1 : sz ⟨1, by omega⟩ = sz1)
    (hsz2 : sz ⟨2, by omega⟩ = sz2) (hsz3 : sz ⟨3, by omega⟩ = sz3)
    (hsz4 : sz ⟨4, by omega⟩ = sz4) (hsz5 : ∀ h : 5 < m, sz ⟨5, h⟩ = sz5)
    (deg2_lb mask need_r : Fin r → ℕ) (xs : List ℕ)
    (hchk : checkFast m sz0 sz1 sz2 sz3 sz4 sz5 (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs = true) :
    let assign : Fin r → ℕ := fun i => xs.getD i.1 0
    (∀ i : Fin r, need_r i ≤ popcnt m (assign i)) ∧
    (∀ i : Fin r, ∀ t : Fin m, bitOn (assign i) t.1 = true →
      bitOn (mask i) t.1 = false ∧
      sz t + (need_r i - 1 - futcnt m t.1 (assign i)) + 1 ≤ deg2_lb i) ∧
    (∀ t : Fin m, ∀ b : ℕ, b < 14 →
      (Finset.univ.filter fun i : Fin r =>
        bitOn (assign i) t.1 = true ∧
        deg2_lb i - sz t - (need_r i - 1 - futcnt m t.1 (assign i)) ≤ b).card ≤ b) := by
  intro assign
  unfold checkFast at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hv, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩ := hchk
  have hlen : xs.length = r := by
    have := checkVerts_len _ _ hv; simpa using this
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi := checkVerts_get _ _ hv i.1 (by simp)
    simp only [List.getElem_ofFn, checkOneVert, Bool.and_eq_true] at hi
    rw [← popM_eq_popcnt m (assign i) hm5]
    exact Nat.ble_eq.mp hi.1.1.1.1.1.1
  · intro i t hbit
    have hi := checkVerts_get _ _ hv i.1 (by simp)
    simp only [List.getElem_ofFn, checkOneVert, Bool.and_eq_true] at hi
    rw [← bOn_eq_bitOn] at hbit
    rw [← bOn_eq_bitOn, ← futM_eq_futcnt m t.1 (assign i) hm5 t.2]
    have hbit' : bOn (xs[i.1]?.getD 0) t.1 = true := by simpa [assign] using hbit
    have ht_cases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ (t.1 = 5 ∧ 5 < m) := by omega
    rcases ht_cases with h0 | h1 | h2 | h3 | h4 | ⟨h5, hm6⟩
    · have hteq : t = ⟨0, by omega⟩ := Fin.ext h0; rw [hteq, hsz0]; rw [h0] at hbit'
      have h := hi.1.1.1.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨1, by omega⟩ := Fin.ext h1; rw [hteq, hsz1]; rw [h1] at hbit'
      have h := hi.1.1.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨2, by omega⟩ := Fin.ext h2; rw [hteq, hsz2]; rw [h2] at hbit'
      have h := hi.1.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨3, by omega⟩ := Fin.ext h3; rw [hteq, hsz3]; rw [h3] at hbit'
      have h := hi.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨4, by omega⟩ := Fin.ext h4; rw [hteq, hsz4]; rw [h4] at hbit'
      have h := hi.1.2; have hnb : Nat.ble m 4 = false := by rcases hm5 with rfl | rfl <;> decide
      simp [assign, hnb, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨5, hm6⟩ := Fin.ext h5; rw [hteq, hsz5 hm6]; rw [h5] at hbit'
      have h := hi.2; have hnb : Nat.ble m 5 = false := by rcases hm5 with rfl | rfl <;> first | omega | decide
      simp [assign, hnb, hbit', Nat.ble_eq] at h ⊢; exact h
  · intro t b _
    by_cases hb8 : b < 8
    · have hcol : checkCol m t.1 (sz t) (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs = true := by
        have ht_cases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ (t.1 = 5 ∧ 5 < m) := by omega
        rcases ht_cases with h0 | h1 | h2 | h3 | h4 | ⟨h5, hm6⟩
        · have hteq : t = ⟨0, by omega⟩ := Fin.ext h0; rw [hteq, hsz0]; exact hc0
        · have hteq : t = ⟨1, by omega⟩ := Fin.ext h1; rw [hteq, hsz1]; exact hc1
        · have hteq : t = ⟨2, by omega⟩ := Fin.ext h2; rw [hteq, hsz2]; exact hc2
        · have hteq : t = ⟨3, by omega⟩ := Fin.ext h3; rw [hteq, hsz3]; exact hc3
        · have hteq : t = ⟨4, by omega⟩ := Fin.ext h4; rw [hteq, hsz4]
          have hnb : Nat.ble m 4 = false := by rcases hm5 with rfl | rfl <;> decide
          simpa [hnb] using hc4
        · have hteq : t = ⟨5, hm6⟩ := Fin.ext h5; rw [hteq, hsz5 hm6]
          have hnb : Nat.ble m 5 = false := by rcases hm5 with rfl | rfl <;> first | omega | decide
          simpa [hnb] using hc5
      have hcnt_le : cntLe m t.1 (sz t) b (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs ≤ b := by
        unfold checkCol at hcol
        simp only [Bool.and_eq_true, Nat.ble_eq] at hcol
        interval_cases b
        · exact hcol.1.1.1.1.1.1.1
        · exact hcol.1.1.1.1.1.1.2
        · exact hcol.1.1.1.1.1.2
        · exact hcol.1.1.1.1.2
        · exact hcol.1.1.1.2
        · exact hcol.1.1.2
        · exact hcol.1.2
        · exact hcol.2
      rw [cntLe_eq_card _ _ hlen] at hcnt_le
      convert hcnt_le using 2
      ext i; simp only [assign, mem_filter, mem_univ, true_and, bOn_eq_bitOn, futM_eq_futcnt m t.1 _ hm5 t.2]
    · have hle : (Finset.univ.filter fun i : Fin r =>
          bitOn (assign i) t.1 = true ∧
          deg2_lb i - sz t - (need_r i - 1 - futcnt m t.1 (assign i)) ≤ b).card ≤ r :=
        (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      omega

private def maskOf {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13) : ℕ :=
  ∑ t : Fin m, if v ∈ S t then pow2 t.1 else 0

lemma pow2_eq_two_pow (t : ℕ) (ht : t ≤ 6) : pow2 t = 2 ^ t := by
  interval_cases t <;> rfl

lemma maskOf_eq_sum_two_pow {m : ℕ} (hm : m ≤ 6) (S : Fin m → Finset (Fin 13)) (v : Fin 13) :
    maskOf S v = ∑ t : Fin m, if v ∈ S t then 2 ^ t.1 else 0 := by
  unfold maskOf
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pow2_eq_two_pow t.1 (by omega)]

lemma sum_two_pow_lt {m : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ Finset.range m, if P i then 2 ^ i else 0) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

lemma bitOn_sum_two_pow (m : ℕ) (hm : m ≤ 6) (P : ℕ → Prop) [DecidablePred P] (t : ℕ) (ht : t < m) :
    bitOn (∑ i ∈ Finset.range m, if P i then 2 ^ i else 0) t = decide (P t) := by
  have hpow : pow2 t = 2 ^ t := pow2_eq_two_pow t (by omega)
  have hsplit : Finset.range m =
      Finset.range t ∪ ({t} ∪ (Finset.Ico (t + 1) m)) := by
    ext i; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega
  have hd1 : Disjoint (Finset.range t) ({t} ∪ Finset.Ico (t + 1) m) := by
    rw [Finset.disjoint_left]; intro i hi h2
    simp only [mem_range] at hi; simp only [mem_union, mem_singleton, mem_Ico] at h2; omega
  have hd2 : Disjoint ({t} : Finset ℕ) (Finset.Ico (t + 1) m) := by
    rw [Finset.disjoint_left]; intro i hi h2
    simp only [mem_singleton] at hi; simp only [mem_Ico] at h2; omega
  have hsum : (∑ i ∈ Finset.range m, if P i then 2 ^ i else 0) =
      (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) +
      (if P t then 2 ^ t else 0) +
      (∑ i ∈ Finset.Ico (t + 1) m, if P i then 2 ^ i else 0) := by
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
  have hhi_dvd : 2 ^ (t + 1) ∣ ∑ i ∈ Finset.Ico (t + 1) m, if P i then 2 ^ i else 0 := by
    refine Finset.dvd_sum fun i hi => ?_
    split_ifs
    · exact Nat.pow_dvd_pow 2 (mem_Ico.mp hi).1
    · exact dvd_zero _
  obtain ⟨q, hq⟩ := hhi_dvd
  have hlo : (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) < 2 ^ t := sum_two_pow_lt P
  unfold bitOn
  rw [hpow, hsum, hq, pow_succ]
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  split_ifs with hPt
  · have hval : (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) + 2 ^ t + 2 ^ t * 2 * q =
        (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) + 2 ^ t * (1 + 2 * q) := by ring
    rw [hval, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
    simp [Nat.add_mul_mod_self_left, hPt]
  · have hval : (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) + 0 + 2 ^ t * 2 * q =
        (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) + 2 ^ t * (2 * q) := by ring
    rw [hval, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
    simp [hPt]

lemma bitOn_maskOf {m : ℕ} (hm : m ≤ 6) (S : Fin m → Finset (Fin 13)) (v : Fin 13) (t : Fin m) :
    bitOn (maskOf S v) t.1 = decide (v ∈ S t) := by
  rw [maskOf_eq_sum_two_pow hm]
  have hsum : (∑ i : Fin m, if v ∈ S i then 2 ^ i.1 else 0) =
      ∑ i ∈ Finset.range m, if h : i < m then (if v ∈ S ⟨i, h⟩ then 2 ^ i else 0) else 0 := by
    symm
    refine Finset.sum_bij (fun (i : ℕ) (hi : i ∈ Finset.range m) => (⟨i, mem_range.mp hi⟩ : Fin m))
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h)
      (fun j _ => ⟨j.1, mem_range.mpr j.2, rfl⟩) (fun i hi => by simp [mem_range.mp hi])
  have hsum2 : (∑ i ∈ Finset.range m, if h : i < m then (if v ∈ S ⟨i, h⟩ then 2 ^ i else 0) else 0) =
      ∑ i ∈ Finset.range m, if (∃ h : i < m, v ∈ S ⟨i, h⟩) then 2 ^ i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i < m <;> simp [h]
  rw [hsum, hsum2, bitOn_sum_two_pow m hm _ t.1 t.2]
  simp [t.2]

lemma exists_sorted_enum (U : Finset (Fin 13)) (f : Fin 13 → ℕ) :
    ∃ vs : Fin U.card → Fin 13, Function.Injective vs ∧ (∀ i, vs i ∈ U) ∧
      (∀ u ∈ U, ∃ i, vs i = u) ∧ (List.ofFn fun i => f (vs i)).Pairwise (· ≤ ·) := by
  let e0 : Fin U.card ≃ ↑U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  obtain ⟨p, hp⟩ := exists_monotone_perm U.card (fun i => f (e0 i).1)
  refine ⟨fun i => (e0 (p i)).1, ?_, fun i => (e0 (p i)).2, ?_, ?_⟩
  · intro i j hij; exact p.injective (e0.injective (Subtype.ext hij))
  · intro u hu; refine ⟨p.symm (e0.symm ⟨u, hu⟩), by simp⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hp ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (Fin.le_def.mpr (Nat.le_of_lt hij))

/-- Bijection between color classes containing `v` and blocks in `L3` containing `v` for a proper coloring of `L3`. -/
lemma card_colors_eq_d3 {k : ℕ} (L3 : Finset (Finset (Fin 13))) (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (v : Fin 13) :
    let S : Fin k → Finset (Fin 13) := fun c => (Finset.univ.filter fun A : ↑L3 => c3 A = c).biUnion (·.1)
    (Finset.univ.filter fun c : Fin k => v ∈ S c).card = (L3.filter fun b => v ∈ b).card := by
  intro S
  refine Finset.card_bij (fun (c : Fin k) (hc : c ∈ Finset.univ.filter fun c => v ∈ S c) =>
      ((mem_biUnion.mp (mem_filter.mp hc).2).choose).1) ?_ ?_ ?_
  · intro c hc
    have hspec := (mem_biUnion.mp (mem_filter.mp hc).2).choose_spec
    exact mem_filter.mpr ⟨((mem_biUnion.mp (mem_filter.mp hc).2).choose).2, hspec.2⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 := (mem_biUnion.mp (mem_filter.mp hc₁).2).choose_spec
    have h2 := (mem_biUnion.mp (mem_filter.mp hc₂).2).choose_spec
    have hAeq : (mem_biUnion.mp (mem_filter.mp hc₁).2).choose =
        (mem_biUnion.mp (mem_filter.mp hc₂).2).choose := Subtype.ext heq
    have hc1 := (mem_filter.mp h1.1).2
    have hc2 := (mem_filter.mp h2.1).2
    rw [hAeq] at hc1; exact hc1.symm.trans hc2
  · intro b hb
    obtain ⟨hbL3, hvb⟩ := mem_filter.mp hb
    let A : ↑L3 := ⟨b, hbL3⟩
    have hmemS : v ∈ S (c3 A) :=
      mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_univ A, rfl⟩, hvb⟩
    have hfilt : c3 A ∈ Finset.univ.filter (fun c : Fin k => v ∈ S c) :=
      mem_filter.mpr ⟨mem_univ _, hmemS⟩
    refine ⟨c3 A, hfilt, ?_⟩
    have hspec := (mem_biUnion.mp (mem_filter.mp hfilt).2).choose_spec
    set B := (mem_biUnion.mp (mem_filter.mp hfilt).2).choose
    by_contra hne
    have hAB : B ≠ A := fun h => hne (congrArg Subtype.val h)
    exact hc3 B A hAB ⟨v, mem_inter.mpr ⟨hspec.2, hvb⟩⟩ (mem_filter.mp hspec.1).2

/-- Size of a color class union under a proper coloring of `L3`. -/
lemma card_color_union_le {k : ℕ} (L3 : Finset (Finset (Fin 13))) (c3 : ↑L3 → Fin k)
    (c : Fin k) :
    ((Finset.univ.filter fun A : ↑L3 => c3 A = c).biUnion (·.1)).card ≤
      ∑ A ∈ Finset.univ.filter fun A : ↑L3 => c3 A = c, A.1.card :=
  Finset.card_biUnion_le

/-- Sum of `(4 - d3 v)` over `Fin 13` for `L3.card = 11` with one 4-block `b₁` is `18`. -/
lemma sum_deficit_H3 (L : Finset (Finset (Fin 13)))
    (hL3 : (L.filter fun b => 3 ≤ b.card).card = 11)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4) :
    ∑ v : Fin 13, (4 - ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card) = 18 := by
  have h := sum_deficit_n4_one L b₁ hb₁L hb₁4 hb3 hd4
  have hTcard : ((L.filter fun b => 3 ≤ b.card).erase b₁).card = 10 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hb₁L, by omega⟩), hL3]
  omega

lemma maskOf_eq_zero {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13)
    (h0 : Finset.univ.filter (fun c : Fin m => v ∈ S c) = ∅) : maskOf S v = 0 := by
  unfold maskOf; rw [← Finset.sum_filter, h0, Finset.sum_empty]

lemma maskOf_eq_pow2 {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13) (c : Fin m)
    (h1 : Finset.univ.filter (fun t : Fin m => v ∈ S t) = {c}) : maskOf S v = pow2 c.1 := by
  unfold maskOf; rw [← Finset.sum_filter, h1, Finset.sum_singleton]

lemma maskOf_eq_add_pow2 {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13) (c d : Fin m) (hcd : c ≠ d)
    (h2 : Finset.univ.filter (fun t : Fin m => v ∈ S t) = {c, d}) : maskOf S v = pow2 c.1 + pow2 d.1 := by
  unfold maskOf; rw [← Finset.sum_filter, h2, Finset.sum_pair hcd]

end E19H3SmallCases
end
section
open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallCases
namespace E19H3Case2AClose
lemma build_c7_perm (L L3 T : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L3 : b₁ ∈ L3)
    (hT_eq : T = L3.erase b₁) (hT3 : ∀ A ∈ T, A.card = 3)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card = if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T) (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (σ : Equiv.Perm (Fin 4)) :
    let Sraw : Fin 4 → Finset (Fin 13) := fun c =>
      (Finset.univ.filter fun A : ↑T => c3 A = ⟨c.1, by omega⟩).biUnion (·.1)
    let c7 : ↑L3 → Fin 7 := fun A =>
      if hAb : A.1 = b₁ then 6
      else
        let c := c3 ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩
        if hc4 : c.1 < 4 then ⟨(σ.symm ⟨c.1, hc4⟩).1, by omega⟩
        else ⟨c.1, by omega⟩
    let S : Fin 4 → Finset (Fin 13) := fun t =>
      (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).biUnion (·.1)
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B) ∧
    (∀ A : ↑L3, c7 A = 6 ↔ A.1 = b₁) ∧
    (∀ A : ↑L3, c7 A = 4 ↔ A.1 = t₄.1) ∧
    (∀ A : ↑L3, c7 A = 5 ↔ A.1 = t₅.1) ∧
    (∀ t : Fin 4, (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).card = 2) ∧
    (∀ t : Fin 4, S t = Sraw (σ t)) ∧
    ((Finset.univ.filter fun A : ↑L3 => c7 A = 4).biUnion (·.1) = t₄.1) ∧
    ((Finset.univ.filter fun A : ↑L3 => c7 A = 5).biUnion (·.1) = t₅.1) ∧
    (∀ c : Fin 6, ((Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1)).card ≤
      if c.1 < 4 then 6 else 3) ∧
    (∀ x y : Fin 4, x ≠ y → (S x ∩ S y).card ≤ 4) := by
  intro Sraw c7 S
  have hT_sub : T ⊆ L3 := hT_eq ▸ erase_subset b₁ L3
  have hne_b1 : ∀ A : ↑T, A.1 ≠ b₁ := fun A => (mem_erase.mp (show A.1 ∈ L3.erase b₁ from hT_eq ▸ A.2)).1
  have hc7_6 : ∀ A : ↑L3, c7 A = 6 ↔ A.1 = b₁ := fun A => by
    dsimp only [c7]; split_ifs with h1 h2
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · constructor
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; exact absurd h h1
    · constructor
      · intro h; have := congrArg Fin.val h; dsimp at this
        have := (c3 ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨h1, A.2⟩⟩).2; omega
      · intro h; exact absurd h h1
  have hc7_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B := by
    intro A B hne hint heq
    by_cases hAb : A.1 = b₁
    · have hBb : B.1 = b₁ := (hc7_6 B).mp (heq.symm.trans ((hc7_6 A).mpr hAb))
      exact hne (Subtype.ext (hAb.trans hBb.symm))
    · by_cases hBb : B.1 = b₁
      · exact hAb ((hc7_6 A).mp (heq.trans ((hc7_6 B).mpr hBb)))
      · let A' : ↑T := ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩
        let B' : ↑T := ⟨B.1, hT_eq.symm ▸ mem_erase.mpr ⟨hBb, B.2⟩⟩
        have hne' : A' ≠ B' := fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑T → Finset (Fin 13)) h))
        have hcne : c3 A' ≠ c3 B' := hc3 A' B' hne' hint
        dsimp only [c7] at heq
        rw [dif_neg hAb, dif_neg hBb] at heq
        split_ifs at heq with h1 h2 h2
        · have hv : σ.symm ⟨(c3 A').1, h1⟩ = σ.symm ⟨(c3 B').1, h2⟩ := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) heq)
          have := σ.symm.injective hv
          exact hcne (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) this))
        · have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; omega
        · have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; omega
        · exact hcne (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) heq))
  have hc7_4 : ∀ A : ↑L3, c7 A = 4 ↔ A.1 = t₄.1 := fun A => by
    constructor
    · intro h
      have hAb : A.1 ≠ b₁ := fun hb => by rw [(hc7_6 A).mpr hb] at h; exact absurd h (by decide)
      let A' : ↑T := ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩
      dsimp only [c7] at h; rw [dif_neg hAb] at h
      split_ifs at h with hc4
      · have := congrArg (Fin.val : Fin 7 → ℕ) h; dsimp at this; omega
      · have hc4' : c3 A' = 4 := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)
        have hcard1 : (Finset.univ.filter fun B : ↑T => c3 B = 4).card = 1 := by simpa using hsz 4
        obtain ⟨u, hu⟩ := card_eq_one.mp hcard1
        have hA'u : A' = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ _, hc4'⟩)
        have ht4u : t₄ = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ _, ht4c⟩)
        exact congrArg Subtype.val (hA'u.trans ht4u.symm)
    · intro h
      have hAb : A.1 ≠ b₁ := h ▸ hne_b1 t₄
      have hAeq : (⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩ : ↑T) = t₄ := Subtype.ext h
      simp only [c7, dif_neg hAb, hAeq, ht4c, dif_neg (by decide : ¬ (4 : Fin 6).1 < 4)]; rfl
  have hc7_5 : ∀ A : ↑L3, c7 A = 5 ↔ A.1 = t₅.1 := fun A => by
    constructor
    · intro h
      have hAb : A.1 ≠ b₁ := fun hb => by rw [(hc7_6 A).mpr hb] at h; exact absurd h (by decide)
      let A' : ↑T := ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩
      dsimp only [c7] at h; rw [dif_neg hAb] at h
      split_ifs at h with hc4
      · have := congrArg (Fin.val : Fin 7 → ℕ) h; dsimp at this; omega
      · have hc5' : c3 A' = 5 := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)
        have hcard1 : (Finset.univ.filter fun B : ↑T => c3 B = 5).card = 1 := by simpa using hsz 5
        obtain ⟨u, hu⟩ := card_eq_one.mp hcard1
        have hA'u : A' = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ _, hc5'⟩)
        have ht5u : t₅ = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ _, ht5c⟩)
        exact congrArg Subtype.val (hA'u.trans ht5u.symm)
    · intro h
      have hAb : A.1 ≠ b₁ := h ▸ hne_b1 t₅
      have hAeq : (⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩ : ↑T) = t₅ := Subtype.ext h
      simp only [c7, dif_neg hAb, hAeq, ht5c, dif_neg (by decide : ¬ (5 : Fin 6).1 < 4)]; rfl
  have hc7_fin4 : ∀ (A : ↑L3) (t : Fin 4), c7 A = ⟨t.1, by omega⟩ ↔
      ∃ hAb : A.1 ≠ b₁, c3 ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩ = ⟨(σ t).1, by omega⟩ := by
    intro A t
    constructor
    · intro h
      have hAb : A.1 ≠ b₁ := fun hb => by rw [(hc7_6 A).mpr hb] at h; have := congrArg (Fin.val : Fin 7 → ℕ) h; dsimp at this; omega
      refine ⟨hAb, ?_⟩
      dsimp only [c7] at h; rw [dif_neg hAb] at h
      split_ifs at h with hc4
      · have hv : σ.symm ⟨(c3 ⟨A.1, _⟩).1, hc4⟩ = t := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)
        have hσ := congrArg σ hv; rw [Equiv.apply_symm_apply] at hσ
        exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hσ)
      · have := congrArg (Fin.val : Fin 7 → ℕ) h; dsimp at this; omega
    · rintro ⟨hAb, hc⟩
      simp only [c7, dif_neg hAb, hc]
      rw [dif_pos (σ t).2]
      exact Fin.ext (by simp [Fin.eta])
  have hc7_sz4 : ∀ t : Fin 4, (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).card = 2 := by
    intro t
    have hbij : (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).card =
        (Finset.univ.filter fun A : ↑T => c3 A = ⟨(σ t).1, by omega⟩).card := by
      refine Finset.card_bij (fun A hA => ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨((hc7_fin4 A t).mp (mem_filter.mp hA).2).1, A.2⟩⟩) ?_ ?_ ?_
      · intro A hA; exact mem_filter.mpr ⟨mem_univ _, ((hc7_fin4 A t).mp (mem_filter.mp hA).2).2⟩
      · intro A₁ _ A₂ _ heq; exact Subtype.ext (congrArg (Subtype.val : ↑T → Finset (Fin 13)) heq)
      · intro B hB
        refine ⟨⟨B.1, hT_sub B.2⟩, mem_filter.mpr ⟨mem_univ _, (hc7_fin4 ⟨B.1, hT_sub B.2⟩ t).mpr ⟨hne_b1 B, (mem_filter.mp hB).2⟩⟩, Subtype.ext rfl⟩
    rw [hbij]; simpa [(σ t).2] using hsz ⟨(σ t).1, by omega⟩
  have hS_eq : ∀ t : Fin 4, S t = Sraw (σ t) := fun t => by
    ext v; simp only [S, Sraw, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, hc, hv⟩
      obtain ⟨hAb, hc3'⟩ := (hc7_fin4 A t).mp hc
      exact ⟨⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩, hc3', hv⟩
    · rintro ⟨B, hc3', hv⟩
      exact ⟨⟨B.1, hT_sub B.2⟩, (hc7_fin4 ⟨B.1, hT_sub B.2⟩ t).mpr ⟨hne_b1 B, hc3'⟩, hv⟩
  have hS4_eq : (Finset.univ.filter fun A : ↑L3 => c7 A = 4).biUnion (·.1) = t₄.1 := by
    ext v; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, h4, hv⟩; rwa [(hc7_4 A).mp h4] at hv
    · intro hv; exact ⟨⟨t₄.1, hT_sub t₄.2⟩, (hc7_4 _).mpr rfl, hv⟩
  have hS5_eq : (Finset.univ.filter fun A : ↑L3 => c7 A = 5).biUnion (·.1) = t₅.1 := by
    ext v; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, h5, hv⟩; rwa [(hc7_5 A).mp h5] at hv
    · intro hv; exact ⟨⟨t₅.1, hT_sub t₅.2⟩, (hc7_5 _).mpr rfl, hv⟩
  have hS7_sz : ∀ c : Fin 6, ((Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1)).card ≤
      if c.1 < 4 then 6 else 3 := fun c => by
    by_cases hc4 : c.1 < 4
    · rw [if_pos hc4]
      calc ((Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1)).card
          ≤ ∑ A ∈ Finset.univ.filter (fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩), A.1.card := card_biUnion_le
        _ ≤ ∑ _A ∈ Finset.univ.filter (fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩), 3 :=
            sum_le_sum fun A hA => by
              have hAb := ((hc7_fin4 A ⟨c.1, hc4⟩).mp (mem_filter.mp hA).2).1
              exact (hT3 A.1 (hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩)).le
        _ = 6 := by rw [sum_const, hc7_sz4 ⟨c.1, hc4⟩]; decide
    · rw [if_neg hc4]
      have h45 : c.1 = 4 ∨ c.1 = 5 := by have := c.2; omega
      rcases h45 with h4 | h5
      · have hfeq : (⟨c.1, by omega⟩ : Fin 7) = 4 := Fin.ext h4
        rw [hfeq, hS4_eq, hT3 t₄.1 t₄.2]
      · have hfeq : (⟨c.1, by omega⟩ : Fin 7) = 5 := Fin.ext h5
        rw [hfeq, hS5_eq, hT3 t₅.1 t₅.2]
  have hS_inter : ∀ x y : Fin 4, x ≠ y → (S x ∩ S y).card ≤ 4 := fun x y hxy => by
    let Fx := Finset.univ.filter fun A : ↑L3 => c7 A = ⟨x.1, by omega⟩
    let Fy := Finset.univ.filter fun A : ↑L3 => c7 A = ⟨y.1, by omega⟩
    have hsub : S x ∩ S y ⊆ (Fx ×ˢ Fy).biUnion fun p => p.1.1 ∩ p.2.1 := fun v hv => by
      obtain ⟨hvx, hvy⟩ := mem_inter.mp hv
      obtain ⟨Ax, hAx, hvAx⟩ := mem_biUnion.mp hvx
      obtain ⟨Ay, hAy, hvAy⟩ := mem_biUnion.mp hvy
      exact mem_biUnion.mpr ⟨(Ax, Ay), mem_product.mpr ⟨hAx, hAy⟩, mem_inter.mpr ⟨hvAx, hvAy⟩⟩
    calc (S x ∩ S y).card
        ≤ ∑ p ∈ Fx ×ˢ Fy, (p.1.1 ∩ p.2.1).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ Fx ×ˢ Fy, 1 := sum_le_sum fun p hp => by
          obtain ⟨h1, h2⟩ := mem_product.mp hp
          have hne : p.1.1 ≠ p.2.1 := fun heq => by
            have hp12 : p.1 = p.2 := Subtype.ext heq
            have hc1 := (mem_filter.mp h1).2; have hc2 := (mem_filter.mp h2).2
            rw [hp12] at hc1; rw [hc1] at hc2
            exact hxy (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hc2))
          have hL3_sub : L3 ⊆ L := fun a ha => (mem_filter.mp (show a ∈ L.filter fun b => 3 ≤ b.card from hL3_eq ▸ ha)).1
          exact hlin p.1.1 (hL3_sub p.1.2) p.2.1 (hL3_sub p.2.2) hne
      _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, card_product, hc7_sz4 x, hc7_sz4 y]
  exact ⟨hc7_prop, hc7_6, hc7_4, hc7_5, hc7_sz4, hS_eq, hS4_eq, hS5_eq, hS7_sz, hS_inter⟩


end E19H3Case2AClose
end
section
/- Incidence bounds for the Case 5 profile and its two low-degree partitions. -/

open Finset
open scoped Classical
open E19H3SmallCases

namespace E19H3Case5Incidence

theorem low_degree_budget (L : Finset (Finset (Fin 13)))
    (hcard : (L.filter fun a => 3 ≤ a.card).card = 11)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (h4 : ∀ v : Fin 13, ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ 4)
    (hW : 12 ≤ ((L.filter fun a => 3 ≤ a.card).biUnion id).card) :
    let d := fun v : Fin 13 => ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card
    let n1 := (b.filter fun v => d v = 1).card
    let n2 := (b.filter fun v => d v = 2).card
    let q0 := ((univ \ b).filter fun v => d v = 0).card
    let q1 := ((univ \ b).filter fun v => d v = 1).card
    n1 + n2 = (b.filter fun v => d v ≤ 2).card ∧
    n1 + n2 ≤ 4 ∧ q0 < 2 ∧ 4 * q0 + 3 * q1 ≤ 18 - 3 * n1 - 2 * n2 := by
  intro d n1 n2 q0 q1
  have hpos (v : Fin 13) (hv : v ∈ b) : 0 < d v :=
    card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hb, by omega⟩, hv⟩⟩
  have hu : (b.filter fun v => d v = 1) ∪ (b.filter fun v => d v = 2) =
      b.filter fun v => d v ≤ 2 := by
    ext v
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hv, hd⟩ | ⟨hv, hd⟩) <;> exact ⟨hv, by omega⟩
    · rintro ⟨hv, hd⟩
      have hp := hpos v hv
      have : d v = 1 ∨ d v = 2 := by omega
      exact this.elim (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩)
  have hdj : Disjoint (b.filter fun v => d v = 1) (b.filter fun v => d v = 2) :=
    disjoint_left.mpr fun _ ha he => by
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp he).2
      omega
  have heq : n1 + n2 = (b.filter fun v => d v ≤ 2).card := by
    rw [← hu, card_union_of_disjoint hdj]
  have hn : n1 + n2 ≤ 4 := heq.trans_le ((card_le_card (filter_subset _ _)).trans (le_of_eq hb4))
  have hdisj : Disjoint ((univ \ b).filter fun v => d v = 0)
      ((L.filter fun a => 3 ≤ a.card).biUnion id) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hw
    have hd : 0 < d v := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hva⟩⟩
    have := (mem_filter.mp hv).2
    omega
  have hq := card_le_card (subset_univ (((univ \ b).filter fun v => d v = 0) ∪
    ((L.filter fun a => 3 ≤ a.card).biUnion id)))
  rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hq
  have hq0 : q0 < 2 := by dsimp [q0]; omega
  refine ⟨heq, hn, hq0, ?_⟩
  have hsum := sum_deficit_H3 L hcard b hb hb4 hb3 h4
  have hb_budget :
      3 * n1 + 2 * n2 ≤ ∑ v ∈ b, (4 - d v) := by
    have hle := sum_le_sum_of_subset
      (f := fun v => 4 - d v) (show (b.filter fun v => d v = 1) ∪
        (b.filter fun v => d v = 2) ⊆ b from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [sum_union hdj,
      sum_congr rfl (fun v hv => show 4 - d v = 3 by have := (mem_filter.mp hv).2; omega),
      sum_congr rfl (fun v hv => show 4 - d v = 2 by have := (mem_filter.mp hv).2; omega),
      sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hle
    simpa only [n1, n2, Nat.mul_comm] using hle
  have hq_budget :
      4 * q0 + 3 * q1 ≤ ∑ v ∈ univ \ b, (4 - d v) := by
    have hj : Disjoint ((univ \ b).filter fun v => d v = 0)
        ((univ \ b).filter fun v => d v = 1) :=
      disjoint_left.mpr fun _ ha he => by
        have := (mem_filter.mp ha).2
        have := (mem_filter.mp he).2
        omega
    have hle := sum_le_sum_of_subset
      (f := fun v => 4 - d v) (show ((univ \ b).filter fun v => d v = 0) ∪
        ((univ \ b).filter fun v => d v = 1) ⊆ univ \ b from
          union_subset (filter_subset _ _) (filter_subset _ _))
    rw [sum_union hj,
      sum_congr rfl (fun v hv => show 4 - d v = 4 by have := (mem_filter.mp hv).2; omega),
      sum_congr rfl (fun v hv => show 4 - d v = 3 by have := (mem_filter.mp hv).2; omega),
      sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hle
    simpa only [q0, q1, Nat.mul_comm] using hle
  change (∑ v : Fin 13, (4 - d v)) = 18 at hsum
  have hsplit := sum_sdiff (subset_univ b) (f := fun v => 4 - d v)
  omega

theorem regular_color_count (L3 : Finset (Finset (Fin 13)))
    (c : ↑L3 → Fin 7) (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (b : Finset (Fin 13)) (v : Fin 13)
    (h6 : (univ.filter fun A : ↑L3 => c A = 6).biUnion (·.1) = b) :
    let S := fun t : Fin 7 => (univ.filter fun A : ↑L3 => c A = t).biUnion (·.1)
    (univ.filter fun t : Fin 6 => v ∈ S ⟨t.val, by omega⟩).card +
      (if v ∈ b then 1 else 0) = (L3.filter fun a => v ∈ a).card := by
  intro S
  let I := univ.filter fun t : Fin 7 => v ∈ S t
  let J := univ.filter fun t : Fin 6 => v ∈ S ⟨t.val, by omega⟩
  have hcard : I.card = (L3.filter fun a => v ∈ a).card := card_colors_eq_d3 L3 c hc v
  have hJ : J.card = (I.erase 6).card := by
    refine card_bij (fun t _ => (⟨t.val, by omega⟩ : Fin 7)) ?_ ?_ ?_
    · intro t ht
      refine mem_erase.mpr ⟨fun he => ?_, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩⟩
      have := congrArg Fin.val he
      have := t.isLt
      simp at *
      omega
    · intro x _ y _ he
      exact Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) he)
    · intro t ht
      obtain ⟨hne, hmem⟩ := mem_erase.mp ht
      have hlt : t.val < 6 := by
        have h := t.isLt
        have hn : t.val ≠ 6 := fun he => hne (Fin.ext he)
        omega
      exact ⟨⟨t.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hmem).2⟩, Fin.ext rfl⟩
  change J.card + (if v ∈ b then 1 else 0) = _
  have hmem6 : (6 : Fin 7) ∈ I ↔ v ∈ b := by
    change (6 : Fin 7) ∈ univ.filter (fun t => v ∈ S t) ↔ v ∈ b
    have hSb : S 6 = b := h6
    simp [hSb]
  rw [hJ, ← hcard]
  by_cases hv : v ∈ b
  · have hmem := hmem6.mpr hv
    rw [if_pos hv, card_erase_of_mem hmem]
    have := card_pos.mpr ⟨6, hmem⟩
    omega
  · rw [if_neg hv, add_zero, erase_eq_of_notMem (fun h => hv (hmem6.mp h))]

end E19H3Case5Incidence
end
section
/- Partition active Case 5 points by their location and unique regular color. -/

open Finset
open scoped Classical
open E19H3Case5Incidence

namespace E19H3Case5Buckets

private inductive Bucket where
  | nearOne
  | nearTwo (color : Fin 6)
  | farZero
  | farOne (color : Fin 6)
  deriving DecidableEq

private def bucketSet (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) : Bucket → Finset (Fin 13)
  | .nearOne => b.filter fun v => d v = 1
  | .nearTwo t => b.filter fun v => d v = 2 ∧ v ∈ S t
  | .farZero => (univ \ b).filter fun v => d v = 0
  | .farOne t => (univ \ b).filter fun v => d v = 1 ∧ v ∈ S t

theorem regular_membership_unique (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    {v : Fin 13}
    (hv : (v ∈ b ∧ d v = 2) ∨ (v ∉ b ∧ d v = 1)) :
    ∃! t, v ∈ S t := by
  have h := hd v
  have hcard : (univ.filter fun t : Fin 6 => v ∈ S t).card = 1 := by
    rcases hv with ⟨hb, hv⟩ | ⟨hb, hv⟩
    · simp only [if_pos hb, hv] at h
      omega
    · simpa only [if_neg hb, add_zero, hv] using h
  obtain ⟨t, ht⟩ := card_eq_one.mp hcard
  have hm : t ∈ univ.filter fun t : Fin 6 => v ∈ S t :=
    ht.symm ▸ mem_singleton_self t
  refine ⟨t, (mem_filter.mp hm).2, ?_⟩
  intro t' ht'
  exact mem_singleton.mp (ht ▸ mem_filter.mpr ⟨mem_univ t', ht'⟩)

theorem bucketSet_disjoint (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    Pairwise (fun a a' => Disjoint (bucketSet b d S a) (bucketSet b d S a')) := by
  intro a a' hne
  refine disjoint_left.mpr fun v hv hv' => ?_
  have hn (t t' : Fin 6) (h : (v ∈ b ∧ d v = 2) ∨ (v ∉ b ∧ d v = 1))
      (ht : v ∈ S t) (ht' : v ∈ S t') : t = t' := by
    obtain ⟨u, _, hu⟩ := regular_membership_unique b d S hd h
    exact (hu t ht).trans (hu t' ht').symm
  cases a <;> cases a' <;>
    simp only [bucketSet, mem_filter, mem_sdiff, mem_univ, true_and] at hv hv' <;>
    first
    | exact hne rfl
    | omega
    | exact hv.1 hv'.1
    | exact hv'.1 hv.1
    | skip
  case nearTwo.nearTwo t t' =>
    exact hne (congrArg Bucket.nearTwo (hn t t' (Or.inl ⟨hv.1, hv.2.1⟩) hv.2.2 hv'.2.2))
  case farOne.farOne t t' =>
    exact hne (congrArg Bucket.farOne (hn t t' (Or.inr ⟨hv.1, hv.2.1⟩) hv.2.2 hv'.2.2))

theorem has_bucket (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (hout : ∀ v, v ∉ b → d v ≠ 2) (v : Fin 13) (hv : d v ≤ 2) :
    ∃ a, v ∈ bucketSet b d S a := by
  by_cases hb : v ∈ b
  · have h := hd v
    rw [if_pos hb] at h
    rcases show d v = 1 ∨ d v = 2 by omega with h1 | h2
    · exact ⟨.nearOne, mem_filter.mpr ⟨hb, h1⟩⟩
    · obtain ⟨t, ht, _⟩ := regular_membership_unique b d S hd (Or.inl ⟨hb, h2⟩)
      exact ⟨.nearTwo t, mem_filter.mpr ⟨hb, h2, ht⟩⟩
  · have hn := hout v hb
    have hdj : v ∈ univ \ b := mem_sdiff.mpr ⟨mem_univ v, hb⟩
    rcases show d v = 0 ∨ d v = 1 by omega with h0 | h1
    · exact ⟨.farZero, mem_filter.mpr ⟨hdj, h0⟩⟩
    · obtain ⟨t, ht, _⟩ := regular_membership_unique b d S hd (Or.inr ⟨hb, h1⟩)
      exact ⟨.farOne t, mem_filter.mpr ⟨hdj, h1, ht⟩⟩

private def order : List Bucket :=
  [.nearOne, .nearTwo 4, .nearTwo 5, .nearTwo 0, .nearTwo 1, .nearTwo 2, .nearTwo 3,
   .farZero, .farOne 4, .farOne 5, .farOne 0, .farOne 1, .farOne 2, .farOne 3]

theorem mem_order (a : Bucket) : a ∈ order := by
  cases a with
  | nearOne | farZero => decide
  | nearTwo c | farOne c => fin_cases c <;> decide

private noncomputable def orderedPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) : List (Fin 13) :=
  order.flatMap (fun a => (bucketSet b d S a).toList)

theorem orderedPoints_nodup (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (orderedPoints b d S).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    exact nodup_toList _
  · have hnd : order.Nodup := by decide
    exact hnd.imp fun {a a'} hne v ha ha' =>
      disjoint_left.mp (bucketSet_disjoint b d S hd hne) (mem_toList.mp ha) (mem_toList.mp ha')

theorem mem_orderedPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (hout : ∀ v, v ∉ b → d v ≠ 2) (v : Fin 13) :
    v ∈ orderedPoints b d S ↔ d v ≤ 2 := by
  simp only [orderedPoints, List.mem_flatMap, mem_toList]
  constructor
  · rintro ⟨a, _, ha⟩
    cases a <;> simp only [bucketSet, mem_filter] at ha <;> omega
  · intro hv
    obtain ⟨a, ha⟩ := has_bucket b d S hd hout v hv
    exact ⟨a, mem_order a, ha⟩

end E19H3Case5Buckets
end
section
/- Relate the cardinalities of the active color buckets to the deficit budget. -/

open Finset
open scoped Classical
open E19H3Case5Buckets

namespace E19H3Case5Counts

private theorem color_partition (U : Finset (Fin 13)) (S : Fin 6 → Finset (Fin 13))
    (hunique : ∀ v ∈ U, ∃! t, v ∈ S t) :
    U.card = ∑ t : Fin 6, (U.filter fun v => v ∈ S t).card := by
  let I := fun t : Fin 6 => U.filter fun v => v ∈ S t
  have he : univ.biUnion I = U := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, I, mem_filter]
    constructor
    · rintro ⟨t, hv, _⟩
      exact hv
    · intro hv
      obtain ⟨t, ht, _⟩ := hunique v hv
      exact ⟨t, hv, ht⟩
  have hdj : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint I := by
    intro x _ y _ hne
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨u, _, hu⟩ := hunique v (mem_filter.mp hv).1
    exact hne ((hu x (mem_filter.mp hv).2).trans (hu y (mem_filter.mp hv').2).symm)
  calc
    U.card = (univ.biUnion I).card := congrArg card he.symm
    _ = ∑ t : Fin 6, (I t).card := card_biUnion hdj

theorem near_two_card (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (b.filter fun v => d v = 2).card = ∑ t : Fin 6, (bucketSet b d S (.nearTwo t)).card := by
  rw [color_partition _ S
    (fun v hv => regular_membership_unique b d S hd (Or.inl (mem_filter.mp hv)))]
  apply sum_congr rfl
  intro t _
  rw [filter_filter]
  rfl

theorem far_one_card (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    ((univ \ b).filter fun v => d v = 1).card =
      ∑ t : Fin 6, (bucketSet b d S (.farOne t)).card := by
  rw [color_partition _ S (fun v hv =>
    regular_membership_unique b d S hd (Or.inr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩))]
  apply sum_congr rfl
  intro t _
  rw [filter_filter]
  rfl

theorem near_one_two_length (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (order.take 7 |>.flatMap fun a => (bucketSet b d S a).toList).length =
      (b.filter fun v => d v = 1).card + (b.filter fun v => d v = 2).card := by
  rw [near_two_card b d S hd]
  simp [order, bucketSet, Fin.sum_univ_succ]
  omega

theorem ordered_points_length (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (orderedPoints b d S).length =
      (b.filter fun v => d v = 1).card + (b.filter fun v => d v = 2).card +
      ((univ \ b).filter fun v => d v = 0).card + ((univ \ b).filter fun v => d v = 1).card := by
  rw [near_two_card b d S hd, far_one_card b d S hd]
  simp [orderedPoints, order, bucketSet, Fin.sum_univ_succ]
  omega

end E19H3Case5Counts
end
section
/- Checked schedules for Case 5 when every point outside the four-set has degree other than two. -/

namespace E19H3Case5Schedules

open E19H3SmallTables

private abbrev Vertex := Nat × Nat × Nat

private def sortedColors (lo : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => ((List.range 4).drop lo).flatMap fun c =>
      (sortedColors c n).map (c :: ·)

private def vertices (nb1 nb4 nb5 hd0 m4 m5 b0 b1 b2 b3 : Nat) (colors : List Nat) :
    List Vertex :=
  let otherPairs := colors.map fun c => (7, 2 ^ c, 2)
  let onFour :=
    if 1 ≤ nb1 then
      (9, 0, 3) :: (List.replicate (nb1 - 1) (9, 0, 4) ++
        List.replicate nb4 (7, 16, 2) ++ List.replicate nb5 (7, 32, 2) ++ otherPairs)
    else if 1 ≤ nb4 then
      (7, 16, 1) :: (List.replicate nb5 (7, 32, 2) ++ otherPairs)
    else if 1 ≤ nb5 then
      (7, 32, 1) :: otherPairs
    else
      match colors with
      | c :: cs => (7, 2 ^ c, 1) :: (cs.map fun d => (7, 2 ^ d, 2))
      | [] => []
  onFour ++ List.replicate hd0 (12, 0, 6) ++
    List.replicate m4 (10, 16, 4) ++ List.replicate m5 (10, 32, 4) ++
    List.replicate b0 (10, 1, 4) ++ List.replicate b1 (10, 2, 4) ++
    List.replicate b2 (10, 4, 4) ++ List.replicate b3 (10, 8, 4)

private def profiles (nb1 nb2 : Nat) : List (List Vertex) := do
  let nb4 ← List.range (min 2 (nb2 + 1))
  let nb5 ← List.range (min 2 (nb2 - nb4 + 1))
  let hd0 ← List.range 2
  let m4 ← List.range 2
  let m5 ← List.range 2
  let budget := 18 - 3 * nb1 - 2 * nb2
  if budget < 4 * hd0 + 3 * (m4 + m5) then [] else do
    let nRest ← List.range ((budget - 4 * hd0 - 3 * (m4 + m5)) / 3 + 1)
    let b0 ← List.range (nRest + 1)
    let b1 ← (List.range (nRest - b0 + 1)).drop b0
    let b2 ← (List.range (nRest - b0 - b1 + 1)).drop b1
    let b3 := nRest - b0 - b1 - b2
    if b3 < b2 then [] else do
      let colors ← sortedColors 0 (nb2 - nb4 - nb5)
      if (List.range 4).any (fun c => 2 < colors.count c) then [] else
        pure (vertices nb1 nb4 nb5 hd0 m4 m5 b0 b1 b2 b3 colors)

private def decode : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => (x % 64) :: decode n (x / 64)

private def swapMask (m : Nat) : Nat :=
  m % 8 + 8 * ((m / 16) % 2) + 16 * ((m / 8) % 2) + 32 * ((m / 32) % 2)

private def checkProfile (p : List Vertex) (w : Nat) : Bool :=
  let masks := decode p.length (w / 2)
  if w % 2 = 0 then checkFast 6 6 6 6 6 3 3 p masks
  else checkFast 6 6 6 6 3 6 3 (p.map fun (d, f, n) => (d, swapMask f, n)) masks


private theorem mem_range_drop {lo n x : Nat} (hlo : lo ≤ x) (hhi : x < n) :
    x ∈ (List.range n).drop lo := by
  apply List.mem_drop_iff_getElem.mpr
  refine ⟨x - lo, by simp; omega, ?_⟩
  rw [List.getElem_range]
  omega

theorem sortedColors_complete (lo : Nat) (colors : List Nat)
    (hsorted : colors.Pairwise (· ≤ ·))
    (hbound : ∀ c ∈ colors, lo ≤ c ∧ c < 4) :
    colors ∈ sortedColors lo colors.length := by
  induction colors generalizing lo with
  | nil => simp [sortedColors]
  | cons c cs ih =>
    have hc := hbound c (List.mem_cons_self ..)
    rcases List.pairwise_cons.mp hsorted with ⟨hcs, hsorted'⟩
    simp only [List.length_cons, sortedColors, List.mem_flatMap, List.mem_map]
    refine ⟨c, mem_range_drop hc.1 hc.2, cs, ih c hsorted' ?_, rfl⟩
    intro d hd
    exact ⟨hcs d hd, (hbound d (List.mem_cons_of_mem c hd)).2⟩

theorem profiles_complete (nb1 nb2 nb4 nb5 hd0 m4 m5 b0 b1 b2 b3 : Nat)
    (colors : List Nat)
    (hnb4 : nb4 < 2) (hnb5 : nb5 < 2) (hnb : nb4 + nb5 ≤ nb2)
    (h0 : hd0 < 2) (hm4 : m4 < 2) (hm5 : m5 < 2)
    (hbudget : 4 * hd0 + 3 * (m4 + m5 + b0 + b1 + b2 + b3) ≤ 18 - 3 * nb1 - 2 * nb2)
    (hb01 : b0 ≤ b1) (hb12 : b1 ≤ b2) (hb23 : b2 ≤ b3)
    (hlen : colors.length = nb2 - nb4 - nb5)
    (hsorted : colors.Pairwise (· ≤ ·)) (hcolors : ∀ k ∈ colors, k < 4)
    (hcap : ∀ c < 4, colors.count c ≤ 2) :
    vertices nb1 nb4 nb5 hd0 m4 m5 b0 b1 b2 b3 colors ∈ profiles nb1 nb2 := by
  let n := b0 + b1 + b2 + b3
  let B := 18 - 3 * nb1 - 2 * nb2
  let used := 4 * hd0 + 3 * (m4 + m5)
  have hu : ¬ B < used := by dsimp [B, used]; omega
  have hrest : n < (B - used) / 3 + 1 := by dsimp [n, B, used]; omega
  have hb4r : nb4 < min 2 (nb2 + 1) := lt_min hnb4 (by omega)
  have hb5r : nb5 < min 2 (nb2 - nb4 + 1) := lt_min hnb5 (by omega)
  have hcs := sortedColors_complete 0 colors hsorted (fun c hc => ⟨Nat.zero_le c, hcolors c hc⟩)
  rw [hlen] at hcs
  have hn0 : b0 < n + 1 := by dsimp [n]; omega
  have hn1 : b1 < n - b0 + 1 := by dsimp [n]; omega
  have hn2 : b2 < n - b0 - b1 + 1 := by dsimp [n]; omega
  have hn3 : n - b0 - b1 - b2 = b3 := by dsimp [n]; omega
  have hcap' : (List.range 4).any (fun c => decide (2 < colors.count c)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨c, hc, hgt⟩ := List.any_eq_true.mp h
    have := hcap c (List.mem_range.mp hc)
    have := of_decide_eq_true hgt
    omega
  simp only [profiles, List.bind_eq_flatMap, List.mem_flatMap]
  refine ⟨nb4, List.mem_range.mpr hb4r, nb5, List.mem_range.mpr hb5r,
    hd0, List.mem_range.mpr h0, m4, List.mem_range.mpr hm4, m5, List.mem_range.mpr hm5, ?_⟩
  simp only [show ¬ 18 - 3 * nb1 - 2 * nb2 < 4 * hd0 + 3 * (m4 + m5) from hu,
    if_false, List.mem_flatMap]
  refine ⟨n, List.mem_range.mpr (by simpa only [B, used, Nat.sub_sub, Nat.add_assoc] using hrest), b0, List.mem_range.mpr hn0,
    b1, mem_range_drop hb01 hn1, b2, mem_range_drop hb12 hn2, ?_⟩
  have hn3' : ¬ b3 < b2 := by omega
  simp only [hn3, hn3', if_false, List.mem_flatMap]
  refine ⟨colors, hcs, ?_⟩
  simp [hcap']

open E19H3Proof

private theorem bitOn_swapMask_bounded :
    ∀ (m : Fin 64) (t : Fin 6),
      bitOn (swapMask m.val) t.val = bitOn m.val ((Equiv.swap (3 : Fin 6) 4) t).val := by
  decide +kernel

theorem bitOn_swapMask (m : ℕ) (hm : m < 64) (t : Fin 6) :
    bitOn (swapMask m) t.val = bitOn m ((Equiv.swap (3 : Fin 6) 4) t).val :=
  bitOn_swapMask_bounded ⟨m, hm⟩ t

end E19H3Case5Schedules
end
section
/- Turn a checked six-color pair schedule into a closure for the seven-color precover case. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallCases E19H3SmallTables

namespace E19H3Case5ScheduleBridge


/-- The available pair degree at a point, computed from its large blocks. -/
private noncomputable def available (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13)) (v : Fin 13) : ℕ :=
  12 - 2 * ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card -
    (if v ∈ b then 1 else 0)

private noncomputable def needed (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (s v : Fin 13) : ℕ :=
  available L b v - (if v ∈ b ∧ v ≠ s then 5 else 6)

theorem close_of_checked_schedule (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun a => 3 ≤ a.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun a' => (a ∩ a').Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c : ↑(L.filter fun a => 3 ≤ a.card) → Fin 7)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc6 : ∀ A, c A = 6 → A.1 = b)
    (P : Fin 6 ≃ Fin 6)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ A, A.1 ⊆ S (c A))
    (cols : Fin 6 → Fin 7)
    (hcols : ∀ t, (cols t).val = (P t).val)
    (sz : Fin 6 → ℕ) (hsz : ∀ t, (S (cols t)).card ≤ sz t)
    (s : Fin 13)
    {r : ℕ} (hr : r ≤ 8) (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (hneed : ∀ v, 0 < needed L b s v → ∃ i, vs i = v)
    (masks : Fin r → ℕ)
    (hmasks : ∀ i t, bitOn (masks i) t.val = true ↔ vs i ∈ S (cols t))
    (xs : List ℕ)
    (hchk : checkFast 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
      (List.ofFn fun i => (available L b (vs i),
        masks i, needed L b s (vs i))) xs = true) :
    False := by
  have hcols_inj : Function.Injective cols := fun a a' he =>
    P.injective (Fin.ext (by rw [← hcols a, ← hcols a', he]))
  let need := needed L b s
  let deg := fun i => available L b (vs i)
  obtain ⟨hneed_ok, hbit, hcnt⟩ := checkFast_sound (m := 6) (Or.inr rfl) hr sz
    (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5) rfl rfl rfl rfl rfl (fun _ => rfl)
    deg masks (fun i => need (vs i)) xs hchk
  have hdeg (v : Fin 13) := deg_eq_12_n4_one L hsize hlin hcov b hb hb4 hb3 v
  have hdeg_le (i : Fin r) : deg i +
      2 * ((L.filter fun a => 3 ≤ a.card).filter fun a => vs i ∈ a).card +
      (if vs i ∈ b then 1 else 0) ≤ 12 := by
    have h := hdeg (vs i)
    dsimp only [deg, available]
    split_ifs at h ⊢ <;> omega
  have hfree (i : Fin r) (t : Fin 6) (ht : bitOn (xs.getD i.val 0) t.val = true) :
      vs i ∉ S (cols t) := by
    intro hmem
    have hf := (hbit i t ht).1
    rw [(hmasks i t).mpr hmem] at hf
    contradiction
  obtain ⟨N, hsub, hmatch, havoid, hpdisj, hunused, hcover⟩ :=
    build_precover_of_bitmask_fin L hsize hlin hcov b hb hb4 hb3 S cols hcols_inj sz hsz
      need vs hinj hneed deg hdeg_le (fun i => xs.getD i.val 0)
      hfree hneed_ok (fun i t ht => (hbit i t ht).2) hcnt
  have h6 : N 6 = ∅ := hunused 6 fun t ht => by
    have hl := (P t).isLt
    have he := hcols t
    rw [ht] at he
    simp at he
    omega
  have hrem (v : Fin 13) :
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
        if v ∈ b ∧ v ≠ s then 5 else 6 := by
    have hp := hcover v
    have h12 := hdeg v
    have hsplit := card_sdiff_add_card_inter
      (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N)
    dsimp only [need, needed, available] at hp
    split_ifs at hp h12 ⊢ <;> omega
  refine close_of_k7_beta_precover L hsize hlin hcov b hb hb4 hb3 hMcore c hc hc6 N
    hsub hmatch (fun A e he => (havoid (c A) e he).symm.mono_left (hS A))
    hpdisj h6 s ?_ ?_
  · intro v _
    have hr' := hrem v
    split_ifs at hr' <;> omega
  · intro v _ hne hvb
    simpa only [if_pos (And.intro hvb hne)] using hrem v

end E19H3Case5ScheduleBridge
end
section
/- Compute the schedule rows of the ordered active points. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases E19H3Case5Buckets E19H3Case5Schedules

namespace E19H3Case5Rows

private noncomputable def baseRow (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) (v : Fin 13) : Vertex :=
  let av := 12 - 2 * d v - (if v ∈ b then 1 else 0)
  (av, maskOf S v, av - if v ∈ b then 5 else 6)

private def bucketRow : Bucket → Vertex
  | .nearOne => (9, 0, 4)
  | .nearTwo t => (7, 2 ^ t.val, 2)
  | .farZero => (12, 0, 6)
  | .farOne t => (10, 2 ^ t.val, 4)

private def lowerNeed (row : Vertex) : Vertex := (row.1, row.2.1, row.2.2 - 1)

theorem baseRow_of_bucket (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (a : Bucket) (v : Fin 13) (hv : v ∈ bucketSet b d S a) :
    baseRow b d S v = bucketRow a := by
  have hmask0 (hz : (univ.filter fun t : Fin 6 => v ∈ S t).card = 0) :
      maskOf S v = 0 := maskOf_eq_zero S v (card_eq_zero.mp hz)
  have hmask1 (t : Fin 6) (hv : (v ∈ b ∧ d v = 2) ∨ (v ∉ b ∧ d v = 1))
      (ht : v ∈ S t) : maskOf S v = 2 ^ t.val := by
    obtain ⟨u, hu, huniq⟩ := regular_membership_unique b d S hd hv
    have hut : u = t := (huniq t ht).symm
    have he : (univ.filter fun c : Fin 6 => v ∈ S c) = {t} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hc => (huniq c hc).trans hut, fun h => h ▸ ht⟩
    rw [maskOf_eq_pow2 S v t he, pow2_eq_two_pow t.val (by omega)]
  cases a with
  | nearOne =>
    obtain ⟨hb, h1⟩ := mem_filter.mp hv
    have hh := hd v
    rw [if_pos hb, h1] at hh
    simp [baseRow, bucketRow, hb, h1, hmask0 (by omega)]
  | nearTwo t =>
    obtain ⟨hb, h2, ht⟩ := mem_filter.mp hv
    simp [baseRow, bucketRow, hb, h2, hmask1 t (Or.inl ⟨hb, h2⟩) ht]
  | farZero =>
    obtain ⟨hn, h0⟩ := mem_filter.mp hv
    have hb := (mem_sdiff.mp hn).2
    have hh := hd v
    rw [if_neg hb, h0] at hh
    simp [baseRow, bucketRow, hb, h0, hmask0 (by omega)]
  | farOne t =>
    obtain ⟨hn, h1, ht⟩ := mem_filter.mp hv
    have hb := (mem_sdiff.mp hn).2
    simp [baseRow, bucketRow, hb, h1, hmask1 t (Or.inr ⟨hb, h1⟩) ht]

theorem ordered_baseRows (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (orderedPoints b d S).map (baseRow b d S) =
      order.flatMap (fun a => List.replicate (bucketSet b d S a).card (bucketRow a)) := by
  rw [orderedPoints, List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  rw [List.map_congr_left (g := fun _ => bucketRow a)
    (fun v hv => baseRow_of_bucket b d S hd a v (mem_toList.mp hv))]
  simp

theorem map_selected (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (s : Fin 13) (tail : List (Fin 13)) (hs : s ∈ b) (hnot : s ∉ tail) :
    (s :: tail).map (fun v =>
      let av := 12 - 2 * d v - (if v ∈ b then 1 else 0)
      (av, maskOf S v, av - if v ∈ b ∧ v ≠ s then 5 else 6)) =
      ((s :: tail).map (baseRow b d S)).modifyHead lowerNeed := by
  simp only [List.map_cons, List.modifyHead_cons]
  congr 1
  · simp [baseRow, lowerNeed, hs, Nat.sub_sub]
  · apply List.map_congr_left
    intro v hv
    have hne : v ≠ s := fun he => hnot (he ▸ hv)
    by_cases hvb : v ∈ b <;> simp [baseRow, hvb, hne]

theorem vertices_eq_lower_head (n1 n4 n5 z m4 m5 b0 b1 b2 b3 : ℕ) (cs : List ℕ)
    (h4 : n4 < 2) (h5 : n5 < 2) :
    vertices n1 n4 n5 z m4 m5 b0 b1 b2 b3 cs =
      (List.replicate n1 (9, 0, 4) ++ List.replicate n4 (7, 16, 2) ++
        List.replicate n5 (7, 32, 2) ++ cs.map (fun t => (7, 2 ^ t, 2))).modifyHead lowerNeed ++
      List.replicate z (12, 0, 6) ++ List.replicate m4 (10, 16, 4) ++
      List.replicate m5 (10, 32, 4) ++ List.replicate b0 (10, 1, 4) ++
      List.replicate b1 (10, 2, 4) ++ List.replicate b2 (10, 4, 4) ++
      List.replicate b3 (10, 8, 4) := by
  cases n1 with
  | succ n =>
    simp [vertices, lowerNeed, List.replicate_succ, List.append_assoc]
  | zero =>
    interval_cases n4 <;> interval_cases n5 <;> cases cs <;>
      simp [vertices, lowerNeed, List.replicate_succ, List.append_assoc]

end E19H3Case5Rows
end
section
/- Geometry constraints for the Case 5 schedules with outside degree-two points. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases

namespace E19H3Case5FarTwo

theorem two_regular_colors (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (v : Fin 13) (hb : v ∉ b) (hv : d v = 2) :
    ∃ a b : Fin 6, a < b ∧ (univ.filter fun t : Fin 6 => v ∈ S t) = {a,b} ∧
      maskOf S v = 2 ^ a.val + 2 ^ b.val := by
  have h : (univ.filter fun t : Fin 6 => v ∈ S t).card = 2 := by
    simpa only [if_neg hb, add_zero, hv] using hd v
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a,b,hlt,he,by
      rw [maskOf_eq_add_pow2 S v a b hab he, pow2_eq_two_pow a.val (by omega),
        pow2_eq_two_pow b.val (by omega)]⟩
  · have he' : (univ.filter fun t : Fin 6 => v ∈ S t) = {b,a} :=
      he.trans (pair_comm _ _)
    exact ⟨b,a,hgt,he',by
      rw [maskOf_eq_add_pow2 S v b a hab.symm he', pow2_eq_two_pow a.val (by omega),
        pow2_eq_two_pow b.val (by omega)]⟩

theorem support_intersection_bound {α β : Type*} [DecidableEq β]
    (F G : Finset α) (points : α → Finset β)
    (hlin : ∀ A ∈ F, ∀ B ∈ G, (points A ∩ points B).card ≤ 1) :
    (F.biUnion points ∩ G.biUnion points).card ≤ F.card * G.card := by
  have he : F.biUnion points ∩ G.biUnion points =
      F.biUnion (fun A => G.biUnion fun B => points A ∩ points B) := by
    ext v
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨⟨A,hA,hvA⟩, B,hB,hvB⟩
      exact ⟨A,hA,B,hB,hvA,hvB⟩
    · rintro ⟨A,hA,B,hB,hvA,hvB⟩
      exact ⟨⟨A,hA,hvA⟩, B,hB,hvB⟩
  rw [he]
  apply card_biUnion_le_card_mul
  intro A hA
  have h := card_biUnion_le_card_mul G (fun B => points A ∩ points B) 1 (hlin A hA)
  simpa only [mul_one] using h

theorem exact_color_supports (T : Finset (Finset (Fin 13))) (c : ↑T → Fin 6)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (htriple : ∀ A ∈ T, A.card = 3) (i : Fin 6)
    (hsz : (univ.filter fun A : ↑T => c A = i).card = if i.val < 4 then 2 else 1) :
    ((univ.filter fun A : ↑T => c A = i).biUnion (·.1)).card =
      if i.val < 4 then 6 else 3 := by
  let F := univ.filter fun A : ↑T => c A = i
  have hdj : (F : Set ↑T).PairwiseDisjoint (fun A : ↑T => A.1) := by
    intro A hA B hB hne
    apply disjoint_iff_inter_eq_empty.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro hi
    exact hc A B hne hi ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  change (F.biUnion (·.1)).card = _
  rw [card_biUnion hdj, sum_congr rfl (fun A _ => htriple A.1 A.2), sum_const, smul_eq_mul]
  change F.card = _ at hsz
  rw [hsz]
  split_ifs <;> decide


theorem color_pair_capacity (L T : Finset (Finset (Fin 13))) (hT : T ⊆ L)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (c : ↑T → Fin 6) (i j : Fin 6) (hij : i ≠ j)
    (hsz : ∀ k : Fin 6, (univ.filter fun A : ↑T => c A = k).card = if k.val < 4 then 2 else 1) :
    let support := fun k : Fin 6 => (univ.filter fun A : ↑T => c A = k).biUnion (·.1)
    (support i ∩ support j).card ≤
      (if i.val < 4 then 2 else 1) * (if j.val < 4 then 2 else 1) := by
  intro support
  let F := univ.filter fun A : ↑T => c A = i
  let G := univ.filter fun A : ↑T => c A = j
  have hc := support_intersection_bound F G Subtype.val (by
    intro A ha B hb
    apply hlin A.1 (hT A.2) B.1 (hT B.2)
    intro he
    have hAB : A = B := Subtype.ext he
    exact hij (((mem_filter.mp ha).2).symm.trans (hAB ▸ (mem_filter.mp hb).2)))
  change (support i ∩ support j).card ≤ F.card * G.card at hc
  rw [hsz i, hsz j] at hc
  exact hc

private theorem deficit_by_degree (U : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (h4 : ∀ v, d v ≤ 4) :
    (∑ v ∈ U, (4 - d v)) = 4 * (U.filter fun v => d v = 0).card +
      3 * (U.filter fun v => d v = 1).card + 2 * (U.filter fun v => d v = 2).card +
      (U.filter fun v => d v = 3).card := by
  have hmaps (v : Fin 13) (_ : v ∈ U) : d v ∈ range 5 := mem_range.mpr (Nat.lt_succ_of_le (h4 v))
  have h := (sum_fiberwise_of_maps_to' hmaps (fun j => 4 - j)).symm
  simpa [Finset.sum_range_succ, Finset.sum_const, smul_eq_mul, Nat.mul_comm] using h

theorem exact_deficit_budget (L : Finset (Finset (Fin 13)))
    (hcard : (L.filter fun a => 3 ≤ a.card).card = 11)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (h4 : ∀ v : Fin 13, ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ 4) :
    let d := fun v : Fin 13 => ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card
    let n := fun k => (b.filter fun v => d v = k).card
    let q := fun k => ((univ \ b).filter fun v => d v = k).card
    3 * n 1 + 2 * n 2 + 4 * q 0 + 3 * q 1 + 2 * q 2 + (n 3 + q 3) = 18 := by
  intro d n q
  have h0 : b.filter (fun v => d v = 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv, heq⟩ := mem_filter.mp hv
    have hpos : 0 < d v := card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hb, by omega⟩, hv⟩⟩
    omega
  have hi := deficit_by_degree b d h4
  have ho := deficit_by_degree (univ \ b) d h4
  have hsplit := sum_sdiff (subset_univ b) (f := fun v => 4 - d v)
  have htotal : (∑ v : Fin 13, (4 - d v)) = 18 := sum_deficit_H3 L hcard b hb hb4 hb3 h4
  rw [ho, hi, h0, card_empty, mul_zero, zero_add, htotal] at hsplit
  change 4 * q 0 + 3 * q 1 + 2 * q 2 + q 3 + (3 * n 1 + 2 * n 2 + n 3) = 18 at hsplit
  omega


open E19H3Case5Buckets E19H3Case5Rows

private noncomputable def farTwoPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) : List (Fin 13) :=
  (((univ \ b).filter fun v => d v = 2).toList).mergeSort (fun v w => decide (maskOf S v ≤ maskOf S w))

theorem mem_farTwoPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) (v : Fin 13) :
    v ∈ farTwoPoints b d S ↔ v ∉ b ∧ d v = 2 := by
  simp [farTwoPoints, List.mem_mergeSort]

private noncomputable def activePoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) : List (Fin 13) :=
  orderedPoints b d S ++ farTwoPoints b d S

theorem activePoints_nodup (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (activePoints b d S).Nodup := by
  have hfar : (farTwoPoints b d S).Nodup := (nodup_toList _).mergeSort
  refine List.nodup_append.mpr ⟨orderedPoints_nodup b d S hd, hfar, ?_⟩
  intro v hnear w hfar hEq
  subst w
  obtain ⟨hb, hdv⟩ := (mem_farTwoPoints b d S v).mp hfar
  simp only [orderedPoints, List.mem_flatMap, mem_toList] at hnear
  obtain ⟨a, _, ha⟩ := hnear
  cases a <;> simp only [bucketSet, mem_filter] at ha
  · exact hb ha.1
  · exact hb ha.1
  · omega
  · omega

theorem mem_activePoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (v : Fin 13) : v ∈ activePoints b d S ↔ d v ≤ 2 := by
  simp only [activePoints, List.mem_append, mem_farTwoPoints]
  constructor
  · rintro (hnear | ⟨_, heq⟩)
    · simp only [orderedPoints, List.mem_flatMap, mem_toList] at hnear
      obtain ⟨a, _, ha⟩ := hnear
      cases a <;> simp only [bucketSet, mem_filter] at ha <;> omega
    · omega
  · intro hv
    by_cases hfar : v ∉ b ∧ d v = 2
    · exact Or.inr hfar
    · apply Or.inl
      have hmem (a : Bucket) (ha : v ∈ bucketSet b d S a) : v ∈ orderedPoints b d S :=
        List.mem_flatMap.mpr ⟨a, mem_order a, mem_toList.mpr ha⟩
      by_cases hb : v ∈ b
      · have hpos := hd v
        rw [if_pos hb] at hpos
        rcases show d v = 1 ∨ d v = 2 by omega with h1 | h2
        · exact hmem .nearOne (mem_filter.mpr ⟨hb, h1⟩)
        · obtain ⟨t, ht, _⟩ := regular_membership_unique b d S hd (Or.inl ⟨hb, h2⟩)
          exact hmem (.nearTwo t) (mem_filter.mpr ⟨hb, h2, ht⟩)
      · have hout := mem_sdiff.mpr ⟨mem_univ v, hb⟩
        have hne : d v ≠ 2 := fun he => hfar ⟨hb, he⟩
        rcases show d v = 0 ∨ d v = 1 by omega with h0 | h1
        · exact hmem .farZero (mem_filter.mpr ⟨hout, h0⟩)
        · obtain ⟨t, ht, _⟩ := regular_membership_unique b d S hd (Or.inr ⟨hb, h1⟩)
          exact hmem (.farOne t) (mem_filter.mpr ⟨hout, h1, ht⟩)

theorem map_farTwoPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) :
    (farTwoPoints b d S).map (baseRow b d S) =
      (farTwoPoints b d S).map (fun v => (8, maskOf S v, 2)) := by
  apply List.map_congr_left
  intro v hv
  obtain ⟨hb, heq⟩ := (mem_farTwoPoints b d S v).mp hv
  simp [baseRow, hb, heq]


theorem low_degree_color_capacity (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) (t : Fin 6) :
    (bucketSet b d S (.nearTwo t)).card + (bucketSet b d S (.farOne t)).card +
      ((S t \ b).filter fun v => d v = 2).card ≤ (S t).card := by
  let a := bucketSet b d S (.nearTwo t)
  let o := bucketSet b d S (.farOne t)
  let q := (S t \ b).filter fun v => d v = 2
  have ha (v : Fin 13) (hv : v ∈ a) : v ∈ b ∧ v ∈ S t :=
    ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
  have ho (v : Fin 13) (hv : v ∈ o) : v ∉ b ∧ d v = 1 ∧ v ∈ S t :=
    ⟨(mem_sdiff.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩
  have hq (v : Fin 13) (hv : v ∈ q) : v ∈ S t ∧ v ∉ b ∧ d v = 2 :=
    ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1, (mem_sdiff.mp (mem_filter.mp hv).1).2,
      (mem_filter.mp hv).2⟩
  have hao : Disjoint a o := disjoint_left.mpr fun v hva hvo => (ho v hvo).1 (ha v hva).1
  have hqao : Disjoint (a ∪ o) q := by
    refine disjoint_left.mpr fun v hv hqv => ?_
    rcases mem_union.mp hv with hva | hvo
    · exact (hq v hqv).2.1 (ha v hva).1
    · have := (ho v hvo).2.1
      have := (hq v hqv).2.2
      omega
  have hsub : (a ∪ o) ∪ q ⊆ S t :=
    union_subset (union_subset (fun v hv => (ha v hv).2) (fun v hv => (ho v hv).2.2))
      (fun v hv => (hq v hv).1)
  have h := card_le_card hsub
  rwa [card_union_of_disjoint hqao, card_union_of_disjoint hao] at h

end E19H3Case5FarTwo
end
section
/- Checked schedules for four degree-one points on the four-set and one degree-two point outside. -/

open E19H3Case5Schedules E19H3SmallCases E19H3SmallTables

namespace E19H3Case5TightOne

private def swapSingletonMasks (m : Nat) : Nat :=
  m % 16 + 16 * ((m / 32) % 2) + 32 * ((m / 16) % 2)

private def nearRows : List Vertex := [(9, 0, 3), (9, 0, 4), (9, 0, 4), (9, 0, 4)]

private def farOtherRows : List (List Vertex) :=
  [[], [(12, 0, 6)], [(10, 1, 4)], [(10, 2, 4)], [(10, 4, 4)], [(10, 8, 4)],
   [(10, 16, 4)], [(10, 32, 4)]]

private def farTwoMasks : List Nat := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

theorem two_color_mask_mem :
    ∀ a b : Fin 6, a < b → 2 ^ a.val + 2 ^ b.val ∈ farTwoMasks := by decide +kernel

theorem single_color_row_mem :
    ∀ a : Fin 6, [(10, 2 ^ a.val, 4)] ∈ farOtherRows := by decide +kernel

end E19H3Case5TightOne
end
section
/- Profiles with one outside degree-two point satisfying the color support capacities. -/

open E19H3Case5Schedules E19H3SmallCases E19H3SmallTables E19H3Case5TightOne

namespace E19H3Case5OneProfiles

private def outsideDeficit (nearCount : Nat) (p : List Vertex) : Nat :=
  ((p.drop nearCount).map fun (av, _, _) => (av - 4) / 2).sum

private def fitsSupport (p : List Vertex) : Bool :=
  (List.range 6).all fun c =>
    Nat.ble (p.countP fun (_, m, _) => bOn m c) (if c < 4 then 6 else 3)

private def profilesOne (n1 n2 : Nat) : List (List Vertex) :=
  (E19H3Case5Schedules.profiles n1 n2).flatMap fun p =>
    if 2 + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      (farTwoMasks.map fun m => p ++ [(8, m, 2)]).filter fitsSupport
    else []

theorem mem_profilesOne (n1 n2 : Nat) (p : List Vertex) (m : Nat)
    (hp : p ∈ E19H3Case5Schedules.profiles n1 n2)
    (hd : 2 + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2)
    (hm : m ∈ farTwoMasks) (hfit : fitsSupport (p ++ [(8, m, 2)]) = true) :
    p ++ [(8, m, 2)] ∈ profilesOne n1 n2 := by
  refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
  rw [if_pos hd]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m, hm, rfl⟩, hfit⟩


private def swapFirstPairMasks (m : Nat) : Nat :=
  m - m % 4 + 2 * (m % 2) + (m / 2) % 2

private def checkOneSchedule (p : List Vertex) (w : Nat) : Bool :=
  let permuteMask := if w % 3 = 1 then swapFirstPairMasks
    else if w % 3 = 2 then swapSingletonMasks else id
  checkFast 6 6 6 6 6 3 3
    (p.map fun (d, f, n) => (d, permuteMask f, n))
    (decode p.length (w / 3))

end E19H3Case5OneProfiles
end
section
/- Extend the Case 5 profile enumeration to several outside degree-two points. -/

open E19H3SmallTables E19H3Case5Schedules E19H3Case5TightOne E19H3Case5OneProfiles

namespace E19H3Case5ManyProfiles

private def orderedMasks (minMask : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | count + 1 =>
    (farTwoMasks.filter fun m => minMask ≤ m).flatMap fun m =>
      (orderedMasks m count).map (m :: ·)

theorem mem_orderedMasks (ms : List Nat) (minMask : Nat)
    (hmem : ∀ m ∈ ms, m ∈ farTwoMasks)
    (hmin : ∀ m ∈ ms, minMask ≤ m)
    (horder : ms.Pairwise (· ≤ ·)) : ms ∈ orderedMasks minMask ms.length := by
  induction ms generalizing minMask with
  | nil => simp [orderedMasks]
  | cons m tail ih =>
    obtain ⟨hle, htail⟩ := List.pairwise_cons.mp horder
    apply List.mem_flatMap.mpr
    refine ⟨m, List.mem_filter.mpr ⟨hmem m (by simp), ?_⟩, ?_⟩
    · simpa using hmin m (by simp)
    · exact List.mem_map.mpr ⟨tail, ih m (fun n hn => hmem n (List.mem_cons_of_mem _ hn)) hle htail, rfl⟩

private def profilesMany (n1 n2 count : Nat) : List (List Vertex) :=
  (E19H3Case5Schedules.profiles n1 n2).flatMap fun p =>
    if 2 * count + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      ((orderedMasks 0 count).map fun ms => p ++ ms.map (fun m => (8, m, 2))).filter fitsSupport
    else []

theorem mem_profilesMany (n1 n2 count : Nat) (p : List Vertex) (ms : List Nat)
    (hp : p ∈ E19H3Case5Schedules.profiles n1 n2)
    (hd : 2 * count + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2)
    (hm : ms ∈ orderedMasks 0 count)
    (hfit : fitsSupport (p ++ ms.map (fun m => (8, m, 2))) = true) :
    p ++ ms.map (fun m => (8, m, 2)) ∈ profilesMany n1 n2 count := by
  refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
  rw [if_pos hd]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ms, hm, rfl⟩, hfit⟩

end E19H3Case5ManyProfiles
end
section
/- Realize a bounded Case 5 schedule profile as an enumeration of actual points. -/

open Finset
open scoped Classical
open E19H3Case5FarTwo E19H3Case5OneProfiles E19H3Case5TightOne E19H3SmallTables E19H3Proof
open E19H3SmallCases E19H3Case5Buckets E19H3Case5Schedules E19H3Case5Rows E19H3Case5Counts

open E19H3Case5ManyProfiles

namespace E19H3Case5ManyRealize

theorem realize (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (S : Fin 6 → Finset (Fin 13))
    (d : Fin 13 → ℕ) (hd_eq : d = fun v => ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card)
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (hsupport : ∀ t : Fin 6, (S t).card ≤ if t.val < 4 then 6 else 3)
    (hlo : 2 ≤ (b.filter fun v => d v = 1).card + (b.filter fun v => d v = 2).card)
    (hzero : ((univ \ b).filter fun v => d v = 0).card < 2)
    (hbudget : 2 * ((univ \ b).filter fun v => d v = 2).card + 4 * ((univ \ b).filter fun v => d v = 0).card +
      3 * ((univ \ b).filter fun v => d v = 1).card ≤
      18 - 3 * (b.filter fun v => d v = 1).card - 2 * (b.filter fun v => d v = 2).card)
    (hnear : ∀ t : Fin 6, (bucketSet b d S (.nearTwo t)).card ≤ if t.val < 4 then 2 else 1)
    (hfar : ∀ t : Fin 6, 4 ≤ t.val → (bucketSet b d S (.farOne t)).card ≤ 1)
    (hmono : ∀ i j : Fin 6, i.val < 4 → j.val < 4 → i ≤ j →
      (bucketSet b d S (.farOne i)).card ≤ (bucketSet b d S (.farOne j)).card) :
    ∃ (s : Fin 13) (r : ℕ) (vs : Fin r → Fin 13),
      Function.Injective vs ∧
      (∀ v, 0 < E19H3Case5ScheduleBridge.needed L b s v → ∃ i, vs i = v) ∧
      (List.ofFn fun i => (E19H3Case5ScheduleBridge.available L b (vs i),
        maskOf S (vs i), E19H3Case5ScheduleBridge.needed L b s (vs i))) ∈
        profilesMany (b.filter fun v => d v = 1).card (b.filter fun v => d v = 2).card
          ((univ \ b).filter fun v => d v = 2).card := by
  let n1 := (b.filter fun v => d v = 1).card
  let n2 := (b.filter fun v => d v = 2).card
  let q2 := ((univ \ b).filter fun v => d v = 2).card
  let z := ((univ \ b).filter fun v => d v = 0).card
  let near (t : Fin 6) := (bucketSet b d S (.nearTwo t)).card
  let far (t : Fin 6) := (bucketSet b d S (.farOne t)).card
  let cs : List ℕ := List.replicate (near 0) 0 ++ List.replicate (near 1) 1 ++
    List.replicate (near 2) 2 ++ List.replicate (near 3) 3
  have hlen : cs.length = n2 - near 4 - near 5 := by
    have hn := near_two_card b d S hd
    change n2 = ∑ t : Fin 6, near t at hn
    simp [Fin.sum_univ_succ] at hn
    simp only [cs, List.length_append, List.length_replicate]
    omega
  have hnear4 : near 4 < 2 := by have := hnear 4; norm_num at this; exact Nat.lt_succ_of_le this
  have hnear5 : near 5 < 2 := by have := hnear 5; norm_num at this; exact Nat.lt_succ_of_le this
  have hnear45 : near 4 + near 5 ≤ n2 := by
    have hn := near_two_card b d S hd
    change n2 = ∑ t : Fin 6, near t at hn
    simp [Fin.sum_univ_succ] at hn
    omega
  have hfar4 : far 4 < 2 := Nat.lt_succ_of_le (hfar 4 (by decide))
  have hfar5 : far 5 < 2 := Nat.lt_succ_of_le (hfar 5 (by decide))
  have hsum := far_one_card b d S hd
  change ((univ \ b).filter fun v => d v = 1).card = ∑ t : Fin 6, far t at hsum
  simp [Fin.sum_univ_succ] at hsum
  have hbud : 4 * z + 3 * (far 4 + far 5 + far 0 + far 1 + far 2 + far 3) ≤
      18 - 3 * n1 - 2 * n2 := by
    change 2 * q2 + 4 * z + 3 * ((univ \ b).filter fun v => d v = 1).card ≤ 18 - 3 * n1 - 2 * n2 at hbudget
    omega
  have hsorted : cs.Pairwise (· ≤ ·) := by
    simp [cs, List.pairwise_append, List.mem_replicate] <;> omega
  have hmem (i : ℕ) (hi : i ∈ cs) : i < 4 := by
    simp [cs, List.mem_replicate] at hi
    omega
  have hcap (i : ℕ) (hi : i < 4) : cs.count i ≤ 2 := by
    interval_cases i
    all_goals
      simp [cs, List.count_append, List.count_replicate]
      first
      | exact hnear 0
      | exact hnear 1
      | exact hnear 2
      | exact hnear 3
  let nearPts := (order.take 7).flatMap fun a => (bucketSet b d S a).toList
  let farPts := (order.drop 7).flatMap fun a => (bucketSet b d S a).toList
  let pts := orderedPoints b d S
  have hpts : pts = nearPts ++ farPts := by
    dsimp [pts, orderedPoints, nearPts, farPts]
    rw [← List.flatMap_append, List.take_append_drop]
  have hnpts : nearPts.length = n1 + n2 := near_one_two_length b d S hd
  have hnne : nearPts ≠ [] := by
    intro h
    rw [h] at hnpts
    change 2 ≤ n1+n2 at hlo
    simp at hnpts
    omega
  obtain ⟨s, next, hs⟩ := List.exists_cons_of_ne_nil hnne
  have hsb : s ∈ b := by
    have hm : s ∈ nearPts := by rw [hs]; simp
    obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp hm
    simp [order] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (mem_filter.mp (mem_toList.mp hv)).1
  have hpts' : pts = s :: (next ++ farPts) := by simp [hpts, hs]
  have hnd : pts.Nodup := orderedPoints_nodup b d S hd
  have hnot : s ∉ next ++ farPts := by
    rw [hpts'] at hnd
    exact (List.nodup_cons.mp hnd).1

  let far2 := farTwoPoints b d S
  let ms := far2.map (maskOf S)
  have hlenFar2 : far2.length = q2 := by simp [far2, farTwoPoints, q2]
  have hsortedFar2 : ms.Pairwise (· ≤ ·) := by
    have he := List.pairwise_mergeSort
      (le := fun v w : Fin 13 => decide (maskOf S v ≤ maskOf S w))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by simpa using (le_total (maskOf S a) (maskOf S b)))
      (((univ \ b).filter fun v => d v = 2).toList)
    simpa [ms, far2, farTwoPoints, List.pairwise_map] using he
  have hM (m : ℕ) (hm : m ∈ ms) : m ∈ farTwoMasks := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hvb, hvd⟩ := (mem_farTwoPoints b d S v).mp hv
    obtain ⟨a, t, hat, _, hmask⟩ := two_regular_colors b d S hd v hvb hvd
    rw [hmask]
    exact two_color_mask_mem a t hat
  have hordered : ms ∈ orderedMasks 0 q2 := by
    have hm := mem_orderedMasks ms 0 hM (fun m _ => Nat.zero_le m) hsortedFar2
    have hlenMs : ms.length = q2 := by simpa only [ms, List.length_map] using hlenFar2
    simpa only [hlenMs] using hm
  let full := activePoints b d S
  have hfullNodup : full.Nodup := activePoints_nodup b d S hd
  let r := full.length
  let vs : Fin r → Fin 13 := full.get
  refine ⟨s, r, vs, List.nodup_iff_injective_get.mp hfullNodup, ?_, ?_⟩
  · intro v hv
    have hvd : d v ≤ 2 := by
      dsimp only [E19H3Case5ScheduleBridge.needed, E19H3Case5ScheduleBridge.available] at hv
      rw [← show d v = _ from congrFun hd_eq v] at hv
      by_cases h : v ∈ b ∧ v ≠ s
      · rw [if_pos h, if_pos h.1] at hv
        omega
      · rw [if_neg h] at hv
        omega
    have hvp : v ∈ full := (mem_activePoints b d S hd v).mpr hvd
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hvp
    exact ⟨⟨j, hj⟩, he⟩
  · have hnearRows : nearPts.map (baseRow b d S) =
        List.replicate n1 (9, 0, 4) ++ List.replicate (near 4) (7, 16, 2) ++
        List.replicate (near 5) (7, 32, 2) ++ cs.map (fun t => (7, 2 ^ t, 2)) := by
      have hreplace : ∀ a,
          ((bucketSet b d S a).toList.map (baseRow b d S)) =
            List.replicate (bucketSet b d S a).card (bucketRow a) := by
        intro a
        rw [List.map_congr_left (g := fun _ => bucketRow a)
          (fun v hv => baseRow_of_bucket b d S hd a v (mem_toList.mp hv))]
        simp
      simp [nearPts, order, hreplace, cs, near, n1, bucketRow, List.map_replicate,
        List.append_assoc] <;> rfl
    have hfarRows : farPts.map (baseRow b d S) =
        List.replicate z (12, 0, 6) ++ List.replicate (far 4) (10, 16, 4) ++
        List.replicate (far 5) (10, 32, 4) ++ List.replicate (far 0) (10, 1, 4) ++
        List.replicate (far 1) (10, 2, 4) ++ List.replicate (far 2) (10, 4, 4) ++
        List.replicate (far 3) (10, 8, 4) := by
      have hreplace : ∀ a,
          ((bucketSet b d S a).toList.map (baseRow b d S)) =
            List.replicate (bucketSet b d S a).card (bucketRow a) := by
        intro a
        rw [List.map_congr_left (g := fun _ => bucketRow a)
          (fun v hv => baseRow_of_bucket b d S hd a v (mem_toList.mp hv))]
        simp
      simp [farPts, order, hreplace, far, z, bucketRow, List.append_assoc] <;> rfl
    have hmod :
        (pts.map (baseRow b d S)).modifyHead lowerNeed =
          (nearPts.map (baseRow b d S)).modifyHead lowerNeed ++ farPts.map (baseRow b d S) := by
      simp [hpts, hs]
    let f (v : Fin 13) := (E19H3Case5ScheduleBridge.available L b v, maskOf S v,
      E19H3Case5ScheduleBridge.needed L b s v)
    let p := vertices n1 (near 4) (near 5) z (far 4) (far 5) (far 0) (far 1) (far 2) (far 3) cs
    have hshape : pts.map f = p := by
      have hf : f = fun v =>
          let av := 12 - 2 * d v - (if v ∈ b then 1 else 0)
          (av, maskOf S v, av - if v ∈ b ∧ v ≠ s then 5 else 6) := by
        funext v
        dsimp only [f, E19H3Case5ScheduleBridge.available, E19H3Case5ScheduleBridge.needed]
        rw [congrFun hd_eq v]
      rw [hf]
      unfold p
      rw [hpts', map_selected b d S s _ hsb hnot, ← hpts', hmod, hnearRows, hfarRows,
        vertices_eq_lower_head _ _ _ _ _ _ _ _ _ _ _ hnear4 hnear5]
      simp only [List.append_assoc]
    have hp : p ∈ E19H3Case5Schedules.profiles n1 n2 := by
      exact profiles_complete n1 n2 (near 4) (near 5) z (far 4) (far 5) (far 0) (far 1)
        (far 2) (far 3) cs hnear4 hnear5 hnear45 hzero hfar4 hfar5 hbud
        (hmono 0 1 (by decide) (by decide) (by decide))
        (hmono 1 2 (by decide) (by decide) (by decide))
        (hmono 2 3 (by decide) (by decide) (by decide)) hlen hsorted hmem hcap
    have hfar2Row (v : Fin 13) (hv : v ∈ far2) : f v = (8, maskOf S v, 2) := by
      obtain ⟨hvb, hvd⟩ := (mem_farTwoPoints b d S v).mp hv
      simp [f, E19H3Case5ScheduleBridge.available, E19H3Case5ScheduleBridge.needed,
        ← congrFun hd_eq v, hvb, hvd]
    have hfar2Map : far2.map f = ms.map (fun m => (8, m, 2)) := by
      rw [List.map_map]
      exact List.map_congr_left (fun v hv => hfar2Row v hv)
    have hlist : (List.ofFn (f ∘ full.get)) = full.map f := by
      rw [← List.map_ofFn, List.ofFn_get]
    have hfullRows : full.map f = p ++ ms.map (fun m => (8, m, 2)) := by
      change (pts ++ far2).map f = _
      rw [List.map_append, hshape, hfar2Map]
    have hfilter : fitsSupport (full.map f) = true := by
      apply List.all_eq_true.mpr
      intro j hj
      have hj6 : j < 6 := List.mem_range.mp hj
      let t : Fin 6 := ⟨j, hj6⟩
      have hts : j = t.val := rfl
      have hcard : (full.toFinset.filter fun v => v ∈ S t).card ≤ (S t).card :=
        card_le_card fun v hv => (mem_filter.mp hv).2
      rw [hfullNodup.card_eq_countP] at hcard
      have hm (v : Fin 13) : bOn (maskOf S v) j = decide (v ∈ S t) := by
        rw [bOn_eq_bitOn, hts, bitOn_maskOf (by omega : 6 ≤ 6) S v t]
      change Nat.ble ((full.map f).countP fun (_, m, _) => bOn m j)
        (if j < 4 then 6 else 3) = true
      rw [List.countP_map]
      have he : (fun v => bOn (f v).2.1 j) = fun v => decide (v ∈ S t) := funext hm
      simp only [Function.comp_def, he]
      exact Nat.ble_eq.mpr (hcard.trans (hsupport t))
    have hcost : outsideDeficit (n1 + n2) p =
        4 * z + 3 * (far 4 + far 5 + far 0 + far 1 + far 2 + far 3) := by
      have he : p = (nearPts.map (baseRow b d S)).modifyHead lowerNeed ++
          farPts.map (baseRow b d S) := by
        rw [hnearRows, hfarRows]
        unfold p
        rw [vertices_eq_lower_head _ _ _ _ _ _ _ _ _ _ _ hnear4 hnear5]
        simp only [List.append_assoc]
      have hlenNear : ((nearPts.map (baseRow b d S)).modifyHead lowerNeed).length = n1 + n2 := by
        simp [hnpts]
      unfold outsideDeficit
      rw [he, List.drop_left' hlenNear, hfarRows]
      simp [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        smul_eq_mul, Nat.mul_comm]
      omega
    have hbud2 : 2 * q2 + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 := by
      rw [hcost]
      omega
    change List.ofFn (f ∘ full.get) ∈ profilesMany n1 n2 q2
    rw [hlist, hfullRows]
    exact mem_profilesMany n1 n2 q2 p ms hp hbud2 hordered (hfullRows ▸ hfilter)

end E19H3Case5ManyRealize
end
section
/- Schedule checker and soundness for all active points of a Case 5 profile. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallCases E19H3SmallTables E19H3Case5ScheduleBridge

namespace E19H3Case5WideSchedule

private def checkColAll (m t szt : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
  (List.range 14).all (fun b => Nat.ble (cntLe m t szt b vs xs) b)

private def checkFastAll (m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
  checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs &&
  checkColAll m 0 sz0 vs xs && checkColAll m 1 sz1 vs xs && checkColAll m 2 sz2 vs xs && checkColAll m 3 sz3 vs xs &&
  (Nat.ble m 4 || checkColAll m 4 sz4 vs xs) && (Nat.ble m 5 || checkColAll m 5 sz5 vs xs)

private theorem cntLe_le_rows (m t st bound : ℕ)
    (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) :
    cntLe m t st bound vs xs ≤ vs.length := by
  induction vs generalizing xs with
  | nil => simp [cntLe]
  | cons v vs ih =>
    cases xs with
    | nil => simp [cntLe]
    | cons x xs =>
      obtain ⟨a, b, c⟩ := v
      have h := ih xs
      simp only [cntLe, List.length_cons]
      split_ifs <;> omega

private theorem checkColAll_of_checkCol (m t sz : ℕ)
    (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) (hn : vs.length ≤ 8)
    (h : checkCol m t sz vs xs = true) : checkColAll m t sz vs xs = true := by
  apply List.all_eq_true.mpr
  intro b hb
  apply Nat.ble_eq.mpr
  by_cases h8 : b < 8
  · unfold checkCol at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    interval_cases b
    · exact h.1.1.1.1.1.1.1
    · exact h.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · exact (cntLe_le_rows m t sz b vs xs).trans (hn.trans (Nat.le_of_not_gt h8))

theorem checkFastAll_of_checkFast (m a b c d e f : ℕ)
    (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) (hn : vs.length ≤ 8)
    (h : checkFast m a b c d e f vs xs = true) : checkFastAll m a b c d e f vs xs = true := by
  unfold checkFast at h
  unfold checkFastAll
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨hV, hA⟩, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩ := h
  refine ⟨⟨⟨⟨⟨⟨hV, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact checkColAll_of_checkCol m 0 a vs xs hn hA
  · exact checkColAll_of_checkCol m 1 b vs xs hn hB
  · exact checkColAll_of_checkCol m 2 c vs xs hn hC
  · exact checkColAll_of_checkCol m 3 d vs xs hn hD
  · exact hE.imp_right (checkColAll_of_checkCol m 4 e vs xs hn)
  · exact hF.imp_right (checkColAll_of_checkCol m 5 f vs xs hn)

lemma checkFastAll_sound {m r : ℕ} (hm5 : m = 5 ∨ m = 6)
    (sz : Fin m → ℕ) (sz0 sz1 sz2 sz3 sz4 sz5 : ℕ)
    (hsz0 : sz ⟨0, by omega⟩ = sz0) (hsz1 : sz ⟨1, by omega⟩ = sz1)
    (hsz2 : sz ⟨2, by omega⟩ = sz2) (hsz3 : sz ⟨3, by omega⟩ = sz3)
    (hsz4 : sz ⟨4, by omega⟩ = sz4) (hsz5 : ∀ h : 5 < m, sz ⟨5, h⟩ = sz5)
    (deg2_lb mask need_r : Fin r → ℕ) (xs : List ℕ)
    (hchk : checkFastAll m sz0 sz1 sz2 sz3 sz4 sz5 (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs = true) :
    let assign : Fin r → ℕ := fun i => xs.getD i.1 0
    (∀ i : Fin r, need_r i ≤ popcnt m (assign i)) ∧
    (∀ i : Fin r, ∀ t : Fin m, bitOn (assign i) t.1 = true →
      bitOn (mask i) t.1 = false ∧
      sz t + (need_r i - 1 - futcnt m t.1 (assign i)) + 1 ≤ deg2_lb i) ∧
    (∀ t : Fin m, ∀ b : ℕ, b < 14 →
      (Finset.univ.filter fun i : Fin r =>
        bitOn (assign i) t.1 = true ∧
        deg2_lb i - sz t - (need_r i - 1 - futcnt m t.1 (assign i)) ≤ b).card ≤ b) := by
  intro assign
  unfold checkFastAll at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hv, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩ := hchk
  have hlen : xs.length = r := by
    have := checkVerts_len _ _ hv; simpa using this
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi := checkVerts_get _ _ hv i.1 (by simp)
    simp only [List.getElem_ofFn, checkOneVert, Bool.and_eq_true] at hi
    rw [← popM_eq_popcnt m (assign i) hm5]
    exact Nat.ble_eq.mp hi.1.1.1.1.1.1
  · intro i t hbit
    have hi := checkVerts_get _ _ hv i.1 (by simp)
    simp only [List.getElem_ofFn, checkOneVert, Bool.and_eq_true] at hi
    rw [← bOn_eq_bitOn] at hbit
    rw [← bOn_eq_bitOn, ← futM_eq_futcnt m t.1 (assign i) hm5 t.2]
    have hbit' : bOn (xs[i.1]?.getD 0) t.1 = true := by simpa [assign] using hbit
    have ht_cases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ (t.1 = 5 ∧ 5 < m) := by omega
    rcases ht_cases with h0 | h1 | h2 | h3 | h4 | ⟨h5, hm6⟩
    · have hteq : t = ⟨0, by omega⟩ := Fin.ext h0; rw [hteq, hsz0]; rw [h0] at hbit'
      have h := hi.1.1.1.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨1, by omega⟩ := Fin.ext h1; rw [hteq, hsz1]; rw [h1] at hbit'
      have h := hi.1.1.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨2, by omega⟩ := Fin.ext h2; rw [hteq, hsz2]; rw [h2] at hbit'
      have h := hi.1.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨3, by omega⟩ := Fin.ext h3; rw [hteq, hsz3]; rw [h3] at hbit'
      have h := hi.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨4, by omega⟩ := Fin.ext h4; rw [hteq, hsz4]; rw [h4] at hbit'
      have h := hi.1.2; have hnb : Nat.ble m 4 = false := by rcases hm5 with rfl | rfl <;> decide
      simp [assign, hnb, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨5, hm6⟩ := Fin.ext h5; rw [hteq, hsz5 hm6]; rw [h5] at hbit'
      have h := hi.2; have hnb : Nat.ble m 5 = false := by rcases hm5 with rfl | rfl <;> first | omega | decide
      simp [assign, hnb, hbit', Nat.ble_eq] at h ⊢; exact h
  · intro t b hb
    have hcol : checkColAll m t.1 (sz t) (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs = true := by
      have ht_cases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ (t.1 = 5 ∧ 5 < m) := by omega
      rcases ht_cases with h0 | h1 | h2 | h3 | h4 | ⟨h5, hm6⟩
      · have hteq : t = ⟨0, by omega⟩ := Fin.ext h0; rw [hteq, hsz0]; exact hc0
      · have hteq : t = ⟨1, by omega⟩ := Fin.ext h1; rw [hteq, hsz1]; exact hc1
      · have hteq : t = ⟨2, by omega⟩ := Fin.ext h2; rw [hteq, hsz2]; exact hc2
      · have hteq : t = ⟨3, by omega⟩ := Fin.ext h3; rw [hteq, hsz3]; exact hc3
      · have hteq : t = ⟨4, by omega⟩ := Fin.ext h4; rw [hteq, hsz4]
        have hnb : Nat.ble m 4 = false := by rcases hm5 with rfl | rfl <;> decide
        simpa [hnb] using hc4
      · have hteq : t = ⟨5, hm6⟩ := Fin.ext h5; rw [hteq, hsz5 hm6]
        have hnb : Nat.ble m 5 = false := by rcases hm5 with rfl | rfl <;> first | omega | decide
        simpa [hnb] using hc5
    have hcnt_le : cntLe m t.1 (sz t) b
        (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs ≤ b := by
      exact Nat.ble_eq.mp (List.all_eq_true.mp hcol b (List.mem_range.mpr hb))
    rw [cntLe_eq_card _ _ hlen] at hcnt_le
    convert hcnt_le using 2
    ext i; simp only [assign, mem_filter, mem_univ, true_and, bOn_eq_bitOn, futM_eq_futcnt m t.1 _ hm5 t.2]

theorem close_of_checked_schedule_all (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun a => 3 ≤ a.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun a' => (a ∩ a').Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c : ↑(L.filter fun a => 3 ≤ a.card) → Fin 7)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc6 : ∀ A, c A = 6 → A.1 = b)
    (P : Fin 6 ≃ Fin 6)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ A, A.1 ⊆ S (c A))
    (cols : Fin 6 → Fin 7)
    (hcols : ∀ t, (cols t).val = (P t).val)
    (sz : Fin 6 → ℕ) (hsz : ∀ t, (S (cols t)).card ≤ sz t)
    (s : Fin 13)
    {r : ℕ} (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (hneed : ∀ v, 0 < needed L b s v → ∃ i, vs i = v)
    (masks : Fin r → ℕ)
    (hmasks : ∀ i t, bitOn (masks i) t.val = true ↔ vs i ∈ S (cols t))
    (xs : List ℕ)
    (hchk : checkFastAll 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
      (List.ofFn fun i => (available L b (vs i),
        masks i, needed L b s (vs i))) xs = true) :
    False := by
  have hcols_inj : Function.Injective cols := fun a a' he =>
    P.injective (Fin.ext (by rw [← hcols a, ← hcols a', he]))
  let need := needed L b s
  let deg := fun i => available L b (vs i)
  obtain ⟨hneed_ok, hbit, hcnt⟩ := checkFastAll_sound (m := 6) (Or.inr rfl) sz
    (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5) rfl rfl rfl rfl rfl (fun _ => rfl)
    deg masks (fun i => need (vs i)) xs hchk
  have hdeg (v : Fin 13) := deg_eq_12_n4_one L hsize hlin hcov b hb hb4 hb3 v
  have hdeg_le (i : Fin r) : deg i +
      2 * ((L.filter fun a => 3 ≤ a.card).filter fun a => vs i ∈ a).card +
      (if vs i ∈ b then 1 else 0) ≤ 12 := by
    have h := hdeg (vs i)
    dsimp only [deg, available]
    split_ifs at h ⊢ <;> omega
  have hfree (i : Fin r) (t : Fin 6) (ht : bitOn (xs.getD i.val 0) t.val = true) :
      vs i ∉ S (cols t) := by
    intro hmem
    have hf := (hbit i t ht).1
    rw [(hmasks i t).mpr hmem] at hf
    contradiction
  obtain ⟨N, hsub, hmatch, havoid, hpdisj, hunused, hcover⟩ :=
    build_precover_of_bitmask_fin L hsize hlin hcov b hb hb4 hb3 S cols hcols_inj sz hsz
      need vs hinj hneed deg hdeg_le (fun i => xs.getD i.val 0)
      hfree hneed_ok (fun i t ht => (hbit i t ht).2) hcnt
  have h6 : N 6 = ∅ := hunused 6 fun t ht => by
    have hl := (P t).isLt
    have he := hcols t
    rw [ht] at he
    simp at he
    omega
  have hrem (v : Fin 13) :
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
        if v ∈ b ∧ v ≠ s then 5 else 6 := by
    have hp := hcover v
    have h12 := hdeg v
    have hsplit := card_sdiff_add_card_inter
      (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N)
    dsimp only [need, needed, available] at hp
    split_ifs at hp h12 ⊢ <;> omega
  refine close_of_k7_beta_precover L hsize hlin hcov b hb hb4 hb3 hMcore c hc hc6 N
    hsub hmatch (fun A e he => (havoid (c A) e he).symm.mono_left (hS A))
    hpdisj h6 s ?_ ?_
  · intro v _
    have hr' := hrem v
    split_ifs at hr' <;> omega
  · intro v _ hne hvb
    simpa only [if_pos (And.intro hvb hne)] using hrem v


private noncomputable def neededSix (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (s v : Fin 13) : ℕ :=
  available L b v - (if v ∈ insert s b then 7 else 6)

theorem close_of_checked_six_schedule (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun a => 3 ≤ a.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun a' => (a ∩ a').Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c : ↑(L.filter fun a => 3 ≤ a.card) → Fin 6)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (S : Fin 6 → Finset (Fin 13))
    (hS : ∀ A, A.1 ⊆ S (c A))
    (cols : Fin 6 ≃ Fin 6)
    (sz : Fin 6 → ℕ) (hsz : ∀ t, (S (cols t)).card ≤ sz t)
    (s : Fin 13)
    {r : ℕ} (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (hneed : ∀ v, 0 < neededSix L b s v → ∃ i, vs i = v)
    (masks : Fin r → ℕ)
    (hmasks : ∀ i t, bitOn (masks i) t.val = true ↔ vs i ∈ S (cols t))
    (xs : List ℕ)
    (hchk : checkFastAll 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
      (List.ofFn fun i => (available L b (vs i),
        masks i, neededSix L b s (vs i))) xs = true) :
    False := by
  let need := neededSix L b s
  let deg := fun i => available L b (vs i)
  obtain ⟨hneed_ok, hbit, hcnt⟩ := checkFastAll_sound (m := 6) (Or.inr rfl) sz
    (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5) rfl rfl rfl rfl rfl (fun _ => rfl)
    deg masks (fun i => need (vs i)) xs hchk
  have hdeg (v : Fin 13) := deg_eq_12_n4_one L hsize hlin hcov b hb hb4 hb3 v
  have hdeg_le (i : Fin r) : deg i +
      2 * ((L.filter fun a => 3 ≤ a.card).filter fun a => vs i ∈ a).card +
      (if vs i ∈ b then 1 else 0) ≤ 12 := by
    have h := hdeg (vs i)
    dsimp only [deg, available]
    split_ifs at h ⊢ <;> omega
  have hfree (i : Fin r) (t : Fin 6) (ht : bitOn (xs.getD i.val 0) t.val = true) :
      vs i ∉ S (cols t) := by
    intro hmem
    have hf := (hbit i t ht).1
    rw [(hmasks i t).mpr hmem] at hf
    contradiction
  obtain ⟨N, _, hmatch, havoid, _, _, hcover⟩ :=
    build_precover_of_bitmask_fin L hsize hlin hcov b hb hb4 hb3 S cols cols.injective sz hsz
      need vs hinj hneed deg hdeg_le (fun i => xs.getD i.val 0)
      hfree hneed_ok (fun i t ht => (hbit i t ht).2) hcnt
  have hrem (v : Fin 13) :
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
        if v ∈ insert s b then 7 else 6 := by
    have hp := hcover v
    have h12 := hdeg v
    have hsplit := card_sdiff_add_card_inter
      (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N)
    dsimp only [need, neededSix, available] at hp
    split_ifs at hp h12 ⊢ <;> omega
  refine close_of_k6_star_precover L hlin b hb hb4 hMcore c hc N hmatch
    (fun A e he => (havoid (c A) e he).symm.mono_left (hS A)) s ?_ ?_
  · intro v
    have hv := hrem v
    split_ifs at hv <;> omega
  · intro v hv
    simpa only [if_neg hv] using hrem v

end E19H3Case5WideSchedule
end
section
/- A finite witness gives a color order and the pair demands in that order. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases E19H3Case5Schedules E19H3Case5WideSchedule
open E19H3Case5ScheduleBridge

namespace E19H3Case5ManyWitness

private def orderDigit (code j : Nat) : Nat := (code / 6 ^ j) % 6

private def orderAt (code : Nat) (t : Fin 6) : Fin 6 :=
  ⟨orderDigit code t.val, Nat.mod_lt _ (by decide)⟩

private def orderValid (code : Nat) : Bool :=
  (List.range 6).all fun i => (List.range 6).all fun j =>
    decide (i = j ∨ orderDigit code i ≠ orderDigit code j)

theorem orderAt_injective (code : Nat) (h : orderValid code = true) :
    Function.Injective (orderAt code) := by
  intro i j he
  have h1 := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
  have hval : orderDigit code i.val = orderDigit code j.val := congrArg Fin.val he
  exact Fin.ext ((of_decide_eq_true h2).resolve_right (fun hn => hn hval))

private def permutedMask (code mask : Nat) : Nat :=
  ∑ j ∈ range 6, if bitOn mask (orderDigit code j) = true then 2 ^ j else 0

theorem bitOn_permutedMask (code mask : Nat) (t : Fin 6) :
    bitOn (permutedMask code mask) t.val = bitOn mask (orderAt code t).val := by
  unfold permutedMask
  rw [bitOn_sum_two_pow 6 (by decide) _ t.val t.isLt]
  simp [orderAt]

private def colorSize (j : Nat) : Nat := if j < 4 then 6 else 3

private def reorderedRows (code : Nat) (p : List Vertex) : List Vertex :=
  p.map fun (a, m, d) => (a, permutedMask code m, d)

private def checkOrdered (code : Nat) (p : List Vertex) (xs : List Nat) : Bool :=
  checkFastAll 6
    (colorSize (orderDigit code 0)) (colorSize (orderDigit code 1))
    (colorSize (orderDigit code 2)) (colorSize (orderDigit code 3))
    (colorSize (orderDigit code 4)) (colorSize (orderDigit code 5))
    (reorderedRows code p) xs

private def checkManySchedule (p : List Vertex) (w : Nat) : Bool :=
  let code := w % 46656
  let xs := decode p.length (w / 46656)
  if code = 44790 then checkFastAll 6 6 6 6 6 3 3 p xs
  else orderValid code && checkOrdered code p xs

theorem close_of_many_profile_witness (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun a => 3 ≤ a.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun a' => (a ∩ a').Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c : ↑(L.filter fun a => 3 ≤ a.card) → Fin 7)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc6 : ∀ A, c A = 6 → A.1 = b)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ A, A.1 ⊆ S (c A))
    (hsz : ∀ t : Fin 6, (S ⟨t.val, by omega⟩).card ≤ if t.val < 4 then 6 else 3)
    (s : Fin 13)
    {r : ℕ} (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (hneed : ∀ v, 0 < needed L b s v → ∃ i, vs i = v)
    (w : Nat)
    (hchk : checkManySchedule (List.ofFn fun i =>
      (available L b (vs i),
       maskOf (fun t : Fin 6 => S ⟨t.val, by omega⟩) (vs i),
       needed L b s (vs i))) w = true) :
    False := by
  let mask := fun i : Fin r => maskOf (fun t : Fin 6 => S ⟨t.val, by omega⟩) (vs i)
  let code := w % 46656
  let xs := decode r (w / 46656)
  have hmask (i : Fin r) (t : Fin 6) :
      bitOn (mask i) t.val = true ↔ vs i ∈ S t.castSucc := by
    dsimp [mask]
    rw [bitOn_maskOf (by decide)]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  by_cases hcode : code = 44790
  · let sz (t : Fin 6) := colorSize t.val
    have hc' : checkFastAll 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
        (List.ofFn fun i => (available L b (vs i), mask i, needed L b s (vs i))) xs = true := by
      change checkFastAll 6 6 6 6 6 3 3 _ _ = true
      simpa only [checkManySchedule, ← show code = w % 46656 from rfl,
        if_pos hcode, List.length_ofFn, xs, mask] using hchk
    exact close_of_checked_schedule_all L hsize hlin hcov b hb hb4 hb3 hMcore c hc hc6
      (Equiv.refl _) S hS Fin.castSucc (fun _ => rfl) sz hsz s vs hinj hneed mask hmask xs hc'
  · have hc' : (orderValid code && checkOrdered code
        (List.ofFn fun i => (available L b (vs i), mask i, needed L b s (vs i))) xs) = true := by
      simpa only [checkManySchedule, ← show code = w % 46656 from rfl,
        if_neg hcode, List.length_ofFn, xs, mask] using hchk
    rw [Bool.and_eq_true_eq_eq_true_and_eq_true] at hc'
    obtain ⟨hvalid, hcheck⟩ := hc'
    let P := Equiv.ofBijective (orderAt code) (Finite.injective_iff_bijective.mp (orderAt_injective code hvalid))
    let sz (t : Fin 6) := colorSize (P t).val
    let mask' (i : Fin r) := permutedMask code (mask i)
    have hm (i : Fin r) (t : Fin 6) : bitOn (mask' i) t.val = true ↔ vs i ∈ S (P t).castSucc := by
      rw [show mask' i = permutedMask code (mask i) from rfl, bitOn_permutedMask]
      exact hmask i (P t)
    have hcheck' : checkFastAll 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
        (List.ofFn fun i => (available L b (vs i), mask' i, needed L b s (vs i))) xs = true := by
      have h0 : (0 : Fin 6).val = 0 := rfl
      have h1 : (1 : Fin 6).val = 1 := rfl
      have h2 : (2 : Fin 6).val = 2 := rfl
      have h3 : (3 : Fin 6).val = 3 := rfl
      have h4 : (4 : Fin 6).val = 4 := rfl
      have h5 : (5 : Fin 6).val = 5 := rfl
      simpa only [checkOrdered, reorderedRows, List.map_ofFn, Function.comp_def, sz,
        P, Equiv.ofBijective_apply, orderAt, mask', h0, h1, h2, h3, h4, h5] using hcheck
    exact close_of_checked_schedule_all L hsize hlin hcov b hb hb4 hb3 hMcore c hc hc6
      P S hS (fun t => (P t).castSucc) (fun _ => rfl) sz (fun t => hsz (P t))
      s vs hinj hneed mask' hm xs hcheck'

end E19H3Case5ManyWitness
end
section
/- A pair of color supports needs enough points outside the active profile. -/

open Finset
open scoped Classical

namespace E19H3Case5SupportUnion

theorem support_union_bound (A S T : Finset (Fin 13)) (maxOverlap : ℕ)
    (hoverlap : (S ∩ T).card ≤ maxOverlap) :
    S.card + T.card ≤ (A.filter fun v => v ∈ S ∨ v ∈ T).card +
      (13 - A.card) + maxOverlap := by
  have hfilter : A.filter (fun v => v ∈ S ∨ v ∈ T) = (S ∪ T) ∩ A := by
    ext v
    simp only [mem_filter, mem_inter, mem_union]
    exact and_comm
  have hsubset : (S ∪ T) \ A ⊆ univ \ A := sdiff_subset_sdiff (subset_univ _) subset_rfl
  have hleft := card_le_card hsubset
  rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin] at hleft
  have hsplit := card_sdiff_add_card_inter (S ∪ T) A
  have hunion := card_union_add_card_inter S T
  rw [hfilter]
  omega

theorem singleton_support_union_bound
    (A S T : Finset (Fin 13)) (hS : S.card = 3) (hT : T.card = 3)
    (hoverlap : (S ∩ T).card ≤ 1) :
    5 ≤ (A.filter fun v => v ∈ S ∨ v ∈ T).card + (13 - A.card) := by
  have h := support_union_bound A S T 1 hoverlap
  omega

end E19H3Case5SupportUnion
end
section
/- Necessary bounds on each pair of color supports in an observed profile. -/

open Finset
open scoped Classical
open E19H3SmallCases E19H3SmallTables E19H3Case5Schedules E19H3Case5ManyWitness
open E19H3Case5SupportUnion E19H3Case5ManyProfiles

namespace E19H3Case5ProfileGeometry

private def blockCount (i : Nat) : Nat := if i < 4 then 2 else 1

private def colorColumn (i : Nat) : List Vertex → Nat
  | [] => 0
  | (_,m,_) :: p => Nat.bit (bOn m i) (colorColumn i p)

private def countColumn : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m => (if m.bodd then 1 else 0) + countColumn n m.div2

theorem common_columns (p : List Vertex) (i j : Nat) :
    countColumn p.length (colorColumn i p &&& colorColumn j p) =
      p.countP (fun (_,m,_) => bOn m i && bOn m j) := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a,m,d⟩ := v
    simp only [List.length_cons, colorColumn, countColumn, Nat.land_bit, Nat.bodd_bit, Nat.div2_bit, ih,
      List.countP_cons]
    split_ifs <;> omega

theorem joined_columns (p : List Vertex) (i j : Nat) :
    countColumn p.length (colorColumn i p ||| colorColumn j p) =
      p.countP (fun (_,m,_) => bOn m i || bOn m j) := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a,m,d⟩ := v
    simp only [List.length_cons, colorColumn, countColumn, Nat.lor_bit, Nat.bodd_bit, Nat.div2_bit, ih,
      List.countP_cons]
    split_ifs <;> omega

private def fitsPairGeometry (p : List Vertex) : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      if i < j then
        let cap := blockCount i * blockCount j
        Nat.ble (countColumn p.length (colorColumn i p &&& colorColumn j p)) cap &&
          Nat.ble (colorSize i + colorSize j)
            (countColumn p.length (colorColumn i p ||| colorColumn j p) + (13 - p.length) + cap)
      else true

private theorem countP_ofFn_congr {α β : Type} {r : Nat}
    (f : Fin r → α) (g : Fin r → β) (p : α → Bool) (q : β → Bool)
    (h : ∀ k, p (f k) = q (g k)) :
    (List.ofFn f).countP p = (List.ofFn g).countP q := by
  have hm : (List.ofFn f).map p = (List.ofFn g).map q := by
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext h)
  have hc := congrArg (List.countP id) hm
  simpa only [List.countP_map, Function.comp_def, id_eq] using hc

theorem fitsPairGeometry_of_points {r : Nat} (S : Fin 6 → Finset (Fin 13))
    (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (a d : Fin r → Nat)
    (hsize : ∀ i, (S i).card = colorSize i.val)
    (hcap : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ blockCount i.val * blockCount j.val) :
    fitsPairGeometry (List.ofFn fun i => (a i, maskOf S (vs i), d i)) = true := by
  let points := List.ofFn vs
  let A := points.toFinset
  have hnd : points.Nodup := List.nodup_ofFn.mpr hinj
  have hAlen : A.card = r := by
    simpa [A, points] using List.toFinset_card_of_nodup hnd
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  by_cases hij : i < j
  · rw [if_pos hij]
    let it : Fin 6 := ⟨i, List.mem_range.mp hi⟩
    let jt : Fin 6 := ⟨j, List.mem_range.mp hj⟩
    have hne : it ≠ jt := fun h => (Nat.ne_of_lt hij) (congrArg Fin.val h)
    have hbit (v : Fin 13) (k : Fin 6) :
        bOn (maskOf S v) k.val = decide (v ∈ S k) := by
      rw [bOn_eq_bitOn, bitOn_maskOf (by decide)]
    have hboth : ((List.ofFn fun k => (a k, maskOf S (vs k), d k)).countP
        fun (_, mask, _) => bOn mask i && bOn mask j) =
        (A.filter fun v => v ∈ S it ∩ S jt).card := by
      rw [hnd.card_eq_countP]
      apply countP_ofFn_congr
      intro k
      change (bOn (maskOf S (vs k)) it.val && bOn (maskOf S (vs k)) jt.val) =
        decide (vs k ∈ S it ∩ S jt)
      rw [hbit, hbit]
      simp only [mem_inter, Bool.decide_and]
    have heither : ((List.ofFn fun k => (a k, maskOf S (vs k), d k)).countP
        fun (_, mask, _) => bOn mask i || bOn mask j) =
        (A.filter fun v => v ∈ S it ∨ v ∈ S jt).card := by
      rw [hnd.card_eq_countP]
      apply countP_ofFn_congr
      intro k
      change (bOn (maskOf S (vs k)) it.val || bOn (maskOf S (vs k)) jt.val) =
        decide (vs k ∈ S it ∨ vs k ∈ S jt)
      rw [hbit, hbit, Bool.decide_or]
    have hoverlap := hcap it jt hne
    simp only [common_columns, joined_columns, Bool.and_eq_true, Nat.ble_eq]
    constructor
    · rw [hboth]
      exact (card_le_card fun _ hv => (mem_filter.mp hv).2).trans hoverlap
    · rw [heither, List.length_ofFn, ← hAlen, ← hsize it, ← hsize jt]
      exact support_union_bound A (S it) (S jt) _ hoverlap
  · exact if_neg hij

private def geometricProfiles (n1 n2 count : Nat) : List (List Vertex) :=
  (profilesMany n1 n2 count).filter fitsPairGeometry

end E19H3Case5ProfileGeometry
end
section
/- Order paired colors by three incidence counts before enumerating schedules. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases E19H3SmallTables E19H3Case5Schedules
open E19H3Case5ScheduleBridge E19H3Case5ProfileGeometry
open E19H3Case5ManyProfiles E19H3Case5OneProfiles

namespace E19H3Case5ProfileOrder

private def rowKey (p : List Vertex) (i : Nat) : Nat :=
  256 * (p.countP fun (a,m,_) => (a == 10) && bOn m i) +
    16 * (p.countP fun (a,m,_) => (a == 7) && bOn m i) +
    (p.countP fun (a,m,_) => (a == 8) && bOn m i)

private def fitsOrder (p : List Vertex) : Bool :=
  (List.range 3).all fun i => Nat.ble (rowKey p i) (rowKey p (i+1))

private noncomputable def pointKey (a : Fin 13 → Nat) (S : Finset (Fin 13)) : Nat :=
  256 * (S.filter fun v => a v = 10).card +
    16 * (S.filter fun v => a v = 7).card +
    (S.filter fun v => a v = 8).card

private theorem card_le_thirteen (X : Finset (Fin 13)) : X.card ≤ 13 := by
  simpa only [card_univ, Fintype.card_fin] using card_le_card (subset_univ X)

theorem first_count_le_of_key_le (a : Fin 13 → Nat) (S T : Finset (Fin 13))
    (h : pointKey a S ≤ pointKey a T) :
    (S.filter fun v => a v = 10).card ≤ (T.filter fun v => a v = 10).card := by
  unfold pointKey at h
  have h7 := card_le_thirteen (T.filter fun v => a v = 7)
  have h8 := card_le_thirteen (T.filter fun v => a v = 8)
  omega

theorem available_ten_iff (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (v : Fin 13) : available L b v = 10 ↔
      v ∉ b ∧ ((L.filter fun c => 3 ≤ c.card).filter fun c => v ∈ c).card = 1 := by
  let d := ((L.filter fun c => 3 ≤ c.card).filter fun c => v ∈ c).card
  change 12 - 2 * d - (if v ∈ b then 1 else 0) = 10 ↔ v ∉ b ∧ d = 1
  by_cases h : v ∈ b
  · rw [if_pos h]
    constructor
    · intro he
      have hd : d ≤ 5 := by omega
      interval_cases d <;> omega
    · exact fun hd => False.elim (hd.1 h)
  · rw [if_neg h, Nat.sub_zero]
    simp only [h, not_false_eq_true, true_and]
    omega

theorem rowKey_eq_pointKey {r : Nat} (vs : Fin r → Fin 13)
    (hinj : Function.Injective vs) (S : Fin 6 → Finset (Fin 13))
    (a : Fin 13 → Nat) (d : Fin r → Nat)
    (hc : ∀ v, 7 ≤ a v → ∃ j, vs j = v) (i : Fin 6) :
    rowKey (List.ofFn fun j => (a (vs j),maskOf S (vs j),d j)) i.val = pointKey a (S i) := by
  let V := (List.ofFn vs).toFinset
  have hnd : (List.ofFn vs).Nodup := List.nodup_ofFn.mpr hinj
  have he (k : Nat) (hk : 7 ≤ k) :
      ((List.ofFn fun j => (a (vs j),maskOf S (vs j),d j)).countP
        fun (x,m,_) => (x == k) && bOn m i.val) =
      ((S i).filter fun v => a v = k).card := by
    have hV : (V.filter fun v => a v = k ∧ v ∈ S i) =
        (S i).filter fun v => a v = k := by
      ext v
      simp only [mem_filter]
      refine ⟨fun h => ⟨h.2.2,h.2.1⟩, fun h => ⟨?_,h.2,h.1⟩⟩
      obtain ⟨j,hj⟩ := hc v (h.2 ▸ hk)
      exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j,hj⟩)
    rw [← hV, hnd.card_eq_countP]
    have hm :
        (List.ofFn fun j => (a (vs j),maskOf S (vs j),d j)).map
          (fun (x,m,_) => (x == k) && bOn m i.val) =
        (List.ofFn vs).map (fun v => decide (a v = k ∧ v ∈ S i)) := by
      rw [List.map_ofFn,List.map_ofFn]
      apply congrArg List.ofFn
      funext j
      simp only [Function.comp_apply, bOn_eq_bitOn, bitOn_maskOf (by decide : 6 ≤ 6),
        Bool.beq_eq_decide_eq, Bool.decide_and]
    have hh := congrArg (List.countP id) hm
    simpa only [List.countP_map, Function.comp_def, id_eq] using hh
  unfold rowKey pointKey
  rw [he 10 (by decide), he 7 (by decide), he 8 (by decide)]

theorem fitsOrder_of_points {r : Nat} (vs : Fin r → Fin 13)
    (hinj : Function.Injective vs) (S : Fin 6 → Finset (Fin 13))
    (a : Fin 13 → Nat) (d : Fin r → Nat)
    (hc : ∀ v, 7 ≤ a v → ∃ j, vs j = v)
    (hmono : ∀ i j : Fin 4, i ≤ j → pointKey a (S ⟨i.val,by omega⟩) ≤
      pointKey a (S ⟨j.val,by omega⟩)) :
    fitsOrder (List.ofFn fun j => (a (vs j),maskOf S (vs j),d j)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  let x : Fin 4 := ⟨i,by omega⟩
  let y : Fin 4 := ⟨i+1,by omega⟩
  apply Nat.ble_eq.mpr
  change rowKey _ (⟨i,by omega⟩ : Fin 6).val ≤ rowKey _ (⟨i+1,by omega⟩ : Fin 6).val
  rw [rowKey_eq_pointKey vs hinj S a d hc, rowKey_eq_pointKey vs hinj S a d hc]
  exact hmono x y (by change i ≤ i+1; omega)

private def baseKey (p : List Vertex) (i : Nat) : Nat :=
  16 * (p.countP fun (a,m,_) => (a == 10) && bOn m i) +
    (p.countP fun (a,m,_) => (a == 7) && bOn m i)

private def fitsBase (p : List Vertex) : Bool :=
  (List.range 3).all fun i => Nat.ble (baseKey p i) (baseKey p (i+1))

theorem fitsBase_of_fitsOrder (p : List Vertex) (hlen : p.length ≤ 13)
    (h : fitsOrder p = true) : fitsBase p = true := by
  have hf (i : Nat) : rowKey p i = 16 * baseKey p i +
      (p.countP fun (a,m,_) => (a == 8) && bOn m i) := by
    unfold rowKey baseKey
    omega
  apply List.all_eq_true.mpr
  intro i hi
  apply Nat.ble_eq.mpr
  have hmono := Nat.ble_eq.mp (List.all_eq_true.mp h i hi)
  rw [hf, hf] at hmono
  have hRight : (p.countP fun (a,m,_) => (a == 8) && bOn m (i+1)) ≤ 13 :=
    List.countP_le_length.trans hlen
  omega

theorem baseKey_append_outside_two (p : List Vertex) (ms : List Nat) (i : Nat) :
    baseKey (p ++ ms.map (fun m => (8,m,2))) i = baseKey p i := by
  simp [baseKey, List.countP_append, List.countP_map, Function.comp_def]

private def orderedProfiles (n1 n2 count : Nat) : List (List Vertex) :=
  (((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * count + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      ((orderedMasks 0 count).map fun ms => p ++ ms.map (fun m => (8,m,2))).filter fitsSupport
    else []).filter fun p => fitsOrder p && fitsPairGeometry p

theorem mem_orderedProfiles (n1 n2 count : Nat) (p : List Vertex)
    (hp : p ∈ profilesMany n1 n2 count) (hlen : p.length ≤ 13)
    (ho : fitsOrder p = true) (hg : fitsPairGeometry p = true) :
    p ∈ orderedProfiles n1 n2 count := by
  refine List.mem_filter.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨ho,hg⟩⟩
  unfold profilesMany at hp
  obtain ⟨base,hbase,hrest⟩ := List.mem_flatMap.mp hp
  refine List.mem_flatMap.mpr ⟨base,List.mem_filter.mpr ⟨hbase,?_⟩,hrest⟩
  have hb := fitsBase_of_fitsOrder p hlen ho
  split at hrest
  · obtain ⟨ms,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hrest).1
    simpa only [fitsBase, baseKey_append_outside_two] using hb
  · simp at hrest

/-- The ordered profiles whose first outside degree-two mask is fixed. -/
private def orderedPrefixProfiles (n1 n2 count first : Nat) : List (List Vertex) :=
  (((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      ((orderedMasks first count).map fun ms => p ++ (first :: ms).map (fun m => (8,m,2))).filter fitsSupport
    else []).filter fun p => fitsOrder p && fitsPairGeometry p

theorem mem_orderedPrefixProfiles (n1 n2 count : Nat) (p : List Vertex)
    (hp : p ∈ orderedProfiles n1 n2 (count+1)) :
    ∃ first ∈ E19H3Case5TightOne.farTwoMasks, p ∈ orderedPrefixProfiles n1 n2 count first := by
  obtain ⟨hp, hchecked⟩ := List.mem_filter.mp hp
  obtain ⟨base, hb, hp⟩ := List.mem_flatMap.mp hp
  split at hp
  next h =>
    obtain ⟨hp, hsupport⟩ := List.mem_filter.mp hp
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hp
    obtain ⟨first, hfirst, hms⟩ := List.mem_flatMap.mp hms
    obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hms
    refine ⟨first, (List.mem_filter.mp hfirst).1, List.mem_filter.mpr ⟨?_,hchecked⟩⟩
    apply List.mem_flatMap.mpr
    refine ⟨base, hb, ?_⟩
    rw [if_pos h]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tail,htail,rfl⟩,hsupport⟩
  next => simp at hp

end E19H3Case5ProfileOrder
end
section
/- Check each color by sorting its margins once and comparing them with their ranks. -/

open E19H3SmallTables E19H3Case5Schedules E19H3Case5WideSchedule

namespace E19H3Case5ManyWitness

private def assignedMargins (t size : ℕ) : List Vertex → List ℕ → List ℕ
  | (a, _, need) :: rows, x :: xs =>
    let tail := assignedMargins t size rows xs
    if bOn x t then (a - size - (need - 1 - futM 6 t x)) :: tail else tail
  | _, _ => []

private theorem count_assignedMargins (t size bound : ℕ) (rows : List Vertex) (xs : List ℕ) :
    (assignedMargins t size rows xs).countP (fun m => Nat.ble m bound) =
      cntLe 6 t size bound rows xs := by
  induction rows generalizing xs with
  | nil => cases xs <;> rfl
  | cons row rows ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      obtain ⟨a, mask, need⟩ := row
      cases h : bOn x t <;> simp [assignedMargins, cntLe, h, ih, List.countP_cons, Nat.add_comm]

private def checkRanks (rank : ℕ) : List ℕ → Bool
  | [] => true
  | n :: tail => Nat.ble rank n && checkRanks (rank + 1) tail

private theorem count_eq_zero_of_gt (bound : ℕ) (xs : List ℕ)
    (h : ∀ n ∈ xs, bound < n) :
    xs.countP (fun n => Nat.ble n bound) = 0 := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    have hn := h n (by simp)
    have ht := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    simp [Nat.ble_eq, not_le.mpr hn, ht]

private theorem count_of_rank (bound rank : ℕ) (xs : List ℕ)
    (hsorted : xs.Pairwise (· ≤ ·)) (hcheck : checkRanks rank xs = true) :
    xs.countP (fun n => Nat.ble n bound) ≤ bound + 1 - rank := by
  induction xs generalizing rank with
  | nil => simp
  | cons n xs ih =>
    obtain ⟨hne, hsorted'⟩ := List.pairwise_cons.mp hsorted
    simp only [checkRanks, Bool.and_eq_true, Nat.ble_eq] at hcheck
    obtain ⟨hrank, htail⟩ := hcheck
    by_cases hn : n ≤ bound
    · have hrest := ih (rank + 1) hsorted' htail
      simp only [List.countP_cons, Nat.ble_eq, if_pos hn]
      omega
    · exact (count_eq_zero_of_gt bound (n :: xs) (by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · exact (Nat.lt_of_not_ge hn).trans_le (hne _ hm))).symm ▸ Nat.zero_le _

private def insertMargin (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | m :: xs =>
    if Nat.ble n m then n :: m :: xs else m :: insertMargin n xs

private def sortMargins : List ℕ → List ℕ
  | [] => []
  | n :: xs => insertMargin n (sortMargins xs)

private theorem insertMargin_perm (n : ℕ) (xs : List ℕ) :
    (insertMargin n xs).Perm (n :: xs) := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    unfold insertMargin
    split
    · rfl
    · exact (List.Perm.cons m ih).trans (List.Perm.swap n m xs)

private theorem insertMargin_pairwise (n : ℕ) (xs : List ℕ) (h : xs.Pairwise (· ≤ ·)) :
    (insertMargin n xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insertMargin]
  | cons m xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    unfold insertMargin
    split_ifs with hnm
    · refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.ble_eq.mp hnm
      · exact (Nat.ble_eq.mp hnm).trans (hhead x hx)
    · refine List.pairwise_cons.mpr ⟨?_, ih htail⟩
      intro x hx
      rcases List.mem_cons.mp ((insertMargin_perm n xs).mem_iff.mp hx) with he | hx
      · rw [he]
        have hmn : ¬ n ≤ m := fun hn => hnm (Nat.ble_eq.mpr hn)
        exact (Nat.lt_of_not_ge hmn).le
      · exact hhead x hx

private theorem sortMargins_perm (xs : List ℕ) : (sortMargins xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons n xs ih => exact (insertMargin_perm n (sortMargins xs)).trans (List.Perm.cons n ih)

private theorem sortMargins_pairwise (xs : List ℕ) : (sortMargins xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [sortMargins]
  | cons n xs ih => exact insertMargin_pairwise n (sortMargins xs) ih

private def checkColorRanks (t size : ℕ) (rows : List Vertex) (xs : List ℕ) : Bool :=
  checkRanks 1 (sortMargins (assignedMargins t size rows xs))

theorem checkColAll_of_rank (t size : ℕ) (rows : List Vertex) (xs : List ℕ)
    (h : checkColorRanks t size rows xs = true) : checkColAll 6 t size rows xs = true := by
  apply List.all_eq_true.mpr
  intro bound _
  apply Nat.ble_eq.mpr
  let margins := assignedMargins t size rows xs
  let ordered := sortMargins margins
  have hsort : ordered.Pairwise (· ≤ ·) := sortMargins_pairwise margins
  have hcount := count_of_rank bound 1 ordered hsort h
  have hperm := sortMargins_perm margins
  have hcounts := hperm.countP_eq (fun n => Nat.ble n bound)
  change ordered.countP (fun n => Nat.ble n bound) = margins.countP (fun n => Nat.ble n bound) at hcounts
  rw [hcounts, count_assignedMargins] at hcount
  omega

private def checkFastRanks (a b c d e f : ℕ) (p : List Vertex) (xs : List ℕ) : Bool :=
  checkVerts 6 a b c d e f p xs &&
    checkColorRanks 0 a p xs && checkColorRanks 1 b p xs && checkColorRanks 2 c p xs &&
    checkColorRanks 3 d p xs && checkColorRanks 4 e p xs && checkColorRanks 5 f p xs

theorem checkFastAll_of_ranks (a b c d e f : ℕ) (p : List Vertex) (xs : List ℕ)
    (h : checkFastRanks a b c d e f p xs = true) :
    checkFastAll 6 a b c d e f p xs = true := by
  unfold checkFastRanks at h
  unfold checkFastAll
  simp only [Bool.and_eq_true, Bool.or_eq_true,
    show Nat.ble 6 4 = false by rfl, show Nat.ble 6 5 = false by rfl,
    Bool.false_eq_true, false_or] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨hv, ha⟩, hb⟩, hc⟩, hd⟩, he⟩, hf⟩ := h
  exact ⟨⟨⟨⟨⟨⟨hv, checkColAll_of_rank _ _ _ _ ha⟩, checkColAll_of_rank _ _ _ _ hb⟩,
    checkColAll_of_rank _ _ _ _ hc⟩, checkColAll_of_rank _ _ _ _ hd⟩,
    checkColAll_of_rank _ _ _ _ he⟩, checkColAll_of_rank _ _ _ _ hf⟩

private def checkOrderedRanks (code : Nat) (p : List Vertex) (xs : List Nat) : Bool :=
  checkFastRanks
    (colorSize (orderDigit code 0)) (colorSize (orderDigit code 1))
    (colorSize (orderDigit code 2)) (colorSize (orderDigit code 3))
    (colorSize (orderDigit code 4)) (colorSize (orderDigit code 5))
    (reorderedRows code p) xs

private def checkManyScheduleRanks (p : List Vertex) (w : Nat) : Bool :=
  let code := w % 46656
  let xs := decode p.length (w / 46656)
  if code = 44790 then checkFastRanks 6 6 6 6 3 3 p xs
  else orderValid code && checkOrderedRanks code p xs

theorem checkManySchedule_of_ranks (p : List Vertex) (w : Nat)
    (h : checkManyScheduleRanks p w = true) : checkManySchedule p w = true := by
  unfold checkManyScheduleRanks at h
  unfold checkManySchedule
  dsimp only at h ⊢
  by_cases hcode : w % 46656 = 44790
  · simp only [if_pos hcode] at h ⊢
    exact checkFastAll_of_ranks 6 6 6 6 3 3 _ _ h
  · simp only [if_neg hcode, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkFastAll_of_ranks _ _ _ _ _ _ _ _ h.2⟩

end E19H3Case5ManyWitness
end
section
/- Reuse a checked rank schedule for profiles with the same demand and compatible color masks. -/

open E19H3Proof E19H3SmallTables E19H3SmallCases E19H3Case5Schedules E19H3Case5WideSchedule

namespace E19H3Case5ManyWitness

private def eraseMasks (p : List Vertex) : List Vertex :=
  p.map fun (a, _, d) => (a, 0, d)

private def compatibleMasks (p : List Vertex) (xs : List Nat) : Bool :=
  zipAll (fun (_, m, _) x => (m &&& x) == 0) p xs

private theorem bOn_eq_testBit (m t : Nat) (ht : t ≤ 6) : bOn m t = m.testBit t := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [bOn_eq_bitOn]
  unfold bitOn
  rw [pow2_eq_two_pow t ht]
  exact Bool.beq_eq_decide_eq (m / 2 ^ t % 2 : Nat) 1

private theorem compat_literal (m x : Nat) (h : m &&& x = 0) (t : Nat) (ht : t ≤ 6) (b : Bool) :
    (!bOn x t || (!bOn m t && b)) = (!bOn x t || b) := by
  have hbit := congrArg (fun n => n.testBit t) h
  rw [Nat.testBit_land, ← bOn_eq_testBit m t ht, ← bOn_eq_testBit x t ht] at hbit
  simp only [Nat.zero_testBit] at hbit
  cases hx : bOn x t <;> simp_all

private theorem checkVerts_restore (a b c d e f : Nat) (p : List Vertex) (xs : List Nat)
    (hrank : checkVerts 6 a b c d e f (eraseMasks p) xs = true)
    (hmask : compatibleMasks p xs = true) :
    checkVerts 6 a b c d e f p xs = true := by
  induction p generalizing xs with
  | nil => simpa [eraseMasks] using hrank
  | cons row p ih =>
    cases xs with
    | nil =>
      obtain ⟨x, m, n⟩ := row
      simp [eraseMasks, checkVerts] at hrank
    | cons s xs =>
      obtain ⟨x, m, n⟩ := row
      simp only [eraseMasks, List.map_cons, checkVerts, Bool.and_eq_true] at hrank ⊢
      simp only [compatibleMasks, zipAll, Bool.and_eq_true, Nat.beq_eq_true_eq] at hmask
      refine ⟨?_, ih xs hrank.2 hmask.2⟩
      have hh (i : Nat) (hi : i ≤ 6) (z : Bool) :=
        compat_literal m s hmask.1 i hi z
      simpa only [checkOneVert, hh 0 (by decide), hh 1 (by decide), hh 2 (by decide),
        hh 3 (by decide), hh 4 (by decide), hh 5 (by decide),
        show bOn 0 0 = false by rfl, show bOn 0 1 = false by rfl,
        show bOn 0 2 = false by rfl, show bOn 0 3 = false by rfl,
        show bOn 0 4 = false by rfl, show bOn 0 5 = false by rfl,
        Bool.not_false, Bool.true_and, show Nat.ble 6 4 = false by rfl,
        show Nat.ble 6 5 = false by rfl, Bool.false_or] using hrank.1

private theorem assignedMargins_erase (t sz : Nat) (p : List Vertex) (xs : List Nat) :
    assignedMargins t sz (eraseMasks p) xs = assignedMargins t sz p xs := by
  induction p generalizing xs with
  | nil => cases xs <;> rfl
  | cons row p ih =>
    obtain ⟨a, m, d⟩ := row
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [eraseMasks, List.map_cons, assignedMargins]
      rw [show p.map (fun (a, _, d) => (a, 0, d)) = eraseMasks p from rfl, ih]

private theorem checkFastRanks_restore (a b c d e f : Nat) (p : List Vertex) (xs : List Nat)
    (hrank : checkFastRanks a b c d e f (eraseMasks p) xs = true)
    (hmask : compatibleMasks p xs = true) :
    checkFastRanks a b c d e f p xs = true := by
  simp only [checkFastRanks, checkColorRanks, assignedMargins_erase, Bool.and_eq_true] at hrank ⊢
  obtain ⟨⟨⟨⟨⟨⟨hv, ha⟩, hb⟩, hc⟩, hd⟩, he⟩, hf⟩ := hrank
  exact ⟨⟨⟨⟨⟨⟨checkVerts_restore a b c d e f p xs hv hmask, ha⟩, hb⟩, hc⟩, hd⟩, he⟩, hf⟩

private def compatibleSchedule (p : List Vertex) (w : Nat) : Bool :=
  let code := w % 46656
  compatibleMasks (if code = 44790 then p else reorderedRows code p) (decode p.length (w / 46656))

theorem schedule_of_template (p : List Vertex) (w : Nat)
    (hrank : checkManyScheduleRanks (eraseMasks p) w = true)
    (hmask : compatibleSchedule p w = true) : checkManySchedule p w = true := by
  apply checkManySchedule_of_ranks
  have hz (code : Nat) : permutedMask code 0 = 0 := by
    simp only [permutedMask]
    apply Finset.sum_eq_zero
    intro j hj
    simp [bitOn]
  have he (code : Nat) :
      reorderedRows code (eraseMasks p) = eraseMasks (reorderedRows code p) := by
    simp only [reorderedRows, eraseMasks, List.map_map, Function.comp_def]
    apply List.map_congr_left
    rintro ⟨a, m, d⟩ h
    simp [hz]
  unfold compatibleSchedule at hmask
  unfold checkManyScheduleRanks at hrank ⊢
  have hl : (eraseMasks p).length = p.length := by simp [eraseMasks]
  dsimp only at hrank ⊢ hmask
  rw [hl] at hrank
  by_cases hc : w % 46656 = 44790
  · simp only [if_pos hc] at hrank
    simp only [if_pos hc] at hmask ⊢
    exact checkFastRanks_restore 6 6 6 6 3 3 _ _ hrank hmask
  · simp only [if_neg hc,
      Bool.and_eq_true, checkOrderedRanks] at hrank
    simp only [if_neg hc] at hmask
    simp only [if_neg hc, Bool.and_eq_true, checkOrderedRanks]
    have h := hrank.2
    rw [he] at h
    exact ⟨hrank.1, checkFastRanks_restore _ _ _ _ _ _ _ _ h hmask⟩

private structure ScheduleTemplate where
  shape : List Vertex
  witness : Nat

private def templateValid (t : ScheduleTemplate) : Bool :=
  checkManyScheduleRanks t.shape t.witness

private def forbiddenCode : List Vertex → Nat
  | [] => 0
  | (_, m, _) :: p => m ||| (forbiddenCode p <<< 6)

private theorem land_digit_zero (m tail z : Nat) (h : (m ||| (tail <<< 6)) &&& z = 0) :
    m &&& (z % 64) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hz := congrArg (fun n => n.testBit i) h
  rw [Nat.testBit_land, Nat.testBit_or, Nat.zero_testBit] at hz
  rw [Nat.testBit_land, show 64 = 2^6 by decide, Nat.testBit_mod_two_pow, Nat.zero_testBit]
  cases hm : m.testBit i <;> cases ht : z.testBit i <;> simp_all

private theorem land_tail_zero (m tail z : Nat) (h : (m ||| (tail <<< 6)) &&& z = 0) :
    tail &&& (z / 64) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hz := congrArg (fun n => n.testBit (i+6)) h
  rw [Nat.testBit_land, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_testBit] at hz
  simp only [show i + 6 ≥ 6 by omega, decide_true, Bool.true_and, Nat.add_sub_cancel] at hz
  rw [Nat.testBit_land, show 64 = 2^6 by decide, Nat.testBit_div_two_pow, Nat.zero_testBit]
  cases hm : tail.testBit i <;> cases ht : z.testBit (i+6) <;> simp_all

theorem compatibleMasks_of_packed (p : List Vertex) (z : Nat)
    (h : forbiddenCode p &&& z = 0) : compatibleMasks p (decode p.length z) = true := by
  induction p generalizing z with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a, m, d⟩ := v
    change (m ||| (forbiddenCode p <<< 6)) &&& z = 0 at h
    simp only [compatibleMasks, List.length_cons, decode, zipAll, Bool.and_eq_true,
      Nat.beq_eq_true_eq]
    exact ⟨land_digit_zero _ _ _ h, ih _ (land_tail_zero _ _ _ h)⟩

private def compatibleSchedulePacked (p : List Vertex) (w : Nat) : Bool :=
  if w % 46656 = 44790 then (forbiddenCode p &&& (w / 46656)) == 0
  else compatibleSchedule p w

theorem compatibleSchedule_of_packed (p : List Vertex) (w : Nat)
    (h : compatibleSchedulePacked p w = true) : compatibleSchedule p w = true := by
  by_cases hc : w % 46656 = 44790
  · simp only [compatibleSchedulePacked, if_pos hc, Nat.beq_eq_true_eq] at h
    simpa only [compatibleSchedule, if_pos hc] using compatibleMasks_of_packed p (w / 46656) h
  · simpa only [compatibleSchedulePacked, if_neg hc] using h

private def templateFits (p : List Vertex) (t : ScheduleTemplate) : Bool :=
  (eraseMasks p == t.shape) && compatibleSchedulePacked p t.witness

private def poolValid : Lean.RArray ScheduleTemplate → Bool
  | .leaf t => templateValid t
  | .branch _ left right => poolValid left && poolValid right

private theorem templateValid_of_get (pool : Lean.RArray ScheduleTemplate) (i : Nat)
    (h : poolValid pool = true) : templateValid (pool.get i) = true := by
  induction pool with
  | leaf t => exact h
  | branch pivot left right ihl ihr =>
    simp only [poolValid, Bool.and_eq_true] at h
    change templateValid ((pivot.ble i).rec (left.get i) (right.get i)) = true
    cases hp : pivot.ble i
    · exact ihl h.1
    · exact ihr h.2

private noncomputable def poolFits (pool : Lean.RArray ScheduleTemplate) (p : List Vertex) (i : Nat) : Bool :=
  templateFits p (pool.get i)

theorem schedule_of_pool_entry (pool : Lean.RArray ScheduleTemplate) (p : List Vertex) (i : Nat)
    (hpool : poolValid pool = true) (hfit : poolFits pool p i = true) :
    ∃ w, checkManySchedule p w = true := by
  let t := pool.get i
  have hrank := templateValid_of_get pool i hpool
  simp only [poolFits, templateFits, Bool.and_eq_true] at hfit
  obtain ⟨hshape, hmask⟩ := hfit
  have hshape' : eraseMasks p = t.shape := beq_iff_eq.mp hshape
  refine ⟨t.witness, schedule_of_template p t.witness ?_ (compatibleSchedule_of_packed _ _ hmask)⟩
  rw [hshape']
  exact hrank

theorem schedule_of_pool (pool : Lean.RArray ScheduleTemplate) (ps : List (List Vertex))
    (indices : List Nat) (hpool : poolValid pool = true)
    (hcheck : zipAll (poolFits pool) ps indices = true)
    (p : List Vertex) (hp : p ∈ ps) : ∃ w, checkManySchedule p w = true := by
  obtain ⟨i, hi⟩ := E19H3SmallCases.zipAll_exists _ _ _ hcheck hp
  exact schedule_of_pool_entry pool p i hpool hi

end E19H3Case5ManyWitness
end
section
/- Verify a schedule after the four-set joins a disjoint singleton color. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallTables E19H3SmallCases E19H3Case5Schedules
open E19H3Case5WideSchedule E19H3Case5ScheduleBridge E19H3Case5ManyWitness

namespace E19H3Case5MergeWitness

private def mergeAt (col : Fin 6) (i : Fin 7) : Fin 6 :=
  if h : i.val < 6 then ⟨i.val, h⟩ else col

theorem mergeAt_regular (col i : Fin 6) : mergeAt col i.castSucc = i := by
  simp [mergeAt, i.isLt]

theorem mergeAt_four (col : Fin 6) : mergeAt col 6 = col := by simp [mergeAt]

private noncomputable def mergedSupport (S : Fin 7 → Finset (Fin 13)) (col i : Fin 6) : Finset (Fin 13) :=
  if i = col then S i.castSucc ∪ S 6 else S i.castSucc

private def mergedSize (col i : Nat) : Nat := colorSize i + if i = col then 4 else 0

private def fourRow (a : Nat) : Bool := a % 2 == 1

private def mergeRows (p : List Vertex) (col selected : Nat) : List Vertex :=
  List.ofFn fun i : Fin p.length =>
    let (a, mask, _) := p[i.val]
    (a, mask ||| (if fourRow a then 2 ^ col else 0),
      a - if fourRow a || i.val == selected then 7 else 6)

private def checkMerge (p : List Vertex) (col selected w : Nat) : Bool :=
  let order := w % 46656
  let rows := reorderedRows order (mergeRows p col selected)
  let size := fun i => mergedSize col (orderDigit order i)
  orderValid order &&
    checkFastRanks (size 0) (size 1) (size 2) (size 3) (size 4) (size 5) rows
      (decode p.length (w / 46656))

theorem available_odd (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (hd4 : ∀ v : Fin 13, ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ 4)
    (v : Fin 13) : fourRow (available L b v) = decide (v ∈ b) := by
  have h := hd4 v
  by_cases hv : v ∈ b
  · simp [fourRow, available, hv]
    omega
  · simp [fourRow, available, hv, beq_eq_false_iff_ne]
    omega

theorem need_subset_six (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13)) (s t v : Fin 13) :
    neededSix L b s v ≤ needed L b t v := by
  unfold neededSix needed
  split_ifs <;> omega

set_option maxHeartbeats 500000 in
theorem close_of_merge (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hd4 : ∀ v : Fin 13, ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun a => 3 ≤ a.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun a' => (a ∩ a').Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c : ↑(L.filter fun a => 3 ≤ a.card) → Fin 7)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ A, A.1 ⊆ S (c A)) (hfour : S 6 = b)
    (hsz : ∀ i : Fin 6, (S i.castSucc).card ≤ colorSize i.val)
    (col : Fin 6) (hdis : Disjoint (S col.castSucc) b)
    (t : Fin 13) {r : Nat} (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (hneed : ∀ v, 0 < needed L b t v → ∃ i, vs i = v)
    (j : Fin r) (w : Nat)
    (hcheck : checkMerge (List.ofFn fun i => (available L b (vs i),
      maskOf (S ∘ Fin.castSucc) (vs i), needed L b t (vs i))) col.val j.val w = true) : False := by
  let C := mergeAt col ∘ c
  let T := mergedSupport S col
  have hsub (i : Fin 7) : S i ⊆ T (mergeAt col i) := by
    by_cases hi : i = 6
    · subst i
      rw [mergeAt_four, show T col = S col.castSucc ∪ S 6 by simp [T, mergedSupport]]
      exact subset_union_right
    · have hi' : i.val < 6 := by
        have hbnd := i.isLt
        have hh : i.val ≠ 6 := fun h => hi (Fin.ext h)
        omega
      let k : Fin 6 := ⟨i.val, hi'⟩
      have he : i = k.castSucc := Fin.ext rfl
      rw [he, mergeAt_regular]
      by_cases hk : k = col
      · simpa only [T, mergedSupport, if_pos hk] using
          (subset_union_left : S k.castSucc ⊆ S k.castSucc ∪ S 6)
      · simp [T, mergedSupport, hk]
  have hproper (A B : ↑(L.filter fun a => 3 ≤ a.card)) (hne : A ≠ B)
      (hint : (A.1 ∩ B.1).Nonempty) : C A ≠ C B := by
    intro he
    have hne' := hc A B hne hint
    obtain ⟨v, hv⟩ := hint
    obtain ⟨hvA, hvB⟩ := mem_inter.mp hv
    have hreg (i : Fin 7) (hi : i ≠ 6) : (mergeAt col i).val = i.val := by
      have hbound := i.isLt
      have hn : i.val ≠ 6 := fun h => hi (Fin.ext h)
      simp [mergeAt, show i.val < 6 by omega]
    change mergeAt col (c A) = mergeAt col (c B) at he
    by_cases ha : c A = 6
    · have hb' : c B ≠ 6 := fun h => hne' (ha.trans h.symm)
      rw [ha, mergeAt_four] at he
      have hcB : c B = col.castSucc := Fin.ext ((hreg _ hb').symm.trans (congrArg Fin.val he.symm))
      have hA := hS A hvA
      have hB := hS B hvB
      rw [ha, hfour] at hA
      rw [hcB] at hB
      exact disjoint_left.mp hdis hB hA
    · by_cases hb' : c B = 6
      · rw [hb', mergeAt_four] at he
        have hcA : c A = col.castSucc := Fin.ext ((hreg _ ha).symm.trans (congrArg Fin.val he))
        have hA := hS A hvA
        have hB := hS B hvB
        rw [hcA] at hA
        rw [hb', hfour] at hB
        exact disjoint_left.mp hdis hA hB
      · apply hne'
        apply Fin.ext
        rw [← hreg _ ha, ← hreg _ hb', he]
  have hT (i : Fin 6) : (T i).card ≤ mergedSize col.val i.val := by
    by_cases hi : i = col
    · subst i
      simp only [T, mergedSupport, mergedSize, hfour]
      exact (card_union_le _ _).trans (Nat.add_le_add (hsz _) hb4.le)
    · have hn : i.val ≠ col.val := fun he => hi (Fin.ext he)
      simpa only [T, mergedSupport, if_neg hi, mergedSize, if_neg hn, Nat.add_zero] using hsz i
  let code := w % 46656
  simp only [checkMerge, Bool.and_eq_true] at hcheck
  obtain ⟨horder, hcheck⟩ := hcheck
  let P := Equiv.ofBijective (orderAt code)
    (Finite.injective_iff_bijective.mp (orderAt_injective code horder))
  let size := fun (i : Fin 6) => mergedSize col.val (P i).val
  let mask := fun i : Fin r => maskOf (S ∘ Fin.castSucc) (vs i) |||
    (if vs i ∈ b then 2 ^ col.val else 0)
  have hmask (i : Fin r) (k : Fin 6) :
      bitOn (mask i) k.val = true ↔ vs i ∈ T k := by
    have hbnd : k.val ≤ 6 := by omega
    unfold mask
    rw [show bitOn (maskOf (S ∘ Fin.castSucc) (vs i) |||
        (if vs i ∈ b then 2 ^ col.val else 0)) k.val =
        (bitOn (maskOf (S ∘ Fin.castSucc) (vs i)) k.val ||
          (if vs i ∈ b then decide (col = k) else false)) from by
      unfold bitOn
      repeat rw [pow2_eq_two_pow _ hbnd]
      simp only [Bool.beq_eq_decide_eq, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_or]
      by_cases h : vs i ∈ b
      · simp [h, Nat.testBit_two_pow, Fin.ext_iff]
      · simp [h]]
    rw [bitOn_maskOf (by decide)]
    by_cases hk : k = col
    · simp [T, mergedSupport, hk, hfour]
    · have hn : col ≠ k := Ne.symm hk
      by_cases hv : vs i ∈ b <;> simp [T, mergedSupport, hk, hn, hv]
  have hrows :
      mergeRows (List.ofFn fun i => (available L b (vs i),
        maskOf (S ∘ Fin.castSucc) (vs i), needed L b t (vs i))) col.val j.val =
      List.ofFn (fun i => (available L b (vs i), mask i, neededSix L b (vs j) (vs i))) := by
    apply List.ext_getElem
    · simp [mergeRows]
    · intro n hn hn'
      simp only [mergeRows, List.getElem_ofFn, available_odd L b hd4]
      have hi (i : Fin r) : vs i = vs j ↔ i.val = j.val :=
        ⟨fun he => congrArg Fin.val (hinj he), fun he => congrArg vs (Fin.ext he)⟩
      simp only [mask, neededSix, mem_insert, hi]
      by_cases hnear : vs ⟨n, by simpa [mergeRows] using hn⟩ ∈ b <;>
        simp [hnear]
  let masks := fun i : Fin r => permutedMask code (mask i)
  have hbits (i : Fin r) (k : Fin 6) : bitOn (masks i) k.val = true ↔ vs i ∈ T (P k) := by
    rw [show bitOn (masks i) k.val = bitOn (mask i) (P k).val from bitOn_permutedMask _ _ _]
    exact hmask _ _
  have hrank : checkFastRanks (size 0) (size 1) (size 2) (size 3) (size 4) (size 5)
      (List.ofFn fun i => (available L b (vs i), masks i, neededSix L b (vs j) (vs i)))
      (decode r (w / 46656)) = true := by
    rw [hrows, List.length_ofFn, reorderedRows, List.map_ofFn] at hcheck
    exact hcheck
  exact close_of_checked_six_schedule L hsize hlin hcov b hb hb4 hb3 hMcore C hproper T
    (fun A => (hS A).trans (hsub _)) P size (fun i => hT (P i)) (vs j) vs hinj
    (fun v hv => hneed v (hv.trans_le (need_subset_six L b _ _ _))) masks hbits _
    (checkFastAll_of_ranks _ _ _ _ _ _ _ _ hrank)

end E19H3Case5MergeWitness
end
section
/- Test intersections of encoded blocks during the exact layout search. -/

open Finset

namespace E19H3Case5BitPartition

private abbrev Block := Finset (Fin 13)

private def blockPoints (A : Block) : List (Fin 13) :=
  (List.finRange 13).filter (fun i => decide (i ∈ A))

private def encodePoints : List (Fin 13) → Nat
  | [] => 0
  | i :: tail => (2 ^ i.val) ||| encodePoints tail

private def encodeBlock (A : Block) : Nat := encodePoints (blockPoints A)

private theorem testBit_encodePoints (l : List (Fin 13)) (n : Nat) :
    (encodePoints l).testBit n = decide (∃ v ∈ l, v.val = n) := by
  induction l with
  | nil => simp [encodePoints]
  | cons v l ih =>
    simp [encodePoints, Nat.testBit_or, Nat.testBit_two_pow, ih, List.mem_cons,
      or_and_right, exists_or]

private theorem mem_blockPoints (v : Fin 13) (A : Block) : v ∈ blockPoints A ↔ v ∈ A := by
  simp [blockPoints]

private theorem testBit_encodeBlock (A : Block) (n : Nat) :
    (encodeBlock A).testBit n = decide (∃ v ∈ A, v.val = n) := by
  simp only [encodeBlock, testBit_encodePoints, mem_blockPoints]

private theorem encodeBlock_inter (A B : Block) : encodeBlock A &&& encodeBlock B = encodeBlock (A ∩ B) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, testBit_encodeBlock, testBit_encodeBlock, testBit_encodeBlock, ← Bool.decide_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨v,hv,hvi⟩,⟨w,hw,hwi⟩⟩
    have hx : v = w := Fin.ext (hvi.trans hwi.symm)
    exact ⟨v,mem_inter.mpr ⟨hv,hx.symm ▸ hw⟩,hvi⟩
  · rintro ⟨v,hv,hi⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    exact ⟨⟨v,ha,hi⟩,⟨v,hb,hi⟩⟩

private def compatible (a b : Nat) : Bool :=
  let common := a &&& b
  (common &&& (common-1)) == 0

theorem compatible_of_linear (A B : Block) (h : (A ∩ B).card ≤ 1) :
    compatible (encodeBlock A) (encodeBlock B) = true := by
  unfold compatible
  rw [encodeBlock_inter]
  apply beq_iff_eq.mpr
  have hsize : (A ∩ B).card = 0 ∨ (A ∩ B).card = 1 := by omega
  rcases hsize with h0 | h1
  · rw [card_eq_zero.mp h0]
    decide
  · obtain ⟨v,hv⟩ := card_eq_one.mp h1
    have hv' : encodeBlock {v} = 2 ^ v.val := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_encodeBlock, Nat.testBit_two_pow]
    rw [hv,hv']
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hi : v.val = i
    · simp [hi]
    · simp [hi]

private theorem filter_blockPoints (A S : Block) (hsub : A ⊆ S) :
    (blockPoints S).filter (fun v => decide (v ∈ A)) = blockPoints A := by
  unfold blockPoints
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  rw [← Bool.decide_and]
  congr 1
  exact propext ⟨And.left, fun h => ⟨h,hsub h⟩⟩

private theorem blockPoints_card (A : Block) : (blockPoints A).length = A.card := by
  have he : (blockPoints A).toFinset = A := by
    ext v
    simp only [List.mem_toFinset, mem_blockPoints]
  have hn : (blockPoints A).Nodup := (List.nodup_finRange 13).filter _
  exact (List.toFinset_card_of_nodup hn).symm.trans (congrArg Finset.card he)

private theorem filter_difference (A S : Block) :
    (blockPoints S).filter (fun v => !(List.contains (blockPoints A) v)) = blockPoints (S \ A) := by
  unfold blockPoints
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  have h : (List.finRange 13 |>.filter fun i => decide (i ∈ A)).contains v = decide (v ∈ A) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [h]
  by_cases ha : v ∈ A <;> by_cases hs : v ∈ S <;> simp [ha,hs,mem_sdiff]

private def bitSplits (used : List Nat) (support : List (Fin 13)) : List (Nat × Nat) :=
  (support.sublistsLen 3).filterMap fun A =>
    let B := support.filter fun v => !A.contains v
    let a := encodePoints A
    let b := encodePoints B
    if used.all (fun x => compatible x a && compatible x b) then some (a,b) else none

theorem bitSplits_of_split (used : List Block) (S A B : Block)
    (hsub : A ⊆ S) (hA : A.card = 3) (hB : S \ A = B)
    (hlin : ∀ X ∈ used, (X ∩ A).card ≤ 1 ∧ (X ∩ B).card ≤ 1) :
    (encodeBlock A, encodeBlock B) ∈ bitSplits (used.map encodeBlock) (blockPoints S) := by
  have hsublist : List.Sublist (blockPoints A) (blockPoints S) := by
    rw [← filter_blockPoints _ _ hsub]
    exact List.filter_sublist
  have hmem : blockPoints A ∈ (blockPoints S).sublistsLen 3 :=
    List.mem_sublistsLen.mpr ⟨hsublist, (blockPoints_card A).trans hA⟩
  apply List.mem_filterMap.mpr
  refine ⟨blockPoints A,hmem,?_⟩
  simp only [filter_difference, hB]
  have hall : (used.map encodeBlock).all
      (fun x => compatible x (encodeBlock A) && compatible x (encodeBlock B)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
    exact Bool.and_eq_true_iff.mpr
      ⟨compatible_of_linear _ _ (hlin X hX).1, compatible_of_linear _ _ (hlin X hX).2⟩
  change (if (used.map encodeBlock).all
      (fun x => compatible x (encodeBlock A) && compatible x (encodeBlock B))
      then some (encodeBlock A,encodeBlock B) else none) = some (encodeBlock A,encodeBlock B)
  rw [if_pos hall]

end E19H3Case5BitPartition
end
section
/- Check whether six known supports split into the required linear triple blocks. -/

open Finset E19H3Proof E19H3SmallTables E19H3Case5Schedules E19H3Case5ProfileGeometry
open E19H3Case5ManyWitness

namespace E19H3Case5ExactLayout

private abbrev Block := Finset (Fin 13)

open E19H3Case5BitPartition (blockPoints encodeBlock bitSplits)

private def canPartition (b : Block) (S : Fin 6 → Block) : Bool :=
  let fixed := [b,S 4,S 5]
  let used := fixed.map encodeBlock
  decide (fixed.Pairwise (fun x y => (x ∩ y).card ≤ 1)) &&
    (bitSplits used (blockPoints (S 0))).any fun (a₀,b₀) =>
      let used₁ := used ++ [a₀,b₀]
      (bitSplits used₁ (blockPoints (S 1))).any fun (a₁,b₁) =>
        let used₂ := used₁ ++ [a₁,b₁]
        (bitSplits used₂ (blockPoints (S 2))).any fun (a₂,b₂) =>
          let used₃ := used₂ ++ [a₂,b₂]
          !(bitSplits used₃ (blockPoints (S 3))).isEmpty

theorem canPartition_of_split (b : Block) (S : Fin 6 → Block) (A B : Fin 4 → Block)
    (hUnion : ∀ i : Fin 4, S ⟨i.val, by omega⟩ = A i ∪ B i)
    (hdis : ∀ i, Disjoint (A i) (B i))
    (hA : ∀ i, (A i).card = 3)
    (hlin : (b :: S 4 :: S 5 :: [A 0,B 0,A 1,B 1,A 2,B 2,A 3,B 3]).Pairwise
      (fun x y => (x ∩ y).card ≤ 1)) : canPartition b S = true := by
  have hdiff (i : Fin 4) : S ⟨i.val, by omega⟩ \ A i = B i := by
    rw [hUnion]
    ext v
    simp only [mem_sdiff, mem_union]
    constructor
    · exact fun ⟨hv, hn⟩ => hv.resolve_left hn
    · exact fun hv => ⟨Or.inr hv, fun hv' => disjoint_left.mp (hdis i) hv' hv⟩
  have pick (i : Fin 4) (prev tail : List Block)
      (h : (prev ++ A i :: B i :: tail).Pairwise (fun x y => (x ∩ y).card ≤ 1)) :
      (encodeBlock (A i), encodeBlock (B i)) ∈ bitSplits (prev.map encodeBlock)
        (blockPoints (S ⟨i.val, by omega⟩)) := by
    refine E19H3Case5BitPartition.bitSplits_of_split _ _ _ _ ?_ (hA i) (hdiff i) ?_
    · rw [hUnion]
      exact subset_union_left
    · intro X hX
      obtain ⟨_,_,hh⟩ := List.pairwise_append.mp h
      exact ⟨hh X hX (A i) (by simp), hh X hX (B i) (by simp)⟩
  unfold canPartition
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (List.pairwise_append.mp hlin).1, ?_⟩
  apply List.any_eq_true.mpr
  refine ⟨_, pick 0 [b,S 4,S 5] _ hlin, ?_⟩
  apply List.any_eq_true.mpr
  refine ⟨_, pick 1 [b,S 4,S 5,A 0,B 0] _ hlin, ?_⟩
  apply List.any_eq_true.mpr
  refine ⟨_, pick 2 [b,S 4,S 5,A 0,B 0,A 1,B 1] _ hlin, ?_⟩
  have hlast := pick 3 [b,S 4,S 5,A 0,B 0,A 1,B 1,A 2,B 2] [] hlin
  have hn : ¬ (bitSplits ([b,S 4,S 5,A 0,B 0,A 1,B 1,A 2,B 2].map encodeBlock)
          (blockPoints (S 3))).isEmpty := by
    intro he
    have heq := List.isEmpty_iff.mp he
    change (encodeBlock (A 3), encodeBlock (B 3)) ∈
      bitSplits ([b,S 4,S 5,A 0,B 0,A 1,B 1,A 2,B 2].map encodeBlock) (blockPoints (S 3)) at hlast
    rw [heq] at hlast
    exact List.not_mem_nil hlast
  change (!(bitSplits ([b,S 4,S 5,A 0,B 0,A 1,B 1,A 2,B 2].map encodeBlock)
          (blockPoints (S 3))).isEmpty) = true
  cases h : (bitSplits ([b,S 4,S 5,A 0,B 0,A 1,B 1,A 2,B 2].map encodeBlock)
          (blockPoints (S 3))).isEmpty
  · rfl
  · exact False.elim (hn h)

theorem canPartition_map (e : Fin 13 ≃ Fin 13) (b : Block) (S : Fin 6 → Block)
    (A B : Fin 4 → Block)
    (hUnion : ∀ i : Fin 4, S ⟨i.val, by omega⟩ = A i ∪ B i)
    (hdis : ∀ i, Disjoint (A i) (B i))
    (hA : ∀ i, (A i).card = 3)
    (hlin : (b :: S 4 :: S 5 :: [A 0,B 0,A 1,B 1,A 2,B 2,A 3,B 3]).Pairwise
      (fun x y => (x ∩ y).card ≤ 1)) :
    canPartition (b.map e.toEmbedding) (fun i => (S i).map e.toEmbedding) = true := by
  apply canPartition_of_split _ _ (fun i => (A i).map e.toEmbedding) (fun i => (B i).map e.toEmbedding)
  · intro i
    rw [hUnion, map_union]
  · intro i
    exact (disjoint_map e.toEmbedding).mpr (hdis i)
  · intro i
    simpa only [card_map] using hA i
  · have hm := hlin.map (S := fun x y => (x ∩ y).card ≤ 1) (fun T => T.map e.toEmbedding) (fun X Y h => by
      rwa [← map_inter, card_map])
    exact hm

set_option maxHeartbeats 600000 in
theorem canPartition_of_coloring (L3 : Finset Block) (c : ↑L3 → Fin 7)
    (F : Fin 6 → Finset ↑L3) (S : Fin 6 → Block)
    (hF : ∀ i, F i = univ.filter fun A => c A = i.castSucc)
    (hS : ∀ i, S i = (F i).biUnion (·.1))
    (hcount : ∀ i : Fin 6, i.val < 4 → (F i).card = 2)
    (htriple : ∀ i : Fin 6, ∀ A ∈ F i, A.1.card = 3)
    (B T U : ↑L3) (hcB : c B = 6) (hcT : c T = 4) (hcU : c U = 5)
    (hT : S 4 = T.1) (hU : S 5 = U.1)
    (hlin : ∀ A D : ↑L3, A ≠ D → (A.1 ∩ D.1).card ≤ 1)
    (hproper : ∀ A D : ↑L3, A ≠ D → (A.1 ∩ D.1).Nonempty → c A ≠ c D)
    (e : Fin 13 ≃ Fin 13) :
    canPartition (B.1.map e.toEmbedding) (fun i => (S i).map e.toEmbedding) = true := by
  let idx (i : Fin 4) : Fin 6 := ⟨i.val, by omega⟩
  have choices (i : Fin 4) : ∃ A D : ↑L3, A ≠ D ∧ F (idx i) = {A,D} :=
    card_eq_two.mp (hcount (idx i) i.isLt)
  choose A D hne hpair using choices
  have hcol {i : Fin 4} {X : ↑L3} (hx : X = A i ∨ X = D i) :
      c X = (idx i).castSucc := by
    have hm : X ∈ F (idx i) := by simpa only [hpair, mem_insert, mem_singleton] using hx
    rw [hF] at hm
    exact (mem_filter.mp hm).2
  have hUnion (i : Fin 4) : S (idx i) = (A i).1 ∪ (D i).1 := by
    rw [hS, hpair]
    simp
  have hdis (i : Fin 4) : Disjoint (A i).1 (D i).1 := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hint
    exact hproper _ _ (hne i) hint ((hcol (Or.inl rfl)).trans (hcol (Or.inr rfl)).symm)
  have hA (i : Fin 4) : (A i).1.card = 3 :=
    htriple (idx i) (A i) (by rw [hpair]; exact mem_insert_self _ _)
  have hlin' {X Y : ↑L3} (hc : c X ≠ c Y) : (X.1 ∩ Y.1).card ≤ 1 :=
    hlin X Y (fun h => hc (congrArg c h))
  let pair (i : Fin 4) := [A i,D i]
  let pairs := (List.finRange 4).flatMap pair
  have hfirst : List.Pairwise (fun X Y : ↑L3 => (X.1 ∩ Y.1).card ≤ 1) [B,T,U] := by
    have hbt : c B ≠ c T := by rw [hcB, hcT]; decide
    have hbu : c B ≠ c U := by rw [hcB, hcU]; decide
    have htu : c T ≠ c U := by rw [hcT, hcU]; decide
    simp [hlin' hbt, hlin' hbu, hlin' htu]
  have hregular : pairs.Pairwise (fun X Y : ↑L3 => (X.1 ∩ Y.1).card ≤ 1) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · simp [pair, hlin _ _ (hne i)]
    · change (List.ofFn (fun i : Fin 4 => i)).Pairwise _
      apply List.pairwise_ofFn.mpr
      intro i j hij X hX Y hY
      apply hlin'
      rw [hcol (by simpa [pair] using hX), hcol (by simpa [pair] using hY)]
      exact fun h => (ne_of_lt hij) (Fin.ext (congrArg (Fin.val : Fin 7 → Nat) h))
  have hAll : List.Pairwise (fun X Y : ↑L3 => (X.1 ∩ Y.1).card ≤ 1) ([B,T,U] ++ pairs) := by
    apply List.pairwise_append.mpr
    refine ⟨hfirst, hregular, ?_⟩
    intro X hX Y hY
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hY
    have hy := hcol (by simpa [pair] using hi)
    apply hlin'
    rw [hy]
    have hvi := i.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    all_goals
      intro hn
      have hvn := congrArg Fin.val hn
      simp [hcB, hcT, hcU, idx] at hvn
      omega
  apply canPartition_map e B.1 S (fun i => (A i).1) (fun i => (D i).1) hUnion hdis hA
  rw [hT, hU]
  have hm := hAll.map (S := fun X Y : Block => (X ∩ Y).card ≤ 1) Subtype.val (fun _ _ h => h)
  exact hm

private def highMasks : List Nat :=
  (List.range 64).filter fun m => (List.range 6).countP (fun i => bOn m i) == 4

private def nearHighMasks : List Nat :=
  (List.range 64).filter fun m => (List.range 6).countP (fun i => bOn m i) == 3

theorem near_high_mask_mem_finset : ∀ F : Finset (Fin 6), F.card = 3 →
    (∑ i ∈ F, 2 ^ i.val) ∈ nearHighMasks := by decide +kernel

theorem high_mask_mem_finset : ∀ F : Finset (Fin 6), F.card = 4 →
    (∑ i ∈ F, 2 ^ i.val) ∈ highMasks := by decide +kernel

private def maskBit (mask : Nat) (i : Fin 6) : Nat := if bOn mask i.val then 1 else 0

private def feasibleNext (remaining : Nat) (counts : Fin 6 → Nat) (mask : Nat) : Bool :=
  (List.finRange 6).all fun i =>
    Nat.ble (maskBit mask i) (counts i) && Nat.ble (counts i) (remaining + maskBit mask i)

private def exactHighSuffix (lower : Nat) : Nat → (Fin 6 → Nat) → List (List Nat)
  | 0, _ => [[]]
  | n+1, counts => (highMasks.filter fun m => (Nat.ble lower m) && feasibleNext n counts m).flatMap fun m =>
      (exactHighSuffix m n (fun i => counts i - maskBit m i)).map (m :: ·)

theorem exactHighSuffix_complete (ms : List Nat) (lower : Nat) (counts : Fin 6 → Nat)
    (hs : ms.Pairwise (· ≤ ·)) (hm : ∀ m ∈ ms, m ∈ highMasks)
    (hl : ∀ m ∈ ms, lower ≤ m)
    (hc : ∀ i, ms.countP (fun m => bOn m i.val) = counts i) :
    ms ∈ exactHighSuffix lower ms.length counts := by
  induction ms generalizing lower counts with
  | nil => simp [exactHighSuffix]
  | cons m ms ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hc' (i : Fin 6) : maskBit m i + ms.countP (fun n => bOn n i.val) = counts i := by
      have h := hc i
      simpa [maskBit, List.countP_cons, Nat.add_comm] using h
    have hf : feasibleNext ms.length counts m = true := by
      apply List.all_eq_true.mpr
      intro i _
      have hb := hc' i
      have hlen : (ms.countP fun n => bOn n i.val) ≤ ms.length := List.countP_le_length
      exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (by omega), Nat.ble_eq.mpr (by omega)⟩
    apply List.mem_flatMap.mpr
    refine ⟨m, List.mem_filter.mpr ⟨hm m (by simp), ?_⟩, ?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (hl m (by simp)),hf⟩
    · apply List.mem_map.mpr
      refine ⟨ms, ih m _ htail (fun a ha => hm a (List.mem_cons_of_mem _ ha)) hhead ?_, rfl⟩
      intro i
      have := hc' i
      omega

private def supportsFromMasks (ms : List Nat) (i : Fin 6) : Block :=
  univ.filter fun v : Fin 13 => bOn (ms.getD v.val 0) i.val

private def observedFour (p : List Vertex) : Block :=
  univ.filter fun v : Fin 13 => (p.getD v.val (0,0,0)).1 % 2 == 1

private def fullLayout (p : List Vertex) (extra : List Nat) : Bool :=
  let masks := p.map (·.2.1) ++ extra
  (List.finRange 6).all (fun i => (List.finRange 6).all fun j =>
    !decide (i < j) || Nat.ble
      (masks.countP fun m => bOn m i.val && bOn m j.val)
      (blockCount i.val * blockCount j.val)) &&
  canPartition (observedFour p) (supportsFromMasks masks)

private theorem card_mask_count (ms : List Nat) (hlen : ms.length = 13) (test : Nat → Bool) :
    ((univ : Finset (Fin 13)).filter fun v => test (ms.getD v.val 0)).card = ms.countP test := by
  have hbound (v : Fin 13) : v.val < ms.length := hlen.symm ▸ v.isLt
  have hm : (List.finRange 13).map (fun v => ms.getD v.val 0) = ms := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj hms
      have hj' : j < 13 := hlen ▸ hms
      simp only [List.getElem_map, List.getElem_finRange]
      exact List.getD_eq_getElem _ _ hms
  have hu : (List.finRange 13).toFinset = (univ : Finset (Fin 13)) := by ext; simp
  rw [← hu, (List.nodup_finRange 13).card_eq_countP]
  conv => rhs; rw [← hm, List.countP_map]
  simp only [Function.comp_def, Bool.decide_coe]

private theorem card_support_count (ms : List Nat) (hlen : ms.length = 13) (i : Fin 6) :
    (supportsFromMasks ms i).card = ms.countP (fun m => bOn m i.val) :=
  card_mask_count ms hlen (fun m => bOn m i.val)

private theorem card_pair_count (ms : List Nat) (hlen : ms.length = 13) (i j : Fin 6) :
    (supportsFromMasks ms i ∩ supportsFromMasks ms j).card =
      (ms.countP fun m => bOn m i.val && bOn m j.val) := by
  have h : supportsFromMasks ms i ∩ supportsFromMasks ms j =
      (univ : Finset (Fin 13)).filter (fun v => bOn (ms.getD v.val 0) i.val &&
        bOn (ms.getD v.val 0) j.val) := by
    ext v
    simp only [supportsFromMasks, mem_inter, mem_filter, mem_univ, true_and, Bool.and_eq_true]
  rw [h, card_mask_count ms hlen (fun m => bOn m i.val && bOn m j.val)]

private def requiredSuffix (p : List Vertex) (i : Fin 6) : Nat :=
  colorSize i.val - p.countP (fun (_,m,_) => bOn m i.val)

private def canComplete (p : List Vertex) : Bool :=
  (exactHighSuffix 0 (13-p.length) (requiredSuffix p)).any (fullLayout p)

theorem canComplete_of_layout (p : List Vertex) (extra : List Nat)
    (hlen : p.length + extra.length = 13)
    (hs : extra.Pairwise (· ≤ ·)) (hm : ∀ m ∈ extra, m ∈ highMasks)
    (hsize : ∀ i, (supportsFromMasks (p.map (·.2.1) ++ extra) i).card = colorSize i.val)
    (hcap : ∀ i j, i ≠ j →
       (supportsFromMasks (p.map (·.2.1) ++ extra) i ∩
         supportsFromMasks (p.map (·.2.1) ++ extra) j).card ≤ blockCount i.val * blockCount j.val)
    (hpart : canPartition (observedFour p) (supportsFromMasks (p.map (·.2.1) ++ extra)) = true) :
    canComplete p = true := by
  apply List.any_eq_true.mpr
  have hlen' : 13-p.length = extra.length := by omega
  have hl' : (p.map (·.2.1) ++ extra).length = 13 := by
    simpa only [List.length_append, List.length_map]
  have hcount (i : Fin 6) : extra.countP (fun m => bOn m i.val) = requiredSuffix p i := by
    have hi := hsize i
    rw [card_support_count _ hl', List.countP_append, List.countP_map] at hi
    unfold requiredSuffix
    change (p.countP fun (_,m,_) => bOn m i.val) + extra.countP (fun m => bOn m i.val) =
      colorSize i.val at hi
    omega
  refine ⟨extra, hlen' ▸ exactHighSuffix_complete extra 0 _ hs hm (fun _ _ => Nat.zero_le _) hcount, ?_⟩
  simp only [fullLayout, Bool.and_eq_true]
  refine ⟨?_, hpart⟩
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  by_cases h : i < j
  · simp [h, Nat.ble_eq, ← card_pair_count _ hl', hcap i j (ne_of_lt h)]
  · simp [h]

end E19H3Case5ExactLayout
end
section
/- Extend the observed points to a complete numbering of a linear layout. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases E19H3SmallTables E19H3Case5Schedules E19H3Case5ProfileGeometry
open E19H3Case5ManyWitness E19H3Case5ExactLayout E19H3Case5MergeWitness
open E19H3Case5ScheduleBridge

namespace E19H3Case5LayoutRealize

private theorem mem_high_mask (S : Fin 6 → Block) (v : Fin 13)
    (h : (univ.filter fun i => v ∈ S i).card = 4) :
    maskOf S v ∈ highMasks := by
  have hm := high_mask_mem_finset (univ.filter fun i => v ∈ S i) h
  rw [maskOf_eq_sum_two_pow (by decide)]
  rw [← Finset.sum_filter]
  exact hm

set_option maxHeartbeats 800000 in
theorem canComplete_of_point_layout {r : Nat} (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (S : Fin 6 → Block) (b : Block) (a d : Fin r → Nat)
    (hnear : ∀ i, (a i % 2 == 1) = decide (vs i ∈ b))
    (hrest : ∀ v, (∀ i, vs i ≠ v) →
      v ∉ b ∧ (univ.filter fun i => v ∈ S i).card = 4)
    (hsize : ∀ i, (S i).card = colorSize i.val)
    (hcap : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ blockCount i.val * blockCount j.val)
    (hpart : ∀ e : Fin 13 ≃ Fin 13,
      canPartition (b.map e.toEmbedding) (fun i => (S i).map e.toEmbedding) = true) :
    canComplete (List.ofFn fun i => (a i, maskOf S (vs i), d i)) = true := by
  let p := List.ofFn fun i => (a i, maskOf S (vs i), d i)
  let active := List.ofFn vs
  let missing := (univ : Finset (Fin 13)) \ active.toFinset
  let rest := missing.toList.mergeSort (fun v w => decide (maskOf S v ≤ maskOf S w))
  let full := active ++ rest
  let extra := rest.map (maskOf S)
  have hactive : active.Nodup := List.nodup_ofFn.mpr hinj
  have hrestPerm : rest.Perm missing.toList := List.mergeSort_perm _ _
  have hrestMem (v : Fin 13) : v ∈ rest ↔ ∀ i, vs i ≠ v := by
    rw [hrestPerm.mem_iff]
    simp [missing, active, List.mem_ofFn]
  have hfullND : full.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hactive, hrestPerm.nodup_iff.mpr (nodup_toList _), ?_⟩
    intro v hv w hw he
    subst w
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hv
    exact (hrestMem v).mp hw i hi
  have hlen : full.length = 13 := by
    have hm := card_sdiff_of_subset (subset_univ active.toFinset)
    have ha := List.toFinset_card_of_nodup hactive
    have hl := hrestPerm.length_eq
    simp only [length_toList] at hl
    simp only [full, List.length_append, hl, missing, hm, ha, card_univ, Fintype.card_fin]
    have hbound : active.toFinset.card ≤ 13 := by
      simpa only [card_univ, Fintype.card_fin] using card_le_card (subset_univ active.toFinset)
    omega
  let f (i : Fin 13) : Fin 13 := full.get ⟨i.val, by simpa only [hlen] using i.isLt⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (Fin.val : Fin full.length → Nat) ((List.nodup_iff_injective_get.mp hfullND) h))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hpLength : p.length = r := List.length_ofFn
  have haLength : active.length = r := List.length_ofFn
  have he (i : Fin 13) (hi : i.val < r) : e i = vs ⟨i.val, hi⟩ := by
    change full[i.val] = vs _
    rw [List.getElem_append_left (haLength ▸ hi)]
    exact List.getElem_ofFn _
  have heRest (i : Fin 13) (hi : r ≤ i.val) : ∀ j, vs j ≠ e i := by
    apply (hrestMem _).mp
    change full[i.val] ∈ rest
    rw [List.getElem_append_right (haLength ▸ hi)]
    exact List.getElem_mem _
  have hS (i : Fin 6) : supportsFromMasks (p.map (·.2.1) ++ extra) i =
      (S i).map e.symm.toEmbedding := by
    ext v
    rw [mem_map_equiv]
    change (v ∈ (univ.filter fun j : Fin 13 =>
      bOn ((p.map (·.2.1) ++ extra).getD j.val 0) i.val)) ↔ e v ∈ S i
    simp only [mem_filter, mem_univ, true_and]
    have hmap : p.map (·.2.1) ++ extra = full.map (maskOf S) := by
      simp only [p, List.map_ofFn, active, full, extra, List.map_append]
      rfl
    rw [hmap, List.getD_eq_getElem _ _ (by simpa only [List.length_map, hlen] using v.isLt),
      List.getElem_map, bOn_eq_bitOn, bitOn_maskOf (by decide)]
    exact decide_eq_true_iff
  have hb : observedFour p = b.map e.symm.toEmbedding := by
    ext i
    rw [mem_map_equiv]
    change i ∈ (univ.filter fun v : Fin 13 => (p.getD v.val (0,0,0)).1 % 2 == 1) ↔ e i ∈ b
    simp only [mem_filter, mem_univ, true_and]
    by_cases hi : i.val < r
    · rw [List.getD_eq_getElem p _ (hpLength ▸ hi), he i hi]
      simp only [p, List.getElem_ofFn]
      change ((a ⟨i.val, hi⟩ % 2 == 1) = true ↔ vs ⟨i.val, hi⟩ ∈ b)
      rw [hnear]
      exact decide_eq_true_iff
    · have hnot := (hrest (e i) (heRest i (Nat.le_of_not_lt hi))).1
      rw [List.getD_eq_default p _ (hpLength ▸ Nat.le_of_not_lt hi)]
      simp [hnot]
  have hs : extra.Pairwise (· ≤ ·) := by
    have hm := List.pairwise_mergeSort
      (le := fun v w : Fin 13 => decide (maskOf S v ≤ maskOf S w))
      (fun x y z hxy hyz => decide_eq_true ((of_decide_eq_true hxy).trans (of_decide_eq_true hyz)))
      (fun x y => by simpa using le_total (maskOf S x) (maskOf S y)) missing.toList
    simpa only [extra, rest, List.pairwise_map, decide_eq_true_eq] using hm
  have hmem (m : Nat) (hm : m ∈ extra) : m ∈ highMasks := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    exact mem_high_mask S v (hrest v ((hrestMem v).mp hv)).2
  refine canComplete_of_layout p extra ?_ hs hmem ?_ ?_ ?_
  · simpa only [full, List.length_append, haLength, extra, List.length_map, hpLength] using hlen
  · intro i
    rw [hS, card_map]
    exact hsize i
  · intro i j hne
    rw [hS, hS, ← map_inter, card_map]
    exact hcap i j hne
  · rw [hb, show supportsFromMasks (p.map (·.2.1) ++ extra) =
        (fun i => (S i).map e.symm.toEmbedding) from funext hS]
    exact hpart e.symm


theorem near_high_mask_mem (S : Fin 6 → Block) (v : Fin 13)
    (h : (univ.filter fun i => v ∈ S i).card = 3) : maskOf S v ∈ nearHighMasks := by
  rw [maskOf_eq_sum_two_pow (by decide), ← Finset.sum_filter]
  exact near_high_mask_mem_finset _ h

theorem canComplete_append_near {r : Nat} (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (S : Fin 6 → Block) (b : Block) (a d : Fin r → Nat)
    (hnear : ∀ i, (a i % 2 == 1) = decide (vs i ∈ b))
    (v : Fin 13) (hv : v ∈ b) (hnv : ∀ i, vs i ≠ v)
    (hrest : ∀ w, w ≠ v → (∀ i, vs i ≠ w) →
      w ∉ b ∧ (univ.filter fun i => w ∈ S i).card = 4)
    (hsize : ∀ i, (S i).card = colorSize i.val)
    (hcap : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ blockCount i.val * blockCount j.val)
    (hpart : ∀ e : Fin 13 ≃ Fin 13,
      canPartition (b.map e.toEmbedding) (fun i => (S i).map e.toEmbedding) = true) :
    canComplete ((List.ofFn fun i => (a i, maskOf S (vs i), d i)) ++ [(3, maskOf S v, 0)]) = true := by
  let vs' := Fin.snoc (α := fun _ => Fin 13) (n := r) vs v
  let a' := Fin.snoc (α := fun _ => Nat) (n := r) a 3
  let d' := Fin.snoc (α := fun _ => Nat) (n := r) d 0
  have hinj' : Function.Injective vs' :=
    Fin.snoc_injective_of_injective hinj (fun ⟨i,hi⟩ => hnv i hi)
  have ho (i : Fin (r+1)) : (a' i % 2 == 1) = decide (vs' i ∈ b) := by
    induction i using Fin.lastCases with
    | last => simp [a', vs', hv]
    | cast i => simpa only [a', vs', Fin.snoc_castSucc] using hnear i
  have he (w : Fin 13) (hn : ∀ i, vs' i ≠ w) :
      w ∉ b ∧ (univ.filter fun i => w ∈ S i).card = 4 := by
    apply hrest w
    · exact (by simpa only [vs', Fin.snoc_last, ne_comm] using hn (Fin.last r))
    · intro i
      simpa only [vs', Fin.snoc_castSucc] using hn i.castSucc
  have h := canComplete_of_point_layout vs' hinj' S b a' d' ho he hsize hcap hpart
  simpa only [List.ofFn_succ', a', d', vs', Fin.snoc_castSucc, Fin.snoc_last,
    List.concat_eq_append] using h

end E19H3Case5LayoutRealize
end
section
/- Close Case 5 with three near and six outside degree-two points. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallCases E19H3Case2AClose
open E19H3Case5Incidence E19H3Case5Buckets E19H3Case5FarTwo
open E19H3Case5ManyProfiles E19H3Case5ManyWitness E19H3Case5ScheduleBridge

open E19H3SmallTables E19H3Case5ProfileOrder E19H3Case5ProfileGeometry E19H3Case5MergeWitness
open E19H3Case5ExactLayout E19H3Case5LayoutRealize

namespace E19H3Case5SaturatedSixCloseOrdered

set_option maxHeartbeats 2000000 in
theorem base_available :
    (E19H3Case5Schedules.profiles 0 3).all (fun p => p.all fun row => Nat.ble 7 row.1) = true := by
  decide +kernel

theorem profile_available (p : List E19H3Case5Schedules.Vertex)
    (hp : p ∈ profilesMany 0 3 6) (row : E19H3Case5Schedules.Vertex) (hr : row ∈ p) :
    7 ≤ row.1 := by
  unfold profilesMany at hp
  obtain ⟨base,hbase,hextra⟩ := List.mem_flatMap.mp hp
  split at hextra
  · obtain ⟨ms,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hextra).1
    rcases List.mem_append.mp hr with h | h
    · exact Nat.ble_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp base_available base hbase) row h)
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact (by decide : 7 ≤ 8)
  · simp at hextra

set_option maxHeartbeats 1200000 in
theorem close_given_tables : ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d := fun v => (L3.filter fun b => v ∈ b).card
  let ones := fun (s : Finset (Fin 13)) => (s.filter fun v => d v = 1).card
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
  L3.card = 11 →
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, d v ≤ 4) →
  ∀ (c3 : ↑(L3.erase b₁) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).card =
      if c.val < 4 then 2 else 1) →
  ∀ (t₄ t₅ : ↑(L3.erase b₁)), c3 t₄ = 4 → c3 t₅ = 5 →
  2 ≤ (b₁.filter fun v => d v ≤ 2).card →
  ones t₄.1 ≤ 1 →
  ones t₅.1 ≤ 1 →
  (∀ i : Fin 6, i.val < 4 →
    (b₁ ∩ ((Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = i).biUnion (·.1))).card ≤ 2) →
  (b₁.filter fun v => d v = 1).card = 0 →
  (b₁.filter fun v => d v = 2).card = 3 →
  ((univ \ b₁).filter fun v => d v = 2).card = 6 →
  (∀ p ∈ orderedProfiles (b₁.filter fun v => d v = 1).card (b₁.filter fun v => d v = 2).card
      ((univ \ b₁).filter fun v => d v = 2).card,
    (∃ w, checkManySchedule p w = true) ∨
      (∀ m ∈ nearHighMasks, canComplete (p ++ [(3,m,0)]) = false)) → False := by
  intro L L3 d ones hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4
    c hc hsz t u ht hu hlow hdt hdu hmeet hn10 hn23 hq26 lookup
  let T := L3.erase b
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb, by omega⟩
  have htriple : ∀ A ∈ T, A.card = 3 := by
    intro A hA
    obtain ⟨hne, hmem⟩ := mem_erase.mp hA
    exact le_antisymm (hb3 A (mem_filter.mp hmem).1 hne) (mem_filter.mp hmem).2
  let R (i : Fin 4) := (univ.filter fun A : ↑T => c A = ⟨i.val, by omega⟩).biUnion (·.1)
  obtain ⟨σ, hσ⟩ := exists_monotone_perm 4 (fun i => pointKey (available L b) (R i))
  let c7 (A : ↑L3) : Fin 7 :=
    if hA : A.1 = b then 6
    else
      let i := c ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩
      if hi : i.val < 4 then ⟨(σ.symm ⟨i.val, hi⟩).val, by omega⟩
      else ⟨i.val, by omega⟩
  let S7 (i : Fin 7) := (univ.filter fun A : ↑L3 => c7 A = i).biUnion (·.1)
  let S (i : Fin 6) := S7 ⟨i.val, by omega⟩
  obtain ⟨hc7, hc6, hct, hcu, hpairs, hbig, hS4, hS5, hcap, _⟩ :=
    build_c7_perm L L3 T rfl hlin b hbL3 rfl htriple c hc hsz t u ht hu σ
  change (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B) at hc7
  change (∀ A : ↑L3, c7 A = 6 ↔ A.1 = b) at hc6
  change (∀ i : Fin 4, S ⟨i.val, by omega⟩ = R (σ i)) at hbig
  change S 4 = t.1 at hS4
  change S 5 = u.1 at hS5
  have h6 : S7 6 = b := by
    ext v
    constructor
    · intro hv
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv
      rwa [(hc6 A).mp (mem_filter.mp hA).2] at hvA
    · intro hv
      let B : ↑L3 := ⟨b, hbL3⟩
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_univ B, (hc6 B).mpr rfl⟩, hv⟩
  have hd (v : Fin 13) : (univ.filter fun i : Fin 6 => v ∈ S i).card +
      (if v ∈ b then 1 else 0) = d v :=
    regular_color_count L3 c7 hc7 b v h6
  have hn (i : Fin 6) : (bucketSet b d S (.nearTwo i)).card ≤ if i.val < 4 then 2 else 1 := by
    have hsub : bucketSet b d S (.nearTwo i) ⊆ b ∩ S i := by
      intro v hv
      exact mem_inter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
    apply (card_le_card hsub).trans
    by_cases hi : i.val < 4
    · rw [if_pos hi, show S i = R (σ ⟨i.val, hi⟩) from hbig ⟨i.val, hi⟩]
      exact hmeet ⟨(σ ⟨i.val, hi⟩).val, by omega⟩ (σ ⟨i.val, hi⟩).isLt
    · rw [if_neg hi]
      have h45 : i = 4 ∨ i = 5 := by
        have hb := i.isLt
        rcases show i.val = 4 ∨ i.val = 5 by omega with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases h45 with rfl | rfl
      · rw [hS4]
        exact hlin b hb t.1 (mem_filter.mp (mem_erase.mp t.2).2).1 (mem_erase.mp t.2).1.symm
      · rw [hS5]
        exact hlin b hb u.1 (mem_filter.mp (mem_erase.mp u.2).2).1 (mem_erase.mp u.2).1.symm
  have hf (i : Fin 6) (hi : 4 ≤ i.val) : (bucketSet b d S (.farOne i)).card ≤ 1 := by
    have hle : (bucketSet b d S (.farOne i)).card ≤ ((S i).filter fun v => d v = 1).card :=
      card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).2.2, (mem_filter.mp hv).2.1⟩
    refine hle.trans ?_
    have h45 : i = 4 ∨ i = 5 := by
      have hb := i.isLt
      rcases show i.val = 4 ∨ i.val = 5 by omega with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases h45 with rfl | rfl
    · rw [hS4]
      exact hdt
    · rw [hS5]
      exact hdu
  have hmono (i j : Fin 6) (hi : i.val < 4) (hj : j.val < 4) (hij : i ≤ j) :
      (bucketSet b d S (.farOne i)).card ≤ (bucketSet b d S (.farOne j)).card := by
    have hbuck (k : Fin 6) : bucketSet b d S (.farOne k) =
        (S k).filter fun v => available L b v = 10 := by
      ext v
      rw [mem_filter, available_ten_iff]
      change (v ∈ ((univ \ b).filter fun v => d v = 1 ∧ v ∈ S k)) ↔
        v ∈ S k ∧ v ∉ b ∧ d v = 1
      simp only [mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    rw [hbuck, hbuck, show S i = R (σ ⟨i.val, hi⟩) from hbig ⟨i.val, hi⟩,
      show S j = R (σ ⟨j.val, hj⟩) from hbig ⟨j.val, hj⟩]
    exact first_count_le_of_key_le _ _ _ (hσ ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij)
  obtain ⟨heq, _, hz, _⟩ := low_degree_budget L hL3 b hb hb4 hb3 hd4 hW
  have hlo : 2 ≤ (b.filter fun v => d v = 1).card + (b.filter fun v => d v = 2).card :=
    hlow.trans heq.ge
  have hbudget := exact_deficit_budget L hL3 b hb hb4 hb3 hd4
  let n := fun j => (b.filter fun v => d v = j).card
  let q := fun j => ((univ \ b).filter fun v => d v = j).card
  change 3 * n 1 + 2 * n 2 + 4 * q 0 + 3 * q 1 + 2 * q 2 + (n 3 + q 3) = 18 at hbudget
  have hbud : 2 * q 2 + 4 * q 0 + 3 * q 1 ≤ 18 - 3 * n 1 - 2 * n 2 := by omega
  obtain ⟨s, r, vs, hinj, hneed, hprof⟩ :=
    E19H3Case5ManyRealize.realize L b S d rfl hd hcap hlo hz hbud hn hf hmono
  have horder := fitsOrder_of_points vs hinj S (available L b) (needed L b s ∘ vs)
    (fun v hv => hneed v (by unfold needed; split_ifs <;> omega))
    (fun i j hij => by rw [hbig i, hbig j]; exact hσ i j hij)
  let F (i : Fin 6) := univ.filter fun A : ↑L3 => c7 A = i.castSucc
  have hS (i : Fin 6) : S i = (F i).biUnion (·.1) := rfl
  have hFs (i : Fin 6) : (F i).card = blockCount i.val := by
    by_cases hi : i.val < 4
    · rw [blockCount, if_pos hi]
      exact hpairs ⟨i.val, hi⟩
    · have hi' : i = 4 ∨ i = 5 := by
        have hbnd := i.isLt
        rcases show i.val = 4 ∨ i.val = 5 by omega with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi' with rfl | rfl
      · let B : ↑L3 := ⟨t.1, (mem_erase.mp t.2).2⟩
        have hEq : F 4 = {B} := by
          ext A
          simp only [F, mem_filter, mem_univ, true_and, mem_singleton]
          change (c7 A = 4 ↔ A = B)
          exact (hct A).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        rw [hEq, card_singleton]
        rfl
      · let B : ↑L3 := ⟨u.1, (mem_erase.mp u.2).2⟩
        have hEq : F 5 = {B} := by
          ext A
          simp only [F, mem_filter, mem_univ, true_and, mem_singleton]
          change (c7 A = 5 ↔ A = B)
          exact (hcu A).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        rw [hEq, card_singleton]
        rfl
  have hExact (i : Fin 6) : (S i).card = colorSize i.val := by
    have hdj : ((F i : Finset ↑L3) : Set ↑L3).PairwiseDisjoint (fun A => A.1) := by
      intro A hA B hB hne
      apply disjoint_iff_inter_eq_empty.mpr
      apply not_nonempty_iff_eq_empty.mp
      intro hint
      exact hc7 A B hne hint ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    have htr (A : ↑L3) (hA : A ∈ F i) : A.1.card = 3 := by
      apply htriple
      refine mem_erase.mpr ⟨?_, A.2⟩
      intro he
      have co := ((hc6 A).mpr he).symm.trans (mem_filter.mp hA).2
      have hh := congrArg Fin.val co
      have hbnd := i.isLt
      change 6 = i.val at hh
      omega
    rw [hS i, card_biUnion hdj, sum_congr rfl htr, sum_const, smul_eq_mul, hFs i]
    unfold blockCount colorSize
    split_ifs <;> decide
  have hBound (i j : Fin 6) (hne : i ≠ j) :
      (S i ∩ S j).card ≤ blockCount i.val * blockCount j.val := by
    rw [hS i, hS j, ← hFs i, ← hFs j]
    apply support_intersection_bound
    intro A hA B hB
    have hAi := (mem_filter.mp hA).2
    have hBj := (mem_filter.mp hB).2
    exact hlin _ (mem_filter.mp A.2).1 _ (mem_filter.mp B.2).1 (fun he => by
      have he' : A = B := Subtype.ext he
      rw [he'] at hAi
      exact hne (Fin.ext (congrArg (Fin.val : Fin 7 → Nat) (hAi.symm.trans hBj))))
  have hgeom := fitsPairGeometry_of_points S vs hinj (available L b ∘ vs) (needed L b s ∘ vs)
    hExact hBound
  have hzeros : n 3 = 0 ∧ q 3 = 0 := by
    change n 1 = 0 at hn10
    change n 2 = 3 at hn23
    change q 2 = 6 at hq26
    omega
  let b2 := b.filter fun v => d v = 2
  have hbs : (b \ b2).card = 1 := by
    rw [card_sdiff_of_subset (filter_subset _ _), hb4]
    change 4 - (b.filter fun v => d v = 2).card = 1
    rw [hn23]
  obtain ⟨v, hev⟩ := card_eq_one.mp hbs
  have hv : v ∈ b \ b2 := by rw [hev]; simp
  obtain ⟨hvb, hvb2⟩ := mem_sdiff.mp hv
  have hvd : d v = 4 := by
    have hlo := hd v
    rw [if_pos hvb] at hlo
    have hne1 : d v ≠ 1 := by
      intro h
      have hp : 0 < (b.filter fun w => d w = 1).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hvb,h⟩⟩
      omega
    have hne2 : d v ≠ 2 := fun h => hvb2 (mem_filter.mpr ⟨hvb,h⟩)
    have hne3 : d v ≠ 3 := by
      intro h
      have hp : 0 < n 3 := card_pos.mpr ⟨v,mem_filter.mpr ⟨hvb,h⟩⟩
      have hz3 := hzeros.1
      omega
    have := hd4 v
    omega
  let p := List.ofFn fun i => (available L b (vs i), maskOf S (vs i), needed L b s (vs i))
  have hp0 : p ∈ profilesMany 0 3 6 := by
    change p ∈ profilesMany _ _ _ at hprof
    rwa [hn10, hn23, hq26] at hprof
  have hv' : available L b v = 3 := by
    change 12 - 2 * d v - (if v ∈ b then 1 else 0) = 3
    rw [hvd, if_pos hvb]
  have hvFresh (i : Fin r) : vs i ≠ v := by
    intro hi
    have hr := profile_available p hp0 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    change 7 ≤ available L b (vs i) at hr
    rw [hi, hv'] at hr
    omega
  have hrest (w : Fin 13) (hwv : w ≠ v) (hn : ∀ i, vs i ≠ w) :
      w ∉ b ∧ (univ.filter fun i => w ∈ S i).card = 4 := by
    have hz' : needed L b s w = 0 := by
      by_contra hm
      obtain ⟨i, hi⟩ := hneed w (Nat.pos_of_ne_zero hm)
      exact hn i hi
    have hwb : w ∉ b := by
      intro hw
      have hwb2 : w ∈ b2 := by
        by_contra h
        have hm : w ∈ b \ b2 := mem_sdiff.mpr ⟨hw,h⟩
        rw [hev, mem_singleton] at hm
        exact hwv hm
      have hdw := (mem_filter.mp hwb2).2
      change 12 - 2 * d w - (if w ∈ b then 1 else 0) -
        (if w ∈ b ∧ w ≠ s then 5 else 6) = 0 at hz'
      rw [hdw, if_pos hw] at hz'
      split_ifs at hz' <;> omega
    have hw3 : d w ≠ 3 := by
      intro he
      have hpos : 0 < q 3 :=
        card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hwb⟩, he⟩⟩
      have hq3 := hzeros.2
      omega
    have hdw : d w = 4 := by
      change 12 - 2 * d w - (if w ∈ b then 1 else 0) -
        (if w ∈ b ∧ w ≠ s then 5 else 6) = 0 at hz'
      rw [if_neg hwb, if_neg (fun h => hwb h.1)] at hz'
      have := hd4 w
      omega
    refine ⟨hwb, ?_⟩
    have hh := hd w
    rw [if_neg hwb, hdw] at hh
    simpa only [Nat.add_zero] using hh
  have hpart (e : Fin 13 ≃ Fin 13) :
      canPartition (b.map e.toEmbedding) (fun i => (S i).map e.toEmbedding) = true := by
    let B : ↑L3 := ⟨b, hbL3⟩
    let T' : ↑L3 := ⟨t.1, (mem_erase.mp t.2).2⟩
    let U' : ↑L3 := ⟨u.1, (mem_erase.mp u.2).2⟩
    apply canPartition_of_coloring L3 c7 F S (fun _ => rfl) hS ?_ ?_
      B T' U' ((hc6 B).mpr rfl) ((hct T').mpr rfl) ((hcu U').mpr rfl)
      hS4 hS5 ?_ hc7 e
    · intro i hi
      exact hpairs ⟨i.val, hi⟩
    · intro i X hX
      apply htriple
      have hbnd := i.isLt
      refine mem_erase.mpr ⟨fun he => ?_, X.2⟩
      have hh := congrArg (Fin.val : Fin 7 → Nat) (((hc6 X).mpr he).symm.trans (mem_filter.mp hX).2)
      change 6 = i.val at hh
      omega
    · intro X Y hne
      exact hlin _ (mem_filter.mp X.2).1 _ (mem_filter.mp Y.2).1 (fun h => hne (Subtype.ext h))
  have hm : maskOf S v ∈ nearHighMasks := by
    apply near_high_mask_mem
    have hh := hd v
    rw [if_pos hvb, hvd] at hh
    omega
  have hfull := canComplete_append_near vs hinj S b (available L b ∘ vs) (needed L b s ∘ vs)
    (fun i => available_odd L b hd4 _) v hvb hvFresh hrest hExact hBound hpart
  rcases lookup _ (mem_orderedProfiles _ _ _ _ hprof (by simpa only [List.length_ofFn, Fintype.card_fin] using Fintype.card_le_of_injective vs hinj) horder hgeom) with ⟨w, hw⟩ | hnone
  · apply close_of_many_profile_witness L hsize hlin hcov b hb hb4 hb3 hMcore c7 hc7
      (fun A => (hc6 A).mp) S7 (fun A v hv => mem_biUnion.mpr
        ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, hv⟩) hcap s vs hinj hneed w
    exact hw
  · have hx := hnone _ hm
    exact Bool.noConfusion (hfull.symm.trans hx)

end E19H3Case5SaturatedSixCloseOrdered
end

section
/- Use direct incidence counts in the ordered Case 5 profile tables. -/

open E19H3Proof E19H3SmallTables E19H3SmallCases E19H3Case5Schedules
open E19H3Case5ProfileGeometry E19H3Case5ProfileOrder E19H3Case5ManyWitness
open E19H3Case5ManyProfiles E19H3Case5OneProfiles

namespace E19H3Case5FiniteFast

private theorem bit (m i : Nat) (hi : i ≤ 6) : bOn m i = m.testBit i := by
  rw [bOn_eq_bitOn,bitOn,pow2_eq_two_pow i hi,← Nat.shiftRight_eq_div_pow,
    Bool.beq_eq_decide_eq,Nat.decide_shiftRight_mod_two_eq_one]

private def countSide (p : List Vertex) (i : Nat) (which : Nat → Bool) : Nat :=
  p.countP fun (a,m,_) => which a && m.testBit i

private def key (p : List Vertex) (i : Nat) : Nat :=
  256*countSide p i (· == 10) + 16*countSide p i (· == 7) + countSide p i (· == 8)

private def fastOrder (p : List Vertex) : Bool :=
  (List.range 3).all fun i => Nat.ble (key p i) (key p (i+1))

private def fastSupport (p : List Vertex) : Bool :=
  (List.range 6).all fun i => Nat.ble (p.countP fun (_,m,_) => m.testBit i) (colorSize i)

private def fastPair (p : List Vertex) : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      if i < j then
        let cap := blockCount i * blockCount j
        Nat.ble (p.countP (fun (_,m,_) => m.testBit i && m.testBit j)) cap &&
          Nat.ble (colorSize i + colorSize j)
            (p.countP (fun (_,m,_) => m.testBit i || m.testBit j) + (13 - p.length) + cap)
      else true

theorem order_eq (p : List Vertex) : fitsOrder p = fastOrder p := by
  unfold fitsOrder fastOrder
  rw [show List.range 3 = [0,1,2] from rfl]
  simp only [List.all_cons,List.all_nil,Bool.and_true,rowKey,key,countSide,
    show (0+1 : Nat) = 1 from rfl,show (1+1 : Nat) = 2 from rfl,show (2+1 : Nat) = 3 from rfl,
    bit _ 0 (by decide),bit _ 1 (by decide),bit _ 2 (by decide),bit _ 3 (by decide)]

theorem support_eq (p : List Vertex) : fitsSupport p = fastSupport p := by
  unfold fitsSupport fastSupport colorSize
  rw [show List.range 6 = [0,1,2,3,4,5] from rfl]
  simp only [List.all_cons,List.all_nil,Bool.and_true,bit _ 0 (by decide),bit _ 1 (by decide),
    bit _ 2 (by decide),bit _ 3 (by decide),bit _ 4 (by decide),bit _ 5 (by decide)]

theorem pair_eq (p : List Vertex) : fitsPairGeometry p = fastPair p := by
  unfold fitsPairGeometry fastPair
  simp only [common_columns,joined_columns]
  rw [show List.range 6 = [0,1,2,3,4,5] from rfl]
  simp only [List.all_cons,List.all_nil,Bool.and_true,bit _ 0 (by decide),bit _ 1 (by decide),
    bit _ 2 (by decide),bit _ 3 (by decide),bit _ 4 (by decide),bit _ 5 (by decide)]

private def fastProfiles (n1 n2 count : Nat) : List (List Vertex) :=
  (((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * count + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      ((orderedMasks 0 count).map fun ms => p ++ ms.map (fun m => (8,m,2))).filter fastSupport
    else []).filter fun p => fastOrder p && fastPair p

private def fastPrefixProfiles (n1 n2 count first : Nat) : List (List Vertex) :=
  (((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      ((orderedMasks first count).map fun ms => p ++ (first :: ms).map (fun m => (8,m,2))).filter fastSupport
    else []).filter fun p => fastOrder p && fastPair p

theorem profiles_eq (n1 n2 count : Nat) :
    orderedProfiles n1 n2 count = fastProfiles n1 n2 count := by
  simp only [orderedProfiles,fastProfiles,order_eq,pair_eq,
    show fitsSupport = fastSupport from funext support_eq]

theorem prefix_eq (n1 n2 count first : Nat) :
    orderedPrefixProfiles n1 n2 count first = fastPrefixProfiles n1 n2 count first := by
  simp only [orderedPrefixProfiles,fastPrefixProfiles,order_eq,pair_eq,
    show fitsSupport = fastSupport from funext support_eq]

end E19H3Case5FiniteFast
end
section
/- Skip partial Case 5 profiles that cannot complete the paired-color order. -/

open E19H3Case5Schedules E19H3Case5TightOne E19H3Case5ManyProfiles
open E19H3Case5ProfileOrder E19H3Case5FiniteFast
open E19H3Case5OneProfiles (outsideDeficit)

namespace E19H3Case5OrderPrune

private def accepted (p : List Vertex) : Bool := (fastOrder p && fastPair p) && fastSupport p

private def row (m : Nat) : Vertex := (8,m,2)

private def canFinish (p : List Vertex) (rest : Nat) : Bool :=
  (List.range 3).all fun i => (List.range 4).all fun j =>
    if i < j then Nat.ble (key p i) (key p j + rest) else true

private theorem key_append (p : List Vertex) (ms : List Nat) (i : Nat) :
    key (p ++ ms.map row) i =
      key p i + ms.countP (fun m => m.testBit i) := by
  simp only [key,countSide,List.countP_append,List.countP_map,Function.comp_def,row]
  simp only [show (8 == 10 : Bool) = false from rfl,
    show (8 == 7 : Bool) = false from rfl,show (8 == 8 : Bool) = true from rfl,
    Bool.false_and,Bool.true_and,List.countP_false,Function.const_apply,Nat.add_zero]
  omega

private theorem ordered_le (p : List Vertex) (i j : Nat) (hij : i ≤ j) (hj : j < 4)
    (h : fastOrder p = true) : key p i ≤ key p j := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    simp [he]
  | succ j ih =>
    by_cases he : i = j + 1
    · simp [he]
    · have hj' : j ∈ List.range 3 := List.mem_range.mpr (by omega)
      exact (ih (by omega) (by omega)).trans (Nat.ble_eq.mp (List.all_eq_true.mp h j hj'))

private theorem canFinish_of_fits (p : List Vertex) (ms : List Nat)
    (hf : accepted (p ++ ms.map row) = true) :
    canFinish p ms.length = true := by
  have ho := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j hj
  by_cases hij : i < j
  · rw [if_pos hij,Nat.ble_eq]
    have hh := ordered_le (p ++ ms.map row) i j hij.le (List.mem_range.mp hj) ho
    rw [key_append,key_append] at hh
    have hcount := List.countP_le_length (p := fun m => m.testBit j) (l := ms)
    omega
  · simp [hij]

private theorem ordered_length (lo n : Nat) {xs : List Nat}
    (h : xs ∈ orderedMasks lo n) : xs.length = n := by
  induction n generalizing lo xs with
  | zero =>
    simp only [orderedMasks,List.mem_singleton] at h
    simp [h]
  | succ n ih =>
    obtain ⟨m,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨ms,hms,rfl⟩ := List.mem_map.mp hm
    simp [ih m hms]

private def bounded : Nat → Nat → List Vertex → List (List Nat)
  | 0, _, _ => [[]]
  | n+1, lo, p =>
    (farTwoMasks.filter fun m => lo ≤ m).flatMap fun m =>
      let next := p ++ [row m]
      if canFinish next n then (bounded n m next).map (m :: ·) else []

private theorem bounded_eq (n lo : Nat) (p : List Vertex) :
    (orderedMasks lo n).filter (fun ms => accepted (p ++ ms.map row)) =
      (bounded n lo p).filter (fun ms => accepted (p ++ ms.map row)) := by
  induction n generalizing lo p with
  | zero => rfl
  | succ n ih =>
    simp only [orderedMasks,bounded,List.filter_flatMap]
    apply List.flatMap_congr
    intro m _
    by_cases hm : canFinish (p ++ [row m]) n = true
    · simp only [if_pos hm,List.filter_map,Function.comp_def,List.map_cons]
      exact congrArg (List.map (m :: ·)) (by
        simpa only [List.append_assoc,List.singleton_append] using ih m (p ++ [row m]))
    · simp only [if_neg hm,List.filter_nil,List.filter_map]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro ms hms
      obtain ⟨tail,htail,_⟩ := List.mem_map.mp hms
      obtain ⟨ht,hfit⟩ := List.mem_filter.mp htail
      change accepted (p ++ (m :: tail).map row) = true at hfit
      have hfit' : accepted ((p ++ [row m]) ++ tail.map row) = true := by
        simpa only [List.append_assoc,List.singleton_append,List.map_cons] using hfit
      exact hm ((ordered_length _ _ ht) ▸ canFinish_of_fits _ _ hfit')

private def prunedPrefix (n1 n2 count first : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      ((bounded count first pre).map fun ms => pre ++ ms.map row).filter accepted
    else []

theorem prefix_eq (n1 n2 count first : Nat) :
    orderedPrefixProfiles n1 n2 count first = prunedPrefix n1 n2 count first := by
  rw [E19H3Case5FiniteFast.prefix_eq]
  unfold fastPrefixProfiles prunedPrefix
  simp only [List.filter_flatMap]
  apply List.flatMap_congr
  intro p _
  split
  · simp only [List.filter_filter,List.filter_map,Function.comp_def]
    have hrow (ms : List Nat) : p ++ (first :: ms).map (fun m => (8,m,2)) =
        (p ++ [row first]) ++ ms.map row := by
      simp only [List.map_cons,List.append_assoc,List.singleton_append]
      rfl
    simp only [hrow]
    exact congrArg (List.map (fun ms => (p ++ [row first]) ++ ms.map row))
      (bounded_eq count first (p ++ [row first]))
  · simp

private def prunedSecond (n1 n2 count first second : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 2) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧ first ≤ second then
      let pre := p ++ [row first,row second]
      if canFinish pre count then
        ((bounded count second pre).map fun ms => pre ++ ms.map row).filter accepted
      else []
    else []

theorem mem_prunedSecond (n1 n2 count first : Nat) (p : List Vertex)
    (hp : p ∈ orderedPrefixProfiles n1 n2 (count+1) first) :
    ∃ second ∈ farTwoMasks, p ∈ prunedSecond n1 n2 count first second := by
  rw [prefix_eq] at hp
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
  split at hp
  next hbound =>
    obtain ⟨hp,hfit⟩ := List.mem_filter.mp hp
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hp
    change xs ∈ (farTwoMasks.filter fun m => first ≤ m).flatMap (fun m =>
      if canFinish ((q ++ [row first]) ++ [row m]) count then
        (bounded count m ((q ++ [row first]) ++ [row m])).map (m :: ·) else []) at hxs
    obtain ⟨second,hsecond,ht⟩ := List.mem_flatMap.mp hxs
    obtain ⟨hmask,horder⟩ := List.mem_filter.mp hsecond
    split at ht
    next hcan =>
      obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp ht
      refine ⟨second,hmask,List.mem_flatMap.mpr ⟨q,hq,?_⟩⟩
      have hguard : 2 * (count+2) + outsideDeficit (n1+n2) q ≤ 18-3*n1-2*n2 ∧ first ≤ second :=
        ⟨hbound,of_decide_eq_true horder⟩
      simp only [hguard,if_true]
      have hpreeq : q ++ [row first,row second] = (q ++ [row first]) ++ [row second] := by
        rw [List.append_assoc]
        rfl
      rw [hpreeq,if_pos hcan]
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ys,hys,?_⟩,hfit⟩
      simp [List.map_cons,List.append_assoc]
    · simp at ht
  · simp at hp

end E19H3Case5OrderPrune
end

section

/- Exact exclusions for the normalized saturated profiles. -/

open E19H3Case5ExactLayout E19H3Case5Schedules

namespace E19H3Case5ExactSixCertificate


private def excluded0 : List Vertex := [(7, 2, 1), (7, 4, 2), (7, 8, 2), (8, 3, 2), (8, 5, 2), (8, 9, 2), (8, 9, 2), (8, 17, 2), (8, 33, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded0_ok :
    nearHighMasks.all (fun m => !canComplete (excluded0 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded1 : List Vertex := [(7, 2, 1), (7, 4, 2), (7, 8, 2), (8, 3, 2), (8, 5, 2), (8, 9, 2), (8, 17, 2), (8, 17, 2), (8, 33, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded1_ok :
    nearHighMasks.all (fun m => !canComplete (excluded1 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded2 : List Vertex := [(7, 2, 1), (7, 4, 2), (7, 8, 2), (8, 3, 2), (8, 5, 2), (8, 9, 2), (8, 17, 2), (8, 33, 2), (8, 33, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded2_ok :
    nearHighMasks.all (fun m => !canComplete (excluded2 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded3 : List Vertex := [(7, 4, 1), (7, 8, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 18, 2), (8, 34, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded3_ok :
    nearHighMasks.all (fun m => !canComplete (excluded3 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded4 : List Vertex := [(7, 4, 1), (7, 8, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 6, 2), (8, 18, 2), (8, 34, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded4_ok :
    nearHighMasks.all (fun m => !canComplete (excluded4 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded5 : List Vertex := [(7, 4, 1), (7, 8, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 10, 2), (8, 18, 2), (8, 34, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded5_ok :
    nearHighMasks.all (fun m => !canComplete (excluded5 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded6 : List Vertex := [(7, 4, 1), (7, 8, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 18, 2), (8, 18, 2), (8, 34, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded6_ok :
    nearHighMasks.all (fun m => !canComplete (excluded6 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded7 : List Vertex := [(7, 4, 1), (7, 8, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 18, 2), (8, 34, 2), (8, 34, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded7_ok :
    nearHighMasks.all (fun m => !canComplete (excluded7 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded8 : List Vertex := [(7, 32, 1), (7, 4, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 10, 2), (8, 18, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded8_ok :
    nearHighMasks.all (fun m => !canComplete (excluded8 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded9 : List Vertex := [(7, 32, 1), (7, 4, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 10, 2), (8, 10, 2), (8, 18, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded9_ok :
    nearHighMasks.all (fun m => !canComplete (excluded9 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded10 : List Vertex := [(7, 32, 1), (7, 4, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 10, 2), (8, 18, 2), (8, 18, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded10_ok :
    nearHighMasks.all (fun m => !canComplete (excluded10 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded11 : List Vertex := [(7, 32, 1), (7, 4, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 10, 2), (8, 18, 2), (8, 34, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded11_ok :
    nearHighMasks.all (fun m => !canComplete (excluded11 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded12 : List Vertex := [(7, 32, 1), (7, 8, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 6, 2), (8, 20, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded12_ok :
    nearHighMasks.all (fun m => !canComplete (excluded12 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded13 : List Vertex := [(7, 32, 1), (7, 8, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 12, 2), (8, 20, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded13_ok :
    nearHighMasks.all (fun m => !canComplete (excluded13 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded14 : List Vertex := [(7, 32, 1), (7, 8, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 20, 2), (8, 20, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded14_ok :
    nearHighMasks.all (fun m => !canComplete (excluded14 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded15 : List Vertex := [(7, 32, 1), (7, 8, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 20, 2), (8, 36, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded15_ok :
    nearHighMasks.all (fun m => !canComplete (excluded15 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded16 : List Vertex := [(7, 16, 1), (7, 4, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 10, 2), (8, 34, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded16_ok :
    nearHighMasks.all (fun m => !canComplete (excluded16 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded17 : List Vertex := [(7, 16, 1), (7, 4, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 10, 2), (8, 10, 2), (8, 34, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded17_ok :
    nearHighMasks.all (fun m => !canComplete (excluded17 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded18 : List Vertex := [(7, 16, 1), (7, 4, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 10, 2), (8, 18, 2), (8, 34, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded18_ok :
    nearHighMasks.all (fun m => !canComplete (excluded18 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded19 : List Vertex := [(7, 16, 1), (7, 4, 2), (7, 8, 2), (8, 3, 2), (8, 3, 2), (8, 6, 2), (8, 10, 2), (8, 34, 2), (8, 34, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded19_ok :
    nearHighMasks.all (fun m => !canComplete (excluded19 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded20 : List Vertex := [(7, 16, 1), (7, 8, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 6, 2), (8, 36, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded20_ok :
    nearHighMasks.all (fun m => !canComplete (excluded20 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded21 : List Vertex := [(7, 16, 1), (7, 8, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 12, 2), (8, 36, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded21_ok :
    nearHighMasks.all (fun m => !canComplete (excluded21 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded22 : List Vertex := [(7, 16, 1), (7, 8, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 20, 2), (8, 36, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded22_ok :
    nearHighMasks.all (fun m => !canComplete (excluded22 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded23 : List Vertex := [(7, 16, 1), (7, 8, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 36, 2), (8, 36, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded23_ok :
    nearHighMasks.all (fun m => !canComplete (excluded23 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded24 : List Vertex := [(7, 16, 1), (7, 32, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 6, 2), (8, 12, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded24_ok :
    nearHighMasks.all (fun m => !canComplete (excluded24 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded25 : List Vertex := [(7, 16, 1), (7, 32, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 12, 2), (8, 12, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded25_ok :
    nearHighMasks.all (fun m => !canComplete (excluded25 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded26 : List Vertex := [(7, 16, 1), (7, 32, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 12, 2), (8, 20, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded26_ok :
    nearHighMasks.all (fun m => !canComplete (excluded26 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded27 : List Vertex := [(7, 16, 1), (7, 32, 2), (7, 8, 2), (8, 5, 2), (8, 5, 2), (8, 6, 2), (8, 6, 2), (8, 12, 2), (8, 36, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem excluded27_ok :
    nearHighMasks.all (fun m => !canComplete (excluded27 ++ [(3,m,0)])) = true := by decide +kernel

private def excluded : List (List Vertex) := [excluded0, excluded1, excluded2, excluded3, excluded4, excluded5, excluded6, excluded7, excluded8, excluded9, excluded10, excluded11, excluded12, excluded13, excluded14, excluded15, excluded16, excluded17, excluded18, excluded19, excluded20, excluded21, excluded22, excluded23, excluded24, excluded25, excluded26, excluded27]

theorem excluded_impossible (p : List Vertex) (hp : p ∈ excluded)
    (m : Nat) (hm : m ∈ nearHighMasks) : canComplete (p ++ [(3,m,0)]) = false := by
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded0_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded1_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded2_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded3_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded4_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded5_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded6_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded7_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded8_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded9_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded10_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded11_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded12_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded13_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded14_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded15_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded16_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded17_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded18_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded19_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded20_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded21_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded22_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded23_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded24_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded25_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded26_ok m hm
  · simpa only [Bool.not_eq_true_eq_eq_false] using List.all_eq_true.mp excluded27_ok m hm

end E19H3Case5ExactSixCertificate

end


/-! Count bits with four table reads for masks of at most sixteen bits. -/

namespace E19PackedMaskPop

private def nibble (n : Nat) : Nat := (0x8da691691448 >>> (3 * (n % 16))) % 8

private theorem nibble_eq (n : Nat) (h : n < 16) : nibble n = n.bitIndices.length := by
  have fixed : ∀ i : Fin 16, nibble i.val = i.val.bitIndices.length := by decide +kernel
  exact fixed ⟨n,h⟩

private theorem half (n : Nat) : n.bitIndices.length = (n / 2).bitIndices.length + n % 2 := by
  have hn := Nat.bit_decide_mod_two_eq_one_shiftRight_one n
  rw [Nat.shiftRight_eq_div_pow,show 2^1 = 2 from rfl] at hn
  conv_lhs => rw [← hn]
  by_cases he : n % 2 = 1
  · simp only [he,decide_true,Nat.bitIndices_bit_true,List.length_cons,List.length_map]
  · have hz : n % 2 = 0 := by omega
    rw [decide_eq_false he,hz,Nat.bitIndices_bit_false,List.length_map,Nat.add_zero]

private theorem split (k n : Nat) : n.bitIndices.length =
    (n % 2^k).bitIndices.length + (n / 2^k).bitIndices.length := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [pow_succ',half n,half (n % (2 * 2^k)),Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd n (dvd_mul_right 2 (2^k)),← Nat.div_div_eq_div_mul,ih (n/2)]
    omega

private def count (n : Nat) : Nat :=
  if n < 65536 then nibble n + nibble (n / 16) + nibble (n / 256) + nibble (n / 4096)
  else n.bitIndices.length

theorem count_eq (n : Nat) : count n = n.bitIndices.length := by
  unfold count
  split
  next hn =>
    have key (m : Nat) : nibble m = (m % 16).bitIndices.length := by
      rw [← nibble_eq _ (Nat.mod_lt _ (by decide : 0 < 16))]
      simp only [nibble,Nat.mod_mod]
    have first := split 4 n
    have second := split 4 (n / 16)
    have third := split 4 (n / 256)
    simp only [show (2^4 : Nat) = 16 from rfl,Nat.div_div_eq_div_mul] at first second third
    norm_num at first second third
    have last : n / 4096 < 16 := by omega
    rw [key n,key (n/16),key (n/256),nibble_eq _ last]
    omega
  · rfl

end E19PackedMaskPop

/-! Verify Case 5 pair incidence with six packed columns. -/

open E19H3Case5Schedules E19H3Case5ManyProfiles E19H3Case5OneProfiles
open E19H3Case5ProfileGeometry E19H3Case5ProfileOrder E19H3Case5ManyWitness
open E19H3Case5FiniteFast E19H3Case5OrderPrune

namespace E19H3Case5PackedGeometry

private def pack (f : Vertex → Bool) : List Vertex → Nat
  | [] => 0
  | a :: rest => Nat.bit (f a) (pack f rest)

private def pop (n : Nat) : Nat := E19PackedMaskPop.count n

private theorem pack_pop (f : Vertex → Bool) (p : List Vertex) :
    pop (pack f p) = p.countP f := by
  induction p with
  | nil => simp [pack,pop,E19PackedMaskPop.count_eq,Nat.bitIndices_zero]
  | cons a p ih =>
    have hh : (pack f p).bitIndices.length = p.countP f := by
      simpa only [pop,E19PackedMaskPop.count_eq] using ih
    cases h : f a <;> simp [pop,E19PackedMaskPop.count_eq,pack,h,Nat.bitIndices_bit_true,
      Nat.bitIndices_bit_false,hh]

private theorem pack_and (p : List Vertex) (f g : Vertex → Bool) :
    pack f p &&& pack g p = pack (fun a => f a && g a) p := by
  induction p with
  | nil => simp [pack]
  | cons a p ih => simp only [pack,Nat.land_bit,ih]

private theorem count_union (p : List Vertex) (f g : Vertex → Bool) :
    p.countP (fun x => f x || g x) =
      p.countP f + p.countP g - p.countP (fun x => f x && g x) := by
  suffices h : p.countP (fun x => f x || g x) + p.countP (fun x => f x && g x) =
      p.countP f + p.countP g by omega
  induction p with
  | nil => rfl
  | cons a l ih =>
    cases hf : f a <;> cases hg : g a <;>
      simp [List.countP_cons,hf,hg] <;> omega

private def col (p : List Vertex) (i : Nat) : Nat := pack (fun (_,m,_) => m.testBit i) p

private def force (n : Nat) (next : Nat → Bool) : Bool :=
  match n with
  | 0 => next 0
  | n+1 => next (n+1)

private theorem force_eq (n : Nat) (next : Nat → Bool) : force n next = next n := by
  cases n <;> rfl

private def withCols (p : List Vertex) (next : List Nat → Bool) : Bool :=
  force (col p 0) fun a =>
  force (col p 1) fun b =>
  force (col p 2) fun c =>
  force (col p 3) fun d =>
  force (col p 4) fun e =>
  force (col p 5) fun f =>
    next [a,b,c,d,e,f]

private def withCounts : List Nat → (List Nat → Bool) → Bool
  | [], next => next []
  | c :: rest, next => force (pop c) fun n => withCounts rest fun ns => next (n :: ns)

private theorem withCounts_eq (cols : List Nat) (next : List Nat → Bool) :
    withCounts cols next = next (cols.map pop) := by
  induction cols generalizing next with
  | nil => rfl
  | cons c rest ih => simp only [withCounts,force_eq,ih,List.map_cons]

private def budgetList (cols : List Nat) (free : Nat) : Bool := withCounts cols fun counts =>
  ((List.range 6).all fun i => (List.range 6).all fun j =>
    if i < j then
      let a := cols.getD i 0
      let b := cols.getD j 0
      let cap := blockCount i * blockCount j
      force (pop (a &&& b)) fun shared =>
        Nat.ble shared cap &&
          Nat.ble (colorSize i + colorSize j) (counts.getD i 0 + counts.getD j 0 - shared + free + cap)
    else true) &&
  ((List.range 6).all fun i => Nat.ble (counts.getD i 0) (colorSize i))

private def packedBudget (p : List Vertex) (free : Nat) : Bool :=
  withCols p fun cols => budgetList cols free

private def countBudget (p : List Vertex) (free : Nat) : Bool :=
  ((List.range 6).all fun i => (List.range 6).all fun j =>
    if i < j then
      let cap := blockCount i * blockCount j
      Nat.ble (p.countP (fun (_,m,_) => m.testBit i && m.testBit j)) cap &&
        Nat.ble (colorSize i + colorSize j)
          (p.countP (fun (_,m,_) => m.testBit i || m.testBit j) + free + cap)
    else true) && fastSupport p

private theorem budget_eq (p : List Vertex) (free : Nat) :
    packedBudget p free = countBudget p free := by
  let cols := (List.range 6).map (col p)
  have get (i : Nat) (hi : i ∈ List.range 6) : cols.getD i 0 = col p i := by
    have hb : i < (List.range 6).length := by simpa using List.mem_range.mp hi
    have hc : i < cols.length := by simpa only [cols,List.length_map] using hb
    rw [← List.getElem_eq_getD (h := hc)]
    simp [cols]
  have getCount (i : Nat) (hi : i ∈ List.range 6) : (cols.map pop).getD i 0 = pop (col p i) := by
    have hb : i < cols.length := by simpa [cols] using List.mem_range.mp hi
    have hc : i < (cols.map pop).length := by simpa only [List.length_map] using hb
    rw [← List.getElem_eq_getD (h := hc),List.getElem_map,List.getElem_eq_getD (h := hb),get i hi]
  have all (f g : Nat → Bool) (h : ∀ i ∈ List.range 6, f i = g i) :
      (List.range 6).all f = (List.range 6).all g := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true,List.all_eq_true]
    exact ⟨fun hf i hi => h i hi ▸ hf i hi, fun hg i hi => (h i hi).symm ▸ hg i hi⟩
  unfold packedBudget withCols budgetList countBudget fastSupport
  simp only [force_eq,withCounts_eq]
  refine congrArg₂ (· && ·) ?_ ?_
  · apply all
    intro i hi
    apply all
    intro j hj
    by_cases h : i < j
    · change (if i < j then
        Nat.ble (pop (cols.getD i 0 &&& cols.getD j 0)) (blockCount i * blockCount j) &&
        Nat.ble (colorSize i + colorSize j)
          ((cols.map pop).getD i 0 + (cols.map pop).getD j 0 -
            pop (cols.getD i 0 &&& cols.getD j 0) + free + blockCount i * blockCount j)
        else true) = _
      simp only [h,if_true,get i hi,get j hj,getCount i hi,getCount j hj,col,pack_and,pack_pop,count_union]
    · simp [h]
  · apply all
    intro i hi
    change Nat.ble ((cols.map pop).getD i 0) (colorSize i) = _
    rw [getCount i hi,col,pack_pop]

private def packedGeometry (p : List Vertex) : Bool := packedBudget p (13 - p.length)

theorem geometry_eq (p : List Vertex) : packedGeometry p = (fastPair p && fastSupport p) :=
  budget_eq p _

private def accept (p : List Vertex) : Bool := fastOrder p && packedGeometry p

theorem accept_eq (p : List Vertex) : accept p = accepted p := by
  simp only [accept,geometry_eq,accepted,Bool.and_assoc]

private def prunedPrefix (n1 n2 count first : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      ((bounded count first pre).map fun ms => pre ++ ms.map row).filter accept
    else []

theorem prefix_eq (n1 n2 count first : Nat) :
    orderedPrefixProfiles n1 n2 count first = prunedPrefix n1 n2 count first := by
  rw [E19H3Case5OrderPrune.prefix_eq]
  simp only [E19H3Case5OrderPrune.prunedPrefix,prunedPrefix,
    show accept = accepted from funext accept_eq]

private def room (p : List Vertex) (rest : Nat) : Bool :=
  packedBudget p (rest + (13 - (p.length + rest)))

private theorem room_of_accepted (p : List Vertex) (ms : List Nat)
    (h : accepted (p ++ ms.map row) = true) : room p ms.length = true := by
  rw [room,budget_eq]
  obtain ⟨hpair,hsupp⟩ := Bool.and_eq_true_iff.mp h
  have hpair := (Bool.and_eq_true_iff.mp hpair).2
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_cases hlt : i < j
    · have hp := List.all_eq_true.mp (List.all_eq_true.mp hpair i hi) j hj
      have hcount := List.countP_le_length
        (p := fun (_,m,_) => m.testBit i || m.testBit j) (l := ms.map row)
      simp only [List.length_map] at hcount
      simp only [hlt,if_true,Bool.and_eq_true_iff,Nat.ble_eq,List.countP_append,
        List.length_append,List.length_map] at hp ⊢
      constructor <;> omega
    · simp [hlt]
  · apply List.all_eq_true.mpr
    intro i hi
    have hs := List.all_eq_true.mp hsupp i hi
    simp only [Nat.ble_eq,List.countP_append] at hs ⊢
    omega

private theorem bounded_length (lo count : Nat) (p : List Vertex) (xs : List Nat)
    (h : xs ∈ bounded count lo p) : xs.length = count := by
  induction count generalizing lo p xs with
  | zero =>
    simp only [bounded,List.mem_singleton] at h
    simp [h]
  | succ count ih =>
    simp only [bounded] at h
    obtain ⟨m,_,hm⟩ := List.mem_flatMap.mp h
    split at hm
    next _ =>
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hm
      simp [ih m (p ++ [row m]) ys hy]
    · simp at hm

private def clipped : Nat → Nat → List Vertex → List (List Nat)
  | 0, _, _ => [[]]
  | n+1, lo, p =>
    (E19H3Case5TightOne.farTwoMasks.filter fun m => lo ≤ m).flatMap fun m =>
      let next := p ++ [row m]
      if canFinish next n && room next n then (clipped n m next).map (m :: ·) else []

private theorem clipped_eq (n lo : Nat) (p : List Vertex) :
    (bounded n lo p).filter (fun ms => accepted (p ++ ms.map row)) =
      (clipped n lo p).filter (fun ms => accepted (p ++ ms.map row)) := by
  induction n generalizing lo p with
  | zero => rfl
  | succ n ih =>
    simp only [bounded,clipped,List.filter_flatMap]
    apply List.flatMap_congr
    intro m _
    by_cases hc : canFinish (p ++ [row m]) n = true
    · by_cases hr : room (p ++ [row m]) n = true
      · simp only [hc,hr,Bool.true_and,if_true,List.filter_map,Function.comp_def,List.map_cons]
        exact congrArg (List.map (m :: ·)) (by
          simpa only [List.append_assoc,List.singleton_append] using ih m (p ++ [row m]))
      · simp only [hc,hr,Bool.true_and,if_true,if_false,List.filter_nil,List.filter_map]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro ms hms
        obtain ⟨tail,htail,_⟩ := List.mem_map.mp hms
        obtain ⟨ht,hfit⟩ := List.mem_filter.mp htail
        change accepted (p ++ (m :: tail).map row) = true at hfit
        have hfit' : accepted ((p ++ [row m]) ++ tail.map row) = true := by
          simpa only [List.append_assoc,List.singleton_append,List.map_cons] using hfit
        exact hr ((bounded_length _ _ _ _ ht) ▸ room_of_accepted _ _ hfit')
    · simp [Bool.eq_false_iff.mpr hc]

private def clippedPrefix (n1 n2 count first : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      ((clipped count first pre).map fun ms => pre ++ ms.map row).filter accept
    else []

theorem clipped_prefix_eq (n1 n2 count first : Nat) :
    orderedPrefixProfiles n1 n2 count first = clippedPrefix n1 n2 count first := by
  rw [E19H3Case5OrderPrune.prefix_eq]
  unfold E19H3Case5OrderPrune.prunedPrefix clippedPrefix
  simp only [show accept = accepted from funext accept_eq]
  apply List.flatMap_congr
  intro p _
  split
  · simp only [List.filter_map,Function.comp_def,clipped_eq]
  · rfl

private def clippedSecond (n1 n2 count first second : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 2) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧ first ≤ second then
      let pre := p ++ [row first,row second]
      if canFinish pre count then
        ((clipped count second pre).map fun ms => pre ++ ms.map row).filter accept
      else []
    else []

theorem clipped_second_eq (n1 n2 count first second : Nat) :
    prunedSecond n1 n2 count first second = clippedSecond n1 n2 count first second := by
  unfold prunedSecond clippedSecond
  simp only [show accept = accepted from funext accept_eq]
  apply List.flatMap_congr
  intro p _
  split
  · split
    · simp only [List.filter_map,Function.comp_def,clipped_eq]
    · rfl
  · rfl

private structure Keys where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

private def keys (p : List Vertex) : Keys := ⟨key p 0,key p 1,key p 2,key p 3⟩

private def push (k : Keys) (m : Nat) : Keys :=
  ⟨k.a + (m.testBit 0).toNat,k.b + (m.testBit 1).toNat,
    k.c + (m.testBit 2).toNat,k.d + (m.testBit 3).toNat⟩

private theorem keys_push (p : List Vertex) (m : Nat) :
    keys (p ++ [row m]) = push (keys p) m := by
  have hk (i : Nat) : key (p ++ [row m]) i = key p i + (m.testBit i).toNat := by
    cases h : m.testBit i <;> simp [key,countSide,List.countP_append,row,h,Bool.toNat,Nat.add_assoc]
  simp only [keys,push,hk]

private def keyRoom (k : Keys) (n : Nat) : Bool :=
  Nat.ble k.a (k.b+n) && Nat.ble k.a (k.c+n) && Nat.ble k.a (k.d+n) &&
    Nat.ble k.b (k.c+n) && Nat.ble k.b (k.d+n) && Nat.ble k.c (k.d+n)

private theorem keyRoom_eq (p : List Vertex) (n : Nat) : keyRoom (keys p) n = canFinish p n := by
  unfold keyRoom keys canFinish
  rw [show List.range 3 = [0,1,2] from rfl,show List.range 4 = [0,1,2,3] from rfl]
  simp [Bool.and_assoc]

private def clipKeys : Nat → Nat → List Vertex → Keys → List (List Nat)
  | 0, _, _, _ => [[]]
  | n+1, lo, p, k =>
    (E19H3Case5TightOne.farTwoMasks.filter fun m => lo ≤ m).flatMap fun m =>
      let next := p ++ [row m]
      let k' := push k m
      if keyRoom k' n && room next n then (clipKeys n m next k').map (m :: ·) else []

private theorem clipKeys_eq (n lo : Nat) (p : List Vertex) :
    clipKeys n lo p (keys p) = clipped n lo p := by
  induction n generalizing lo p with
  | zero => rfl
  | succ n ih =>
    simp only [clipKeys,clipped]
    apply List.flatMap_congr
    intro m _
    rw [← keys_push,keyRoom_eq,ih]

private def keyedPrefix (n1 n2 count first : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      ((clipKeys count first pre (keys pre)).map fun ms => pre ++ ms.map row).filter accept
    else []

theorem keyed_prefix_eq (n1 n2 count first : Nat) :
    clippedPrefix n1 n2 count first = keyedPrefix n1 n2 count first := by
  simp only [clippedPrefix,keyedPrefix,clipKeys_eq]

private def keyedSecond (n1 n2 count first second : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 2) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧ first ≤ second then
      let pre := p ++ [row first,row second]
      if canFinish pre count then
        ((clipKeys count second pre (keys pre)).map fun ms => pre ++ ms.map row).filter accept
      else []
    else []

theorem keyed_second_eq (n1 n2 count first second : Nat) :
    clippedSecond n1 n2 count first second = keyedSecond n1 n2 count first second := by
  simp only [clippedSecond,keyedSecond,clipKeys_eq]

private theorem pack_snoc (f : Vertex → Bool) (p : List Vertex) (x : Vertex) :
    pack f (p ++ [x]) = pack f p + ((f x).toNat <<< p.length) := by
  induction p with
  | nil => cases hx : f x <;> simp [pack,hx,Bool.toNat,Nat.bit,Nat.shiftLeft_eq]
  | cons a p ih =>
    simp only [List.cons_append,pack,ih,List.length_cons,Nat.shiftLeft_eq,pow_succ]
    cases h : f a <;> simp [h,Nat.bit] <;> ring

private def columns (p : List Vertex) : List Nat := (List.range 6).map (col p)

private def pushColumns (cols : List Nat) (len m : Nat) : List Nat :=
  (List.range 6).map fun i => cols.getD i 0 + ((m.testBit i).toNat <<< len)

private theorem columns_push (p : List Vertex) (m : Nat) :
    columns (p ++ [row m]) = pushColumns (columns p) p.length m := by
  unfold pushColumns
  apply List.map_congr_left
  intro i hi
  have hb : i < (List.range 6).length := by simpa using List.mem_range.mp hi
  have hc : i < (columns p).length := by simpa only [columns,List.length_map] using hb
  rw [← List.getElem_eq_getD (h := hc)]
  simp [columns,col,pack_snoc,row]

private theorem budget_columns (p : List Vertex) (free : Nat) :
    packedBudget p free = budgetList (columns p) free := by
  simp only [packedBudget,withCols,force_eq,columns,show List.range 6 = [0,1,2,3,4,5] from rfl,
    List.map_cons,List.map_nil]

private def clipState : Nat → Nat → Keys → List Nat → Nat → List (List Nat)
  | 0, _, _, _, _ => [[]]
  | n+1, lo, k, cols, len =>
    (E19H3Case5TightOne.farTwoMasks.filter fun m => lo ≤ m).flatMap fun m =>
      let k' := push k m
      let cols' := pushColumns cols len m
      let len' := len+1
      if keyRoom k' n && budgetList cols' (n + (13 - (len'+n))) then
        (clipState n m k' cols' len').map (m :: ·)
      else []

private theorem clipState_eq (n lo : Nat) (p : List Vertex) :
    clipState n lo (keys p) (columns p) p.length = clipKeys n lo p (keys p) := by
  induction n generalizing lo p with
  | zero => rfl
  | succ n ih =>
    simp only [clipState,clipKeys]
    apply List.flatMap_congr
    intro m _
    have hl : (p ++ [row m]).length = p.length + 1 := by simp
    rw [← keys_push,← columns_push,← hl,← budget_columns,ih]
    rfl

private def cachedPrefix (n1 n2 count first : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      ((clipState count first (keys pre) (columns pre) pre.length).map
        fun ms => pre ++ ms.map row).filter accept
    else []

theorem cached_prefix_eq (n1 n2 count first : Nat) :
    keyedPrefix n1 n2 count first = cachedPrefix n1 n2 count first := by
  simp only [keyedPrefix,cachedPrefix,clipState_eq]

private def cachedSecond (n1 n2 count first second : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 2) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧ first ≤ second then
      let pre := p ++ [row first,row second]
      if canFinish pre count then
        ((clipState count second (keys pre) (columns pre) pre.length).map
          fun ms => pre ++ ms.map row).filter accept
      else []
    else []

theorem cached_second_eq (n1 n2 count first second : Nat) :
    keyedSecond n1 n2 count first second = cachedSecond n1 n2 count first second := by
  simp only [keyedSecond,cachedSecond,clipState_eq]

private theorem fold_flatMap {α β σ : Type} (f : α → List β) (g : σ → β → Option σ)
    (xs : List α) (s : σ) :
    (xs.flatMap f).foldlM g s = xs.foldlM (fun t x => (f x).foldlM g t) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.foldlM_append,List.foldlM_cons,ih]

private def foldState {σ : Type} :
    Nat → Nat → Keys → List Nat → Nat → (σ → List Nat → Option σ) → σ → Option σ
  | 0, _, _, _, _, f, s => f s []
  | n+1, lo, k, cols, len, f, s =>
    (E19H3Case5TightOne.farTwoMasks.filter fun m => lo ≤ m).foldlM (fun z m =>
      let k' := push k m
      let cols' := pushColumns cols len m
      let len' := len+1
      if keyRoom k' n && budgetList cols' (n + (13 - (len'+n))) then
        foldState n m k' cols' len' (fun t ms => f t (m :: ms)) z
      else some z) s

private theorem fold_state_eq {σ : Type} (n lo : Nat) (ks : Keys) (cols : List Nat)
    (len : Nat) (f : σ → List Nat → Option σ) (s : σ) :
    foldState n lo ks cols len f s = (clipState n lo ks cols len).foldlM f s := by
  induction n generalizing lo ks cols len f s with
  | zero => simp [foldState,clipState]
  | succ n ih =>
    simp only [foldState,clipState,fold_flatMap]
    congr 1
    funext z m
    split <;> simp [*,ih,List.foldlM_map]

private def consume (fits : List Vertex → Nat → Bool) (z : List Nat) (p : List Vertex) : Option (List Nat) :=
  match z with
  | [] => none
  | i :: is => if fits p i then some is else none

private theorem consume_sound (fits : List Vertex → Nat → Bool)
    (ps : List (List Vertex)) (codes : List Nat)
    (h : ps.foldlM (consume fits) codes = some []) :
    E19H3SmallTables.zipAll fits ps codes = true := by
  induction ps generalizing codes with
  | nil =>
    change some codes = some [] at h
    cases h
    rfl
  | cons p ps ih =>
    cases codes with
    | nil => simp [consume] at h
    | cons i is =>
      by_cases hi : fits p i = true
      · have hp : ps.foldlM (consume fits) is = some [] := by simpa [consume,hi] using h
        simp [E19H3SmallTables.zipAll,hi,ih is hp]
      · simp [consume,Bool.eq_false_iff.mpr hi] at h

private def streamPrefix (fits : List Vertex → Nat → Bool) (n1 n2 count first : Nat)
    (codes : List Nat) : Option (List Nat) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).foldlM (fun z p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      foldState count first (keys pre) (columns pre) pre.length (fun t ms =>
        let actual := pre ++ ms.map row
        if accept actual then consume fits t actual else some t) z
    else some z) codes

private def streamSecond (fits : List Vertex → Nat → Bool) (n1 n2 count first second : Nat)
    (codes : List Nat) : Option (List Nat) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).foldlM (fun z p =>
    if 2 * (count + 2) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧ first ≤ second then
      let pre := p ++ [row first,row second]
      if canFinish pre count then
        foldState count second (keys pre) (columns pre) pre.length (fun t ms =>
          let actual := pre ++ ms.map row
          if accept actual then consume fits t actual else some t) z
      else some z
    else some z) codes

theorem stream_prefix (fits : List Vertex → Nat → Bool) (n1 n2 count first : Nat) (codes : List Nat)
    (h : streamPrefix fits n1 n2 count first codes = some []) :
    E19H3SmallTables.zipAll fits (cachedPrefix n1 n2 count first) codes = true := by
  have he : (cachedPrefix n1 n2 count first).foldlM (consume fits) codes =
      streamPrefix fits n1 n2 count first codes := by
    unfold cachedPrefix streamPrefix
    rw [fold_flatMap]
    congr 1
    funext z p
    split
    · simp only [fold_state_eq,List.foldlM_filter,List.foldlM_map]
      rfl
    · rfl
  exact consume_sound _ _ _ (he.trans h)

theorem stream_second (fits : List Vertex → Nat → Bool) (n1 n2 count first second : Nat)
    (codes : List Nat) (h : streamSecond fits n1 n2 count first second codes = some []) :
    E19H3SmallTables.zipAll fits (cachedSecond n1 n2 count first second) codes = true := by
  have he : (cachedSecond n1 n2 count first second).foldlM (consume fits) codes =
      streamSecond fits n1 n2 count first second codes := by
    unfold cachedSecond streamSecond
    rw [fold_flatMap]
    congr 1
    funext z p
    split
    · dsimp only
      split
      · simp only [fold_state_eq,List.foldlM_filter,List.foldlM_map]
        rfl
      · rfl
    · rfl
  exact consume_sound _ _ _ (he.trans h)

private def cachedThird (n1 n2 count first second third : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 3) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧
        first ≤ second ∧ second ≤ third then
      let before := p ++ [row first,row second]
      let pre := before ++ [row third]
      if canFinish before (count+1) then
        ((clipState count third (keys pre) (columns pre) pre.length).map
          fun ms => pre ++ ms.map row).filter accept
      else []
    else []

theorem mem_cachedThird (n1 n2 count first second : Nat) (p : List Vertex)
    (hp : p ∈ cachedSecond n1 n2 (count+1) first second) :
    ∃ third ∈ E19H3Case5TightOne.farTwoMasks, p ∈ cachedThird n1 n2 count first second third := by
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
  split at hp
  next hbound =>
    dsimp only at hp
    split at hp
    next hcan =>
      obtain ⟨hm,hfit⟩ := List.mem_filter.mp hp
      obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hm
      simp only [clipState] at hys
      obtain ⟨third,ht,hys⟩ := List.mem_flatMap.mp hys
      obtain ⟨ht,hord⟩ := List.mem_filter.mp ht
      split at hys
      next _ =>
        obtain ⟨zs,hzs,rfl⟩ := List.mem_map.mp hys
        refine ⟨third,ht,List.mem_flatMap.mpr ⟨q,hq,?_⟩⟩
        have hguard : 2 * (count + 3) + outsideDeficit (n1 + n2) q ≤ 18 - 3 * n1 - 2 * n2 ∧
            first ≤ second ∧ second ≤ third := ⟨by omega,hbound.2,of_decide_eq_true hord⟩
        simp only [hguard,if_true,hcan]
        apply List.mem_filter.mpr
        refine ⟨List.mem_map.mpr ⟨zs,?_,?_⟩,hfit⟩
        · rw [keys_push,columns_push,show ((q ++ [row first,row second]) ++ [row third]).length =
            (q ++ [row first,row second]).length + 1 by simp]
          exact hzs
        · simp [List.map_cons,List.append_assoc]
      · simp at hys
    · simp at hp
  · simp at hp

private def streamThird (fits : List Vertex → Nat → Bool) (n1 n2 count first second third : Nat)
    (codes : List Nat) : Option (List Nat) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).foldlM (fun z p =>
    if 2 * (count + 3) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧
        first ≤ second ∧ second ≤ third then
      let before := p ++ [row first,row second]
      let pre := before ++ [row third]
      if canFinish before (count+1) then
        foldState count third (keys pre) (columns pre) pre.length (fun t ms =>
          let actual := pre ++ ms.map row
          if accept actual then consume fits t actual else some t) z
      else some z
    else some z) codes

theorem stream_third (fits : List Vertex → Nat → Bool) (n1 n2 count first second third : Nat)
    (codes : List Nat) (h : streamThird fits n1 n2 count first second third codes = some []) :
    E19H3SmallTables.zipAll fits (cachedThird n1 n2 count first second third) codes = true := by
  have he : (cachedThird n1 n2 count first second third).foldlM (consume fits) codes =
      streamThird fits n1 n2 count first second third codes := by
    unfold cachedThird streamThird
    rw [fold_flatMap]
    congr 1
    funext z p
    split
    · dsimp only
      split
      · simp only [fold_state_eq,List.foldlM_filter,List.foldlM_map]
        rfl
      · rfl
    · rfl
  exact consume_sound _ _ _ (he.trans h)

end E19H3Case5PackedGeometry
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1

open E19H3Case5Schedules E19H3Case5ProfileOrder E19H3Case5ManyWitness E19H3Case5ExactLayout

private def profiles (key : Nat × Nat) : List (List Vertex) :=
  if key.1 = 3 then E19H3Case5PackedGeometry.cachedSecond 0 3 4 3 key.2
  else E19H3Case5PackedGeometry.cachedPrefix 0 3 5 key.1

private def Certificate (key : Nat × Nat) : Prop :=
  ∀ p ∈ profiles key, (∃ w, checkManySchedule p w = true) ∨ (∀ m ∈ E19H3Case5ExactLayout.nearHighMasks, canComplete (p ++ [(3,m,0)]) = false)

def H1 : Prop := ∀ key ∈ [(5, 0)], Certificate key

def H2 : Prop := ∀ key ∈ [(3, 3), (3, 9), (3, 10), (10, 0)], Certificate key

def H3 : Prop := ∀ key ∈ [(3, 17), (3, 18), (3, 33), (3, 34), (3, 36), (3, 40), (6, 0), (9, 0), (12, 0), (24, 0), (34, 0), (40, 0)], Certificate key

def H4 : Prop := ∀ key ∈ [(3, 5), (3, 6), (3, 12), (3, 20), (3, 24), (3, 48), (17, 0), (18, 0), (20, 0), (33, 0), (36, 0), (48, 0)], Certificate key

open Finset
open scoped Classical
open E19H3Case5ProfileOrder E19H3Case5ManyWitness

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 L L3 d ones hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4 c hc hsz t u ht hu hlow hdt hdu hmeet hout hnear q n1 hq hn1 hlarge hq' hn2
  have hbud := E19H3Case5FarTwo.exact_deficit_budget L hL3 b hb hb4 hb3 hd4
  let n := fun j => (b.filter fun v => d v = j).card
  let m := fun j => ((univ \ b).filter fun v => d v = j).card
  change 3*n 1 + 2*n 2 + 4*m 0 + 3*m 1 + 2*m 2 + (n 3 + m 3) = 18 at hbud
  have hn0 : (b.filter fun v => d v = 1).card = 0 := by
    change n 1 = 0
    change n 2 = 3 at hn2
    change m 2 = 6 at hq'
    omega
  have hq6 : ((univ \ b).filter fun v => d v = 2).card = 6 := hq'
  refine E19H3Case5SaturatedSixCloseOrdered.close_given_tables L hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4
    c hc hsz t u ht hu hlow hdt hdu hmeet hn0 hn2 hq6 ?_
  rw [hn0, hn2, hq6]

  intro p hp
  obtain ⟨m,hm,ht⟩ := mem_orderedPrefixProfiles 0 3 5 p hp

  simp only [E19H3Case5TightOne.farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · obtain ⟨m,hm,ht⟩ := E19H3Case5OrderPrune.mem_prunedSecond 0 3 4 3 p ht
    rw [
      E19H3Case5PackedGeometry.clipped_second_eq,E19H3Case5PackedGeometry.keyed_second_eq,
      E19H3Case5PackedGeometry.cached_second_eq] at ht
    simp only [E19H3Case5TightOne.farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2 (3,3) (by decide) p ht
    · exact h4 (3,5) (by decide) p ht
    · exact h4 (3,6) (by decide) p ht
    · exact h2 (3,9) (by decide) p ht
    · exact h2 (3,10) (by decide) p ht
    · exact h4 (3,12) (by decide) p ht
    · exact h3 (3,17) (by decide) p ht
    · exact h3 (3,18) (by decide) p ht
    · exact h4 (3,20) (by decide) p ht
    · exact h4 (3,24) (by decide) p ht
    · exact h3 (3,33) (by decide) p ht
    · exact h3 (3,34) (by decide) p ht
    · exact h3 (3,36) (by decide) p ht
    · exact h3 (3,40) (by decide) p ht
    · exact h4 (3,48) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h1 (5,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h3 (6,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h3 (9,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h2 (10,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h3 (12,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h4 (17,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h4 (18,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h4 (20,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h3 (24,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h4 (33,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h3 (34,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h4 (36,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h3 (40,0) (by decide) p ht
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at ht
    exact h4 (48,0) (by decide) p ht

theorem certificate_spec : ∃ C : (Nat × Nat) → Prop, ∀ k, C k = Certificate k :=
  ⟨Certificate,fun _ => rfl⟩

private def SecondCertificate (key : Nat × Nat) : Prop :=
  ∀ p ∈ E19H3Case5PackedGeometry.cachedSecond 0 3 4 key.1 key.2, (∃ w, checkManySchedule p w = true) ∨ (∀ m ∈ E19H3Case5ExactLayout.nearHighMasks, canComplete (p ++ [(3,m,0)]) = false)

theorem second_spec : ∃ C : (Nat × Nat) → Prop, ∀ key, C key = SecondCertificate key :=
  ⟨SecondCertificate,fun _ => rfl⟩

theorem cover_first (m : Nat) (hm : m ≠ 3)
    (h : ∀ k ∈ E19H3Case5TightOne.farTwoMasks, SecondCertificate (m,k)) :
    Certificate (m,0) := by
  intro p hp
  simp only [profiles,Prod.fst,hm,if_false] at hp
  rw [← E19H3Case5PackedGeometry.cached_prefix_eq,← E19H3Case5PackedGeometry.keyed_prefix_eq,
    ← E19H3Case5PackedGeometry.clipped_prefix_eq] at hp
  obtain ⟨k,hk,hp⟩ := E19H3Case5OrderPrune.mem_prunedSecond 0 3 4 m p hp
  rw [E19H3Case5PackedGeometry.clipped_second_eq,E19H3Case5PackedGeometry.keyed_second_eq,
    E19H3Case5PackedGeometry.cached_second_eq] at hp
  exact h k hk p hp

private def FiveCertificate (k : Nat) : Prop :=
  ∀ p ∈ E19H3Case5PackedGeometry.cachedSecond 0 3 4 5 k, (∃ w, checkManySchedule p w = true) ∨ (∀ m ∈ E19H3Case5ExactLayout.nearHighMasks, canComplete (p ++ [(3,m,0)]) = false)


private def ThreeThird (k t : Nat) : Prop :=
  ∀ p ∈ E19H3Case5PackedGeometry.cachedThird 0 3 3 3 k t, (∃ w, checkManySchedule p w = true) ∨ (∀ m ∈ E19H3Case5ExactLayout.nearHighMasks, canComplete (p ++ [(3,m,0)]) = false)

theorem three_third_spec : ∃ C : (Nat × Nat) → Prop, ∀ key, C key = ThreeThird key.1 key.2 :=
  ⟨fun key => ThreeThird key.1 key.2,fun _ => rfl⟩

theorem cover_three (k : Nat) (h : ∀ t ∈ E19H3Case5TightOne.farTwoMasks, ThreeThird k t) :
    Certificate (3,k) := by
  intro p hp
  change p ∈ E19H3Case5PackedGeometry.cachedSecond 0 3 4 3 k at hp
  obtain ⟨t,ht,hp⟩ := E19H3Case5PackedGeometry.mem_cachedThird 0 3 3 3 k p hp
  exact h t ht p hp


private def FiveThird (t : Nat) : Prop :=
  ∀ p ∈ E19H3Case5PackedGeometry.cachedThird 0 3 3 5 6 t, (∃ w, checkManySchedule p w = true) ∨ (∀ m ∈ E19H3Case5ExactLayout.nearHighMasks, canComplete (p ++ [(3,m,0)]) = false)

theorem five_third_spec : ∃ C : Nat → Prop, ∀ t, C t = FiveThird t :=
  ⟨FiveThird,fun _ => rfl⟩

theorem cover_five_six (h : ∀ t ∈ E19H3Case5TightOne.farTwoMasks, FiveThird t) :
    FiveCertificate 6 := by
  intro p hp
  obtain ⟨t,ht,hp⟩ := E19H3Case5PackedGeometry.mem_cachedThird 0 3 3 5 6 p hp
  exact h t ht p hp


theorem five_spec : ∃ C : Nat → Prop, ∀ k, C k = FiveCertificate k :=
  ⟨FiveCertificate,fun _ => rfl⟩

theorem cover_five (h : ∀ k ∈ E19H3Case5TightOne.farTwoMasks, FiveCertificate k) : H1 := by
  intro key hk p hp
  have he : key = (5,0) := List.mem_singleton.mp hk
  subst key
  simp only [profiles,Prod.fst,show ¬ (5 : Nat) = 3 by decide,if_false] at hp
  rw [← E19H3Case5PackedGeometry.cached_prefix_eq,← E19H3Case5PackedGeometry.keyed_prefix_eq,
    ← E19H3Case5PackedGeometry.clipped_prefix_eq] at hp
  obtain ⟨k,hk,hp⟩ := E19H3Case5OrderPrune.mem_prunedSecond 0 3 4 5 p hp
  rw [E19H3Case5PackedGeometry.clipped_second_eq,E19H3Case5PackedGeometry.keyed_second_eq,
    E19H3Case5PackedGeometry.cached_second_eq] at hp
  exact h k hk p hp

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1

namespace E19H3Case5Ordered.Case036API

open E19H3Case5Schedules E19H3SmallCases E19H3SmallTables E19H3Case5ManyWitness E19H3Case5ProfileOrder
open E19H3Case5ExactLayout E19H3Case5MergeWitness E19H3Case5SaturatedSixCloseOrdered

private def shape0 : List Vertex := [(7, 0, 1), (7, 0, 2), (7, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2)]

private noncomputable def dictionary : Lean.RArray ScheduleTemplate := .branch 176 (.branch 88 (.branch 44 (.branch 22 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf ⟨shape0, 437221014157684278582⟩) (.leaf ⟨shape0, 43246920299331740982⟩)) (.branch 3 (.leaf ⟨shape0, 85722742612829766966⟩) (.branch 4 (.leaf ⟨shape0, 263394301869864805686⟩) (.leaf ⟨shape0, 322062790260528874806⟩)))) (.branch 8 (.branch 6 (.leaf ⟨shape0, 82439618484524451126⟩) (.branch 7 (.leaf ⟨shape0, 441735009255130760502⟩) (.leaf ⟨shape0, 237724336168672978230⟩))) (.branch 9 (.leaf ⟨shape0, 83827911438219183414⟩) (.branch 10 (.leaf ⟨shape0, 447251134807292699958⟩) (.leaf ⟨shape0, 322264779342644348214⟩))))) (.branch 16 (.branch 13 (.branch 12 (.leaf ⟨shape0, 82361987698015364406⟩) (.leaf ⟨shape0, 49401077890074567990⟩)) (.branch 14 (.leaf ⟨shape0, 231571681472796788022⟩) (.branch 15 (.leaf ⟨shape0, 123226503199358477622⟩) (.leaf ⟨shape0, 139640999800848352566⟩)))) (.branch 19 (.branch 17 (.leaf ⟨shape0, 319391366296573936950⟩) (.branch 18 (.leaf ⟨shape0, 47639782161199686966⟩) (.leaf ⟨shape0, 241327395322892936502⟩))) (.branch 20 (.leaf ⟨shape0, 85926384879486657846⟩) (.branch 21 (.leaf ⟨shape0, 132071218485467571510⟩) (.leaf ⟨shape0, 241330551402300990774⟩)))))) (.branch 33 (.branch 27 (.branch 24 (.branch 23 (.leaf ⟨shape0, 319394522375981991222⟩) (.leaf ⟨shape0, 75622081494633964854⟩)) (.branch 25 (.leaf ⟨shape0, 74025105314158503222⟩) (.branch 26 (.leaf ⟨shape0, 322106172260545750326⟩) (.leaf ⟨shape0, 473516126268601853238⟩)))) (.branch 30 (.branch 28 (.leaf ⟨shape0, 164578639133463569718⟩) (.branch 29 (.leaf ⟨shape0, 161295133019309106486⟩) (.leaf ⟨shape0, 82545040303682512182⟩))) (.branch 31 (.leaf ⟨shape0, 263396181956230931766⟩) (.branch 32 (.leaf ⟨shape0, 82567132859538892086⟩) (.leaf ⟨shape0, 532226116472085964086⟩))))) (.branch 38 (.branch 35 (.branch 34 (.leaf ⟨shape0, 126421934972531926326⟩) (.leaf ⟨shape0, 139551225310037697846⟩)) (.branch 36 (.leaf ⟨shape0, 73904773622508840246⟩) (.branch 37 (.leaf ⟨shape0, 243284966197636293942⟩) (.leaf ⟨shape0, 158336209946776724790⟩)))) (.branch 41 (.branch 39 (.leaf ⟨shape0, 228198104985387164982⟩) (.branch 40 (.leaf ⟨shape0, 134941869962055935286⟩) (.leaf ⟨shape0, 87034063960014611766⟩))) (.branch 42 (.leaf ⟨shape0, 82596721103989400886⟩) (.branch 43 (.leaf ⟨shape0, 70646620935317906742⟩) (.leaf ⟨shape0, 82545434813608518966⟩))))))) (.branch 66 (.branch 55 (.branch 49 (.branch 46 (.branch 45 (.leaf ⟨shape0, 238565425166701847862⟩) (.leaf ⟨shape0, 322285090439616103734⟩)) (.branch 47 (.leaf ⟨shape0, 269638229254889465142⟩) (.branch 48 (.leaf ⟨shape0, 322577102929698514230⟩) (.leaf ⟨shape0, 266355105028763313462⟩)))) (.branch 52 (.branch 50 (.leaf ⟨shape0, 322265853384194450742⟩) (.branch 51 (.leaf ⟨shape0, 136358949616272303414⟩) (.leaf ⟨shape0, 317682463235740598526⟩))) (.branch 53 (.leaf ⟨shape0, 322274395522090763574⟩) (.branch 54 (.leaf ⟨shape0, 139650615980294767926⟩) (.leaf ⟨shape0, 454867603613266838838⟩))))) (.branch 60 (.branch 57 (.branch 56 (.leaf ⟨shape0, 454753584080433284406⟩) (.leaf ⟨shape0, 132686801911260407094⟩)) (.branch 58 (.leaf ⟨shape0, 237746773920714614070⟩) (.branch 59 (.leaf ⟨shape0, 164516204855564199222⟩) (.leaf ⟨shape0, 269576176962839242038⟩)))) (.branch 63 (.branch 61 (.leaf ⟨shape0, 161233882271187756342⟩) (.branch 62 (.leaf ⟨shape0, 228217309605300823350⟩) (.leaf ⟨shape0, 164721350017087726902⟩))) (.branch 64 (.leaf ⟨shape0, 241349756022214649142⟩) (.branch 65 (.leaf ⟨shape0, 322676143707241506102⟩) (.leaf ⟨shape0, 237131190494921778486⟩)))))) (.branch 77 (.branch 71 (.branch 68 (.branch 67 (.leaf ⟨shape0, 162623842450099954998⟩) (.leaf ⟨shape0, 136315433322168476982⟩)) (.branch 69 (.leaf ⟨shape0, 267680926523611440438⟩) (.branch 70 (.leaf ⟨shape0, 267684082603019494710⟩) (.leaf ⟨shape0, 241343493177139291446⟩)))) (.branch 74 (.branch 72 (.leaf ⟨shape0, 267608386010966943030⟩) (.branch 73 (.leaf ⟨shape0, 322675168293172905270⟩) (.leaf ⟨shape0, 267614796797264553270⟩))) (.branch 75 (.leaf ⟨shape0, 228286475208812684598⟩) (.branch 76 (.leaf ⟨shape0, 266267002948803126582⟩) (.leaf ⟨shape0, 319390131545172632886⟩))))) (.branch 82 (.branch 79 (.branch 78 (.leaf ⟨shape0, 266216906450238694710⟩) (.leaf ⟨shape0, 161156934342963651894⟩)) (.branch 80 (.leaf ⟨shape0, 320220180429490906422⟩) (.branch 81 (.leaf ⟨shape0, 320220328370713158966⟩) (.leaf ⟨shape0, 162580474097218381110⟩)))) (.branch 85 (.branch 83 (.leaf ⟨shape0, 83007111595572356406⟩) (.branch 84 (.leaf ⟨shape0, 73204328954155787574⟩) (.leaf ⟨shape0, 86336775371069613366⟩))) (.branch 86 (.leaf ⟨shape0, 270048619746472420662⟩) (.branch 87 (.leaf ⟨shape0, 322069201017104000310⟩) (.leaf ⟨shape0, 123232915526710486326⟩)))))))) (.branch 132 (.branch 110 (.branch 99 (.branch 93 (.branch 90 (.branch 89 (.leaf ⟨shape0, 526480749421354837302⟩) (.leaf ⟨shape0, 167546350985961645186⟩)) (.branch 91 (.leaf ⟨shape0, 165905991232435021110⟩) (.branch 92 (.leaf ⟨shape0, 231578092229371913526⟩) (.leaf ⟨shape0, 231499063540604233014⟩)))) (.branch 96 (.branch 94 (.leaf ⟨shape0, 69897053616959415606⟩) (.branch 95 (.leaf ⟨shape0, 158746600438359680310⟩) (.leaf ⟨shape0, 73911185949860848950⟩))) (.branch 97 (.leaf ⟨shape0, 263806572447813887286⟩) (.branch 98 (.leaf ⟨shape0, 69845076934208021814⟩) (.leaf ⟨shape0, 322676243875777406262⟩))))) (.branch 104 (.branch 101 (.branch 100 (.leaf ⟨shape0, 269755104361523373366⟩) (.leaf ⟨shape0, 319304749426225734966⟩)) (.branch 102 (.leaf ⟨shape0, 267683914628090062134⟩) (.branch 103 (.leaf ⟨shape0, 82977523351121847606⟩) (.leaf ⟨shape0, 263804692361447761206⟩)))) (.branch 107 (.branch 105 (.leaf ⟨shape0, 267592388325256488246⟩) (.branch 106 (.leaf ⟨shape0, 266765495520346268982⟩) (.leaf ⟨shape0, 161705523510892062006⟩))) (.branch 108 (.leaf ⟨shape0, 535213670457181758774⟩) (.branch 109 (.leaf ⟨shape0, 75628197939541468470⟩) (.leaf ⟨shape0, 322684786013673719094⟩)))))) (.branch 121 (.branch 115 (.branch 112 (.branch 111 (.leaf ⟨shape0, 87069330989923460406⟩) (.leaf ⟨shape0, 70653033262669915446⟩)) (.branch 113 (.leaf ⟨shape0, 69922006369779344694⟩) (.branch 114 (.leaf ⟨shape0, 322311466904345929014⟩) (.leaf ⟨shape0, 322673087796369351990⟩)))) (.branch 118 (.branch 116 (.leaf ⟨shape0, 87043681680515425590⟩) (.branch 117 (.leaf ⟨shape0, 264011766923078165814⟩) (.leaf ⟨shape0, 158951794913623958838⟩))) (.branch 119 (.leaf ⟨shape0, 83029549347613992246⟩) (.branch 120 (.leaf ⟨shape0, 263989329171036529974⟩) (.leaf ⟨shape0, 164989029625046525238⟩))))) (.branch 126 (.branch 123 (.branch 122 (.leaf ⟨shape0, 82955825305191474486⟩) (.leaf ⟨shape0, 532112197107788309814⟩)) (.branch 124 (.leaf ⟨shape0, 527780653463329596726⟩) (.branch 125 (.leaf ⟨shape0, 87157553272126727478⟩) (.leaf ⟨shape0, 269781322124362769718⟩)))) (.branch 129 (.branch 127 (.leaf ⟨shape0, 162574013997180020022⟩) (.branch 128 (.leaf ⟨shape0, 162670208300517794946⟩) (.leaf ⟨shape0, 136365361943624312118⟩))) (.branch 130 (.leaf ⟨shape0, 162630254777451963702⟩) (.branch 131 (.leaf ⟨shape0, 161206862964419487030⟩) (.leaf ⟨shape0, 159516096939629805822⟩))))))) (.branch 154 (.branch 143 (.branch 137 (.branch 134 (.branch 133 (.leaf ⟨shape0, 322195317489859847478⟩) (.leaf ⟨shape0, 266472148110326654262⟩)) (.branch 135 (.leaf ⟨shape0, 136309170477093119286⟩) (.branch 136 (.leaf ⟨shape0, 532727782104358028598⟩) (.leaf ⟨shape0, 162574063310920770870⟩)))) (.branch 140 (.branch 138 (.leaf ⟨shape0, 321990172328336319798⟩) (.branch 139 (.leaf ⟨shape0, 241425333953078519094⟩) (.leaf ⟨shape0, 161362079504487179574⟩))) (.branch 141 (.leaf ⟨shape0, 267684131916760245558⟩) (.branch 142 (.leaf ⟨shape0, 319394539254214747446⟩) (.leaf ⟨shape0, 164588257624491582774⟩))))) (.branch 148 (.branch 145 (.branch 144 (.leaf ⟨shape0, 138733655113710986550⟩) (.leaf ⟨shape0, 82606339595017413942⟩)) (.branch 146 (.leaf ⟨shape0, 85926535132290508086⟩) (.branch 147 (.leaf ⟨shape0, 323503487343928902966⟩) (.leaf ⟨shape0, 270148393075285001526⟩)))) (.branch 151 (.branch 149 (.leaf ⟨shape0, 322676293960045356342⟩) (.branch 150 (.leaf ⟨shape0, 83785529763851691318⟩) (.leaf ⟨shape0, 136365412027892262198⟩))) (.branch 152 (.leaf ⟨shape0, 448988885243078141238⟩) (.branch 153 (.leaf ⟨shape0, 269755154445791323446⟩) (.leaf ⟨shape0, 241330701655104841014⟩)))))) (.branch 165 (.branch 159 (.branch 156 (.branch 155 (.leaf ⟨shape0, 82567283112342742326⟩) (.leaf ⟨shape0, 161304751510337119542⟩)) (.branch 157 (.leaf ⟨shape0, 532841702209460397366⟩) (.branch 158 (.leaf ⟨shape0, 322684786784200918326⟩) (.leaf ⟨shape0, 139554433014768100662⟩)))) (.branch 162 (.branch 160 (.leaf ⟨shape0, 244710588730553689398⟩) (.branch 161 (.leaf ⟨shape0, 87157701983876179254⟩) (.leaf ⟨shape0, 162570857917771965750⟩))) (.branch 163 (.leaf ⟨shape0, 83831095660305474870⟩) (.branch 164 (.leaf ⟨shape0, 158951795684151158070⟩) (.leaf ⟨shape0, 82619161167612634422⟩))))) (.branch 170 (.branch 167 (.branch 166 (.leaf ⟨shape0, 264011767693605365046⟩) (.leaf ⟨shape0, 319400984787601950006⟩)) (.branch 168 (.leaf ⟨shape0, 322272616374787736886⟩) (.branch 169 (.leaf ⟨shape0, 82617379708728010038⟩) (.leaf ⟨shape0, 319393287624580687158⟩)))) (.branch 173 (.branch 171 (.leaf ⟨shape0, 244631560041786008886⟩) (.branch 172 (.leaf ⟨shape0, 266422100925502973238⟩) (.leaf ⟨shape0, 123183019267397018934⟩))) (.branch 174 (.leaf ⟨shape0, 271012502845438027062⟩) (.branch 175 (.leaf ⟨shape0, 165952530884894237826⟩) (.leaf ⟨shape0, 267682839069940770102⟩))))))))) (.branch 264 (.branch 220 (.branch 198 (.branch 187 (.branch 181 (.branch 178 (.branch 177 (.leaf ⟨shape0, 269552039623437772086⟩) (.leaf ⟨shape0, 317750482027349304630⟩)) (.branch 179 (.leaf ⟨shape0, 165819423705550054710⟩) (.branch 180 (.leaf ⟨shape0, 269757234098702050614⟩) (.leaf ⟨shape0, 241427463788078032182⟩)))) (.branch 184 (.branch 182 (.leaf ⟨shape0, 161156966705106019638⟩) (.branch 183 (.leaf ⟨shape0, 267680958885753808182⟩) (.leaf ⟨shape0, 267684114965161862454⟩))) (.branch 185 (.leaf ⟨shape0, 136315465684310844726⟩) (.branch 186 (.leaf ⟨shape0, 161362111866629547318⟩) (.leaf ⟨shape0, 318784164298826212662⟩))))) (.branch 192 (.branch 189 (.branch 188 (.leaf ⟨shape0, 241425501928007951670⟩) (.leaf ⟨shape0, 161362128818227930422⟩)) (.branch 190 (.leaf ⟨shape0, 319399747724619048246⟩) (.branch 191 (.leaf ⟨shape0, 317682424709380636926⟩) (.leaf ⟨shape0, 319317591032528135478⟩)))) (.branch 195 (.branch 193 (.leaf ⟨shape0, 83829314201420850486⟩) (.branch 194 (.leaf ⟨shape0, 136309203609762686262⟩) (.leaf ⟨shape0, 317676062099468443902⟩))) (.branch 196 (.leaf ⟨shape0, 162574196612126238006⟩) (.branch 197 (.leaf ⟨shape0, 136289816275505373438⟩) (.leaf ⟨shape0, 160131680365422641406⟩)))))) (.branch 209 (.branch 203 (.branch 200 (.branch 199 (.leaf ⟨shape0, 162554859728965009662⟩) (.leaf ⟨shape0, 453431439541379892534⟩)) (.branch 201 (.leaf ⟨shape0, 240029172742453364022⟩) (.branch 202 (.leaf ⟨shape0, 241417860206071163766⟩) (.leaf ⟨shape0, 44433606156760147254⟩)))) (.branch 206 (.branch 204 (.leaf ⟨shape0, 75667473618765917046⟩) (.branch 205 (.leaf ⟨shape0, 322673688880950379830⟩) (.leaf ⟨shape0, 244700971810302559542⟩))) (.branch 207 (.leaf ⟨shape0, 454743967900986869046⟩) (.branch 208 (.leaf ⟨shape0, 318990544211751044406⟩) (.leaf ⟨shape0, 83779067352231732534⟩))))) (.branch 214 (.branch 211 (.branch 210 (.leaf ⟨shape0, 83776612623761442102⟩) (.leaf ⟨shape0, 323493868852900889910⟩)) (.branch 212 (.leaf ⟨shape0, 241426736679409255734⟩) (.branch 213 (.leaf ⟨shape0, 135147015123579462966⟩) (.leaf ⟨shape0, 241418921625726510390⟩)))) (.branch 217 (.branch 215 (.leaf ⟨shape0, 241375437864951514422⟩) (.branch 216 (.leaf ⟨shape0, 440914527236515212150⟩) (.leaf ⟨shape0, 74026608209022200694⟩))) (.branch 218 (.leaf ⟨shape0, 322069201046823545718⟩) (.branch 219 (.leaf ⟨shape0, 322311317422069278006⟩) (.leaf ⟨shape0, 532137846446915890038⟩))))))) (.branch 242 (.branch 231 (.branch 225 (.branch 222 (.branch 221 (.leaf ⟨shape0, 70698597618069300534⟩) (.leaf ⟨shape0, 319392044164867589430⟩)) (.branch 223 (.leaf ⟨shape0, 244621941550757995830⟩) (.branch 224 (.leaf ⟨shape0, 319343223561524249910⟩) (.leaf ⟨shape0, 482678173813112210742⟩)))) (.branch 228 (.branch 226 (.leaf ⟨shape0, 453636632451134563638⟩) (.branch 227 (.leaf ⟨shape0, 533529326105467913526⟩) (.leaf ⟨shape0, 270969168664757578614⟩))) (.branch 229 (.leaf ⟨shape0, 83831093348723877174⟩) (.branch 230 (.leaf ⟨shape0, 231492651213252224310⟩) (.leaf ⟨shape0, 322185749083099784502⟩))))) (.branch 236 (.branch 233 (.branch 232 (.leaf ⟨shape0, 136355793536864249142⟩) (.leaf ⟨shape0, 318983046615274382646⟩)) (.branch 234 (.leaf ⟨shape0, 73205831849019485046⟩) (.branch 235 (.leaf ⟨shape0, 70705033428062481270⟩) (.leaf ⟨shape0, 269539219665259637622⟩)))) (.branch 239 (.branch 237 (.leaf ⟨shape0, 167594899187244247926⟩) (.branch 238 (.leaf ⟨shape0, 230795790007674645366⟩) (.leaf ⟨shape0, 269577693773845539702⟩))) (.branch 240 (.leaf ⟨shape0, 162670208300517795126⟩) (.branch 241 (.leaf ⟨shape0, 75629700834405165942⟩) (.leaf ⟨shape0, 319400934703331060598⟩)))))) (.branch 253 (.branch 247 (.branch 244 (.branch 243 (.leaf ⟨shape0, 319392044138154976566⟩) (.leaf ⟨shape0, 83785479679583741238⟩)) (.branch 245 (.leaf ⟨shape0, 319391466465106897782⟩) (.branch 246 (.leaf ⟨shape0, 244631509957518058806⟩) (.leaf ⟨shape0, 267682261443545705334⟩)))) (.branch 250 (.branch 248 (.leaf ⟨shape0, 479697637985385753462⟩) (.branch 249 (.leaf ⟨shape0, 322274395497635554614⟩) (.leaf ⟨shape0, 69922720244791028598⟩))) (.branch 251 (.leaf ⟨shape0, 319395249531303781686⟩) (.branch 252 (.leaf ⟨shape0, 86338328350201260918⟩) (.leaf ⟨shape0, 243479421884235294006⟩))))) (.branch 258 (.branch 255 (.branch 254 (.leaf ⟨shape0, 83010317759248360758⟩) (.leaf ⟨shape0, 319394672628782902134⟩)) (.branch 256 (.leaf ⟨shape0, 266883823437575924598⟩) (.branch 257 (.leaf ⟨shape0, 87043682451042624822⟩) (.leaf ⟨shape0, 270969170976339176310⟩)))) (.branch 261 (.branch 259 (.leaf ⟨shape0, 83837506446603085110⟩) (.branch 260 (.leaf ⟨shape0, 83779217605035582774⟩) (.leaf ⟨shape0, 318907300709481080118⟩))) (.branch 262 (.leaf ⟨shape0, 320212247448272808822⟩) (.branch 263 (.leaf ⟨shape0, 532131435660621219126⟩) (.leaf ⟨shape0, 532431263204383435638⟩)))))))) (.branch 308 (.branch 286 (.branch 275 (.branch 269 (.branch 266 (.branch 265 (.leaf ⟨shape0, 243927880296548576118⟩) (.leaf ⟨shape0, 447866718233085535542⟩)) (.branch 267 (.leaf ⟨shape0, 532841701468652743542⟩) (.branch 268 (.leaf ⟨shape0, 532431411145605688182⟩) (.leaf ⟨shape0, 244710587989748974902⟩)))) (.branch 272 (.branch 270 (.leaf ⟨shape0, 456419233999060198710⟩) (.branch 271 (.leaf ⟨shape0, 440915734219214859126⟩) (.leaf ⟨shape0, 474131711235449087286⟩))) (.branch 273 (.leaf ⟨shape0, 532136467203229264758⟩) (.branch 274 (.leaf ⟨shape0, 532841653695966391158⟩) (.leaf ⟨shape0, 482640907460760087414⟩))))) (.branch 280 (.branch 277 (.branch 276 (.leaf ⟨shape0, 479901430534568979318⟩) (.leaf ⟨shape0, 482674658594663687478⟩)) (.branch 278 (.leaf ⟨shape0, 532431413457187285878⟩) (.branch 279 (.leaf ⟨shape0, 165819424476077253942⟩) (.leaf ⟨shape0, 316520736798446216502⟩)))) (.branch 283 (.branch 281 (.leaf ⟨shape0, 527373470676477044022⟩) (.branch 282 (.leaf ⟨shape0, 454734349336593229110⟩) (.leaf ⟨shape0, 322274397833669421942⟩))) (.branch 284 (.leaf ⟨shape0, 318990694464554894646⟩) (.branch 285 (.leaf ⟨shape0, 535256052828690247926⟩) (.leaf ⟨shape0, 454731141631862826294⟩)))))) (.branch 297 (.branch 291 (.branch 288 (.branch 287 (.leaf ⟨shape0, 322106272382428636470⟩) (.leaf ⟨shape0, 454724730845565216054⟩)) (.branch 289 (.leaf ⟨shape0, 533662434679132302198⟩) (.branch 290 (.leaf ⟨shape0, 161412008125943014710⟩) (.leaf ⟨shape0, 640316225393073367926⟩)))) (.branch 294 (.branch 292 (.leaf ⟨shape0, 456432067949001024822⟩) (.branch 293 (.leaf ⟨shape0, 532431261638876767542⟩) (.leaf ⟨shape0, 532226216670341409654⟩))) (.branch 295 (.leaf ⟨shape0, 443288304393152670582⟩) (.branch 296 (.leaf ⟨shape0, 532137846422463620406⟩) (.leaf ⟨shape0, 270890090632529601846⟩))))) (.branch 302 (.branch 299 (.branch 298 (.leaf ⟨shape0, 532343040897727898934⟩) (.leaf ⟨shape0, 532317391583052588342⟩)) (.branch 300 (.leaf ⟨shape0, 270969168640305308982⟩) (.branch 301 (.leaf ⟨shape0, 270886934553121547574⟩) (.leaf ⟨shape0, 322599295654090794294⟩)))) (.branch 305 (.branch 303 (.leaf ⟨shape0, 453636437507753157942⟩) (.branch 304 (.leaf ⟨shape0, 453522417974919603510⟩) (.leaf ⟨shape0, 269738002559246837046⟩))) (.branch 306 (.leaf ⟨shape0, 322266204022980519222⟩) (.branch 307 (.leaf ⟨shape0, 532317392358847063350⟩) (.leaf ⟨shape0, 227512678403446188918⟩))))))) (.branch 330 (.branch 319 (.branch 313 (.branch 310 (.branch 309 (.leaf ⟨shape0, 322678375997900368758⟩) (.leaf ⟨shape0, 244747659325351126326⟩)) (.branch 311 (.leaf ⟨shape0, 241465336740974683446⟩) (.branch 312 (.leaf ⟨shape0, 319413759358035078006⟩) (.leaf ⟨shape0, 241343526309808858422⟩)))) (.branch 316 (.branch 314 (.leaf ⟨shape0, 325184852578262362998⟩) (.branch 315 (.leaf ⟨shape0, 318981653648829424950⟩) (.leaf ⟨shape0, 266294582169617083254⟩))) (.branch 317 (.leaf ⟨shape0, 318939245372838094134⟩) (.branch 318 (.leaf ⟨shape0, 318786076894065960246⟩) (.leaf ⟨shape0, 318991271369330238774⟩))))) (.branch 324 (.branch 321 (.branch 320 (.leaf ⟨shape0, 318734100211314566454⟩) (.leaf ⟨shape0, 266883773353307974518⟩)) (.branch 322 (.leaf ⟨shape0, 322107075540774595446⟩) (.branch 323 (.leaf ⟨shape0, 240510515518936737078⟩) (.leaf ⟨shape0, 243927685353167170422⟩)))) (.branch 327 (.branch 325 (.leaf ⟨shape0, 75667769501210422134⟩) (.branch 326 (.leaf ⟨shape0, 82439631008598371190⟩) (.leaf ⟨shape0, 270965963271608773494⟩))) (.branch 328 (.leaf ⟨shape0, 637490637284731038582⟩) (.branch 329 (.leaf ⟨shape0, 87159103939676777334⟩) (.leaf ⟨shape0, 640315328354939612022⟩)))))) (.branch 341 (.branch 335 (.branch 332 (.branch 331 (.leaf ⟨shape0, 318991283917859367798⟩) (.leaf ⟨shape0, 322069201022371276086⟩)) (.branch 333 (.leaf ⟨shape0, 270145186911606057846⟩) (.branch 334 (.leaf ⟨shape0, 74025228965335575414⟩) (.leaf ⟨shape0, 318785499218760477558⟩)))) (.branch 338 (.branch 336 (.leaf ⟨shape0, 637452750388961538294⟩) (.branch 337 (.leaf ⟨shape0, 532226218211395808118⟩) (.leaf ⟨shape0, 270965963247156503862⟩))) (.branch 339 (.leaf ⟨shape0, 319392058229995907958⟩) (.branch 340 (.leaf ⟨shape0, 83055216745972804470⟩) (.leaf ⟨shape0, 453952045448558585142⟩))))) (.branch 347 (.branch 344 (.branch 342 (.leaf ⟨shape0, 88800070288483593078⟩) (.branch 343 (.leaf ⟨shape0, 241420474580405888310⟩) (.leaf ⟨shape0, 637247605227438010614⟩))) (.branch 345 (.leaf ⟨shape0, 318984282112747676982⟩) (.branch 346 (.leaf ⟨shape0, 532841703780234341238⟩) (.leaf ⟨shape0, 319394572435794732342⟩)))) (.branch 350 (.branch 348 (.leaf ⟨shape0, 325136910158069035254⟩) (.branch 349 (.leaf ⟨shape0, 320212839213161818998⟩) (.leaf ⟨shape0, 535259258221839053046⟩))) (.branch 351 (.leaf ⟨shape0, 320221715686496971638⟩) (.branch 352 (.leaf ⟨shape0, 319413809442303028086⟩) (.leaf ⟨shape0, 320215453611948813174⟩)))))))))


private def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, code => code % 512 :: unpack n (code / 512)


set_option maxHeartbeats 5000000 in
theorem dictionary_ok : poolValid dictionary = true := by decide +kernel

private noncomputable def checkOne (p : List Vertex) (i : Nat) : Bool :=
  if i < 353 then poolFits dictionary p i
  else E19H3Case5ExactSixCertificate.excluded.contains p

private noncomputable def checked (key : Nat × Nat) (codes : List Nat) : Bool :=
  (if key.1 = 3 then
    E19H3Case5PackedGeometry.streamSecond checkOne 0 3 4 3 key.2 codes
  else
    E19H3Case5PackedGeometry.streamPrefix checkOne 0 3 5 key.1 codes) == some []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem verify (key : Nat × Nat) (codes : List (Nat × Nat))
    (h : checked key (codes.flatMap fun (n,code) => unpack n code) = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.Certificate key := by
  have hh : zipAll checkOne (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.profiles key)
      (codes.flatMap fun (n,code) => unpack n code) = true := by
    by_cases hk : key.1 = 3
    · simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.profiles,hk,if_true]
      exact E19H3Case5PackedGeometry.stream_second _ _ _ _ _ _ _
        (by simpa only [checked,hk,if_true,beq_iff_eq] using h)
    · simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.profiles,hk,if_false]
      exact E19H3Case5PackedGeometry.stream_prefix _ _ _ _ _ _
        (by simpa only [checked,hk,if_false,beq_iff_eq] using h)
  intro p hp
  obtain ⟨i,hf⟩ := zipAll_exists _ _ _ hh hp
  unfold checkOne at hf
  split at hf
  · exact Or.inl (schedule_of_pool_entry _ _ _ dictionary_ok hf)
  · exact Or.inr (E19H3Case5ExactSixCertificate.excluded_impossible p (List.contains_iff_mem.mp hf))

private noncomputable def checkedSecond (m k : Nat) (codes : List Nat) : Bool :=
  E19H3Case5PackedGeometry.streamSecond checkOne 0 3 4 m k codes == some []

theorem verifySecond (m k : Nat) (pieces : List (Nat × Nat))
    (h : checkedSecond m k (pieces.flatMap fun (n,c) => unpack n c) = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.SecondCertificate (m,k) := by
  intro p hp
  unfold checkedSecond at h
  obtain ⟨i,hf⟩ := zipAll_exists _ _ _
    (E19H3Case5PackedGeometry.stream_second _ _ _ _ _ _ _ (beq_iff_eq.mp h)) hp
  unfold checkOne at hf
  split at hf
  · exact Or.inl (schedule_of_pool_entry _ _ _ dictionary_ok hf)
  · exact Or.inr (E19H3Case5ExactSixCertificate.excluded_impossible p (List.contains_iff_mem.mp hf))


private noncomputable def checkedFive (k : Nat) (codes : List Nat) : Bool :=
  E19H3Case5PackedGeometry.streamSecond checkOne 0 3 4 5 k codes == some []

theorem verifyFive (k : Nat) (pieces : List (Nat × Nat))
    (h : checkedFive k (pieces.flatMap fun (n,c) => unpack n c) = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.FiveCertificate k := by
  intro p hp
  unfold checkedFive at h
  obtain ⟨i,hf⟩ := zipAll_exists _ _ _
    (E19H3Case5PackedGeometry.stream_second _ _ _ _ _ _ _ (beq_iff_eq.mp h)) hp
  unfold checkOne at hf
  split at hf
  · exact Or.inl (schedule_of_pool_entry _ _ _ dictionary_ok hf)
  · exact Or.inr (E19H3Case5ExactSixCertificate.excluded_impossible p (List.contains_iff_mem.mp hf))


private noncomputable def checkedFiveThird (t : Nat) (codes : List Nat) : Bool :=
  E19H3Case5PackedGeometry.streamThird checkOne 0 3 3 5 6 t codes == some []

theorem verifyFiveThird (t : Nat) (pieces : List (Nat × Nat))
    (h : checkedFiveThird t (pieces.flatMap fun (n,c) => unpack n c) = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.FiveThird t := by
  intro p hp
  unfold checkedFiveThird at h
  obtain ⟨i,hf⟩ := zipAll_exists _ _ _
    (E19H3Case5PackedGeometry.stream_third _ _ _ _ _ _ _ _ (beq_iff_eq.mp h)) hp
  unfold checkOne at hf
  split at hf
  · exact Or.inl (schedule_of_pool_entry _ _ _ dictionary_ok hf)
  · exact Or.inr (E19H3Case5ExactSixCertificate.excluded_impossible p (List.contains_iff_mem.mp hf))


private noncomputable def checkedThreeThird (k t : Nat) (codes : List Nat) : Bool :=
  E19H3Case5PackedGeometry.streamThird checkOne 0 3 3 3 k t codes == some []

theorem verifyThreeThird (k t : Nat) (pieces : List (Nat × Nat))
    (h : checkedThreeThird k t (pieces.flatMap fun (n,c) => unpack n c) = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.ThreeThird k t := by
  intro p hp
  unfold checkedThreeThird at h
  obtain ⟨i,hf⟩ := zipAll_exists _ _ _
    (E19H3Case5PackedGeometry.stream_third _ _ _ _ _ _ _ _ (beq_iff_eq.mp h)) hp
  unfold checkOne at hf
  split at hf
  · exact Or.inl (schedule_of_pool_entry _ _ _ dictionary_ok hf)
  · exact Or.inr (E19H3Case5ExactSixCertificate.excluded_impossible p (List.contains_iff_mem.mp hf))

end E19H3Case5Ordered.Case036API
