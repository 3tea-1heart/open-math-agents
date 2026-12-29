import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1` (`n = 13`, `n_4 = 8`, `n_3 ∈ {1, 2}`)

Analytically closes 100% of `n_4 = 8, n_3 = 1` (`|L_3| = 9`) via `E19H44H1`:
- Case B (`∃ b4* ∈ L_4, Disjoint b4* b3`): `k = 8`, `d = 7` balanced pre-cover (`close_n4_eq_8_d7_d3_le_1`,
  exported for reuse in `n_3 = 2` Case 3b);
- Case A (`b3` hits all 8 four-blocks): `k = 9`, `d_4 ≥ 2` on `b3`, closed via balanced pre-cover
  for `|P| ≤ 2` (`exists_disj_or_other_L4`) and explicit 9-step schedule for `|W_1| = 3`
  (`w1_distinct_4blocks_of_c2_56`).

Reduces `n_4 = 8, |L_3| = 10` (`n_3 = 2`, `33 ≤ |L| ≤ 34`) into two disjoint sub-leaves:
- `H1`: at least one 3-block hits all 8 four-blocks (Cases 1 and 2, `k = 9`);
- `H2`: every 3-block is disjoint from some 4-block (Cases 3a and 3b, `k = 8`).
-/

section

open Finset
open scoped Classical
open E19H44Core

namespace E19H44H1

private abbrev Block13 := Finset (Fin 13)

/- ## Structural Helpers for `n_4 = 8` -/

lemma b3_hits_all_8_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 8)
    (b3 : Block13) (hb3 : b3 ∈ L.filter fun b => b.card = 3)
    (hhits : ∀ a ∈ L.filter fun b => b.card = 4, (a ∩ b3).Nonempty) :
    (∀ v ∈ b3, 2 ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card) ∧
    (b3.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 2).card = 1 := by
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  have hd4_eq : ∀ v, d4 v = (L4.filter fun a => v ∈ a).card := fun v => by
    have : (L.filter fun b => b.card = 4 ∧ v ∈ b) = L4.filter fun a => v ∈ a := by
      ext a; simp [L4, and_assoc]
    exact congrArg card this
  have hsum : ∑ v ∈ b3, d4 v = 8 := by
    have hdisj : (b3 : Set (Fin 13)).PairwiseDisjoint (fun v => L4.filter fun a => v ∈ a) := by
      intro x hx y hy hxy
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro a hax hay
      have haL : a ∈ L := (mem_filter.mp (mem_filter.mp hax).1).1
      have ha4 : a.card = 4 := (mem_filter.mp (mem_filter.mp hax).1).2
      have hne : a ≠ b3 := fun h => by rw [h, (mem_filter.mp hb3).2] at ha4; omega
      have h2 : 2 ≤ (a ∩ b3).card := by
        have hsub : ({x, y} : Block13) ⊆ a ∩ b3 := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨(mem_filter.mp hax).2, hx⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp hay).2, hy⟩
        exact (by rw [card_pair hxy] : 2 ≤ ({x, y} : Block13).card).trans (card_le_card hsub)
      have h1 := hlin a haL b3 (mem_filter.mp hb3).1 hne
      omega
    have hunion : b3.biUnion (fun v => L4.filter fun a => v ∈ a) = L4 := by
      ext a; rw [mem_biUnion]; constructor
      · rintro ⟨_, _, ha⟩; exact (mem_filter.mp ha).1
      · intro ha; obtain ⟨v, hv⟩ := hhits a ha
        exact ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨ha, (mem_inter.mp hv).1⟩⟩
    have hc := card_biUnion hdisj
    rw [hunion] at hc
    have hL4c : L4.card = 8 := hn4
    rw [hL4c] at hc
    exact (sum_congr rfl fun v _ => hd4_eq v).trans hc.symm
  have hle3 : ∀ v ∈ b3, d4 v ≤ 3 := fun v hv => by
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    change _ + 3 * d4 v + 2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 12 at h12
    have h3pos : 1 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card :=
      Finset.card_pos.mpr ⟨b3, mem_filter.mpr ⟨(mem_filter.mp hb3).1, (mem_filter.mp hb3).2, hv⟩⟩
    omega
  have hge2 : ∀ v ∈ b3, 2 ≤ d4 v := by
    intro v hv
    by_contra hlt
    have h1 := add_sum_erase b3 d4 hv
    have h2 : ∑ x ∈ b3.erase v, d4 x ≤ ∑ _x ∈ b3.erase v, 3 := sum_le_sum fun x hx => hle3 x (mem_erase.mp hx).2
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, (mem_filter.mp hb3).2] at h2
    omega
  refine ⟨hge2, ?_⟩
  change (b3.filter fun v => d4 v ≤ 2).card = 1
  have hne0 : (b3.filter fun v => d4 v ≤ 2).card ≠ 0 := by
    intro h0
    have hall3 : ∀ v ∈ b3, d4 v = 3 := fun v hv => by
      have hge := hge2 v hv; have hle := hle3 v hv
      by_contra hne3
      have hmem : v ∈ b3.filter fun v => d4 v ≤ 2 := mem_filter.mpr ⟨hv, by omega⟩
      have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
    have h9 : ∑ v ∈ b3, d4 v = 9 := by
      calc ∑ v ∈ b3, d4 v = ∑ _v ∈ b3, 3 := sum_congr rfl hall3
        _ = 9 := by rw [sum_const, smul_eq_mul, (mem_filter.mp hb3).2]
    omega
  have hle1 : (b3.filter fun v => d4 v ≤ 2).card ≤ 1 := by
    by_contra hgt1
    have h2 : 2 ≤ (b3.filter fun v => d4 v ≤ 2).card := by omega
    obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hSc
    have hx := mem_filter.mp (hSsub (mem_insert_self x {y}))
    have hy := mem_filter.mp (hSsub (mem_insert_of_mem (mem_singleton_self y)))
    have hrest : ((b3.erase x).erase y).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy.1⟩), card_erase_of_mem hx.1, (mem_filter.mp hb3).2]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrest
    have hzb3 : z ∈ b3 := (mem_erase.mp (mem_erase.mp (hz_eq ▸ mem_singleton_self z)).2).2
    have hdz := hle3 z hzb3
    have h1 := add_sum_erase b3 d4 hx.1
    have h2' := add_sum_erase (b3.erase x) d4 (mem_erase.mpr ⟨hxy.symm, hy.1⟩)
    rw [hz_eq, sum_singleton] at h2'
    omega
  omega

lemma exists_disj_or_other_L4 (L : Finset Block13)
    (hn4 : (L.filter fun b => b.card = 4).card = 8)
    (hc2 : 54 ≤ ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card)
    (b1 : Block13) (hb1 : b1 ∈ L.filter fun b => b.card = 4) :
    ∃ bB ∈ (L.filter fun b => b.card = 4).erase b1,
      ∀ a ∈ (L.filter fun b => b.card = 4).erase b1, a ≠ bB → (a ∩ b1).Nonempty := by
  let L4 := L.filter fun b => b.card = 4
  by_cases hex : ∃ bB ∈ L4.erase b1, Disjoint bB b1
  · obtain ⟨bB, hbB, hdisjB⟩ := hex
    refine ⟨bB, hbB, fun a ha hne => ?_⟩
    by_contra hnot
    have hdisjA : Disjoint a b1 := Finset.disjoint_left.mpr fun x hxa hxb => hnot ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩
    have hoff : L4.offDiag.card = 56 := by rw [Finset.offDiag_card]; dsimp only [L4]; rw [hn4]
    have haL4 := (mem_erase.mp ha).2; have ha_ne := (mem_erase.mp ha).1
    have hbBL4 := (mem_erase.mp hbB).2; have hbB_ne := (mem_erase.mp hbB).1
    let bad4 : Finset (Block13 × Block13) := {(bB, b1), (b1, bB), (a, b1), (b1, a)}
    have hbad_sub : bad4 ⊆ L4.offDiag := by
      intro p hp
      simp only [bad4, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact mem_offDiag.mpr ⟨hbBL4, hb1, hbB_ne⟩
      · exact mem_offDiag.mpr ⟨hb1, hbBL4, hbB_ne.symm⟩
      · exact mem_offDiag.mpr ⟨haL4, hb1, ha_ne⟩
      · exact mem_offDiag.mpr ⟨hb1, haL4, ha_ne.symm⟩
    have hbad_card : bad4.card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [ha_ne]
      · simp [ha_ne.symm, hne.symm]
      · simp [hbB_ne, hne.symm]
    have hdisj_bad : Disjoint (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) bad4 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have hint := (mem_filter.mp hp1).2
      simp only [bad4, mem_insert, mem_singleton] at hp2
      rcases hp2 with rfl | rfl | rfl | rfl
      · obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisjB (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisjB.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisjA (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisjA.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
    have hle := card_le_card (union_subset (filter_subset (fun p : Block13 × Block13 => (p.1 ∩ p.2).Nonempty) L4.offDiag) hbad_sub)
    rw [card_union_of_disjoint hdisj_bad, hoff, hbad_card] at hle
    dsimp only [L4] at hle; omega
  · push Not at hex
    have hpos : 0 < (L4.erase b1).card := by rw [card_erase_of_mem hb1, show L4.card = 8 from hn4]; omega
    obtain ⟨bB, hbB⟩ := Finset.card_pos.mp hpos
    refine ⟨bB, hbB, fun a ha _ => ?_⟩
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hex a ha)
    exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩

lemma n4_8_k8_no_over (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 8)
    (hd3_le2 : ∀ w : Fin 13, (L.filter fun b => b.card = 3 ∧ w ∈ b).card ≤ 2)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 N : Fin 8 → Finset Block13) :
    let L2 := L.filter fun e => e.card = 2
    let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
    let rem := fun (F : Fin 8 → Finset Block13) (v : Fin 13) =>
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
    let Phi := fun (F : Fin 8 → Finset Block13) => ∑ v : Fin 13, (rem F v - (13 - 8))
    let Valid := fun (F : Fin 8 → Finset Block13) =>
      (∀ c, F c ⊆ L2) ∧
      (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
      (∀ v ∈ P, rem F v ≤ rem N0 v)
    Valid N →
    (∀ N', Valid N' → 100 * Phi N + (78 - (Finset.univ.biUnion N).card) ≤
      100 * Phi N' + (78 - (Finset.univ.biUnion N').card)) →
    ∀ u : Fin 13, u ∉ P → rem N u ≤ 13 - 8 := by
  dsimp only
  intro hVN hNmin
  refine no_over_n4_eq_8 L hsize hlin hcov hb4 hn4 (by omega) (by omega) c3 hc3 N0 N hVN hNmin ?_
  intro u remU d4U d3U nbrU hd4u hd3u hremu hmax
  have hob := overload_bounds L hsize hlin hcov hb4 (by omega) c3 hc3 N0 N
    (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1) hVN hNmin hremu
  have hnbr_pos : 0 < nbrU.card := by have h1 : nbrU.card = remU u := hob.1; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hnbr_pos
  have hm := hmax w hw
  have h3w : d3U w ≤ 2 := by convert hd3_le2 w
  exact ⟨w, hw, by omega⟩

lemma n4_8_k9_no_over (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 8)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 9)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Finset (Fin 13)) (hSc : S.card ≤ 4)
    (hS : ∀ w : Fin 13, (L.filter fun b => b.card = 4 ∧ w ∈ b).card ≤ 2 → w ∉ S →
      (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 0)
    (N0 N : Fin 9 → Finset Block13) :
    let L2 := L.filter fun e => e.card = 2
    let P := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1
    let rem := fun (F : Fin 9 → Finset Block13) (v : Fin 13) =>
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
    let Phi := fun (F : Fin 9 → Finset Block13) => ∑ v : Fin 13, (rem F v - (13 - 9))
    let Valid := fun (F : Fin 9 → Finset Block13) =>
      (∀ c, F c ⊆ L2) ∧
      (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
      (∀ v ∈ P, rem F v ≤ rem N0 v)
    Valid N →
    (∀ N', Valid N' → 100 * Phi N + (78 - (Finset.univ.biUnion N).card) ≤
      100 * Phi N' + (78 - (Finset.univ.biUnion N').card)) →
    ∀ u : Fin 13, u ∉ P → rem N u ≤ 13 - 9 := by
  dsimp only
  intro hVN hNmin
  refine no_over_n4_eq_8 L hsize hlin hcov hb4 hn4 (by omega) (by omega) c3 hc3 N0 N hVN hNmin ?_
  intro u remU d4U d3U nbrU hd4u hd3u hremu hmax
  have hob := overload_bounds L hsize hlin hcov hb4 (by omega) c3 hc3 N0 N
    (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 1) hVN hNmin hremu
  have hnbr_ge5 : 5 ≤ nbrU.card := by have h1 : nbrU.card = remU u := hob.1; omega
  have hne : (nbrU \ S).Nonempty := by
    have hsp := card_sdiff_add_card_inter nbrU S
    have hle : (nbrU ∩ S).card ≤ S.card := card_le_card inter_subset_right
    exact Finset.card_pos.mp (by omega)
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hwn, hwnS⟩ := mem_sdiff.mp hw
  have hm := hmax w hwn
  have hd4w_U : d4U w ≤ 2 := by omega
  have hd4w : (L.filter fun b => b.card = 4 ∧ w ∈ b).card ≤ 2 := by convert hd4w_U
  have hd3w : d3U w = 0 := by convert hS w hd4w hwnS
  exact ⟨w, hwn, by omega⟩

/- ## Shared `k = 8, d = 7, d_3 ≤ 1` Closure (covers `n_3 = 1 Case B` AND `n_3 = 2 Case 3b`) -/

set_option maxHeartbeats 1000000 in
lemma close_n4_eq_8_d7_d3_le_1 (L : Finset Block13)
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
    (hn4 : (L.filter fun b => b.card = 4).card = 8)
    (b4s : Block13) (_hb4s : b4s ∈ L.filter fun b => b.card = 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (eR : ↑((L.filter fun b => b.card = 4).erase b4s) ≃ Fin 7)
    (h1blk : ∀ j : Fin 7, ∀ b : ↑(L.filter fun b => 3 ≤ b.card), c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1)
    (hd3_le1 : ∀ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 1) : False := by
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let B3 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
  have hd3_eq : ∀ v : Fin 13, d3 v = if v ∈ B3 then 1 else 0 := fun v => by
    have hle : d3 v ≤ 1 := hd3_le1 v
    by_cases hv : v ∈ B3
    · rw [if_pos hv]; exact (mem_filter.mp hv).2
    · rw [if_neg hv]; by_contra hne0; exact hv (mem_filter.mpr ⟨mem_univ v, by omega⟩)
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hP_eq : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq0, hmag_le0⟩ := hmag
  rw [hn4] at hmag_eq0 hmag_le0
  have hmag_eq : 6 * W0.card + 2 * W1.card + 2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card + 16 * 8 =
      78 + ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by convert hmag_eq0
  have hmag_le : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 8 * (8 - 1) := by convert hmag_le0
  have hmag_b : 3 * W0.card + W1.card ≤ 3 := by omega
  by_cases hPe : P.card = 0
  · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe)
      (n4_8_k8_no_over L hsize hlin hcov hb4 hn4 (fun w => by have := hd3_le1 w; omega) c3 hc3 (fun _ => ∅))
  · let Aset := if W0.Nonempty then W0 else W1 \ B3
    let Bset := P \ Aset
    have hAB_sub : Aset ⊆ P := by
      dsimp only [Aset]; split_ifs
      · rw [hP_eq]; exact subset_union_left
      · rw [hP_eq]; exact sdiff_subset.trans subset_union_right
    have hAB_disj : Disjoint Aset Bset := disjoint_sdiff_self_right
    have hAB_union : Aset ∪ Bset = P := union_sdiff_of_subset hAB_sub
    obtain ⟨xs, hxs_inj, hxs_ran, hxs_A, hxs_B⟩ := enum_partition_2 Aset Bset hAB_disj
    have hm_pos : 0 < Aset.card + Bset.card := by
      rw [← card_union_of_disjoint hAB_disj, hAB_union]; omega
    have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hAB_union]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
    have hcard_m : Aset.card + Bset.card = W0.card + W1.card := by
      rw [← card_union_of_disjoint hAB_disj, hAB_union, hP_eq, card_union_of_disjoint hdisjW]
    let need_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
      let v := xs i
      (if d4 v = 0 then (if v ∈ B3 then 5 else 7)
       else (if v ∈ B3 then 3 else 5)) - (if i.1 = 0 ∧ d4 v = 1 then 1 else 0)
    let forbid_mid : Fin (Aset.card + Bset.card) → Finset (Fin 7) := fun i =>
      Finset.univ.filter fun j : Fin 7 => xs i ∈ (eR.symm j).1
    let io_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
      let v := xs i
      if d4 v = 0 then (if v ∈ B3 then 6 else 8)
      else if v ∈ B3 then (if W1.card = 3 then 4 else 3)
      else (if W1.card = 3 then 6 else 5)
    have hforb_le : ∀ i, (forbid_mid i).card ≤ d4 (xs i) := fun i => by
      refine Finset.card_le_card_of_injOn (fun j : Fin 7 => (eR.symm j).1) (fun j hj => ?_)
        (fun a _ b _ h => eR.symm.injective (Subtype.ext h))
      have hmem := (mem_erase.mp (eR.symm j).2).2
      exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hmem).1, (mem_filter.mp hmem).2, (mem_filter.mp (mem_coe.mp hj)).2⟩)
    have hforb_sum : ∑ i : Fin (Aset.card + Bset.card), (forbid_mid i).card ≤ W1.card := by
      calc ∑ i, (forbid_mid i).card ≤ ∑ i, d4 (xs i) := sum_le_sum fun i _ => hforb_le i
        _ = ∑ v ∈ P, d4 v := Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i)
            (fun _ _ _ _ h => hxs_inj h)
            (fun v hv => by rw [← hAB_union] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩)
            (fun _ _ => rfl)
        _ = W1.card := by
            rw [hP_eq, sum_union hdisjW]
            have h0 : ∑ v ∈ W0, d4 v = 0 := sum_eq_zero fun v hv => (mem_filter.mp hv).2
            have h1 : ∑ v ∈ W1, d4 v = W1.card := by
              rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_one]
            omega
    have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 7 := fun i => by
      have hf := hforb_le i; have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
      dsimp only [need_mid]; split_ifs <;> omega
    have hio_mid : ∀ j : Fin 7, ∀ i, j ∉ forbid_mid i →
        io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
          ∀ b, c3 b = (Equiv.refl (Fin 8)) ⟨0 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card := by
      intro j i hnf
      have hemb : (Equiv.refl (Fin 8)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ :=
        Fin.ext (by simp)
      rw [hemb]
      have hnot : xs i ∉ (eR.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
      change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
      have h3i := hd3_eq (xs i)
      have hjb4 : (eR.symm j).1.card = 4 := (mem_filter.mp (mem_erase.mp (eR.symm j).2).2).2
      have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
      dsimp only [io_mid]
      by_cases hd0 : d4 (xs i) = 0
      · simp only [if_pos hd0]
        have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j) hnot
        refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega
      · have hd1 : d4 (xs i) = 1 := by omega
        simp only [if_neg hd0]
        by_cases hw3 : W1.card = 3
        · have hc2_56 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 8 * (8 - 1) := by omega
          have hall := all_L4_inter_of_c2_eq L (by rw [hn4]; convert hc2_56)
          obtain ⟨B, hB⟩ := Finset.card_pos.mp (by change 0 < d4 (xs i); omega : 0 < (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card)
          obtain ⟨hBL, hB4, hxiB⟩ := mem_filter.mp hB
          have hne : (eR.symm j).1 ≠ B := fun heq => hnot (heq ▸ hxiB)
          have hint := hall _ (mem_erase.mp (eR.symm j).2).2 B (mem_filter.mpr ⟨hBL, hB4⟩) hne
          have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 B (h1blk j) hnot hBL (by omega) hxiB hint
          refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega
        · have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j) hnot
          refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega
    let c00 := (W0 \ B3).card
    let c01 := (W0 ∩ B3).card
    let c10 := (W1 \ B3).card
    let c11 := (W1 ∩ B3).card
    have hcW0 : c00 + c01 = W0.card := card_sdiff_add_card_inter W0 B3
    have hcW1 : c10 + c11 = W1.card := card_sdiff_add_card_inter W1 B3
    have hsum_need : ∑ i : Fin (Aset.card + Bset.card), need_mid i =
        7 * c00 + 5 * c01 + 5 * c10 + 3 * c11 - (if W0.card = 0 then 1 else 0) := by
      let fbase : Fin 13 → ℕ := fun v =>
        if d4 v = 0 then (if v ∈ B3 then 5 else 7) else (if v ∈ B3 then 3 else 5)
      have hsum_base : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = 7 * c00 + 5 * c01 + 5 * c10 + 3 * c11 := by
        have hbij : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = ∑ v ∈ P, fbase v :=
          Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i) (fun _ _ _ _ h => hxs_inj h)
            (fun v hv => by rw [← hAB_union] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩)
            (fun _ _ => rfl)
        rw [hbij, hP_eq, sum_union hdisjW]
        have hW0_sum : ∑ v ∈ W0, fbase v = 7 * c00 + 5 * c01 := by
          rw [← sdiff_union_inter W0 B3, sum_union (disjoint_sdiff_inter W0 B3)]
          have h1 : ∑ v ∈ W0 \ B3, fbase v = 7 * c00 := by
            calc ∑ v ∈ W0 \ B3, fbase v = ∑ _v ∈ W0 \ B3, 7 := sum_congr rfl fun v hv => by
                  have h0 : d4 v = 0 := (mem_filter.mp (mem_sdiff.mp hv).1).2
                  have hn : v ∉ B3 := (mem_sdiff.mp hv).2
                  simp [fbase, h0, hn]
              _ = 7 * c00 := by rw [sum_const, smul_eq_mul]; ring
          have h2 : ∑ v ∈ W0 ∩ B3, fbase v = 5 * c01 := by
            calc ∑ v ∈ W0 ∩ B3, fbase v = ∑ _v ∈ W0 ∩ B3, 5 := sum_congr rfl fun v hv => by
                  have h0 : d4 v = 0 := (mem_filter.mp (mem_inter.mp hv).1).2
                  have hm : v ∈ B3 := (mem_inter.mp hv).2
                  simp [fbase, h0, hm]
              _ = 5 * c01 := by rw [sum_const, smul_eq_mul]; ring
          omega
        have hW1_sum : ∑ v ∈ W1, fbase v = 5 * c10 + 3 * c11 := by
          rw [← sdiff_union_inter W1 B3, sum_union (disjoint_sdiff_inter W1 B3)]
          have h1 : ∑ v ∈ W1 \ B3, fbase v = 5 * c10 := by
            calc ∑ v ∈ W1 \ B3, fbase v = ∑ _v ∈ W1 \ B3, 5 := sum_congr rfl fun v hv => by
                  have h1' : d4 v = 1 := (mem_filter.mp (mem_sdiff.mp hv).1).2
                  have hn : v ∉ B3 := (mem_sdiff.mp hv).2
                  simp [fbase, h1', hn]
              _ = 5 * c10 := by rw [sum_const, smul_eq_mul]; ring
          have h2 : ∑ v ∈ W1 ∩ B3, fbase v = 3 * c11 := by
            calc ∑ v ∈ W1 ∩ B3, fbase v = ∑ _v ∈ W1 ∩ B3, 3 := sum_congr rfl fun v hv => by
                  have h1' : d4 v = 1 := (mem_filter.mp (mem_inter.mp hv).1).2
                  have hm : v ∈ B3 := (mem_inter.mp hv).2
                  simp [fbase, h1', hm]
              _ = 3 * c11 := by rw [sum_const, smul_eq_mul]; ring
          omega
        omega
      let i0 : Fin (Aset.card + Bset.card) := ⟨0, hm_pos⟩
      have hsp1 := add_sum_erase Finset.univ need_mid (mem_univ i0)
      have hsp2 := add_sum_erase Finset.univ (fun i => fbase (xs i)) (mem_univ i0)
      have hrest : ∑ i ∈ Finset.univ.erase i0, need_mid i = ∑ i ∈ Finset.univ.erase i0, fbase (xs i) :=
        sum_congr rfl fun i hi => by
          have hne : i.1 ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
          simp [need_mid, fbase, hne]
      by_cases hw0 : W0.card = 0
      · have hxs0_d1 : d4 (xs i0) = 1 := by
          have hp : d4 (xs i0) ≤ 1 := (mem_filter.mp (hxs_P i0)).2
          by_contra hne1; have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i0, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩; omega
        have h0eq : need_mid i0 = fbase (xs i0) - 1 := by simp [need_mid, fbase, i0, hxs0_d1]
        have hfb_pos : 1 ≤ fbase (xs i0) := by dsimp only [fbase]; split_ifs <;> omega
        rw [if_pos hw0]; omega
      · have hW0ne : W0.Nonempty := Finset.card_pos.mp (by omega)
        have hAeq : Aset = W0 := if_pos hW0ne
        have hxs0_d0 : d4 (xs i0) = 0 := by
          have hApos : 0 < Aset.card := by rw [hAeq]; exact Finset.card_pos.mpr hW0ne
          have h0 : xs i0 ∈ Aset := (hxs_A i0).mpr hApos
          rw [hAeq] at h0; exact (mem_filter.mp h0).2
        have h0eq : need_mid i0 = fbase (xs i0) := by simp [need_mid, fbase, i0, hxs0_d0]
        rw [if_neg hw0]; omega
    obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
      precover_from_parts L (f := 0) (d := 7) (l := 0) (by omega) (by omega)
        c3 (Equiv.refl (Fin 8)) xs hxs_inj (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
        need_mid forbid_mid hfeas
        (fun t => Fin.elim0 t)
        (fun j i hnf b hb => by
          have hemb : (Equiv.refl (Fin 8)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
          rw [hemb] at hb; rw [h1blk j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
        (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
        io_mid hio_mid (fun _ => ∅) (fun _ u => Fin.elim0 u)
        (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero]
          rw [hsum_need] at hdM
          have hD_le : D ≤ W1.card := hDF.trans hforb_sum
          have hM_le : M ≤ W0.card + W1.card := by omega
          have hD_s1 : s = 1 → D ≤ M := fun h => by rw [h, one_mul] at hDsM; exact hDsM
          have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
          have hc_pos_00 : d4 (xs i) = 0 → xs i ∉ B3 → 1 ≤ c00 := fun h0 hnb =>
            Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h0⟩, hnb⟩⟩
          have hc_pos_01 : d4 (xs i) = 0 → xs i ∈ B3 → 1 ≤ c01 := fun h0 hmb =>
            Finset.card_pos.mpr ⟨xs i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h0⟩, hmb⟩⟩
          have hc_pos_10 : d4 (xs i) = 1 → xs i ∉ B3 → 1 ≤ c10 := fun h1 hnb =>
            Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hnb⟩⟩
          have hc_pos_11 : d4 (xs i) = 1 → xs i ∈ B3 → 1 ≤ c11 := fun h1 hmb =>
            Finset.card_pos.mpr ⟨xs i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hmb⟩⟩
          dsimp only [need_mid, io_mid]
          by_cases hd0 : d4 (xs i) = 0
          · by_cases hmb : xs i ∈ B3
            · have := hc_pos_01 hd0 hmb; simp only [if_pos hd0, if_pos hmb]; split_ifs at hdM ⊢ <;> omega
            · have := hc_pos_00 hd0 hmb; simp only [if_pos hd0, if_neg hmb]; split_ifs at hdM ⊢ <;> omega
          · have hd1 : d4 (xs i) = 1 := by omega
            by_cases hmb : xs i ∈ B3
            · have := hc_pos_11 hd1 hmb; simp only [if_neg hd0, if_pos hmb]; split_ifs at hdM ⊢ <;> omega
            · have := hc_pos_10 hd1 hmb; simp only [if_neg hd0, if_neg hmb]; split_ifs at hdM ⊢ <;> omega)
    refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
      (fun v hv => (hxs_ran v).mp (by rw [hAB_union]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
      N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
      (n4_8_k8_no_over L hsize hlin hcov hb4 hn4 (fun w => by have := hd3_le1 w; omega) c3 hc3 N0)
    · have hc := hN0_cov ⟨0, hm_pos⟩
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
      change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 at h12
      have h3z := hd3_eq (xs ⟨0, hm_pos⟩)
      have hp : d4 (xs ⟨0, hm_pos⟩) ≤ 1 := (mem_filter.mp (hxs_P ⟨0, hm_pos⟩)).2
      dsimp only [need_mid] at hc; simp only [true_and] at hc; split_ifs at hc h3z <;> omega
    · intro i hi
      have hc := hN0_cov i
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
      change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
      have h3z := hd3_eq (xs i)
      have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
      have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      have hnot_d0 : d4 (xs i) ≠ 0 := by
        intro hd0
        have hW0ne : W0.Nonempty := ⟨xs i, mem_filter.mpr ⟨mem_univ _, hd0⟩⟩
        have hAeq : Aset = W0 := if_pos hW0ne
        have hiA : i.1 < Aset.card := (hxs_A i).mp (by rw [hAeq]; exact mem_filter.mpr ⟨mem_univ _, hd0⟩)
        have hAcard : Aset.card = W0.card := congrArg card hAeq; omega
      dsimp only [need_mid] at hc; split_ifs at hc h3z <;> omega


/- ## `n_3 = 1` Case A (`b3` hits all 8 four-blocks, `k = 9`) -/

set_option maxHeartbeats 1200000 in
lemma close_n4_eq_8_n3_1_caseA (L : Finset Block13)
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
    (hn4 : (L.filter fun b => b.card = 4).card = 8)
    (b3 : Block13) (hb3_mem : b3 ∈ L.filter fun b => b.card = 3)
    (hL3_sp : (L.filter fun b => 3 ≤ b.card) = (L.filter fun b => b.card = 4) ∪ {b3})
    (hd3_eq : ∀ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = if v ∈ b3 then 1 else 0)
    (hhits : ∀ a ∈ L.filter fun b => b.card = 4, (a ∩ b3).Nonempty) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  have ⟨hb3_ge2, _⟩ := b3_hits_all_8_bounds L hsize hlin hcov hb4 hn4 b3 hb3_mem hhits
  have hb3_card : b3.card = 3 := (mem_filter.mp hb3_mem).2
  let eL4 : ↑L4 ≃ Fin 8 := L4.equivFinOfCardEq hn4
  let c3 : ↑L3 → Fin 9 := fun A =>
    if h : A.1 ∈ L4 then ⟨(eL4 ⟨A.1, h⟩).1, by have := (eL4 ⟨A.1, h⟩).2; omega⟩
    else ⟨8, by omega⟩
  have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hne _ heq
    by_cases hA : A.1 ∈ L4 <;> by_cases hB : B.1 ∈ L4
    · simp only [c3, dif_pos hA, dif_pos hB] at heq
      have h1 : eL4 ⟨A.1, hA⟩ = eL4 ⟨B.1, hB⟩ := Fin.ext (congrArg (fun z : Fin 9 => z.1) heq)
      exact hne (Subtype.ext (congrArg (fun z : ↑L4 => z.1) (eL4.injective h1)))
    · simp only [c3, dif_pos hA, dif_neg hB] at heq
      have := (eL4 ⟨A.1, hA⟩).2; have h1 := congrArg (fun z : Fin 9 => z.1) heq; dsimp only at h1; omega
    · simp only [c3, dif_neg hA, dif_pos hB] at heq
      have := (eL4 ⟨B.1, hB⟩).2; have h1 := congrArg (fun z : Fin 9 => z.1) heq; dsimp only at h1; omega
    · have hA3 : A.1 = b3 := by
        have hmem : A.1 ∈ L4 ∪ {b3} := hL3_sp ▸ A.2
        rcases mem_union.mp hmem with h4 | h3
        · exact absurd h4 hA
        · exact mem_singleton.mp h3
      have hB3 : B.1 = b3 := by
        have hmem : B.1 ∈ L4 ∪ {b3} := hL3_sp ▸ B.2
        rcases mem_union.mp hmem with h4 | h3
        · exact absurd h4 hB
        · exact mem_singleton.mp h3
      exact hne (Subtype.ext (hA3.trans hB3.symm))
  have h1blk4 : ∀ j : Fin 8, ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eL4.symm j).1 := fun j b hb => by
    by_cases h4 : b.1 ∈ L4
    · simp only [c3, dif_pos h4] at hb
      have h1 : eL4 ⟨b.1, h4⟩ = j := Fin.ext (congrArg (fun z : Fin 9 => z.1) hb)
      have h2 : (⟨b.1, h4⟩ : ↑L4) = eL4.symm j := by rw [← h1, Equiv.symm_apply_apply]
      exact congrArg Subtype.val h2
    · simp only [c3, dif_neg h4] at hb; have := j.2; have := congrArg (fun z : Fin 9 => z.1) hb; dsimp only at this; omega
  have h1blk8 : ∀ b : ↑L3, c3 b = ⟨8, by omega⟩ → b.1 = b3 := fun b hb => by
    by_cases h4 : b.1 ∈ L4
    · simp only [c3, dif_pos h4] at hb; have := (eL4 ⟨b.1, h4⟩).2; have := congrArg (fun z : Fin 9 => z.1) hb; dsimp only at this; omega
    · have hmem : b.1 ∈ L4 ∪ {b3} := hL3_sp ▸ b.2
      rcases mem_union.mp hmem with h4' | h3
      · exact absurd h4' h4
      · exact mem_singleton.mp h3
  have hno_over_fn := fun N0 => n4_8_k9_no_over L hsize hlin hcov hb4 hn4 c3 hc3 b3 (by omega)
    (fun w _ hnb3 => by rw [hd3_eq w, if_neg hnb3]) N0
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hP_eq : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hP_disj_b3 : ∀ v ∈ P, v ∉ b3 := fun v hv hvb => by
    have hle1 : d4 v ≤ 1 := (mem_filter.mp hv).2
    have hge2 : 2 ≤ d4 v := hb3_ge2 v hvb
    omega
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq0, hmag_le0⟩ := hmag
  rw [hn4] at hmag_eq0 hmag_le0
  have hmag_eq : 6 * W0.card + 2 * W1.card + 2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card + 16 * 8 =
      78 + ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by convert hmag_eq0
  have hmag_le : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 8 * (8 - 1) := by convert hmag_le0
  have hmag_b : 3 * W0.card + W1.card ≤ 3 := by omega
  by_cases hPe : P.card = 0
  · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe) (hno_over_fn (fun _ => ∅))
  · by_cases hP1 : P.card = 1
    · -- `|P| = 1` (`W0 = 1` or `W1 = 1`): `f = 0, d = 8` (L4), `l = 1` (b3)
      obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hP1
      have hv0_mem : v0 ∈ P := hv0_eq ▸ mem_singleton_self v0
      have hv0_d4 : d4 v0 ≤ 1 := (mem_filter.mp hv0_mem).2
      have hv0_nb3 : v0 ∉ b3 := hP_disj_b3 v0 hv0_mem
      have hv0_d3 : (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card = 0 := by rw [hd3_eq v0, if_neg hv0_nb3]
      have h12_v0 := deg_eq_12_gen L hsize hlin hcov hb4 v0
      change _ + 3 * d4 v0 + 2 * (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card = 12 at h12_v0
      rw [hv0_d3] at h12_v0
      let xs : Fin 1 → Fin 13 := fun _ => v0
      let A_last : Fin 1 → Finset (Fin 1) := fun _ => Finset.univ
      let need_mid : Fin 1 → ℕ := fun _ => if d4 v0 = 0 then 7 else 4
      let forbid_mid : Fin 1 → Finset (Fin 8) := fun _ => Finset.univ.filter fun j : Fin 8 => v0 ∈ (eL4.symm j).1
      let io_mid : Fin 1 → ℕ := fun _ => if d4 v0 = 0 then 8 else 5
      have hfc : (forbid_mid ⟨0, by omega⟩).card = d4 v0 := by
        refine Finset.card_bij (fun j _ => (eL4.symm j).1) (fun j hj => ?_)
          (fun a _ b _ h => eL4.symm.injective (Subtype.ext h)) (fun b hb => ?_)
        · exact mem_filter.mpr ⟨(mem_filter.mp (eL4.symm j).2).1, (mem_filter.mp (eL4.symm j).2).2, (mem_filter.mp hj).2⟩
        · obtain ⟨hbL, hb4c, hvb⟩ := mem_filter.mp hb
          exact ⟨eL4 ⟨b, mem_filter.mpr ⟨hbL, hb4c⟩⟩, mem_filter.mpr ⟨mem_univ _, by simpa [Equiv.symm_apply_apply] using hvb⟩, by simp [Equiv.symm_apply_apply]⟩
      obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
        precover_from_parts L (f := 0) (d := 8) (l := 1) (by omega) (by omega)
          c3 (Equiv.refl (Fin 9)) xs (fun a b _ => Subsingleton.elim a b)
          (fun t => Fin.elim0 t) A_last need_mid forbid_mid
          (fun i => by rw [Subsingleton.elim i ⟨0, by omega⟩, hfc]; dsimp only [need_mid]; split_ifs <;> omega)
          (fun t => Fin.elim0 t)
          (fun j i hnf b hb => by
            have hemb : (Equiv.refl (Fin 9)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
            rw [hemb] at hb; rw [h1blk4 j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
          (fun t i _ b hb => by
            have hemb : (Equiv.refl (Fin 9)) ⟨0 + 8 + t.1, by have := t.2; omega⟩ = ⟨8, by omega⟩ := Fin.ext (by simp)
            rw [hemb] at hb; rw [h1blk8 b hb]; exact hv0_nb3)
          (fun t => Fin.elim0 t)
          (fun t i _ => by
            have hemb : (Equiv.refl (Fin 9)) ⟨0 + 8 + t.1, by have := t.2; omega⟩ = ⟨8, by omega⟩ := Fin.ext (by simp)
            rw [hemb]
            have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨8, by omega⟩ b3 h1blk8 hv0_nb3
            have hA1 : (A_last t).card = 1 := by simp [A_last]
            have hl1 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u).card = 1 := by rw [Subsingleton.elim i 0]; simp [A_last]
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add]
            rw [hA1, hl1]; dsimp only [xs, need_mid]; refine le_trans ?_ hav; split_ifs <;> omega)
          io_mid
          (fun j i hnf => by
            have hemb : (Equiv.refl (Fin 9)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
            rw [hemb]
            have hnot : v0 ∉ (eL4.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
            have hjb4 : (eL4.symm j).1.card = 4 := (mem_filter.mp (eL4.symm j).2).2
            have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨j.1, by have := j.2; omega⟩ (eL4.symm j).1 (h1blk4 j) hnot
            dsimp only [xs, io_mid]; refine le_trans ?_ hav; split_ifs <;> omega)
          (fun _ => ∅) (fun _ u => Fin.elim0 u)
          (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add]
            have hl1 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u).card = 1 := by rw [Subsingleton.elim i 0]; simp [A_last]
            rw [hl1]
            have hsn : ∑ j : Fin 1, need_mid j = need_mid ⟨0, by omega⟩ := by simp
            have hsf : ∑ j : Fin 1, (forbid_mid j).card = d4 v0 := by simp; exact hfc
            rw [hsn] at hdM; rw [hsf] at hDF
            dsimp only [need_mid, io_mid] at hdM ⊢; split_ifs at hdM ⊢ <;> omega)
      refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
        (fun v hv => ⟨⟨0, by omega⟩, by have : v ∈ P := mem_filter.mpr ⟨mem_univ v, hv⟩; rw [hv0_eq, mem_singleton] at this; exact this.symm⟩)
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ (fun i hi => absurd (Subsingleton.elim i ⟨0, by omega⟩) hi) (hno_over_fn N0)
      have hc := hN0_cov ⟨0, by omega⟩
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add] at hc
      have hl1 : (Finset.univ.filter fun u : Fin 1 => (⟨0, by omega⟩ : Fin 1) ∈ A_last u).card = 1 := by simp [A_last]
      rw [hl1] at hc; dsimp only [xs, need_mid] at hc ⊢; split_ifs at hc <;> omega
    · -- `2 ≤ P.card` => `W0 = 0`, `W1.card ∈ {2, 3}`, `c2 ≥ 54`!
      have hW0_0 : W0.card = 0 := by rw [hP_eq, card_union_of_disjoint hdisjW] at hPe hP1; omega
      have hW1_eq_P : W1 = P := by
        rw [hP_eq, card_eq_zero.mp hW0_0, empty_union]
      have hP_card_23 : P.card = 2 ∨ P.card = 3 := by rw [← hW1_eq_P] at hPe hP1 ⊢; omega
      rcases hP_card_23 with hP2 | hP3
      · -- `W1 = 2`: `c2 ≥ 54`. Peel `bB` (disj from `b1` if any, else any `≠ b1`) FIRST for `{1}`, `d = 7`, `b3` LAST for `{0}`!
        have hc2_54 : 54 ≤ ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by
          rw [← hW1_eq_P] at hP2; omega
        obtain ⟨v0, v1, hv01, hP_pair⟩ := Finset.card_eq_two.mp hP2
        have hv0_W1 : v0 ∈ W1 := by rw [hW1_eq_P, hP_pair]; exact mem_insert_self v0 {v1}
        have hv1_W1 : v1 ∈ W1 := by rw [hW1_eq_P, hP_pair]; exact mem_insert_of_mem (mem_singleton_self v1)
        have hv0_d4 : d4 v0 = 1 := (mem_filter.mp hv0_W1).2
        have hv1_d4 : d4 v1 = 1 := (mem_filter.mp hv1_W1).2
        have hv0_nb3 : v0 ∉ b3 := hP_disj_b3 v0 (by rw [← hW1_eq_P]; exact hv0_W1)
        have hv1_nb3 : v1 ∉ b3 := hP_disj_b3 v1 (by rw [← hW1_eq_P]; exact hv1_W1)
        obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by change 0 < d4 v1; omega : 0 < (L.filter fun b => b.card = 4 ∧ v1 ∈ b).card)
        obtain ⟨hb1L, hb1_4, hv1_b1⟩ := mem_filter.mp hb1
        have hb1_L4 : b1 ∈ L4 := mem_filter.mpr ⟨hb1L, hb1_4⟩
        obtain ⟨bB, hbB_er, hbB_inter⟩ := exists_disj_or_other_L4 L hn4 hc2_54 b1 hb1_L4
        have hbB_L4 : bB ∈ L4 := (mem_erase.mp hbB_er).2
        have hbB_ne_b1 : bB ≠ b1 := (mem_erase.mp hbB_er).1
        have hv1_nbB : v1 ∉ bB := by
          intro hm
          have h2 : 2 ≤ (L.filter fun b => b.card = 4 ∧ v1 ∈ b).card := by
            have hsub : ({b1, bB} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ v1 ∈ b := by
              intro a ha; rcases mem_insert.mp ha with rfl | ha
              · exact hb1
              · rw [mem_singleton.mp ha]; exact mem_filter.mpr ⟨(mem_filter.mp hbB_L4).1, (mem_filter.mp hbB_L4).2, hm⟩
            exact (by rw [card_pair hbB_ne_b1.symm] : 2 ≤ ({b1, bB} : Finset Block13).card).trans (card_le_card hsub)
          change 2 ≤ d4 v1 at h2; omega
        let idxB : Fin 8 := eL4 ⟨bB, hbB_L4⟩
        -- Build `ord0 : Fin 9 ≃ Fin 9` putting `idxB` at `0` and fixing `8`!
        let p8 : Fin 8 ≃ Fin 8 := Equiv.swap ⟨0, by omega⟩ idxB
        let ord0 : Fin 9 ≃ Fin 9 :=
          { toFun := fun t => if h : t.1 < 8 then ⟨(p8 ⟨t.1, h⟩).1, by have := (p8 ⟨t.1, h⟩).2; omega⟩ else ⟨8, by omega⟩
            invFun := fun t => if h : t.1 < 8 then ⟨(p8.symm ⟨t.1, h⟩).1, by have := (p8.symm ⟨t.1, h⟩).2; omega⟩ else ⟨8, by omega⟩
            left_inv := fun t => by
              by_cases h : t.1 < 8
              · simp only [dif_pos h, (p8 ⟨t.1, h⟩).2, dif_pos]
                apply Fin.ext; dsimp only; simp [Equiv.symm_apply_apply]
              · have ht8 : t.1 = 8 := by have := t.2; omega
                simp only [dif_neg h, lt_irrefl, dif_neg, not_false_eq_true]; exact Fin.ext ht8.symm
            right_inv := fun t => by
              by_cases h : t.1 < 8
              · simp only [dif_pos h, (p8.symm ⟨t.1, h⟩).2, dif_pos]
                apply Fin.ext; dsimp only; simp [Equiv.apply_symm_apply]
              · have ht8 : t.1 = 8 := by have := t.2; omega
                simp only [dif_neg h, lt_irrefl, dif_neg, not_false_eq_true]; exact Fin.ext ht8.symm }
        have hord0_0 : ord0 ⟨0, by omega⟩ = ⟨idxB.1, by have := idxB.2; omega⟩ := by
          simp only [ord0, Equiv.coe_fn_mk, show (0 : ℕ) < 8 by omega, dif_pos, p8, Equiv.swap_apply_left]
        have hord0_mid : ∀ j : Fin 7, ord0 ⟨1 + j.1, by have := j.2; omega⟩ =
            ⟨(p8 ⟨1 + j.1, by have := j.2; omega⟩).1, by have := (p8 ⟨1 + j.1, by have := j.2; omega⟩).2; omega⟩ := fun j => by
          simp only [ord0, Equiv.coe_fn_mk, show 1 + j.1 < 8 by have := j.2; omega, dif_pos]
        have hord0_8 : ord0 ⟨8, by omega⟩ = ⟨8, by omega⟩ := by simp [ord0]
        let xs : Fin 2 → Fin 13 := fun i => if i.1 = 0 then v0 else v1
        have hxs_inj : Function.Injective xs := fun a b h => by
          fin_cases a <;> fin_cases b <;> simp [xs, hv01, hv01.symm] at h ⊢
        let A_first : Fin 1 → Finset (Fin 2) := fun _ => {⟨1, by omega⟩}
        let A_last : Fin 1 → Finset (Fin 2) := fun _ => {⟨0, by omega⟩}
        let need_mid : Fin 2 → ℕ := fun i => if i.1 = 0 then 4 else 5
        let forbid_mid : Fin 2 → Finset (Fin 7) := fun i =>
          Finset.univ.filter fun j : Fin 7 => xs i ∈ (eL4.symm (p8 ⟨1 + j.1, by have := j.2; omega⟩)).1
        let io_mid : Fin 2 → ℕ := fun i => if i.1 = 0 then 5 else 6
        let f_avoid : Fin 2 → Finset (Fin 1) := fun _ => Finset.univ
        have hfc : ∀ i : Fin 2, (forbid_mid i).card ≤ 1 := fun i => by
          have hd4i : d4 (xs i) = 1 := by fin_cases i <;> simp [xs, hv0_d4, hv1_d4]
          rw [← hd4i]
          refine Finset.card_le_card_of_injOn (fun j : Fin 7 => (eL4.symm (p8 ⟨1 + j.1, by have := j.2; omega⟩)).1)
            (fun j hj => by
              have hmem := (eL4.symm (p8 ⟨1 + j.1, by have := j.2; omega⟩)).2
              exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hmem).1, (mem_filter.mp hmem).2, (mem_filter.mp (mem_coe.mp hj)).2⟩))
            (fun a _ b _ h => by
              have h1 := p8.injective (eL4.symm.injective (Subtype.ext h))
              have h2 := congrArg (fun z : Fin 8 => z.1) h1; dsimp only at h2; exact Fin.ext (by omega))
        have hmid_ne_bB : ∀ j : Fin 7, (eL4.symm (p8 ⟨1 + j.1, by have := j.2; omega⟩)).1 ≠ bB := fun j heq => by
          have h1 : p8 ⟨1 + j.1, by have := j.2; omega⟩ = idxB := by
            have : (eL4.symm (p8 ⟨1 + j.1, by have := j.2; omega⟩)) = ⟨bB, hbB_L4⟩ := Subtype.ext heq
            dsimp only [idxB]; rw [← this, Equiv.apply_symm_apply]
          have h2 : p8 ⟨0, by omega⟩ = idxB := Equiv.swap_apply_left _ _
          have h3 := p8.injective (h1.trans h2.symm)
          have := congrArg (fun z : Fin 8 => z.1) h3; dsimp only at this; omega
        have h12_v0 := deg_eq_12_gen L hsize hlin hcov hb4 v0
        rw [show (L.filter fun b => b.card = 4 ∧ v0 ∈ b).card = 1 from hv0_d4,
            show (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card = 0 from by rw [hd3_eq v0, if_neg hv0_nb3]] at h12_v0
        have h12_v1 := deg_eq_12_gen L hsize hlin hcov hb4 v1
        rw [show (L.filter fun b => b.card = 4 ∧ v1 ∈ b).card = 1 from hv1_d4,
            show (L.filter fun b => b.card = 3 ∧ v1 ∈ b).card = 0 from by rw [hd3_eq v1, if_neg hv1_nb3]] at h12_v1
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
          precover_from_parts L (f := 1) (d := 7) (l := 1) (by omega) (by omega)
            c3 ord0 xs hxs_inj A_first A_last need_mid forbid_mid
            (fun i => by have := hfc i; dsimp only [need_mid]; split_ifs <;> omega)
            (fun t i hi b hb => by
              have ht0 : t = ⟨0, by omega⟩ := Subsingleton.elim t _
              have hi1 : i = ⟨1, by omega⟩ := mem_singleton.mp hi
              rw [ht0] at hb; rw [hi1]
              simp only [xs, Nat.one_ne_zero, ↓reduceIte]
              have hemb : ord0 ⟨0, by omega⟩ = ⟨idxB.1, by have := idxB.2; omega⟩ := hord0_0
              change c3 b = ord0 ⟨0, by omega⟩ at hb; rw [hemb] at hb
              have hbe := h1blk4 idxB b hb
              have hbi : (eL4.symm idxB).1 = bB := congrArg Subtype.val (eL4.symm_apply_apply ⟨bB, hbB_L4⟩)
              rw [hbe, hbi]; exact hv1_nbB)
            (fun j i hnf b hb => by
              change c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ at hb
              rw [hord0_mid j] at hb
              rw [h1blk4 (p8 ⟨1 + j.1, by have := j.2; omega⟩) b hb]
              exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
            (fun t i hi b hb => by
              have ht0 : t = ⟨0, by omega⟩ := Subsingleton.elim t _
              have hi0 : i = ⟨0, by omega⟩ := mem_singleton.mp hi
              rw [ht0] at hb; rw [hi0]
              simp only [xs, ↓reduceIte]
              change c3 b = ord0 ⟨8, by omega⟩ at hb; rw [hord0_8] at hb
              rw [h1blk8 b hb]; exact hv0_nb3)
            (fun t i hi => by
              have ht0 : t = ⟨0, by omega⟩ := Subsingleton.elim t _
              have hi1 : i = ⟨1, by omega⟩ := mem_singleton.mp hi
              rw [ht0, hi1]
              change (A_first ⟨0, by omega⟩).card + 0 ≤ ((L.filter fun e => e.card = 2 ∧ v1 ∈ e).filter fun e =>
                ∀ b, c3 b = ord0 ⟨0, by omega⟩ → Disjoint e b.1).card
              rw [hord0_0]
              have hbi : (eL4.symm idxB).1 = bB := congrArg Subtype.val (eL4.symm_apply_apply ⟨bB, hbB_L4⟩)
              have hbB4 : bB.card = 4 := (mem_filter.mp hbB_L4).2
              have hav := avail_L2_ge_1blk L hlin c3 v1 ⟨idxB.1, by have := idxB.2; omega⟩ bB (fun b hb => (h1blk4 idxB b hb).trans hbi) hv1_nbB
              have hA1 : (A_first ⟨0, by omega⟩).card = 1 := by simp [A_first]
              rw [hA1]; exact le_trans (by omega) hav)
            (fun t i hi => by
              have ht0 : t = ⟨0, by omega⟩ := Subsingleton.elim t _
              have hi0 : i = ⟨0, by omega⟩ := mem_singleton.mp hi
              rw [ht0, hi0]
              change (A_last ⟨0, by omega⟩).card + _ ≤ ((L.filter fun e => e.card = 2 ∧ v0 ∈ e).filter fun e =>
                ∀ b, c3 b = ord0 ⟨8, by omega⟩ → Disjoint e b.1).card
              rw [hord0_8]
              have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨8, by omega⟩ b3 h1blk8 hv0_nb3
              have hA1 : (A_last ⟨0, by omega⟩).card = 1 := by simp [A_last]
              have hf0 : (Finset.univ.filter fun u : Fin 1 => (⟨0, by omega⟩ : Fin 2) ∈ A_first u).card = 0 := by simp [A_first]
              have hl0 : (Finset.univ.filter fun u : Fin 1 => (⟨0, by omega⟩ : Fin 2) ∈ A_last u).card = 1 := by simp [A_last]
              rw [hA1, hf0, hl0]; simp only [need_mid, ↓reduceIte]; exact le_trans (by omega) hav)
            io_mid
            (fun j i hnf => by
              change io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
                ∀ b, c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card
              rw [hord0_mid j]
              set p := p8 ⟨1 + j.1, by have := j.2; omega⟩
              have hnot : xs i ∉ (eL4.symm p).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
              have hjb4 : (eL4.symm p).1.card = 4 := (mem_filter.mp (eL4.symm p).2).2
              fin_cases i
              · simp only [xs, io_mid, ↓reduceIte]
                have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨p.1, by have := p.2; omega⟩ (eL4.symm p).1 (h1blk4 p) hnot
                exact le_trans (by omega) hav
              · simp only [xs, io_mid, Nat.one_ne_zero, ↓reduceIte]
                have hne_b1 : (eL4.symm p).1 ≠ b1 := fun heq => hnot (heq ▸ hv1_b1)
                have hne_bB : (eL4.symm p).1 ≠ bB := hmid_ne_bB j
                have hint := hbB_inter (eL4.symm p).1 (mem_erase.mpr ⟨hne_b1, (eL4.symm p).2⟩) hne_bB
                have hav := avail_L2_ge_1blk_inter L hlin c3 v1 ⟨p.1, by have := p.2; omega⟩ (eL4.symm p).1 b1 (h1blk4 p) hnot hb1L (by omega) hv1_b1 hint
                exact le_trans (by omega) hav)
            f_avoid (fun _ u _ => mem_univ u)
            (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
              have hsn : ∑ j : Fin 2, need_mid j = 9 := by rw [Fin.sum_univ_two]; simp [need_mid]
              have hsf : ∑ j : Fin 2, (forbid_mid j).card ≤ 2 := by
                rw [Fin.sum_univ_two]; have := hfc 0; have := hfc 1; omega
              have hfa : (f_avoid i).card = 1 := by simp [f_avoid]
              have hD_s1 : s = 1 → D ≤ M := fun h => by rw [h, one_mul] at hDsM; exact hDsM
              rw [hsn] at hdM; rw [hfa]
              fin_cases i
              · dsimp only
                have hf0 : (Finset.univ.filter fun u : Fin 1 => (⟨0, by omega⟩ : Fin 2) ∈ A_first u).card = 0 := by simp [A_first]
                have hl0 : (Finset.univ.filter fun u : Fin 1 => (⟨0, by omega⟩ : Fin 2) ∈ A_last u).card = 1 := by simp [A_last]
                rw [hf0, hl0]; simp only [need_mid, io_mid, ↓reduceIte]; omega
              · dsimp only
                have hf1 : (Finset.univ.filter fun u : Fin 1 => (⟨1, by omega⟩ : Fin 2) ∈ A_first u).card = 1 := by simp [A_first]
                have hl1 : (Finset.univ.filter fun u : Fin 1 => (⟨1, by omega⟩ : Fin 2) ∈ A_last u).card = 0 := by simp [A_last]
                rw [hf1, hl1]; simp only [need_mid, io_mid, Nat.one_ne_zero, ↓reduceIte]; omega)
        refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
          (fun v hv => by
            have hm : v ∈ P := mem_filter.mpr ⟨mem_univ v, hv⟩
            rw [hP_pair, mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩)
          N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_ (hno_over_fn N0)
        · have hc := hN0_cov 0
          have hf0 : (Finset.univ.filter fun u : Fin 1 => (0 : Fin 2) ∈ A_first u).card = 0 := by simp [A_first]
          have hl0 : (Finset.univ.filter fun u : Fin 1 => (0 : Fin 2) ∈ A_last u).card = 1 := by simp [A_last]
          rw [hf0, hl0] at hc; simp only [xs, need_mid, Fin.val_zero, ↓reduceIte] at hc ⊢
          omega
        · intro i hi
          have hi1 : i = 1 := by fin_cases i; exact absurd rfl hi; rfl
          subst hi1
          have hc := hN0_cov 1
          have hf1 : (Finset.univ.filter fun u : Fin 1 => (1 : Fin 2) ∈ A_first u).card = 1 := by simp [A_first]
          have hl1 : (Finset.univ.filter fun u : Fin 1 => (1 : Fin 2) ∈ A_last u).card = 0 := by simp [A_last]
          rw [hf1, hl1] at hc; simp only [xs, need_mid, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hc ⊢
          omega
      · -- `W1 = 3`: `c2 = 56` => ALL 8 four-blocks pairwise intersect AND `b0, b1, b2` distinct! Explicit 9-step schedule!
        have hW1_3 : W1.card = 3 := by rw [hW1_eq_P]; exact hP3
        have hc2_56 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 56 := by omega
        have hk4_0 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card = 0 := by omega
        have hk4_le3 : ∀ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 3 := fun v => by
          have h12 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
              2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 12 := by convert deg_eq_12_gen L hsize hlin hcov hb4 v
          by_contra hgt3
          have h4 : (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4 := by omega
          have hpos : 0 < (Finset.univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 4).card :=
            Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h4⟩⟩
          omega
        have hall := all_L4_inter_of_c2_eq L (by rw [hn4]; convert hc2_56)
        have hW1_dist : ∀ {x y : Fin 13}, x ≠ y → (L.filter fun b => b.card = 4 ∧ x ∈ b).card = 1 →
            (L.filter fun b => b.card = 4 ∧ y ∈ b).card = 1 → ∀ {b : Block13}, b ∈ L.filter (fun a => a.card = 4) →
            x ∈ b → y ∉ b := by
          intro x y hxy hx1 hy1 b hb hxb
          exact w1_distinct_4blocks_of_c2_56 L hn4 hall (by intro v; convert hk4_le3 v) hxy hx1 hy1 hb hxb
        let eP : Fin 3 ≃ ↑P := (P.equivFinOfCardEq hP3).symm
        let xs : Fin 3 → Fin 13 := fun i => (eP i).1
        have hxs_inj : Function.Injective xs := fun a b h => eP.injective (Subtype.ext h)
        have hxs_d4 : ∀ i : Fin 3, d4 (xs i) = 1 := fun i => by
          have hm : xs i ∈ W1 := by rw [hW1_eq_P]; exact (eP i).2
          exact (mem_filter.mp hm).2
        have hxs_nb3 : ∀ i : Fin 3, xs i ∉ b3 := fun i => hP_disj_b3 (xs i) (eP i).2
        have hblk_ex : ∀ i : Fin 3, ∃ B ∈ L4, xs i ∈ B := fun i => by
          obtain ⟨B, hB⟩ := Finset.card_pos.mp (by change 0 < d4 (xs i); rw [hxs_d4 i]; omega : 0 < (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card)
          exact ⟨B, mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_filter.mp hB).2.1⟩, (mem_filter.mp hB).2.2⟩
        let Bv : Fin 3 → Block13 := fun i => (hblk_ex i).choose
        have hBv_L4 : ∀ i, Bv i ∈ L4 := fun i => (hblk_ex i).choose_spec.1
        have hBv_mem : ∀ i, xs i ∈ Bv i := fun i => (hblk_ex i).choose_spec.2
        have hBv_inj : Function.Injective Bv := fun i j heq => by
          by_contra hij
          exact hW1_dist (fun h => hij (hxs_inj h))
            (hxs_d4 i) (hxs_d4 j) (hBv_L4 i) (hBv_mem i) (heq ▸ hBv_mem j)
        -- Map `0 ↦ 8 (b3)`, `2 ↦ Bv 0`, `3 ↦ Bv 1`, `4 ↦ Bv 2` via `exists_perm_of_inj` + `swap 1 4`!
        let f4 : Fin 4 → Fin 9 := fun r => match r.1 with
          | 0 => ⟨8, by omega⟩
          | 1 => ⟨(eL4 ⟨Bv 0, hBv_L4 0⟩).1, by have := (eL4 ⟨Bv 0, hBv_L4 0⟩).2; omega⟩
          | 2 => ⟨(eL4 ⟨Bv 1, hBv_L4 1⟩).1, by have := (eL4 ⟨Bv 1, hBv_L4 1⟩).2; omega⟩
          | _ => ⟨(eL4 ⟨Bv 2, hBv_L4 2⟩).1, by have := (eL4 ⟨Bv 2, hBv_L4 2⟩).2; omega⟩
        have hf4_inj : Function.Injective f4 := fun a b h => by
          have he : ∀ i j : Fin 3, (eL4 ⟨Bv i, hBv_L4 i⟩).1 = (eL4 ⟨Bv j, hBv_L4 j⟩).1 → i = j := fun i j heq =>
            hBv_inj (congrArg Subtype.val (eL4.injective (Fin.ext heq)))
          have hlt : ∀ i : Fin 3, (eL4 ⟨Bv i, hBv_L4 i⟩).1 < 8 := fun i => (eL4 ⟨Bv i, hBv_L4 i⟩).2
          fin_cases a <;> fin_cases b <;> dsimp only [f4] at h <;>
            try rfl
          all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv)
          all_goals first
            | (have := hlt 0; omega) | (have := hlt 1; omega) | (have := hlt 2; omega)
            | exact absurd (he 0 1 hv) (by decide) | exact absurd (he 0 2 hv) (by decide) | exact absurd (he 1 0 hv) (by decide)
            | exact absurd (he 1 2 hv) (by decide) | exact absurd (he 2 0 hv) (by decide) | exact absurd (he 2 1 hv) (by decide)
        obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 4 ≤ 9) f4 hf4_inj
        -- Put `0 ↦ 8`, `1 ↦ ord1 4`, `2 ↦ Bv 0`, `3 ↦ Bv 1`, `4 ↦ Bv 2` using `cycle (1 2 3 4)`!
        let shift : Fin 9 ≃ Fin 9 :=
          ((Equiv.swap (3 : Fin 9) 4).trans (Equiv.swap 2 4)).trans (Equiv.swap 1 4)
        -- Check: shift 0 = 0, shift 1 = 4, shift 2 = 1, shift 3 = 2, shift 4 = 3!
        let ord : Fin 9 ≃ Fin 9 := shift.trans ord1
        have hord_0 : ord 0 = ⟨8, by omega⟩ := by
          have : shift 0 = 0 := by decide
          simp only [ord, Equiv.trans_apply, this]; exact hord1 0
        have hord_Bv : ∀ i : Fin 3, ord ⟨i.1 + 2, by have := i.2; omega⟩ =
            ⟨(eL4 ⟨Bv i, hBv_L4 i⟩).1, by have := (eL4 ⟨Bv i, hBv_L4 i⟩).2; omega⟩ := fun i => by
          fin_cases i
          · have : shift 2 = 1 := by decide
            change ord1 (shift 2) = _; rw [this]; exact hord1 1
          · have : shift 3 = 2 := by decide
            change ord1 (shift 3) = _; rw [this]; exact hord1 2
          · have : shift 4 = 3 := by decide
            change ord1 (shift 4) = _; rw [this]; exact hord1 3
        let need_i : Fin 3 → ℕ := fun i => if i.1 = 0 then 5 else 6
        let A_idx : Fin 9 → Finset (Fin 3) := fun t => match t.1 with
          | 0 => {0, 1, 2}
          | 1 => {0, 1, 2}
          | 2 => {1, 2}
          | 3 => {0, 2}
          | 4 => {0, 1}
          | 5 => {0, 1}
          | 6 => {2}
          | 7 => {1}
          | _ => {2}
        let forbid : Fin 3 → Finset (Fin 9) := fun i => {⟨i.1 + 2, by have := i.2; omega⟩}
        have hmem_iff : ∀ t : Fin 9, ∀ i : Fin 3,
            (∃ b : ↑L3, c3 b = ord t ∧ xs i ∈ b.1) ↔ t = ⟨i.1 + 2, by have := i.2; omega⟩ := by
          intro t i; constructor
          · rintro ⟨b, hbc, hxib⟩
            have hnb3 : b.1 ≠ b3 := fun h => hxs_nb3 i (h ▸ hxib)
            have hbL4 : b.1 ∈ L4 := by
              have hmem : b.1 ∈ L4 ∪ {b3} := hL3_sp ▸ b.2
              rcases mem_union.mp hmem with h4 | h3
              · exact h4
              · exact absurd (mem_singleton.mp h3) hnb3
            have hb_eq : b.1 = Bv i := by
              by_contra hne
              have h2 : 2 ≤ d4 (xs i) := by
                have hsub : ({b.1, Bv i} : Finset Block13) ⊆ L.filter fun a => a.card = 4 ∧ xs i ∈ a := by
                  intro a ha; rcases mem_insert.mp ha with rfl | ha
                  · exact mem_filter.mpr ⟨(mem_filter.mp hbL4).1, (mem_filter.mp hbL4).2, hxib⟩
                  · rw [mem_singleton.mp ha]; exact mem_filter.mpr ⟨(mem_filter.mp (hBv_L4 i)).1, (mem_filter.mp (hBv_L4 i)).2, hBv_mem i⟩
                exact (by rw [card_pair hne] : 2 ≤ ({b.1, Bv i} : Finset Block13).card).trans (card_le_card hsub)
              rw [hxs_d4 i] at h2; omega
            have hc3b : c3 b = ord ⟨i.1 + 2, by have := i.2; omega⟩ := by
              rw [hord_Bv i]; simp only [c3, dif_pos hbL4]
              congr 1; exact congrArg (fun z : Fin 8 => z.1) (congrArg eL4 (Subtype.ext hb_eq))
            exact ord.injective (hbc.symm.trans hc3b)
          · rintro rfl
            have hBv_L3 : Bv i ∈ L3 := by dsimp only [L3]; rw [hL3_sp]; exact mem_union_left _ (hBv_L4 i)
            refine ⟨⟨Bv i, hBv_L3⟩, ?_, hBv_mem i⟩
            rw [hord_Bv i]; simp only [c3, dif_pos (hBv_L4 i)]
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
          exists_explicit_precover L c3 ord xs hxs_inj need_i A_idx forbid (fun _ _ => 6)
            (fun t i hi b hb hmem => by
              have hteq := (hmem_iff t i).mp ⟨b, hb, hmem⟩
              have hne : t ∉ forbid i := by fin_cases t <;> fin_cases i <;> simp [A_idx, forbid] at hi ⊢ <;> decide
              exact hne (mem_singleton.mpr hteq))
            (fun t i hav hmem => by
              obtain ⟨b, hb, hxb⟩ := (hmem_iff t i).mpr (mem_singleton.mp hmem)
              exact hav b hb hxb)
            (fun i => by fin_cases i <;> simp [A_idx, need_i] <;> decide)
            (fun t i hi => by
              have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
              change _ + 3 * d4 (xs i) + 2 * (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card = 12 at h12
              have h3z : (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card = 0 := by rw [hd3_eq (xs i), if_neg (hxs_nb3 i)]
              rw [h3z] at h12
              have hd4i := hxs_d4 i
              by_cases ht0 : t = 0
              · subst ht0; rw [hord_0]
                have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨8, by omega⟩ b3 h1blk8 (hxs_nb3 i)
                exact le_trans (by omega) hav
              · have hlt8 : (ord t).1 < 8 := by
                  have hne8 : ord t ≠ ⟨8, by omega⟩ := fun h => ht0 (ord.injective (h.trans hord_0.symm))
                  have := (ord t).2; by_contra hge; exact hne8 (Fin.ext (by dsimp only; omega))
                let j8 : Fin 8 := ⟨(ord t).1, hlt8⟩
                have hord_eq : ord t = ⟨j8.1, by have := j8.2; omega⟩ := Fin.ext rfl
                rw [hord_eq]
                have hne_forb : t ∉ forbid i := by fin_cases t <;> fin_cases i <;> simp [A_idx, forbid] at hi ⊢ <;> decide
                have hnot : xs i ∉ (eL4.symm j8).1 := fun hm => by
                  have hL3m : (eL4.symm j8).1 ∈ L3 := by dsimp only [L3]; rw [hL3_sp]; exact mem_union_left _ (eL4.symm j8).2
                  have hcb : c3 ⟨(eL4.symm j8).1, hL3m⟩ = ord t := by
                    rw [hord_eq]; simp only [c3, dif_pos (eL4.symm j8).2]
                    exact Fin.ext (by simp [Equiv.apply_symm_apply])
                  exact hne_forb (mem_singleton.mpr ((hmem_iff t i).mp ⟨⟨(eL4.symm j8).1, hL3m⟩, hcb, hm⟩))
                have hne_Bv : (eL4.symm j8).1 ≠ Bv i := fun h => hnot (h ▸ hBv_mem i)
                have hint := hall _ (eL4.symm j8).2 (Bv i) (hBv_L4 i) hne_Bv
                have hjb4 : (eL4.symm j8).1.card = 4 := (mem_filter.mp (eL4.symm j8).2).2
                have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) ⟨j8.1, by have := j8.2; omega⟩ (eL4.symm j8).1 (Bv i)
                  (h1blk4 j8) hnot (mem_filter.mp (hBv_L4 i)).1 (by have := (mem_filter.mp (hBv_L4 i)).2; omega) (hBv_mem i) hint
                exact le_trans (by omega) hav)
            (fun t i hi => by fin_cases t <;> fin_cases i <;> simp [A_idx, forbid, need_i] at hi ⊢ <;> decide)
        refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
          (fun v hv => ⟨eP.symm ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩, congrArg Subtype.val (eP.apply_symm_apply _)⟩)
          N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_ (hno_over_fn N0)
        · have hc := hN0_cov ⟨0, by omega⟩; simp only [need_i, ↓reduceIte] at hc
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, by omega⟩)
          change _ + 3 * d4 (xs ⟨0, by omega⟩) + 2 * (L.filter fun b => b.card = 3 ∧ xs ⟨0, by omega⟩ ∈ b).card = 12 at h12
          have h3z : (L.filter fun b => b.card = 3 ∧ xs ⟨0, by omega⟩ ∈ b).card = 0 := by rw [hd3_eq (xs ⟨0, by omega⟩), if_neg (hxs_nb3 ⟨0, by omega⟩)]
          rw [h3z] at h12
          have := hxs_d4 ⟨0, by omega⟩; omega
        · intro i hi
          have hc := hN0_cov i
          have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          dsimp only [need_i] at hc; rw [if_neg hi0] at hc
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          change _ + 3 * d4 (xs i) + 2 * (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card = 12 at h12
          have h3z : (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card = 0 := by rw [hd3_eq (xs i), if_neg (hxs_nb3 i)]
          rw [h3z] at h12
          have := hxs_d4 i; omega

/- ## `n_3 = 1` Complete Closure (`|L_3| = 9`) -/

lemma close_n4_eq_8_n3_1 (L : Finset Block13)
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
    (hn4 : (L.filter fun b => b.card = 4).card = 8)
    (hL3_9 : (L.filter fun b => 3 ≤ b.card).card = 9) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let L3_only := L.filter fun b => b.card = 3
  have hL3_sp : L3 = L4 ∪ L3_only := by
    ext b; simp only [L3, L4, L3_only, mem_filter, mem_union]; constructor
    · rintro ⟨hbL, h3⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4⟩; exact Or.inr ⟨hbL, by omega⟩
    · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
  have hdisj34 : Disjoint L4 L3_only := by
    rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hL3o_card : L3_only.card = 1 := by
    have := card_union_of_disjoint hdisj34; rw [← hL3_sp] at this; dsimp only [L3, L4] at this; omega
  obtain ⟨b3, hb3_eq⟩ := Finset.card_eq_one.mp hL3o_card
  have hb3_mem : b3 ∈ L3_only := hb3_eq ▸ mem_singleton_self b3
  have hd3_eq : ∀ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = if v ∈ b3 then 1 else 0 := fun v => by
    have hfilt : (L.filter fun b => b.card = 3 ∧ v ∈ b) = L3_only.filter fun b => v ∈ b := by ext b; simp [L3_only, and_assoc]
    rw [hfilt, hb3_eq]
    by_cases hv : v ∈ b3
    · rw [if_pos hv, filter_singleton, if_pos hv, card_singleton]
    · rw [if_neg hv, filter_singleton, if_neg hv, card_empty]
  by_cases hB : ∃ b4s ∈ L4, Disjoint b4s b3
  · obtain ⟨b4s, hb4s, hdisj_s⟩ := hB
    have hcard7 : (L4.erase b4s).card = 7 := by rw [card_erase_of_mem hb4s]; dsimp only [L4]; omega
    let eR : ↑(L4.erase b4s) ≃ Fin 7 := (L4.erase b4s).equivFinOfCardEq hcard7
    let c3 : ↑L3 → Fin 8 := fun A =>
      if h : A.1 ∈ L4.erase b4s then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩ else ⟨7, by omega⟩
    have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
      intro A B hne hint heq
      by_cases hA : A.1 ∈ L4.erase b4s <;> by_cases hB' : B.1 ∈ L4.erase b4s
      · simp only [c3, dif_pos hA, dif_pos hB'] at heq
        have h1 : eR ⟨A.1, hA⟩ = eR ⟨B.1, hB'⟩ := Fin.ext (congrArg (fun z : Fin 8 => z.1) heq)
        exact hne (Subtype.ext (congrArg (fun z : ↑(L4.erase b4s) => z.1) (eR.injective h1)))
      · simp only [c3, dif_pos hA, dif_neg hB'] at heq
        have := (eR ⟨A.1, hA⟩).2; have := congrArg (fun z : Fin 8 => z.1) heq; dsimp only at this; omega
      · simp only [c3, dif_neg hA, dif_pos hB'] at heq
        have := (eR ⟨B.1, hB'⟩).2; have := congrArg (fun z : Fin 8 => z.1) heq; dsimp only at this; omega
      · have hA2 : A.1 = b4s ∨ A.1 = b3 := by
          have hmem : A.1 ∈ L4 ∪ L3_only := hL3_sp ▸ A.2
          rcases mem_union.mp hmem with h4 | h3
          · left; by_contra hne4; exact hA (mem_erase.mpr ⟨hne4, h4⟩)
          · right; rw [hb3_eq] at h3; exact mem_singleton.mp h3
        have hB2 : B.1 = b4s ∨ B.1 = b3 := by
          have hmem : B.1 ∈ L4 ∪ L3_only := hL3_sp ▸ B.2
          rcases mem_union.mp hmem with h4 | h3
          · left; by_contra hne4; exact hB' (mem_erase.mpr ⟨hne4, h4⟩)
          · right; rw [hb3_eq] at h3; exact mem_singleton.mp h3
        rcases hA2 with hA' | hA' <;> rcases hB2 with hB'' | hB''
        · exact hne (Subtype.ext (hA'.trans hB''.symm))
        · rw [hA', hB''] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_s (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · rw [hA', hB''] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_s.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · exact hne (Subtype.ext (hA'.trans hB''.symm))
    exact close_n4_eq_8_d7_d3_le_1 L hsize hlin hcov hb4 hMcore hn4 b4s hb4s c3 hc3 eR
      (fun j b hb => by
        by_cases hmem : b.1 ∈ L4.erase b4s
        · simp only [c3, dif_pos hmem] at hb
          have h1 : eR ⟨b.1, hmem⟩ = j := Fin.ext (congrArg (fun z : Fin 8 => z.1) hb)
          exact congrArg Subtype.val (show (⟨b.1, hmem⟩ : ↑(L4.erase b4s)) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
        · simp only [c3, dif_neg hmem] at hb; have := j.2; have := congrArg (fun z : Fin 8 => z.1) hb; dsimp only at this; omega)
      (fun v => by rw [hd3_eq v]; split_ifs <;> omega)
  · push Not at hB
    have hhits : ∀ a ∈ L4, (a ∩ b3).Nonempty := fun a ha => by
      obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hB a ha); exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
    exact close_n4_eq_8_n3_1_caseA L hsize hlin hcov hb4 hMcore hn4 b3 hb3_mem (hb3_eq ▸ hL3_sp) hd3_eq hhits

end E19H44H1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1

/-- H1: `n = 13`, `n_4 = 8`, `|L_3| = 10` (`n_3 = 2`), at least one 3-block hits all 8 four-blocks. -/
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
  L3.card = 10 → 33 ≤ L.card → L.card ≤ 36 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 8 →
  (∃ b3 ∈ L.filter fun b => b.card = 3, ∀ a ∈ L.filter fun b => b.card = 4, (a ∩ b3).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, `n_4 = 8`, `|L_3| = 10` (`n_3 = 2`), every 3-block is disjoint from some 4-block. -/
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
  L3.card = 10 → 33 ≤ L.card → L.card ≤ 36 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 8 →
  (∀ b3 ∈ L.filter fun b => b.card = 3, ∃ a ∈ L.filter fun b => b.card = 4, Disjoint a b3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hge9 hle10 hLlo hLhi hW12 hb4 hn4 _hno34
  by_cases hL3_9 : L3.card = 9
  · exact (E19H44H1.close_n4_eq_8_n3_1 L hsize hlin hcov hb4 hMcore hn4 hL3_9).elim
  · by_cases hhit : ∃ b3 ∈ L.filter fun b => b.card = 3, ∀ a ∈ L.filter fun b => b.card = 4, (a ∩ b3).Nonempty
    · exact h1 L hsize hlin hcov hMcore (by change L3.card = 10; omega) hLlo hLhi hW12 hb4 hn4 hhit
    · push Not at hhit
      have hall_disj : ∀ b3 ∈ L.filter fun b => b.card = 3, ∃ a ∈ L.filter fun b => b.card = 4, Disjoint a b3 := by
        intro b3 hb3
        obtain ⟨a, ha, hnot⟩ := hhit b3 hb3
        exact ⟨a, ha, Finset.disjoint_iff_inter_eq_empty.mpr hnot⟩
      exact h2 L hsize hlin hcov hMcore (by change L3.card = 10; omega) hLlo hLhi hW12 hb4 hn4 hall_disj

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1

end
