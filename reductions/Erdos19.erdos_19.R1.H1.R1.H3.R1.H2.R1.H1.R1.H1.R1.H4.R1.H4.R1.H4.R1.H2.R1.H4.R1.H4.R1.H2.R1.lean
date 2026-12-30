import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1` (`n = 13`, `n_4 = 7`, `9 ≤ |L_3| ≤ 12`)

Closes 100% of `n_4 = 7, |L_3| ≤ 12` instances admitting any proper `7`-coloring `c3` with at least `5`
nonempty solo `4`-block colors:
- Exports `E19H44H2.close_n4_eq_7_k7_d5` via `E19H44Core.precover_from_parts` (zero swaps):
  - When `∃ v0` with `d4 v0 = 0 ∧ d3 v0 = 0`: pigeonhole on the remaining `2` colors
    (combined block-size sum `≤ 43 - 20 = 23 < 24`) yields a color of total vertex size `≤ 11`,
    put FIRST (`f = 1`, `A_first = {v0}`, `avail ≥ 12 - 11 = 1`), then `d = 5` solo 4-blocks.
  - Otherwise (`∀ v, d4 v = 0 → 1 ≤ d3 v`): `f = 0, d = 5, l = 0` closes directly
    (`3 * W0 + W1 ≤ 4`, `+1` `io` bonus when `c2 = 42`).
- Splits remaining instances into:
  - `H1`: `n_4 = 7, |L_3| = 9` (`n_3 = 2`), no proper 7-coloring with `≥ 5` solo 4-block colors;
  - `H2`: `n_4 = 7, 10 ≤ |L_3| ≤ 12` (`3 ≤ n_3 ≤ 5`), no proper 7-coloring with `≥ 5` solo 4-block colors.
-/

section

open Finset
open scoped Classical
open E19H44Core

namespace E19H44H2

private abbrev Block13 := Finset (Fin 13)

set_option maxHeartbeats 1800000 in
lemma close_n4_eq_7_k7_d5 (L : Finset Block13)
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
    (hL3_le12 : (L.filter fun b => 3 ≤ b.card).card ≤ 12)
    (hn4 : (L.filter fun b => b.card = 4).card = 7)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h5 : 5 ≤ (Finset.univ.filter fun j : Fin 7 =>
      ∃ b ∈ L.filter (fun a => a.card = 4),
        (∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = j) ∧
        ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = j → A.1 = b).card) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let L3_only := L.filter fun b => b.card = 3
  have hL3_sp : L3 = L4 ∪ L3_only := by
    ext b; simp only [L3, L4, L3_only, mem_filter, mem_union]; constructor
    · rintro ⟨hbL, h3⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4⟩; exact Or.inr ⟨hbL, by omega⟩
    · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
  have hdisj34 : Disjoint L4 L3_only := by
    rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hP_eq : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq0, hmag_le0⟩ := hmag
  rw [hn4] at hmag_eq0 hmag_le0
  have hmag_eq : 6 * W0.card + 2 * W1.card + 2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card + 16 * 7 =
      78 + ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by convert hmag_eq0
  have hmag_le : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 7 * (7 - 1) := by convert hmag_le0
  have hmag_b : 3 * W0.card + W1.card ≤ 4 := by omega
  obtain ⟨J5, hJ5_sub, hJ5_card⟩ := Finset.exists_subset_card_eq h5
  have hJ5_solo : ∀ j ∈ J5, ∃ b ∈ L4, (∃ A : ↑L3, c3 A = j) ∧ ∀ A : ↑L3, c3 A = j → A.1 = b :=
    fun j hj => (mem_filter.mp (hJ5_sub hj)).2
  let J2 := (Finset.univ : Finset (Fin 7)) \ J5
  have hJ2_card : J2.card = 2 := by rw [card_sdiff_of_subset (subset_univ J5), card_univ, Fintype.card_fin, hJ5_card]
  obtain ⟨cA, cB, hcAB, hJ2_eq⟩ := Finset.card_eq_two.mp hJ2_card
  have hcA_nJ5 : cA ∉ J5 := (mem_sdiff.mp (hJ2_eq ▸ mem_insert_self cA {cB})).2
  have hcB_nJ5 : cB ∉ J5 := (mem_sdiff.mp (hJ2_eq ▸ mem_insert_of_mem (mem_singleton_self cB))).2
  let eJ5 : Fin 5 ≃ ↑J5 := (J5.equivFinOfCardEq hJ5_card).symm
  let bSolo : Fin 5 → Block13 := fun j => (hJ5_solo (eJ5 j).1 (eJ5 j).2).choose
  have hbSolo_L4 : ∀ j : Fin 5, bSolo j ∈ L4 := fun j => (hJ5_solo (eJ5 j).1 (eJ5 j).2).choose_spec.1
  have hbSolo_hit : ∀ j : Fin 5, ∃ A : ↑L3, c3 A = (eJ5 j).1 := fun j => (hJ5_solo (eJ5 j).1 (eJ5 j).2).choose_spec.2.1
  have hbSolo_1blk : ∀ j : Fin 5, ∀ A : ↑L3, c3 A = (eJ5 j).1 → A.1 = bSolo j :=
    fun j => (hJ5_solo (eJ5 j).1 (eJ5 j).2).choose_spec.2.2
  have hbSolo_L3 : ∀ j : Fin 5, bSolo j ∈ L3 := fun j => by rw [hL3_sp]; exact mem_union_left _ (hbSolo_L4 j)
  have hbSolo_col : ∀ j : Fin 5, c3 ⟨bSolo j, hbSolo_L3 j⟩ = (eJ5 j).1 := fun j => by
    obtain ⟨A, hAc⟩ := hbSolo_hit j
    have hAeq : A.1 = bSolo j := hbSolo_1blk j A hAc
    have hsub : A = ⟨bSolo j, hbSolo_L3 j⟩ := Subtype.ext hAeq
    rw [← hsub]; exact hAc
  have hbSolo_inj : Function.Injective bSolo := fun j1 j2 heq => by
    have h1 := hbSolo_col j1
    have h2 := hbSolo_col j2
    have hsub : (⟨bSolo j1, hbSolo_L3 j1⟩ : ↑L3) =
        ⟨bSolo j2, hbSolo_L3 j2⟩ := Subtype.ext heq
    rw [hsub] at h1
    exact eJ5.injective (Subtype.ext (h1.symm.trans h2))
  by_cases hPe : P.card = 0
  · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe)
      (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
  · let need_base : Fin 13 → ℕ := fun v =>
      if d4 v = 0 then (if d3 v = 0 then 7 else if d3 v = 1 then 5 else if d3 v = 2 then 3 else if d3 v = 3 then 1 else 0)
      else (if d3 v = 0 then 4 else if d3 v = 1 then 2 else 0)
    let P_act := P.filter fun v => 0 < need_base v
    let W00 := W0.filter fun v => d3 v = 0
    let Aset := if W00.Nonempty then W00 else P_act
    let Bset := P \ Aset
    have hAB_sub : Aset ⊆ P := by
      dsimp only [Aset]; split_ifs
      · exact (filter_subset _ _).trans (by rw [hP_eq]; exact subset_union_left)
      · exact filter_subset _ _
    have hAB_disj : Disjoint Aset Bset := disjoint_sdiff_self_right
    have hAB_un : Aset ∪ Bset = P := union_sdiff_of_subset hAB_sub
    obtain ⟨xs, hxs_inj, hxs_ran, hxs_A, hxs_B⟩ := enum_partition_2 Aset Bset hAB_disj
    have hm_pos : 0 < Aset.card + Bset.card := by rw [← card_union_of_disjoint hAB_disj, hAB_un]; omega
    have hcard_m : Aset.card + Bset.card = W0.card + W1.card := by
      rw [← card_union_of_disjoint hAB_disj, hAB_un, hP_eq, card_union_of_disjoint hdisjW]
    have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hAB_un]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
    let forbid_mid : Fin (Aset.card + Bset.card) → Finset (Fin 5) := fun i =>
      Finset.univ.filter fun j : Fin 5 => xs i ∈ bSolo j
    have hforb_le : ∀ i, (forbid_mid i).card ≤ d4 (xs i) := fun i => by
      refine Finset.card_le_card_of_injOn bSolo (fun j hj => ?_) (fun a _ b _ h => hbSolo_inj h)
      have hm := hbSolo_L4 j
      exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, (mem_filter.mp (mem_coe.mp hj)).2⟩)
    have hforb_sum : ∑ i : Fin (Aset.card + Bset.card), (forbid_mid i).card ≤ W1.card := by
      calc ∑ i, (forbid_mid i).card ≤ ∑ i, d4 (xs i) := sum_le_sum fun i _ => hforb_le i
        _ = ∑ v ∈ P, d4 v := Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i) (fun _ _ _ _ h => hxs_inj h)
            (fun v hv => by rw [← hAB_un] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩) (fun _ _ => rfl)
        _ = W1.card := by
            rw [hP_eq, sum_union hdisjW]
            have h0 : ∑ v ∈ W0, d4 v = 0 := sum_eq_zero fun v hv => (mem_filter.mp hv).2
            have h1 : ∑ v ∈ W1, d4 v = W1.card := by rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_one]
            omega
    let io_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
      let v := xs i
      if d4 v = 0 then (if d3 v = 0 then 8 else if d3 v = 1 then 6 else if d3 v = 2 then 4 else if d3 v = 3 then 2 else 0)
      else if d3 v = 0 then (if 3 * W0.card + W1.card = 4 then 6 else 5)
      else if d3 v = 1 then (if 3 * W0.card + W1.card = 4 then 4 else 3)
      else 0
    have hio_core : ∀ j : Fin 5, ∀ i, j ∉ forbid_mid i →
        io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
          ∀ b, c3 b = (eJ5 j).1 → Disjoint e b.1).card := by
      intro j i hnf
      have hnot : xs i ∉ bSolo j := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
      have hjb4 : (bSolo j).card = 4 := (mem_filter.mp (hbSolo_L4 j)).2
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
      change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
      have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
      dsimp only [io_mid]
      by_cases hd0 : d4 (xs i) = 0
      · simp only [if_pos hd0]
        have hav := avail_L2_ge_1blk L hlin c3 (xs i) (eJ5 j).1 (bSolo j) (hbSolo_1blk j) hnot
        split_ifs <;> (try exact Nat.zero_le _) <;> exact le_trans (by omega) hav
      · have hd1 : d4 (xs i) = 1 := by omega
        simp only [if_neg hd0]
        by_cases h4 : 3 * W0.card + W1.card = 4
        · have hc42 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 7 * (7 - 1) := by omega
          have hall4 := all_L4_inter_of_c2_eq L (by rw [hn4]; convert hc42)
          obtain ⟨B, hB⟩ := Finset.card_pos.mp (by change 0 < d4 (xs i); omega : 0 < (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card)
          obtain ⟨hBL, hB4, hxiB⟩ := mem_filter.mp hB
          have hne : bSolo j ≠ B := fun heq => hnot (heq ▸ hxiB)
          have hint := hall4 (bSolo j) (hbSolo_L4 j) B (mem_filter.mpr ⟨hBL, hB4⟩) hne
          have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) (eJ5 j).1 (bSolo j) B (hbSolo_1blk j) hnot hBL (by omega) hxiB hint
          simp only [if_pos h4]; split_ifs <;> (try exact Nat.zero_le _) <;> exact le_trans (by omega) hav
        · have hav := avail_L2_ge_1blk L hlin c3 (xs i) (eJ5 j).1 (bSolo j) (hbSolo_1blk j) hnot
          simp only [if_neg h4]; split_ifs <;> (try exact Nat.zero_le _) <;> exact le_trans (by omega) hav
    let need_tot : Fin (Aset.card + Bset.card) → ℕ := fun i =>
      need_base (xs i) - (if i.1 = 0 then 1 else 0)
    -- Compute color vertex sums for `cA` and `cB` to pick `cSmall` with sum `≤ 11`!
    have hsum_AB : (∑ A ∈ Finset.univ.filter (fun A : ↑L3 => c3 A = cA), A.1.card) +
        (∑ A ∈ Finset.univ.filter (fun A : ↑L3 => c3 A = cB), A.1.card) ≤ 23 := by
      have htot43 : ∑ A : ↑L3, A.1.card ≤ 43 := by
        have hbij : ∑ A : ↑L3, A.1.card = ∑ b ∈ L3, b.card := Finset.sum_attach L3 (fun b => b.card)
        rw [hbij, hL3_sp, sum_union hdisj34]
        have h4 : ∑ b ∈ L4, b.card = 28 := by
          calc _ = ∑ _b ∈ L4, 4 := sum_congr rfl fun b hb => (mem_filter.mp hb).2
            _ = 4 * L4.card := by rw [sum_const, smul_eq_mul]; ring
            _ = 28 := by rw [show L4.card = 7 from hn4]
        have h3 : ∑ b ∈ L3_only, b.card = 3 * L3_only.card := by
          calc _ = ∑ _b ∈ L3_only, 3 := sum_congr rfl fun b hb => (mem_filter.mp hb).2
            _ = 3 * L3_only.card := by rw [sum_const, smul_eq_mul]; ring
        have hL3o_le5 : L3_only.card ≤ 5 := by
          have := card_union_of_disjoint hdisj34; rw [← hL3_sp] at this; dsimp only [L3, L4] at this; omega
        omega
      let S5 : Finset ↑L3 := Finset.univ.image fun j : Fin 5 => (⟨bSolo j, hbSolo_L3 j⟩ : ↑L3)
      have hS5_sum : ∑ A ∈ S5, A.1.card = 20 := by
        rw [sum_image (fun a _ b _ h => hbSolo_inj (congrArg Subtype.val h))]
        calc _ = ∑ _j : Fin 5, 4 := sum_congr rfl fun j _ => (mem_filter.mp (hbSolo_L4 j)).2
          _ = 20 := by simp
      let FA := Finset.univ.filter fun A : ↑L3 => c3 A = cA
      let FB := Finset.univ.filter fun A : ↑L3 => c3 A = cB
      have hdAB : Disjoint FA FB := by rw [Finset.disjoint_left]; intro A hA hB; exact hcAB ((mem_filter.mp hA).2.symm.trans (mem_filter.mp hB).2)
      have hdA5 : Disjoint FA S5 := by
        rw [Finset.disjoint_left]; intro A hA h5m
        obtain ⟨j, _, rfl⟩ := mem_image.mp h5m
        have h1 := (mem_filter.mp hA).2; rw [hbSolo_col j] at h1; exact hcA_nJ5 (h1 ▸ (eJ5 j).2)
      have hdB5 : Disjoint FB S5 := by
        rw [Finset.disjoint_left]; intro A hB h5m
        obtain ⟨j, _, rfl⟩ := mem_image.mp h5m
        have h1 := (mem_filter.mp hB).2; rw [hbSolo_col j] at h1; exact hcB_nJ5 (h1 ▸ (eJ5 j).2)
      have hle := sum_le_sum_of_subset (f := fun A : ↑L3 => A.1.card) (subset_univ ((FA ∪ FB) ∪ S5))
      rw [sum_union (Finset.disjoint_union_left.mpr ⟨hdA5, hdB5⟩), sum_union hdAB, hS5_sum] at hle
      change (∑ A ∈ FA, A.1.card) + (∑ A ∈ FB, A.1.card) ≤ 23
      omega
    let cSmall : Fin 7 := if (∑ A ∈ Finset.univ.filter (fun A : ↑L3 => c3 A = cA), A.1.card) ≤ 11 then cA else cB
    let cOther : Fin 7 := if (∑ A ∈ Finset.univ.filter (fun A : ↑L3 => c3 A = cA), A.1.card) ≤ 11 then cB else cA
    have hcSmall_le11 : ∑ A ∈ Finset.univ.filter (fun A : ↑L3 => c3 A = cSmall), A.1.card ≤ 11 := by
      dsimp only [cSmall]; split_ifs with h; exact h; omega
    have hcSmall_ne : cSmall ≠ cOther := by dsimp only [cSmall, cOther]; split_ifs; exact hcAB; exact hcAB.symm
    have hcSmall_nJ5 : cSmall ∉ J5 := by dsimp only [cSmall]; split_ifs; exact hcA_nJ5; exact hcB_nJ5
    have hcOther_nJ5 : cOther ∉ J5 := by dsimp only [cOther]; split_ifs; exact hcB_nJ5; exact hcA_nJ5
    by_cases hW00_ne : W00.Nonempty
    · -- Subcase A: `W00 = {v0}` (`d4 v0 = 0, d3 v0 = 0`), `W1 ≤ 1`, `m ≤ 2`: `f = 1` (`cSmall` on `{0}`), `d = 5` (`J5`)!
      have hW0_1 : W0.card = 1 := by
        have hge1 : 1 ≤ W0.card := Finset.card_pos.mpr ⟨hW00_ne.choose, (mem_filter.mp hW00_ne.choose_spec).1⟩
        omega
      have hW00_eq1 : W00.card = 1 := by
        have hle : W00.card ≤ W0.card := card_le_card (filter_subset _ _)
        have hge : 1 ≤ W00.card := Finset.card_pos.mpr hW00_ne
        omega
      have hAeq : Aset = W00 := if_pos hW00_ne
      have h0_W00 : xs ⟨0, hm_pos⟩ ∈ W00 := by
        rw [← hAeq]; exact (hxs_A ⟨0, hm_pos⟩).mpr (by change 0 < Aset.card; rw [hAeq]; omega)
      have h0_d4 : d4 (xs ⟨0, hm_pos⟩) = 0 := (mem_filter.mp (mem_filter.mp h0_W00).1).2
      have h0_d3 : d3 (xs ⟨0, hm_pos⟩) = 0 := (mem_filter.mp h0_W00).2
      have hne0_W1 : ∀ i : Fin (Aset.card + Bset.card), i.1 ≠ 0 → d4 (xs i) = 1 := fun i hi0 => by
        have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
        by_contra hne1
        have hd0 : d4 (xs i) = 0 := by omega
        have heq_W0 : W0 = {xs ⟨0, hm_pos⟩} := by
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hW0_1
          have h0m : xs ⟨0, hm_pos⟩ ∈ W0 := (mem_filter.mp h0_W00).1
          rw [hx, mem_singleton] at h0m; rw [hx, h0m]
        have him : xs i ∈ W0 := mem_filter.mpr ⟨mem_univ _, hd0⟩
        rw [heq_W0, mem_singleton] at him
        exact hi0 (congrArg Fin.val (hxs_inj him))
      -- Build `ord0 : Fin 7 ≃ Fin 7` mapping `0 ↦ cSmall`, `1 + j ↦ eJ5 j`, `6 ↦ cOther`!
      let f7 : Fin 7 → Fin 7 := fun t =>
        if h0 : t.1 = 0 then cSmall
        else if h6 : t.1 < 6 then (eJ5 ⟨t.1 - 1, by omega⟩).1
        else cOther
      have hf7_inj : Function.Injective f7 := fun a b h => by
        by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
        · exact Fin.ext (ha0.trans hb0.symm)
        · simp only [f7, dif_pos ha0, dif_neg hb0] at h
          split_ifs at h with hb6
          · exact absurd (h ▸ (eJ5 ⟨b.1 - 1, by omega⟩).2) hcSmall_nJ5
          · exact absurd h hcSmall_ne
        · simp only [f7, dif_neg ha0, dif_pos hb0] at h
          split_ifs at h with ha6
          · exact absurd (h.symm ▸ (eJ5 ⟨a.1 - 1, by omega⟩).2) hcSmall_nJ5
          · exact absurd h.symm hcSmall_ne
        · simp only [f7, dif_neg ha0, dif_neg hb0] at h
          by_cases ha6 : a.1 < 6 <;> by_cases hb6 : b.1 < 6
          · simp only [dif_pos ha6, dif_pos hb6] at h
            have h1 := eJ5.injective (Subtype.ext h)
            have h2 := congrArg Fin.val h1; dsimp only at h2; exact Fin.ext (by omega)
          · simp only [dif_pos ha6, dif_neg hb6] at h; exact absurd (h ▸ (eJ5 ⟨a.1 - 1, by omega⟩).2) hcOther_nJ5
          · simp only [dif_neg ha6, dif_pos hb6] at h; exact absurd (h.symm ▸ (eJ5 ⟨b.1 - 1, by omega⟩).2) hcOther_nJ5
          · exact Fin.ext (by have := a.2; have := b.2; omega)
      let ord0 : Fin 7 ≃ Fin 7 := Equiv.ofBijective f7 (Finite.injective_iff_bijective.mp hf7_inj)
      have hord_0 : ord0 ⟨0, by omega⟩ = cSmall := by dsimp only [ord0]; rw [Equiv.ofBijective_apply]; dsimp only [f7]; simp
      have hord_mid : ∀ j : Fin 5, ord0 ⟨1 + j.1, by have := j.2; omega⟩ = (eJ5 j).1 := fun j => by
        have hj := j.2
        dsimp only [ord0]; rw [Equiv.ofBijective_apply]; dsimp only [f7]
        rw [dif_neg (by omega), dif_pos (by omega)]
        congr 2; exact Fin.ext (by simp)
      let A_first : Fin 1 → Finset (Fin (Aset.card + Bset.card)) := fun _ => {⟨0, hm_pos⟩}
      let need_mid : Fin (Aset.card + Bset.card) → ℕ := fun i => need_tot i - (if i.1 = 0 then 1 else 0)
      have hnm_add : ∀ i, (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card + need_mid i = need_tot i := fun i => by
        by_cases hi0 : i.1 = 0
        · have hieq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
          have h1 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card = 1 := by rw [hieq]; simp [A_first]
          rw [h1, hieq]; dsimp only [need_mid, need_tot, need_base]; simp [h0_d4, h0_d3]
        · have hne : i ≠ ⟨0, hm_pos⟩ := fun h => hi0 (congrArg Fin.val h)
          have h0 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card = 0 := by
            have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = ∅ := by ext u; simp [A_first, hne]
            rw [this]; simp
          rw [h0]; dsimp only [need_mid]; rw [if_neg hi0]; omega
      have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 5 := fun i => by
        have hf := hforb_le i
        by_cases hi0 : i.1 = 0
        · have hieq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
          rw [hieq] at hf ⊢; rw [h0_d4] at hf
          have h0f : (forbid_mid ⟨0, hm_pos⟩).card = 0 := Nat.eq_zero_of_le_zero hf
          rw [h0f]; simp [need_mid, need_tot, need_base, h0_d4, h0_d3]
        · have hd1 := hne0_W1 i hi0
          dsimp only [need_mid, need_tot, need_base]; simp only [if_neg hi0, show d4 (xs i) ≠ 0 by omega, ↓reduceIte]; split_ifs <;> omega
      obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
        precover_from_parts L (f := 1) (d := 5) (l := 0) (by omega) (by omega)
          c3 ord0 xs hxs_inj A_first (fun t => Fin.elim0 t)
          need_mid forbid_mid hfeas
          (fun t i hi b hb => by
            have hi0 : i = ⟨0, hm_pos⟩ := mem_singleton.mp hi
            rw [hi0]; intro hm
            have hb2 : b.1 ∈ L4 ∪ L3_only := by rw [← hL3_sp]; exact b.2
            rcases mem_union.mp hb2 with h4 | h3
            · have hpos : 0 < d4 (xs ⟨0, hm_pos⟩) := Finset.card_pos.mpr ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp h4).1, (mem_filter.mp h4).2, hm⟩⟩
              omega
            · have hpos : 0 < d3 (xs ⟨0, hm_pos⟩) := Finset.card_pos.mpr ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp h3).1, (mem_filter.mp h3).2, hm⟩⟩
              omega)
          (fun j i hnf b hb => by
            change c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ at hb; rw [hord_mid j] at hb
            rw [hbSolo_1blk j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
          (fun t => Fin.elim0 t)
          (fun t i hi => by
            have ht0 : t = 0 := Subsingleton.elim t 0; rw [ht0]
            have hi0 : i = ⟨0, hm_pos⟩ := mem_singleton.mp hi; rw [hi0]
            change (A_first 0).card + 0 ≤ ((L.filter fun e => e.card = 2 ∧ xs ⟨0, hm_pos⟩ ∈ e).filter fun e =>
              ∀ b, c3 b = ord0 ⟨0, by omega⟩ → Disjoint e b.1).card
            rw [hord_0]
            let U := (Finset.univ.filter fun A : ↑L3 => c3 A = cSmall).biUnion Subtype.val
            have hU_sub : ∀ b : ↑L3, c3 b = cSmall → b.1 ⊆ U := fun b hb =>
              subset_biUnion_of_mem Subtype.val (mem_filter.mpr ⟨mem_univ b, hb⟩)
            have hU_card : U.card ≤ 11 := (card_biUnion_le).trans hcSmall_le11
            have h0_nU : xs ⟨0, hm_pos⟩ ∉ U := by
              intro hm; obtain ⟨b, _, hmb⟩ := mem_biUnion.mp hm
              have hb2 : b.1 ∈ L4 ∪ L3_only := by rw [← hL3_sp]; exact b.2
              rcases mem_union.mp hb2 with h4 | h3
              · have hpos : 0 < d4 (xs ⟨0, hm_pos⟩) := Finset.card_pos.mpr ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp h4).1, (mem_filter.mp h4).2, hmb⟩⟩
                omega
              · have hpos : 0 < d3 (xs ⟨0, hm_pos⟩) := Finset.card_pos.mpr ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp h3).1, (mem_filter.mp h3).2, hmb⟩⟩
                omega
            have hav := avail_L2_ge_sub_sdiff L hlin c3 (xs ⟨0, hm_pos⟩) cSmall U hU_sub h0_nU ∅ (Or.inl rfl)
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
            change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 at h12
            simp only [sdiff_empty] at hav; dsimp only [A_first]; rw [card_singleton]
            exact le_trans (by omega) hav)
          (fun t => Fin.elim0 t)
          io_mid
          (fun j i hnf => by
            change io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
              ∀ b, c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card
            rw [hord_mid j]; exact hio_core j i hnf)
          (fun _ => Finset.univ) (fun _ u _ => mem_univ u)
          (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i hnd_pos => by
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero, card_univ, Fintype.card_fin]
            rw [hnm_add i]
            have hM_le2 : M ≤ 2 := by omega
            by_cases hi0 : i.1 = 0
            · have hieq : i = ⟨0, hm_pos⟩ := Fin.ext hi0
              rw [hieq]; dsimp only [need_tot, need_base, io_mid]; simp [h0_d4, h0_d3]; omega
            · have hd1 := hne0_W1 i hi0
              have hW1_1 : W1.card = 1 := by
                have hpos : 0 < W1.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨mem_univ _, hd1⟩⟩
                omega
              have h4 : 3 * W0.card + W1.card = 4 := by omega
              dsimp only [need_mid, need_tot, need_base, io_mid] at hnd_pos ⊢
              simp only [if_neg hi0, show d4 (xs i) ≠ 0 by omega, if_pos h4, ↓reduceIte] at hnd_pos ⊢
              split_ifs at hnd_pos ⊢ <;> omega)
      refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
        (fun v hv => (hxs_ran v).mp (by rw [hAB_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
        (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
      · have hc := hN0_cov ⟨0, hm_pos⟩
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
        rw [hnm_add ⟨0, hm_pos⟩] at hc
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
        change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 at h12
        dsimp only [need_tot, need_base] at hc; simp [h0_d4, h0_d3] at hc; omega
      · intro i hi
        have hc := hN0_cov i
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
        rw [hnm_add i] at hc
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        have hd1 := hne0_W1 i hi0
        dsimp only [need_tot, need_base] at hc; simp only [if_neg hi0, show d4 (xs i) ≠ 0 by omega, ↓reduceIte, Nat.sub_zero] at hc
        split_ifs at hc <;> omega
    · -- Subcase B: `W00 = ∅` (`∀ v, d4 v = 0 → 1 ≤ d3 v`): `f = 0, d = 5, l = 0`!
      have hno00 : ∀ v : Fin 13, d4 v = 0 → 1 ≤ d3 v := fun v hv => by
        by_contra hlt; exact hW00_ne ⟨v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hv⟩, by omega⟩⟩
      let f7 : Fin 7 → Fin 7 := fun t =>
        if h5 : t.1 < 5 then (eJ5 ⟨t.1, h5⟩).1
        else if t.1 = 5 then cSmall
        else cOther
      have hf7_inj : Function.Injective f7 := fun a b h => by
        by_cases ha5 : a.1 < 5 <;> by_cases hb5 : b.1 < 5
        · simp only [f7, dif_pos ha5, dif_pos hb5] at h
          have h1 := eJ5.injective (Subtype.ext h); have h2 := congrArg Fin.val h1; exact Fin.ext h2
        · simp only [f7, dif_pos ha5, dif_neg hb5] at h
          split_ifs at h; exact absurd (h ▸ (eJ5 ⟨a.1, ha5⟩).2) hcSmall_nJ5; exact absurd (h ▸ (eJ5 ⟨a.1, ha5⟩).2) hcOther_nJ5
        · simp only [f7, dif_neg ha5, dif_pos hb5] at h
          split_ifs at h; exact absurd (h.symm ▸ (eJ5 ⟨b.1, hb5⟩).2) hcSmall_nJ5; exact absurd (h.symm ▸ (eJ5 ⟨b.1, hb5⟩).2) hcOther_nJ5
        · simp only [f7, dif_neg ha5, dif_neg hb5] at h
          by_cases ha6 : a.1 = 5 <;> by_cases hb6 : b.1 = 5
          · exact Fin.ext (ha6.trans hb6.symm)
          · simp only [if_pos ha6, if_neg hb6] at h; exact absurd h hcSmall_ne
          · simp only [if_neg ha6, if_pos hb6] at h; exact absurd h.symm hcSmall_ne
          · exact Fin.ext (by have := a.2; have := b.2; omega)
      let ord0 : Fin 7 ≃ Fin 7 := Equiv.ofBijective f7 (Finite.injective_iff_bijective.mp hf7_inj)
      have hord_mid : ∀ j : Fin 5, ord0 ⟨0 + j.1, by have := j.2; omega⟩ = (eJ5 j).1 := fun j => by
        have hj := j.2
        dsimp only [ord0]; rw [Equiv.ofBijective_apply]; dsimp only [f7]
        rw [dif_pos (by omega)]; congr 2; exact Fin.ext (by simp)
      have hfeas : ∀ i, need_tot i + (forbid_mid i).card ≤ 5 := fun i => by
        have hf := hforb_le i; have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
        by_cases hd0 : d4 (xs i) = 0
        · have h3p := hno00 (xs i) hd0
          dsimp only [need_tot, need_base]; simp only [if_pos hd0, show d3 (xs i) ≠ 0 by omega, ↓reduceIte]; split_ifs <;> omega
        · dsimp only [need_tot, need_base]; simp only [if_neg hd0]; split_ifs <;> omega
      obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
        precover_from_parts L (f := 0) (d := 5) (l := 0) (by omega) (by omega)
          c3 ord0 xs hxs_inj (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
          need_tot forbid_mid hfeas
          (fun t => Fin.elim0 t)
          (fun j i hnf b hb => by
            change c3 b = ord0 ⟨0 + j.1, by have := j.2; omega⟩ at hb; rw [hord_mid j] at hb
            rw [hbSolo_1blk j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
          (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
          io_mid
          (fun j i hnf => by
            change io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
              ∀ b, c3 b = ord0 ⟨0 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card
            rw [hord_mid j]; exact hio_core j i hnf)
          (fun _ => ∅) (fun _ u => Fin.elim0 u)
          (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i hnd_pos => by
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero]
            have hD_le : D ≤ W1.card := hDF.trans hforb_sum
            have hM_le : M ≤ W0.card + W1.card := by omega
            have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            have hsum_ub : ∑ j : Fin (Aset.card + Bset.card), need_tot j + 1 +
                ((if d4 (xs i) = 0 then 5 else 4) - need_base (xs i)) ≤
                5 * W0.card + 4 * W1.card := by
              have hPact_ne : P_act.Nonempty := by
                refine ⟨xs i, mem_filter.mpr ⟨hxs_P i, ?_⟩⟩
                dsimp only [need_tot] at hnd_pos; omega
              have hAeq : Aset = P_act := if_neg hW00_ne
              have h0_act : xs ⟨0, hm_pos⟩ ∈ P_act := by
                rw [← hAeq]; exact (hxs_A ⟨0, hm_pos⟩).mpr (by change 0 < Aset.card; rw [hAeq]; exact Finset.card_pos.mpr hPact_ne)
              have h0_pos : 1 ≤ need_base (xs ⟨0, hm_pos⟩) := (mem_filter.mp h0_act).2
              let i0 : Fin (Aset.card + Bset.card) := ⟨0, hm_pos⟩
              have h0_pos' : 1 ≤ need_base (xs i0) := h0_pos
              have hsp1 := add_sum_erase Finset.univ need_tot (mem_univ i0)
              have hsp2 := add_sum_erase Finset.univ (fun j => need_base (xs j)) (mem_univ i0)
              have hrest : ∑ j ∈ Finset.univ.erase i0, need_tot j = ∑ j ∈ Finset.univ.erase i0, need_base (xs j) :=
                sum_congr rfl fun j hj => by
                  have hne : j.1 ≠ 0 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
                  simp [need_tot, hne]
              have h0eq : need_tot i0 = need_base (xs i0) - 1 := by simp [need_tot, i0]
              have hsum_eq : (∑ j : Fin (Aset.card + Bset.card), need_tot j) + 1 =
                  ∑ j : Fin (Aset.card + Bset.card), need_base (xs j) := by
                rw [← hsp1, ← hsp2, h0eq, hrest]; omega
              have hbase_ub : (∑ j : Fin (Aset.card + Bset.card), need_base (xs j)) +
                  ((if d4 (xs i) = 0 then 5 else 4) - need_base (xs i)) ≤ 5 * W0.card + 4 * W1.card := by
                have hbij : ∑ j : Fin (Aset.card + Bset.card), need_base (xs j) = ∑ v ∈ P, need_base v :=
                  Finset.sum_bij (fun j _ => xs j) (fun j _ => hxs_P j) (fun _ _ _ _ h => hxs_inj h)
                    (fun v hv => by rw [← hAB_un] at hv; obtain ⟨j, hj⟩ := (hxs_ran v).mp hv; exact ⟨j, mem_univ j, hj⟩) (fun _ _ => rfl)
                rw [hbij, hP_eq, sum_union hdisjW]
                have h0_each : ∀ v ∈ W0, need_base v ≤ 5 := fun v hv => by
                  have hd0 : d4 v = 0 := (mem_filter.mp hv).2
                  have h3p := hno00 v hd0
                  dsimp only [need_base]; simp only [if_pos hd0, show d3 v ≠ 0 by omega, ↓reduceIte]; split_ifs <;> omega
                have h1_each : ∀ v ∈ W1, need_base v ≤ 4 := fun v hv => by
                  have hd1 : d4 v = 1 := (mem_filter.mp hv).2
                  dsimp only [need_base]; simp only [show d4 v ≠ 0 by omega, ↓reduceIte]; split_ifs <;> omega
                have h0u : ∑ v ∈ W0, need_base v ≤ 5 * W0.card := by
                  calc _ ≤ ∑ _v ∈ W0, 5 := sum_le_sum h0_each
                    _ = 5 * W0.card := by rw [sum_const, smul_eq_mul]; ring
                have h1u : ∑ v ∈ W1, need_base v ≤ 4 * W1.card := by
                  calc _ ≤ ∑ _v ∈ W1, 4 := sum_le_sum h1_each
                    _ = 4 * W1.card := by rw [sum_const, smul_eq_mul]; ring
                by_cases hdi0 : d4 (xs i) = 0
                · simp only [if_pos hdi0]
                  have hmem : xs i ∈ W0 := mem_filter.mpr ⟨mem_univ _, hdi0⟩
                  have hle5 := h0_each (xs i) hmem
                  have hspW := add_sum_erase W0 need_base hmem
                  have her : ∑ v ∈ W0.erase (xs i), need_base v ≤ 5 * (W0.card - 1) := by
                    calc _ ≤ ∑ _v ∈ W0.erase (xs i), 5 := sum_le_sum fun v hv => h0_each v (mem_erase.mp hv).2
                      _ = 5 * (W0.erase (xs i)).card := by rw [sum_const, smul_eq_mul]; ring
                      _ = 5 * (W0.card - 1) := by rw [card_erase_of_mem hmem]
                  have hpos : 1 ≤ W0.card := Finset.card_pos.mpr ⟨xs i, hmem⟩
                  omega
                · simp only [if_neg hdi0]
                  have hmem : xs i ∈ W1 := mem_filter.mpr ⟨mem_univ _, by omega⟩
                  have hle4 := h1_each (xs i) hmem
                  have hspW := add_sum_erase W1 need_base hmem
                  have her : ∑ v ∈ W1.erase (xs i), need_base v ≤ 4 * (W1.card - 1) := by
                    calc _ ≤ ∑ _v ∈ W1.erase (xs i), 4 := sum_le_sum fun v hv => h1_each v (mem_erase.mp hv).2
                      _ = 4 * (W1.erase (xs i)).card := by rw [sum_const, smul_eq_mul]; ring
                      _ = 4 * (W1.card - 1) := by rw [card_erase_of_mem hmem]
                  have hpos : 1 ≤ W1.card := Finset.card_pos.mpr ⟨xs i, hmem⟩
                  omega
              omega
            by_cases hd0 : d4 (xs i) = 0
            · have hW0_1 : W0.card = 1 := by
                have hpos : 0 < W0.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨mem_univ _, hd0⟩⟩
                omega
              have h3p := hno00 (xs i) hd0
              dsimp only [need_tot, need_base, io_mid] at hnd_pos hsum_ub ⊢
              simp only [if_pos hd0, show d3 (xs i) ≠ 0 by omega, ↓reduceIte] at hnd_pos hsum_ub ⊢
              split_ifs at hnd_pos hsum_ub ⊢ <;> omega
            · have hd1 : d4 (xs i) = 1 := by omega
              have hW1_pos : 1 ≤ W1.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨mem_univ _, hd1⟩⟩
              have hsum_ub' : ∑ j : Fin (Aset.card + Bset.card), need_tot j + 1 +
                  (4 - (if d3 (xs i) = 0 then 4 else if d3 (xs i) = 1 then 2 else 0)) ≤
                  5 * W0.card + 4 * W1.card := by
                simpa only [need_base, if_neg hd0] using hsum_ub
              dsimp only [need_tot, need_base, io_mid] at hnd_pos ⊢
              simp only [if_neg hd0] at hnd_pos ⊢
              split_ifs at hnd_pos hsum_ub' ⊢ <;> omega)
      refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
        (fun v hv => (hxs_ran v).mp (by rw [hAB_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
        (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
      · have hc := hN0_cov ⟨0, hm_pos⟩
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
        change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 at h12
        have hp : d4 (xs ⟨0, hm_pos⟩) ≤ 1 := (mem_filter.mp (hxs_P ⟨0, hm_pos⟩)).2
        dsimp only [need_tot, need_base] at hc; split_ifs at hc <;> omega
      · intro i hi
        have hc := hN0_cov i
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
        have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
        have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        dsimp only [need_tot, need_base] at hc; simp only [if_neg hi0, Nat.sub_zero] at hc; split_ifs at hc <;> omega

end E19H44H2

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-- H1: `n = 13`, `n_4 = 7`, `|L_3| = 9` (`n_3 = 2`), `|L| = 39`, no proper 7-coloring with `≥ 5` solo 4-block colors. -/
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
  L3.card = 9 → 33 ≤ L.card → L.card ≤ 39 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 7 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 7,
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    5 ≤ (Finset.univ.filter fun j : Fin 7 =>
      ∃ b ∈ L.filter (fun a => a.card = 4), (∃ A : ↑L3, c3 A = j) ∧ ∀ A : ↑L3, c3 A = j → A.1 = b).card) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, `n_4 = 7`, `10 ≤ |L_3| ≤ 12` (`3 ≤ n_3 ≤ 5`), `33 ≤ |L| ≤ 37`, no proper 7-coloring with `≥ 5` solo 4-block colors. -/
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
  10 ≤ L3.card → L3.card ≤ 12 → 33 ≤ L.card → L.card ≤ 39 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 7 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 7,
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    5 ≤ (Finset.univ.filter fun j : Fin 7 =>
      ∃ b ∈ L.filter (fun a => a.card = 4), (∃ A : ↑L3, c3 A = j) ∧ ∀ A : ↑L3, c3 A = j → A.1 = b).card) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore h9 h12 hLlo hLhi hW12 hb4 hn4 hno34
  by_cases hk7 : ∃ c3 : ↑L3 → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      5 ≤ (Finset.univ.filter fun j : Fin 7 =>
        ∃ b ∈ L.filter (fun a => a.card = 4), (∃ A : ↑L3, c3 A = j) ∧ ∀ A : ↑L3, c3 A = j → A.1 = b).card
  · obtain ⟨c3, hc3, h5⟩ := hk7
    exact (E19H44H2.close_n4_eq_7_k7_d5 L hsize hlin hcov hb4 hMcore h12 hn4 c3 hc3 h5).elim
  · by_cases hL3_9 : L3.card = 9
    · exact h1 L hsize hlin hcov hMcore hL3_9 hLlo hLhi hW12 hb4 hn4 hno34 hk7
    · exact h2 L hsize hlin hcov hMcore (by change 10 ≤ L3.card; omega) h12 hLlo hLhi hW12 hb4 hn4 hno34 hk7

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1

end
