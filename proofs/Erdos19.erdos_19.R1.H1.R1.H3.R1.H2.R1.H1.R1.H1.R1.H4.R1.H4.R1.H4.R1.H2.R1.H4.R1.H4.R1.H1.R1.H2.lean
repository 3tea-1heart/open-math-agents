import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2` (`n = 13`, `n_4 = 8`, `n_3 = 2`, Cases 3a and 3b)

Closes all `n_4 = 8, |L_3| = 10` instances where every 3-block is disjoint from some 4-block:
- Case 3b (no two distinct 4-blocks avoid `b3a` and `b3b`): both 3-blocks hit all 7 four-blocks
  outside a unique `b4*`, so `two_3blocks_common_4blocks_le_6` forces `Disjoint b3a b3b`,
  giving `k = 8` (`b4* ∪ b3a ∪ b3b` merged into color 7) and `d_3 ≤ 1`, closed in one call
  by `E19H44H1.close_n4_eq_8_d7_d3_le_1`.
- Case 3a (`b4_1 ≠ b4_2` with `Disjoint b4_1 b3a` and `Disjoint b4_2 b3b`): `k = 8`, merging
  `b4_1 ∪ b3a` and `b4_2 ∪ b3b` into colors 6 and 7, closed via `d = 6` balanced pre-covering
  (putting any unique `(1, 2)` vertex as star center with `need = 0`).
-/

section

open Finset
open scoped Classical
open E19H44Core E19H44H1

namespace E19H44H1H2

private abbrev Block13 := Finset (Fin 13)

set_option maxHeartbeats 1200000 in
lemma close_case3a_3b (L : Finset Block13)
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
    (hL3_10 : (L.filter fun b => 3 ≤ b.card).card = 10)
    (hn4 : (L.filter fun b => b.card = 4).card = 8)
    (hall_disj : ∀ b3 ∈ L.filter fun b => b.card = 3, ∃ a ∈ L.filter fun b => b.card = 4, Disjoint a b3) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let L3_only := L.filter fun b => b.card = 3
  have hL3_sp : L3 = L4 ∪ L3_only := by
    ext b; simp only [L3, L4, L3_only, mem_filter, mem_union]; constructor
    · rintro ⟨hbL, h3⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4⟩; exact Or.inr ⟨hbL, by omega⟩
    · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
  have hdisj34 : Disjoint L4 L3_only := by
    rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hL3o_card : L3_only.card = 2 := by
    have := card_union_of_disjoint hdisj34; rw [← hL3_sp] at this; dsimp only [L3, L4] at this; omega
  obtain ⟨b3a, b3b, hab, hL3o_eq⟩ := Finset.card_eq_two.mp hL3o_card
  have hb3a_mem : b3a ∈ L3_only := hL3o_eq ▸ mem_insert_self b3a {b3b}
  have hb3b_mem : b3b ∈ L3_only := hL3o_eq ▸ mem_insert_of_mem (mem_singleton_self b3b)
  have hb3a_card : b3a.card = 3 := (mem_filter.mp hb3a_mem).2
  have hb3b_card : b3b.card = 3 := (mem_filter.mp hb3b_mem).2
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  have hd3_eq : ∀ v : Fin 13, d3 v = (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0) := fun v => by
    have hfilt : (L.filter fun b => b.card = 3 ∧ v ∈ b) = L3_only.filter fun b => v ∈ b := by ext b; simp [L3_only, and_assoc]
    change (L.filter fun b => b.card = 3 ∧ v ∈ b).card = _
    rw [hfilt, hL3o_eq, filter_insert, filter_singleton]
    by_cases ha : v ∈ b3a <;> by_cases hb : v ∈ b3b <;> simp [ha, hb, hab]
  by_cases h3a : ∃ b4_1 ∈ L4, ∃ b4_2 ∈ L4, b4_1 ≠ b4_2 ∧ Disjoint b4_1 b3a ∧ Disjoint b4_2 b3b
  · -- Case 3a: `b4_1 ≠ b4_2`, `k = 8`, `L4rem = (L4.erase b4_1).erase b4_2` at `0..5`, `b4_1 ∪ b3a` at `6`, `b4_2 ∪ b3b` at `7`
    obtain ⟨b4_1, hb4_1, b4_2, hb4_2, hne12, hdisj1, hdisj2⟩ := h3a
    let L4rem := (L4.erase b4_1).erase b4_2
    have hcard6 : L4rem.card = 6 := by
      dsimp only [L4rem]
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne12.symm, hb4_2⟩), card_erase_of_mem hb4_1]
      dsimp only [L4]; omega
    let eR : ↑L4rem ≃ Fin 6 := L4rem.equivFinOfCardEq hcard6
    let c3 : ↑L3 → Fin 8 := fun A =>
      if h : A.1 ∈ L4rem then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩
      else if A.1 = b4_1 ∨ A.1 = b3a then ⟨6, by omega⟩
      else ⟨7, by omega⟩
    have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
      intro A B hne hint heq
      have hclass : ∀ X : ↑L3, X.1 ∉ L4rem → (X.1 = b4_1 ∨ X.1 = b3a) ∨ (X.1 = b4_2 ∨ X.1 = b3b) := fun X hX => by
        have hmem : X.1 ∈ L4 ∪ L3_only := hL3_sp ▸ X.2
        rcases mem_union.mp hmem with h4 | h3
        · by_cases h1 : X.1 = b4_1
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : X.1 = b4_2
            · exact Or.inr (Or.inl h2)
            · exact absurd (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, h4⟩⟩) hX
        · rw [hL3o_eq, mem_insert, mem_singleton] at h3
          rcases h3 with h3' | h3'
          · exact Or.inl (Or.inr h3')
          · exact Or.inr (Or.inr h3')
      by_cases hA : A.1 ∈ L4rem <;> by_cases hB : B.1 ∈ L4rem
      · simp only [c3, dif_pos hA, dif_pos hB] at heq
        have h1 : eR ⟨A.1, hA⟩ = eR ⟨B.1, hB⟩ := Fin.ext (congrArg (fun z : Fin 8 => z.1) heq)
        exact hne (Subtype.ext (congrArg (fun z : ↑L4rem => z.1) (eR.injective h1)))
      · simp only [c3, dif_pos hA, dif_neg hB] at heq
        have := (eR ⟨A.1, hA⟩).2; split_ifs at heq <;>
          (have := congrArg (fun z : Fin 8 => z.1) heq; dsimp only at this; omega)
      · simp only [c3, dif_neg hA, dif_pos hB] at heq
        have := (eR ⟨B.1, hB⟩).2; split_ifs at heq <;>
          (have := congrArg (fun z : Fin 8 => z.1) heq; dsimp only at this; omega)
      · simp only [c3, dif_neg hA, dif_neg hB] at heq
        by_cases hA1 : A.1 = b4_1 ∨ A.1 = b3a <;> by_cases hB1 : B.1 = b4_1 ∨ B.1 = b3a
        · rcases hA1 with hA' | hA' <;> rcases hB1 with hB' | hB'
          · exact hne (Subtype.ext (hA'.trans hB'.symm))
          · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj1 (mem_inter.mp hx).1 (mem_inter.mp hx).2
          · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj1.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
          · exact hne (Subtype.ext (hA'.trans hB'.symm))
        · simp only [if_pos hA1, if_neg hB1] at heq; have := congrArg (fun z : Fin 8 => z.1) heq; dsimp only at this; omega
        · simp only [if_neg hA1, if_pos hB1] at heq; have := congrArg (fun z : Fin 8 => z.1) heq; dsimp only at this; omega
        · have hA2 : A.1 = b4_2 ∨ A.1 = b3b := (hclass A hA).resolve_left hA1
          have hB2 : B.1 = b4_2 ∨ B.1 = b3b := (hclass B hB).resolve_left hB1
          rcases hA2 with hA' | hA' <;> rcases hB2 with hB' | hB'
          · exact hne (Subtype.ext (hA'.trans hB'.symm))
          · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj2 (mem_inter.mp hx).1 (mem_inter.mp hx).2
          · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj2.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
          · exact hne (Subtype.ext (hA'.trans hB'.symm))
    have h1blk : ∀ j : Fin 6, ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1 := fun j b hb => by
      by_cases hmem : b.1 ∈ L4rem
      · simp only [c3, dif_pos hmem] at hb
        have h1 : eR ⟨b.1, hmem⟩ = j := Fin.ext (congrArg (fun z : Fin 8 => z.1) hb)
        exact congrArg Subtype.val (show (⟨b.1, hmem⟩ : ↑L4rem) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
      · simp only [c3, dif_neg hmem] at hb; have := j.2
        split_ifs at hb <;> (have := congrArg (fun z : Fin 8 => z.1) hb; dsimp only at this; omega)
    have h2blk6 : ∀ b : ↑L3, c3 b = ⟨6, by omega⟩ → b.1 = b4_1 ∨ b.1 = b3a := fun b hb => by
      by_cases hmem : b.1 ∈ L4rem
      · simp only [c3, dif_pos hmem] at hb; have := (eR ⟨b.1, hmem⟩).2; have := congrArg (fun z : Fin 8 => z.1) hb; dsimp only at this; omega
      · simp only [c3, dif_neg hmem] at hb
        by_cases h1 : b.1 = b4_1 ∨ b.1 = b3a
        · exact h1
        · simp only [if_neg h1] at hb; have := congrArg (fun z : Fin 8 => z.1) hb; dsimp only at this; omega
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
        (n4_8_k8_no_over L hsize hlin hcov hb4 hn4 (fun w => by have h := hd3_eq w; change d3 w ≤ 2; split_ifs at h <;> omega) c3 hc3 (fun _ => ∅))
    · by_cases hW0_1 : W0.card = 1
      · -- `W0 = 1, W1 = 0 => P = {v0}`
        have hW1_0 : W1.card = 0 := by omega
        have hP1 : P.card = 1 := by rw [hP_eq, card_union_of_disjoint hdisjW]; omega
        obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hP1
        have hv0_W0 : v0 ∈ W0 := by
          have hv0_P : v0 ∈ P := hv0_eq ▸ mem_singleton_self v0
          rw [hP_eq, card_eq_zero.mp hW1_0, union_empty] at hv0_P; exact hv0_P
        have hv0_d4 : d4 v0 = 0 := (mem_filter.mp hv0_W0).2
        have hv0_nb4 : ∀ a ∈ L4, v0 ∉ a := fun a ha hva => by
          have : 1 ≤ d4 v0 := Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2, hva⟩⟩
          omega
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v0
        change _ + 3 * d4 v0 + 2 * d3 v0 = 12 at h12
        let xs : Fin 1 → Fin 13 := fun _ => v0
        by_cases hd3_0 : d3 v0 = 0
        · -- `d3 v0 = 0`: `f = 1` (`c6 = b4_1 ∪ b3a` via swap 0 6), `d = 6` (`L4rem` at `1..6` via shift!)
          have hv0_nb3a : v0 ∉ b3a := fun hm => by have := hd3_eq v0; rw [if_pos hm] at this; omega
          have hv0_nb4_1 : v0 ∉ b4_1 := hv0_nb4 b4_1 hb4_1
          -- Build `ord0 : Fin 8 ≃ Fin 8` with `0 ↦ 6`, `1 + j ↦ j` (for `j < 6`), `7 ↦ 7`!
          let ord0 : Fin 8 ≃ Fin 8 :=
            { toFun := fun t => if h0 : t.1 = 0 then ⟨6, by omega⟩ else if h7 : t.1 ≤ 6 then ⟨t.1 - 1, by omega⟩ else ⟨7, by omega⟩
              invFun := fun t => if h6 : t.1 < 6 then ⟨t.1 + 1, by omega⟩ else if h7 : t.1 = 6 then ⟨0, by omega⟩ else ⟨7, by omega⟩
              left_inv := fun t => by fin_cases t <;> simp
              right_inv := fun t => by fin_cases t <;> simp }
          have hord0_0 : ord0 0 = ⟨6, by omega⟩ := by simp [ord0]
          have hord0_mid : ∀ j : Fin 6, ord0 ⟨1 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := fun j => by
            fin_cases j <;> simp [ord0]
          obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
            precover_from_parts L (f := 1) (d := 6) (l := 0) (by omega) (by omega)
              c3 ord0 xs (fun a b _ => Subsingleton.elim a b)
              (fun _ => Finset.univ) (fun t => Fin.elim0 t) (fun _ => 6) (fun _ => ∅)
              (fun _ => by simp)
              (fun t _ _ b hb => by
                rw [Subsingleton.elim t 0] at hb
                change c3 b = ord0 0 at hb; rw [hord0_0] at hb
                rcases h2blk6 b hb with h1 | h2
                · rw [h1]; exact hv0_nb4_1
                · rw [h2]; exact hv0_nb3a)
              (fun j _ _ b hb => by
                change c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ at hb
                rw [hord0_mid j] at hb; rw [h1blk j b hb]
                exact hv0_nb4 _ (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2)
              (fun t => Fin.elim0 t)
              (fun t _ _ => by
                rw [Subsingleton.elim t 0]
                change (Finset.univ : Finset (Fin 1)).card + 0 ≤ ((L.filter fun e => e.card = 2 ∧ v0 ∈ e).filter fun e =>
                  ∀ b, c3 b = ord0 0 → Disjoint e b.1).card
                rw [hord0_0]
                have hb41c : b4_1.card = 4 := (mem_filter.mp hb4_1).2
                have hav := avail_L2_ge_2blk L hlin c3 v0 ⟨6, by omega⟩ b4_1 b3a h2blk6 hv0_nb4_1 hv0_nb3a
                simp only [card_univ, Fintype.card_fin]; exact le_trans (by omega) hav)
              (fun t => Fin.elim0 t)
              (fun _ => 8)
              (fun j _ _ => by
                change 8 ≤ ((L.filter fun e => e.card = 2 ∧ v0 ∈ e).filter fun e =>
                  ∀ b, c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card
                rw [hord0_mid j]
                have hjb4 : (eR.symm j).1.card = 4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2).2
                have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j)
                  (hv0_nb4 _ (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2)
                exact le_trans (by omega) hav)
              (fun _ => Finset.univ) (fun _ u _ => mem_univ u)
              (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
                simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero, Finset.sum_const_zero] at hDF ⊢
                have hf1 : (Finset.univ.filter fun u : Fin 1 => i ∈ (Finset.univ : Finset (Fin 1))).card = 1 := by rw [Subsingleton.elim i 0]; simp
                have hsn : ∑ _j : Fin 1, (6 : ℕ) = 6 := by simp
                rw [hf1]; rw [hsn] at hdM; simp only [card_univ, Fintype.card_fin]; omega)
          refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
            (fun v hv => ⟨0, by have : v ∈ P := mem_filter.mpr ⟨mem_univ v, hv⟩; rw [hv0_eq, mem_singleton] at this; exact this.symm⟩)
            N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ (fun i hi => absurd (Subsingleton.elim i 0) hi)
            (n4_8_k8_no_over L hsize hlin hcov hb4 hn4 (fun w => by have h := hd3_eq w; change d3 w ≤ 2; split_ifs at h <;> omega) c3 hc3 N0)
          have hc := hN0_cov 0
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
          have hf1 : (Finset.univ.filter fun u : Fin 1 => (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1))).card = 1 := by simp
          rw [hf1] at hc; dsimp only [xs] at hc ⊢; omega
        · -- `1 ≤ d3 v0` (`d3 v0 ∈ {1, 2}`): `f = 0, d = 6` (`L4rem` at `0..5`), `need = 7 - 2*d3 v0`
          have hd3_le2 : d3 v0 ≤ 2 := by have := hd3_eq v0; split_ifs at this <;> omega
          obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
            precover_from_parts L (f := 0) (d := 6) (l := 0) (by omega) (by omega)
              c3 (Equiv.refl (Fin 8)) xs (fun a b _ => Subsingleton.elim a b)
              (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
              (fun _ => 7 - 2 * d3 v0) (fun _ => ∅) (fun _ => by simp; omega)
              (fun t => Fin.elim0 t)
              (fun j _ _ b hb => by
                have hemb : (Equiv.refl (Fin 8)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
                rw [hemb] at hb; rw [h1blk j b hb]; exact hv0_nb4 _ (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2)
              (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
              (fun _ => 8 - 2 * d3 v0)
              (fun j _ _ => by
                have hemb : (Equiv.refl (Fin 8)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
                rw [hemb]
                have hjb4 : (eR.symm j).1.card = 4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2).2
                have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j)
                  (hv0_nb4 _ (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2)
                exact le_trans (by omega) hav)
              (fun _ => ∅) (fun _ u => Fin.elim0 u)
              (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
                simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero, Finset.sum_const_zero] at hDF ⊢
                have hsn : ∑ _j : Fin 1, (7 - 2 * d3 v0) = 7 - 2 * d3 v0 := by simp
                rw [hsn] at hdM; omega)
          refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
            (fun v hv => ⟨0, by have : v ∈ P := mem_filter.mpr ⟨mem_univ v, hv⟩; rw [hv0_eq, mem_singleton] at this; exact this.symm⟩)
            N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ (fun i hi => absurd (Subsingleton.elim i 0) hi)
            (n4_8_k8_no_over L hsize hlin hcov hb4 hn4 (fun w => by have h := hd3_eq w; change d3 w ≤ 2; split_ifs at h <;> omega) c3 hc3 N0)
          have hc := hN0_cov 0
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
          dsimp only [xs] at hc ⊢; omega
      · -- `W0 = 0, 1 ≤ W1 ≤ 3`: put `B2 = W1 ∩ b3a ∩ b3b` (`|B2| ≤ 1`) first as star center (`need = 0`), `f = 0, d = 6, l = 0`!
        have hW0_0 : W0.card = 0 := by omega
        have hP_eq_W1 : P = W1 := by rw [hP_eq, card_eq_zero.mp hW0_0, empty_union]
        let B2 := W1.filter fun v => d3 v = 2
        let B1 := W1.filter fun v => d3 v = 1
        let B0 := W1.filter fun v => d3 v = 0
        have hB2_le1 : B2.card ≤ 1 := by
          have hsub : B2 ⊆ b3a ∩ b3b := fun v hv => by
            have h2 : d3 v = 2 := (mem_filter.mp hv).2
            have h := hd3_eq v
            by_cases ha : v ∈ b3a <;> by_cases hb : v ∈ b3b
            · exact mem_inter.mpr ⟨ha, hb⟩
            · simp [ha, hb] at h; omega
            · simp [ha, hb] at h; omega
            · simp [ha, hb] at h; omega
          exact (card_le_card hsub).trans (hlin b3a (mem_filter.mp hb3a_mem).1 b3b (mem_filter.mp hb3b_mem).1 hab)
        have hd3_le2 : ∀ v : Fin 13, d3 v ≤ 2 := fun v => by have := hd3_eq v; split_ifs at this <;> omega
        have hW1_part : B0.card + B1.card + B2.card = W1.card := by
          have hd01 : Disjoint B0 B1 := by rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
          have hd02 : Disjoint B0 B2 := by rw [Finset.disjoint_left]; intro v h0 h2; have := (mem_filter.mp h0).2; have := (mem_filter.mp h2).2; omega
          have hd12 : Disjoint B1 B2 := by rw [Finset.disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hu : B0 ∪ B1 ∪ B2 = W1 := by
            ext v; simp only [B0, B1, B2, mem_union, mem_filter]; constructor
            · rintro ((h | h) | h) <;> exact h.1
            · intro hv; have := hd3_le2 v
              by_cases h0 : d3 v = 0; exact Or.inl (Or.inl ⟨hv, h0⟩)
              by_cases h1 : d3 v = 1; exact Or.inl (Or.inr ⟨hv, h1⟩)
              exact Or.inr ⟨hv, by omega⟩
          rw [← hu, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩), card_union_of_disjoint hd01]
        let Aset := if B2.Nonempty then B2 else B0
        let Bset := W1 \ Aset
        have hAB_sub : Aset ⊆ W1 := by dsimp only [Aset]; split_ifs <;> exact filter_subset _ _
        have hAB_disj : Disjoint Aset Bset := disjoint_sdiff_self_right
        have hAB_union : Aset ∪ Bset = W1 := union_sdiff_of_subset hAB_sub
        obtain ⟨xs, hxs_inj, hxs_ran, hxs_A, hxs_B⟩ := enum_partition_2 Aset Bset hAB_disj
        have hm_pos : 0 < Aset.card + Bset.card := by rw [← card_union_of_disjoint hAB_disj, hAB_union, ← hP_eq_W1]; omega
        have hcard_m : Aset.card + Bset.card = W1.card := by rw [← card_union_of_disjoint hAB_disj, hAB_union]
        have hxs_W1 : ∀ i, xs i ∈ W1 := fun i => by rw [← hAB_union]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
        have hxs_d4 : ∀ i, d4 (xs i) = 1 := fun i => (mem_filter.mp (hxs_W1 i)).2
        have hxs_ne0_lt2 : ∀ i : Fin (Aset.card + Bset.card), i.1 ≠ 0 → d3 (xs i) ≠ 2 := fun i hi0 h2 => by
          have hB2ne : B2.Nonempty := ⟨xs i, mem_filter.mpr ⟨hxs_W1 i, h2⟩⟩
          have hAeq : Aset = B2 := if_pos hB2ne
          have hiA : i.1 < Aset.card := (hxs_A i).mp (by rw [hAeq]; exact mem_filter.mpr ⟨hxs_W1 i, h2⟩)
          have hAcard : Aset.card = B2.card := congrArg card hAeq
          omega
        let need_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
          if d3 (xs i) = 2 then 0
          else (if d3 (xs i) = 1 then 3 else 5) - (if i.1 = 0 then 1 else 0)
        let forbid_mid : Fin (Aset.card + Bset.card) → Finset (Fin 6) := fun i =>
          Finset.univ.filter fun j : Fin 6 => xs i ∈ (eR.symm j).1
        let io_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
          if d3 (xs i) = 2 then 1
          else if d3 (xs i) = 1 then (if W1.card = 3 then 4 else 3)
          else (if W1.card = 3 then 6 else 5)
        have hforb_le : ∀ i, (forbid_mid i).card ≤ 1 := fun i => by
          have hd1 := hxs_d4 i; rw [← hd1]
          refine Finset.card_le_card_of_injOn (fun j : Fin 6 => (eR.symm j).1) (fun j hj => ?_)
            (fun a _ b _ h => eR.symm.injective (Subtype.ext h))
          have hmem := (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2
          exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hmem).1, (mem_filter.mp hmem).2, (mem_filter.mp (mem_coe.mp hj)).2⟩)
        have hforb_sum : ∑ i : Fin (Aset.card + Bset.card), (forbid_mid i).card ≤ W1.card := by
          calc ∑ i, (forbid_mid i).card ≤ ∑ _i : Fin (Aset.card + Bset.card), 1 := sum_le_sum fun i _ => hforb_le i
            _ = Aset.card + Bset.card := by simp
            _ = W1.card := hcard_m
        have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 6 := fun i => by
          have := hforb_le i; dsimp only [need_mid]; split_ifs <;> omega
        have hio_mid : ∀ j : Fin 6, ∀ i, j ∉ forbid_mid i →
            io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
              ∀ b, c3 b = (Equiv.refl (Fin 8)) ⟨0 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card := by
          intro j i hnf
          have hemb : (Equiv.refl (Fin 8)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
          rw [hemb]
          have hnot : xs i ∉ (eR.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
          have hd1 := hxs_d4 i; have hd32 := hd3_le2 (xs i)
          have hjb4 : (eR.symm j).1.card = 4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2).2
          dsimp only [io_mid]
          by_cases hw3 : W1.card = 3
          · have hc2_56 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 8 * (8 - 1) := by omega
            have hall := all_L4_inter_of_c2_eq L (by rw [hn4]; convert hc2_56)
            obtain ⟨B, hB⟩ := Finset.card_pos.mp (by change 0 < d4 (xs i); omega : 0 < (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card)
            obtain ⟨hBL, hB4, hxiB⟩ := mem_filter.mp hB
            have hne : (eR.symm j).1 ≠ B := fun heq => hnot (heq ▸ hxiB)
            have hint := hall _ (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2 B (mem_filter.mpr ⟨hBL, hB4⟩) hne
            have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 B (h1blk j) hnot hBL (by omega) hxiB hint
            refine le_trans ?_ hav; split_ifs <;> omega
          · have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j) hnot
            refine le_trans ?_ hav; split_ifs <;> omega
        have hsum_need : ∑ i : Fin (Aset.card + Bset.card), need_mid i =
            5 * B0.card + 3 * B1.card - (if B2.card = 0 then 1 else 0) := by
          let fbase : Fin 13 → ℕ := fun v => if d3 v = 2 then 0 else if d3 v = 1 then 3 else 5
          have hsum_base : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = 5 * B0.card + 3 * B1.card := by
            have hbij : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = ∑ v ∈ W1, fbase v :=
              Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_W1 i) (fun _ _ _ _ h => hxs_inj h)
                (fun v hv => by rw [← hAB_union] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩)
                (fun _ _ => rfl)
            have hd01 : Disjoint B0 B1 := by rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
            have hd02 : Disjoint B0 B2 := by rw [Finset.disjoint_left]; intro v h0 h2; have := (mem_filter.mp h0).2; have := (mem_filter.mp h2).2; omega
            have hd12 : Disjoint B1 B2 := by rw [Finset.disjoint_left]; intro v h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have hu : B0 ∪ B1 ∪ B2 = W1 := by
              ext v; simp only [B0, B1, B2, mem_union, mem_filter]; constructor
              · rintro ((h | h) | h) <;> exact h.1
              · intro hv; have := hd3_le2 v
                by_cases h0 : d3 v = 0; exact Or.inl (Or.inl ⟨hv, h0⟩)
                by_cases h1 : d3 v = 1; exact Or.inl (Or.inr ⟨hv, h1⟩)
                exact Or.inr ⟨hv, by omega⟩
            rw [hbij, ← hu, sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩), sum_union hd01]
            have h0 : ∑ v ∈ B0, fbase v = 5 * B0.card := by
              calc ∑ v ∈ B0, fbase v = ∑ _v ∈ B0, 5 := sum_congr rfl fun v hv => by have h := (mem_filter.mp hv).2; simp [fbase, h]
                _ = 5 * B0.card := by rw [sum_const, smul_eq_mul]; ring
            have h1 : ∑ v ∈ B1, fbase v = 3 * B1.card := by
              calc ∑ v ∈ B1, fbase v = ∑ _v ∈ B1, 3 := sum_congr rfl fun v hv => by have h := (mem_filter.mp hv).2; simp [fbase, h]
                _ = 3 * B1.card := by rw [sum_const, smul_eq_mul]; ring
            have h2 : ∑ v ∈ B2, fbase v = 0 := sum_eq_zero fun v hv => by have h := (mem_filter.mp hv).2; simp [fbase, h]
            omega
          let i0 : Fin (Aset.card + Bset.card) := ⟨0, hm_pos⟩
          have hsp1 := add_sum_erase Finset.univ need_mid (mem_univ i0)
          have hsp2 := add_sum_erase Finset.univ (fun i => fbase (xs i)) (mem_univ i0)
          have hrest : ∑ i ∈ Finset.univ.erase i0, need_mid i = ∑ i ∈ Finset.univ.erase i0, fbase (xs i) :=
            sum_congr rfl fun i hi => by
              have hne : i.1 ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
              simp [need_mid, fbase, hne]
          by_cases hb20 : B2.card = 0
          · have hxs0_ne2 : d3 (xs i0) ≠ 2 := fun h2 => by
              have : 0 < B2.card := Finset.card_pos.mpr ⟨xs i0, mem_filter.mpr ⟨hxs_W1 i0, h2⟩⟩; omega
            have h0eq : need_mid i0 = fbase (xs i0) - 1 := by simp [need_mid, fbase, i0, hxs0_ne2]
            have hfb_pos : 1 ≤ fbase (xs i0) := by dsimp only [fbase]; rw [if_neg hxs0_ne2]; split_ifs <;> omega
            rw [if_pos hb20]; omega
          · have hB2ne : B2.Nonempty := Finset.card_pos.mp (by omega)
            have hAeq : Aset = B2 := if_pos hB2ne
            have hxs0_d2 : d3 (xs i0) = 2 := by
              have hApos : 0 < Aset.card := by rw [hAeq]; exact Finset.card_pos.mpr hB2ne
              have h0 : xs i0 ∈ Aset := (hxs_A i0).mpr hApos
              rw [hAeq] at h0; exact (mem_filter.mp h0).2
            have h0eq : need_mid i0 = fbase (xs i0) := by simp [need_mid, fbase, i0, hxs0_d2]
            rw [if_neg hb20]; omega
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
          precover_from_parts L (f := 0) (d := 6) (l := 0) (by omega) (by omega)
            c3 (Equiv.refl (Fin 8)) xs hxs_inj (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
            need_mid forbid_mid hfeas
            (fun t => Fin.elim0 t)
            (fun j i hnf b hb => by
              have hemb : (Equiv.refl (Fin 8)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
              rw [hemb] at hb; rw [h1blk j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
            (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
            io_mid hio_mid (fun _ => ∅) (fun _ u => Fin.elim0 u)
            (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i hnd_pos => by
              simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero]
              rw [hsum_need] at hdM
              have hD_le : D ≤ W1.card := hDF.trans hforb_sum
              have hM_le : M ≤ W1.card := by omega
              have hD_s1 : s = 1 → D ≤ M := fun h => by rw [h, one_mul] at hDsM; exact hDsM
              have hne2 : d3 (xs i) ≠ 2 := fun h2 => by simp [need_mid, h2] at hnd_pos
              have hd3_01 : d3 (xs i) = 0 ∨ d3 (xs i) = 1 := by have := hd3_le2 (xs i); omega
              dsimp only [need_mid, io_mid]
              rcases hd3_01 with h0 | h1
              · have hB0_pos : 1 ≤ B0.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨hxs_W1 i, h0⟩⟩
                simp only [if_neg hne2, if_neg (show d3 (xs i) ≠ 1 by omega)]; split_ifs at hdM ⊢ <;> omega
              · have hB1_pos : 1 ≤ B1.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨hxs_W1 i, h1⟩⟩
                simp only [if_neg hne2, if_pos h1]; split_ifs at hdM ⊢ <;> omega)
        refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
          (fun v hv => (hxs_ran v).mp (by rw [hAB_union, ← hP_eq_W1]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
          N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
          (n4_8_k8_no_over L hsize hlin hcov hb4 hn4 (fun w => by have h := hd3_eq w; change d3 w ≤ 2; split_ifs at h <;> omega) c3 hc3 N0)
        · have hc := hN0_cov ⟨0, hm_pos⟩
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
          change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 at h12
          have hd1 := hxs_d4 ⟨0, hm_pos⟩; have hd32 := hd3_le2 (xs ⟨0, hm_pos⟩)
          dsimp only [need_mid] at hc; split_ifs at hc <;> omega
        · intro i hi
          have hc := hN0_cov i
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
          have hd1 := hxs_d4 i; have hd32 := hd3_le2 (xs i)
          have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          have hne2 := hxs_ne0_lt2 i hi0
          dsimp only [need_mid] at hc; simp only [if_neg hne2, if_neg hi0] at hc; split_ifs at hc <;> omega
  · -- Case 3b: both `b3a, b3b` hit all 7 four-blocks outside a unique `b4s` => `Disjoint b3a b3b` via `two_3blocks_common_4blocks_le_6`!
    push Not at h3a
    obtain ⟨b4s, hb4s, hdisj_a⟩ := hall_disj b3a hb3a_mem
    obtain ⟨b4b, hb4b, hdisj_b⟩ := hall_disj b3b hb3b_mem
    have hb4_eq : b4b = b4s := by
      by_contra hne
      exact h3a b4s hb4s b4b hb4b (Ne.symm hne) hdisj_a hdisj_b
    rw [hb4_eq] at hdisj_b
    have hcommon7 : 7 ≤ (L4.filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty).card := by
      have hsub : L4.erase b4s ⊆ L4.filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty := by
        intro a ha
        obtain ⟨hne, haL4⟩ := mem_erase.mp ha
        refine mem_filter.mpr ⟨haL4, ?_, ?_⟩
        · by_contra hna
          have hda : Disjoint a b3a := Finset.disjoint_left.mpr fun x hxa hxb => hna ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩
          exact h3a a haL4 b4s hb4s hne hda hdisj_b
        · by_contra hnb
          have hdb : Disjoint a b3b := Finset.disjoint_left.mpr fun x hxa hxb => hnb ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩
          exact h3a b4s hb4s a haL4 hne.symm hdisj_a hdb
      have hcard7 : (L4.erase b4s).card = 7 := by rw [card_erase_of_mem hb4s, show L4.card = 8 from hn4]
      rw [← hcard7]; exact card_le_card hsub
    have hdisj_ab : Disjoint b3a b3b := by
      rw [Finset.disjoint_left]; intro x hxa hxb
      have hle6 : ((L.filter fun a => a.card = 4).filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty).card ≤ 6 := by
        convert two_3blocks_common_4blocks_le_6 L hsize hlin hcov hb4
          (mem_filter.mp hb3a_mem).1 hb3a_card (mem_filter.mp hb3b_mem).1 hb3b_card hab ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩
      dsimp only [L4] at hcommon7; omega
    have hcard7 : (L4.erase b4s).card = 7 := by rw [card_erase_of_mem hb4s, show L4.card = 8 from hn4]
    let eR : ↑(L4.erase b4s) ≃ Fin 7 := (L4.erase b4s).equivFinOfCardEq hcard7
    let c3 : ↑L3 → Fin 8 := fun A =>
      if h : A.1 ∈ L4.erase b4s then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩ else ⟨7, by omega⟩
    have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
      intro A B hne hint heq
      by_cases hA : A.1 ∈ L4.erase b4s <;> by_cases hB : B.1 ∈ L4.erase b4s
      · simp only [c3, dif_pos hA, dif_pos hB] at heq
        have h1 : eR ⟨A.1, hA⟩ = eR ⟨B.1, hB⟩ := Fin.ext (congrArg (fun z : Fin 8 => z.1) heq)
        exact hne (Subtype.ext (congrArg (fun z : ↑(L4.erase b4s) => z.1) (eR.injective h1)))
      · simp only [c3, dif_pos hA, dif_neg hB] at heq
        have := (eR ⟨A.1, hA⟩).2; have := congrArg (fun z : Fin 8 => z.1) heq; try dsimp only at this; omega
      · simp only [c3, dif_neg hA, dif_pos hB] at heq
        have := (eR ⟨B.1, hB⟩).2; have := congrArg (fun z : Fin 8 => z.1) heq; try dsimp only at this; omega
      · have hcl : ∀ X : ↑L3, X.1 ∉ L4.erase b4s → X.1 = b4s ∨ X.1 = b3a ∨ X.1 = b3b := fun X hX => by
          have hmem : X.1 ∈ L4 ∪ L3_only := hL3_sp ▸ X.2
          rcases mem_union.mp hmem with h4 | h3
          · left; by_contra hne4; exact hX (mem_erase.mpr ⟨hne4, h4⟩)
          · right; rw [hL3o_eq, mem_insert, mem_singleton] at h3; exact h3
        rcases hcl A hA with hA' | hA' | hA' <;> rcases hcl B hB with hB' | hB' | hB'
        · exact hne (Subtype.ext (hA'.trans hB'.symm))
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_a (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_b (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_a.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · exact hne (Subtype.ext (hA'.trans hB'.symm))
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_ab (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_b.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_ab.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · exact hne (Subtype.ext (hA'.trans hB'.symm))
    exact close_n4_eq_8_d7_d3_le_1 L hsize hlin hcov hb4 hMcore hn4 b4s hb4s c3 hc3 eR
      (fun j b hb => by
        by_cases hmem : b.1 ∈ L4.erase b4s
        · simp only [c3, dif_pos hmem] at hb
          have h1 : eR ⟨b.1, hmem⟩ = j := Fin.ext (congrArg (fun z : Fin 8 => z.1) hb)
          exact congrArg Subtype.val (show (⟨b.1, hmem⟩ : ↑(L4.erase b4s)) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
        · simp only [c3, dif_neg hmem] at hb; have := j.2; have := congrArg (fun z : Fin 8 => z.1) hb; dsimp only at this; omega)
      (fun v => by
        change d3 v ≤ 1; rw [hd3_eq v]
        by_cases ha : v ∈ b3a
        · have hnb : v ∉ b3b := Finset.disjoint_left.mp hdisj_ab ha
          simp [ha, hnb]
        · simp [ha]; split_ifs <;> omega)

end E19H44H1H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro L L3 hsize hlin hcov hMcore hL3_10 _hLlo _hLhi _hW12 hb4 hn4 hall_disj
  exact (E19H44H1H2.close_case3a_3b L hsize hlin hcov hb4 hMcore hL3_10 hn4 hall_disj).elim

end
