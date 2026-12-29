import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1` (`n = 13`, `n_4 = 8`, `n_3 = 2`, Cases 1 and 2)

Closes all `n_4 = 8, |L_3| = 10` instances where at least one 3-block `b3a` hits all 8 four-blocks:
- Case 1 (both `b3a` and `b3b` hit all 8 four-blocks): `two_3blocks_common_4blocks_le_6` forces
  `Disjoint b3a b3b`, `b3_hits_all_8_bounds` gives `|W_2| >= 2` and `d_4 >= 2` on `b3a ∪ b3b`,
  `magic_L4_identities` forces `|W_1| <= 2`, and `k = 9` (`b3a ∪ b3b` merged into color 8)
  closes via `precover_from_parts` (`f = 1, d = 8` for `|P| = 1`; `f = 2, d = 7` for `|W_1| = 2`).
- Case 2 (`b3a` hits all 8 four-blocks, `Disjoint b4s b3b`): `k = 9` (`L_4 \ b4s` at `0..6`,
  `b3a` at `7`, `b4s ∪ b3b` at `8`, `|S| <= 4` in `n4_8_k9_no_over`), closed via
  `precover_from_parts` for `|P| <= 1` and `exists_explicit_precover` for `|W_1| ∈ {2, 3}`.
-/

section

open Finset
open scoped Classical
open E19H44Core E19H44H1

namespace E19H44H1H1

private abbrev Block13 := Finset (Fin 13)
private def mkD4 (L : Finset Block13) (v : Fin 13) : ℕ := (L.filter fun b => b.card = 4 ∧ v ∈ b).card
private def mkD3 (L : Finset Block13) (v : Fin 13) : ℕ := (L.filter fun b => b.card = 3 ∧ v ∈ b).card
private def mkL4 (L : Finset Block13) : Finset Block13 := L.filter fun b => b.card = 4

/- ## Case 1: Both 3-blocks hit all 8 four-blocks (`k = 9`, `|W_1| <= 2`) -/

set_option maxHeartbeats 1200000 in
lemma close_case1 (L : Finset Block13)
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
    (b3a b3b : Block13) (hab : b3a ≠ b3b)
    (hb3a_mem : b3a ∈ L.filter fun b => b.card = 3)
    (hb3b_mem : b3b ∈ L.filter fun b => b.card = 3)
    (hL3_sp : (L.filter fun b => 3 ≤ b.card) = (L.filter fun b => b.card = 4) ∪ {b3a, b3b})
    (hd3_eq : ∀ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card =
      (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0))
    (hhits_a : ∀ a ∈ L.filter fun b => b.card = 4, (a ∩ b3a).Nonempty)
    (hhits_b : ∀ a ∈ L.filter fun b => b.card = 4, (a ∩ b3b).Nonempty) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  have hdisj_ab : Disjoint b3a b3b := by
    by_contra hnd
    obtain ⟨x, hxa, hxb⟩ := Finset.not_disjoint_iff.mp hnd
    have hle6 : ((L.filter fun a => a.card = 4).filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty).card ≤ 6 := by
      convert two_3blocks_common_4blocks_le_6 L hsize hlin hcov hb4
        (mem_filter.mp hb3a_mem).1 (mem_filter.mp hb3a_mem).2
        (mem_filter.mp hb3b_mem).1 (mem_filter.mp hb3b_mem).2 hab ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩
    have heq8 : (L4.filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty) = L4 := by
      ext a; simp only [mem_filter, and_iff_left_iff_imp]; intro ha; exact ⟨hhits_a a ha, hhits_b a ha⟩
    change (L4.filter fun a => (a ∩ b3a).Nonempty ∧ (a ∩ b3b).Nonempty).card ≤ 6 at hle6
    rw [heq8] at hle6; dsimp only [L4] at hle6; omega
  have ⟨ha_ge2, ha_f1⟩ := b3_hits_all_8_bounds L hsize hlin hcov hb4 hn4 b3a hb3a_mem hhits_a
  have ⟨hb_ge2, hb_f1⟩ := b3_hits_all_8_bounds L hsize hlin hcov hb4 hn4 b3b hb3b_mem hhits_b
  let Sa := b3a.filter fun v => d4 v ≤ 2
  let Sb := b3b.filter fun v => d4 v ≤ 2
  let S := Sa ∪ Sb
  have hdisj_S : Disjoint Sa Sb := hdisj_ab.mono (filter_subset _ _) (filter_subset _ _)
  have hSa_c : Sa.card = 1 := by convert ha_f1
  have hSb_c : Sb.card = 1 := by convert hb_f1
  have hS_card : S.card = 2 := by rw [card_union_of_disjoint hdisj_S, hSa_c, hSb_c]
  have hS_d4_eq2 : ∀ v ∈ S, (L4.filter fun b => v ∈ b).card = 2 := fun v hv => by
    have heq : (L4.filter fun b => v ∈ b).card = d4 v := by
      dsimp only [d4]; congr 1; ext b; simp [L4, and_assoc]
    rw [heq]; rcases mem_union.mp hv with h1 | h2
    · have hge : 2 ≤ d4 v := by convert ha_ge2 v (mem_filter.mp h1).1
      have hle := (mem_filter.mp h1).2; omega
    · have hge : 2 ≤ d4 v := by convert hb_ge2 v (mem_filter.mp h2).1
      have hle := (mem_filter.mp h2).2; omega
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let W2 := Finset.univ.filter fun v : Fin 13 => d4 v = 2
  let k3 := (Finset.univ.filter fun v : Fin 13 => d4 v = 3).card
  let k4 := (Finset.univ.filter fun v : Fin 13 => d4 v = 4).card
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hS_sub_w2 : S ⊆ W2 := fun v hv => mem_filter.mpr ⟨mem_univ v, by
    have h1 := hS_d4_eq2 v hv
    have heq : (L4.filter fun b => v ∈ b).card = d4 v := by dsimp only [d4, L4]; congr 1; ext b; simp [and_assoc]
    omega⟩
  have hw2_ge2 : 2 ≤ W2.card := by rw [← hS_card]; exact card_le_card hS_sub_w2
  have hmid := magic_L4_identities L hsize hlin hcov hb4
  dsimp only at hmid
  obtain ⟨hid1, hid2, hid3, hid4⟩ := hmid
  rw [hn4] at hid2 hid4
  have heq4 : ∀ m, (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = m).card =
      (Finset.univ.filter fun v : Fin 13 => d4 v = m).card := fun m => by
    congr 1; ext v; simp only [d4, mem_filter, mem_univ, true_and]
    rw [show ((L.filter fun b => b.card = 4).filter fun b => v ∈ b) = L.filter fun b => b.card = 4 ∧ v ∈ b by ext b; simp [and_assoc]]
  have hid1' : W0.card + W1.card + W2.card + k3 + k4 = 13 := by
    have h : (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0).card +
        (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 1).card +
        (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 2).card +
        (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 3).card +
        (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 4).card = 13 := by
      convert hid1
    rw [heq4 0, heq4 1, heq4 2, heq4 3, heq4 4] at h; exact h
  have hid2' : W1.card + 2 * W2.card + 3 * k3 + 4 * k4 = 4 * 8 := by
    have h : (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 1).card +
        2 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 2).card +
        3 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 3).card +
        4 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 4).card = 4 * 8 := by
      convert hid2
    rw [heq4 1, heq4 2, heq4 3, heq4 4] at h; exact h
  have hid3' : 2 * W2.card + 6 * k3 + 12 * k4 = ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by
    have h : 2 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 2).card +
        6 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 3).card +
        12 * (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 4).card =
        ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by
      convert hid3
    rw [heq4 2, heq4 3, heq4 4] at h; exact h
  have hid4' : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 8 * (8 - 1) := by
    convert hid4
  have hW_b1 : 3 * W0.card + W1.card ≤ 3 := by omega
  have hW_b2 : W1.card ≤ 2 := by omega
  have hP_eq : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hP_disj : ∀ v ∈ P, v ∉ b3a ∧ v ∉ b3b := fun v hv => by
    have hle1 : d4 v ≤ 1 := (mem_filter.mp hv).2
    exact ⟨fun ha => by have hge : 2 ≤ d4 v := (by convert ha_ge2 v ha); omega, fun hb => by have hge : 2 ≤ d4 v := (by convert hb_ge2 v hb); omega⟩
  have hP_d3 : ∀ v ∈ P, (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0 := fun v hv => by
    rw [hd3_eq v, if_neg (hP_disj v hv).1, if_neg (hP_disj v hv).2]
  let eL4 : ↑L4 ≃ Fin 8 := L4.equivFinOfCardEq hn4
  let c3 : ↑L3 → Fin 9 := fun A =>
    if h : A.1 ∈ L4 then ⟨(eL4 ⟨A.1, h⟩).1, by have := (eL4 ⟨A.1, h⟩).2; omega⟩ else ⟨8, by omega⟩
  have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hne hint heq
    by_cases hA : A.1 ∈ L4 <;> by_cases hB : B.1 ∈ L4
    · simp only [c3, dif_pos hA, dif_pos hB] at heq
      have h1 : eL4 ⟨A.1, hA⟩ = eL4 ⟨B.1, hB⟩ := Fin.ext (congrArg (fun z : Fin 9 => z.1) heq)
      exact hne (Subtype.ext (congrArg (fun z : ↑L4 => z.1) (eL4.injective h1)))
    · simp only [c3, dif_pos hA, dif_neg hB] at heq
      have := (eL4 ⟨A.1, hA⟩).2; have := congrArg (fun z : Fin 9 => z.1) heq; try dsimp only at this; omega
    · simp only [c3, dif_neg hA, dif_pos hB] at heq
      have := (eL4 ⟨B.1, hB⟩).2; have := congrArg (fun z : Fin 9 => z.1) heq; try dsimp only at this; omega
    · have hA3 : A.1 = b3a ∨ A.1 = b3b := by
        have hmem : A.1 ∈ L4 ∪ {b3a, b3b} := hL3_sp ▸ A.2
        rcases mem_union.mp hmem with h4 | h3; exact absurd h4 hA; simpa using h3
      have hB3 : B.1 = b3a ∨ B.1 = b3b := by
        have hmem : B.1 ∈ L4 ∪ {b3a, b3b} := hL3_sp ▸ B.2
        rcases mem_union.mp hmem with h4 | h3; exact absurd h4 hB; simpa using h3
      rcases hA3 with hA' | hA' <;> rcases hB3 with hB' | hB'
      · exact hne (Subtype.ext (hA'.trans hB'.symm))
      · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_ab (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_ab.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
      · exact hne (Subtype.ext (hA'.trans hB'.symm))
  have h1blk4 : ∀ j : Fin 8, ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eL4.symm j).1 := fun j b hb => by
    by_cases h4 : b.1 ∈ L4
    · simp only [c3, dif_pos h4] at hb
      have h1 : eL4 ⟨b.1, h4⟩ = j := Fin.ext (congrArg (fun z : Fin 9 => z.1) hb)
      exact congrArg Subtype.val (show (⟨b.1, h4⟩ : ↑L4) = eL4.symm j by rw [← h1, Equiv.symm_apply_apply])
    · simp only [c3, dif_neg h4] at hb; have := j.2; have := congrArg (fun z : Fin 9 => z.1) hb; try dsimp only at this; omega
  have h2blk8 : ∀ b : ↑L3, c3 b = ⟨8, by omega⟩ → b.1 = b3a ∨ b.1 = b3b := fun b hb => by
    by_cases h4 : b.1 ∈ L4
    · simp only [c3, dif_pos h4] at hb; have := (eL4 ⟨b.1, h4⟩).2; have := congrArg (fun z : Fin 9 => z.1) hb; try dsimp only at this; omega
    · have hmem : b.1 ∈ L4 ∪ {b3a, b3b} := hL3_sp ▸ b.2
      rcases mem_union.mp hmem with h4' | h3; exact absurd h4' h4; simpa using h3
  have hno_over_fn := fun N0 => n4_8_k9_no_over L hsize hlin hcov hb4 hn4 c3 hc3 S (by omega)
    (fun w hw2 hwS => by
      have hna : w ∉ b3a := fun hm => hwS (mem_union_left _ (mem_filter.mpr ⟨hm, hw2⟩))
      have hnb : w ∉ b3b := fun hm => hwS (mem_union_right _ (mem_filter.mpr ⟨hm, hw2⟩))
      rw [hd3_eq w, if_neg hna, if_neg hnb]) N0
  have hb3a_c : b3a.card = 3 := (mem_filter.mp hb3a_mem).2
  have hb3b_c : b3b.card = 3 := (mem_filter.mp hb3b_mem).2
  by_cases hPe : P.card = 0
  · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe) (hno_over_fn (fun _ => ∅))
  · by_cases hP1 : P.card = 1
    · obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hP1
      have hv0_P : v0 ∈ P := hv0_eq ▸ mem_singleton_self v0
      have hv0_d4 : d4 v0 ≤ 1 := (mem_filter.mp hv0_P).2
      have hv0_d3 : (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card = 0 := hP_d3 v0 hv0_P
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v0
      change _ + 3 * d4 v0 + 2 * (L.filter fun b => b.card = 3 ∧ v0 ∈ b).card = 12 at h12
      rw [hv0_d3] at h12
      let ord0 : Fin 9 ≃ Fin 9 :=
        { toFun := fun t => if h0 : t.1 = 0 then ⟨8, by omega⟩ else ⟨t.1 - 1, by omega⟩
          invFun := fun t => if h8 : t.1 = 8 then ⟨0, by omega⟩ else ⟨t.1 + 1, by have := t.2; omega⟩
          left_inv := fun t => by fin_cases t <;> simp
          right_inv := fun t => by fin_cases t <;> simp }
      have hord0_0 : ord0 0 = ⟨8, by omega⟩ := by simp [ord0]
      have hord0_mid : ∀ j : Fin 8, ord0 ⟨1 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := fun j => by
        fin_cases j <;> simp [ord0]
      let xs : Fin 1 → Fin 13 := fun _ => v0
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
        precover_from_parts L (f := 1) (d := 8) (l := 0) (by omega) (by omega)
          c3 ord0 xs (fun a b _ => Subsingleton.elim a b)
          (fun _ => Finset.univ) (fun t => Fin.elim0 t) need_mid forbid_mid
          (fun i => by rw [Subsingleton.elim i ⟨0, by omega⟩, hfc]; dsimp only [need_mid]; split_ifs <;> omega)
          (fun t _ _ b hb => by
            rw [Subsingleton.elim t 0] at hb
            change c3 b = ord0 0 at hb; rw [hord0_0] at hb
            rcases h2blk8 b hb with h1 | h2
            · rw [h1]; exact (hP_disj v0 hv0_P).1
            · rw [h2]; exact (hP_disj v0 hv0_P).2)
          (fun j _ hnf b hb => by
            change c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ at hb; rw [hord0_mid j] at hb
            rw [h1blk4 j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
          (fun t => Fin.elim0 t)
          (fun t _ _ => by
            rw [Subsingleton.elim t 0]
            change (Finset.univ : Finset (Fin 1)).card + 0 ≤ ((L.filter fun e => e.card = 2 ∧ v0 ∈ e).filter fun e =>
              ∀ b, c3 b = ord0 0 → Disjoint e b.1).card
            rw [hord0_0]
            have hav := avail_L2_ge_2blk L hlin c3 v0 ⟨8, by omega⟩ b3a b3b h2blk8 (hP_disj v0 hv0_P).1 (hP_disj v0 hv0_P).2
            simp only [card_univ, Fintype.card_fin]; exact le_trans (by omega) hav)
          (fun t => Fin.elim0 t)
          io_mid
          (fun j i hnf => by
            change io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ v0 ∈ e).filter fun e =>
              ∀ b, c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card
            rw [hord0_mid j]
            have hnot : v0 ∉ (eL4.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
            have hjb4 : (eL4.symm j).1.card = 4 := (mem_filter.mp (eL4.symm j).2).2
            have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨j.1, by have := j.2; omega⟩ (eL4.symm j).1 (h1blk4 j) hnot
            dsimp only [io_mid]; refine le_trans ?_ hav; split_ifs <;> omega)
          (fun _ => Finset.univ) (fun _ u _ => mem_univ u)
          (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero]
            have hf1 : (Finset.univ.filter fun u : Fin 1 => i ∈ (Finset.univ : Finset (Fin 1))).card = 1 := by rw [Subsingleton.elim i 0]; simp
            have hsn : ∑ j : Fin 1, need_mid j = need_mid ⟨0, by omega⟩ := by simp
            have hsf : ∑ j : Fin 1, (forbid_mid j).card = d4 v0 := by rw [Fin.sum_univ_one]; exact hfc
            rw [hf1]; rw [hsn] at hdM; rw [hsf] at hDF; simp only [card_univ, Fintype.card_fin]
            dsimp only [need_mid, io_mid] at hdM ⊢; split_ifs at hdM ⊢ <;> omega)
      refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
        (fun v hv => ⟨0, by have : v ∈ P := mem_filter.mpr ⟨mem_univ v, hv⟩; rw [hv0_eq, mem_singleton] at this; exact this.symm⟩)
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ (fun i hi => absurd (Subsingleton.elim i 0) hi) (hno_over_fn N0)
      have hc := hN0_cov 0
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
      have hf1 : (Finset.univ.filter fun u : Fin 1 => (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1))).card = 1 := by simp
      rw [hf1] at hc; dsimp only [xs, need_mid] at hc ⊢; split_ifs at hc <;> omega
    · have hW0_0 : W0.card = 0 := by rw [hP_eq, card_union_of_disjoint hdisjW] at hPe hP1; omega
      have hP2 : P.card = 2 := by rw [hP_eq, card_union_of_disjoint hdisjW] at hPe hP1 ⊢; omega
      have hW1_2 : W1.card = 2 := by rw [hP_eq, card_union_of_disjoint hdisjW] at hP2; omega
      have hW1_eq_P : W1 = P := by rw [hP_eq, card_eq_zero.mp hW0_0, empty_union]
      have hc2_54 : 54 ≤ ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by omega
      obtain ⟨v0, v1, hv01, hP_pair⟩ := Finset.card_eq_two.mp hP2
      have hv0_P : v0 ∈ P := hP_pair ▸ mem_insert_self v0 {v1}
      have hv1_P : v1 ∈ P := hP_pair ▸ mem_insert_of_mem (mem_singleton_self v1)
      have hv0_d4 : d4 v0 = 1 := (mem_filter.mp (show v0 ∈ W1 from hW1_eq_P.symm ▸ hv0_P)).2
      have hv1_d4 : d4 v1 = 1 := (mem_filter.mp (show v1 ∈ W1 from hW1_eq_P.symm ▸ hv1_P)).2
      obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by change 0 < d4 v1; omega : 0 < (L.filter fun b => b.card = 4 ∧ v1 ∈ b).card)
      obtain ⟨hb1L, hb1_4, hv1_b1⟩ := mem_filter.mp hb1
      have hb1_L4 : b1 ∈ L4 := mem_filter.mpr ⟨hb1L, hb1_4⟩
      obtain ⟨bB, hbB_er, hbB_inter⟩ := exists_disj_or_other_L4 L hn4 hc2_54 b1 hb1_L4
      have hbB_L4 : bB ∈ L4 := (mem_erase.mp hbB_er).2
      have hbB_ne_b1 : bB ≠ b1 := (mem_erase.mp hbB_er).1
      have hv1_nbB : v1 ∉ bB := fun hm => by
        have h2 : 2 ≤ d4 v1 := by
          have hsub : ({b1, bB} : Finset Block13) ⊆ L.filter fun b => b.card = 4 ∧ v1 ∈ b := by
            intro a ha; rcases mem_insert.mp ha with rfl | ha
            · exact hb1
            · rw [mem_singleton.mp ha]; exact mem_filter.mpr ⟨(mem_filter.mp hbB_L4).1, (mem_filter.mp hbB_L4).2, hm⟩
          exact (by rw [card_pair hbB_ne_b1.symm] : 2 ≤ ({b1, bB} : Finset Block13).card).trans (card_le_card hsub)
        omega
      let idxB : Fin 8 := eL4 ⟨bB, hbB_L4⟩
      let p8 : Fin 8 ≃ Fin 8 := Equiv.swap ⟨0, by omega⟩ idxB
      let ord0 : Fin 9 ≃ Fin 9 :=
        { toFun := fun t => if h0 : t.1 = 0 then ⟨8, by omega⟩
            else ⟨(p8 ⟨t.1 - 1, by have := t.2; omega⟩).1, by have := (p8 ⟨t.1 - 1, by have := t.2; omega⟩).2; omega⟩
          invFun := fun t => if h8 : t.1 = 8 then ⟨0, by omega⟩
            else ⟨(p8.symm ⟨t.1, by have := t.2; omega⟩).1 + 1, by have := (p8.symm ⟨t.1, by have := t.2; omega⟩).2; omega⟩
          left_inv := fun t => by
            by_cases h0 : t.1 = 0
            · simp only [dif_pos h0]; exact Fin.ext h0.symm
            · simp only [dif_neg h0]
              have hlt8 : (p8 ⟨t.1 - 1, by have := t.2; omega⟩).1 ≠ 8 := by have := (p8 ⟨t.1 - 1, by have := t.2; omega⟩).2; omega
              simp only [dif_neg hlt8]; apply Fin.ext; dsimp only; simp [Equiv.symm_apply_apply]; omega
          right_inv := fun t => by
            by_cases h8 : t.1 = 8
            · simp only [dif_pos h8]; exact Fin.ext h8.symm
            · simp only [dif_neg h8]
              have hne0 : (p8.symm ⟨t.1, by have := t.2; omega⟩).1 + 1 ≠ 0 := by omega
              simp only [dif_neg hne0]; apply Fin.ext; dsimp only; simp [Equiv.apply_symm_apply] }
      have hord0_0 : ord0 ⟨0, by omega⟩ = ⟨8, by omega⟩ := by simp [ord0]
      have hord0_1 : ord0 ⟨1, by omega⟩ = ⟨idxB.1, by have := idxB.2; omega⟩ := by
        simp only [ord0, Equiv.coe_fn_mk, show (1 : ℕ) ≠ 0 by omega, dif_neg, not_false_eq_true, p8, Equiv.swap_apply_left]
      have hord0_mid : ∀ j : Fin 7, ord0 ⟨2 + j.1, by have := j.2; omega⟩ =
          ⟨(p8 ⟨1 + j.1, by have := j.2; omega⟩).1, by have := (p8 ⟨1 + j.1, by have := j.2; omega⟩).2; omega⟩ := fun j => by
        simp only [ord0, Equiv.coe_fn_mk, show 2 + j.1 ≠ 0 by omega, dif_neg, not_false_eq_true]
        congr 2; exact Fin.ext (by simp)
      have hmid_ne_bB : ∀ j : Fin 7, (eL4.symm (p8 ⟨1 + j.1, by have := j.2; omega⟩)).1 ≠ bB := fun j heq => by
        have h1 : p8 ⟨1 + j.1, by have := j.2; omega⟩ = idxB := by
          have : eL4.symm (p8 ⟨1 + j.1, by have := j.2; omega⟩) = ⟨bB, hbB_L4⟩ := Subtype.ext heq
          dsimp only [idxB]; rw [← this, Equiv.apply_symm_apply]
        have h3 := p8.injective (h1.trans (Equiv.swap_apply_left _ _).symm)
        have := congrArg (fun z : Fin 8 => z.1) h3; try dsimp only at this; omega
      let xs : Fin 2 → Fin 13 := fun i => if i.1 = 0 then v0 else v1
      have hxs_inj : Function.Injective xs := fun a b h => by fin_cases a <;> fin_cases b <;> simp [xs, hv01, hv01.symm] at h ⊢
      let A_first : Fin 2 → Finset (Fin 2) := fun t => if t.1 = 0 then Finset.univ else {1}
      let need_mid : Fin 2 → ℕ := fun _ => 4
      let forbid_mid : Fin 2 → Finset (Fin 7) := fun i =>
        Finset.univ.filter fun j : Fin 7 => xs i ∈ (eL4.symm (p8 ⟨1 + j.1, by have := j.2; omega⟩)).1
      let io_mid : Fin 2 → ℕ := fun i => if i.1 = 0 then 5 else 6
      have hfc : ∀ i : Fin 2, (forbid_mid i).card ≤ 1 := fun i => by
        have hd4i : d4 (xs i) = 1 := by fin_cases i <;> simp [xs, hv0_d4, hv1_d4]
        rw [← hd4i]
        refine Finset.card_le_card_of_injOn (fun j : Fin 7 => (eL4.symm (p8 ⟨1 + j.1, by have := j.2; omega⟩)).1)
          (fun j hj => mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp (eL4.symm _).2).1, (mem_filter.mp (eL4.symm _).2).2, (mem_filter.mp (mem_coe.mp hj)).2⟩))
          (fun a _ b _ h => by
            have h1 := p8.injective (eL4.symm.injective (Subtype.ext h))
            have h2 := congrArg (fun z : Fin 8 => z.1) h1; dsimp only at h2; exact Fin.ext (by omega))
      obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
        precover_from_parts L (f := 2) (d := 7) (l := 0) (by omega) (by omega)
          c3 ord0 xs hxs_inj A_first (fun t => Fin.elim0 t) need_mid forbid_mid
          (fun i => by have := hfc i; dsimp only [need_mid]; omega)
          (fun t i hi b hb => by
            fin_cases t
            · change c3 b = ord0 ⟨0, by omega⟩ at hb; rw [hord0_0] at hb
              have hxiP : xs i ∈ P := by fin_cases i <;> simp [xs, hv0_P, hv1_P]
              rcases h2blk8 b hb with h1 | h2
              · rw [h1]; exact (hP_disj _ hxiP).1
              · rw [h2]; exact (hP_disj _ hxiP).2
            · have hi1 : i = 1 := by simp [A_first] at hi; exact hi
              subst hi1
              change c3 b = ord0 ⟨1, by omega⟩ at hb; rw [hord0_1] at hb
              have hbe := h1blk4 idxB b hb
              have hbi : (eL4.symm idxB).1 = bB := congrArg Subtype.val (eL4.symm_apply_apply ⟨bB, hbB_L4⟩)
              rw [hbe, hbi]; exact hv1_nbB)
          (fun j i hnf b hb => by
            change c3 b = ord0 ⟨2 + j.1, by have := j.2; omega⟩ at hb; rw [hord0_mid j] at hb
            rw [h1blk4 (p8 ⟨1 + j.1, by have := j.2; omega⟩) b hb]
            exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
          (fun t => Fin.elim0 t)
          (fun t i hi => by
            fin_cases t
            · change (A_first 0).card + 0 ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
                ∀ b, c3 b = ord0 ⟨0, by omega⟩ → Disjoint e b.1).card
              rw [hord0_0]
              have hxiP : xs i ∈ P := by fin_cases i <;> simp [xs, hv0_P, hv1_P]
              have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i); change _ + 3 * d4 (xs i) + _ = 12 at h12
              have hd4i : d4 (xs i) = 1 := by fin_cases i <;> simp [xs, hv0_d4, hv1_d4]
              have hd3i := hP_d3 (xs i) hxiP; rw [hd4i, hd3i] at h12
              have hav := avail_L2_ge_2blk L hlin c3 (xs i) ⟨8, by omega⟩ b3a b3b h2blk8 (hP_disj _ hxiP).1 (hP_disj _ hxiP).2
              have hA0 : (A_first 0).card = 2 := by simp [A_first]
              rw [hA0]; exact le_trans (by omega) hav
            · have hi1 : i = 1 := by simp [A_first] at hi; exact hi
              subst hi1
              change (A_first 1).card + 1 ≤ ((L.filter fun e => e.card = 2 ∧ v1 ∈ e).filter fun e =>
                ∀ b, c3 b = ord0 ⟨1, by omega⟩ → Disjoint e b.1).card
              rw [hord0_1]
              have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v1; change _ + 3 * d4 v1 + _ = 12 at h12
              have hd3i := hP_d3 v1 hv1_P; rw [hv1_d4, hd3i] at h12
              have hbi : (eL4.symm idxB).1 = bB := congrArg Subtype.val (eL4.symm_apply_apply ⟨bB, hbB_L4⟩)
              have hbB4 : bB.card = 4 := (mem_filter.mp hbB_L4).2
              have hav := avail_L2_ge_1blk L hlin c3 v1 ⟨idxB.1, by have := idxB.2; omega⟩ bB (fun b hb => (h1blk4 idxB b hb).trans hbi) hv1_nbB
              have hA1 : (A_first 1).card = 1 := by simp [A_first]
              rw [hA1]; exact le_trans (by omega) hav)
          (fun t => Fin.elim0 t)
          io_mid
          (fun j i hnf => by
            change io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
              ∀ b, c3 b = ord0 ⟨2 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card
            rw [hord0_mid j]
            set p := p8 ⟨1 + j.1, by have := j.2; omega⟩
            have hnot : xs i ∉ (eL4.symm p).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
            have hjb4 : (eL4.symm p).1.card = 4 := (mem_filter.mp (eL4.symm p).2).2
            rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
            · dsimp only [xs, io_mid]; simp only [Fin.val_zero, ↓reduceIte] at hnot ⊢
              have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v0; change _ + 3 * d4 v0 + _ = 12 at h12
              have hd3i := hP_d3 v0 hv0_P; rw [hv0_d4, hd3i] at h12
              have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨p.1, by have := p.2; omega⟩ (eL4.symm p).1 (h1blk4 p) hnot
              exact le_trans (by omega) hav
            · dsimp only [xs, io_mid]; simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hnot ⊢
              have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v1; change _ + 3 * d4 v1 + _ = 12 at h12
              have hd3i := hP_d3 v1 hv1_P; rw [hv1_d4, hd3i] at h12
              have hne_b1 : (eL4.symm p).1 ≠ b1 := fun heq => hnot (heq ▸ hv1_b1)
              have hne_bB : (eL4.symm p).1 ≠ bB := hmid_ne_bB j
              have hint := hbB_inter (eL4.symm p).1 (mem_erase.mpr ⟨hne_b1, (eL4.symm p).2⟩) hne_bB
              have hav := avail_L2_ge_1blk_inter L hlin c3 v1 ⟨p.1, by have := p.2; omega⟩ (eL4.symm p).1 b1 (h1blk4 p) hnot hb1L (by omega) hv1_b1 hint
              exact le_trans (by omega) hav)
          (fun _ => Finset.univ) (fun _ u _ => mem_univ u)
          (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero]
            have hsn : ∑ j : Fin 2, need_mid j = 8 := by simp [need_mid]
            have hsf : ∑ j : Fin 2, (forbid_mid j).card ≤ 2 := by rw [Fin.sum_univ_two]; have := hfc 0; have := hfc 1; omega
            have hD_s1 : s = 1 → D ≤ M := fun h => by rw [h, one_mul] at hDsM; exact hDsM
            rw [hsn] at hdM; simp only [card_univ, Fintype.card_fin]
            have hf0 : (Finset.univ.filter fun u : Fin 2 => (0 : Fin 2) ∈ A_first u).card = 1 := by
              rw [Finset.card_filter, Fin.sum_univ_two]; simp [A_first]
            have hf1 : (Finset.univ.filter fun u : Fin 2 => (1 : Fin 2) ∈ A_first u).card = 2 := by
              rw [Finset.card_filter, Fin.sum_univ_two]; simp [A_first]
            rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
            · rw [hf0]; dsimp only [need_mid, io_mid]; simp only [Fin.val_zero, ↓reduceIte]; omega
            · rw [hf1]; dsimp only [need_mid, io_mid]; simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]; omega)
      refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
        (fun v hv => by
          have hm : v ∈ ({v0, v1} : Finset (Fin 13)) := by rw [← hP_pair]; exact mem_filter.mpr ⟨mem_univ v, by convert hv⟩
          rw [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩)
        N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_ (hno_over_fn N0)
      · have hc := hN0_cov 0
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
        have hf0 : (Finset.univ.filter fun u : Fin 2 => (0 : Fin 2) ∈ A_first u).card = 1 := by
          rw [Finset.card_filter, Fin.sum_univ_two]; simp [A_first]
        rw [hf0] at hc; simp only [xs, need_mid, Fin.val_zero, ↓reduceIte] at hc ⊢
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v0; change _ + 3 * d4 v0 + _ = 12 at h12
        have hd3i := hP_d3 v0 hv0_P; rw [hv0_d4, hd3i] at h12; omega
      · intro i hi
        have hi1 : i = 1 := by fin_cases i; exact absurd rfl hi; rfl
        subst hi1
        have hc := hN0_cov 1
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
        have hf1 : (Finset.univ.filter fun u : Fin 2 => (1 : Fin 2) ∈ A_first u).card = 2 := by
          rw [Finset.card_filter, Fin.sum_univ_two]; simp [A_first]
        rw [hf1] at hc; simp only [xs, need_mid, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hc ⊢
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v1; change _ + 3 * d4 v1 + _ = 12 at h12
        have hd3i := hP_d3 v1 hv1_P; rw [hv1_d4, hd3i] at h12; omega

/- ## Case 2 Parameterized Explicit-Schedule Helpers -/

set_option maxHeartbeats 1200000 in
private lemma close_case2_w1_2_sched (L : Finset Block13)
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
    (b3a b4s : Block13) (hb3a_c : b3a.card = 3)
    (eR : ↑((L.filter fun b => b.card = 4).erase b4s) ≃ Fin 7)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 9)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h1blkR : ∀ j : Fin 7, ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1)
    (hc3_R : ∀ a, ∀ j : Fin 7, a.1 = (eR.symm j).1 →
      c3 a = ⟨j.1, by have := j.2; omega⟩)
    (h1blk7 : ∀ b, c3 b = ⟨7, by omega⟩ → b.1 = b3a)
    (S : Finset (Fin 13)) (hSc : S.card ≤ 4)
    (hS : ∀ w : Fin 13, mkD4 L w ≤ 2 → w ∉ S →
      mkD3 L w = 0)
    (v0 v1 : Fin 13) (hv01 : v0 ≠ v1)
    (hP_pair : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1) = {v0, v1})
    (hv0_d4 : mkD4 L v0 = 1)
    (hv1_d4 : mkD4 L v1 = 1)
    (hv0_nb3a : v0 ∉ b3a) (hv1_nb3a : v1 ∉ b3a)
    (d30 d31 : ℕ)
    (hd30 : mkD3 L v0 = d30)
    (hd31 : mkD3 L v1 = d31)
    (hd30_le : d30 ≤ 1) (hd31_le : d31 ≤ 1)
    (b1 : Block13) (hb1_L4 : b1 ∈ L.filter fun b => b.card = 4) (hv1_b1 : v1 ∈ b1)
    (bB : Block13) (hbB_rem : bB ∈ (L.filter fun b => b.card = 4).erase b4s)
    (hbB_inter : ∀ a ∈ (L.filter fun b => b.card = 4).erase b4s, a ≠ b1 → a ≠ bB → (a ∩ b1).Nonempty)
    (idxB : Fin 7) (hidxB : (eR.symm idxB).1 = bB)
    (ord : Fin 9 ≃ Fin 9)
    (hord_0 : ord 0 = ⟨7, by omega⟩)
    (hord_1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩)
    (hord_8 : ord 8 = ⟨8, by omega⟩)
    (forbid : Fin 2 → Finset (Fin 9))
    (A_idx : Fin 9 → Finset (Fin 2))
    (hA8 : A_idx 8 = ∅)
    (hforb_no8 : ∀ i : Fin 2, (8 : Fin 9) ∉ forbid i)
    (hforb_lt8 : ∀ t : Fin 9, ∀ i : Fin 2, t.1 < 8 →
      ((∃ b, c3 b = ord t ∧ (if i.1 = 0 then v0 else v1) ∈ b.1) ↔ t ∈ forbid i))
    (hA_disj : ∀ t : Fin 9, ∀ i ∈ A_idx t, t ∉ forbid i)
    (hcnt : ∀ i : Fin 2, (if i.1 = 0 then 5 - 2 * d30 else 6 - 2 * d31) ≤
      (Finset.univ.filter fun t : Fin 9 => i ∈ A_idx t).card)
    (hcap : ∀ t : Fin 9, ∀ i ∈ A_idx t,
      (A_idx t).card + min (Finset.univ.filter fun t' : Fin 9 => t'.1 < t.1 ∧ t' ∉ forbid i).card
        ((if i.1 = 0 then 5 - 2 * d30 else 6 - 2 * d31) - 1) ≤
      (if t.1 = 0 then 6 else if t.1 = 1 then 5 else if i.1 = 0 then 5 else 6) -
        2 * (if i.1 = 0 then d30 else d31)) : False := by
  dsimp only [mkD4, mkD3] at hv0_d4 hv1_d4 hd30 hd31 hP_pair hS
  let xs : Fin 2 → Fin 13 := fun i => if i.1 = 0 then v0 else v1
  have hxs_inj : Function.Injective xs := fun a b h => by fin_cases a <;> fin_cases b <;> simp [xs, hv01, hv01.symm] at h ⊢
  let need_i : Fin 2 → ℕ := fun i => if i.1 = 0 then 5 - 2 * d30 else 6 - 2 * d31
  let io : Fin 9 → Fin 2 → ℕ := fun t i =>
    (if t.1 = 0 then 6 else if t.1 = 1 then 5 else if i.1 = 0 then 5 else 6) -
      2 * (if i.1 = 0 then d30 else d31)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
    exists_explicit_precover L c3 ord xs hxs_inj need_i A_idx forbid io
      (fun t i hi b hb hmem => by
        have ht8 : t.1 < 8 := by
          have hne8 : t ≠ 8 := fun h => by rw [h, hA8] at hi; exact notMem_empty i hi
          have := t.2; by_contra hge; exact hne8 (Fin.ext (by simp; omega))
        exact hA_disj t i hi ((hforb_lt8 t i ht8).mp ⟨b, hb, hmem⟩))
      (fun t i hav hmem => by
        have ht8 : t.1 < 8 := by
          have hne8 : t ≠ 8 := fun h => hforb_no8 i (h ▸ hmem)
          have := t.2; by_contra hge; exact hne8 (Fin.ext (by simp; omega))
        obtain ⟨b, hb, hxb⟩ := (hforb_lt8 t i ht8).mpr hmem
        exact hav b hb hxb)
      hcnt
      (fun t i hi => by
        have ht8 : t.1 < 8 := by
          have hne8 : t ≠ 8 := fun h => by rw [h, hA8] at hi; exact notMem_empty i hi
          have := t.2; by_contra hge; exact hne8 (Fin.ext (by simp; omega))
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        have hd4i : (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card = 1 := by fin_cases i <;> simp [xs, hv0_d4, hv1_d4]
        have hd3i : (L.filter fun b => b.card = 3 ∧ xs i ∈ b).card = if i.1 = 0 then d30 else d31 := by
          fin_cases i <;> simp [xs, hd30, hd31]
        rw [hd4i, hd3i] at h12
        by_cases ht0 : t = 0
        · subst ht0; rw [hord_0]
          have hnb : xs i ∉ b3a := by fin_cases i <;> simp [xs, hv0_nb3a, hv1_nb3a]
          have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨7, by omega⟩ b3a h1blk7 hnb
          dsimp only [io]; rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;> (simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at h12 hd3i ⊢; omega)
        · have hlt7 : (ord t).1 < 7 := by
            have hne7 : ord t ≠ ⟨7, by omega⟩ := fun h => ht0 (ord.injective (h.trans hord_0.symm))
            have hne8 : ord t ≠ ⟨8, by omega⟩ := fun h => by have := congrArg (fun z : Fin 9 => z.1) (ord.injective (h.trans hord_8.symm)); simp at this; omega
            have := (ord t).2; by_contra hge
            by_cases h7 : (ord t).1 = 7
            · exact hne7 (Fin.ext h7)
            · exact hne8 (Fin.ext (by simp; omega))
          let j7 : Fin 7 := ⟨(ord t).1, hlt7⟩
          have hord_eq : ord t = ⟨j7.1, by have := j7.2; omega⟩ := Fin.ext rfl
          rw [hord_eq]
          have hmemL4 : (eR.symm j7).1 ∈ L.filter fun b => b.card = 4 := (mem_erase.mp (eR.symm j7).2).2
          have hjb4 : (eR.symm j7).1.card = 4 := (mem_filter.mp hmemL4).2
          have hnot : xs i ∉ (eR.symm j7).1 := fun hm => by
            have hmemL3 : (eR.symm j7).1 ∈ L.filter fun b => 3 ≤ b.card :=
              mem_filter.mpr ⟨(mem_filter.mp hmemL4).1, by omega⟩
            have hcb : c3 ⟨(eR.symm j7).1, hmemL3⟩ = ord t := by
              rw [hc3_R ⟨(eR.symm j7).1, hmemL3⟩ j7 rfl, hord_eq]
            exact hA_disj t i hi ((hforb_lt8 t i ht8).mp ⟨⟨(eR.symm j7).1, hmemL3⟩, hcb, hm⟩)
          by_cases ht1 : t = 1
          · subst ht1
            have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j7.1, by have := j7.2; omega⟩ (eR.symm j7).1 (h1blkR j7) hnot
            dsimp only [io]; rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;> (simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at h12 hd3i ⊢; omega)
          · rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
            · have hav := avail_L2_ge_1blk L hlin c3 (xs 0) ⟨j7.1, by have := j7.2; omega⟩ (eR.symm j7).1 (h1blkR j7) hnot
              dsimp only [io]; simp only [Fin.val_zero, ↓reduceIte] at h12 hd3i ⊢
              have ht0' : t.1 ≠ 0 := fun h => ht0 (Fin.ext h)
              have ht1' : t.1 ≠ 1 := fun h => ht1 (Fin.ext h)
              simp only [ht0', ht1', ↓reduceIte]; omega
            · have hne_b1 : (eR.symm j7).1 ≠ b1 := fun h => hnot (by simp [xs, h, hv1_b1])
              have hne_bB : (eR.symm j7).1 ≠ bB := fun h => by
                have hj_eq : j7 = idxB := eR.symm.injective (Subtype.ext (h.trans hidxB.symm))
                have ho_eq : ord t = ord 1 := by rw [hord_eq, hord_1]; exact Fin.ext (congrArg (fun z : Fin 7 => z.1) hj_eq)
                exact ht1 (ord.injective ho_eq)
              have hint := hbB_inter (eR.symm j7).1 (eR.symm j7).2 hne_b1 hne_bB
              have hav := avail_L2_ge_1blk_inter L hlin c3 (xs 1) ⟨j7.1, by have := j7.2; omega⟩ (eR.symm j7).1 b1
                (h1blkR j7) hnot (mem_filter.mp hb1_L4).1 (by have := (mem_filter.mp hb1_L4).2; omega) (by simp [xs, hv1_b1]) hint
              dsimp only [io]; simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at h12 hd3i ⊢
              have ht0' : t.1 ≠ 0 := fun h => ht0 (Fin.ext h)
              have ht1' : t.1 ≠ 1 := fun h => ht1 (Fin.ext h)
              simp only [ht0', ht1', ↓reduceIte]; omega)
      hcap
  refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
    (fun v hv => by
      have hm : v ∈ ({v0, v1} : Finset (Fin 13)) := by rw [← hP_pair]; exact mem_filter.mpr ⟨mem_univ v, by convert hv⟩
      rw [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩)
    N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
    (n4_8_k9_no_over L hsize hlin hcov hb4 hn4 c3 hc3 S hSc hS N0)
  · have hc := hN0_cov ⟨0, by omega⟩; simp only [xs, need_i, Fin.val_zero, ↓reduceIte] at hc ⊢
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v0; rw [hv0_d4, hd30] at h12; omega
  · intro i hi
    have hi1 : i = 1 := by fin_cases i; exact absurd rfl hi; rfl
    subst hi1
    have hc := hN0_cov 1; simp only [xs, need_i, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at hc ⊢
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v1; rw [hv1_d4, hd31] at h12; omega


private lemma close_w1_2_cfg_1_2 (L : Finset Block13)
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
    (b3a b4s : Block13) (hb3a_c : b3a.card = 3)
    (eR : ↑((L.filter fun b => b.card = 4).erase b4s) ≃ Fin 7)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 9)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h1blkR : ∀ j : Fin 7, ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1)
    (hc3_R : ∀ a, ∀ j : Fin 7, a.1 = (eR.symm j).1 →
      c3 a = ⟨j.1, by have := j.2; omega⟩)
    (h1blk7 : ∀ b, c3 b = ⟨7, by omega⟩ → b.1 = b3a)
    (S : Finset (Fin 13)) (hSc : S.card ≤ 4)
    (hS : ∀ w : Fin 13, mkD4 L w ≤ 2 → w ∉ S →
      mkD3 L w = 0)
    (v0 v1 : Fin 13) (hv01 : v0 ≠ v1)
    (hP_pair : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1) = {v0, v1})
    (hv0_d4 : mkD4 L v0 = 1)
    (hv1_d4 : mkD4 L v1 = 1)
    (hv0_nb3a : v0 ∉ b3a) (hv1_nb3a : v1 ∉ b3a)
    (d30 d31 : ℕ)
    (hd30 : mkD3 L v0 = d30)
    (hd31 : mkD3 L v1 = d31)
    (hd3_ord : d30 ≤ d31) (hd31_le : d31 ≤ 1)
    (b1 : Block13) (hb1_L4 : b1 ∈ L.filter fun b => b.card = 4) (hv1_b1 : v1 ∈ b1)
    (bB : Block13) (hbB_rem : bB ∈ (L.filter fun b => b.card = 4).erase b4s)
    (hbB_inter : ∀ a ∈ (L.filter fun b => b.card = 4).erase b4s, a ≠ b1 → a ≠ bB → (a ∩ b1).Nonempty)
    (idxB : Fin 7) (hidxB : (eR.symm idxB).1 = bB)
    (ord : Fin 9 ≃ Fin 9)
    (hord_0 : ord 0 = ⟨7, by omega⟩)
    (hord_1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩)
    (hord_8 : ord 8 = ⟨8, by omega⟩)
    (hforb_lt8 : ∀ t : Fin 9, ∀ i : Fin 2, t.1 < 8 →
      ((∃ b, c3 b = ord t ∧ (if i.1 = 0 then v0 else v1) ∈ b.1) ↔
        t ∈ (fun i : Fin 2 => if i.1 = 0 then ({1} : Finset (Fin 9)) else ({2} : Finset (Fin 9))) i)) : False := by
  rcases (show (d30 = 0 ∧ d31 = 0) ∨ (d30 = 0 ∧ d31 = 1) ∨ (d30 = 1 ∧ d31 = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 0 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({1} : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({1} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({0, 1} : Finset (Fin 2))
          | 4 => ({0, 1} : Finset (Fin 2))
          | 5 => ({0} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({1} : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({1} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({0} : Finset (Fin 2))
          | 4 => ({0} : Finset (Fin 2))
          | 5 => ({0} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 1 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({1} : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({1} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({0} : Finset (Fin 2))
          | 4 => ({1} : Finset (Fin 2))
          | 5 => ({1} : Finset (Fin 2))
          | 6 => (∅ : Finset (Fin 2))
          | 7 => (∅ : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)


private lemma close_w1_2_cfg_2_2 (L : Finset Block13)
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
    (b3a b4s : Block13) (hb3a_c : b3a.card = 3)
    (eR : ↑((L.filter fun b => b.card = 4).erase b4s) ≃ Fin 7)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 9)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h1blkR : ∀ j : Fin 7, ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1)
    (hc3_R : ∀ a, ∀ j : Fin 7, a.1 = (eR.symm j).1 →
      c3 a = ⟨j.1, by have := j.2; omega⟩)
    (h1blk7 : ∀ b, c3 b = ⟨7, by omega⟩ → b.1 = b3a)
    (S : Finset (Fin 13)) (hSc : S.card ≤ 4)
    (hS : ∀ w : Fin 13, mkD4 L w ≤ 2 → w ∉ S →
      mkD3 L w = 0)
    (v0 v1 : Fin 13) (hv01 : v0 ≠ v1)
    (hP_pair : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1) = {v0, v1})
    (hv0_d4 : mkD4 L v0 = 1)
    (hv1_d4 : mkD4 L v1 = 1)
    (hv0_nb3a : v0 ∉ b3a) (hv1_nb3a : v1 ∉ b3a)
    (d30 d31 : ℕ)
    (hd30 : mkD3 L v0 = d30)
    (hd31 : mkD3 L v1 = d31)
    (hd3_ord : d30 ≤ d31) (hd31_le : d31 ≤ 1)
    (b1 : Block13) (hb1_L4 : b1 ∈ L.filter fun b => b.card = 4) (hv1_b1 : v1 ∈ b1)
    (bB : Block13) (hbB_rem : bB ∈ (L.filter fun b => b.card = 4).erase b4s)
    (hbB_inter : ∀ a ∈ (L.filter fun b => b.card = 4).erase b4s, a ≠ b1 → a ≠ bB → (a ∩ b1).Nonempty)
    (idxB : Fin 7) (hidxB : (eR.symm idxB).1 = bB)
    (ord : Fin 9 ≃ Fin 9)
    (hord_0 : ord 0 = ⟨7, by omega⟩)
    (hord_1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩)
    (hord_8 : ord 8 = ⟨8, by omega⟩)
    (hforb_lt8 : ∀ t : Fin 9, ∀ i : Fin 2, t.1 < 8 →
      ((∃ b, c3 b = ord t ∧ (if i.1 = 0 then v0 else v1) ∈ b.1) ↔
        t ∈ (fun i : Fin 2 => if i.1 = 0 then ({2} : Finset (Fin 9)) else ({2} : Finset (Fin 9))) i)) : False := by
  rcases (show (d30 = 0 ∧ d31 = 0) ∨ (d30 = 0 ∧ d31 = 1) ∨ (d30 = 1 ∧ d31 = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 0 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({2} : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0, 1} : Finset (Fin 2))
          | 2 => (∅ : Finset (Fin 2))
          | 3 => ({0, 1} : Finset (Fin 2))
          | 4 => ({0, 1} : Finset (Fin 2))
          | 5 => ({0} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({2} : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0, 1} : Finset (Fin 2))
          | 2 => (∅ : Finset (Fin 2))
          | 3 => ({0} : Finset (Fin 2))
          | 4 => ({0} : Finset (Fin 2))
          | 5 => ({0} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 1 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({2} : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0} : Finset (Fin 2))
          | 2 => (∅ : Finset (Fin 2))
          | 3 => ({0} : Finset (Fin 2))
          | 4 => ({1} : Finset (Fin 2))
          | 5 => ({1} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => (∅ : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)


private lemma close_w1_2_cfg_3_2 (L : Finset Block13)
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
    (b3a b4s : Block13) (hb3a_c : b3a.card = 3)
    (eR : ↑((L.filter fun b => b.card = 4).erase b4s) ≃ Fin 7)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 9)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h1blkR : ∀ j : Fin 7, ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1)
    (hc3_R : ∀ a, ∀ j : Fin 7, a.1 = (eR.symm j).1 →
      c3 a = ⟨j.1, by have := j.2; omega⟩)
    (h1blk7 : ∀ b, c3 b = ⟨7, by omega⟩ → b.1 = b3a)
    (S : Finset (Fin 13)) (hSc : S.card ≤ 4)
    (hS : ∀ w : Fin 13, mkD4 L w ≤ 2 → w ∉ S →
      mkD3 L w = 0)
    (v0 v1 : Fin 13) (hv01 : v0 ≠ v1)
    (hP_pair : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1) = {v0, v1})
    (hv0_d4 : mkD4 L v0 = 1)
    (hv1_d4 : mkD4 L v1 = 1)
    (hv0_nb3a : v0 ∉ b3a) (hv1_nb3a : v1 ∉ b3a)
    (d30 d31 : ℕ)
    (hd30 : mkD3 L v0 = d30)
    (hd31 : mkD3 L v1 = d31)
    (hd3_ord : d30 ≤ d31) (hd31_le : d31 ≤ 1)
    (b1 : Block13) (hb1_L4 : b1 ∈ L.filter fun b => b.card = 4) (hv1_b1 : v1 ∈ b1)
    (bB : Block13) (hbB_rem : bB ∈ (L.filter fun b => b.card = 4).erase b4s)
    (hbB_inter : ∀ a ∈ (L.filter fun b => b.card = 4).erase b4s, a ≠ b1 → a ≠ bB → (a ∩ b1).Nonempty)
    (idxB : Fin 7) (hidxB : (eR.symm idxB).1 = bB)
    (ord : Fin 9 ≃ Fin 9)
    (hord_0 : ord 0 = ⟨7, by omega⟩)
    (hord_1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩)
    (hord_8 : ord 8 = ⟨8, by omega⟩)
    (hforb_lt8 : ∀ t : Fin 9, ∀ i : Fin 2, t.1 < 8 →
      ((∃ b, c3 b = ord t ∧ (if i.1 = 0 then v0 else v1) ∈ b.1) ↔
        t ∈ (fun i : Fin 2 => if i.1 = 0 then ({3} : Finset (Fin 9)) else ({2} : Finset (Fin 9))) i)) : False := by
  rcases (show (d30 = 0 ∧ d31 = 0) ∨ (d30 = 0 ∧ d31 = 1) ∨ (d30 = 1 ∧ d31 = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 0 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({3} : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0, 1} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({1} : Finset (Fin 2))
          | 4 => ({0, 1} : Finset (Fin 2))
          | 5 => ({0} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({3} : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({1} : Finset (Fin 2))
          | 4 => ({0} : Finset (Fin 2))
          | 5 => ({0} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 1 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({3} : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({1} : Finset (Fin 2))
          | 4 => ({1} : Finset (Fin 2))
          | 5 => ({1} : Finset (Fin 2))
          | 6 => (∅ : Finset (Fin 2))
          | 7 => (∅ : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)


private lemma close_w1_2_cfg_0_2 (L : Finset Block13)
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
    (b3a b4s : Block13) (hb3a_c : b3a.card = 3)
    (eR : ↑((L.filter fun b => b.card = 4).erase b4s) ≃ Fin 7)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 9)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h1blkR : ∀ j : Fin 7, ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1)
    (hc3_R : ∀ a, ∀ j : Fin 7, a.1 = (eR.symm j).1 →
      c3 a = ⟨j.1, by have := j.2; omega⟩)
    (h1blk7 : ∀ b, c3 b = ⟨7, by omega⟩ → b.1 = b3a)
    (S : Finset (Fin 13)) (hSc : S.card ≤ 4)
    (hS : ∀ w : Fin 13, mkD4 L w ≤ 2 → w ∉ S →
      mkD3 L w = 0)
    (v0 v1 : Fin 13) (hv01 : v0 ≠ v1)
    (hP_pair : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1) = {v0, v1})
    (hv0_d4 : mkD4 L v0 = 1)
    (hv1_d4 : mkD4 L v1 = 1)
    (hv0_nb3a : v0 ∉ b3a) (hv1_nb3a : v1 ∉ b3a)
    (d30 d31 : ℕ)
    (hd30 : mkD3 L v0 = d30)
    (hd31 : mkD3 L v1 = d31)
    (hd3_ord : d30 ≤ d31) (hd31_le : d31 ≤ 1)
    (b1 : Block13) (hb1_L4 : b1 ∈ L.filter fun b => b.card = 4) (hv1_b1 : v1 ∈ b1)
    (bB : Block13) (hbB_rem : bB ∈ (L.filter fun b => b.card = 4).erase b4s)
    (hbB_inter : ∀ a ∈ (L.filter fun b => b.card = 4).erase b4s, a ≠ b1 → a ≠ bB → (a ∩ b1).Nonempty)
    (idxB : Fin 7) (hidxB : (eR.symm idxB).1 = bB)
    (ord : Fin 9 ≃ Fin 9)
    (hord_0 : ord 0 = ⟨7, by omega⟩)
    (hord_1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩)
    (hord_8 : ord 8 = ⟨8, by omega⟩)
    (hforb_lt8 : ∀ t : Fin 9, ∀ i : Fin 2, t.1 < 8 →
      ((∃ b, c3 b = ord t ∧ (if i.1 = 0 then v0 else v1) ∈ b.1) ↔
        t ∈ (fun i : Fin 2 => if i.1 = 0 then (∅ : Finset (Fin 9)) else ({2} : Finset (Fin 9))) i)) : False := by
  rcases (show (d30 = 0 ∧ d31 = 0) ∨ (d30 = 0 ∧ d31 = 1) ∨ (d30 = 1 ∧ d31 = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 0 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then (∅ : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0, 1} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({0, 1} : Finset (Fin 2))
          | 4 => ({0} : Finset (Fin 2))
          | 5 => ({1} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then (∅ : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({0} : Finset (Fin 2))
          | 4 => ({0} : Finset (Fin 2))
          | 5 => ({1} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 1 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then (∅ : Finset (Fin 9)) else ({2} : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({1} : Finset (Fin 2))
          | 4 => ({1} : Finset (Fin 2))
          | 5 => ({1} : Finset (Fin 2))
          | 6 => (∅ : Finset (Fin 2))
          | 7 => (∅ : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)


private lemma close_w1_2_cfg_1_0 (L : Finset Block13)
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
    (b3a b4s : Block13) (hb3a_c : b3a.card = 3)
    (eR : ↑((L.filter fun b => b.card = 4).erase b4s) ≃ Fin 7)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 9)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h1blkR : ∀ j : Fin 7, ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1)
    (hc3_R : ∀ a, ∀ j : Fin 7, a.1 = (eR.symm j).1 →
      c3 a = ⟨j.1, by have := j.2; omega⟩)
    (h1blk7 : ∀ b, c3 b = ⟨7, by omega⟩ → b.1 = b3a)
    (S : Finset (Fin 13)) (hSc : S.card ≤ 4)
    (hS : ∀ w : Fin 13, mkD4 L w ≤ 2 → w ∉ S →
      mkD3 L w = 0)
    (v0 v1 : Fin 13) (hv01 : v0 ≠ v1)
    (hP_pair : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1) = {v0, v1})
    (hv0_d4 : mkD4 L v0 = 1)
    (hv1_d4 : mkD4 L v1 = 1)
    (hv0_nb3a : v0 ∉ b3a) (hv1_nb3a : v1 ∉ b3a)
    (d30 d31 : ℕ)
    (hd30 : mkD3 L v0 = d30)
    (hd31 : mkD3 L v1 = d31)
    (hd3_ord : d30 ≤ d31) (hd31_le : d31 ≤ 1)
    (b1 : Block13) (hb1_L4 : b1 ∈ L.filter fun b => b.card = 4) (hv1_b1 : v1 ∈ b1)
    (bB : Block13) (hbB_rem : bB ∈ (L.filter fun b => b.card = 4).erase b4s)
    (hbB_inter : ∀ a ∈ (L.filter fun b => b.card = 4).erase b4s, a ≠ b1 → a ≠ bB → (a ∩ b1).Nonempty)
    (idxB : Fin 7) (hidxB : (eR.symm idxB).1 = bB)
    (ord : Fin 9 ≃ Fin 9)
    (hord_0 : ord 0 = ⟨7, by omega⟩)
    (hord_1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩)
    (hord_8 : ord 8 = ⟨8, by omega⟩)
    (hforb_lt8 : ∀ t : Fin 9, ∀ i : Fin 2, t.1 < 8 →
      ((∃ b, c3 b = ord t ∧ (if i.1 = 0 then v0 else v1) ∈ b.1) ↔
        t ∈ (fun i : Fin 2 => if i.1 = 0 then ({1} : Finset (Fin 9)) else (∅ : Finset (Fin 9))) i)) : False := by
  rcases (show (d30 = 0 ∧ d31 = 0) ∨ (d30 = 0 ∧ d31 = 1) ∨ (d30 = 1 ∧ d31 = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 0 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({1} : Finset (Fin 9)) else (∅ : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({1} : Finset (Fin 2))
          | 2 => ({0, 1} : Finset (Fin 2))
          | 3 => ({0, 1} : Finset (Fin 2))
          | 4 => ({0} : Finset (Fin 2))
          | 5 => ({0} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({1} : Finset (Fin 9)) else (∅ : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({1} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({0} : Finset (Fin 2))
          | 4 => ({0} : Finset (Fin 2))
          | 5 => ({0} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 1 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({1} : Finset (Fin 9)) else (∅ : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({1} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({0} : Finset (Fin 2))
          | 4 => ({1} : Finset (Fin 2))
          | 5 => ({1} : Finset (Fin 2))
          | 6 => (∅ : Finset (Fin 2))
          | 7 => (∅ : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)


private lemma close_w1_2_cfg_2_0 (L : Finset Block13)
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
    (b3a b4s : Block13) (hb3a_c : b3a.card = 3)
    (eR : ↑((L.filter fun b => b.card = 4).erase b4s) ≃ Fin 7)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 9)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h1blkR : ∀ j : Fin 7, ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1)
    (hc3_R : ∀ a, ∀ j : Fin 7, a.1 = (eR.symm j).1 →
      c3 a = ⟨j.1, by have := j.2; omega⟩)
    (h1blk7 : ∀ b, c3 b = ⟨7, by omega⟩ → b.1 = b3a)
    (S : Finset (Fin 13)) (hSc : S.card ≤ 4)
    (hS : ∀ w : Fin 13, mkD4 L w ≤ 2 → w ∉ S →
      mkD3 L w = 0)
    (v0 v1 : Fin 13) (hv01 : v0 ≠ v1)
    (hP_pair : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1) = {v0, v1})
    (hv0_d4 : mkD4 L v0 = 1)
    (hv1_d4 : mkD4 L v1 = 1)
    (hv0_nb3a : v0 ∉ b3a) (hv1_nb3a : v1 ∉ b3a)
    (d30 d31 : ℕ)
    (hd30 : mkD3 L v0 = d30)
    (hd31 : mkD3 L v1 = d31)
    (hd3_ord : d30 ≤ d31) (hd31_le : d31 ≤ 1)
    (b1 : Block13) (hb1_L4 : b1 ∈ L.filter fun b => b.card = 4) (hv1_b1 : v1 ∈ b1)
    (bB : Block13) (hbB_rem : bB ∈ (L.filter fun b => b.card = 4).erase b4s)
    (hbB_inter : ∀ a ∈ (L.filter fun b => b.card = 4).erase b4s, a ≠ b1 → a ≠ bB → (a ∩ b1).Nonempty)
    (idxB : Fin 7) (hidxB : (eR.symm idxB).1 = bB)
    (ord : Fin 9 ≃ Fin 9)
    (hord_0 : ord 0 = ⟨7, by omega⟩)
    (hord_1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩)
    (hord_8 : ord 8 = ⟨8, by omega⟩)
    (hforb_lt8 : ∀ t : Fin 9, ∀ i : Fin 2, t.1 < 8 →
      ((∃ b, c3 b = ord t ∧ (if i.1 = 0 then v0 else v1) ∈ b.1) ↔
        t ∈ (fun i : Fin 2 => if i.1 = 0 then ({2} : Finset (Fin 9)) else (∅ : Finset (Fin 9))) i)) : False := by
  rcases (show (d30 = 0 ∧ d31 = 0) ∨ (d30 = 0 ∧ d31 = 1) ∨ (d30 = 1 ∧ d31 = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 0 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({2} : Finset (Fin 9)) else (∅ : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0, 1} : Finset (Fin 2))
          | 2 => ({1} : Finset (Fin 2))
          | 3 => ({0, 1} : Finset (Fin 2))
          | 4 => ({0, 1} : Finset (Fin 2))
          | 5 => ({0} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({2} : Finset (Fin 9)) else (∅ : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0} : Finset (Fin 2))
          | 2 => ({1} : Finset (Fin 2))
          | 3 => ({0} : Finset (Fin 2))
          | 4 => ({0} : Finset (Fin 2))
          | 5 => ({0} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 1 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then ({2} : Finset (Fin 9)) else (∅ : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0} : Finset (Fin 2))
          | 2 => ({1} : Finset (Fin 2))
          | 3 => ({0} : Finset (Fin 2))
          | 4 => ({1} : Finset (Fin 2))
          | 5 => ({1} : Finset (Fin 2))
          | 6 => (∅ : Finset (Fin 2))
          | 7 => (∅ : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)


private lemma close_w1_2_cfg_0_0 (L : Finset Block13)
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
    (b3a b4s : Block13) (hb3a_c : b3a.card = 3)
    (eR : ↑((L.filter fun b => b.card = 4).erase b4s) ≃ Fin 7)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 9)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h1blkR : ∀ j : Fin 7, ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1)
    (hc3_R : ∀ a, ∀ j : Fin 7, a.1 = (eR.symm j).1 →
      c3 a = ⟨j.1, by have := j.2; omega⟩)
    (h1blk7 : ∀ b, c3 b = ⟨7, by omega⟩ → b.1 = b3a)
    (S : Finset (Fin 13)) (hSc : S.card ≤ 4)
    (hS : ∀ w : Fin 13, mkD4 L w ≤ 2 → w ∉ S →
      mkD3 L w = 0)
    (v0 v1 : Fin 13) (hv01 : v0 ≠ v1)
    (hP_pair : (Finset.univ.filter fun v : Fin 13 => mkD4 L v ≤ 1) = {v0, v1})
    (hv0_d4 : mkD4 L v0 = 1)
    (hv1_d4 : mkD4 L v1 = 1)
    (hv0_nb3a : v0 ∉ b3a) (hv1_nb3a : v1 ∉ b3a)
    (d30 d31 : ℕ)
    (hd30 : mkD3 L v0 = d30)
    (hd31 : mkD3 L v1 = d31)
    (hd3_ord : d30 ≤ d31) (hd31_le : d31 ≤ 1)
    (b1 : Block13) (hb1_L4 : b1 ∈ L.filter fun b => b.card = 4) (hv1_b1 : v1 ∈ b1)
    (bB : Block13) (hbB_rem : bB ∈ (L.filter fun b => b.card = 4).erase b4s)
    (hbB_inter : ∀ a ∈ (L.filter fun b => b.card = 4).erase b4s, a ≠ b1 → a ≠ bB → (a ∩ b1).Nonempty)
    (idxB : Fin 7) (hidxB : (eR.symm idxB).1 = bB)
    (ord : Fin 9 ≃ Fin 9)
    (hord_0 : ord 0 = ⟨7, by omega⟩)
    (hord_1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩)
    (hord_8 : ord 8 = ⟨8, by omega⟩)
    (hforb_lt8 : ∀ t : Fin 9, ∀ i : Fin 2, t.1 < 8 →
      ((∃ b, c3 b = ord t ∧ (if i.1 = 0 then v0 else v1) ∈ b.1) ↔
        t ∈ (fun i : Fin 2 => if i.1 = 0 then (∅ : Finset (Fin 9)) else (∅ : Finset (Fin 9))) i)) : False := by
  rcases (show (d30 = 0 ∧ d31 = 0) ∨ (d30 = 0 ∧ d31 = 1) ∨ (d30 = 1 ∧ d31 = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 0 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then (∅ : Finset (Fin 9)) else (∅ : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0, 1} : Finset (Fin 2))
          | 2 => ({0, 1} : Finset (Fin 2))
          | 3 => ({0, 1} : Finset (Fin 2))
          | 4 => ({0} : Finset (Fin 2))
          | 5 => ({1} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 0 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then (∅ : Finset (Fin 9)) else (∅ : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({0} : Finset (Fin 2))
          | 4 => ({0} : Finset (Fin 2))
          | 5 => ({1} : Finset (Fin 2))
          | 6 => ({1} : Finset (Fin 2))
          | 7 => ({1} : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)
  · exact close_case2_w1_2_sched L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R h1blk7
      S hSc hS v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a 1 1 hd30 hd31 (by omega) (by omega)
      b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter idxB hidxB ord hord_0 hord_1 hord_8
      (fun i : Fin 2 => if i.1 = 0 then (∅ : Finset (Fin 9)) else (∅ : Finset (Fin 9)))
      (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 2))
          | 1 => ({0} : Finset (Fin 2))
          | 2 => ({0} : Finset (Fin 2))
          | 3 => ({1} : Finset (Fin 2))
          | 4 => ({1} : Finset (Fin 2))
          | 5 => ({1} : Finset (Fin 2))
          | 6 => (∅ : Finset (Fin 2))
          | 7 => (∅ : Finset (Fin 2))
          | _ => (∅ : Finset (Fin 2)))
      rfl (by decide) hforb_lt8 (by decide) (by decide) (by decide)


set_option maxHeartbeats 1200000 in
private lemma close_case2_w1_3_c0first (L : Finset Block13)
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
    (hn4 : (mkL4 L).card = 8)
    (hall : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, a ≠ b → (a ∩ b).Nonempty)
    (b3a b3b b4s : Block13) (hb3a_c : b3a.card = 3) (hb3b_c : b3b.card = 3)
    (hb4s_L4 : b4s ∈ mkL4 L)
    (eR : ↑((L.filter fun b => b.card = 4).erase b4s) ≃ Fin 7)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 9)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h1blkR : ∀ j : Fin 7, ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1)
    (hc3_R : ∀ a, ∀ j : Fin 7, a.1 = (eR.symm j).1 →
      c3 a = ⟨j.1, by have := j.2; omega⟩)
    (h1blk7 : ∀ b, c3 b = ⟨7, by omega⟩ → b.1 = b3a)
    (h2blk8 : ∀ b, c3 b = ⟨8, by omega⟩ → b.1 = b4s ∨ b.1 = b3b)
    (hb4s_c3 : ∃ b, b.1 = b4s ∧ c3 b = ⟨8, by omega⟩)
    (hb3b_c3 : ∃ b, b.1 = b3b ∧ c3 b = ⟨8, by omega⟩)
    (S : Finset (Fin 13)) (hSc : S.card ≤ 4)
    (hS : ∀ w : Fin 13, mkD4 L w ≤ 2 → w ∉ S →
      mkD3 L w = 0)
    (xs : Fin 3 → Fin 13) (hxs_inj : Function.Injective xs)
    (hxs_cov : ∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin 3, xs i = v)
    (hxs_d4 : ∀ i : Fin 3, mkD4 L (xs i) = 1)
    (hxs_nb3a : ∀ i : Fin 3, xs i ∉ b3a)
    (Bv : Fin 3 → Block13)
    (hBv_L4 : ∀ i : Fin 3, Bv i ∈ mkL4 L)
    (hBv_mem : ∀ i : Fin 3, xs i ∈ Bv i)
    (d32 : ℕ) (hd32_le : d32 ≤ 1)
    (hd3_xs : ∀ i : Fin 3, mkD3 L (xs i) = if i.1 < 2 then 0 else d32)
    (ord : Fin 9 ≃ Fin 9)
    (hord_0 : ord 0 = ⟨8, by omega⟩)
    (hord_1 : ord 1 = ⟨7, by omega⟩)
    (forbid : Fin 3 → Finset (Fin 9))
    (A_idx : Fin 9 → Finset (Fin 3))
    (hforb_iff : ∀ t : Fin 9, ∀ i : Fin 3,
      ((∃ b, c3 b = ord t ∧ xs i ∈ b.1) ↔ t ∈ forbid i))
    (hA_disj : ∀ t : Fin 9, ∀ i ∈ A_idx t, t ∉ forbid i)
    (hcnt : ∀ i : Fin 3, (if i.1 = 0 then 5 else if i.1 = 1 then 6 else 6 - 2 * d32) ≤
      (Finset.univ.filter fun t : Fin 9 => i ∈ A_idx t).card)
    (hcap : ∀ t : Fin 9, ∀ i ∈ A_idx t,
      (A_idx t).card + min (Finset.univ.filter fun t' : Fin 9 => t'.1 < t.1 ∧ t' ∉ forbid i).card
        ((if i.1 = 0 then 5 else if i.1 = 1 then 6 else 6 - 2 * d32) - 1) ≤
      (if t.1 = 0 then 3 else 6) - (if i.1 < 2 then 0 else 2 * d32)) : False := by
  dsimp only [mkD4, mkD3, mkL4] at hn4 hall hb4s_L4 hBv_L4 hxs_cov hxs_d4 hd3_xs hS
  let need_i : Fin 3 → ℕ := fun i => if i.1 = 0 then 5 else if i.1 = 1 then 6 else 6 - 2 * d32
  let io : Fin 9 → Fin 3 → ℕ := fun t i => (if t.1 = 0 then 3 else 6) - (if i.1 < 2 then 0 else 2 * d32)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
    exists_explicit_precover L c3 ord xs hxs_inj need_i A_idx forbid io
      (fun t i hi b hb hmem => hA_disj t i hi ((hforb_iff t i).mp ⟨b, hb, hmem⟩))
      (fun t i hav hmem => by obtain ⟨b, hb, hxb⟩ := (hforb_iff t i).mpr hmem; exact hav b hb hxb)
      hcnt
      (fun t i hi => by
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        have hd4i := hxs_d4 i; have hd3i := hd3_xs i; rw [hd4i, hd3i] at h12
        by_cases ht0 : t = 0
        · subst ht0; rw [hord_0]
          have hnf := hA_disj 0 i hi
          have hnb4s : xs i ∉ b4s := fun hm => by
            obtain ⟨b, hb_eq, hc⟩ := hb4s_c3
            exact hnf ((hforb_iff 0 i).mp ⟨b, hc.trans hord_0.symm, hb_eq.symm ▸ hm⟩)
          have hnb3b : xs i ∉ b3b := fun hm => by
            obtain ⟨b, hb_eq, hc⟩ := hb3b_c3
            exact hnf ((hforb_iff 0 i).mp ⟨b, hc.trans hord_0.symm, hb_eq.symm ▸ hm⟩)
          have hne : b4s ≠ Bv i := fun h => hnb4s (h ▸ hBv_mem i)
          have hint := hall b4s hb4s_L4 (Bv i) (hBv_L4 i) hne
          have hb4sc : b4s.card = 4 := (mem_filter.mp hb4s_L4).2
          have hav := avail_L2_ge_2blk_inter L hlin c3 (xs i) ⟨8, by omega⟩ b4s b3b (Bv i)
            h2blk8 hnb4s hnb3b (mem_filter.mp (hBv_L4 i)).1 (by have := (mem_filter.mp (hBv_L4 i)).2; omega) (hBv_mem i) hint
          dsimp only [io]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;> (simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h12 hd3i ⊢; split_ifs at h12 hd3i ⊢ <;> omega)
        · by_cases ht1 : t = 1
          · subst ht1; rw [hord_1]
            have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨7, by omega⟩ b3a h1blk7 (hxs_nb3a i)
            dsimp only [io]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;> (simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h12 hd3i ⊢; split_ifs at h12 hd3i ⊢ <;> omega)
          · have hlt7 : (ord t).1 < 7 := by
              have hne8 : ord t ≠ ⟨8, by omega⟩ := fun h => ht0 (ord.injective (h.trans hord_0.symm))
              have hne7 : ord t ≠ ⟨7, by omega⟩ := fun h => ht1 (ord.injective (h.trans hord_1.symm))
              have := (ord t).2; by_contra hge
              by_cases h7 : (ord t).1 = 7; exact hne7 (Fin.ext h7); exact hne8 (Fin.ext (by dsimp only; omega))
            let j7 : Fin 7 := ⟨(ord t).1, hlt7⟩
            have hord_eq : ord t = ⟨j7.1, by have := j7.2; omega⟩ := Fin.ext rfl
            rw [hord_eq]
            have hmemL4 : (eR.symm j7).1 ∈ L.filter fun b => b.card = 4 := (mem_erase.mp (eR.symm j7).2).2
            have hjb4 : (eR.symm j7).1.card = 4 := (mem_filter.mp hmemL4).2
            have hnot : xs i ∉ (eR.symm j7).1 := fun hm => by
              have hmemL3 : (eR.symm j7).1 ∈ L.filter fun b => 3 ≤ b.card :=
                mem_filter.mpr ⟨(mem_filter.mp hmemL4).1, by omega⟩
              have hcb : c3 ⟨(eR.symm j7).1, hmemL3⟩ = ord t := by
                rw [hc3_R ⟨(eR.symm j7).1, hmemL3⟩ j7 rfl, hord_eq]
              exact hA_disj t i hi ((hforb_iff t i).mp ⟨⟨(eR.symm j7).1, hmemL3⟩, hcb, hm⟩)
            have hne : (eR.symm j7).1 ≠ Bv i := fun h => hnot (h ▸ hBv_mem i)
            have hint := hall _ hmemL4 (Bv i) (hBv_L4 i) hne
            have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) ⟨j7.1, by have := j7.2; omega⟩ (eR.symm j7).1 (Bv i)
              (h1blkR j7) hnot (mem_filter.mp (hBv_L4 i)).1 (by have := (mem_filter.mp (hBv_L4 i)).2; omega) (hBv_mem i) hint
            have ht0' : t.1 ≠ 0 := fun h => ht0 (Fin.ext h)
            dsimp only [io]; simp only [ht0', ↓reduceIte]
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;> (simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h12 hd3i ⊢; split_ifs at h12 hd3i ⊢ <;> omega))
      hcap
  refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs hxs_cov
    N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
    (n4_8_k9_no_over L hsize hlin hcov hb4 hn4 c3 hc3 S hSc hS N0)
  · have hc := hN0_cov ⟨0, by omega⟩; simp only [need_i, ↓reduceIte] at hc
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, by omega⟩); have h4 := hxs_d4 ⟨0, by omega⟩; have h3 := hd3_xs ⟨0, by omega⟩
    dsimp only at h3; simp only [show (0 : ℕ) < 2 by omega, ↓reduceIte] at h3; rw [h4, h3] at h12; omega
  · intro i hi
    have hc := hN0_cov i; dsimp only [need_i] at hc
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i); have h4 := hxs_d4 i; have hd3i := hd3_xs i; rw [h4, hd3i] at h12
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · exact absurd rfl hi
    · simp only [Fin.val_one, Nat.one_ne_zero, show (1 : ℕ) < 2 by omega, ↓reduceIte] at h12 hc hd3i; omega
    · simp only [Fin.val_two, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show ¬ (2 : ℕ) < 2 by omega, ↓reduceIte] at h12 hc hd3i; omega

set_option maxHeartbeats 1200000 in
private lemma close_case2_w1_3_c0last (L : Finset Block13)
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
    (hn4 : (mkL4 L).card = 8)
    (hall : ∀ a ∈ mkL4 L, ∀ b ∈ mkL4 L, a ≠ b → (a ∩ b).Nonempty)
    (b3a b4s : Block13) (hb3a_c : b3a.card = 3)
    (eR : ↑((L.filter fun b => b.card = 4).erase b4s) ≃ Fin 7)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 9)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h1blkR : ∀ j : Fin 7, ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1)
    (hc3_R : ∀ a, ∀ j : Fin 7, a.1 = (eR.symm j).1 →
      c3 a = ⟨j.1, by have := j.2; omega⟩)
    (h1blk7 : ∀ b, c3 b = ⟨7, by omega⟩ → b.1 = b3a)
    (S : Finset (Fin 13)) (hSc : S.card ≤ 4)
    (hS : ∀ w : Fin 13, mkD4 L w ≤ 2 → w ∉ S →
      mkD3 L w = 0)
    (xs : Fin 3 → Fin 13) (hxs_inj : Function.Injective xs)
    (hxs_cov : ∀ v : Fin 13, mkD4 L v ≤ 1 → ∃ i : Fin 3, xs i = v)
    (hxs_d4 : ∀ i : Fin 3, mkD4 L (xs i) = 1)
    (hxs_nb3a : ∀ i : Fin 3, xs i ∉ b3a)
    (Bv : Fin 3 → Block13)
    (hBv_L4 : ∀ i : Fin 3, Bv i ∈ mkL4 L)
    (hBv_mem : ∀ i : Fin 3, xs i ∈ Bv i)
    (d30 : ℕ) (hd30_le : d30 ≤ 1)
    (hd3_xs : ∀ i : Fin 3, mkD3 L (xs i) = if i.1 = 0 then d30 else 1)
    (ord : Fin 9 ≃ Fin 9)
    (hord_0 : ord 0 = ⟨7, by omega⟩)
    (hord_8 : ord 8 = ⟨8, by omega⟩)
    (forbid : Fin 3 → Finset (Fin 9))
    (A_idx : Fin 9 → Finset (Fin 3))
    (hA8 : A_idx 8 = ∅)
    (hforb_no8 : ∀ i : Fin 3, (8 : Fin 9) ∉ forbid i)
    (hforb_lt8 : ∀ t : Fin 9, ∀ i : Fin 3, t.1 < 8 →
      ((∃ b, c3 b = ord t ∧ xs i ∈ b.1) ↔ t ∈ forbid i))
    (hA_disj : ∀ t : Fin 9, ∀ i ∈ A_idx t, t ∉ forbid i)
    (hcnt : ∀ i : Fin 3, (if i.1 = 0 then 5 - 2 * d30 else 4) ≤
      (Finset.univ.filter fun t : Fin 9 => i ∈ A_idx t).card)
    (hcap : ∀ t : Fin 9, ∀ i ∈ A_idx t,
      (A_idx t).card + min (Finset.univ.filter fun t' : Fin 9 => t'.1 < t.1 ∧ t' ∉ forbid i).card
        ((if i.1 = 0 then 5 - 2 * d30 else 4) - 1) ≤
      (if i.1 = 0 then 6 - 2 * d30 else 4)) : False := by
  dsimp only [mkD4, mkD3, mkL4] at hn4 hall hBv_L4 hxs_cov hxs_d4 hd3_xs hS
  let need_i : Fin 3 → ℕ := fun i => if i.1 = 0 then 5 - 2 * d30 else 4
  let io : Fin 9 → Fin 3 → ℕ := fun _ i => if i.1 = 0 then 6 - 2 * d30 else 4
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
    exists_explicit_precover L c3 ord xs hxs_inj need_i A_idx forbid io
      (fun t i hi b hb hmem => by
        have ht8 : t.1 < 8 := by
          have hne8 : t ≠ 8 := fun h => by rw [h, hA8] at hi; exact notMem_empty i hi
          have := t.2; by_contra hge; exact hne8 (Fin.ext (by simp; omega))
        exact hA_disj t i hi ((hforb_lt8 t i ht8).mp ⟨b, hb, hmem⟩))
      (fun t i hav hmem => by
        have ht8 : t.1 < 8 := by
          have hne8 : t ≠ 8 := fun h => hforb_no8 i (h ▸ hmem)
          have := t.2; by_contra hge; exact hne8 (Fin.ext (by simp; omega))
        obtain ⟨b, hb, hxb⟩ := (hforb_lt8 t i ht8).mpr hmem
        exact hav b hb hxb)
      hcnt
      (fun t i hi => by
        have ht8 : t.1 < 8 := by
          have hne8 : t ≠ 8 := fun h => by rw [h, hA8] at hi; exact notMem_empty i hi
          have := t.2; by_contra hge; exact hne8 (Fin.ext (by simp; omega))
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        have hd4i := hxs_d4 i; have hd3i := hd3_xs i; rw [hd4i, hd3i] at h12
        by_cases ht0 : t = 0
        · subst ht0; rw [hord_0]
          have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨7, by omega⟩ b3a h1blk7 (hxs_nb3a i)
          dsimp only [io]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;> (simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h12 hd3i ⊢; split_ifs at h12 hd3i ⊢ <;> omega)
        · have hlt7 : (ord t).1 < 7 := by
            have hne7 : ord t ≠ ⟨7, by omega⟩ := fun h => ht0 (ord.injective (h.trans hord_0.symm))
            have hne8 : ord t ≠ ⟨8, by omega⟩ := fun h => by have := congrArg (fun z : Fin 9 => z.1) (ord.injective (h.trans hord_8.symm)); simp at this; omega
            have := (ord t).2; by_contra hge
            by_cases h7 : (ord t).1 = 7; exact hne7 (Fin.ext h7); exact hne8 (Fin.ext (by simp; omega))
          let j7 : Fin 7 := ⟨(ord t).1, hlt7⟩
          have hord_eq : ord t = ⟨j7.1, by have := j7.2; omega⟩ := Fin.ext rfl
          rw [hord_eq]
          have hmemL4 : (eR.symm j7).1 ∈ L.filter fun b => b.card = 4 := (mem_erase.mp (eR.symm j7).2).2
          have hjb4 : (eR.symm j7).1.card = 4 := (mem_filter.mp hmemL4).2
          have hnot : xs i ∉ (eR.symm j7).1 := fun hm => by
            have hmemL3 : (eR.symm j7).1 ∈ L.filter fun b => 3 ≤ b.card :=
              mem_filter.mpr ⟨(mem_filter.mp hmemL4).1, by omega⟩
            have hcb : c3 ⟨(eR.symm j7).1, hmemL3⟩ = ord t := by
              rw [hc3_R ⟨(eR.symm j7).1, hmemL3⟩ j7 rfl, hord_eq]
            exact hA_disj t i hi ((hforb_lt8 t i ht8).mp ⟨⟨(eR.symm j7).1, hmemL3⟩, hcb, hm⟩)
          have hne : (eR.symm j7).1 ≠ Bv i := fun h => hnot (h ▸ hBv_mem i)
          have hint := hall _ hmemL4 (Bv i) (hBv_L4 i) hne
          have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) ⟨j7.1, by have := j7.2; omega⟩ (eR.symm j7).1 (Bv i)
            (h1blkR j7) hnot (mem_filter.mp (hBv_L4 i)).1 (by have := (mem_filter.mp (hBv_L4 i)).2; omega) (hBv_mem i) hint
          dsimp only [io]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;> (simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h12 hd3i ⊢; split_ifs at h12 hd3i ⊢ <;> omega))
      hcap
  refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs hxs_cov
    N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
    (n4_8_k9_no_over L hsize hlin hcov hb4 hn4 c3 hc3 S hSc hS N0)
  · have hc := hN0_cov ⟨0, by omega⟩; simp only [need_i, ↓reduceIte] at hc
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, by omega⟩); have h4 := hxs_d4 ⟨0, by omega⟩; have h3 := hd3_xs ⟨0, by omega⟩
    dsimp only at h3; simp only [↓reduceIte] at h3; rw [h4, h3] at h12; omega
  · intro i hi
    have hc := hN0_cov i; dsimp only [need_i] at hc
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i); have h4 := hxs_d4 i; have hd3i := hd3_xs i; rw [h4, hd3i] at h12
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
    · exact absurd rfl hi
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at h12 hc hd3i; omega
    · simp only [Fin.val_two, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte] at h12 hc hd3i; omega

/- ## Case 2: `b3a` hits all 8 four-blocks, `Disjoint b4s b3b` (`k = 9`) -/

set_option maxHeartbeats 1600000 in
lemma close_case2 (L : Finset Block13)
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
    (b3a b3b : Block13) (hab : b3a ≠ b3b)
    (hb3a_mem : b3a ∈ L.filter fun b => b.card = 3)
    (hb3b_mem : b3b ∈ L.filter fun b => b.card = 3)
    (hL3_sp : (L.filter fun b => 3 ≤ b.card) = (L.filter fun b => b.card = 4) ∪ {b3a, b3b})
    (hd3_eq : ∀ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card =
      (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0))
    (hhits_a : ∀ a ∈ L.filter fun b => b.card = 4, (a ∩ b3a).Nonempty)
    (b4s : Block13) (hb4s : b4s ∈ L.filter fun b => b.card = 4) (hdisj_s : Disjoint b4s b3b) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  have hb3a_c : b3a.card = 3 := (mem_filter.mp hb3a_mem).2
  have hb3b_c : b3b.card = 3 := (mem_filter.mp hb3b_mem).2
  have hb4s_c : b4s.card = 4 := (mem_filter.mp hb4s).2
  have ⟨ha_ge2, ha_f1⟩ := b3_hits_all_8_bounds L hsize hlin hcov hb4 hn4 b3a hb3a_mem hhits_a
  let S := (b3a.filter fun v => d4 v ≤ 2) ∪ b3b
  have hSc : S.card ≤ 4 := by
    have hle := card_union_le (b3a.filter fun v => d4 v ≤ 2) b3b
    have hf1' : (b3a.filter fun v => d4 v ≤ 2).card = 1 := by convert ha_f1
    dsimp only [S] at *; omega
  have hS : ∀ w : Fin 13, d4 w ≤ 2 → w ∉ S → d3 w = 0 := fun w hw2 hwS => by
    have hna : w ∉ b3a := fun hm => hwS (mem_union_left _ (mem_filter.mpr ⟨hm, hw2⟩))
    have hnb : w ∉ b3b := fun hm => hwS (mem_union_right _ hm)
    change (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 0
    rw [hd3_eq w, if_neg hna, if_neg hnb]
  let L4rem := L4.erase b4s
  have hcard7 : L4rem.card = 7 := by rw [card_erase_of_mem hb4s, show L4.card = 8 from hn4]
  let eR : ↑L4rem ≃ Fin 7 := L4rem.equivFinOfCardEq hcard7
  let c3 : ↑L3 → Fin 9 := fun A =>
    if h : A.1 ∈ L4rem then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩
    else if A.1 = b3a then ⟨7, by omega⟩
    else ⟨8, by omega⟩
  have hclass : ∀ A : ↑L3, A.1 ∉ L4rem → A.1 = b3a ∨ (A.1 = b4s ∨ A.1 = b3b) := fun A hA => by
    have hmem : A.1 ∈ L4 ∪ {b3a, b3b} := hL3_sp ▸ A.2
    rcases mem_union.mp hmem with h4 | h3
    · right; left; by_contra hne; exact hA (mem_erase.mpr ⟨hne, h4⟩)
    · rcases (by simpa using h3 : A.1 = b3a ∨ A.1 = b3b) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  have hb4s_ne_b3a : b4s ≠ b3a := fun h => by rw [h, hb3a_c] at hb4s_c; omega
  have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hne hint heq
    by_cases hA : A.1 ∈ L4rem <;> by_cases hB : B.1 ∈ L4rem
    · simp only [c3, dif_pos hA, dif_pos hB] at heq
      have h1 : eR ⟨A.1, hA⟩ = eR ⟨B.1, hB⟩ := Fin.ext (congrArg (fun z : Fin 9 => z.1) heq)
      exact hne (Subtype.ext (congrArg (fun z : ↑L4rem => z.1) (eR.injective h1)))
    · simp only [c3, dif_pos hA, dif_neg hB] at heq
      have := (eR ⟨A.1, hA⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 9 => z.1) heq; try dsimp only at this; omega)
    · simp only [c3, dif_neg hA, dif_pos hB] at heq
      have := (eR ⟨B.1, hB⟩).2; split_ifs at heq <;> (have := congrArg (fun z : Fin 9 => z.1) heq; try dsimp only at this; omega)
    · simp only [c3, dif_neg hA, dif_neg hB] at heq
      by_cases hAa : A.1 = b3a <;> by_cases hBa : B.1 = b3a
      · exact hne (Subtype.ext (hAa.trans hBa.symm))
      · simp only [if_pos hAa, if_neg hBa] at heq; have := congrArg (fun z : Fin 9 => z.1) heq; try dsimp only at this; omega
      · simp only [if_neg hAa, if_pos hBa] at heq; have := congrArg (fun z : Fin 9 => z.1) heq; try dsimp only at this; omega
      · rcases (hclass A hA).resolve_left hAa with hA' | hA' <;> rcases (hclass B hB).resolve_left hBa with hB' | hB'
        · exact hne (Subtype.ext (hA'.trans hB'.symm))
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_s (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdisj_s.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · exact hne (Subtype.ext (hA'.trans hB'.symm))
  have hc3_R : ∀ (a : ↑L3), (h : a.1 ∈ L4rem) → c3 a = ⟨(eR ⟨a.1, h⟩).1, by have := (eR ⟨a.1, h⟩).2; omega⟩ := fun a h => by
    simp only [c3, dif_pos h]
  have hc3_R' : ∀ (a : ↑L3) (j : Fin 7), a.1 = (eR.symm j).1 → c3 a = ⟨j.1, by have := j.2; omega⟩ := fun a j ha => by
    have hm : a.1 ∈ L4rem := ha ▸ (eR.symm j).2
    rw [hc3_R a hm]
    exact Fin.ext (by have h1 : (⟨a.1, hm⟩ : ↑L4rem) = eR.symm j := Subtype.ext ha; simp [h1])
  have h1blkR : ∀ j : Fin 7, ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1 := fun j b hb => by
    by_cases hmem : b.1 ∈ L4rem
    · simp only [c3, dif_pos hmem] at hb
      have h1 : eR ⟨b.1, hmem⟩ = j := Fin.ext (congrArg (fun z : Fin 9 => z.1) hb)
      exact congrArg Subtype.val (show (⟨b.1, hmem⟩ : ↑L4rem) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
    · simp only [c3, dif_neg hmem] at hb; have := j.2; split_ifs at hb <;>
        (have := congrArg (fun z : Fin 9 => z.1) hb; try dsimp only at this; omega)
  have h1blk7 : ∀ b : ↑L3, c3 b = ⟨7, by omega⟩ → b.1 = b3a := fun b hb => by
    by_cases hmem : b.1 ∈ L4rem
    · simp only [c3, dif_pos hmem] at hb; have := (eR ⟨b.1, hmem⟩).2; have := congrArg (fun z : Fin 9 => z.1) hb; try dsimp only at this; omega
    · simp only [c3, dif_neg hmem] at hb
      by_cases ha : b.1 = b3a; exact ha
      simp only [if_neg ha] at hb; have := congrArg (fun z : Fin 9 => z.1) hb; try dsimp only at this; omega
  have h2blk8 : ∀ b : ↑L3, c3 b = ⟨8, by omega⟩ → b.1 = b4s ∨ b.1 = b3b := fun b hb => by
    by_cases hmem : b.1 ∈ L4rem
    · simp only [c3, dif_pos hmem] at hb; have := (eR ⟨b.1, hmem⟩).2; have := congrArg (fun z : Fin 9 => z.1) hb; try dsimp only at this; omega
    · simp only [c3, dif_neg hmem] at hb
      by_cases ha : b.1 = b3a
      · simp only [if_pos ha] at hb; have := congrArg (fun z : Fin 9 => z.1) hb; try dsimp only at this; omega
      · exact (hclass b hmem).resolve_left ha
  have hb4s_c3 : ∃ h : b4s ∈ L3, c3 ⟨b4s, h⟩ = ⟨8, by omega⟩ := by
    have hL3 : b4s ∈ L3 := by dsimp only [L3]; rw [hL3_sp]; exact mem_union_left _ hb4s
    refine ⟨hL3, ?_⟩
    have hnR : b4s ∉ L4rem := fun h => (mem_erase.mp h).1 rfl
    simp only [c3, dif_neg hnR, if_neg hb4s_ne_b3a]
  have hb3b_c3 : ∃ h : b3b ∈ L3, c3 ⟨b3b, h⟩ = ⟨8, by omega⟩ := by
    have hL3 : b3b ∈ L3 := by dsimp only [L3]; rw [hL3_sp]; exact mem_union_right _ (by simp)
    refine ⟨hL3, ?_⟩
    have hnR : b3b ∉ L4rem := fun h => by have := (mem_filter.mp (mem_erase.mp h).2).2; omega
    simp only [c3, dif_neg hnR, if_neg hab.symm]
  have hb4s_c3' : ∃ b : ↑L3, b.1 = b4s ∧ c3 b = ⟨8, by omega⟩ := by obtain ⟨h, hc⟩ := hb4s_c3; exact ⟨⟨b4s, h⟩, rfl, hc⟩
  have hb3b_c3' : ∃ b : ↑L3, b.1 = b3b ∧ c3 b = ⟨8, by omega⟩ := by obtain ⟨h, hc⟩ := hb3b_c3; exact ⟨⟨b3b, h⟩, rfl, hc⟩
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hP_eq : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hP_nb3a : ∀ v ∈ P, v ∉ b3a := fun v hv hm => by
    have h1 : 2 ≤ d4 v := by convert ha_ge2 v hm
    have h2 := (mem_filter.mp hv).2; omega
  have hP_d3_eq : ∀ v ∈ P, d3 v = if v ∈ b3b then 1 else 0 := fun v hv => by
    change (L.filter fun b => b.card = 3 ∧ v ∈ b).card = _; rw [hd3_eq v, if_neg (hP_nb3a v hv), zero_add]
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq0, hmag_le0⟩ := hmag
  rw [hn4] at hmag_eq0 hmag_le0
  have hmag_eq : 6 * W0.card + 2 * W1.card + 2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card + 16 * 8 =
      78 + ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by convert hmag_eq0
  have hmag_le : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 8 * (8 - 1) := by convert hmag_le0
  have hmag_b : 3 * W0.card + W1.card ≤ 3 := by omega
  by_cases hPe : P.card = 0
  · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe)
      (n4_8_k9_no_over L hsize hlin hcov hb4 hn4 c3 hc3 S hSc hS (fun _ => ∅))
  · by_cases hP1 : P.card = 1
    · -- `|P| = 1`: `P = {v0}`, `d4 v0 ≤ 1`, `d3 v0 ≤ 1`
      obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hP1
      have hv0_P : v0 ∈ P := hv0_eq ▸ mem_singleton_self v0
      have hv0_d4 : d4 v0 ≤ 1 := (mem_filter.mp hv0_P).2
      have hv0_nb3a : v0 ∉ b3a := hP_nb3a v0 hv0_P
      have hv0_d3 : d3 v0 = if v0 ∈ b3b then 1 else 0 := hP_d3_eq v0 hv0_P
      have hv0_d3_le1 : d3 v0 ≤ 1 := by rw [hv0_d3]; split_ifs <;> omega
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v0; change _ + 3 * d4 v0 + 2 * d3 v0 = 12 at h12
      let xs : Fin 1 → Fin 13 := fun _ => v0
      by_cases h00 : d4 v0 = 0 ∧ d3 v0 = 0
      · -- `(d4, d3) = (0, 0)`: `f = 1` (color 8 = `b4s ∪ b3b`), `d = 7` (`L4rem`), `l = 1` (`b3a`)!
        have hv0_nb4 : ∀ a ∈ L4, v0 ∉ a := fun a ha hm => by
          have : 1 ≤ d4 v0 := Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2, hm⟩⟩
          omega
        have hv0_nb3b : v0 ∉ b3b := fun hm => by rw [if_pos hm] at hv0_d3; omega
        let ord0 : Fin 9 ≃ Fin 9 :=
          { toFun := fun t => if h0 : t.1 = 0 then ⟨8, by omega⟩ else if h8 : t.1 ≤ 7 then ⟨t.1 - 1, by omega⟩ else ⟨7, by omega⟩
            invFun := fun t => if h7 : t.1 < 7 then ⟨t.1 + 1, by omega⟩ else if h8 : t.1 = 7 then ⟨8, by omega⟩ else ⟨0, by omega⟩
            left_inv := fun t => by fin_cases t <;> simp
            right_inv := fun t => by fin_cases t <;> simp }
        have hord0_0 : ord0 0 = ⟨8, by omega⟩ := by simp [ord0]
        have hord0_mid : ∀ j : Fin 7, ord0 ⟨1 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := fun j => by
          fin_cases j <;> simp [ord0]
        have hord0_8 : ord0 ⟨8, by omega⟩ = ⟨7, by omega⟩ := by simp [ord0]
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
          precover_from_parts L (f := 1) (d := 7) (l := 1) (by omega) (by omega)
            c3 ord0 xs (fun a b _ => Subsingleton.elim a b)
            (fun _ => Finset.univ) (fun _ => Finset.univ) (fun _ => 6) (fun _ => ∅)
            (fun _ => by simp)
            (fun t _ _ b hb => by
              have ht0 : t = 0 := Subsingleton.elim t 0; subst ht0
              change c3 b = ord0 0 at hb; rw [hord0_0] at hb
              rcases h2blk8 b hb with h1 | h2
              · rw [h1]; exact hv0_nb4 b4s hb4s
              · rw [h2]; exact hv0_nb3b)
            (fun j _ _ b hb => by
              change c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ at hb; rw [hord0_mid j] at hb
              rw [h1blkR j b hb]; exact hv0_nb4 _ (mem_erase.mp (eR.symm j).2).2)
            (fun t _ _ b hb => by
              rw [Subsingleton.elim t 0] at hb
              change c3 b = ord0 ⟨8, by omega⟩ at hb; rw [hord0_8] at hb
              rw [h1blk7 b hb]; exact hv0_nb3a)
            (fun t _ _ => by
              have ht0 : t = 0 := Subsingleton.elim t 0; subst ht0
              change (Finset.univ : Finset (Fin 1)).card + 0 ≤ ((L.filter fun e => e.card = 2 ∧ v0 ∈ e).filter fun e =>
                ∀ b, c3 b = ord0 0 → Disjoint e b.1).card
              rw [hord0_0]
              have hav := avail_L2_ge_2blk L hlin c3 v0 ⟨8, by omega⟩ b4s b3b h2blk8 (hv0_nb4 b4s hb4s) hv0_nb3b
              simp only [card_univ, Fintype.card_fin]; exact le_trans (by omega) hav)
            (fun t _ _ => by
              rw [Subsingleton.elim t 0]
              change (Finset.univ : Finset (Fin 1)).card + _ ≤ ((L.filter fun e => e.card = 2 ∧ v0 ∈ e).filter fun e =>
                ∀ b, c3 b = ord0 ⟨8, by omega⟩ → Disjoint e b.1).card
              rw [hord0_8]
              have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨7, by omega⟩ b3a h1blk7 hv0_nb3a
              simp only [mem_univ, filter_true, card_univ, Fintype.card_fin]; exact le_trans (by omega) hav)
            (fun _ => 8)
            (fun j _ _ => by
              change 8 ≤ ((L.filter fun e => e.card = 2 ∧ v0 ∈ e).filter fun e =>
                ∀ b, c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card
              rw [hord0_mid j]
              have hjb4 : (eR.symm j).1.card = 4 := (mem_filter.mp (mem_erase.mp (eR.symm j).2).2).2
              have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blkR j)
                (hv0_nb4 _ (mem_erase.mp (eR.symm j).2).2)
              exact le_trans (by omega) hav)
            (fun _ => Finset.univ) (fun _ u _ => mem_univ u)
            (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
              simp only [mem_univ, filter_true, card_univ, Fintype.card_fin, card_empty, sum_const_zero] at hDF ⊢
              have hsn : ∑ _j : Fin 1, (6 : ℕ) = 6 := by simp
              rw [hsn] at hdM; omega)
        refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
          (fun v hv => ⟨0, by have : v ∈ P := mem_filter.mpr ⟨mem_univ v, hv⟩; rw [hv0_eq, mem_singleton] at this; exact this.symm⟩)
          N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ (fun i hi => absurd (Subsingleton.elim i 0) hi)
          (n4_8_k9_no_over L hsize hlin hcov hb4 hn4 c3 hc3 S hSc hS N0)
        have hc := hN0_cov 0; simp only [mem_univ, filter_true, card_univ, Fintype.card_fin] at hc; dsimp only [xs] at hc ⊢; omega
      · -- `d4 v0 + d3 v0 >= 1`: `f = 0, d = 7` (`L4rem`), `l = 1` (`b3a` at 7; color 8 skipped)!
        let need_mid : Fin 1 → ℕ := fun _ => 7 - 3 * d4 v0 - 2 * d3 v0
        let forbid_mid : Fin 1 → Finset (Fin 7) := fun _ => Finset.univ.filter fun j : Fin 7 => v0 ∈ (eR.symm j).1
        let io_mid : Fin 1 → ℕ := fun _ => 8 - 3 * d4 v0 - 2 * d3 v0
        have hfc : (forbid_mid 0).card ≤ d4 v0 := by
          refine Finset.card_le_card_of_injOn (fun j : Fin 7 => (eR.symm j).1) (fun j hj => ?_)
            (fun a _ b _ h => eR.symm.injective (Subtype.ext h))
          have hm := (mem_erase.mp (eR.symm j).2).2
          exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, (mem_filter.mp (mem_coe.mp hj)).2⟩)
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
          precover_from_parts L (f := 0) (d := 7) (l := 1) (by omega) (by omega)
            c3 (Equiv.refl (Fin 9)) xs (fun a b _ => Subsingleton.elim a b)
            (fun t => Fin.elim0 t) (fun _ => Finset.univ) need_mid forbid_mid
            (fun i => by rw [Subsingleton.elim i 0]; dsimp only [need_mid]; omega)
            (fun t => Fin.elim0 t)
            (fun j _ hnf b hb => by
              have hemb : (Equiv.refl (Fin 9)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
              rw [hemb] at hb; rw [h1blkR j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
            (fun t _ _ b hb => by
              have hemb : (Equiv.refl (Fin 9)) ⟨0 + 7 + t.1, by have := t.2; omega⟩ = ⟨7, by omega⟩ := Fin.ext (by simp [show t.1 = 0 by have := t.2; omega])
              rw [hemb] at hb; rw [h1blk7 b hb]; exact hv0_nb3a)
            (fun t => Fin.elim0 t)
            (fun t _ _ => by
              have hemb : (Equiv.refl (Fin 9)) ⟨0 + 7 + t.1, by have := t.2; omega⟩ = ⟨7, by omega⟩ := Fin.ext (by simp [show t.1 = 0 by have := t.2; omega])
              rw [hemb]
              have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨7, by omega⟩ b3a h1blk7 hv0_nb3a
              simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, mem_univ, filter_true, card_univ, Fintype.card_fin]
              dsimp only [xs, need_mid]; exact le_trans (by omega) hav)
            io_mid
            (fun j _ hnf => by
              have hemb : (Equiv.refl (Fin 9)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
              rw [hemb]
              have hnot : v0 ∉ (eR.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
              have hjb4 : (eR.symm j).1.card = 4 := (mem_filter.mp (mem_erase.mp (eR.symm j).2).2).2
              have hav := avail_L2_ge_1blk L hlin c3 v0 ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blkR j) hnot
              dsimp only [xs, io_mid]; exact le_trans (by omega) hav)
            (fun _ => ∅) (fun _ u => Fin.elim0 u)
            (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hs0 i _ => by
              simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, mem_univ, filter_true, card_univ, Fintype.card_fin] at hDF ⊢
              have hsn : ∑ j : Fin 1, need_mid j = need_mid 0 := by simp
              have hsf : ∑ j : Fin 1, (forbid_mid j).card = (forbid_mid 0).card := by simp
              rw [hsn] at hdM; rw [hsf] at hDF; dsimp only [need_mid, io_mid] at hdM ⊢; omega)
        refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
          (fun v hv => ⟨0, by have : v ∈ P := mem_filter.mpr ⟨mem_univ v, hv⟩; rw [hv0_eq, mem_singleton] at this; exact this.symm⟩)
          N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ (fun i hi => absurd (Subsingleton.elim i 0) hi)
          (n4_8_k9_no_over L hsize hlin hcov hb4 hn4 c3 hc3 S hSc hS N0)
        have hc := hN0_cov 0
        simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, mem_univ, filter_true, card_univ, Fintype.card_fin] at hc
        dsimp only [xs, need_mid] at hc ⊢; omega
    · -- `2 ≤ P.card` => `W0 = 0, W1 = P, W1.card ∈ {2, 3}`
      have hW0_0 : W0.card = 0 := by rw [hP_eq, card_union_of_disjoint hdisjW] at hPe hP1; omega
      have hW1_eq_P : W1 = P := by rw [hP_eq, card_eq_zero.mp hW0_0, empty_union]
      have hP23 : P.card = 2 ∨ P.card = 3 := by rw [← hW1_eq_P] at hPe hP1 ⊢; omega
      rcases hP23 with hP2 | hP3
      · -- `W1 = 2`: `c2 >= 54`
        have hc2_54 : 54 ≤ ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by
          rw [← hW1_eq_P] at hP2; omega
        obtain ⟨u0, u1, hu01, hP_u⟩ := Finset.card_eq_two.mp hP2
        -- Order `(v0, v1)` so `d3 v0 ≤ d3 v1`
        let v0 := if d3 u0 ≤ d3 u1 then u0 else u1
        let v1 := if d3 u0 ≤ d3 u1 then u1 else u0
        have hv01 : v0 ≠ v1 := by dsimp only [v0, v1]; split_ifs; exact hu01; exact hu01.symm
        have hP_pair : P = {v0, v1} := by
          dsimp only [v0, v1]; split_ifs; exact hP_u; rw [hP_u, Finset.pair_comm]
        have hd3_ord : d3 v0 ≤ d3 v1 := by dsimp only [v0, v1]; split_ifs <;> omega
        have hv0_P : v0 ∈ P := hP_pair ▸ mem_insert_self v0 {v1}
        have hv1_P : v1 ∈ P := hP_pair ▸ mem_insert_of_mem (mem_singleton_self v1)
        have hv0_d4 : d4 v0 = 1 := (mem_filter.mp (show v0 ∈ W1 from hW1_eq_P.symm ▸ hv0_P)).2
        have hv1_d4 : d4 v1 = 1 := (mem_filter.mp (show v1 ∈ W1 from hW1_eq_P.symm ▸ hv1_P)).2
        have hv0_nb3a : v0 ∉ b3a := hP_nb3a v0 hv0_P
        have hv1_nb3a : v1 ∉ b3a := hP_nb3a v1 hv1_P
        have hd31_le : d3 v1 ≤ 1 := by have := hP_d3_eq v1 hv1_P; split_ifs at this <;> omega
        obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by change 0 < d4 v0; omega : 0 < (L.filter fun b => b.card = 4 ∧ v0 ∈ b).card)
        obtain ⟨hb0L, hb0_4, hv0_b0⟩ := mem_filter.mp hb0
        have hb0_L4 : b0 ∈ L4 := mem_filter.mpr ⟨hb0L, hb0_4⟩
        obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by change 0 < d4 v1; omega : 0 < (L.filter fun b => b.card = 4 ∧ v1 ∈ b).card)
        obtain ⟨hb1L, hb1_4, hv1_b1⟩ := mem_filter.mp hb1
        have hb1_L4 : b1 ∈ L4 := mem_filter.mpr ⟨hb1L, hb1_4⟩
        -- Choose `bB ∈ L4rem.erase b1` so every `a ∈ L4rem \ {b1, bB}` hits `b1`!
        have hbB_ex : ∃ bB ∈ L4rem, bB ≠ b1 ∧ ∀ a ∈ L4rem, a ≠ b1 → a ≠ bB → (a ∩ b1).Nonempty := by
          obtain ⟨bB0, hbB0_er, hbB0_int⟩ := exists_disj_or_other_L4 L hn4 hc2_54 b1 hb1_L4
          by_cases h4s : bB0 = b4s
          · have hpos : 0 < (L4rem.erase b1).card := by
              have h1 := card_erase_le (s := L4rem) (a := b1)
              have h2 : L4rem.card - 1 ≤ (L4rem.erase b1).card := by
                by_cases hm : b1 ∈ L4rem; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
              omega
            obtain ⟨bB, hbB⟩ := Finset.card_pos.mp hpos
            refine ⟨bB, (mem_erase.mp hbB).2, (mem_erase.mp hbB).1, fun a ha hneb1 _ => ?_⟩
            exact hbB0_int a (mem_erase.mpr ⟨hneb1, (mem_erase.mp ha).2⟩) (by rw [h4s]; exact (mem_erase.mp ha).1)
          · exact ⟨bB0, mem_erase.mpr ⟨h4s, (mem_erase.mp hbB0_er).2⟩, (mem_erase.mp hbB0_er).1,
              fun a ha hneb1 hnebB => hbB0_int a (mem_erase.mpr ⟨hneb1, (mem_erase.mp ha).2⟩) hnebB⟩
        obtain ⟨bB, hbB_rem, hbB_ne_b1, hbB_inter⟩ := hbB_ex
        -- Helper: for any `b ∈ L4` with `v ∈ b` and `d4 v = 1`, `v` is in `a ∈ L4rem` iff `a = b`!
        have huniq_L4 : ∀ v b a, d4 v = 1 → b ∈ L4 → v ∈ b → a ∈ L4 → v ∈ a → a = b := fun v b a hd1 hb hvb ha hva => by
          by_contra hne
          have h2 : 2 ≤ d4 v := by
            have hsub : ({a, b} : Finset Block13) ⊆ L.filter fun x => x.card = 4 ∧ v ∈ x := by
              intro x hx; rcases mem_insert.mp hx with rfl | hx
              · exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2, hva⟩
              · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hvb⟩
            exact (by rw [card_pair hne] : 2 ≤ ({a, b} : Finset Block13).card).trans (card_le_card hsub)
          omega
        -- Helper to prove `hforb_lt8` for any `ord` fixing `8` and mapping `0 ↦ 7`!
        have hmem_lt8_iff : ∀ (ord : Fin 9 ≃ Fin 9), ord 0 = ⟨7, by omega⟩ → ord 8 = ⟨8, by omega⟩ →
            ∀ (t : Fin 9) (i : Fin 2), t.1 < 8 →
              ((∃ b : ↑L3, c3 b = ord t ∧ (if i.1 = 0 then v0 else v1) ∈ b.1) ↔
                ∃ h : (if i.1 = 0 then b0 else b1) ∈ L4rem,
                  ord t = ⟨(eR ⟨if i.1 = 0 then b0 else b1, h⟩).1, by have := (eR ⟨_, h⟩).2; omega⟩) := by
          intro ord ho0 ho8 t i ht8
          have hne8 : ord t ≠ ⟨8, by omega⟩ := fun h => by have := ord.injective (h.trans ho8.symm); omega
          constructor
          · rintro ⟨b, hbc, hv_b⟩
            by_cases h7 : ord t = ⟨7, by omega⟩
            · have hb3a : b.1 = b3a := h1blk7 b (hbc.trans h7)
              rw [hb3a] at hv_b; fin_cases i <;> simp [hv0_nb3a, hv1_nb3a] at hv_b
            · have hlt7 : (ord t).1 < 7 := by
                have := (ord t).2; by_contra hge
                by_cases h7' : (ord t).1 = 7; exact h7 (Fin.ext h7'); exact hne8 (Fin.ext (by dsimp only; omega))
              let j7 : Fin 7 := ⟨(ord t).1, hlt7⟩
              have hb_eq : b.1 = (eR.symm j7).1 := h1blkR j7 b (hbc.trans (Fin.ext rfl))
              have hb_rem : b.1 ∈ L4rem := hb_eq ▸ (eR.symm j7).2
              have hb_L4 : b.1 ∈ L4 := (mem_erase.mp hb_rem).2
              have hbi_eq : b.1 = (if i.1 = 0 then b0 else b1) := by
                fin_cases i
                · exact huniq_L4 v0 b0 b.1 hv0_d4 hb0_L4 hv0_b0 hb_L4 hv_b
                · exact huniq_L4 v1 b1 b.1 hv1_d4 hb1_L4 hv1_b1 hb_L4 hv_b
              refine ⟨hbi_eq ▸ hb_rem, ?_⟩
              have he : (⟨if i.1 = 0 then b0 else b1, hbi_eq ▸ hb_rem⟩ : ↑L4rem) = eR.symm j7 := Subtype.ext (hbi_eq.symm.trans hb_eq)
              apply Fin.ext; dsimp only; rw [he, Equiv.apply_symm_apply]
          · rintro ⟨hrem, hord_eq⟩
            let bi := if i.1 = 0 then b0 else b1
            have hL4i : bi ∈ L4 := (mem_erase.mp hrem).2
            have hL3i : bi ∈ L3 := by dsimp only [L3]; rw [hL3_sp]; exact mem_union_left _ hL4i
            refine ⟨⟨bi, hL3i⟩, ?_, ?_⟩
            · rw [hc3_R ⟨bi, hL3i⟩ hrem, hord_eq]
            · fin_cases i <;> simp [bi, hv0_b0, hv1_b1]
        -- Helper: build `ord : Fin 9 ≃ Fin 9` fixing `8`, mapping `0 ↦ 7`, `1 ↦ eR bB`, and optionally `2 ↦ x`, `3 ↦ y`!
        let idxB : Fin 7 := eR ⟨bB, hbB_rem⟩
        have hidxB : (eR.symm idxB).1 = bB := by simp [idxB]
        by_cases hb1_4s : b1 = b4s
        · -- `b1 = b4s` => `f1 = ∅`
          have hb1_nrem : b1 ∉ L4rem := fun h => (mem_erase.mp h).1 hb1_4s
          by_cases hb0_4s : b0 = b4s
          · -- `(0, 0)`: `ord 0 = 7, ord 1 = idxB, ord 8 = 8`
            have hb0_nrem : b0 ∉ L4rem := fun h => (mem_erase.mp h).1 hb0_4s
            let f : Fin 3 → Fin 9 := fun r => match r.1 with | 0 => ⟨7, by omega⟩ | 1 => ⟨idxB.1, by have := idxB.2; omega⟩ | _ => ⟨8, by omega⟩
            have hfinj : Function.Injective f := fun a b h => by
              have hlt := idxB.2
              fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
              all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
            obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 3 ≤ 9) f hfinj
            let ord : Fin 9 ≃ Fin 9 := (Equiv.swap (2 : Fin 9) 8).trans ord1
            have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 ((Equiv.swap (2 : Fin 9) 8) 0) = _; rw [show (Equiv.swap (2 : Fin 9) 8) 0 = 0 by decide]; exact hord1 0
            have ho1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩ := by change ord1 ((Equiv.swap (2 : Fin 9) 8) 1) = _; rw [show (Equiv.swap (2 : Fin 9) 8) 1 = 1 by decide]; exact hord1 1
            have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 ((Equiv.swap (2 : Fin 9) 8) 8) = _; rw [show (Equiv.swap (2 : Fin 9) 8) 8 = 2 by decide]; exact hord1 2
            exact close_w1_2_cfg_0_0 L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7 S hSc hS
              v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a (d3 v0) (d3 v1) rfl rfl hd3_ord hd31_le b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter
              idxB hidxB ord ho0 ho1 ho8 (fun t i ht8 => by rw [hmem_lt8_iff ord ho0 ho8 t i ht8]; fin_cases i <;> simp [hb0_nrem, hb1_nrem])
          · by_cases hb0_B : b0 = bB
            · -- `(1, 0)`: `ord 0 = 7, ord 1 = idxB, ord 8 = 8`
              let f : Fin 3 → Fin 9 := fun r => match r.1 with | 0 => ⟨7, by omega⟩ | 1 => ⟨idxB.1, by have := idxB.2; omega⟩ | _ => ⟨8, by omega⟩
              have hfinj : Function.Injective f := fun a b h => by
                have hlt := idxB.2
                fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
                all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
              obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 3 ≤ 9) f hfinj
              let ord : Fin 9 ≃ Fin 9 := (Equiv.swap (2 : Fin 9) 8).trans ord1
              have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 ((Equiv.swap (2 : Fin 9) 8) 0) = _; rw [show (Equiv.swap (2 : Fin 9) 8) 0 = 0 by decide]; exact hord1 0
              have ho1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩ := by change ord1 ((Equiv.swap (2 : Fin 9) 8) 1) = _; rw [show (Equiv.swap (2 : Fin 9) 8) 1 = 1 by decide]; exact hord1 1
              have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 ((Equiv.swap (2 : Fin 9) 8) 8) = _; rw [show (Equiv.swap (2 : Fin 9) 8) 8 = 2 by decide]; exact hord1 2
              exact close_w1_2_cfg_1_0 L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7 S hSc hS
                v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a (d3 v0) (d3 v1) rfl rfl hd3_ord hd31_le b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter
                idxB hidxB ord ho0 ho1 ho8 (fun t i ht8 => by
                  rw [hmem_lt8_iff ord ho0 ho8 t i ht8]; fin_cases i
                  · simp only [Fin.val_zero, ↓reduceIte, mem_singleton]; constructor
                    · rintro ⟨hrem, heq⟩
                      have heq' : ord t = ord 1 := heq.trans (by rw [ho1]; congr 1; exact congrArg (fun z : Fin 7 => z.1) (congrArg eR (Subtype.ext hb0_B)))
                      exact ord.injective heq'
                    · rintro rfl; refine ⟨hb0_B ▸ hbB_rem, ?_⟩
                      rw [ho1]; congr 1; exact congrArg (fun z : Fin 7 => z.1) (congrArg eR (Subtype.ext hb0_B.symm))
                  · simp [hb1_nrem])
            · -- `(2, 0)`: `ord 0 = 7, ord 1 = idxB, ord 2 = idx0, ord 8 = 8`
              have hb0_rem : b0 ∈ L4rem := mem_erase.mpr ⟨hb0_4s, hb0_L4⟩
              let idx0 : Fin 7 := eR ⟨b0, hb0_rem⟩
              have hne0B : idx0.1 ≠ idxB.1 := fun h => hb0_B (congrArg Subtype.val (eR.injective (Fin.ext h)))
              let f : Fin 4 → Fin 9 := fun r => match r.1 with
                | 0 => ⟨7, by omega⟩ | 1 => ⟨idxB.1, by have := idxB.2; omega⟩
                | 2 => ⟨idx0.1, by have := idx0.2; omega⟩ | _ => ⟨8, by omega⟩
              have hfinj : Function.Injective f := fun a b h => by
                have hltB := idxB.2; have hlt0 := idx0.2
                fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
                all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
              obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 4 ≤ 9) f hfinj
              let ord : Fin 9 ≃ Fin 9 := (Equiv.swap (3 : Fin 9) 8).trans ord1
              have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 0) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 0 = 0 by decide]; exact hord1 0
              have ho1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 1) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 1 = 1 by decide]; exact hord1 1
              have ho2 : ord 2 = ⟨idx0.1, by have := idx0.2; omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 2) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 2 = 2 by decide]; exact hord1 2
              have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 8) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 8 = 3 by decide]; exact hord1 3
              exact close_w1_2_cfg_2_0 L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7 S hSc hS
                v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a (d3 v0) (d3 v1) rfl rfl hd3_ord hd31_le b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter
                idxB hidxB ord ho0 ho1 ho8 (fun t i ht8 => by
                  rw [hmem_lt8_iff ord ho0 ho8 t i ht8]; fin_cases i
                  · simp only [Fin.val_zero, ↓reduceIte, mem_singleton]; constructor
                    · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho2.symm)
                    · rintro rfl; exact ⟨hb0_rem, ho2⟩
                  · simp [hb1_nrem])
        · -- `b1 ≠ b4s` => `b1 ∈ L4rem`, put `b1` at `ord 2` (`f1 = {2}`)!
          have hb1_rem : b1 ∈ L4rem := mem_erase.mpr ⟨hb1_4s, hb1_L4⟩
          let idx1 : Fin 7 := eR ⟨b1, hb1_rem⟩
          have hne1B : idx1.1 ≠ idxB.1 := fun h => hbB_ne_b1 (congrArg Subtype.val (eR.injective (Fin.ext h.symm)))
          by_cases hb0_4s : b0 = b4s
          · -- `(0, 2)`
            have hb0_nrem : b0 ∉ L4rem := fun h => (mem_erase.mp h).1 hb0_4s
            let f : Fin 4 → Fin 9 := fun r => match r.1 with
              | 0 => ⟨7, by omega⟩ | 1 => ⟨idxB.1, by have := idxB.2; omega⟩
              | 2 => ⟨idx1.1, by have := idx1.2; omega⟩ | _ => ⟨8, by omega⟩
            have hfinj : Function.Injective f := fun a b h => by
              have hltB := idxB.2; have hlt1 := idx1.2
              fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
              all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
            obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 4 ≤ 9) f hfinj
            let ord : Fin 9 ≃ Fin 9 := (Equiv.swap (3 : Fin 9) 8).trans ord1
            have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 0) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 0 = 0 by decide]; exact hord1 0
            have ho1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 1) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 1 = 1 by decide]; exact hord1 1
            have ho2 : ord 2 = ⟨idx1.1, by have := idx1.2; omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 2) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 2 = 2 by decide]; exact hord1 2
            have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 8) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 8 = 3 by decide]; exact hord1 3
            exact close_w1_2_cfg_0_2 L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7 S hSc hS
              v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a (d3 v0) (d3 v1) rfl rfl hd3_ord hd31_le b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter
              idxB hidxB ord ho0 ho1 ho8 (fun t i ht8 => by
                rw [hmem_lt8_iff ord ho0 ho8 t i ht8]; fin_cases i
                · simp [hb0_nrem]
                · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, mem_singleton]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho2.symm)
                  · rintro rfl; exact ⟨hb1_rem, ho2⟩)
          · by_cases hb0_B : b0 = bB
            · -- `(1, 2)`
              let f : Fin 4 → Fin 9 := fun r => match r.1 with
                | 0 => ⟨7, by omega⟩ | 1 => ⟨idxB.1, by have := idxB.2; omega⟩
                | 2 => ⟨idx1.1, by have := idx1.2; omega⟩ | _ => ⟨8, by omega⟩
              have hfinj : Function.Injective f := fun a b h => by
                have hltB := idxB.2; have hlt1 := idx1.2
                fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
                all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
              obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 4 ≤ 9) f hfinj
              let ord : Fin 9 ≃ Fin 9 := (Equiv.swap (3 : Fin 9) 8).trans ord1
              have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 0) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 0 = 0 by decide]; exact hord1 0
              have ho1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 1) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 1 = 1 by decide]; exact hord1 1
              have ho2 : ord 2 = ⟨idx1.1, by have := idx1.2; omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 2) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 2 = 2 by decide]; exact hord1 2
              have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 8) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 8 = 3 by decide]; exact hord1 3
              exact close_w1_2_cfg_1_2 L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7 S hSc hS
                v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a (d3 v0) (d3 v1) rfl rfl hd3_ord hd31_le b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter
                idxB hidxB ord ho0 ho1 ho8 (fun t i ht8 => by
                  rw [hmem_lt8_iff ord ho0 ho8 t i ht8]; fin_cases i
                  · simp only [Fin.val_zero, ↓reduceIte, mem_singleton]; constructor
                    · rintro ⟨_, heq⟩
                      exact ord.injective (heq.trans (by rw [ho1]; congr 1; exact congrArg (fun z : Fin 7 => z.1) (congrArg eR (Subtype.ext hb0_B))))
                    · rintro rfl; refine ⟨hb0_B ▸ hbB_rem, ?_⟩
                      rw [ho1]; congr 1; exact congrArg (fun z : Fin 7 => z.1) (congrArg eR (Subtype.ext hb0_B.symm))
                  · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, mem_singleton]; constructor
                    · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho2.symm)
                    · rintro rfl; exact ⟨hb1_rem, ho2⟩)
            · by_cases hb0_1 : b0 = b1
              · -- `(2, 2)`
                let f : Fin 4 → Fin 9 := fun r => match r.1 with
                  | 0 => ⟨7, by omega⟩ | 1 => ⟨idxB.1, by have := idxB.2; omega⟩
                  | 2 => ⟨idx1.1, by have := idx1.2; omega⟩ | _ => ⟨8, by omega⟩
                have hfinj : Function.Injective f := fun a b h => by
                  have hltB := idxB.2; have hlt1 := idx1.2
                  fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
                  all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
                obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 4 ≤ 9) f hfinj
                let ord : Fin 9 ≃ Fin 9 := (Equiv.swap (3 : Fin 9) 8).trans ord1
                have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 0) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 0 = 0 by decide]; exact hord1 0
                have ho1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 1) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 1 = 1 by decide]; exact hord1 1
                have ho2 : ord 2 = ⟨idx1.1, by have := idx1.2; omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 2) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 2 = 2 by decide]; exact hord1 2
                have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 8) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 8 = 3 by decide]; exact hord1 3
                exact close_w1_2_cfg_2_2 L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7 S hSc hS
                  v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a (d3 v0) (d3 v1) rfl rfl hd3_ord hd31_le b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter
                  idxB hidxB ord ho0 ho1 ho8 (fun t i ht8 => by
                    rw [hmem_lt8_iff ord ho0 ho8 t i ht8]; fin_cases i
                    · simp only [Fin.val_zero, ↓reduceIte, mem_singleton]; constructor
                      · rintro ⟨_, heq⟩
                        exact ord.injective (heq.trans (by rw [ho2]; congr 1; exact congrArg (fun z : Fin 7 => z.1) (congrArg eR (Subtype.ext hb0_1))))
                      · rintro rfl; refine ⟨hb0_1 ▸ hb1_rem, ?_⟩
                        rw [ho2]; congr 1; exact congrArg (fun z : Fin 7 => z.1) (congrArg eR (Subtype.ext hb0_1.symm))
                    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, mem_singleton]; constructor
                      · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho2.symm)
                      · rintro rfl; exact ⟨hb1_rem, ho2⟩)
              · -- `(3, 2)`
                have hb0_rem : b0 ∈ L4rem := mem_erase.mpr ⟨hb0_4s, hb0_L4⟩
                let idx0 : Fin 7 := eR ⟨b0, hb0_rem⟩
                have hne0B : idx0.1 ≠ idxB.1 := fun h => hb0_B (congrArg Subtype.val (eR.injective (Fin.ext h)))
                have hne01 : idx0.1 ≠ idx1.1 := fun h => hb0_1 (congrArg Subtype.val (eR.injective (Fin.ext h)))
                let f : Fin 5 → Fin 9 := fun r => match r.1 with
                  | 0 => ⟨7, by omega⟩ | 1 => ⟨idxB.1, by have := idxB.2; omega⟩
                  | 2 => ⟨idx1.1, by have := idx1.2; omega⟩ | 3 => ⟨idx0.1, by have := idx0.2; omega⟩
                  | _ => ⟨8, by omega⟩
                have hfinj : Function.Injective f := fun a b h => by
                  have hltB := idxB.2; have hlt1 := idx1.2; have hlt0 := idx0.2
                  fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
                  all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
                obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 5 ≤ 9) f hfinj
                let ord : Fin 9 ≃ Fin 9 := (Equiv.swap (4 : Fin 9) 8).trans ord1
                have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 0) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 0 = 0 by decide]; exact hord1 0
                have ho1 : ord 1 = ⟨idxB.1, by have := idxB.2; omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 1) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 1 = 1 by decide]; exact hord1 1
                have ho2 : ord 2 = ⟨idx1.1, by have := idx1.2; omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 2) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 2 = 2 by decide]; exact hord1 2
                have ho3 : ord 3 = ⟨idx0.1, by have := idx0.2; omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 3) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 3 = 3 by decide]; exact hord1 3
                have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 8) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 8 = 4 by decide]; exact hord1 4
                exact close_w1_2_cfg_3_2 L hsize hlin hcov hb4 hMcore hn4 b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7 S hSc hS
                  v0 v1 hv01 hP_pair hv0_d4 hv1_d4 hv0_nb3a hv1_nb3a (d3 v0) (d3 v1) rfl rfl hd3_ord hd31_le b1 hb1_L4 hv1_b1 bB hbB_rem hbB_inter
                  idxB hidxB ord ho0 ho1 ho8 (fun t i ht8 => by
                    rw [hmem_lt8_iff ord ho0 ho8 t i ht8]; fin_cases i
                    · simp only [Fin.val_zero, ↓reduceIte, mem_singleton]; constructor
                      · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho3.symm)
                      · rintro rfl; exact ⟨hb0_rem, ho3⟩
                    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, mem_singleton]; constructor
                      · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho2.symm)
                      · rintro rfl; exact ⟨hb1_rem, ho2⟩)
      · -- `W1 = 3`: `c2 = 56` => ALL 8 four-blocks pairwise intersect AND `Bv 0, Bv 1, Bv 2` pairwise distinct!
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
        -- Partition `P` into `A0 := P \ b3b` (`d3 = 0`) and `A1 := P ∩ b3b` (`d3 = 1`)
        let A0 := P \ b3b
        let A1 := P ∩ b3b
        have hA_disj : Disjoint A0 A1 := disjoint_sdiff_inter P b3b
        have hA_un : A0 ∪ A1 = P := sdiff_union_inter P b3b
        obtain ⟨xs0, hxs0_inj, hxs0_ran, hxs0_A, hxs0_B⟩ := enum_partition_2 A0 A1 hA_disj
        have hcard3 : A0.card + A1.card = 3 := by rw [← card_union_of_disjoint hA_disj, hA_un]; exact hP3
        let eq3 : Fin 3 ≃ Fin (A0.card + A1.card) := finCongr hcard3.symm
        let xs_raw : Fin 3 → Fin 13 := fun i => xs0 (eq3 i)
        have hxsr_inj : Function.Injective xs_raw := hxs0_inj.comp eq3.injective
        have hxsr_P : ∀ i : Fin 3, xs_raw i ∈ P := fun i => by rw [← hA_un]; exact (hxs0_ran _).mpr ⟨eq3 i, rfl⟩
        have hxsr_cov : ∀ v : Fin 13, d4 v ≤ 1 → ∃ i : Fin 3, xs_raw i = v := fun v hv => by
          have hm : v ∈ A0 ∪ A1 := hA_un.symm ▸ mem_filter.mpr ⟨mem_univ v, hv⟩
          obtain ⟨j, hj⟩ := (hxs0_ran v).mp hm
          exact ⟨eq3.symm j, by simp [xs_raw, hj]⟩
        have hxsr_d4 : ∀ i : Fin 3, d4 (xs_raw i) = 1 := fun i => (mem_filter.mp (show xs_raw i ∈ W1 from hW1_eq_P.symm ▸ hxsr_P i)).2
        have hxsr_d3 : ∀ i : Fin 3, d3 (xs_raw i) = if i.1 < A0.card then 0 else 1 := fun i => by
          rw [hP_d3_eq _ (hxsr_P i)]
          by_cases hlt : i.1 < A0.card
          · have hmA0 : xs_raw i ∈ A0 := (hxs0_A (eq3 i)).mpr (by simpa [eq3] using hlt)
            rw [if_pos hlt, if_neg (mem_sdiff.mp hmA0).2]
          · have hmA1 : xs_raw i ∈ A1 := (hxs0_B (eq3 i)).mpr (by simpa [eq3] using (show A0.card ≤ i.1 by omega))
            rw [if_neg hlt, if_pos (mem_inter.mp hmA1).2]
        have hblk_ex : ∀ v ∈ P, ∃ B ∈ L4, v ∈ B := fun v hv => by
          have hd1 : d4 v = 1 := (mem_filter.mp (show v ∈ W1 from hW1_eq_P.symm ▸ hv)).2
          obtain ⟨B, hB⟩ := Finset.card_pos.mp (by change 0 < d4 v; omega : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card)
          exact ⟨B, mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_filter.mp hB).2.1⟩, (mem_filter.mp hB).2.2⟩
        let B_of : Fin 13 → Block13 := fun v => if h : v ∈ P then (hblk_ex v h).choose else ∅
        have hB_L4 : ∀ v (h : v ∈ P), B_of v ∈ L4 := fun v h => by simp only [B_of, dif_pos h]; exact (hblk_ex v h).choose_spec.1
        have hB_mem : ∀ v (h : v ∈ P), v ∈ B_of v := fun v h => by simp only [B_of, dif_pos h]; exact (hblk_ex v h).choose_spec.2
        have hB_inj : ∀ u v, u ∈ P → v ∈ P → B_of u = B_of v → u = v := fun u v hu hv heq => by
          by_contra hne
          exact hW1_dist hne (mem_filter.mp (show u ∈ W1 from hW1_eq_P.symm ▸ hu)).2 (mem_filter.mp (show v ∈ W1 from hW1_eq_P.symm ▸ hv)).2
            (hB_L4 u hu) (hB_mem u hu) (heq ▸ hB_mem v hv)
        have huniq_P : ∀ v ∈ P, ∀ a ∈ L4, v ∈ a → a = B_of v := fun v hv a ha hva => by
          by_contra hne
          have hd1 : d4 v = 1 := (mem_filter.mp (show v ∈ W1 from hW1_eq_P.symm ▸ hv)).2
          have h2 : 2 ≤ d4 v := by
            have hsub : ({a, B_of v} : Finset Block13) ⊆ L.filter fun x => x.card = 4 ∧ v ∈ x := by
              intro x hx; rcases mem_insert.mp hx with rfl | hx
              · exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2, hva⟩
              · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨(mem_filter.mp (hB_L4 v hv)).1, (mem_filter.mp (hB_L4 v hv)).2, hB_mem v hv⟩
            exact (by rw [card_pair hne] : 2 ≤ ({a, B_of v} : Finset Block13).card).trans (card_le_card hsub)
          omega
        -- Helper for `hforb_iff` in `c0first` (`ord 0 = 8, ord 1 = 7`)
        have hforb_c0f : ∀ (xs : Fin 3 → Fin 13) (hxsP : ∀ i, xs i ∈ P) (ord : Fin 9 ≃ Fin 9),
            ord 0 = ⟨8, by omega⟩ → ord 1 = ⟨7, by omega⟩ →
            ∀ (t : Fin 9) (i : Fin 3),
              (∃ b : ↑L3, c3 b = ord t ∧ xs i ∈ b.1) ↔
                (t = 0 ∧ (B_of (xs i) = b4s ∨ xs i ∈ b3b)) ∨
                (∃ h : B_of (xs i) ∈ L4rem, ord t = ⟨(eR ⟨B_of (xs i), h⟩).1, by have := (eR ⟨_, h⟩).2; omega⟩) := by
          intro xs hxsP ord ho0 ho1 t i
          constructor
          · rintro ⟨b, hbc, hxb⟩
            by_cases ht0 : t = 0
            · left; refine ⟨ht0, ?_⟩
              rcases h2blk8 b (hbc.trans (ht0 ▸ ho0)) with h4 | h3
              · left; exact (huniq_P (xs i) (hxsP i) b4s hb4s (h4 ▸ hxb)).symm
              · right; exact h3 ▸ hxb
            · by_cases ht1 : t = 1
              · exfalso; have := h1blk7 b (hbc.trans (ht1 ▸ ho1)); exact hP_nb3a (xs i) (hxsP i) (this ▸ hxb)
              · right
                have hlt7 : (ord t).1 < 7 := by
                  have hne8 : ord t ≠ ⟨8, by omega⟩ := fun h => ht0 (ord.injective (h.trans ho0.symm))
                  have hne7 : ord t ≠ ⟨7, by omega⟩ := fun h => ht1 (ord.injective (h.trans ho1.symm))
                  have := (ord t).2; by_contra hge
                  by_cases h7 : (ord t).1 = 7; exact hne7 (Fin.ext h7); exact hne8 (Fin.ext (by dsimp only; omega))
                let j7 : Fin 7 := ⟨(ord t).1, hlt7⟩
                have hb_eq : b.1 = (eR.symm j7).1 := h1blkR j7 b (hbc.trans (Fin.ext rfl))
                have hb_rem : b.1 ∈ L4rem := hb_eq ▸ (eR.symm j7).2
                have hb_B : b.1 = B_of (xs i) := huniq_P (xs i) (hxsP i) b.1 (mem_erase.mp hb_rem).2 hxb
                refine ⟨hb_B ▸ hb_rem, ?_⟩
                have he : (⟨B_of (xs i), hb_B ▸ hb_rem⟩ : ↑L4rem) = eR.symm j7 := Subtype.ext (hb_B.symm.trans hb_eq)
                apply Fin.ext; dsimp only; rw [he, Equiv.apply_symm_apply]
          · rintro (⟨rfl, h4 | h3⟩ | ⟨hrem, hord_eq⟩)
            · obtain ⟨hL3, hc⟩ := hb4s_c3; exact ⟨⟨b4s, hL3⟩, hc.trans ho0.symm, h4 ▸ hB_mem (xs i) (hxsP i)⟩
            · obtain ⟨hL3, hc⟩ := hb3b_c3; exact ⟨⟨b3b, hL3⟩, hc.trans ho0.symm, h3⟩
            · have hL3 : B_of (xs i) ∈ L3 := by dsimp only [L3]; rw [hL3_sp]; exact mem_union_left _ (mem_erase.mp hrem).2
              exact ⟨⟨B_of (xs i), hL3⟩, (hc3_R ⟨B_of (xs i), hL3⟩ hrem).trans hord_eq.symm, hB_mem (xs i) (hxsP i)⟩
        -- Helper for `hforb_lt8` in `c0last` (`ord 0 = 7, ord 8 = 8`)
        have hforb_c0l : ∀ (xs : Fin 3 → Fin 13) (hxsP : ∀ i, xs i ∈ P) (ord : Fin 9 ≃ Fin 9),
            ord 0 = ⟨7, by omega⟩ → ord 8 = ⟨8, by omega⟩ →
            ∀ (t : Fin 9) (i : Fin 3), t.1 < 8 →
              ((∃ b : ↑L3, c3 b = ord t ∧ xs i ∈ b.1) ↔
                ∃ h : B_of (xs i) ∈ L4rem, ord t = ⟨(eR ⟨B_of (xs i), h⟩).1, by have := (eR ⟨_, h⟩).2; omega⟩) := by
          intro xs hxsP ord ho0 ho8 t i ht8
          have hne8 : ord t ≠ ⟨8, by omega⟩ := fun h => by have := ord.injective (h.trans ho8.symm); omega
          constructor
          · rintro ⟨b, hbc, hxb⟩
            by_cases ht0 : t = 0
            · exfalso; have := h1blk7 b (hbc.trans (ht0 ▸ ho0)); exact hP_nb3a (xs i) (hxsP i) (this ▸ hxb)
            · have hlt7 : (ord t).1 < 7 := by
                have hne7 : ord t ≠ ⟨7, by omega⟩ := fun h => ht0 (ord.injective (h.trans ho0.symm))
                have := (ord t).2; by_contra hge
                by_cases h7 : (ord t).1 = 7; exact hne7 (Fin.ext h7); exact hne8 (Fin.ext (by dsimp only; omega))
              let j7 : Fin 7 := ⟨(ord t).1, hlt7⟩
              have hb_eq : b.1 = (eR.symm j7).1 := h1blkR j7 b (hbc.trans (Fin.ext rfl))
              have hb_rem : b.1 ∈ L4rem := hb_eq ▸ (eR.symm j7).2
              have hb_B : b.1 = B_of (xs i) := huniq_P (xs i) (hxsP i) b.1 (mem_erase.mp hb_rem).2 hxb
              refine ⟨hb_B ▸ hb_rem, ?_⟩
              have he : (⟨B_of (xs i), hb_B ▸ hb_rem⟩ : ↑L4rem) = eR.symm j7 := Subtype.ext (hb_B.symm.trans hb_eq)
              apply Fin.ext; dsimp only; rw [he, Equiv.apply_symm_apply]
          · rintro ⟨hrem, hord_eq⟩
            have hL3 : B_of (xs i) ∈ L3 := by dsimp only [L3]; rw [hL3_sp]; exact mem_union_left _ (mem_erase.mp hrem).2
            exact ⟨⟨B_of (xs i), hL3⟩, (hc3_R ⟨B_of (xs i), hL3⟩ hrem).trans hord_eq.symm, hB_mem (xs i) (hxsP i)⟩
        have hA0_le3 : A0.card ≤ 3 := by omega
        -- Split on `A0.card ∈ {3, 2, 1, 0}`!
        rcases (show A0.card = 3 ∨ A0.card = 2 ∨ A0.card = 1 ∨ A0.card = 0 by omega) with hA3 | hA2 | hA1 | hA0
        · -- `(10, 10, 10)`: `A0.card = 3`, all 3 have `d3 = 0`!
          -- Permute `xs_raw` so if any `B_of (xs_raw i) = b4s`, it sits at index 0!
          let pi : Fin 3 ≃ Fin 3 :=
            if B_of (xs_raw 1) = b4s then Equiv.swap 0 1
            else if B_of (xs_raw 2) = b4s then Equiv.swap 0 2
            else Equiv.refl (Fin 3)
          let xs : Fin 3 → Fin 13 := fun i => xs_raw (pi i)
          have hxs_inj : Function.Injective xs := hxsr_inj.comp pi.injective
          have hxs_P : ∀ i, xs i ∈ P := fun i => hxsr_P (pi i)
          have hxs_cov : ∀ v, d4 v ≤ 1 → ∃ i : Fin 3, xs i = v := fun v hv => by
            obtain ⟨j, hj⟩ := hxsr_cov v hv; exact ⟨pi.symm j, by simp [xs, hj]⟩
          have hxs_d4 : ∀ i, d4 (xs i) = 1 := fun i => hxsr_d4 (pi i)
          have hxs_nb3b : ∀ i, xs i ∉ b3b := fun i hm => by
            have := hxsr_d3 (pi i); rw [hP_d3_eq _ (hxs_P i), if_pos hm] at this
            have hlt : (pi i).1 < A0.card := by have := (pi i).2; omega
            rw [if_pos hlt] at this; omega
          have hxs_d3 : ∀ i : Fin 3, d3 (xs i) = if i.1 < 2 then 0 else 0 := fun i => by
            rw [hP_d3_eq _ (hxs_P i), if_neg (hxs_nb3b i)]; split_ifs <;> rfl
          have hB1_ne : B_of (xs 1) ≠ b4s := by
            dsimp only [xs, pi]; split_ifs with h1 h2
            · intro h; exact (by decide : (0 : Fin 3) ≠ 1) (hxsr_inj (hB_inj _ _ (hxsr_P 0) (hxsr_P 1) (h.trans h1.symm)))
            · exact h1
            · exact h1
          have hB2_ne : B_of (xs 2) ≠ b4s := by
            dsimp only [xs, pi]; split_ifs with h1 h2
            · intro h; exact (by decide : (2 : Fin 3) ≠ 1) (hxsr_inj (hB_inj _ _ (hxsr_P 2) (hxsr_P 1) (h.trans h1.symm)))
            · intro h; exact (by decide : (0 : Fin 3) ≠ 2) (hxsr_inj (hB_inj _ _ (hxsr_P 0) (hxsr_P 2) (h.trans h2.symm)))
            · exact h2
          have hB1_rem : B_of (xs 1) ∈ L4rem := mem_erase.mpr ⟨hB1_ne, hB_L4 _ (hxs_P 1)⟩
          have hB2_rem : B_of (xs 2) ∈ L4rem := mem_erase.mpr ⟨hB2_ne, hB_L4 _ (hxs_P 2)⟩
          let j1 : Fin 7 := eR ⟨B_of (xs 1), hB1_rem⟩
          let j2 : Fin 7 := eR ⟨B_of (xs 2), hB2_rem⟩
          have hne12 : j1.1 ≠ j2.1 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hxs_inj (hB_inj _ _ (hxs_P 1) (hxs_P 2) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
          by_cases hB0 : B_of (xs 0) = b4s
          · have hB0_nrem : B_of (xs 0) ∉ L4rem := fun h => (mem_erase.mp h).1 hB0
            let f : Fin 4 → Fin 9 := fun r => match r.1 with
              | 0 => ⟨8, by omega⟩ | 1 => ⟨7, by omega⟩ | 2 => ⟨j1.1, by have := j1.2; omega⟩ | _ => ⟨j2.1, by have := j2.2; omega⟩
            have hfinj : Function.Injective f := fun a b h => by
              have hlt1 := j1.2; have hlt2 := j2.2
              fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
              all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
            obtain ⟨ord, hord⟩ := exists_perm_of_inj (by omega : 4 ≤ 9) f hfinj
            exact close_case2_w1_3_c0first L hsize hlin hcov hb4 hMcore hn4 hall b3a b3b b4s hb3a_c hb3b_c hb4s eR c3 hc3 h1blkR hc3_R' h1blk7 h2blk8 hb4s_c3' hb3b_c3'
              S hSc hS xs hxs_inj hxs_cov hxs_d4 (fun i => hP_nb3a _ (hxs_P i)) (fun i => B_of (xs i)) (fun i => hB_L4 _ (hxs_P i)) (fun i => hB_mem _ (hxs_P i))
              0 (by omega) hxs_d3 ord (hord 0) (hord 1)
              (fun i : Fin 3 => match i.1 with | 0 => ({0} : Finset (Fin 9)) | 1 => ({2} : Finset (Fin 9)) | _ => ({3} : Finset (Fin 9)))
              (fun t : Fin 9 => match t.1 with
          | 0 => ({1, 2} : Finset (Fin 3))
          | 1 => ({0, 1, 2} : Finset (Fin 3))
          | 2 => ({0, 2} : Finset (Fin 3))
          | 3 => ({0, 1} : Finset (Fin 3))
          | 4 => ({0, 1, 2} : Finset (Fin 3))
          | 5 => ({0, 1} : Finset (Fin 3))
          | 6 => ({2} : Finset (Fin 3))
          | 7 => ({1} : Finset (Fin 3))
          | _ => ({2} : Finset (Fin 3)))
              (fun t i => by
                rw [hforb_c0f xs hxs_P ord (hord 0) (hord 1) t i]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
                · simp [hB0, hxs_nb3b 0, L4rem]
                · simp only [Fin.val_one, mem_singleton, hB1_ne, hxs_nb3b 1, or_self, and_false, false_or]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans (hord 2).symm)
                  · rintro rfl; exact ⟨hB1_rem, hord 2⟩
                · simp only [Fin.val_two, mem_singleton, hB2_ne, hxs_nb3b 2, or_self, and_false, false_or]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans (hord 3).symm)
                  · rintro rfl; exact ⟨hB2_rem, hord 3⟩)
              (by decide) (by decide) (by decide)
          · have hB0_rem : B_of (xs 0) ∈ L4rem := mem_erase.mpr ⟨hB0, hB_L4 _ (hxs_P 0)⟩
            let j0 : Fin 7 := eR ⟨B_of (xs 0), hB0_rem⟩
            have hne01 : j0.1 ≠ j1.1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hxs_inj (hB_inj _ _ (hxs_P 0) (hxs_P 1) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
            have hne02 : j0.1 ≠ j2.1 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hxs_inj (hB_inj _ _ (hxs_P 0) (hxs_P 2) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
            let f : Fin 5 → Fin 9 := fun r => match r.1 with
              | 0 => ⟨8, by omega⟩ | 1 => ⟨7, by omega⟩ | 2 => ⟨j0.1, by have := j0.2; omega⟩
              | 3 => ⟨j1.1, by have := j1.2; omega⟩ | _ => ⟨j2.1, by have := j2.2; omega⟩
            have hfinj : Function.Injective f := fun a b h => by
              have hlt0 := j0.2; have hlt1 := j1.2; have hlt2 := j2.2
              fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
              all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
            obtain ⟨ord, hord⟩ := exists_perm_of_inj (by omega : 5 ≤ 9) f hfinj
            exact close_case2_w1_3_c0first L hsize hlin hcov hb4 hMcore hn4 hall b3a b3b b4s hb3a_c hb3b_c hb4s eR c3 hc3 h1blkR hc3_R' h1blk7 h2blk8 hb4s_c3' hb3b_c3'
              S hSc hS xs hxs_inj hxs_cov hxs_d4 (fun i => hP_nb3a _ (hxs_P i)) (fun i => B_of (xs i)) (fun i => hB_L4 _ (hxs_P i)) (fun i => hB_mem _ (hxs_P i))
              0 (by omega) hxs_d3 ord (hord 0) (hord 1)
              (fun i : Fin 3 => match i.1 with | 0 => ({2} : Finset (Fin 9)) | 1 => ({3} : Finset (Fin 9)) | _ => ({4} : Finset (Fin 9)))
              (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1, 2} : Finset (Fin 3))
          | 1 => ({0, 1, 2} : Finset (Fin 3))
          | 2 => ({1, 2} : Finset (Fin 3))
          | 3 => ({0, 2} : Finset (Fin 3))
          | 4 => ({0, 1} : Finset (Fin 3))
          | 5 => ({0, 1} : Finset (Fin 3))
          | 6 => ({2} : Finset (Fin 3))
          | 7 => ({1} : Finset (Fin 3))
          | _ => ({2} : Finset (Fin 3)))
              (fun t i => by
                rw [hforb_c0f xs hxs_P ord (hord 0) (hord 1) t i]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
                · simp only [Fin.val_zero, mem_singleton, hB0, hxs_nb3b 0, or_self, and_false, false_or]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans (hord 2).symm)
                  · rintro rfl; exact ⟨hB0_rem, hord 2⟩
                · simp only [Fin.val_one, mem_singleton, hB1_ne, hxs_nb3b 1, or_self, and_false, false_or]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans (hord 3).symm)
                  · rintro rfl; exact ⟨hB1_rem, hord 3⟩
                · simp only [Fin.val_two, mem_singleton, hB2_ne, hxs_nb3b 2, or_self, and_false, false_or]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans (hord 4).symm)
                  · rintro rfl; exact ⟨hB2_rem, hord 4⟩)
              (by decide) (by decide) (by decide)
        · -- `(10, 10, 11)`: `A0.card = 2`, swap `0, 1` if `B_of (xs_raw 1) = b4s`!
          let pi : Fin 3 ≃ Fin 3 := if B_of (xs_raw 1) = b4s then Equiv.swap 0 1 else Equiv.refl (Fin 3)
          let xs : Fin 3 → Fin 13 := fun i => xs_raw (pi i)
          have hxs_inj : Function.Injective xs := hxsr_inj.comp pi.injective
          have hxs_P : ∀ i, xs i ∈ P := fun i => hxsr_P (pi i)
          have hxs_cov : ∀ v, d4 v ≤ 1 → ∃ i : Fin 3, xs i = v := fun v hv => by
            obtain ⟨j, hj⟩ := hxsr_cov v hv; exact ⟨pi.symm j, by simp [xs, hj]⟩
          have hxs_d4 : ∀ i, d4 (xs i) = 1 := fun i => hxsr_d4 (pi i)
          have hxs_d3 : ∀ i : Fin 3, d3 (xs i) = if i.1 < 2 then 0 else 1 := fun i => by
            have h := hxsr_d3 (pi i); rw [hA2] at h; rw [show xs i = xs_raw (pi i) from rfl, h]
            by_cases hpi : B_of (xs_raw 1) = b4s
            · simp only [pi, if_pos hpi]; fin_cases i <;> decide
            · simp only [pi, if_neg hpi]; fin_cases i <;> decide
          have hxs0_nb3b : xs 0 ∉ b3b := fun hm => by have := hxs_d3 0; rw [hP_d3_eq _ (hxs_P 0), if_pos hm] at this; simp at this
          have hxs1_nb3b : xs 1 ∉ b3b := fun hm => by have := hxs_d3 1; rw [hP_d3_eq _ (hxs_P 1), if_pos hm] at this; simp at this
          have hxs2_b3b : xs 2 ∈ b3b := by by_contra h; have := hxs_d3 2; rw [hP_d3_eq _ (hxs_P 2), if_neg h] at this; simp at this
          have hB1_ne : B_of (xs 1) ≠ b4s := by
            dsimp only [xs, pi]; split_ifs with h1
            · intro h; exact (by decide : (0 : Fin 3) ≠ 1) (hxsr_inj (hB_inj _ _ (hxsr_P 0) (hxsr_P 1) (h.trans h1.symm)))
            · exact h1
          have hB1_rem : B_of (xs 1) ∈ L4rem := mem_erase.mpr ⟨hB1_ne, hB_L4 _ (hxs_P 1)⟩
          let j1 : Fin 7 := eR ⟨B_of (xs 1), hB1_rem⟩
          by_cases hB0 : B_of (xs 0) = b4s
          · have hB0_nrem : B_of (xs 0) ∉ L4rem := fun h => (mem_erase.mp h).1 hB0
            have hB2_ne : B_of (xs 2) ≠ b4s := fun h => (by decide : (2 : Fin 3) ≠ 0) (hxs_inj (hB_inj _ _ (hxs_P 2) (hxs_P 0) (h.trans hB0.symm)))
            have hB2_rem : B_of (xs 2) ∈ L4rem := mem_erase.mpr ⟨hB2_ne, hB_L4 _ (hxs_P 2)⟩
            let j2 : Fin 7 := eR ⟨B_of (xs 2), hB2_rem⟩
            have hne12 : j1.1 ≠ j2.1 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hxs_inj (hB_inj _ _ (hxs_P 1) (hxs_P 2) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
            let f : Fin 4 → Fin 9 := fun r => match r.1 with
              | 0 => ⟨8, by omega⟩ | 1 => ⟨7, by omega⟩ | 2 => ⟨j1.1, by have := j1.2; omega⟩ | _ => ⟨j2.1, by have := j2.2; omega⟩
            have hfinj : Function.Injective f := fun a b h => by
              have hlt1 := j1.2; have hlt2 := j2.2
              fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
              all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
            obtain ⟨ord, hord⟩ := exists_perm_of_inj (by omega : 4 ≤ 9) f hfinj
            exact close_case2_w1_3_c0first L hsize hlin hcov hb4 hMcore hn4 hall b3a b3b b4s hb3a_c hb3b_c hb4s eR c3 hc3 h1blkR hc3_R' h1blk7 h2blk8 hb4s_c3' hb3b_c3'
              S hSc hS xs hxs_inj hxs_cov hxs_d4 (fun i => hP_nb3a _ (hxs_P i)) (fun i => B_of (xs i)) (fun i => hB_L4 _ (hxs_P i)) (fun i => hB_mem _ (hxs_P i))
              1 (by omega) hxs_d3 ord (hord 0) (hord 1)
              (fun i : Fin 3 => match i.1 with | 0 => ({0} : Finset (Fin 9)) | 1 => ({2} : Finset (Fin 9)) | _ => ({0, 3} : Finset (Fin 9)))
              (fun t : Fin 9 => match t.1 with
          | 0 => ({1} : Finset (Fin 3))
          | 1 => ({0, 1, 2} : Finset (Fin 3))
          | 2 => ({0, 2} : Finset (Fin 3))
          | 3 => ({0, 1} : Finset (Fin 3))
          | 4 => ({0, 1} : Finset (Fin 3))
          | 5 => ({0, 1} : Finset (Fin 3))
          | 6 => ({2} : Finset (Fin 3))
          | 7 => ({1} : Finset (Fin 3))
          | _ => ({2} : Finset (Fin 3)))
              (fun t i => by
                rw [hforb_c0f xs hxs_P ord (hord 0) (hord 1) t i]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
                · simp [hB0, hxs0_nb3b, L4rem]
                · simp only [Fin.val_one, mem_singleton, hB1_ne, hxs1_nb3b, or_self, and_false, false_or]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans (hord 2).symm)
                  · rintro rfl; exact ⟨hB1_rem, hord 2⟩
                · simp only [Fin.val_two, mem_insert, mem_singleton, hxs2_b3b, or_true, and_true]; constructor
                  · rintro (rfl | ⟨_, heq⟩); exact Or.inl rfl; exact Or.inr (ord.injective (heq.trans (hord 3).symm))
                  · rintro (rfl | rfl); exact Or.inl rfl; exact Or.inr ⟨hB2_rem, hord 3⟩)
              (by decide) (by decide) (by decide)
          · have hB0_rem : B_of (xs 0) ∈ L4rem := mem_erase.mpr ⟨hB0, hB_L4 _ (hxs_P 0)⟩
            let j0 : Fin 7 := eR ⟨B_of (xs 0), hB0_rem⟩
            have hne01 : j0.1 ≠ j1.1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hxs_inj (hB_inj _ _ (hxs_P 0) (hxs_P 1) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
            by_cases hB2 : B_of (xs 2) = b4s
            · have hB2_nrem : B_of (xs 2) ∉ L4rem := fun h => (mem_erase.mp h).1 hB2
              let f : Fin 4 → Fin 9 := fun r => match r.1 with
                | 0 => ⟨8, by omega⟩ | 1 => ⟨7, by omega⟩ | 2 => ⟨j0.1, by have := j0.2; omega⟩ | _ => ⟨j1.1, by have := j1.2; omega⟩
              have hfinj : Function.Injective f := fun a b h => by
                have hlt0 := j0.2; have hlt1 := j1.2
                fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
                all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
              obtain ⟨ord, hord⟩ := exists_perm_of_inj (by omega : 4 ≤ 9) f hfinj
              exact close_case2_w1_3_c0first L hsize hlin hcov hb4 hMcore hn4 hall b3a b3b b4s hb3a_c hb3b_c hb4s eR c3 hc3 h1blkR hc3_R' h1blk7 h2blk8 hb4s_c3' hb3b_c3'
                S hSc hS xs hxs_inj hxs_cov hxs_d4 (fun i => hP_nb3a _ (hxs_P i)) (fun i => B_of (xs i)) (fun i => hB_L4 _ (hxs_P i)) (fun i => hB_mem _ (hxs_P i))
                1 (by omega) hxs_d3 ord (hord 0) (hord 1)
                (fun i : Fin 3 => match i.1 with | 0 => ({2} : Finset (Fin 9)) | 1 => ({3} : Finset (Fin 9)) | _ => ({0} : Finset (Fin 9)))
                (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 3))
          | 1 => ({0, 1, 2} : Finset (Fin 3))
          | 2 => ({1, 2} : Finset (Fin 3))
          | 3 => ({0, 2} : Finset (Fin 3))
          | 4 => ({0, 1} : Finset (Fin 3))
          | 5 => ({0, 1} : Finset (Fin 3))
          | 6 => ({2} : Finset (Fin 3))
          | 7 => ({1} : Finset (Fin 3))
          | _ => (∅ : Finset (Fin 3)))
                (fun t i => by
                  rw [hforb_c0f xs hxs_P ord (hord 0) (hord 1) t i]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
                  · simp only [Fin.val_zero, mem_singleton, hB0, hxs0_nb3b, or_self, and_false, false_or]; constructor
                    · rintro ⟨_, heq⟩; exact ord.injective (heq.trans (hord 2).symm)
                    · rintro rfl; exact ⟨hB0_rem, hord 2⟩
                  · simp only [Fin.val_one, mem_singleton, hB1_ne, hxs1_nb3b, or_self, and_false, false_or]; constructor
                    · rintro ⟨_, heq⟩; exact ord.injective (heq.trans (hord 3).symm)
                    · rintro rfl; exact ⟨hB1_rem, hord 3⟩
                  · simp [hB2, hxs2_b3b, L4rem])
                (by decide) (by decide) (by decide)
            · have hB2_rem : B_of (xs 2) ∈ L4rem := mem_erase.mpr ⟨hB2, hB_L4 _ (hxs_P 2)⟩
              let j2 : Fin 7 := eR ⟨B_of (xs 2), hB2_rem⟩
              have hne02 : j0.1 ≠ j2.1 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hxs_inj (hB_inj _ _ (hxs_P 0) (hxs_P 2) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
              have hne12 : j1.1 ≠ j2.1 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hxs_inj (hB_inj _ _ (hxs_P 1) (hxs_P 2) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
              let f : Fin 5 → Fin 9 := fun r => match r.1 with
                | 0 => ⟨8, by omega⟩ | 1 => ⟨7, by omega⟩ | 2 => ⟨j0.1, by have := j0.2; omega⟩
                | 3 => ⟨j1.1, by have := j1.2; omega⟩ | _ => ⟨j2.1, by have := j2.2; omega⟩
              have hfinj : Function.Injective f := fun a b h => by
                have hlt0 := j0.2; have hlt1 := j1.2; have hlt2 := j2.2
                fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
                all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
              obtain ⟨ord, hord⟩ := exists_perm_of_inj (by omega : 5 ≤ 9) f hfinj
              exact close_case2_w1_3_c0first L hsize hlin hcov hb4 hMcore hn4 hall b3a b3b b4s hb3a_c hb3b_c hb4s eR c3 hc3 h1blkR hc3_R' h1blk7 h2blk8 hb4s_c3' hb3b_c3'
                S hSc hS xs hxs_inj hxs_cov hxs_d4 (fun i => hP_nb3a _ (hxs_P i)) (fun i => B_of (xs i)) (fun i => hB_L4 _ (hxs_P i)) (fun i => hB_mem _ (hxs_P i))
                1 (by omega) hxs_d3 ord (hord 0) (hord 1)
                (fun i : Fin 3 => match i.1 with | 0 => ({2} : Finset (Fin 9)) | 1 => ({3} : Finset (Fin 9)) | _ => ({0, 4} : Finset (Fin 9)))
                (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1} : Finset (Fin 3))
          | 1 => ({0, 1, 2} : Finset (Fin 3))
          | 2 => ({1, 2} : Finset (Fin 3))
          | 3 => ({0, 2} : Finset (Fin 3))
          | 4 => ({0, 1} : Finset (Fin 3))
          | 5 => ({0, 1} : Finset (Fin 3))
          | 6 => ({2} : Finset (Fin 3))
          | 7 => ({1} : Finset (Fin 3))
          | _ => (∅ : Finset (Fin 3)))
                (fun t i => by
                  rw [hforb_c0f xs hxs_P ord (hord 0) (hord 1) t i]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
                  · simp only [Fin.val_zero, mem_singleton, hB0, hxs0_nb3b, or_self, and_false, false_or]; constructor
                    · rintro ⟨_, heq⟩; exact ord.injective (heq.trans (hord 2).symm)
                    · rintro rfl; exact ⟨hB0_rem, hord 2⟩
                  · simp only [Fin.val_one, mem_singleton, hB1_ne, hxs1_nb3b, or_self, and_false, false_or]; constructor
                    · rintro ⟨_, heq⟩; exact ord.injective (heq.trans (hord 3).symm)
                    · rintro rfl; exact ⟨hB1_rem, hord 3⟩
                  · simp only [Fin.val_two, mem_insert, mem_singleton, hxs2_b3b, or_true, and_true]; constructor
                    · rintro (rfl | ⟨_, heq⟩); exact Or.inl rfl; exact Or.inr (ord.injective (heq.trans (hord 4).symm))
                    · rintro (rfl | rfl); exact Or.inl rfl; exact Or.inr ⟨hB2_rem, hord 4⟩)
                (by decide) (by decide) (by decide)
        · -- `(10, 11, 11)`: `A0.card = 1`, swap `1, 2` if `B_of (xs_raw 2) = b4s`!
          let pi : Fin 3 ≃ Fin 3 := if B_of (xs_raw 2) = b4s then Equiv.swap 1 2 else Equiv.refl (Fin 3)
          let xs : Fin 3 → Fin 13 := fun i => xs_raw (pi i)
          have hxs_inj : Function.Injective xs := hxsr_inj.comp pi.injective
          have hxs_P : ∀ i, xs i ∈ P := fun i => hxsr_P (pi i)
          have hxs_cov : ∀ v, d4 v ≤ 1 → ∃ i : Fin 3, xs i = v := fun v hv => by
            obtain ⟨j, hj⟩ := hxsr_cov v hv; exact ⟨pi.symm j, by simp [xs, hj]⟩
          have hxs_d4 : ∀ i, d4 (xs i) = 1 := fun i => hxsr_d4 (pi i)
          have hxs_d3 : ∀ i : Fin 3, d3 (xs i) = if i.1 = 0 then 0 else 1 := fun i => by
            have h := hxsr_d3 (pi i); rw [hA1] at h; rw [show xs i = xs_raw (pi i) from rfl, h]
            by_cases hpi : B_of (xs_raw 2) = b4s
            · simp only [pi, if_pos hpi]; fin_cases i <;> decide
            · simp only [pi, if_neg hpi]; fin_cases i <;> decide
          have hB2_ne : B_of (xs 2) ≠ b4s := by
            dsimp only [xs, pi]; split_ifs with h2
            · intro h; exact (by decide : (1 : Fin 3) ≠ 2) (hxsr_inj (hB_inj _ _ (hxsr_P 1) (hxsr_P 2) (h.trans h2.symm)))
            · exact h2
          have hB2_rem : B_of (xs 2) ∈ L4rem := mem_erase.mpr ⟨hB2_ne, hB_L4 _ (hxs_P 2)⟩
          let j2 : Fin 7 := eR ⟨B_of (xs 2), hB2_rem⟩
          by_cases hB0 : B_of (xs 0) = b4s
          · -- `b0 = b4s`: `[∅, {1}, {2}]`
            have hB0_nrem : B_of (xs 0) ∉ L4rem := fun h => (mem_erase.mp h).1 hB0
            have hB1_ne : B_of (xs 1) ≠ b4s := fun h => (by decide : (1 : Fin 3) ≠ 0) (hxs_inj (hB_inj _ _ (hxs_P 1) (hxs_P 0) (h.trans hB0.symm)))
            have hB1_rem : B_of (xs 1) ∈ L4rem := mem_erase.mpr ⟨hB1_ne, hB_L4 _ (hxs_P 1)⟩
            let j1 : Fin 7 := eR ⟨B_of (xs 1), hB1_rem⟩
            have hne12 : j1.1 ≠ j2.1 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hxs_inj (hB_inj _ _ (hxs_P 1) (hxs_P 2) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
            let f : Fin 4 → Fin 9 := fun r => match r.1 with
              | 0 => ⟨7, by omega⟩ | 1 => ⟨j1.1, by have := j1.2; omega⟩ | 2 => ⟨j2.1, by have := j2.2; omega⟩ | _ => ⟨8, by omega⟩
            have hfinj : Function.Injective f := fun a b h => by
              have hlt1 := j1.2; have hlt2 := j2.2
              fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
              all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
            obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 4 ≤ 9) f hfinj
            let ord : Fin 9 ≃ Fin 9 := (Equiv.swap (3 : Fin 9) 8).trans ord1
            have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 0) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 0 = 0 by decide]; exact hord1 0
            have ho1 : ord 1 = ⟨j1.1, by have := j1.2; omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 1) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 1 = 1 by decide]; exact hord1 1
            have ho2 : ord 2 = ⟨j2.1, by have := j2.2; omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 2) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 2 = 2 by decide]; exact hord1 2
            have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 ((Equiv.swap (3 : Fin 9) 8) 8) = _; rw [show (Equiv.swap (3 : Fin 9) 8) 8 = 3 by decide]; exact hord1 3
            exact close_case2_w1_3_c0last L hsize hlin hcov hb4 hMcore hn4 hall b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7
              S hSc hS xs hxs_inj hxs_cov hxs_d4 (fun i => hP_nb3a _ (hxs_P i)) (fun i => B_of (xs i)) (fun i => hB_L4 _ (hxs_P i)) (fun i => hB_mem _ (hxs_P i))
              0 (by omega) hxs_d3 ord ho0 ho8
              (fun i : Fin 3 => match i.1 with | 0 => (∅ : Finset (Fin 9)) | 1 => ({1} : Finset (Fin 9)) | _ => ({2} : Finset (Fin 9)))
              (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1, 2} : Finset (Fin 3))
          | 1 => ({0, 2} : Finset (Fin 3))
          | 2 => ({0, 1} : Finset (Fin 3))
          | 3 => ({1, 2} : Finset (Fin 3))
          | 4 => ({0} : Finset (Fin 3))
          | 5 => ({0} : Finset (Fin 3))
          | 6 => ({1} : Finset (Fin 3))
          | 7 => ({2} : Finset (Fin 3))
          | _ => (∅ : Finset (Fin 3)))
              rfl (by decide)
              (fun t i ht8 => by
                rw [hforb_c0l xs hxs_P ord ho0 ho8 t i ht8]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
                · simp [hB0_nrem]
                · simp only [Fin.val_one, mem_singleton]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho1.symm)
                  · rintro rfl; exact ⟨hB1_rem, ho1⟩
                · simp only [Fin.val_two, mem_singleton]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho2.symm)
                  · rintro rfl; exact ⟨hB2_rem, ho2⟩)
              (by decide) (by decide) (by decide)
          · have hB0_rem : B_of (xs 0) ∈ L4rem := mem_erase.mpr ⟨hB0, hB_L4 _ (hxs_P 0)⟩
            let j0 : Fin 7 := eR ⟨B_of (xs 0), hB0_rem⟩
            have hne02 : j0.1 ≠ j2.1 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hxs_inj (hB_inj _ _ (hxs_P 0) (hxs_P 2) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
            by_cases hB1 : B_of (xs 1) = b4s
            · -- `b1 = b4s`: `[{4}, ∅, {2}]` -> put `j2` at `2`, `j0` at `4`!
              have hB1_nrem : B_of (xs 1) ∉ L4rem := fun h => (mem_erase.mp h).1 hB1
              let f : Fin 4 → Fin 9 := fun r => match r.1 with
                | 0 => ⟨7, by omega⟩ | 1 => ⟨j2.1, by have := j2.2; omega⟩ | 2 => ⟨j0.1, by have := j0.2; omega⟩ | _ => ⟨8, by omega⟩
              have hfinj : Function.Injective f := fun a b h => by
                have hlt0 := j0.2; have hlt2 := j2.2
                fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
                all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
              obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 4 ≤ 9) f hfinj
              -- Map `0 ↦ 0 (7)`, `2 ↦ 1 (j2)`, `4 ↦ 2 (j0)`, `8 ↦ 3 (8)`!
              let sh : Fin 9 ≃ Fin 9 := ((Equiv.swap (3 : Fin 9) 8).trans (Equiv.swap 2 4)).trans (Equiv.swap 1 4)
              -- Check: sh 0 = 0, sh 2 = 1, sh 4 = 2, sh 8 = 3!
              let ord : Fin 9 ≃ Fin 9 := sh.trans ord1
              have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 (sh 0) = _; rw [show sh 0 = 0 by decide]; exact hord1 0
              have ho2 : ord 2 = ⟨j2.1, by have := j2.2; omega⟩ := by change ord1 (sh 2) = _; rw [show sh 2 = 1 by decide]; exact hord1 1
              have ho4 : ord 4 = ⟨j0.1, by have := j0.2; omega⟩ := by change ord1 (sh 4) = _; rw [show sh 4 = 2 by decide]; exact hord1 2
              have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 (sh 8) = _; rw [show sh 8 = 3 by decide]; exact hord1 3
              exact close_case2_w1_3_c0last L hsize hlin hcov hb4 hMcore hn4 hall b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7
                S hSc hS xs hxs_inj hxs_cov hxs_d4 (fun i => hP_nb3a _ (hxs_P i)) (fun i => B_of (xs i)) (fun i => hB_L4 _ (hxs_P i)) (fun i => hB_mem _ (hxs_P i))
                0 (by omega) hxs_d3 ord ho0 ho8
                (fun i : Fin 3 => match i.1 with | 0 => ({4} : Finset (Fin 9)) | 1 => (∅ : Finset (Fin 9)) | _ => ({2} : Finset (Fin 9)))
                (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1, 2} : Finset (Fin 3))
          | 1 => ({0, 1} : Finset (Fin 3))
          | 2 => ({0, 1} : Finset (Fin 3))
          | 3 => ({0, 2} : Finset (Fin 3))
          | 4 => ({1} : Finset (Fin 3))
          | 5 => ({0} : Finset (Fin 3))
          | 6 => ({2} : Finset (Fin 3))
          | 7 => ({2} : Finset (Fin 3))
          | _ => (∅ : Finset (Fin 3)))
                rfl (by decide)
                (fun t i ht8 => by
                  rw [hforb_c0l xs hxs_P ord ho0 ho8 t i ht8]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
                  · simp only [Fin.val_zero, mem_singleton]; constructor
                    · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho4.symm)
                    · rintro rfl; exact ⟨hB0_rem, ho4⟩
                  · simp [hB1_nrem]
                  · simp only [Fin.val_two, mem_singleton]; constructor
                    · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho2.symm)
                    · rintro rfl; exact ⟨hB2_rem, ho2⟩)
                (by decide) (by decide) (by decide)
            · -- `none = b4s`: `[{3}, {1}, {2}]`
              have hB1_rem : B_of (xs 1) ∈ L4rem := mem_erase.mpr ⟨hB1, hB_L4 _ (hxs_P 1)⟩
              let j1 : Fin 7 := eR ⟨B_of (xs 1), hB1_rem⟩
              have hne01 : j0.1 ≠ j1.1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hxs_inj (hB_inj _ _ (hxs_P 0) (hxs_P 1) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
              have hne12 : j1.1 ≠ j2.1 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hxs_inj (hB_inj _ _ (hxs_P 1) (hxs_P 2) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
              let f : Fin 5 → Fin 9 := fun r => match r.1 with
                | 0 => ⟨7, by omega⟩ | 1 => ⟨j1.1, by have := j1.2; omega⟩ | 2 => ⟨j2.1, by have := j2.2; omega⟩
                | 3 => ⟨j0.1, by have := j0.2; omega⟩ | _ => ⟨8, by omega⟩
              have hfinj : Function.Injective f := fun a b h => by
                have hlt0 := j0.2; have hlt1 := j1.2; have hlt2 := j2.2
                fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
                all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
              obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 5 ≤ 9) f hfinj
              let ord : Fin 9 ≃ Fin 9 := (Equiv.swap (4 : Fin 9) 8).trans ord1
              have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 0) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 0 = 0 by decide]; exact hord1 0
              have ho1 : ord 1 = ⟨j1.1, by have := j1.2; omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 1) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 1 = 1 by decide]; exact hord1 1
              have ho2 : ord 2 = ⟨j2.1, by have := j2.2; omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 2) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 2 = 2 by decide]; exact hord1 2
              have ho3 : ord 3 = ⟨j0.1, by have := j0.2; omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 3) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 3 = 3 by decide]; exact hord1 3
              have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 8) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 8 = 4 by decide]; exact hord1 4
              exact close_case2_w1_3_c0last L hsize hlin hcov hb4 hMcore hn4 hall b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7
                S hSc hS xs hxs_inj hxs_cov hxs_d4 (fun i => hP_nb3a _ (hxs_P i)) (fun i => B_of (xs i)) (fun i => hB_L4 _ (hxs_P i)) (fun i => hB_mem _ (hxs_P i))
                0 (by omega) hxs_d3 ord ho0 ho8
                (fun i : Fin 3 => match i.1 with | 0 => ({3} : Finset (Fin 9)) | 1 => ({1} : Finset (Fin 9)) | _ => ({2} : Finset (Fin 9)))
                (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1, 2} : Finset (Fin 3))
          | 1 => ({0, 2} : Finset (Fin 3))
          | 2 => ({0, 1} : Finset (Fin 3))
          | 3 => ({1, 2} : Finset (Fin 3))
          | 4 => ({0} : Finset (Fin 3))
          | 5 => ({0} : Finset (Fin 3))
          | 6 => ({1} : Finset (Fin 3))
          | 7 => ({2} : Finset (Fin 3))
          | _ => (∅ : Finset (Fin 3)))
                rfl (by decide)
                (fun t i ht8 => by
                  rw [hforb_c0l xs hxs_P ord ho0 ho8 t i ht8]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
                  · simp only [Fin.val_zero, mem_singleton]; constructor
                    · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho3.symm)
                    · rintro rfl; exact ⟨hB0_rem, ho3⟩
                  · simp only [Fin.val_one, mem_singleton]; constructor
                    · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho1.symm)
                    · rintro rfl; exact ⟨hB1_rem, ho1⟩
                  · simp only [Fin.val_two, mem_singleton]; constructor
                    · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho2.symm)
                    · rintro rfl; exact ⟨hB2_rem, ho2⟩)
                (by decide) (by decide) (by decide)
        · -- `(11, 11, 11)`: `A0.card = 0`, all 3 have `d3 = 1`!
          let pi : Fin 3 ≃ Fin 3 :=
            if B_of (xs_raw 1) = b4s then Equiv.swap 0 1
            else if B_of (xs_raw 2) = b4s then Equiv.swap 0 2
            else Equiv.refl (Fin 3)
          let xs : Fin 3 → Fin 13 := fun i => xs_raw (pi i)
          have hxs_inj : Function.Injective xs := hxsr_inj.comp pi.injective
          have hxs_P : ∀ i, xs i ∈ P := fun i => hxsr_P (pi i)
          have hxs_cov : ∀ v, d4 v ≤ 1 → ∃ i : Fin 3, xs i = v := fun v hv => by
            obtain ⟨j, hj⟩ := hxsr_cov v hv; exact ⟨pi.symm j, by simp [xs, hj]⟩
          have hxs_d4 : ∀ i, d4 (xs i) = 1 := fun i => hxsr_d4 (pi i)
          have hxs_d3 : ∀ i : Fin 3, d3 (xs i) = if i.1 = 0 then 1 else 1 := fun i => by
            have h := hxsr_d3 (pi i); rw [hA0] at h; simp at h; rw [h]; split_ifs <;> rfl
          have hB1_ne : B_of (xs 1) ≠ b4s := by
            dsimp only [xs, pi]; split_ifs with h1 h2
            · intro h; exact (by decide : (0 : Fin 3) ≠ 1) (hxsr_inj (hB_inj _ _ (hxsr_P 0) (hxsr_P 1) (h.trans h1.symm)))
            · exact h1
            · exact h1
          have hB2_ne : B_of (xs 2) ≠ b4s := by
            dsimp only [xs, pi]; split_ifs with h1 h2
            · intro h; exact (by decide : (2 : Fin 3) ≠ 1) (hxsr_inj (hB_inj _ _ (hxsr_P 2) (hxsr_P 1) (h.trans h1.symm)))
            · intro h; exact (by decide : (0 : Fin 3) ≠ 2) (hxsr_inj (hB_inj _ _ (hxsr_P 0) (hxsr_P 2) (h.trans h2.symm)))
            · exact h2
          have hB1_rem : B_of (xs 1) ∈ L4rem := mem_erase.mpr ⟨hB1_ne, hB_L4 _ (hxs_P 1)⟩
          have hB2_rem : B_of (xs 2) ∈ L4rem := mem_erase.mpr ⟨hB2_ne, hB_L4 _ (hxs_P 2)⟩
          let j1 : Fin 7 := eR ⟨B_of (xs 1), hB1_rem⟩
          let j2 : Fin 7 := eR ⟨B_of (xs 2), hB2_rem⟩
          have hne12 : j1.1 ≠ j2.1 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hxs_inj (hB_inj _ _ (hxs_P 1) (hxs_P 2) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
          by_cases hB0 : B_of (xs 0) = b4s
          · -- `b0 = b4s`: `[∅, {2}, {3}]`
            have hB0_nrem : B_of (xs 0) ∉ L4rem := fun h => (mem_erase.mp h).1 hB0
            let f : Fin 4 → Fin 9 := fun r => match r.1 with
              | 0 => ⟨7, by omega⟩ | 1 => ⟨j1.1, by have := j1.2; omega⟩ | 2 => ⟨j2.1, by have := j2.2; omega⟩ | _ => ⟨8, by omega⟩
            have hfinj : Function.Injective f := fun a b h => by
              have hlt1 := j1.2; have hlt2 := j2.2
              fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
              all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
            obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 4 ≤ 9) f hfinj
            -- Map `0 ↦ 0 (7)`, `2 ↦ 1 (j1)`, `3 ↦ 2 (j2)`, `8 ↦ 3 (8)`!
            let sh2 : Fin 9 ≃ Fin 9 :=
              ((Equiv.swap (1 : Fin 9) 2).trans (Equiv.swap 2 3)).trans (Equiv.swap 3 8)
            -- sh2 0 = 0; sh2 2 = swap(3,8)(swap(2,3)(1)) = 1; sh2 3 = swap(3,8)(swap(2,3)(3))=2; sh2 8 = swap(3,8)(swap(2,3)(8))=3!
            let ord : Fin 9 ≃ Fin 9 := sh2.trans ord1
            have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 (sh2 0) = _; rw [show sh2 0 = 0 by decide]; exact hord1 0
            have ho2 : ord 2 = ⟨j1.1, by have := j1.2; omega⟩ := by change ord1 (sh2 2) = _; rw [show sh2 2 = 1 by decide]; exact hord1 1
            have ho3 : ord 3 = ⟨j2.1, by have := j2.2; omega⟩ := by change ord1 (sh2 3) = _; rw [show sh2 3 = 2 by decide]; exact hord1 2
            have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 (sh2 8) = _; rw [show sh2 8 = 3 by decide]; exact hord1 3
            exact close_case2_w1_3_c0last L hsize hlin hcov hb4 hMcore hn4 hall b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7
              S hSc hS xs hxs_inj hxs_cov hxs_d4 (fun i => hP_nb3a _ (hxs_P i)) (fun i => B_of (xs i)) (fun i => hB_L4 _ (hxs_P i)) (fun i => hB_mem _ (hxs_P i))
              1 (by omega) hxs_d3 ord ho0 ho8
              (fun i : Fin 3 => match i.1 with | 0 => (∅ : Finset (Fin 9)) | 1 => ({2} : Finset (Fin 9)) | _ => ({3} : Finset (Fin 9)))
              (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1, 2} : Finset (Fin 3))
          | 1 => ({1, 2} : Finset (Fin 3))
          | 2 => ({0} : Finset (Fin 3))
          | 3 => ({0} : Finset (Fin 3))
          | 4 => ({1} : Finset (Fin 3))
          | 5 => ({1} : Finset (Fin 3))
          | 6 => ({2} : Finset (Fin 3))
          | 7 => ({2} : Finset (Fin 3))
          | _ => (∅ : Finset (Fin 3)))
              rfl (by decide)
              (fun t i ht8 => by
                rw [hforb_c0l xs hxs_P ord ho0 ho8 t i ht8]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
                · simp [hB0_nrem]
                · simp only [Fin.val_one, mem_singleton]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho2.symm)
                  · rintro rfl; exact ⟨hB1_rem, ho2⟩
                · simp only [Fin.val_two, mem_singleton]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho3.symm)
                  · rintro rfl; exact ⟨hB2_rem, ho3⟩)
              (by decide) (by decide) (by decide)
          · -- `none = b4s`: `[{1}, {2}, {3}]`
            have hB0_rem : B_of (xs 0) ∈ L4rem := mem_erase.mpr ⟨hB0, hB_L4 _ (hxs_P 0)⟩
            let j0 : Fin 7 := eR ⟨B_of (xs 0), hB0_rem⟩
            have hne01 : j0.1 ≠ j1.1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hxs_inj (hB_inj _ _ (hxs_P 0) (hxs_P 1) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
            have hne02 : j0.1 ≠ j2.1 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hxs_inj (hB_inj _ _ (hxs_P 0) (hxs_P 2) (congrArg Subtype.val (eR.injective (Fin.ext h)))))
            let f : Fin 5 → Fin 9 := fun r => match r.1 with
              | 0 => ⟨7, by omega⟩ | 1 => ⟨j0.1, by have := j0.2; omega⟩ | 2 => ⟨j1.1, by have := j1.2; omega⟩
              | 3 => ⟨j2.1, by have := j2.2; omega⟩ | _ => ⟨8, by omega⟩
            have hfinj : Function.Injective f := fun a b h => by
              have hlt0 := j0.2; have hlt1 := j1.2; have hlt2 := j2.2
              fin_cases a <;> fin_cases b <;> dsimp only [f] at h <;> try rfl
              all_goals (have hv := congrArg (fun z : Fin 9 => z.1) h; simp at hv; try omega)
            obtain ⟨ord1, hord1⟩ := exists_perm_of_inj (by omega : 5 ≤ 9) f hfinj
            let ord : Fin 9 ≃ Fin 9 := (Equiv.swap (4 : Fin 9) 8).trans ord1
            have ho0 : ord 0 = ⟨7, by omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 0) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 0 = 0 by decide]; exact hord1 0
            have ho1 : ord 1 = ⟨j0.1, by have := j0.2; omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 1) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 1 = 1 by decide]; exact hord1 1
            have ho2 : ord 2 = ⟨j1.1, by have := j1.2; omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 2) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 2 = 2 by decide]; exact hord1 2
            have ho3 : ord 3 = ⟨j2.1, by have := j2.2; omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 3) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 3 = 3 by decide]; exact hord1 3
            have ho8 : ord 8 = ⟨8, by omega⟩ := by change ord1 ((Equiv.swap (4 : Fin 9) 8) 8) = _; rw [show (Equiv.swap (4 : Fin 9) 8) 8 = 4 by decide]; exact hord1 4
            exact close_case2_w1_3_c0last L hsize hlin hcov hb4 hMcore hn4 hall b3a b4s hb3a_c eR c3 hc3 h1blkR hc3_R' h1blk7
              S hSc hS xs hxs_inj hxs_cov hxs_d4 (fun i => hP_nb3a _ (hxs_P i)) (fun i => B_of (xs i)) (fun i => hB_L4 _ (hxs_P i)) (fun i => hB_mem _ (hxs_P i))
              1 (by omega) hxs_d3 ord ho0 ho8
              (fun i : Fin 3 => match i.1 with | 0 => ({1} : Finset (Fin 9)) | 1 => ({2} : Finset (Fin 9)) | _ => ({3} : Finset (Fin 9)))
              (fun t : Fin 9 => match t.1 with
          | 0 => ({0, 1, 2} : Finset (Fin 3))
          | 1 => ({1, 2} : Finset (Fin 3))
          | 2 => ({0} : Finset (Fin 3))
          | 3 => ({0} : Finset (Fin 3))
          | 4 => ({1} : Finset (Fin 3))
          | 5 => ({1} : Finset (Fin 3))
          | 6 => ({2} : Finset (Fin 3))
          | 7 => ({2} : Finset (Fin 3))
          | _ => (∅ : Finset (Fin 3)))
              rfl (by decide)
              (fun t i ht8 => by
                rw [hforb_c0l xs hxs_P ord ho0 ho8 t i ht8]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
                · simp only [Fin.val_zero, mem_singleton]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho1.symm)
                  · rintro rfl; exact ⟨hB0_rem, ho1⟩
                · simp only [Fin.val_one, mem_singleton]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho2.symm)
                  · rintro rfl; exact ⟨hB1_rem, ho2⟩
                · simp only [Fin.val_two, mem_singleton]; constructor
                  · rintro ⟨_, heq⟩; exact ord.injective (heq.trans ho3.symm)
                  · rintro rfl; exact ⟨hB2_rem, ho3⟩)
              (by decide) (by decide) (by decide)

end E19H44H1H1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hL3_10 _hLlo _hLhi _hW12 hb4 hn4 hhit
  let L4 := L.filter fun b => b.card = 4
  let L3_only := L.filter fun b => b.card = 3
  have hL3_sp : L3 = L4 ∪ L3_only := by
    ext b; simp only [L3, L4, L3_only, mem_filter, mem_union]; constructor
    · rintro ⟨hbL, h3⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4⟩; exact Or.inr ⟨hbL, by omega⟩
    · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
  have hdisj34 : Disjoint L4 L3_only := by
    rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2; have := (mem_filter.mp h3).2; omega
  have hL3o_card : L3_only.card = 2 := by
    have := card_union_of_disjoint hdisj34; rw [← hL3_sp, hL3_10] at this; dsimp only [L4] at this; omega
  obtain ⟨b3a, hb3a_mem, hhits_a⟩ := hhit
  change b3a ∈ L3_only at hb3a_mem
  have hcard1 : (L3_only.erase b3a).card = 1 := by rw [card_erase_of_mem hb3a_mem, hL3o_card]
  obtain ⟨b3b, hb3b_eq⟩ := Finset.card_eq_one.mp hcard1
  have hb3b_er : b3b ∈ L3_only.erase b3a := hb3b_eq ▸ mem_singleton_self b3b
  have hb3b_mem : b3b ∈ L3_only := (mem_erase.mp hb3b_er).2
  have hab : b3a ≠ b3b := (mem_erase.mp hb3b_er).1.symm
  have hL3o_eq : L3_only = {b3a, b3b} := by
    rw [← insert_erase hb3a_mem, hb3b_eq]
  have hL3_sp2 : (L.filter fun b => 3 ≤ b.card) = (L.filter fun b => b.card = 4) ∪ {b3a, b3b} := by
    rw [← hL3o_eq]; exact hL3_sp
  have hd3_eq : ∀ v : Fin 13, (L.filter fun b => b.card = 3 ∧ v ∈ b).card =
      (if v ∈ b3a then 1 else 0) + (if v ∈ b3b then 1 else 0) := fun v => by
    have hfilt : (L.filter fun b => b.card = 3 ∧ v ∈ b) = L3_only.filter fun b => v ∈ b := by ext b; simp [L3_only, and_assoc]
    rw [hfilt, hL3o_eq, filter_insert, filter_singleton]
    by_cases ha : v ∈ b3a <;> by_cases hb : v ∈ b3b <;> simp [ha, hb, hab]
  by_cases hhits_b : ∀ a ∈ L4, (a ∩ b3b).Nonempty
  · exact (E19H44H1H1.close_case1 L hsize hlin hcov hb4 hMcore hn4 b3a b3b hab hb3a_mem hb3b_mem hL3_sp2 hd3_eq hhits_a hhits_b).elim
  · push Not at hhits_b
    obtain ⟨b4s, hb4s, hnot⟩ := hhits_b
    have hdisj_s : Disjoint b4s b3b := Finset.disjoint_iff_inter_eq_empty.mpr hnot
    exact (E19H44H1H1.close_case2 L hsize hlin hcov hb4 hMcore hn4 b3a b3b hab hb3a_mem hb3b_mem hL3_sp2 hd3_eq hhits_a b4s hb4s hdisj_s).elim

end
