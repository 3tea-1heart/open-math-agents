import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2` (`n = 13`, `n_4 = 5`, `n_3 = 1`, `|L_3| = 6`)

Closes 100% of `n_4 = 5, n_3 = 1` with zero swaps via `E19H43Core.precover_from_parts_Fmax`:
- `w1_per_4block_le_2_of_n4_5_high`: whenever `n_4 = 5` and `18 ≤ c2` (either `c2 = 20` or `c2 = 18` with `W4 = 0`),
  every 4-block contains at most 2 vertices of `W1` (`Fmax ≤ 2`).
- Case 1 (`∃ b4* ∈ L4, Disjoint b4* b3`): `k = 5, d = 4` (`b4* ∪ b3` in color 4):
  - if `c00 > 0`: `f = 1` putting `W0 \ b3` on `b4* ∪ b3`;
  - if `c00 = 0, c10 ≤ 6`: `f = 0, l = 0`;
  - if `c00 = 0, c10 ≥ 7`: `f = 0, l = 1` putting 1 vertex of `(W1 \ b3) \ b4*` on `b4* ∪ b3`, with `Fmax ≤ 2` when `W1 ≥ 8`.
- Case 2 (`b3` hits all 5 four-blocks, `∃ bA ≠ bB ∈ L4, Disjoint bA bB`): `k = 5, d = 3, l = 1` (`b3` last, `|A_last| ≤ 5`),
  plus `f = 1` putting `W0` on `bA ∪ bB` when `W0.Nonempty`.
- Case 3 (`b3` hits all 5 four-blocks, all 5 four-blocks pairwise intersect, `c2 = 20`):
  `k = 6, f = 1` (`b3` FIRST with `|A_first| = c00 + min c10 (6 - c00)`), `d = 5, l = 0`, `Fmax = 2`,
  putting `W0` or `W1 ∩ b3` as star center.
-/

section

open Finset
open scoped Classical
open E19H43Core

namespace E19H43H2

private abbrev Block13 := Finset (Fin 13)

lemma w1_per_4block_le_2_of_n4_5_high (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hc2 : 18 ≤ ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card)
    (hW4 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card < 20 →
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 4).card = 0) :
    ∀ b ∈ L.filter fun b => b.card = 4,
      (b.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1).card ≤ 2 := by
  let L4 := L.filter fun b => b.card = 4
  let d4 := fun v : Fin 13 => (L.filter fun a => a.card = 4 ∧ v ∈ a).card
  have hd4_le4 : ∀ v : Fin 13, d4 v ≤ 4 := fun v => by
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    change _ + 3 * d4 v + _ = 12 at h12
    omega
  intro b hb
  have hb4c : b.card = 4 := (mem_filter.mp hb).2
  have hsum_eq : ∑ v ∈ b, (d4 v - 1) = ((L4.erase b).filter fun a => (a ∩ b).Nonempty).card := by
    have hd4_eq : ∀ v ∈ b, d4 v - 1 = ((L4.erase b).filter fun a => v ∈ a).card := fun v hv => by
      have h1 : (L.filter fun a => a.card = 4 ∧ v ∈ a) = insert b ((L4.erase b).filter fun a => v ∈ a) := by
        ext a; simp only [L4, mem_insert, mem_filter, mem_erase]
        constructor
        · rintro ⟨haL, ha4, hva⟩
          by_cases heq : a = b; exact Or.inl heq; exact Or.inr ⟨⟨heq, haL, ha4⟩, hva⟩
        · rintro (rfl | ⟨⟨_, haL, ha4⟩, hva⟩)
          · exact ⟨(mem_filter.mp hb).1, hb4c, hv⟩
          · exact ⟨haL, ha4, hva⟩
      have hnb : b ∉ (L4.erase b).filter fun a => v ∈ a := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      change (L.filter fun a => a.card = 4 ∧ v ∈ a).card - 1 = _
      rw [h1, card_insert_of_notMem hnb]; omega
    have hdisj : Set.PairwiseDisjoint (b : Set (Fin 13)) (fun v => (L4.erase b).filter fun a => v ∈ a) := by
      intro x hx y hy hxy
      show Disjoint _ _
      rw [Finset.disjoint_left]; intro a hax hay
      have haL : a ∈ L := (mem_filter.mp (mem_erase.mp (mem_filter.mp hax).1).2).1
      have hne : a ≠ b := (mem_erase.mp (mem_filter.mp hax).1).1
      have h2 : 2 ≤ (a ∩ b).card := by
        have hsub : ({x, y} : Block13) ⊆ a ∩ b := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨(mem_filter.mp hax).2, hx⟩
          · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp hay).2, hy⟩
        exact (by rw [card_pair hxy] : 2 ≤ ({x, y} : Block13).card).trans (card_le_card hsub)
      have := hlin a haL b (mem_filter.mp hb).1 hne; omega
    have hunion : b.biUnion (fun v => (L4.erase b).filter fun a => v ∈ a) = (L4.erase b).filter fun a => (a ∩ b).Nonempty := by
      ext a; rw [mem_biUnion, mem_filter]; constructor
      · rintro ⟨v, hvb, ha⟩; exact ⟨(mem_filter.mp ha).1, ⟨v, mem_inter.mpr ⟨(mem_filter.mp ha).2, hvb⟩⟩⟩
      · rintro ⟨ha, ⟨v, hv⟩⟩; exact ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨ha, (mem_inter.mp hv).1⟩⟩
    have hc := card_biUnion hdisj; rw [hunion] at hc
    exact (sum_congr rfl fun v hv => hd4_eq v hv).trans hc.symm
  by_contra hgt2
  let B1 := b.filter fun v => d4 v = 1
  let B2 := b.filter fun v => d4 v ≠ 1
  have hdisj : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hun : B1 ∪ B2 = b := by
    ext v; simp only [B1, B2, mem_union, mem_filter]; constructor
    · rintro (h | h) <;> exact h.1
    · intro hv; by_cases h1 : d4 v = 1; exact Or.inl ⟨hv, h1⟩; exact Or.inr ⟨hv, h1⟩
  have hB1_ge3 : 3 ≤ B1.card := by change ¬ B1.card ≤ 2 at hgt2; omega
  have hB2_le1 : B2.card ≤ 1 := by
    have := card_union_of_disjoint hdisj; rw [hun, hb4c] at this; omega
  by_cases hc20 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 20
  · have hall := all_L4_inter_of_c2_eq L (by rw [hn4]; convert hc20)
    have hfilt : (L4.erase b).filter (fun a => (a ∩ b).Nonempty) = L4.erase b := by
      ext a; simp only [mem_filter, and_iff_left_iff_imp]; intro ha
      exact hall a (mem_erase.mp ha).2 b hb (mem_erase.mp ha).1
    rw [hfilt, card_erase_of_mem hb, show L4.card = 5 from hn4] at hsum_eq
    have hsum_le3 : ∑ v ∈ b, (d4 v - 1) ≤ 3 := by
      rw [← hun, sum_union hdisj]
      have h0 : ∑ v ∈ B1, (d4 v - 1) = 0 := sum_eq_zero fun v hv => by have := (mem_filter.mp hv).2; omega
      have hle : ∑ v ∈ B2, (d4 v - 1) ≤ ∑ _v ∈ B2, 3 := sum_le_sum fun v _ => by have := hd4_le4 v; omega
      rw [sum_const, smul_eq_mul] at hle; omega
    omega
  · have hlt20 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card < 20 := by
      have hoff : L4.offDiag.card = 20 := by rw [Finset.offDiag_card, show L4.card = 5 from hn4]
      have hle := card_le_card (filter_subset (fun p : Block13 × Block13 => (p.1 ∩ p.2).Nonempty) L4.offDiag)
      dsimp only [L4] at hoff hle
      omega
    have hW4_0 := hW4 hlt20
    have hd4_le3 : ∀ v : Fin 13, d4 v ≤ 3 := fun v => by
      have h4 := hd4_le4 v
      by_contra hgt3
      have hv4 : d4 v = 4 := by omega
      have hpos : 0 < (Finset.univ.filter fun u : Fin 13 => d4 u = 4).card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hv4⟩⟩
      change (Finset.univ.filter fun u : Fin 13 => d4 u = 4).card = 0 at hW4_0
      omega
    have hge3 : 3 ≤ ((L4.erase b).filter fun a => (a ∩ b).Nonempty).card := by
      by_contra hlt3
      have hdisj_ge2 : 2 ≤ ((L4.erase b).filter fun a => ¬ (a ∩ b).Nonempty).card := by
        have htot := card_filter_add_card_filter_not (s := L4.erase b) (fun a => (a ∩ b).Nonempty)
        rw [card_erase_of_mem hb, show L4.card = 5 from hn4] at htot; omega
      obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq hdisj_ge2
      obtain ⟨a1, a2, ha12, rfl⟩ := Finset.card_eq_two.mp hSc
      have ha1 := mem_filter.mp (hSsub (mem_insert_self a1 {a2}))
      have ha2 := mem_filter.mp (hSsub (mem_insert_of_mem (mem_singleton_self a2)))
      have ha1_er := mem_erase.mp ha1.1
      have ha2_er := mem_erase.mp ha2.1
      let bad4 : Finset (Block13 × Block13) := {(a1, b), (b, a1), (a2, b), (b, a2)}
      have hbad_sub : bad4 ⊆ L4.offDiag := by
        intro p hp; simp only [bad4, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact mem_offDiag.mpr ⟨ha1_er.2, hb, ha1_er.1⟩
        · exact mem_offDiag.mpr ⟨hb, ha1_er.2, ha1_er.1.symm⟩
        · exact mem_offDiag.mpr ⟨ha2_er.2, hb, ha2_er.1⟩
        · exact mem_offDiag.mpr ⟨hb, ha2_er.2, ha2_er.1.symm⟩
      have hbad_card : bad4.card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [ha2_er.1]
        · simp [ha2_er.1.symm, ha12]
        · simp [ha1_er.1, ha12]
      have hdisj_b : Disjoint (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) bad4 := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have hint := (mem_filter.mp hp1).2
        simp only [bad4, mem_insert, mem_singleton] at hp2
        rcases hp2 with rfl | rfl | rfl | rfl
        · exact ha1.2 hint
        · exact ha1.2 (by rwa [inter_comm])
        · exact ha2.2 hint
        · exact ha2.2 (by rwa [inter_comm])
      have hoff : L4.offDiag.card = 20 := by rw [Finset.offDiag_card, show L4.card = 5 from hn4]
      have hle := card_le_card (union_subset (filter_subset (fun p : Block13 × Block13 => (p.1 ∩ p.2).Nonempty) L4.offDiag) hbad_sub)
      rw [card_union_of_disjoint hdisj_b, hoff, hbad_card] at hle
      dsimp only [L4] at hle; omega
    have hsum_le2 : ∑ v ∈ b, (d4 v - 1) ≤ 2 := by
      rw [← hun, sum_union hdisj]
      have h0 : ∑ v ∈ B1, (d4 v - 1) = 0 := sum_eq_zero fun v hv => by have := (mem_filter.mp hv).2; omega
      have hle : ∑ v ∈ B2, (d4 v - 1) ≤ ∑ _v ∈ B2, 2 := sum_le_sum fun v _ => by have := hd4_le3 v; omega
      rw [sum_const, smul_eq_mul] at hle; omega
    omega

private lemma hbal_51_c1a_arith (M q r s D w0 w1 c00 c01 c10 c11 nt : ℕ)
    (hcW0 : c00 + c01 = w0) (hcW1 : c10 + c11 = w1) (h3 : 3 * w0 + w1 ≤ 9) (hb3 : c01 + c11 ≤ 3)
    (hc00 : 0 < c00) (hMle : M ≤ w0 + w1) (hq1 : 1 ≤ q) (hqrs : q + r + s = 4)
    (hdM : 4 * M = (4 * c00 + 3 * c01 + 2 * c10 - 1) + r + D)
    (h2s : 2 * s ≤ D) (hDle : D ≤ w1) (hDsM : D ≤ s * M)
    (hDsF : D ≤ s * (if 8 ≤ 3 * w0 + w1 then 2 else 4)) (hs0 : s = 0 → D = 0)
    (d0 b3m : Bool) (hnot11 : d0 = false → b3m = false)
    (hcnt : if d0 then (if b3m then 1 ≤ c01 else 1 ≤ c00) else 1 ≤ c10)
    (hnt : nt ≤ if d0 then (if b3m then 3 else 5) else 2) :
    let fav := if d0 then (if b3m then 0 else 1) else 1
    let io := if d0 then (if b3m then 6 else 8) else (if 3 * w0 + w1 = 9 then 6 else 5)
    M + min (fav + (q - 1)) (nt - 1) ≤ io ∧ (0 < r + s → M - 1 + (nt - 1) ≤ io) := by
  have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hsc with rfl | rfl | rfl | rfl
  · have hD0 := hs0 rfl
    cases d0 <;> cases b3m <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnot11 hcnt hnt ⊢ <;>
      first | (exfalso; exact Bool.noConfusion (hnot11 rfl)) | omega | (by_cases h9 : 3 * w0 + w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega)
  · simp only [one_mul] at hDsM hDsF
    by_cases h8 : 8 ≤ 3 * w0 + w1 <;> simp only [h8, ↓reduceIte] at hDsF <;>
      (cases d0 <;> cases b3m <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnot11 hcnt hnt ⊢ <;>
        first | (exfalso; exact Bool.noConfusion (hnot11 rfl)) | omega | (by_cases h9 : 3 * w0 + w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega))
  · by_cases h8 : 8 ≤ 3 * w0 + w1 <;> simp only [h8, ↓reduceIte] at hDsF <;>
      (cases d0 <;> cases b3m <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnot11 hcnt hnt ⊢ <;>
        first | (exfalso; exact Bool.noConfusion (hnot11 rfl)) | omega | (by_cases h9 : 3 * w0 + w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega))
  · by_cases h8 : 8 ≤ 3 * w0 + w1 <;> simp only [h8, ↓reduceIte] at hDsF <;>
      (cases d0 <;> cases b3m <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnot11 hcnt hnt ⊢ <;>
        first | (exfalso; exact Bool.noConfusion (hnot11 rfl)) | omega | (by_cases h9 : 3 * w0 + w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega))

private lemma hbal_51_c1b_arith (M q r s D w0 w1 c01 c10 c11 nt : ℕ)
    (hcW0 : c01 = w0) (hcW1 : c10 + c11 = w1) (h3 : 3 * w0 + w1 ≤ 9) (hb3 : c01 + c11 ≤ 3)
    (hc10 : c10 ≤ 6) (hMle : M ≤ w0 + w1) (hq1 : 1 ≤ q) (hqrs : q + r + s = 4)
    (hdM : 4 * M = (3 * c01 + 2 * c10 - (if 0 < w0 + c10 then 1 else 0)) + r + D)
    (h2s : 2 * s ≤ D) (hDle : D ≤ w1) (hDsM : D ≤ s * M)
    (hDsF : D ≤ s * (if 8 ≤ 3 * w0 + w1 then 2 else 4)) (hs0 : s = 0 → D = 0)
    (d0 : Bool) (hcnt : if d0 then 1 ≤ c01 else 1 ≤ c10)
    (hnt : nt ≤ if d0 then 3 else 2) :
    let io := if d0 then 6 else (if 3 * w0 + w1 = 9 then 6 else 5)
    M + min (q - 1) (nt - 1) ≤ io ∧ (0 < r + s → M - 1 + (nt - 1) ≤ io) := by
  have hpos : 0 < w0 + c10 := by cases d0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcnt <;> omega
  simp only [if_pos hpos] at hdM
  have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hsc with rfl | rfl | rfl | rfl
  · have hD0 := hs0 rfl
    cases d0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcnt hnt ⊢ <;>
      first | omega | (by_cases h9 : 3 * w0 + w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega)
  · simp only [one_mul] at hDsM hDsF
    by_cases h8 : 8 ≤ 3 * w0 + w1 <;> simp only [h8, ↓reduceIte] at hDsF <;>
      (cases d0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcnt hnt ⊢ <;>
        first | omega | (by_cases h9 : 3 * w0 + w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega))
  · by_cases h8 : 8 ≤ 3 * w0 + w1 <;> simp only [h8, ↓reduceIte] at hDsF <;>
      (cases d0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcnt hnt ⊢ <;>
        first | omega | (by_cases h9 : 3 * w0 + w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega))
  · by_cases h8 : 8 ≤ 3 * w0 + w1 <;> simp only [h8, ↓reduceIte] at hDsF <;>
      (cases d0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcnt hnt ⊢ <;>
        first | omega | (by_cases h9 : 3 * w0 + w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega))

private lemma hbal_51_c1c_arith (M q r s D w1 c10 c11 nt : ℕ)
    (hcW1 : c10 + c11 = w1) (hw1 : w1 ≤ 9) (hc10 : 7 ≤ c10)
    (hMle : M ≤ w1) (hq1 : 1 ≤ q) (hqrs : q + r + s = 4)
    (hdM : 4 * M = (2 * c10 - 2) + r + D)
    (h2s : 2 * s ≤ D) (hDle : D ≤ w1) (hDsM : D ≤ s * M)
    (hDsF : D ≤ s * (if 8 ≤ w1 then 2 else 4)) (hs0 : s = 0 → D = 0)
    (hnt : nt ≤ 2) :
    let io := if w1 = 9 then 6 else 5
    M + min (q - 1) (nt - 1) ≤ io ∧ (0 < r + s → M - 1 + (nt - 1) ≤ io) := by
  have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hsc with rfl | rfl | rfl | rfl
  · have hD0 := hs0 rfl; by_cases h9 : w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega
  · simp only [one_mul] at hDsM hDsF
    by_cases h8 : 8 ≤ w1 <;> simp only [h8, ↓reduceIte] at hDsF <;> (by_cases h9 : w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega)
  · by_cases h8 : 8 ≤ w1 <;> simp only [h8, ↓reduceIte] at hDsF <;> (by_cases h9 : w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega)
  · by_cases h8 : 8 ≤ w1 <;> simp only [h8, ↓reduceIte] at hDsF <;> (by_cases h9 : w1 = 9 <;> simp only [h9, ↓reduceIte] <;> omega)

private lemma hbal_51_c2a_arith (M q r s D w0 w1 c00 c01 c10 c11 nt : ℕ)
    (hcW0 : c00 + c01 = w0) (hcW1 : c10 + c11 = w1) (h3 : 3 * w0 + w1 ≤ 8)
    (hb3 : c01 + c11 ≤ 2) (hc01 : c01 ≤ 1) (hw0 : 0 < w0)
    (hMle : M ≤ w0 + w1) (hq1 : 1 ≤ q) (hqrs : q + r + s = 3)
    (hdM : 3 * M = (5 * c00 + 3 * c01 + 2 * c10 - 1 - w0 - min 5 (c00 + c10)) + r + D)
    (h2s : 2 * s ≤ D) (hDle : D ≤ w1) (hDsM : D ≤ s * M) (hs0 : s = 0 → D = 0)
    (d0 b3m : Bool) (hnot11 : d0 = false → b3m = false)
    (hcnt : if d0 then (if b3m then 1 ≤ c01 else 1 ≤ c00) else 1 ≤ c10)
    (hnt : nt ≤ if d0 then (if b3m then 3 else 5) else 2) :
    let io := if d0 then (if b3m then 6 else 8) else 5
    M + min (1 + (q - 1)) (nt - 1) ≤ io ∧ (0 < r + s → M - 1 + (nt - 1) ≤ io) := by
  have hsc : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hsc with rfl | rfl | rfl
  · have hD0 := hs0 rfl
    cases d0 <;> cases b3m <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnot11 hcnt hnt ⊢ <;>
      first | (exfalso; exact Bool.noConfusion (hnot11 rfl)) | omega
  · simp only [one_mul] at hDsM
    cases d0 <;> cases b3m <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnot11 hcnt hnt ⊢ <;>
      first | (exfalso; exact Bool.noConfusion (hnot11 rfl)) | omega
  · cases d0 <;> cases b3m <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnot11 hcnt hnt ⊢ <;>
      first | (exfalso; exact Bool.noConfusion (hnot11 rfl)) | omega

private lemma hbal_51_c2b_arith (M q r s D w1 c10 c11 nt : ℕ)
    (hcW1 : c10 + c11 = w1) (hw1 : w1 ≤ 8) (hb3 : c11 ≤ 2) (hc10 : 1 ≤ c10)
    (hMle : M ≤ w1) (hq1 : 1 ≤ q) (hqrs : q + r + s = 3)
    (hdM : 3 * M = (2 * c10 - 1 - min 5 c10) + r + D)
    (h2s : 2 * s ≤ D) (hDle : D ≤ w1) (hDsM : D ≤ s * M)
    (hDsF : D ≤ s * (if w1 = 8 then 2 else 4)) (hs0 : s = 0 → D = 0)
    (hnt : nt ≤ 2) :
    M + min (q - 1) (nt - 1) ≤ 5 ∧ (0 < r + s → M - 1 + (nt - 1) ≤ 5) := by
  have hsc : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hsc with rfl | rfl | rfl
  · have hD0 := hs0 rfl; omega
  · simp only [one_mul] at hDsM hDsF; by_cases h8 : w1 = 8 <;> simp only [h8, ↓reduceIte] at hDsF <;> omega
  · by_cases h8 : w1 = 8 <;> simp only [h8, ↓reduceIte] at hDsF <;> omega

private lemma hbal_51_c3_arith (M q r s D w0 w1 c00 c01 c10 c11 nt : ℕ)
    (hcW0 : c00 + c01 = w0) (hcW1 : c10 + c11 = w1) (h3 : 3 * w0 + w1 ≤ 9)
    (hb3 : c01 + c11 ≤ 2) (hc01 : c01 ≤ 1)
    (hnot99 : ¬ (w0 = 0 ∧ w1 = 9 ∧ c10 = 9))
    (hMle : M ≤ w0 + w1) (hq1 : 1 ≤ q) (hqrs : q + r + s = 5)
    (hdM : 5 * M = (6 * c00 + 4 * c01 + 3 * c10 + c11 - 1 - min 6 (c00 + c10)) + r + D)
    (h2s : 2 * s ≤ D) (hDle : D ≤ w1) (hDsM : D ≤ s * M) (hDsF : D ≤ s * 2)
    (d0 b3m : Bool)
    (hcnt : if d0 then (if b3m then 1 ≤ c01 else 1 ≤ c00) else (if b3m then 1 ≤ c11 else 1 ≤ c10))
    (h11_ok : d0 = false → b3m = true → 0 < w0 ∨ 2 ≤ c11)
    (hnt : nt ≤ if d0 then (if b3m then 4 else 6) else (if b3m then 1 else 3)) :
    let fav := if b3m then 0 else 1
    let io := if d0 then (if b3m then 6 else 8) else (if b3m then 4 else 6)
    M + min (fav + (q - 1)) (nt - 1) ≤ io ∧ (0 < r + s → M - 1 + (nt - 1) ≤ io) := by
  have hD_eq : D = 2 * s := by omega
  subst hD_eq
  have hM5 : M ≤ 5 := by
    have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hsc with rfl | rfl | rfl | rfl | rfl <;> omega
  have hM4_q2 : M = 5 → q ≤ 1 := fun hM => by
    have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hsc with rfl | rfl | rfl | rfl | rfl <;> omega
  have hM4_11 : d0 = false → b3m = true → M ≤ 4 := fun h1 h2 => by
    have h11 := h11_ok h1 h2
    have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hsc with rfl | rfl | rfl | rfl | rfl <;> omega
  cases d0 <;> cases b3m <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcnt hnt ⊢
  · omega
  · have := hM4_11 rfl rfl; omega
  · omega
  · omega

private def A99 (t : Fin 6) : Finset (Fin 9) := match t.1 with
  | 0 => {0, 1, 2, 3, 4, 5}
  | 1 => {2, 3, 6, 7}
  | 2 => {0, 1, 6, 8}
  | 3 => {1, 2, 7, 8}
  | 4 => {3, 4, 5, 8}
  | _ => {4, 5, 6, 7}

private lemma h99_forb_ok : ∀ t : Fin 6, ∀ i : Fin 9, i ∈ A99 t → t.1 ≠ 0 → t.1 - 1 ≠ i.1 / 2 := by decide
private lemma h99_need_ok : ∀ i : Fin 9, (if i.1 = 0 then 2 else 3) ≤ (Finset.univ.filter fun t : Fin 6 => i ∈ A99 t).card := by decide
private lemma h99_card0_ok : (A99 ⟨0, by omega⟩).card = 6 := by decide
private lemma h99_card_ok : ∀ t : Fin 6, t.1 ≠ 0 → (A99 t).card = 4 := by decide

set_option maxHeartbeats 2400000 in
lemma close_n4_eq_5_n3_1 (L : Finset Block13)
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
    (hL3_6 : (L.filter fun b => 3 ≤ b.card).card = 6)
    (hn4 : (L.filter fun b => b.card = 4).card = 5) : False := by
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
  have hb3_card : b3.card = 3 := (mem_filter.mp hb3_mem).2
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  have hd3_eq : ∀ v : Fin 13, d3 v = if v ∈ b3 then 1 else 0 := fun v => by
    have hfilt : (L.filter fun b => b.card = 3 ∧ v ∈ b) = L3_only.filter fun b => v ∈ b := by ext b; simp [L3_only, and_assoc]
    change (L.filter fun b => b.card = 3 ∧ v ∈ b).card = _
    rw [hfilt, hb3_eq, filter_singleton]; split_ifs <;> simp
  let W0 := Finset.univ.filter fun v : Fin 13 => d4 v = 0
  let W1 := Finset.univ.filter fun v : Fin 13 => d4 v = 1
  let P := Finset.univ.filter fun v : Fin 13 => d4 v ≤ 1
  have hP_eq : P = W0 ∪ W1 := by ext v; simp only [P, W0, W1, mem_filter, mem_union, mem_univ, true_and]; omega
  have hdisjW : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]; intro v h0 h1; have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2; omega
  have hmag := magic_w0_w1_bound L hsize hlin hcov hb4
  obtain ⟨hmag_eq0, hmag_le0⟩ := hmag
  rw [hn4] at hmag_eq0 hmag_le0
  have hmag_eq : 6 * W0.card + 2 * W1.card + 2 * (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 4).card + 16 * 5 =
      78 + ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by convert hmag_eq0
  have hmag_le : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 5 * (5 - 1) := by convert hmag_le0
  have hmag_b : 3 * W0.card + W1.card ≤ 9 := by omega
  let c00 := (W0 \ b3).card
  let c01 := (W0 ∩ b3).card
  let c10 := (W1 \ b3).card
  let c11 := (W1 ∩ b3).card
  have hcW0 : c00 + c01 = W0.card := card_sdiff_add_card_inter W0 b3
  have hcW1 : c10 + c11 = W1.card := card_sdiff_add_card_inter W1 b3
  have hc_b3 : c01 + c11 ≤ 3 := by
    have hdisj : Disjoint (W0 ∩ b3) (W1 ∩ b3) := hdisjW.mono inter_subset_left inter_subset_left
    have hsub : (W0 ∩ b3) ∪ (W1 ∩ b3) ⊆ b3 := union_subset inter_subset_right inter_subset_right
    have := card_le_card hsub; rw [card_union_of_disjoint hdisj, hb3_card] at this; exact this
  by_cases hdisj_b3 : ∃ b4s ∈ L4, Disjoint b4s b3
  · -- Case 1: `∃ b4s ∈ L4, Disjoint b4s b3`, `k = 5, d = 4` (`b4s ∪ b3` in color 4)!
    obtain ⟨b4s, hb4s, hdb4s⟩ := hdisj_b3
    have hb4s_card : b4s.card = 4 := (mem_filter.mp hb4s).2
    have hcard4 : (L4.erase b4s).card = 4 := by rw [card_erase_of_mem hb4s, show L4.card = 5 from hn4]
    let eR : ↑(L4.erase b4s) ≃ Fin 4 := (L4.erase b4s).equivFinOfCardEq hcard4
    let c3 : ↑L3 → Fin 5 := fun A =>
      if h : A.1 ∈ L4.erase b4s then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩ else ⟨4, by omega⟩
    have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
      intro A B hne hint heq
      by_cases hA : A.1 ∈ L4.erase b4s <;> by_cases hB : B.1 ∈ L4.erase b4s
      · simp only [c3, dif_pos hA, dif_pos hB] at heq
        exact hne (Subtype.ext (congrArg (fun z : ↑(L4.erase b4s) => z.1) (eR.injective (Fin.ext (congrArg (fun z : Fin 5 => z.1) heq)))))
      · simp only [c3, dif_pos hA, dif_neg hB] at heq; have := (eR ⟨A.1, hA⟩).2; have := congrArg (fun z : Fin 5 => z.1) heq; try dsimp only at this; omega
      · simp only [c3, dif_neg hA, dif_pos hB] at heq; have := (eR ⟨B.1, hB⟩).2; have := congrArg (fun z : Fin 5 => z.1) heq; try dsimp only at this; omega
      · have hcl : ∀ X : ↑L3, X.1 ∉ L4.erase b4s → X.1 = b4s ∨ X.1 = b3 := fun X hX => by
          have hm : X.1 ∈ L4 ∪ L3_only := hL3_sp ▸ X.2
          rcases mem_union.mp hm with h4 | h3
          · left; by_contra hne4; exact hX (mem_erase.mpr ⟨hne4, h4⟩)
          · right; rw [hb3_eq] at h3; exact mem_singleton.mp h3
        rcases hcl A hA with hA' | hA' <;> rcases hcl B hB with hB' | hB'
        · exact hne (Subtype.ext (hA'.trans hB'.symm))
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdb4s (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdb4s.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · exact hne (Subtype.ext (hA'.trans hB'.symm))
    have h1blk : ∀ j : Fin 4, ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1 := fun j b hb => by
      by_cases hm : b.1 ∈ L4.erase b4s
      · simp only [c3, dif_pos hm] at hb
        have h1 : eR ⟨b.1, hm⟩ = j := Fin.ext (congrArg (fun z : Fin 5 => z.1) hb)
        exact congrArg Subtype.val (show (⟨b.1, hm⟩ : ↑(L4.erase b4s)) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
      · simp only [c3, dif_neg hm] at hb; have := j.2; have := congrArg (fun z : Fin 5 => z.1) hb; try dsimp only at this; omega
    have h2blk4 : ∀ b : ↑L3, c3 b = ⟨4, by omega⟩ → b.1 = b4s ∨ b.1 = b3 := fun b hb => by
      by_cases hm : b.1 ∈ L4.erase b4s
      · simp only [c3, dif_pos hm] at hb; have := (eR ⟨b.1, hm⟩).2; have := congrArg (fun z : Fin 5 => z.1) hb; try dsimp only at this; omega
      · have hbm : b.1 ∈ L4 ∪ L3_only := hL3_sp ▸ b.2
        rcases mem_union.mp hbm with h4 | h3
        · left; by_contra hne4; exact hm (mem_erase.mpr ⟨hne4, h4⟩)
        · right; rw [hb3_eq] at h3; exact mem_singleton.mp h3
    by_cases hPe : P.card = 0
    · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe)
        (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
    · let Aset := if W0.Nonempty then W0 else W1 \ b3
      let Bset := P \ Aset
      have hAB_sub : Aset ⊆ P := by
        dsimp only [Aset]; split_ifs
        · rw [hP_eq]; exact subset_union_left
        · rw [hP_eq]; exact sdiff_subset.trans subset_union_right
      have hAB_disj : Disjoint Aset Bset := disjoint_sdiff_self_right
      have hAB_un : Aset ∪ Bset = P := union_sdiff_of_subset hAB_sub
      obtain ⟨xs, hxs_inj, hxs_ran, hxs_A, hxs_B⟩ := enum_partition_2 Aset Bset hAB_disj
      have hm_pos : 0 < Aset.card + Bset.card := by rw [← card_union_of_disjoint hAB_disj, hAB_un]; omega
      have hcard_m : Aset.card + Bset.card = W0.card + W1.card := by
        rw [← card_union_of_disjoint hAB_disj, hAB_un, hP_eq, card_union_of_disjoint hdisjW]
      have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hAB_un]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
      let forbid_mid : Fin (Aset.card + Bset.card) → Finset (Fin 4) := fun i =>
        Finset.univ.filter fun j : Fin 4 => xs i ∈ (eR.symm j).1
      have hforb_le : ∀ i, (forbid_mid i).card ≤ d4 (xs i) := fun i => by
        refine Finset.card_le_card_of_injOn (fun j : Fin 4 => (eR.symm j).1) (fun j hj => ?_)
          (fun a _ b _ h => eR.symm.injective (Subtype.ext h))
        have hm := (mem_erase.mp (eR.symm j).2).2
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
      let Fmax1 : ℕ := if 8 ≤ 3 * W0.card + W1.card then 2 else 4
      have hFmax : ∀ j : Fin 4, (Finset.univ.filter fun i : Fin (Aset.card + Bset.card) => j ∈ forbid_mid i).card ≤ Fmax1 := fun j => by
        dsimp only [Fmax1]; split_ifs with h8
        · have hc18 : 18 ≤ ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by omega
          have hw2 := w1_per_4block_le_2_of_n4_5_high L hsize hlin hcov hb4 hn4 hc18 (fun hlt => by omega)
          have hsub : (Finset.univ.filter fun i : Fin (Aset.card + Bset.card) => j ∈ forbid_mid i).image xs ⊆
              (eR.symm j).1.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1 := by
            intro v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
            have hmem : xs i ∈ (eR.symm j).1 := (mem_filter.mp (mem_filter.mp hi).2).2
            have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            have hm4 := (mem_erase.mp (eR.symm j).2).2
            have hge1 : 1 ≤ d4 (xs i) := Finset.card_pos.mpr ⟨(eR.symm j).1, mem_filter.mpr ⟨(mem_filter.mp hm4).1, (mem_filter.mp hm4).2, hmem⟩⟩
            exact mem_filter.mpr ⟨hmem, by change d4 (xs i) = 1; omega⟩
          rw [← card_image_of_injective _ hxs_inj]
          exact (card_le_card hsub).trans (hw2 (eR.symm j).1 (mem_erase.mp (eR.symm j).2).2)
        · have hsub : (Finset.univ.filter fun i : Fin (Aset.card + Bset.card) => j ∈ forbid_mid i).image xs ⊆ (eR.symm j).1 := by
            intro v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv; exact (mem_filter.mp (mem_filter.mp hi).2).2
          rw [← card_image_of_injective _ hxs_inj]
          exact (card_le_card hsub).trans (le_of_eq (mem_filter.mp (mem_erase.mp (eR.symm j).2).2).2)
      let need_tot : Fin (Aset.card + Bset.card) → ℕ := fun i =>
        let v := xs i
        (if d4 v = 0 then (if v ∈ b3 then 3 else 5) else (if v ∈ b3 then 0 else 2)) -
          (if i.1 = 0 ∧ (d4 v = 0 ∨ v ∉ b3) then 1 else 0)
      have hsum_tot : ∑ i : Fin (Aset.card + Bset.card), need_tot i =
          5 * c00 + 3 * c01 + 2 * c10 - (if 0 < W0.card + c10 then 1 else 0) := by
        let fbase : Fin 13 → ℕ := fun v => if d4 v = 0 then (if v ∈ b3 then 3 else 5) else (if v ∈ b3 then 0 else 2)
        have hsum_base : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = 5 * c00 + 3 * c01 + 2 * c10 := by
          have hbij : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = ∑ v ∈ P, fbase v :=
            Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i) (fun _ _ _ _ h => hxs_inj h)
              (fun v hv => by rw [← hAB_un] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩) (fun _ _ => rfl)
          rw [hbij, hP_eq, sum_union hdisjW]
          have hW0s : ∑ v ∈ W0, fbase v = 5 * c00 + 3 * c01 := by
            rw [← sdiff_union_inter W0 b3, sum_union (disjoint_sdiff_inter W0 b3)]
            have h1 : ∑ v ∈ W0 \ b3, fbase v = 5 * c00 := by
              calc _ = ∑ _v ∈ W0 \ b3, 5 := sum_congr rfl fun v hv => by simp [fbase, (mem_filter.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2]
                _ = 5 * c00 := by rw [sum_const, smul_eq_mul]; ring
            have h2 : ∑ v ∈ W0 ∩ b3, fbase v = 3 * c01 := by
              calc _ = ∑ _v ∈ W0 ∩ b3, 3 := sum_congr rfl fun v hv => by simp [fbase, (mem_filter.mp (mem_inter.mp hv).1).2, (mem_inter.mp hv).2]
                _ = 3 * c01 := by rw [sum_const, smul_eq_mul]; ring
            omega
          have hW1s : ∑ v ∈ W1, fbase v = 2 * c10 := by
            rw [← sdiff_union_inter W1 b3, sum_union (disjoint_sdiff_inter W1 b3)]
            have h1 : ∑ v ∈ W1 \ b3, fbase v = 2 * c10 := by
              calc _ = ∑ _v ∈ W1 \ b3, 2 := sum_congr rfl fun v hv => by
                    have hd1 : d4 v = 1 := (mem_filter.mp (mem_sdiff.mp hv).1).2
                    simp [fbase, show d4 v ≠ 0 by omega, (mem_sdiff.mp hv).2]
                _ = 2 * c10 := by rw [sum_const, smul_eq_mul]; ring
            have h2 : ∑ v ∈ W1 ∩ b3, fbase v = 0 := sum_eq_zero fun v hv => by
              have hd1 : d4 v = 1 := (mem_filter.mp (mem_inter.mp hv).1).2
              simp [fbase, show d4 v ≠ 0 by omega, (mem_inter.mp hv).2]
            omega
          omega
        let i0 : Fin (Aset.card + Bset.card) := ⟨0, hm_pos⟩
        have hsp1 := add_sum_erase Finset.univ need_tot (mem_univ i0)
        have hsp2 := add_sum_erase Finset.univ (fun i => fbase (xs i)) (mem_univ i0)
        have hrest : ∑ i ∈ Finset.univ.erase i0, need_tot i = ∑ i ∈ Finset.univ.erase i0, fbase (xs i) :=
          sum_congr rfl fun i hi => by
            have hne : i.1 ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
            simp [need_tot, fbase, hne]
        by_cases hpos : 0 < W0.card + c10
        · have hApos : 0 < Aset.card := by
            dsimp only [Aset]; split_ifs with h0
            · exact Finset.card_pos.mpr h0
            · have hW00 : W0.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h0)
              change 0 < c10; omega
          have h0A : xs i0 ∈ Aset := (hxs_A i0).mpr hApos
          have hcond : d4 (xs i0) = 0 ∨ xs i0 ∉ b3 := by
            dsimp only [Aset] at h0A; split_ifs at h0A
            · exact Or.inl (mem_filter.mp h0A).2
            · exact Or.inr (mem_sdiff.mp h0A).2
          have h0eq : need_tot i0 = fbase (xs i0) - 1 := by simp [need_tot, fbase, i0, hcond]
          have hfb_pos : 1 ≤ fbase (xs i0) := by dsimp only [fbase]; rcases hcond with h0 | hnb <;> split_ifs <;> omega
          rw [if_pos hpos]; omega
        · have hW00 : W0.card = 0 := by omega
          have hc10_0 : c10 = 0 := by omega
          have hcond : ¬ (d4 (xs i0) = 0 ∨ xs i0 ∉ b3) := by
            rintro (h0 | hnb)
            · have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
            · have hp : d4 (xs i0) ≤ 1 := (mem_filter.mp (hxs_P i0)).2
              have hd1 : d4 (xs i0) = 1 := by
                by_contra hne1; have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i0, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩; omega
              have : 0 < c10 := Finset.card_pos.mpr ⟨xs i0, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd1⟩, hnb⟩⟩
              omega
          have h0eq : need_tot i0 = fbase (xs i0) := by simp [need_tot, fbase, i0, hcond]
          rw [if_neg hpos]; omega
      let io_mid1 : Fin (Aset.card + Bset.card) → ℕ := fun i =>
        if d4 (xs i) = 0 then (if xs i ∈ b3 then 6 else 8)
        else if xs i ∈ b3 then 0 else (if 3 * W0.card + W1.card = 9 then 6 else 5)
      have hio1 : ∀ j : Fin 4, ∀ i, j ∉ forbid_mid i →
          io_mid1 i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
            ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → Disjoint e b.1).card := by
        intro j i hnf
        have hnot : xs i ∉ (eR.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
        have hjb4 : (eR.symm j).1.card = 4 := (mem_filter.mp (mem_erase.mp (eR.symm j).2).2).2
        have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
        change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
        have h3i := hd3_eq (xs i); have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
        dsimp only [io_mid1]
        by_cases hd0 : d4 (xs i) = 0
        · simp only [if_pos hd0]
          have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j) hnot
          refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega
        · have hd1 : d4 (xs i) = 1 := by omega
          simp only [if_neg hd0]
          by_cases hmb : xs i ∈ b3
          · simp only [if_pos hmb]; exact Nat.zero_le _
          · simp only [if_neg hmb]
            by_cases h9 : 3 * W0.card + W1.card = 9
            · simp only [if_pos h9]
              have hc20 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 5 * (5 - 1) := by omega
              have hall4 := all_L4_inter_of_c2_eq L (by rw [hn4]; convert hc20)
              obtain ⟨B, hB⟩ := Finset.card_pos.mp (by change 0 < d4 (xs i); omega : 0 < (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card)
              obtain ⟨hBL, hB4, hxiB⟩ := mem_filter.mp hB
              have hne : (eR.symm j).1 ≠ B := fun heq => hnot (heq ▸ hxiB)
              have hint := hall4 _ (mem_erase.mp (eR.symm j).2).2 B (mem_filter.mpr ⟨hBL, hB4⟩) hne
              have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 B (h1blk j) hnot hBL (by omega) hxiB hint
              refine le_trans ?_ hav; split_ifs at h3i <;> omega
            · simp only [if_neg h9]
              have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j) hnot
              refine le_trans ?_ hav; split_ifs at h3i <;> omega
      by_cases hc00_pos : 0 < c00
      · -- Case 1a (`c00 > 0`): `f = 1` (`b4s ∪ b3` FIRST on `W0 \ b3`), `d = 4`, `l = 0`!
        let ord0 : Fin 5 ≃ Fin 5 :=
          { toFun := fun t => if t.1 = 0 then ⟨4, by omega⟩ else ⟨t.1 - 1, by omega⟩
            invFun := fun t => if h4 : t.1 = 4 then ⟨0, by omega⟩ else ⟨t.1 + 1, by have := t.2; omega⟩
            left_inv := fun t => by fin_cases t <;> simp
            right_inv := fun t => by fin_cases t <;> simp }
        have hord_0 : ord0 ⟨0, by omega⟩ = ⟨4, by omega⟩ := by simp [ord0]
        have hord_mid : ∀ j : Fin 4, ord0 ⟨1 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := fun j => by fin_cases j <;> simp [ord0]
        let A_first_set : Finset (Fin (Aset.card + Bset.card)) := Finset.univ.filter fun i => xs i ∈ W0 \ b3
        have hAfirst_card : A_first_set.card = c00 :=
          Finset.card_bij (fun i _ => xs i) (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ _ h => hxs_inj h)
            (fun v hv => by
              have hvP : v ∈ P := by rw [hP_eq]; exact mem_union_left _ (mem_sdiff.mp hv).1
              obtain ⟨i, hi⟩ := (hxs_ran v).mp (hAB_un.symm ▸ hvP)
              exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ hv⟩, hi⟩)
        let A_first : Fin 1 → Finset (Fin (Aset.card + Bset.card)) := fun _ => A_first_set
        let need_mid : Fin (Aset.card + Bset.card) → ℕ := fun i => need_tot i - (if xs i ∈ W0 \ b3 then 1 else 0)
        have hnm_add : ∀ i, (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card + need_mid i = need_tot i := fun i => by
          by_cases h00 : xs i ∈ W0 \ b3
          · have h1 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card = 1 := by
              have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = Finset.univ := by ext u; simp [A_first, A_first_set, mem_sdiff.mp h00]
              rw [this]; simp
            have hd0 : d4 (xs i) = 0 := (mem_filter.mp (mem_sdiff.mp h00).1).2
            have hnb : xs i ∉ b3 := (mem_sdiff.mp h00).2
            rw [h1]; dsimp only [need_mid, need_tot]; simp only [if_pos h00, if_pos hd0, if_neg hnb]; split_ifs <;> omega
          · have h0 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card = 0 := by
              have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = ∅ := by ext u; simp only [A_first, A_first_set, mem_filter, mem_univ, true_and, notMem_empty, iff_false]; exact h00
              rw [this]; simp
            rw [h0]; dsimp only [need_mid]; rw [if_neg h00]; omega
        have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 4 := fun i => by
          have hf := hforb_le i; have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
          by_cases hd0 : d4 (xs i) = 0
          · by_cases hmb : xs i ∈ b3
            · dsimp only [need_mid, need_tot]; simp only [if_pos hd0, if_pos hmb]; split_ifs <;> omega
            · have h00 : xs i ∈ W0 \ b3 := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd0⟩, hmb⟩
              dsimp only [need_mid, need_tot]; simp only [if_pos hd0, if_neg hmb, if_pos h00]; split_ifs <;> omega
          · dsimp only [need_mid, need_tot]; simp only [if_neg hd0]; split_ifs <;> omega
        have hsum_mid : ∑ i : Fin (Aset.card + Bset.card), need_mid i = 4 * c00 + 3 * c01 + 2 * c10 - 1 := by
          have hadd : ∑ i : Fin (Aset.card + Bset.card), need_tot i =
              (∑ i : Fin (Aset.card + Bset.card), need_mid i) + c00 := by
            have h1 : ∑ i : Fin (Aset.card + Bset.card), (if xs i ∈ W0 \ b3 then 1 else 0) = c00 := by
              rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; exact hAfirst_card
            rw [← h1, ← sum_add_distrib]
            exact sum_congr rfl fun i _ => by
              dsimp only [need_mid]
              by_cases h00 : xs i ∈ W0 \ b3
              · have hd0 : d4 (xs i) = 0 := (mem_filter.mp (mem_sdiff.mp h00).1).2
                have hnb : xs i ∉ b3 := (mem_sdiff.mp h00).2
                dsimp only [need_tot]; simp only [if_pos h00, if_pos hd0, if_neg hnb]; split_ifs <;> omega
              · rw [if_neg h00]; omega
          rw [if_pos (by omega : 0 < W0.card + c10)] at hsum_tot; omega
        let f_av : Fin (Aset.card + Bset.card) → Finset (Fin 1) := fun i => if xs i ∈ b3 then ∅ else Finset.univ
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
          precover_from_parts_Fmax L (f := 1) (d := 4) (l := 0) (by omega) (by omega)
            c3 ord0 xs hxs_inj A_first (fun t => Fin.elim0 t)
            need_mid forbid_mid Fmax1 hFmax hfeas
            (fun t i hi b hb => by
              have ht0 : t = 0 := Subsingleton.elim t 0; rw [ht0] at hb
              change c3 b = ord0 ⟨0, by omega⟩ at hb; rw [hord_0] at hb
              have h00 : xs i ∈ W0 \ b3 := (mem_filter.mp hi).2
              rcases h2blk4 b hb with hb_eq | hb_eq
              · rw [hb_eq]; intro hm; have hge1 : 1 ≤ d4 (xs i) := Finset.card_pos.mpr ⟨b4s, mem_filter.mpr ⟨(mem_filter.mp hb4s).1, hb4s_card, hm⟩⟩
                have hd0 : d4 (xs i) = 0 := (mem_filter.mp (mem_sdiff.mp h00).1).2; omega
              · rw [hb_eq]; exact (mem_sdiff.mp h00).2)
            (fun j i hnf b hb => by
              change c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ at hb; rw [hord_mid j] at hb
              rw [h1blk j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
            (fun t => Fin.elim0 t)
            (fun t i hi => by
              have ht0 : t = 0 := Subsingleton.elim t 0; rw [ht0]
              change (A_first 0).card + 0 ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
                ∀ b, c3 b = ord0 ⟨0, by omega⟩ → Disjoint e b.1).card
              rw [hord_0]
              have h00 : xs i ∈ W0 \ b3 := (mem_filter.mp hi).2
              have hd0 : d4 (xs i) = 0 := (mem_filter.mp (mem_sdiff.mp h00).1).2
              have hnb3 : xs i ∉ b3 := (mem_sdiff.mp h00).2
              have hnb4s : xs i ∉ b4s := fun hm => by
                have : 0 < d4 (xs i) := Finset.card_pos.mpr ⟨b4s, mem_filter.mpr ⟨(mem_filter.mp hb4s).1, hb4s_card, hm⟩⟩; omega
              have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
              change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
              have h3i : d3 (xs i) = 0 := by rw [hd3_eq, if_neg hnb3]
              have hav := avail_L2_ge_2blk L hlin c3 (xs i) ⟨4, by omega⟩ b4s b3 h2blk4 hnb4s hnb3
              dsimp only [A_first]; rw [hAfirst_card]; exact le_trans (by omega) hav)
            (fun t => Fin.elim0 t)
            io_mid1
            (fun j i hnf => by
              change io_mid1 i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
                ∀ b, c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card
              rw [hord_mid j]; exact hio1 j i hnf)
            f_av
            (fun i u hav => by
              dsimp only [f_av]
              have hnb3 : xs i ∉ b3 := by
                have hu0 : u = 0 := Subsingleton.elim u 0
                have hb3_L3 : b3 ∈ L3 := hL3_sp ▸ mem_union_right _ hb3_mem
                have hcb : c3 ⟨b3, hb3_L3⟩ = ord0 ⟨u.1, by have := u.2; omega⟩ := by
                  have h1 : ord0 ⟨u.1, by have := u.2; omega⟩ = ⟨4, by omega⟩ := by
                    have hu_eq : (⟨u.1, by have := u.2; omega⟩ : Fin 5) = ⟨0, by omega⟩ := Fin.ext (by simp [hu0])
                    rw [hu_eq]; exact hord_0
                  rw [h1]; dsimp only [c3]
                  have hnb : b3 ∉ L4.erase b4s := fun hm => by have := (mem_filter.mp (mem_erase.mp hm).2).2; omega
                  rw [dif_neg hnb]
                exact hav ⟨b3, hb3_L3⟩ hcb
              rw [if_neg hnb3]; exact mem_univ u)
            (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hDsF hs0 i hnd_pos => by
              simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero]
              rw [hnm_add i]; rw [hsum_mid] at hdM
              have hD_le : D ≤ W1.card := hDF.trans hforb_sum
              have hM_le : M ≤ W0.card + W1.card := by omega
              have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
              dsimp only [Fmax1] at hDsF
              by_cases hd0 : d4 (xs i) = 0
              · by_cases hmb : xs i ∈ b3
                · have h01p : 1 ≤ c01 := Finset.card_pos.mpr ⟨xs i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd0⟩, hmb⟩⟩
                  dsimp only [f_av, need_tot, io_mid1]; simp only [if_pos hd0, if_pos hmb, card_empty]
                  exact hbal_51_c1a_arith M q r s D W0.card W1.card c00 c01 c10 c11 _ hcW0 hcW1 hmag_b hc_b3 hc00_pos hM_le hq1 hqrs hdM h2s hD_le hDsM hDsF hs0 true true (fun h => by cases h) h01p (by simp only [↓reduceIte]; split_ifs <;> omega)
                · dsimp only [f_av, need_tot, io_mid1]; simp only [if_pos hd0, if_neg hmb, card_univ, Fintype.card_fin]
                  exact hbal_51_c1a_arith M q r s D W0.card W1.card c00 c01 c10 c11 _ hcW0 hcW1 hmag_b hc_b3 hc00_pos hM_le hq1 hqrs hdM h2s hD_le hDsM hDsF hs0 true false (fun h => by cases h) hc00_pos (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega)
              · have hd1 : d4 (xs i) = 1 := by omega
                have hnb : xs i ∉ b3 := fun hmb => by dsimp only [need_mid, need_tot] at hnd_pos; simp [hd0, hmb] at hnd_pos
                have h10p : 1 ≤ c10 := Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd1⟩, hnb⟩⟩
                dsimp only [f_av, need_tot, io_mid1]; simp only [if_neg hd0, if_neg hnb, card_univ, Fintype.card_fin]
                exact hbal_51_c1a_arith M q r s D W0.card W1.card c00 c01 c10 c11 _ hcW0 hcW1 hmag_b hc_b3 hc00_pos hM_le hq1 hqrs hdM h2s hD_le hDsM hDsF hs0 false false (fun _ => rfl) h10p (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega))
        refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
          (fun v hv => (hxs_ran v).mp (by rw [hAB_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
          N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
          (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
        · have hc := hN0_cov ⟨0, hm_pos⟩
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
          rw [hnm_add ⟨0, hm_pos⟩] at hc
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
          change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 at h12
          have h3i := hd3_eq (xs ⟨0, hm_pos⟩); have hp : d4 (xs ⟨0, hm_pos⟩) ≤ 1 := (mem_filter.mp (hxs_P ⟨0, hm_pos⟩)).2
          dsimp only [need_tot] at hc; split_ifs at hc h3i <;> omega
        · intro i hi
          have hc := hN0_cov i
          simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
          rw [hnm_add i] at hc
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
          have h3i := hd3_eq (xs i); have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
          have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          dsimp only [need_tot] at hc; simp only [hi0, false_and, ↓reduceIte, Nat.sub_zero] at hc; split_ifs at hc h3i <;> omega
      · have hc00_0 : c00 = 0 := by omega
        by_cases hc10_le6 : c10 ≤ 6
        · -- Case 1b (`c00 = 0, c10 ≤ 6`): `f = 0, d = 4, l = 0`!
          have hfeas : ∀ i, need_tot i + (forbid_mid i).card ≤ 4 := fun i => by
            have hf := hforb_le i; have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            by_cases hd0 : d4 (xs i) = 0
            · have hmb : xs i ∈ b3 := by
                by_contra hnb
                have : 0 < c00 := Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd0⟩, hnb⟩⟩; omega
              dsimp only [need_tot]; simp only [if_pos hd0, if_pos hmb]; split_ifs <;> omega
            · dsimp only [need_tot]; simp only [if_neg hd0]; split_ifs <;> omega
          obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
            precover_from_parts_Fmax L (f := 0) (d := 4) (l := 0) (by omega) (by omega)
              c3 (Equiv.refl (Fin 5)) xs hxs_inj (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
              need_tot forbid_mid Fmax1 hFmax hfeas
              (fun t => Fin.elim0 t)
              (fun j i hnf b hb => by
                have hemb : (Equiv.refl (Fin 5)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
                rw [hemb] at hb; rw [h1blk j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
              (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
              io_mid1
              (fun j i hnf => by
                have hemb : (Equiv.refl (Fin 5)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
                rw [hemb]; exact hio1 j i hnf)
              (fun _ => ∅) (fun _ u => Fin.elim0 u)
              (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hDsF hs0 i hnd_pos => by
                simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero]
                rw [hsum_tot] at hdM
                have hD_le : D ≤ W1.card := hDF.trans hforb_sum
                have hM_le : M ≤ W0.card + W1.card := by omega
                have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
                have hc00_0 : c00 = 0 := by omega
                have hcW0' : c01 = W0.card := by omega
                rw [hc00_0, mul_zero, zero_add] at hdM
                dsimp only [Fmax1] at hDsF
                by_cases hd0 : d4 (xs i) = 0
                · have hmb : xs i ∈ b3 := by
                    by_contra hnb
                    have : 0 < c00 := Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd0⟩, hnb⟩⟩; omega
                  have h01p : 1 ≤ c01 := Finset.card_pos.mpr ⟨xs i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd0⟩, hmb⟩⟩
                  dsimp only [need_tot, io_mid1]; simp only [if_pos hd0, if_pos hmb]
                  exact hbal_51_c1b_arith M q r s D W0.card W1.card c01 c10 c11 _ hcW0' hcW1 hmag_b hc_b3 hc10_le6 hM_le hq1 hqrs hdM h2s hD_le hDsM hDsF hs0 true h01p (by simp only [↓reduceIte]; split_ifs <;> omega)
                · have hd1 : d4 (xs i) = 1 := by omega
                  have hnb : xs i ∉ b3 := fun hmb => by dsimp only [need_tot] at hnd_pos; simp [hd0, hmb] at hnd_pos
                  have h10p : 1 ≤ c10 := Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd1⟩, hnb⟩⟩
                  dsimp only [need_tot, io_mid1]; simp only [if_neg hd0, if_neg hnb]
                  exact hbal_51_c1b_arith M q r s D W0.card W1.card c01 c10 c11 _ hcW0' hcW1 hmag_b hc_b3 hc10_le6 hM_le hq1 hqrs hdM h2s hD_le hDsM hDsF hs0 false h10p (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega))
          refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
            (fun v hv => (hxs_ran v).mp (by rw [hAB_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
            N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
            (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
          · have hc := hN0_cov ⟨0, hm_pos⟩
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
            change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 at h12
            have h3i := hd3_eq (xs ⟨0, hm_pos⟩); have hp : d4 (xs ⟨0, hm_pos⟩) ≤ 1 := (mem_filter.mp (hxs_P ⟨0, hm_pos⟩)).2
            dsimp only [need_tot] at hc; split_ifs at hc h3i <;> omega
          · intro i hi
            have hc := hN0_cov i
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add, add_zero] at hc
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
            change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
            have h3i := hd3_eq (xs i); have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
            dsimp only [need_tot] at hc; simp only [hi0, false_and, ↓reduceIte, Nat.sub_zero] at hc; split_ifs at hc h3i <;> omega
        · -- Case 1c (`c00 = 0, c10 ≥ 7`, so `W0 = 0`!): `f = 0, d = 4, l = 1` putting 1 vertex `v_last ∈ (W1 \ b3) \ b4s` on color 4!
          have hW0_0 : W0.card = 0 := by omega
          have hc01_0 : c01 = 0 := by omega
          have hex_vl : ((W1 \ b3) \ b4s).Nonempty := by
            have hsp := card_sdiff_add_card_inter (W1 \ b3) b4s
            have hle : ((W1 \ b3) ∩ b4s).card ≤ b4s.card := card_le_card inter_subset_right
            exact Finset.card_pos.mp (by change 0 < ((W1 \ b3) \ b4s).card; omega)
          obtain ⟨vl, hvl⟩ := hex_vl
          have hvl_W1 : vl ∈ W1 := (mem_sdiff.mp (mem_sdiff.mp hvl).1).1
          have hvl_nb3 : vl ∉ b3 := (mem_sdiff.mp (mem_sdiff.mp hvl).1).2
          have hvl_nb4s : vl ∉ b4s := (mem_sdiff.mp hvl).2
          obtain ⟨il, hil⟩ := (hxs_ran vl).mp (by rw [hAB_un, hP_eq]; exact mem_union_right _ hvl_W1)
          let A_last : Fin 1 → Finset (Fin (Aset.card + Bset.card)) := fun _ => {il}
          let need_mid : Fin (Aset.card + Bset.card) → ℕ := fun i => need_tot i - (if i = il then 1 else 0)
          have hnm_add : ∀ i, need_mid i + (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u).card = need_tot i := fun i => by
            by_cases hi : i = il
            · subst hi
              have h1 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u).card = 1 := by simp [A_last]
              have hd1 : d4 (xs i) = 1 := by rw [hil]; exact (mem_filter.mp hvl_W1).2
              have hnb : xs i ∉ b3 := by rw [hil]; exact hvl_nb3
              rw [h1]; dsimp only [need_mid, need_tot]; simp only [if_pos rfl, show d4 (xs i) ≠ 0 by omega, ↓reduceIte, hnb]; split_ifs <;> omega
            · have h0 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u).card = 0 := by
                have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u) = ∅ := by ext u; simp [A_last, hi]
                rw [this]; simp
              rw [h0]; dsimp only [need_mid]; rw [if_neg hi]; omega
          have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 4 := fun i => by
            have hf := hforb_le i; have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            have hne0 : d4 (xs i) ≠ 0 := fun h0 => by have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
            dsimp only [need_mid, need_tot]; simp only [if_neg hne0]; split_ifs <;> omega
          have hsum_mid : ∑ i : Fin (Aset.card + Bset.card), need_mid i = 2 * c10 - 2 := by
            have hsp1 := add_sum_erase Finset.univ need_mid (mem_univ il)
            have hsp2 := add_sum_erase Finset.univ need_tot (mem_univ il)
            have hrest : ∑ i ∈ Finset.univ.erase il, need_mid i = ∑ i ∈ Finset.univ.erase il, need_tot i :=
              sum_congr rfl fun i hi => by simp [need_mid, (mem_erase.mp hi).1]
            have hle1 : 1 ≤ need_tot il := by
              have hd1 : d4 (xs il) = 1 := by rw [hil]; exact (mem_filter.mp hvl_W1).2
              have hnb : xs il ∉ b3 := by rw [hil]; exact hvl_nb3
              dsimp only [need_tot]; simp only [show d4 (xs il) ≠ 0 by omega, ↓reduceIte, hnb]; split_ifs <;> omega
            have hl_eq : need_mid il = need_tot il - 1 := by simp [need_mid]
            rw [if_pos (by omega : 0 < W0.card + c10)] at hsum_tot; omega
          obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
            precover_from_parts_Fmax L (f := 0) (d := 4) (l := 1) (by omega) (by omega)
              c3 (Equiv.refl (Fin 5)) xs hxs_inj (fun t => Fin.elim0 t) A_last
              need_mid forbid_mid Fmax1 hFmax hfeas
              (fun t => Fin.elim0 t)
              (fun j i hnf b hb => by
                have hemb : (Equiv.refl (Fin 5)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
                rw [hemb] at hb; rw [h1blk j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
              (fun t i hi b hb => by
                have hemb : (Equiv.refl (Fin 5)) ⟨0 + 4 + t.1, by have := t.2; omega⟩ = ⟨4, by omega⟩ := Fin.ext (by simp)
                rw [hemb] at hb
                have hi_eq : i = il := mem_singleton.mp hi; rw [hi_eq, hil]
                rcases h2blk4 b hb with rfl | rfl; exact hvl_nb4s; exact hvl_nb3)
              (fun t => Fin.elim0 t)
              (fun t i hi => by
                have hemb : (Equiv.refl (Fin 5)) ⟨0 + 4 + t.1, by have := t.2; omega⟩ = ⟨4, by omega⟩ := Fin.ext (by simp)
                rw [hemb]
                have hi_eq : i = il := mem_singleton.mp hi
                have hd1 : d4 (xs i) = 1 := by rw [hi_eq, hil]; exact (mem_filter.mp hvl_W1).2
                have hnb3 : xs i ∉ b3 := by rw [hi_eq, hil]; exact hvl_nb3
                have hnb4s : xs i ∉ b4s := by rw [hi_eq, hil]; exact hvl_nb4s
                have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
                change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
                have h3i : d3 (xs i) = 0 := by rw [hd3_eq, if_neg hnb3]
                have hav := avail_L2_ge_2blk L hlin c3 (xs i) ⟨4, by omega⟩ b4s b3 h2blk4 hnb4s hnb3
                simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add]
                rw [hnm_add i]; dsimp only [A_last, need_tot]; rw [card_singleton]
                simp only [show d4 (xs i) ≠ 0 by omega, ↓reduceIte, hnb3]; refine le_trans ?_ hav; split_ifs <;> omega)
              io_mid1
              (fun j i hnf => by
                have hemb : (Equiv.refl (Fin 5)) ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := Fin.ext (by simp)
                rw [hemb]; exact hio1 j i hnf)
              (fun _ => ∅) (fun _ u => Fin.elim0 u)
              (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hDsF hs0 i hnd_pos => by
                simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add]
                rw [hnm_add i]; rw [hsum_mid] at hdM
                have hD_le : D ≤ W1.card := hDF.trans hforb_sum
                have hM_le : M ≤ W1.card := by omega
                have hne0 : d4 (xs i) ≠ 0 := fun h0 => by have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
                have hnb : xs i ∉ b3 := fun hmb => by dsimp only [need_mid, need_tot] at hnd_pos; simp [hne0, hmb] at hnd_pos
                have hw0_0 : W0.card = 0 := by omega
                dsimp only [Fmax1] at hDsF; rw [hw0_0, mul_zero, zero_add] at hDsF
                dsimp only [need_tot, io_mid1]; simp only [if_neg hne0, if_neg hnb, hw0_0, mul_zero, zero_add]
                exact hbal_51_c1c_arith M q r s D W1.card c10 c11 _ hcW1 (by omega) (by omega) hM_le hq1 hqrs hdM h2s hD_le hDsM hDsF hs0 (by split_ifs <;> omega))
          refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
            (fun v hv => (hxs_ran v).mp (by rw [hAB_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
            N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
            (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
          · have hc := hN0_cov ⟨0, hm_pos⟩
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add] at hc
            rw [hnm_add ⟨0, hm_pos⟩] at hc
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
            change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 at h12
            have h3i := hd3_eq (xs ⟨0, hm_pos⟩); have hp : d4 (xs ⟨0, hm_pos⟩) ≤ 1 := (mem_filter.mp (hxs_P ⟨0, hm_pos⟩)).2
            dsimp only [need_tot] at hc; split_ifs at hc h3i <;> omega
          · intro i hi
            have hc := hN0_cov i
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add] at hc
            rw [hnm_add i] at hc
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
            change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
            have h3i := hd3_eq (xs i); have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
            dsimp only [need_tot] at hc; simp only [hi0, false_and, ↓reduceIte, Nat.sub_zero] at hc; split_ifs at hc h3i <;> omega
  · -- `b3` hits all 5 four-blocks: `c01 + c11 ≤ 2`, `c01 ≤ 1`, `c01 = 1 → c11 = 0`!
    push Not at hdisj_b3
    have hhits5 : ∀ a ∈ L4, (a ∩ b3).Nonempty := fun a ha => by
      obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hdisj_b3 a ha)
      exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
    have hsum_b3 : ∑ v ∈ b3, d4 v = 5 := by
      have hd4_eq : ∀ v : Fin 13, d4 v = (L4.filter fun a => v ∈ a).card := fun v => by
        change (L.filter fun a => a.card = 4 ∧ v ∈ a).card = _; congr 1; ext a; simp [L4, and_assoc]
      have hdisj : Set.PairwiseDisjoint (b3 : Set (Fin 13)) (fun v => L4.filter fun a => v ∈ a) := by
        intro x hx y hy hxy; show Disjoint _ _; rw [Finset.disjoint_left]; intro a hax hay
        have haL : a ∈ L := (mem_filter.mp (mem_filter.mp hax).1).1
        have ha4 : a.card = 4 := (mem_filter.mp (mem_filter.mp hax).1).2
        have hne : a ≠ b3 := fun h => by rw [h, hb3_card] at ha4; omega
        have h2 : 2 ≤ (a ∩ b3).card := by
          have hsub : ({x, y} : Block13) ⊆ a ∩ b3 := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact mem_inter.mpr ⟨(mem_filter.mp hax).2, hx⟩
            · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨(mem_filter.mp hay).2, hy⟩
          exact (by rw [card_pair hxy] : 2 ≤ ({x, y} : Block13).card).trans (card_le_card hsub)
        have := hlin a haL b3 (mem_filter.mp hb3_mem).1 hne; omega
      have hunion : b3.biUnion (fun v => L4.filter fun a => v ∈ a) = L4 := by
        ext a; rw [mem_biUnion]; constructor
        · rintro ⟨_, _, ha⟩; exact (mem_filter.mp ha).1
        · intro ha; obtain ⟨v, hv⟩ := hhits5 a ha
          exact ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨ha, (mem_inter.mp hv).1⟩⟩
      have hc := card_biUnion hdisj; rw [hunion, show L4.card = 5 from hn4] at hc
      exact (sum_congr rfl fun v _ => hd4_eq v).trans hc.symm
    have hle3 : ∀ v ∈ b3, d4 v ≤ 3 := fun v hv => by
      have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
      change _ + 3 * d4 v + 2 * d3 v = 12 at h12
      have h3v : d3 v = 1 := by rw [hd3_eq, if_pos hv]
      omega
    have hc_b3_tight : c01 + c11 ≤ 2 ∧ c01 ≤ 1 ∧ (c01 = 1 → c11 = 0) := by
      have hsum_P_b3 : ∑ v ∈ b3, d4 v ≤ 3 * (3 - c01 - c11) + c11 := by
        have hd01 : Disjoint (W0 ∩ b3) (W1 ∩ b3) := hdisjW.mono inter_subset_left inter_subset_left
        let R := b3 \ ((W0 ∩ b3) ∪ (W1 ∩ b3))
        have hsub : (W0 ∩ b3) ∪ (W1 ∩ b3) ⊆ b3 := union_subset inter_subset_right inter_subset_right
        have hdisjR : Disjoint ((W0 ∩ b3) ∪ (W1 ∩ b3)) R := disjoint_sdiff_self_right
        have hunR : ((W0 ∩ b3) ∪ (W1 ∩ b3)) ∪ R = b3 := union_sdiff_of_subset hsub
        have hRc : R.card = 3 - c01 - c11 := by
          have := card_union_of_disjoint hdisjR
          rw [hunR, hb3_card, card_union_of_disjoint hd01] at this; dsimp only [c01, c11]; omega
        rw [← hunR, sum_union hdisjR, sum_union hd01]
        have h0 : ∑ v ∈ W0 ∩ b3, d4 v = 0 := sum_eq_zero fun v hv => (mem_filter.mp (mem_inter.mp hv).1).2
        have h1 : ∑ v ∈ W1 ∩ b3, d4 v = c11 := by
          calc _ = ∑ _v ∈ W1 ∩ b3, 1 := sum_congr rfl fun v hv => (mem_filter.mp (mem_inter.mp hv).1).2
            _ = c11 := by rw [sum_const, smul_eq_mul, mul_one]
        have hR : ∑ v ∈ R, d4 v ≤ ∑ _v ∈ R, 3 := sum_le_sum fun v hv => hle3 v (mem_sdiff.mp hv).1
        rw [sum_const, smul_eq_mul, hRc] at hR; omega
      omega
    by_cases hdisj44 : ∃ bA ∈ L4, ∃ bB ∈ L4, bA ≠ bB ∧ Disjoint bA bB
    · -- Case 2: `bA ∥ bB`, `k = 5, d = 3, l = 1` (`b3` last, `|A_last| ≤ 5`), plus `f = 1` on `W0` iff `W0.Nonempty`!
      obtain ⟨bA, hbA, bB, hbB, hneAB, hdAB⟩ := hdisj44
      have hbA_card : bA.card = 4 := (mem_filter.mp hbA).2
      have hbB_card : bB.card = 4 := (mem_filter.mp hbB).2
      have hc2_le18 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 18 := by
        have hoff : L4.offDiag.card = 20 := by rw [Finset.offDiag_card, show L4.card = 5 from hn4]
        let bad2 : Finset (Block13 × Block13) := {(bA, bB), (bB, bA)}
        have hsub : bad2 ⊆ L4.offDiag := by
          intro p hp; simp only [bad2, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact mem_offDiag.mpr ⟨hbA, hbB, hneAB⟩
          · exact mem_offDiag.mpr ⟨hbB, hbA, hneAB.symm⟩
        have hbc : bad2.card = 2 := card_pair (fun h => hneAB (Prod.mk.inj h).1)
        have hdisj_b : Disjoint (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) bad2 := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨x, hx⟩ := (mem_filter.mp hp1).2
          simp only [bad2, mem_insert, mem_singleton] at hp2
          rcases hp2 with rfl | rfl
          · exact Finset.disjoint_left.mp hdAB (mem_inter.mp hx).1 (mem_inter.mp hx).2
          · exact Finset.disjoint_left.mp hdAB.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
        have hle := card_le_card (union_subset (filter_subset (fun p : Block13 × Block13 => (p.1 ∩ p.2).Nonempty) L4.offDiag) hsub)
        rw [card_union_of_disjoint hdisj_b, hoff, hbc] at hle; dsimp only [L4] at hle; omega
      have hmag_8 : 3 * W0.card + W1.card ≤ 8 := by omega
      let L4rem := (L4.erase bA).erase bB
      have hcard3 : L4rem.card = 3 := by
        dsimp only [L4rem]
        rw [card_erase_of_mem (mem_erase.mpr ⟨hneAB.symm, hbB⟩), card_erase_of_mem hbA, show L4.card = 5 from hn4]
      let eR : ↑L4rem ≃ Fin 3 := L4rem.equivFinOfCardEq hcard3
      let c3 : ↑L3 → Fin 5 := fun A =>
        if h : A.1 ∈ L4rem then ⟨(eR ⟨A.1, h⟩).1, by have := (eR ⟨A.1, h⟩).2; omega⟩
        else if A.1 = bA ∨ A.1 = bB then ⟨3, by omega⟩
        else ⟨4, by omega⟩
      have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
        intro A B hne hint heq
        by_cases hA : A.1 ∈ L4rem <;> by_cases hB : B.1 ∈ L4rem
        · simp only [c3, dif_pos hA, dif_pos hB] at heq
          exact hne (Subtype.ext (congrArg (fun z : ↑L4rem => z.1) (eR.injective (Fin.ext (congrArg (fun z : Fin 5 => z.1) heq)))))
        · simp only [c3, dif_pos hA, dif_neg hB] at heq; have := (eR ⟨A.1, hA⟩).2
          split_ifs at heq <;> (have := congrArg (fun z : Fin 5 => z.1) heq; try dsimp only at this; omega)
        · simp only [c3, dif_neg hA, dif_pos hB] at heq; have := (eR ⟨B.1, hB⟩).2
          split_ifs at heq <;> (have := congrArg (fun z : Fin 5 => z.1) heq; try dsimp only at this; omega)
        · simp only [c3, dif_neg hA, dif_neg hB] at heq
          by_cases hA1 : A.1 = bA ∨ A.1 = bB <;> by_cases hB1 : B.1 = bA ∨ B.1 = bB
          · rcases hA1 with hA' | hA' <;> rcases hB1 with hB' | hB'
            · exact hne (Subtype.ext (hA'.trans hB'.symm))
            · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdAB (mem_inter.mp hx).1 (mem_inter.mp hx).2
            · rw [hA', hB'] at hint; obtain ⟨x, hx⟩ := hint; exact Finset.disjoint_left.mp hdAB.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
            · exact hne (Subtype.ext (hA'.trans hB'.symm))
          · simp only [if_pos hA1, if_neg hB1] at heq; have := congrArg (fun z : Fin 5 => z.1) heq; try dsimp only at this; omega
          · simp only [if_neg hA1, if_pos hB1] at heq; have := congrArg (fun z : Fin 5 => z.1) heq; try dsimp only at this; omega
          · have hA3 : A.1 = b3 := by
              have hAm : A.1 ∈ L4 ∪ L3_only := hL3_sp ▸ A.2
              rcases mem_union.mp hAm with h4 | h3
              · exfalso; exact hA (mem_erase.mpr ⟨fun h => hA1 (Or.inr h), mem_erase.mpr ⟨fun h => hA1 (Or.inl h), h4⟩⟩)
              · rw [hb3_eq] at h3; exact mem_singleton.mp h3
            have hB3 : B.1 = b3 := by
              have hBm : B.1 ∈ L4 ∪ L3_only := hL3_sp ▸ B.2
              rcases mem_union.mp hBm with h4 | h3
              · exfalso; exact hB (mem_erase.mpr ⟨fun h => hB1 (Or.inr h), mem_erase.mpr ⟨fun h => hB1 (Or.inl h), h4⟩⟩)
              · rw [hb3_eq] at h3; exact mem_singleton.mp h3
            exact hne (Subtype.ext (hA3.trans hB3.symm))
      have h1blk : ∀ j : Fin 3, ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eR.symm j).1 := fun j b hb => by
        by_cases hm : b.1 ∈ L4rem
        · simp only [c3, dif_pos hm] at hb
          have h1 : eR ⟨b.1, hm⟩ = j := Fin.ext (congrArg (fun z : Fin 5 => z.1) hb)
          exact congrArg Subtype.val (show (⟨b.1, hm⟩ : ↑L4rem) = eR.symm j by rw [← h1, Equiv.symm_apply_apply])
        · simp only [c3, dif_neg hm] at hb; have := j.2
          split_ifs at hb <;> (have := congrArg (fun z : Fin 5 => z.1) hb; try dsimp only at this; omega)
      have h2blk3 : ∀ b : ↑L3, c3 b = ⟨3, by omega⟩ → b.1 = bA ∨ b.1 = bB := fun b hb => by
        by_cases hm : b.1 ∈ L4rem
        · simp only [c3, dif_pos hm] at hb; have := (eR ⟨b.1, hm⟩).2; have := congrArg (fun z : Fin 5 => z.1) hb; try dsimp only at this; omega
        · simp only [c3, dif_neg hm] at hb
          by_cases hAB : b.1 = bA ∨ b.1 = bB; exact hAB
          simp only [if_neg hAB] at hb; have := congrArg (fun z : Fin 5 => z.1) hb; try dsimp only at this; omega
      have h1blk4 : ∀ b : ↑L3, c3 b = ⟨4, by omega⟩ → b.1 = b3 := fun b hb => by
        by_cases hm : b.1 ∈ L4rem
        · simp only [c3, dif_pos hm] at hb; have := (eR ⟨b.1, hm⟩).2; have := congrArg (fun z : Fin 5 => z.1) hb; try dsimp only at this; omega
        · simp only [c3, dif_neg hm] at hb
          by_cases hAB : b.1 = bA ∨ b.1 = bB
          · simp only [if_pos hAB] at hb; have := congrArg (fun z : Fin 5 => z.1) hb; try dsimp only at this; omega
          · have hbm : b.1 ∈ L4 ∪ L3_only := hL3_sp ▸ b.2
            rcases mem_union.mp hbm with h4 | h3
            · exfalso; exact hm (mem_erase.mpr ⟨fun h => hAB (Or.inr h), mem_erase.mpr ⟨fun h => hAB (Or.inl h), h4⟩⟩)
            · rw [hb3_eq] at h3; exact mem_singleton.mp h3
      by_cases hPe : P.card = 0
      · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe)
          (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
      · let Aset := if W0.Nonempty then W0 else W1 \ b3
        let Bset := P \ Aset
        have hAB_sub : Aset ⊆ P := by
          dsimp only [Aset]; split_ifs
          · rw [hP_eq]; exact subset_union_left
          · rw [hP_eq]; exact sdiff_subset.trans subset_union_right
        have hAB_disj : Disjoint Aset Bset := disjoint_sdiff_self_right
        have hAB_un : Aset ∪ Bset = P := union_sdiff_of_subset hAB_sub
        obtain ⟨xs, hxs_inj, hxs_ran, hxs_A, hxs_B⟩ := enum_partition_2 Aset Bset hAB_disj
        have hm_pos : 0 < Aset.card + Bset.card := by rw [← card_union_of_disjoint hAB_disj, hAB_un]; omega
        have hcard_m : Aset.card + Bset.card = W0.card + W1.card := by
          rw [← card_union_of_disjoint hAB_disj, hAB_un, hP_eq, card_union_of_disjoint hdisjW]
        have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hAB_un]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
        obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq (s := W1 \ b3) (n := min (5 - c00) c10) (Nat.min_le_right _ _)
        let S_last := (W0 \ b3) ∪ S1
        have hS_disj : Disjoint (W0 \ b3) S1 := (hdisjW.mono sdiff_subset sdiff_subset).mono_right hS1_sub
        have hS_sub_P : S_last ⊆ P := by
          rw [hP_eq]; exact union_subset (sdiff_subset.trans subset_union_left) ((hS1_sub.trans sdiff_subset).trans subset_union_right)
        have hS_nb3 : ∀ v ∈ S_last, v ∉ b3 := fun v hv => by
          rcases mem_union.mp hv with h0 | h1; exact (mem_sdiff.mp h0).2; exact (mem_sdiff.mp (hS1_sub h1)).2
        have hS_card : S_last.card = min 5 (c00 + c10) := by
          rw [card_union_of_disjoint hS_disj, hS1_card]; change c00 + min (5 - c00) c10 = _; omega
        let A_last_set : Finset (Fin (Aset.card + Bset.card)) := Finset.univ.filter fun i => xs i ∈ S_last
        have hAlast_card : A_last_set.card = S_last.card :=
          Finset.card_bij (fun i _ => xs i) (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ _ h => hxs_inj h)
            (fun v hv => by obtain ⟨i, hi⟩ := (hxs_ran v).mp (hAB_un.symm ▸ hS_sub_P hv); exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ hv⟩, hi⟩)
        let A_last : Fin 1 → Finset (Fin (Aset.card + Bset.card)) := fun _ => A_last_set
        let need_tot : Fin (Aset.card + Bset.card) → ℕ := fun i =>
          let v := xs i
          (if d4 v = 0 then (if v ∈ b3 then 3 else 5) else (if v ∈ b3 then 0 else 2)) -
            (if i.1 = 0 ∧ (d4 v = 0 ∨ v ∉ b3) then 1 else 0)
        have hsum_tot : ∑ i : Fin (Aset.card + Bset.card), need_tot i =
            5 * c00 + 3 * c01 + 2 * c10 - (if 0 < W0.card + c10 then 1 else 0) := by
          let fbase : Fin 13 → ℕ := fun v => if d4 v = 0 then (if v ∈ b3 then 3 else 5) else (if v ∈ b3 then 0 else 2)
          have hsum_base : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = 5 * c00 + 3 * c01 + 2 * c10 := by
            have hbij : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = ∑ v ∈ P, fbase v :=
              Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i) (fun _ _ _ _ h => hxs_inj h)
                (fun v hv => by rw [← hAB_un] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩) (fun _ _ => rfl)
            rw [hbij, hP_eq, sum_union hdisjW]
            have hW0s : ∑ v ∈ W0, fbase v = 5 * c00 + 3 * c01 := by
              rw [← sdiff_union_inter W0 b3, sum_union (disjoint_sdiff_inter W0 b3)]
              have h1 : ∑ v ∈ W0 \ b3, fbase v = 5 * c00 := by
                calc _ = ∑ _v ∈ W0 \ b3, 5 := sum_congr rfl fun v hv => by simp [fbase, (mem_filter.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2]
                  _ = 5 * c00 := by rw [sum_const, smul_eq_mul]; ring
              have h2 : ∑ v ∈ W0 ∩ b3, fbase v = 3 * c01 := by
                calc _ = ∑ _v ∈ W0 ∩ b3, 3 := sum_congr rfl fun v hv => by simp [fbase, (mem_filter.mp (mem_inter.mp hv).1).2, (mem_inter.mp hv).2]
                  _ = 3 * c01 := by rw [sum_const, smul_eq_mul]; ring
              omega
            have hW1s : ∑ v ∈ W1, fbase v = 2 * c10 := by
              rw [← sdiff_union_inter W1 b3, sum_union (disjoint_sdiff_inter W1 b3)]
              have h1 : ∑ v ∈ W1 \ b3, fbase v = 2 * c10 := by
                calc _ = ∑ _v ∈ W1 \ b3, 2 := sum_congr rfl fun v hv => by
                      have hd1 : d4 v = 1 := (mem_filter.mp (mem_sdiff.mp hv).1).2
                      simp [fbase, show d4 v ≠ 0 by omega, (mem_sdiff.mp hv).2]
                  _ = 2 * c10 := by rw [sum_const, smul_eq_mul]; ring
              have h2 : ∑ v ∈ W1 ∩ b3, fbase v = 0 := sum_eq_zero fun v hv => by
                have hd1 : d4 v = 1 := (mem_filter.mp (mem_inter.mp hv).1).2
                simp [fbase, show d4 v ≠ 0 by omega, (mem_inter.mp hv).2]
              omega
            omega
          let i0 : Fin (Aset.card + Bset.card) := ⟨0, hm_pos⟩
          have hsp1 := add_sum_erase Finset.univ need_tot (mem_univ i0)
          have hsp2 := add_sum_erase Finset.univ (fun i => fbase (xs i)) (mem_univ i0)
          have hrest : ∑ i ∈ Finset.univ.erase i0, need_tot i = ∑ i ∈ Finset.univ.erase i0, fbase (xs i) :=
            sum_congr rfl fun i hi => by
              have hne : i.1 ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
              simp [need_tot, fbase, hne]
          by_cases hpos : 0 < W0.card + c10
          · have hApos : 0 < Aset.card := by
              dsimp only [Aset]; split_ifs with h0
              · exact Finset.card_pos.mpr h0
              · have hW00 : W0.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h0)
                change 0 < c10; omega
            have h0A : xs i0 ∈ Aset := (hxs_A i0).mpr hApos
            have hcond : d4 (xs i0) = 0 ∨ xs i0 ∉ b3 := by
              dsimp only [Aset] at h0A; split_ifs at h0A
              · exact Or.inl (mem_filter.mp h0A).2
              · exact Or.inr (mem_sdiff.mp h0A).2
            have h0eq : need_tot i0 = fbase (xs i0) - 1 := by simp [need_tot, fbase, i0, hcond]
            have hfb_pos : 1 ≤ fbase (xs i0) := by dsimp only [fbase]; rcases hcond with h0 | hnb <;> split_ifs <;> omega
            rw [if_pos hpos]; omega
          · have hW00 : W0.card = 0 := by omega
            have hc10_0 : c10 = 0 := by omega
            have hcond : ¬ (d4 (xs i0) = 0 ∨ xs i0 ∉ b3) := by
              rintro (h0 | hnb)
              · have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
              · have hp : d4 (xs i0) ≤ 1 := (mem_filter.mp (hxs_P i0)).2
                have hd1 : d4 (xs i0) = 1 := by
                  by_contra hne1; have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i0, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩; omega
                have : 0 < c10 := Finset.card_pos.mpr ⟨xs i0, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd1⟩, hnb⟩⟩
                omega
            have h0eq : need_tot i0 = fbase (xs i0) := by simp [need_tot, fbase, i0, hcond]
            rw [if_neg hpos]; omega
        let forbid_mid : Fin (Aset.card + Bset.card) → Finset (Fin 3) := fun i =>
          Finset.univ.filter fun j : Fin 3 => xs i ∈ (eR.symm j).1
        let io_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
          if d4 (xs i) = 0 then (if xs i ∈ b3 then 6 else 8) else if xs i ∈ b3 then 0 else 5
        have hforb_le : ∀ i, (forbid_mid i).card ≤ d4 (xs i) := fun i => by
          refine Finset.card_le_card_of_injOn (fun j : Fin 3 => (eR.symm j).1) (fun j hj => ?_)
            (fun a _ b _ h => eR.symm.injective (Subtype.ext h))
          have hm := (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2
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
        let Fmax2 : ℕ := if 3 * W0.card + W1.card = 8 then 2 else 4
        have hFmax : ∀ j : Fin 3, (Finset.univ.filter fun i : Fin (Aset.card + Bset.card) => j ∈ forbid_mid i).card ≤ Fmax2 := fun j => by
          dsimp only [Fmax2]; split_ifs with h8
          · have hc18 : 18 ≤ ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by omega
            have hw2 := w1_per_4block_le_2_of_n4_5_high L hsize hlin hcov hb4 hn4 hc18 (fun hlt => by omega)
            have hsub : (Finset.univ.filter fun i : Fin (Aset.card + Bset.card) => j ∈ forbid_mid i).image xs ⊆
                (eR.symm j).1.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1 := by
              intro v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
              have hmem : xs i ∈ (eR.symm j).1 := (mem_filter.mp (mem_filter.mp hi).2).2
              have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
              have hm4 := (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2
              have hge1 : 1 ≤ d4 (xs i) := Finset.card_pos.mpr ⟨(eR.symm j).1, mem_filter.mpr ⟨(mem_filter.mp hm4).1, (mem_filter.mp hm4).2, hmem⟩⟩
              exact mem_filter.mpr ⟨hmem, by change d4 (xs i) = 1; omega⟩
            rw [← card_image_of_injective _ hxs_inj]
            exact (card_le_card hsub).trans (hw2 (eR.symm j).1 (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2)
          · have hsub : (Finset.univ.filter fun i : Fin (Aset.card + Bset.card) => j ∈ forbid_mid i).image xs ⊆ (eR.symm j).1 := by
              intro v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv; exact (mem_filter.mp (mem_filter.mp hi).2).2
            rw [← card_image_of_injective _ hxs_inj]
            exact (card_le_card hsub).trans (le_of_eq (mem_filter.mp (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2).2)
        have hio2 : ∀ j : Fin 3, ∀ i, j ∉ forbid_mid i →
            io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
              ∀ b, c3 b = ⟨j.1, by have := j.2; omega⟩ → Disjoint e b.1).card := by
          intro j i hnf
          have hnot : xs i ∉ (eR.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
          have hjb4 : (eR.symm j).1.card = 4 := (mem_filter.mp (mem_erase.mp (mem_erase.mp (eR.symm j).2).2).2).2
          have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
          change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
          have h3i := hd3_eq (xs i); have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
          dsimp only [io_mid]
          by_cases hd0 : d4 (xs i) = 0
          · simp only [if_pos hd0]
            have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j) hnot
            refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega
          · simp only [if_neg hd0]
            by_cases hmb : xs i ∈ b3
            · simp only [if_pos hmb]; exact Nat.zero_le _
            · simp only [if_neg hmb]
              have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eR.symm j).1 (h1blk j) hnot
              refine le_trans ?_ hav; split_ifs at h3i <;> omega
        by_cases hW0_pos : 0 < W0.card
        · -- Case 2a (`W0 > 0`): `f = 1` (`bA ∪ bB` FIRST on `W0`), `d = 3`, `l = 1` (`b3` LAST on `S_last`)!
          let ord0 : Fin 5 ≃ Fin 5 :=
            { toFun := fun t => if t.1 = 0 then ⟨3, by omega⟩ else if t.1 ≤ 3 then ⟨t.1 - 1, by omega⟩ else ⟨4, by omega⟩
              invFun := fun t => if h3 : t.1 < 3 then ⟨t.1 + 1, by omega⟩ else if t.1 = 3 then ⟨0, by omega⟩ else ⟨4, by omega⟩
              left_inv := fun t => by fin_cases t <;> simp
              right_inv := fun t => by fin_cases t <;> simp }
          have hord_0 : ord0 ⟨0, by omega⟩ = ⟨3, by omega⟩ := by simp [ord0]
          have hord_mid : ∀ j : Fin 3, ord0 ⟨1 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := fun j => by fin_cases j <;> simp [ord0]
          have hord_4 : ord0 ⟨4, by omega⟩ = ⟨4, by omega⟩ := by simp [ord0]
          let A_first_set : Finset (Fin (Aset.card + Bset.card)) := Finset.univ.filter fun i => xs i ∈ W0
          have hAfirst_card : A_first_set.card = W0.card :=
            Finset.card_bij (fun i _ => xs i) (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ _ h => hxs_inj h)
              (fun v hv => by
                have hvP : v ∈ P := by rw [hP_eq]; exact mem_union_left _ hv
                obtain ⟨i, hi⟩ := (hxs_ran v).mp (hAB_un.symm ▸ hvP)
                exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ hv⟩, hi⟩)
          let A_first : Fin 1 → Finset (Fin (Aset.card + Bset.card)) := fun _ => A_first_set
          let need_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
            need_tot i - (if xs i ∈ W0 then 1 else 0) - (if xs i ∈ S_last then 1 else 0)
          have hnm_add : ∀ i, (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card + need_mid i +
              (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u).card = need_tot i := fun i => by
            have hf_eq : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card = if xs i ∈ W0 then 1 else 0 := by
              by_cases h0 : xs i ∈ W0
              · rw [if_pos h0]; have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = Finset.univ := by ext u; simp [A_first, A_first_set, h0]
                rw [this]; simp
              · rw [if_neg h0]; have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = ∅ := by ext u; simp [A_first, A_first_set, h0]
                rw [this]; simp
            have hl_eq : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u).card = if xs i ∈ S_last then 1 else 0 := by
              by_cases hS : xs i ∈ S_last
              · rw [if_pos hS]; have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u) = Finset.univ := by ext u; simp [A_last, A_last_set, hS]
                rw [this]; simp
              · rw [if_neg hS]; have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u) = ∅ := by ext u; simp [A_last, A_last_set, hS]
                rw [this]; simp
            rw [hf_eq, hl_eq]; dsimp only [need_mid]
            by_cases h0 : xs i ∈ W0
            · have hd0 : d4 (xs i) = 0 := (mem_filter.mp h0).2
              by_cases hS : xs i ∈ S_last
              · have hnb := hS_nb3 (xs i) hS
                dsimp only [need_tot]; simp only [if_pos h0, if_pos hS, if_pos hd0, if_neg hnb]; split_ifs <;> omega
              · dsimp only [need_tot]; simp only [if_pos h0, if_neg hS, if_pos hd0]; split_ifs <;> omega
            · by_cases hS : xs i ∈ S_last
              · have hnb := hS_nb3 (xs i) hS
                have hne0 : d4 (xs i) ≠ 0 := fun h => h0 (mem_filter.mpr ⟨mem_univ _, h⟩)
                dsimp only [need_tot]; simp only [if_neg h0, if_pos hS, if_neg hne0, if_neg hnb]; split_ifs <;> omega
              · simp only [if_neg h0, if_neg hS]; omega
          have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 3 := fun i => by
            have hf := hforb_le i; have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            by_cases hd0 : d4 (xs i) = 0
            · have h0 : xs i ∈ W0 := mem_filter.mpr ⟨mem_univ _, hd0⟩
              by_cases hmb : xs i ∈ b3
              · dsimp only [need_mid, need_tot]; simp only [if_pos hd0, if_pos h0, if_pos hmb]; split_ifs <;> omega
              · have hS : xs i ∈ S_last := mem_union_left S1 (mem_sdiff.mpr ⟨h0, hmb⟩)
                dsimp only [need_mid, need_tot]; simp only [if_pos hd0, if_pos h0, if_neg hmb, if_pos hS]; split_ifs <;> omega
            · dsimp only [need_mid, need_tot]; simp only [if_neg hd0]; split_ifs <;> omega
          have hsum_mid : ∑ i : Fin (Aset.card + Bset.card), need_mid i =
              5 * c00 + 3 * c01 + 2 * c10 - 1 - W0.card - S_last.card := by
            have hadd : ∑ i : Fin (Aset.card + Bset.card), need_tot i =
                W0.card + (∑ i : Fin (Aset.card + Bset.card), need_mid i) + S_last.card := by
              have h1 : ∑ i : Fin (Aset.card + Bset.card), (if xs i ∈ W0 then 1 else 0) = W0.card := by
                rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; exact hAfirst_card
              have h2 : ∑ i : Fin (Aset.card + Bset.card), (if xs i ∈ S_last then 1 else 0) = S_last.card := by
                rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; exact hAlast_card
              rw [← h1, ← h2, ← sum_add_distrib, ← sum_add_distrib]
              exact sum_congr rfl fun i _ => by
                have := hnm_add i
                have hf_eq : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card = if xs i ∈ W0 then 1 else 0 := by
                  by_cases h0 : xs i ∈ W0
                  · rw [if_pos h0]; have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = Finset.univ := by ext u; simp [A_first, A_first_set, h0]
                    rw [this]; simp
                  · rw [if_neg h0]; have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = ∅ := by ext u; simp [A_first, A_first_set, h0]
                    rw [this]; simp
                have hl_eq : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u).card = if xs i ∈ S_last then 1 else 0 := by
                  by_cases hS : xs i ∈ S_last
                  · rw [if_pos hS]; have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u) = Finset.univ := by ext u; simp [A_last, A_last_set, hS]
                    rw [this]; simp
                  · rw [if_neg hS]; have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u) = ∅ := by ext u; simp [A_last, A_last_set, hS]
                    rw [this]; simp
                rw [hf_eq, hl_eq] at this; exact this.symm
            rw [if_pos (by omega : 0 < W0.card + c10)] at hsum_tot; omega
          obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
            precover_from_parts_Fmax L (f := 1) (d := 3) (l := 1) (by omega) (by omega)
              c3 ord0 xs hxs_inj A_first A_last
              need_mid forbid_mid Fmax2 hFmax hfeas
              (fun t i hi b hb => by
                have ht0 : t = 0 := Subsingleton.elim t 0; rw [ht0] at hb
                change c3 b = ord0 ⟨0, by omega⟩ at hb; rw [hord_0] at hb
                have hd0 : d4 (xs i) = 0 := (mem_filter.mp (mem_filter.mp hi).2).2
                rcases h2blk3 b hb with hb_eq | hb_eq
                · rw [hb_eq]; intro hm; have : 0 < d4 (xs i) := Finset.card_pos.mpr ⟨bA, mem_filter.mpr ⟨(mem_filter.mp hbA).1, hbA_card, hm⟩⟩; omega
                · rw [hb_eq]; intro hm; have : 0 < d4 (xs i) := Finset.card_pos.mpr ⟨bB, mem_filter.mpr ⟨(mem_filter.mp hbB).1, hbB_card, hm⟩⟩; omega)
              (fun j i hnf b hb => by
                change c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ at hb; rw [hord_mid j] at hb
                rw [h1blk j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
              (fun t i hi b hb => by
                have ht0 : t = 0 := Subsingleton.elim t 0; rw [ht0] at hb
                change c3 b = ord0 ⟨4, by omega⟩ at hb; rw [hord_4] at hb
                rw [h1blk4 b hb]; exact hS_nb3 (xs i) (mem_filter.mp hi).2)
              (fun t i hi => by
                have ht0 : t = 0 := Subsingleton.elim t 0; rw [ht0]
                change (A_first 0).card + 0 ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
                  ∀ b, c3 b = ord0 ⟨0, by omega⟩ → Disjoint e b.1).card
                rw [hord_0]
                have hd0 : d4 (xs i) = 0 := (mem_filter.mp (mem_filter.mp hi).2).2
                have hnbA : xs i ∉ bA := fun hm => by
                  have : 0 < d4 (xs i) := Finset.card_pos.mpr ⟨bA, mem_filter.mpr ⟨(mem_filter.mp hbA).1, hbA_card, hm⟩⟩; omega
                have hnbB : xs i ∉ bB := fun hm => by
                  have : 0 < d4 (xs i) := Finset.card_pos.mpr ⟨bB, mem_filter.mpr ⟨(mem_filter.mp hbB).1, hbB_card, hm⟩⟩; omega
                have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
                change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
                have h3i := hd3_eq (xs i)
                have hav := avail_L2_ge_2blk L hlin c3 (xs i) ⟨3, by omega⟩ bA bB h2blk3 hnbA hnbB
                dsimp only [A_first]; rw [hAfirst_card]; refine le_trans ?_ hav; split_ifs at h3i <;> omega)
              (fun t i hi => by
                have ht0 : t = 0 := Subsingleton.elim t 0; rw [ht0]
                change (A_last 0).card + _ ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
                  ∀ b, c3 b = ord0 ⟨4, by omega⟩ → Disjoint e b.1).card
                rw [hord_4]
                have hS : xs i ∈ S_last := (mem_filter.mp hi).2
                have hnb := hS_nb3 (xs i) hS
                have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
                change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
                have h3i : d3 (xs i) = 0 := by rw [hd3_eq, if_neg hnb]
                have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
                have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨4, by omega⟩ b3 h1blk4 hnb
                rw [hnm_add i]; dsimp only [A_last]; rw [hAlast_card]
                dsimp only [need_tot]; refine le_trans ?_ hav; split_ifs <;> omega)
              io_mid
              (fun j i hnf => by
                change io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
                  ∀ b, c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card
                rw [hord_mid j]; exact hio2 j i hnf)
              (fun _ => Finset.univ) (fun _ u _ => mem_univ u)
              (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM _hDsF hs0 i hnd_pos => by
                rw [hnm_add i]; rw [hsum_mid, hS_card] at hdM
                have hD_le : D ≤ W1.card := hDF.trans hforb_sum
                have hM_le : M ≤ W0.card + W1.card := by omega
                have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
                have hw0p : 0 < W0.card := hW0_pos
                simp only [card_univ, Fintype.card_fin]
                by_cases hd0 : d4 (xs i) = 0
                · by_cases hmb : xs i ∈ b3
                  · have h01p : 1 ≤ c01 := Finset.card_pos.mpr ⟨xs i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd0⟩, hmb⟩⟩
                    dsimp only [need_tot, io_mid]; simp only [if_pos hd0, if_pos hmb]
                    exact hbal_51_c2a_arith M q r s D W0.card W1.card c00 c01 c10 c11 _ hcW0 hcW1 hmag_8 hc_b3_tight.1 hc_b3_tight.2.1 hw0p hM_le hq1 hqrs hdM h2s hD_le hDsM hs0 true true (fun h => by cases h) h01p (by simp only [↓reduceIte]; split_ifs <;> omega)
                  · have h00p : 1 ≤ c00 := Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd0⟩, hmb⟩⟩
                    dsimp only [need_tot, io_mid]; simp only [if_pos hd0, if_neg hmb]
                    exact hbal_51_c2a_arith M q r s D W0.card W1.card c00 c01 c10 c11 _ hcW0 hcW1 hmag_8 hc_b3_tight.1 hc_b3_tight.2.1 hw0p hM_le hq1 hqrs hdM h2s hD_le hDsM hs0 true false (fun h => by cases h) h00p (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega)
                · have hd1 : d4 (xs i) = 1 := by omega
                  have hnb : xs i ∉ b3 := fun hmb => by dsimp only [need_mid, need_tot] at hnd_pos; simp [hd0, hmb] at hnd_pos
                  have h10p : 1 ≤ c10 := Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd1⟩, hnb⟩⟩
                  dsimp only [need_tot, io_mid]; simp only [if_neg hd0, if_neg hnb]
                  exact hbal_51_c2a_arith M q r s D W0.card W1.card c00 c01 c10 c11 _ hcW0 hcW1 hmag_8 hc_b3_tight.1 hc_b3_tight.2.1 hw0p hM_le hq1 hqrs hdM h2s hD_le hDsM hs0 false false (fun _ => rfl) h10p (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega))
          refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
            (fun v hv => (hxs_ran v).mp (by rw [hAB_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
            N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
            (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
          · have hc := hN0_cov ⟨0, hm_pos⟩
            rw [hnm_add ⟨0, hm_pos⟩] at hc
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
            change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 at h12
            have h3i := hd3_eq (xs ⟨0, hm_pos⟩); have hp : d4 (xs ⟨0, hm_pos⟩) ≤ 1 := (mem_filter.mp (hxs_P ⟨0, hm_pos⟩)).2
            dsimp only [need_tot] at hc; split_ifs at hc h3i <;> omega
          · intro i hi
            have hc := hN0_cov i
            rw [hnm_add i] at hc
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
            change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
            have h3i := hd3_eq (xs i); have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
            dsimp only [need_tot] at hc; simp only [hi0, false_and, ↓reduceIte, Nat.sub_zero] at hc; split_ifs at hc h3i <;> omega
        · -- Case 2b (`W0 = 0`): `f = 0, d = 3, l = 1` (`b3` LAST on `S_last`, `|S_last| = min 5 c10`)!
          have hW0_0 : W0.card = 0 := by omega
          have hc00_0 : c00 = 0 := by omega
          have hc01_0 : c01 = 0 := by omega
          let ord0 : Fin 5 ≃ Fin 5 :=
            { toFun := fun t => if t.1 < 3 then t else if t.1 = 3 then ⟨4, by omega⟩ else ⟨3, by omega⟩
              invFun := fun t => if t.1 < 3 then t else if t.1 = 3 then ⟨4, by omega⟩ else ⟨3, by omega⟩
              left_inv := fun t => by fin_cases t <;> simp
              right_inv := fun t => by fin_cases t <;> simp }
          have hord_mid : ∀ j : Fin 3, ord0 ⟨0 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := fun j => by fin_cases j <;> simp [ord0]
          have hord_last : ∀ t : Fin 1, ord0 ⟨0 + 3 + t.1, by have := t.2; omega⟩ = ⟨4, by omega⟩ := fun t => by fin_cases t; simp [ord0]
          let need_mid : Fin (Aset.card + Bset.card) → ℕ := fun i => need_tot i - (if xs i ∈ S_last then 1 else 0)
          have hnm_add : ∀ i, need_mid i + (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u).card = need_tot i := fun i => by
            by_cases hS : xs i ∈ S_last
            · have h1 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u).card = 1 := by
                have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u) = Finset.univ := by ext u; simp [A_last, A_last_set, hS]
                rw [this]; simp
              have hnb := hS_nb3 (xs i) hS
              have hne0 : d4 (xs i) ≠ 0 := fun h0 => by have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
              rw [h1]; dsimp only [need_mid, need_tot]; simp only [if_pos hS, if_neg hne0, if_neg hnb]; split_ifs <;> omega
            · have h0 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u).card = 0 := by
                have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_last u) = ∅ := by ext u; simp [A_last, A_last_set, hS]
                rw [this]; simp
              rw [h0]; dsimp only [need_mid]; rw [if_neg hS]; omega
          have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 3 := fun i => by
            have hf := hforb_le i; have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            have hne0 : d4 (xs i) ≠ 0 := fun h0 => by have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
            dsimp only [need_mid, need_tot]; simp only [if_neg hne0]; split_ifs <;> omega
          have hsum_mid : ∑ i : Fin (Aset.card + Bset.card), need_mid i =
              2 * c10 - (if 0 < c10 then 1 else 0) - S_last.card := by
            have hadd : ∑ i : Fin (Aset.card + Bset.card), need_tot i =
                (∑ i : Fin (Aset.card + Bset.card), need_mid i) + S_last.card := by
              have h1 : ∑ i : Fin (Aset.card + Bset.card), (if xs i ∈ S_last then 1 else 0) = S_last.card := by
                rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; exact hAlast_card
              rw [← h1, ← sum_add_distrib]
              exact sum_congr rfl fun i _ => by
                dsimp only [need_mid]
                by_cases hS : xs i ∈ S_last
                · have hnb := hS_nb3 (xs i) hS
                  have hne0 : d4 (xs i) ≠ 0 := fun h0 => by have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
                  dsimp only [need_tot]; simp only [if_pos hS, if_neg hne0, if_neg hnb]; split_ifs <;> omega
                · rw [if_neg hS]; omega
            rw [hW0_0, zero_add] at hsum_tot; omega
          obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
            precover_from_parts_Fmax L (f := 0) (d := 3) (l := 1) (by omega) (by omega)
              c3 ord0 xs hxs_inj (fun t => Fin.elim0 t) A_last
              need_mid forbid_mid Fmax2 hFmax hfeas
              (fun t => Fin.elim0 t)
              (fun j i hnf b hb => by
                change c3 b = ord0 ⟨0 + j.1, by have := j.2; omega⟩ at hb; rw [hord_mid j] at hb
                rw [h1blk j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
              (fun t i hi b hb => by
                change c3 b = ord0 ⟨0 + 3 + t.1, by have := t.2; omega⟩ at hb; rw [hord_last t] at hb
                rw [h1blk4 b hb]; exact hS_nb3 (xs i) (mem_filter.mp hi).2)
              (fun t => Fin.elim0 t)
              (fun t i hi => by
                change (A_last t).card + _ ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
                  ∀ b, c3 b = ord0 ⟨0 + 3 + t.1, by have := t.2; omega⟩ → Disjoint e b.1).card
                rw [hord_last t]
                have hS : xs i ∈ S_last := (mem_filter.mp hi).2
                have hnb := hS_nb3 (xs i) hS
                have hne0 : d4 (xs i) ≠ 0 := fun h0 => by have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
                have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
                have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
                change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
                have h3i : d3 (xs i) = 0 := by rw [hd3_eq, if_neg hnb]
                have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨4, by omega⟩ b3 h1blk4 hnb
                simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add]
                rw [hnm_add i]; dsimp only [A_last]; rw [hAlast_card]
                dsimp only [need_tot]; simp only [if_neg hne0, if_neg hnb]; refine le_trans ?_ hav; split_ifs <;> omega)
              io_mid
              (fun j i hnf => by
                change io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
                  ∀ b, c3 b = ord0 ⟨0 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card
                rw [hord_mid j]; exact hio2 j i hnf)
              (fun _ => ∅) (fun _ u => Fin.elim0 u)
              (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hDsF hs0 i hnd_pos => by
                simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add]
                rw [hnm_add i]; rw [hsum_mid, hS_card] at hdM
                have hD_le : D ≤ W1.card := hDF.trans hforb_sum
                have hM_le : M ≤ W1.card := by omega
                have hne0 : d4 (xs i) ≠ 0 := fun h0 => by have : 0 < W0.card := Finset.card_pos.mpr ⟨xs i, mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
                have hnb : xs i ∉ b3 := fun hmb => by dsimp only [need_mid, need_tot] at hnd_pos; simp [hne0, hmb] at hnd_pos
                have h10p : 1 ≤ c10 := Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp (hxs_P i)).2; omega⟩, hnb⟩⟩
                have hc00_0 : c00 = 0 := by omega
                rw [hc00_0, zero_add, if_pos (by omega : 0 < c10)] at hdM
                dsimp only [Fmax2] at hDsF; rw [hW0_0, mul_zero, zero_add] at hDsF
                dsimp only [need_tot, io_mid]; simp only [if_neg hne0, if_neg hnb]
                exact hbal_51_c2b_arith M q r s D W1.card c10 c11 _ hcW1 (by omega) (by omega) h10p hM_le hq1 hqrs hdM h2s hD_le hDsM hDsF hs0 (by split_ifs <;> omega))
          refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
            (fun v hv => (hxs_ran v).mp (by rw [hAB_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
            N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
            (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
          · have hc := hN0_cov ⟨0, hm_pos⟩
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add] at hc
            rw [hnm_add ⟨0, hm_pos⟩] at hc
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
            change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 at h12
            have h3i := hd3_eq (xs ⟨0, hm_pos⟩); have hp : d4 (xs ⟨0, hm_pos⟩) ≤ 1 := (mem_filter.mp (hxs_P ⟨0, hm_pos⟩)).2
            dsimp only [need_tot] at hc; split_ifs at hc h3i <;> omega
          · intro i hi
            have hc := hN0_cov i
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add] at hc
            rw [hnm_add i] at hc
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
            change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
            have h3i := hd3_eq (xs i); have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
            dsimp only [need_tot] at hc; simp only [hi0, false_and, ↓reduceIte, Nat.sub_zero] at hc; split_ifs at hc h3i <;> omega
    · -- Case 3: 6-clique (`c2 = 20`), `k = 6, f = 1` (`b3` FIRST with `|A_first| = c00 + min c10 (6 - c00)`), `d = 5, l = 0`, `Fmax = 2`!
      push Not at hdisj44
      have hc2_20 : ((L.filter fun b => b.card = 4).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 20 := by
        have hfilt : (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) = L4.offDiag := by
          ext p; simp only [mem_filter, and_iff_left_iff_imp]; intro hp
          obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp
          obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hdisj44 p.1 h1 p.2 h2 hne)
          exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
        change (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 20
        rw [hfilt, Finset.offDiag_card, show L4.card = 5 from hn4]
      have hw1_le2 := w1_per_4block_le_2_of_n4_5_high L hsize hlin hcov hb4 hn4 (by omega) (fun hlt => by omega)
      have hall4 := all_L4_inter_of_c2_eq L (by rw [hn4]; convert hc2_20)
      let eL4 : ↑L4 ≃ Fin 5 := L4.equivFinOfCardEq hn4
      let c3 : ↑L3 → Fin 6 := fun A =>
        if h : A.1 ∈ L4 then ⟨(eL4 ⟨A.1, h⟩).1, by have := (eL4 ⟨A.1, h⟩).2; omega⟩ else ⟨5, by omega⟩
      have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
        intro A B hne _ heq
        by_cases hA : A.1 ∈ L4 <;> by_cases hB : B.1 ∈ L4
        · simp only [c3, dif_pos hA, dif_pos hB] at heq
          exact hne (Subtype.ext (congrArg (fun z : ↑L4 => z.1) (eL4.injective (Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)))))
        · simp only [c3, dif_pos hA, dif_neg hB] at heq; have := (eL4 ⟨A.1, hA⟩).2; have := congrArg (fun z : Fin 6 => z.1) heq; try dsimp only at this; omega
        · simp only [c3, dif_neg hA, dif_pos hB] at heq; have := (eL4 ⟨B.1, hB⟩).2; have := congrArg (fun z : Fin 6 => z.1) heq; try dsimp only at this; omega
        · have hA3 : A.1 = b3 := by have hAm : A.1 ∈ L4 ∪ L3_only := hL3_sp ▸ A.2; rcases mem_union.mp hAm with h4 | h3; exact absurd h4 hA; rw [hb3_eq] at h3; exact mem_singleton.mp h3
          have hB3 : B.1 = b3 := by have hBm : B.1 ∈ L4 ∪ L3_only := hL3_sp ▸ B.2; rcases mem_union.mp hBm with h4 | h3; exact absurd h4 hB; rw [hb3_eq] at h3; exact mem_singleton.mp h3
          exact hne (Subtype.ext (hA3.trans hB3.symm))
      have h1blk4 : ∀ j : Fin 5, ∀ b : ↑L3, c3 b = ⟨j.1, by have := j.2; omega⟩ → b.1 = (eL4.symm j).1 := fun j b hb => by
        by_cases hm : b.1 ∈ L4
        · simp only [c3, dif_pos hm] at hb
          have h1 : eL4 ⟨b.1, hm⟩ = j := Fin.ext (congrArg (fun z : Fin 6 => z.1) hb)
          exact congrArg Subtype.val (show (⟨b.1, hm⟩ : ↑L4) = eL4.symm j by rw [← h1, Equiv.symm_apply_apply])
        · simp only [c3, dif_neg hm] at hb; have := j.2; have := congrArg (fun z : Fin 6 => z.1) hb; try dsimp only at this; omega
      have h1blk5 : ∀ b : ↑L3, c3 b = ⟨5, by omega⟩ → b.1 = b3 := fun b hb => by
        by_cases hm : b.1 ∈ L4
        · simp only [c3, dif_pos hm] at hb; have := (eL4 ⟨b.1, hm⟩).2; have := congrArg (fun z : Fin 6 => z.1) hb; try dsimp only at this; omega
        · have hbm : b.1 ∈ L4 ∪ L3_only := hL3_sp ▸ b.2; rcases mem_union.mp hbm with h4 | h3; exact absurd h4 hm; rw [hb3_eq] at h3; exact mem_singleton.mp h3
      by_cases hPe : P.card = 0
      · exact close_of_P_empty L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (card_eq_zero.mp hPe)
          (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
      · by_cases h99 : W0.card = 0 ∧ W1.card = 9 ∧ c10 = 9
        · -- Explicit `M = 4` 6-color schedule for the unique `(w0=0, w1=9, c10=9)` 6-clique case!
          obtain ⟨hW0_0, hW1_9, hc10_9⟩ := h99
          have hP_eq_W1 : P = W1 := by rw [hP_eq, card_eq_zero.mp hW0_0, empty_union]
          have hW1_disj_b3 : ∀ v ∈ W1, v ∉ b3 := fun v hv hmb => by
            have h11 : 1 ≤ c11 := Finset.card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hmb⟩⟩
            omega
          have hw2 := w1_per_4block_le_2_of_n4_5_high L hsize hlin hcov hb4 hn4 (by omega) (fun hlt => by omega)
          let cnt4 : Fin 5 → ℕ := fun j => ((eL4.symm j).1 ∩ W1).card
          have hcnt_le2 : ∀ j : Fin 5, cnt4 j ≤ 2 := fun j => by
            have hsub : (eL4.symm j).1 ∩ W1 ⊆ (eL4.symm j).1.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1 := fun v hv =>
              mem_filter.mpr ⟨(mem_inter.mp hv).1, (mem_filter.mp (mem_inter.mp hv).2).2⟩
            exact (card_le_card hsub).trans (hw2 (eL4.symm j).1 (eL4.symm j).2)
          have hdisj4 : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) (fun j => (eL4.symm j).1 ∩ W1) := by
            intro j1 _ j2 _ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]; intro v h1 h2
            have hv1 : d4 v = 1 := (mem_filter.mp (mem_inter.mp h1).2).2
            have hm1 : (eL4.symm j1).1 ∈ L.filter fun a => a.card = 4 ∧ v ∈ a :=
              mem_filter.mpr ⟨(mem_filter.mp (eL4.symm j1).2).1, (mem_filter.mp (eL4.symm j1).2).2, (mem_inter.mp h1).1⟩
            have hm2 : (eL4.symm j2).1 ∈ L.filter fun a => a.card = 4 ∧ v ∈ a :=
              mem_filter.mpr ⟨(mem_filter.mp (eL4.symm j2).2).1, (mem_filter.mp (eL4.symm j2).2).2, (mem_inter.mp h2).1⟩
            have hne_blk : (eL4.symm j1).1 ≠ (eL4.symm j2).1 := fun h => hne (eL4.symm.injective (Subtype.ext h))
            have hge2 : 2 ≤ (L.filter fun a => a.card = 4 ∧ v ∈ a).card := by
              have hsub : ({(eL4.symm j1).1, (eL4.symm j2).1} : Finset Block13) ⊆ L.filter fun a => a.card = 4 ∧ v ∈ a := by
                intro a ha; rcases mem_insert.mp ha with rfl | ha; exact hm1; rw [mem_singleton.mp ha]; exact hm2
              exact (by rw [card_pair hne_blk] : 2 ≤ _).trans (card_le_card hsub)
            change (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1 at hv1; omega
          have hbiU : Finset.univ.biUnion (fun j : Fin 5 => (eL4.symm j).1 ∩ W1) = W1 := by
            ext v; rw [mem_biUnion]; constructor
            · rintro ⟨j, _, hv⟩; exact (mem_inter.mp hv).2
            · intro hv
              have hv1 : d4 v = 1 := (mem_filter.mp hv).2
              obtain ⟨b, hb⟩ := Finset.card_pos.mp (by change 0 < d4 v; omega : 0 < (L.filter fun a => a.card = 4 ∧ v ∈ a).card)
              obtain ⟨hbL, hb4c, hvb⟩ := mem_filter.mp hb
              refine ⟨eL4 ⟨b, mem_filter.mpr ⟨hbL, hb4c⟩⟩, mem_univ _, mem_inter.mpr ⟨?_, hv⟩⟩
              have heq : (eL4.symm (eL4 ⟨b, mem_filter.mpr ⟨hbL, hb4c⟩⟩)).1 = b := congrArg Subtype.val (eL4.symm_apply_apply _)
              rw [heq]; exact hvb
          have hsum9 : ∑ j : Fin 5, cnt4 j = 9 := by
            have := card_biUnion hdisj4; rw [hbiU, hW1_9] at this; exact this.symm
          have hex1 : ∃ j4 : Fin 5, cnt4 j4 = 1 := by
            by_contra hno
            push Not at hno
            have hge2 : ∀ j : Fin 5, cnt4 j = 2 ∨ cnt4 j = 0 := fun j => by have := hcnt_le2 j; have := hno j; omega
            have hmod : (∑ j : Fin 5, cnt4 j) % 2 = 0 := by
              rw [Finset.sum_nat_mod]
              have hz : ∀ j ∈ (Finset.univ : Finset (Fin 5)), cnt4 j % 2 = 0 := fun j _ => by rcases hge2 j with h | h <;> simp [h]
              rw [sum_eq_zero hz]; rfl
            omega
          obtain ⟨j4, hj4⟩ := hex1
          have hother2 : ∀ j : Fin 5, j ≠ j4 → cnt4 j = 2 := fun j hne => by
            have hsum_er : ∑ k ∈ Finset.univ.erase j4, cnt4 k = 8 := by
              have := Finset.add_sum_erase Finset.univ cnt4 (mem_univ j4); omega
            by_contra hne2
            have hlt : cnt4 j ≤ 1 := by have := hcnt_le2 j; omega
            have hle7 : ∑ k ∈ Finset.univ.erase j4, cnt4 k ≤ 7 := by
              have hsp := Finset.add_sum_erase (Finset.univ.erase j4) cnt4 (mem_erase.mpr ⟨hne, mem_univ j⟩)
              have hrem : ∑ k ∈ (Finset.univ.erase j4).erase j, cnt4 k ≤ ∑ _k ∈ (Finset.univ.erase j4).erase j, 2 :=
                sum_le_sum fun k _ => hcnt_le2 k
              rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ j⟩), card_erase_of_mem (mem_univ j4), card_univ, Fintype.card_fin] at hrem
              omega
            omega
          let perm5 : Fin 5 ≃ Fin 5 := Equiv.swap ⟨4, by omega⟩ j4
          have hperm_4 : perm5 ⟨4, by omega⟩ = j4 := Equiv.swap_apply_left _ _
          have hperm_lt4 : ∀ u : Fin 4, perm5 ⟨u.1, by have := u.2; omega⟩ ≠ j4 := fun u h => by
            have := perm5.injective (h.trans hperm_4.symm); have := congrArg Fin.val this; dsimp only at this; have := u.2; omega
          have hS2 : ∀ u : Fin 4, ((eL4.symm (perm5 ⟨u.1, by have := u.2; omega⟩)).1 ∩ W1).card = 2 :=
            fun u => hother2 _ (hperm_lt4 u)
          obtain ⟨v0, v1, hv01, hset0⟩ := Finset.card_eq_two.mp (hS2 ⟨0, by omega⟩)
          obtain ⟨v2, v3, hv23, hset1⟩ := Finset.card_eq_two.mp (hS2 ⟨1, by omega⟩)
          obtain ⟨v4, v5, hv45, hset2⟩ := Finset.card_eq_two.mp (hS2 ⟨2, by omega⟩)
          obtain ⟨v6, v7, hv67, hset3⟩ := Finset.card_eq_two.mp (hS2 ⟨3, by omega⟩)
          obtain ⟨v8, hset4⟩ := Finset.card_eq_one.mp (show ((eL4.symm (perm5 ⟨4, by omega⟩)).1 ∩ W1).card = 1 by rw [hperm_4]; exact hj4)
          let xs : Fin 9 → Fin 13 := fun i => match i.1 with
            | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6 | 7 => v7 | _ => v8
          let blkOf : Fin 9 → Fin 5 := fun i => perm5 ⟨i.1 / 2, by have := i.2; omega⟩
          have hxs_in_blk : ∀ i : Fin 9, xs i ∈ (eL4.symm (blkOf i)).1 ∩ W1 := fun i => by
            fin_cases i
            · change v0 ∈ (eL4.symm (perm5 ⟨0, by omega⟩)).1 ∩ W1; rw [hset0]; exact mem_insert_self v0 {v1}
            · change v1 ∈ (eL4.symm (perm5 ⟨0, by omega⟩)).1 ∩ W1; rw [hset0]; exact mem_insert_of_mem (mem_singleton_self v1)
            · change v2 ∈ (eL4.symm (perm5 ⟨1, by omega⟩)).1 ∩ W1; rw [hset1]; exact mem_insert_self v2 {v3}
            · change v3 ∈ (eL4.symm (perm5 ⟨1, by omega⟩)).1 ∩ W1; rw [hset1]; exact mem_insert_of_mem (mem_singleton_self v3)
            · change v4 ∈ (eL4.symm (perm5 ⟨2, by omega⟩)).1 ∩ W1; rw [hset2]; exact mem_insert_self v4 {v5}
            · change v5 ∈ (eL4.symm (perm5 ⟨2, by omega⟩)).1 ∩ W1; rw [hset2]; exact mem_insert_of_mem (mem_singleton_self v5)
            · change v6 ∈ (eL4.symm (perm5 ⟨3, by omega⟩)).1 ∩ W1; rw [hset3]; exact mem_insert_self v6 {v7}
            · change v7 ∈ (eL4.symm (perm5 ⟨3, by omega⟩)).1 ∩ W1; rw [hset3]; exact mem_insert_of_mem (mem_singleton_self v7)
            · change v8 ∈ (eL4.symm (perm5 ⟨4, by omega⟩)).1 ∩ W1; rw [hset4]; exact mem_singleton_self v8
          have hxs_inj : Function.Injective xs := fun a b hab => by
            by_contra hne
            by_cases hsame : blkOf a = blkOf b
            · have hdiv : a.1 / 2 = b.1 / 2 := by
                have := perm5.injective hsame; exact congrArg Fin.val this
              have hcase : (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) ∨
                  (a.1 = 2 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 2) ∨
                  (a.1 = 4 ∧ b.1 = 5) ∨ (a.1 = 5 ∧ b.1 = 4) ∨
                  (a.1 = 6 ∧ b.1 = 7) ∨ (a.1 = 7 ∧ b.1 = 6) :=
                (by decide : ∀ x y : Fin 9, x ≠ y → x.1 / 2 = y.1 / 2 →
                  (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) ∨ (x.1 = 2 ∧ y.1 = 3) ∨ (x.1 = 3 ∧ y.1 = 2) ∨
                  (x.1 = 4 ∧ y.1 = 5) ∨ (x.1 = 5 ∧ y.1 = 4) ∨ (x.1 = 6 ∧ y.1 = 7) ∨ (x.1 = 7 ∧ y.1 = 6)) a b hne hdiv
              rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
                simp only [xs, ha, hb] at hab
              · exact hv01 hab
              · exact hv01 hab.symm
              · exact hv23 hab
              · exact hv23 hab.symm
              · exact hv45 hab
              · exact hv45 hab.symm
              · exact hv67 hab
              · exact hv67 hab.symm
            · exact Finset.disjoint_left.mp (hdisj4 (mem_univ _) (mem_univ _) hsame) (hxs_in_blk a) (hab ▸ hxs_in_blk b)
          have hxs_W1 : ∀ i : Fin 9, xs i ∈ W1 := fun i => (mem_inter.mp (hxs_in_blk i)).2
          have hxs_ran : ∀ v : Fin 13, v ∈ W1 ↔ ∃ i : Fin 9, xs i = v := fun v => by
            have himg : (Finset.univ : Finset (Fin 9)).image xs = W1 :=
              eq_of_subset_of_card_le (fun u hu => by obtain ⟨i, _, rfl⟩ := mem_image.mp hu; exact hxs_W1 i)
                (by rw [card_image_of_injective _ hxs_inj, card_univ, Fintype.card_fin, hW1_9])
            rw [← himg, mem_image]; simp
          have hxs_not_other : ∀ i : Fin 9, ∀ j : Fin 5, j ≠ blkOf i → xs i ∉ (eL4.symm j).1 := fun i j hne hm =>
            Finset.disjoint_left.mp (hdisj4 (mem_univ _) (mem_univ _) hne) (mem_inter.mpr ⟨hm, hxs_W1 i⟩) (hxs_in_blk i)
          let ord : Fin 6 ≃ Fin 6 :=
            { toFun := fun t => if h0 : t.1 = 0 then ⟨5, by omega⟩ else ⟨(perm5 ⟨t.1 - 1, by have := t.2; omega⟩).1, by have := (perm5 ⟨t.1 - 1, by have := t.2; omega⟩).2; omega⟩
              invFun := fun c => if h5 : c.1 = 5 then ⟨0, by omega⟩ else ⟨(perm5.symm ⟨c.1, by have := c.2; omega⟩).1 + 1, by have := (perm5.symm ⟨c.1, by have := c.2; omega⟩).2; omega⟩
              left_inv := fun t => by
                by_cases h0 : t.1 = 0
                · simp only [dif_pos h0, ↓reduceDIte]; exact Fin.ext h0.symm
                · have hne5 : (perm5 ⟨t.1 - 1, by have := t.2; omega⟩).1 ≠ 5 := by have := (perm5 ⟨t.1 - 1, by have := t.2; omega⟩).2; omega
                  simp only [dif_neg h0, dif_neg hne5]; apply Fin.ext; dsimp only
                  have h1 : perm5.symm ⟨(perm5 ⟨t.1 - 1, by have := t.2; omega⟩).1, by have := (perm5 ⟨t.1 - 1, by have := t.2; omega⟩).2; omega⟩ = ⟨t.1 - 1, by have := t.2; omega⟩ := by
                    simpa only [Fin.eta] using perm5.symm_apply_apply ⟨t.1 - 1, by have := t.2; omega⟩
                  have h2 := congrArg Fin.val h1; dsimp only at h2; omega
              right_inv := fun c => by
                by_cases h5 : c.1 = 5
                · simp only [dif_pos h5, ↓reduceDIte]; exact Fin.ext h5.symm
                · have hne0 : (perm5.symm ⟨c.1, by have := c.2; omega⟩).1 + 1 ≠ 0 := by omega
                  simp only [dif_neg h5, dif_neg hne0]; apply Fin.ext; dsimp only
                  have hsub : (⟨(perm5.symm ⟨c.1, by have := c.2; omega⟩).1 + 1 - 1, by have := (perm5.symm ⟨c.1, by have := c.2; omega⟩).2; omega⟩ : Fin 5) = perm5.symm ⟨c.1, by have := c.2; omega⟩ := Fin.ext (by dsimp only; omega)
                  have h1 : perm5 ⟨(perm5.symm ⟨c.1, by have := c.2; omega⟩).1 + 1 - 1, by have := (perm5.symm ⟨c.1, by have := c.2; omega⟩).2; omega⟩ = ⟨c.1, by have := c.2; omega⟩ := by
                    rw [hsub, perm5.apply_symm_apply]
                  exact congrArg Fin.val h1 }
          let A : Fin 6 → Finset (Fin 13) := fun t => (A99 t).image xs
          let need : Fin 13 → ℕ := fun v => if h : ∃ i : Fin 9, xs i = v then (if h.choose.1 = 0 then 2 else 3) else 0
          have hneed_xs : ∀ i : Fin 9, need (xs i) = if i.1 = 0 then 2 else 3 := fun i => by
            have hex : ∃ j : Fin 9, xs j = xs i := ⟨i, rfl⟩
            simp only [need, dif_pos hex]; rw [hxs_inj hex.choose_spec]
          have hforb : ∀ t : Fin 6, ∀ v ∈ A t, ∀ b, c3 b = ord t → v ∉ b.1 := by
            intro t v hv b hb
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
            by_cases h0 : t.1 = 0
            · have hord0 : ord t = ⟨5, by omega⟩ := by simp only [ord, Equiv.coe_fn_mk, dif_pos h0]
              rw [hord0] at hb; rw [h1blk5 b hb]; exact hW1_disj_b3 (xs i) (hxs_W1 i)
            · let u : Fin 5 := ⟨t.1 - 1, by have := t.2; omega⟩
              have hordu : ord t = ⟨(perm5 u).1, by have := (perm5 u).2; omega⟩ := by simp only [ord, Equiv.coe_fn_mk, dif_neg h0, u]
              rw [hordu] at hb; rw [h1blk4 (perm5 u) b hb]
              refine hxs_not_other i (perm5 u) fun heq => ?_
              have hdiv : u.1 = i.1 / 2 := congrArg Fin.val (perm5.injective heq)
              exact h99_forb_ok t i hi h0 hdiv
          have hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin 6 => v ∈ A t).card := by
            intro v
            by_cases hex : ∃ i : Fin 9, xs i = v
            · obtain ⟨i, rfl⟩ := hex
              rw [hneed_xs i]
              have heq : (Finset.univ.filter fun t : Fin 6 => xs i ∈ A t) = Finset.univ.filter fun t : Fin 6 => i ∈ A99 t := by
                ext t; simp only [A, mem_filter, mem_univ, true_and, mem_image]
                exact ⟨fun ⟨j, hj, hjeq⟩ => hxs_inj hjeq ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
              rw [heq]; exact h99_need_ok i
            · simp only [need, dif_neg hex]; exact Nat.zero_le _
          have hcap : ∀ t : Fin 6, ∀ v ∈ A t,
              (A t).card + min (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ ∀ b, c3 b = ord t' → v ∉ b.1).card (need v - 1) ≤
              ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ∀ b, c3 b = ord t → Disjoint e b.1).card := by
            intro t v hv
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
            rw [card_image_of_injective _ hxs_inj, hneed_xs i]
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
            change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
            have hd4i : d4 (xs i) = 1 := (mem_filter.mp (hxs_W1 i)).2
            have hd3i : d3 (xs i) = 0 := by rw [hd3_eq, if_neg (hW1_disj_b3 (xs i) (hxs_W1 i))]
            by_cases h0 : t.1 = 0
            · have ht0 : t = ⟨0, by omega⟩ := Fin.ext h0
              rw [ht0]
              have hord0 : ord ⟨0, by omega⟩ = ⟨5, by omega⟩ := by simp only [ord, Equiv.coe_fn_mk, ↓reduceDIte]
              rw [hord0]
              have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨5, by omega⟩ b3 h1blk5 (hW1_disj_b3 (xs i) (hxs_W1 i))
              have hpre0 : (Finset.univ.filter fun t' : Fin 6 => t'.1 < 0 ∧ ∀ b, c3 b = ord t' → xs i ∉ b.1).card = 0 := by
                rw [card_eq_zero, filter_eq_empty_iff]; intro t' _; omega
              rw [hpre0, h99_card0_ok]; refine le_trans ?_ hav; omega
            · let u : Fin 5 := ⟨t.1 - 1, by have := t.2; omega⟩
              have hordu : ord t = ⟨(perm5 u).1, by have := (perm5 u).2; omega⟩ := by simp only [ord, Equiv.coe_fn_mk, dif_neg h0, u]
              rw [hordu]
              have hnot : xs i ∉ (eL4.symm (perm5 u)).1 := hxs_not_other i (perm5 u) fun heq =>
                h99_forb_ok t i hi h0 (congrArg Fin.val (perm5.injective heq))
              have hB := (eL4.symm (blkOf i)).2
              have hBL : (eL4.symm (blkOf i)).1 ∈ L := (mem_filter.mp hB).1
              have hB4 : (eL4.symm (blkOf i)).1.card = 4 := (mem_filter.mp hB).2
              have h4c : (eL4.symm (perm5 u)).1.card = 4 := (mem_filter.mp (eL4.symm (perm5 u)).2).2
              have hxiB : xs i ∈ (eL4.symm (blkOf i)).1 := (mem_inter.mp (hxs_in_blk i)).1
              have hint := hall4 _ (eL4.symm (perm5 u)).2 _ hB (fun h => hnot (h ▸ hxiB))
              have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) ⟨(perm5 u).1, by have := (perm5 u).2; omega⟩
                (eL4.symm (perm5 u)).1 (eL4.symm (blkOf i)).1 (h1blk4 (perm5 u)) hnot hBL (by omega) hxiB hint
              rw [h99_card_ok t h0]; refine le_trans ?_ hav; split_ifs <;> omega
          obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
            build_precover_dynamic L c3 ord need A hforb hneed hcap
          refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) (by omega) c3 hc3 xs
            (fun v hv => (hxs_ran v).mp (by rw [← hP_eq_W1]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
            N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
            (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
          · let i0 : Fin 9 := ⟨0, by omega⟩
            have hc := hN0_cov (xs i0); rw [hneed_xs i0] at hc
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i0)
            change _ + 3 * d4 (xs i0) + 2 * d3 (xs i0) = 12 at h12
            have hd4i : d4 (xs i0) = 1 := (mem_filter.mp (hxs_W1 i0)).2
            have hd3i : d3 (xs i0) = 0 := by rw [hd3_eq, if_neg (hW1_disj_b3 _ (hxs_W1 i0))]
            simp only [i0, ↓reduceIte] at hc h12 hd4i hd3i; omega
          · intro i hi
            have hc := hN0_cov (xs i); rw [hneed_xs i] at hc
            have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
            change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
            have hd4i : d4 (xs i) = 1 := (mem_filter.mp (hxs_W1 i)).2
            have hd3i : d3 (xs i) = 0 := by rw [hd3_eq, if_neg (hW1_disj_b3 _ (hxs_W1 i))]
            simp only [if_neg hi0] at hc; omega
        · -- Put `W0` first if nonempty, else `W1 ∩ b3` if nonempty (so unique `(1,1)` is star center with `need = 0`!), else `P`!
          let Aset := if W0.Nonempty then W0 else if (W1 ∩ b3).Nonempty then W1 ∩ b3 else P
          let Bset := P \ Aset
          have hAB_sub : Aset ⊆ P := by
            dsimp only [Aset]; split_ifs
            · rw [hP_eq]; exact subset_union_left
            · rw [hP_eq]; exact inter_subset_left.trans subset_union_right
            · exact Subset.rfl
          have hAB_disj : Disjoint Aset Bset := disjoint_sdiff_self_right
          have hAB_un : Aset ∪ Bset = P := union_sdiff_of_subset hAB_sub
          obtain ⟨xs, hxs_inj, hxs_ran, hxs_A, hxs_B⟩ := enum_partition_2 Aset Bset hAB_disj
          have hm_pos : 0 < Aset.card + Bset.card := by rw [← card_union_of_disjoint hAB_disj, hAB_un]; omega
          have hcard_m : Aset.card + Bset.card = W0.card + W1.card := by
            rw [← card_union_of_disjoint hAB_disj, hAB_un, hP_eq, card_union_of_disjoint hdisjW]
          have hxs_P : ∀ i, xs i ∈ P := fun i => by rw [← hAB_un]; exact (hxs_ran (xs i)).mpr ⟨i, rfl⟩
          obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq (s := W1 \ b3) (n := min (6 - c00) c10) (Nat.min_le_right _ _)
          let S_first := (W0 \ b3) ∪ S1
          have hS_disj : Disjoint (W0 \ b3) S1 := (hdisjW.mono sdiff_subset sdiff_subset).mono_right hS1_sub
          have hS_sub_P : S_first ⊆ P := by
            rw [hP_eq]; exact union_subset (sdiff_subset.trans subset_union_left) ((hS1_sub.trans sdiff_subset).trans subset_union_right)
          have hS_nb3 : ∀ v ∈ S_first, v ∉ b3 := fun v hv => by
            rcases mem_union.mp hv with h0 | h1; exact (mem_sdiff.mp h0).2; exact (mem_sdiff.mp (hS1_sub h1)).2
          have hS_card : S_first.card = min 6 (c00 + c10) := by
            rw [card_union_of_disjoint hS_disj, hS1_card]; change c00 + min (6 - c00) c10 = _; omega
          let A_first_set : Finset (Fin (Aset.card + Bset.card)) := Finset.univ.filter fun i => xs i ∈ S_first
          have hAfirst_card : A_first_set.card = S_first.card :=
            Finset.card_bij (fun i _ => xs i) (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ _ h => hxs_inj h)
              (fun v hv => by obtain ⟨i, hi⟩ := (hxs_ran v).mp (hAB_un.symm ▸ hS_sub_P hv); exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ hv⟩, hi⟩)
          let A_first : Fin 1 → Finset (Fin (Aset.card + Bset.card)) := fun _ => A_first_set
          let ord0 : Fin 6 ≃ Fin 6 :=
            { toFun := fun t => if t.1 = 0 then ⟨5, by omega⟩ else ⟨t.1 - 1, by omega⟩
              invFun := fun t => if h5 : t.1 = 5 then ⟨0, by omega⟩ else ⟨t.1 + 1, by have := t.2; omega⟩
              left_inv := fun t => by fin_cases t <;> simp
              right_inv := fun t => by fin_cases t <;> simp }
          have hord_0 : ord0 ⟨0, by omega⟩ = ⟨5, by omega⟩ := by simp [ord0]
          have hord_mid : ∀ j : Fin 5, ord0 ⟨1 + j.1, by have := j.2; omega⟩ = ⟨j.1, by have := j.2; omega⟩ := fun j => by fin_cases j <;> simp [ord0]
          let need_tot : Fin (Aset.card + Bset.card) → ℕ := fun i =>
            (if d4 (xs i) = 0 then (if xs i ∈ b3 then 4 else 6) else (if xs i ∈ b3 then 1 else 3)) - (if i.1 = 0 then 1 else 0)
          let need_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
            need_tot i - (if xs i ∈ S_first then 1 else 0)
          have hnm_add : ∀ i, (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card + need_mid i = need_tot i := fun i => by
            by_cases hS : xs i ∈ S_first
            · have h1 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card = 1 := by
                have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = Finset.univ := by ext u; simp [A_first, A_first_set, hS]
                rw [this]; simp
              have hnb := hS_nb3 (xs i) hS
              rw [h1]; dsimp only [need_mid, need_tot]; simp only [if_pos hS, if_neg hnb]; split_ifs <;> omega
            · have h0 : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u).card = 0 := by
                have : (Finset.univ.filter fun u : Fin 1 => i ∈ A_first u) = ∅ := by ext u; simp [A_first, A_first_set, hS]
                rw [this]; simp
              rw [h0]; dsimp only [need_mid]; rw [if_neg hS]; omega
          let forbid_mid : Fin (Aset.card + Bset.card) → Finset (Fin 5) := fun i =>
            Finset.univ.filter fun j : Fin 5 => xs i ∈ (eL4.symm j).1
          let io_mid : Fin (Aset.card + Bset.card) → ℕ := fun i =>
            if d4 (xs i) = 0 then (if xs i ∈ b3 then 6 else 8) else (if xs i ∈ b3 then 4 else 6)
          have hforb_le : ∀ i, (forbid_mid i).card ≤ d4 (xs i) := fun i => by
            refine Finset.card_le_card_of_injOn (fun j : Fin 5 => (eL4.symm j).1) (fun j hj => ?_)
              (fun a _ b _ h => eL4.symm.injective (Subtype.ext h))
            exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp (eL4.symm j).2).1, (mem_filter.mp (eL4.symm j).2).2, (mem_filter.mp (mem_coe.mp hj)).2⟩)
          have hforb_sum : ∑ i : Fin (Aset.card + Bset.card), (forbid_mid i).card ≤ W1.card := by
            calc ∑ i, (forbid_mid i).card ≤ ∑ i, d4 (xs i) := sum_le_sum fun i _ => hforb_le i
              _ = ∑ v ∈ P, d4 v := Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i) (fun _ _ _ _ h => hxs_inj h)
                  (fun v hv => by rw [← hAB_un] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩) (fun _ _ => rfl)
              _ = W1.card := by
                  rw [hP_eq, sum_union hdisjW]
                  have h0 : ∑ v ∈ W0, d4 v = 0 := sum_eq_zero fun v hv => (mem_filter.mp hv).2
                  have h1 : ∑ v ∈ W1, d4 v = W1.card := by rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_one]
                  omega
          have hFmax : ∀ j : Fin 5, (Finset.univ.filter fun i : Fin (Aset.card + Bset.card) => j ∈ forbid_mid i).card ≤ 2 := fun j => by
            have hsub : (Finset.univ.filter fun i : Fin (Aset.card + Bset.card) => j ∈ forbid_mid i).image xs ⊆
                (eL4.symm j).1.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1 := by
              intro v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
              have hmem : xs i ∈ (eL4.symm j).1 := (mem_filter.mp (mem_filter.mp hi).2).2
              have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
              have hge1 : 1 ≤ d4 (xs i) := Finset.card_pos.mpr ⟨(eL4.symm j).1, mem_filter.mpr ⟨(mem_filter.mp (eL4.symm j).2).1, (mem_filter.mp (eL4.symm j).2).2, hmem⟩⟩
              exact mem_filter.mpr ⟨hmem, by change d4 (xs i) = 1; omega⟩
            rw [← card_image_of_injective _ hxs_inj]
            exact (card_le_card hsub).trans (hw1_le2 (eL4.symm j).1 (eL4.symm j).2)
          have hfeas : ∀ i, need_mid i + (forbid_mid i).card ≤ 5 := fun i => by
            have hf := hforb_le i; have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            by_cases hd0 : d4 (xs i) = 0
            · by_cases hmb : xs i ∈ b3
              · dsimp only [need_mid, need_tot]; simp only [if_pos hd0, if_pos hmb]; split_ifs <;> omega
              · have hS : xs i ∈ S_first := mem_union_left S1 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd0⟩, hmb⟩)
                dsimp only [need_mid, need_tot]; simp only [if_pos hd0, if_neg hmb, if_pos hS]; split_ifs <;> omega
            · dsimp only [need_mid, need_tot]; simp only [if_neg hd0]; split_ifs <;> omega
          have hsum_mid : ∑ i : Fin (Aset.card + Bset.card), need_mid i =
              6 * c00 + 4 * c01 + 3 * c10 + c11 - 1 - S_first.card := by
            have hsum_tot : ∑ i : Fin (Aset.card + Bset.card), need_tot i = 6 * c00 + 4 * c01 + 3 * c10 + c11 - 1 := by
              let fbase : Fin 13 → ℕ := fun v => if d4 v = 0 then (if v ∈ b3 then 4 else 6) else (if v ∈ b3 then 1 else 3)
              have hsum_base : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = 6 * c00 + 4 * c01 + 3 * c10 + c11 := by
                have hbij : ∑ i : Fin (Aset.card + Bset.card), fbase (xs i) = ∑ v ∈ P, fbase v :=
                  Finset.sum_bij (fun i _ => xs i) (fun i _ => hxs_P i) (fun _ _ _ _ h => hxs_inj h)
                    (fun v hv => by rw [← hAB_un] at hv; obtain ⟨i, hi⟩ := (hxs_ran v).mp hv; exact ⟨i, mem_univ i, hi⟩) (fun _ _ => rfl)
                rw [hbij, hP_eq, sum_union hdisjW]
                have hW0s : ∑ v ∈ W0, fbase v = 6 * c00 + 4 * c01 := by
                  rw [← sdiff_union_inter W0 b3, sum_union (disjoint_sdiff_inter W0 b3)]
                  have h1 : ∑ v ∈ W0 \ b3, fbase v = 6 * c00 := by
                    calc _ = ∑ _v ∈ W0 \ b3, 6 := sum_congr rfl fun v hv => by simp [fbase, (mem_filter.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2]
                      _ = 6 * c00 := by rw [sum_const, smul_eq_mul]; ring
                  have h2 : ∑ v ∈ W0 ∩ b3, fbase v = 4 * c01 := by
                    calc _ = ∑ _v ∈ W0 ∩ b3, 4 := sum_congr rfl fun v hv => by simp [fbase, (mem_filter.mp (mem_inter.mp hv).1).2, (mem_inter.mp hv).2]
                      _ = 4 * c01 := by rw [sum_const, smul_eq_mul]; ring
                  omega
                have hW1s : ∑ v ∈ W1, fbase v = 3 * c10 + c11 := by
                  rw [← sdiff_union_inter W1 b3, sum_union (disjoint_sdiff_inter W1 b3)]
                  have h1 : ∑ v ∈ W1 \ b3, fbase v = 3 * c10 := by
                    calc _ = ∑ _v ∈ W1 \ b3, 3 := sum_congr rfl fun v hv => by
                          have hd1 : d4 v = 1 := (mem_filter.mp (mem_sdiff.mp hv).1).2
                          simp [fbase, show d4 v ≠ 0 by omega, (mem_sdiff.mp hv).2]
                      _ = 3 * c10 := by rw [sum_const, smul_eq_mul]; ring
                  have h2 : ∑ v ∈ W1 ∩ b3, fbase v = c11 := by
                    calc _ = ∑ _v ∈ W1 ∩ b3, 1 := sum_congr rfl fun v hv => by
                          have hd1 : d4 v = 1 := (mem_filter.mp (mem_inter.mp hv).1).2
                          simp [fbase, show d4 v ≠ 0 by omega, (mem_inter.mp hv).2]
                      _ = c11 := by rw [sum_const, smul_eq_mul, mul_one]
                  omega
                omega
              let i0 : Fin (Aset.card + Bset.card) := ⟨0, hm_pos⟩
              have hsp1 := add_sum_erase Finset.univ need_tot (mem_univ i0)
              have hsp2 := add_sum_erase Finset.univ (fun i => fbase (xs i)) (mem_univ i0)
              have hrest : ∑ i ∈ Finset.univ.erase i0, need_tot i = ∑ i ∈ Finset.univ.erase i0, fbase (xs i) :=
                sum_congr rfl fun i hi => by
                  have hne : i.1 ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
                  simp [need_tot, fbase, hne]
              have h0eq : need_tot i0 = fbase (xs i0) - 1 := by simp [need_tot, fbase, i0]
              have hfb_pos : 1 ≤ fbase (xs i0) := by dsimp only [fbase]; split_ifs <;> omega
              omega
            have hadd : ∑ i : Fin (Aset.card + Bset.card), need_tot i =
                (∑ i : Fin (Aset.card + Bset.card), need_mid i) + S_first.card := by
              have h1 : ∑ i : Fin (Aset.card + Bset.card), (if xs i ∈ S_first then 1 else 0) = S_first.card := by
                rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; exact hAfirst_card
              rw [← h1, ← sum_add_distrib]
              exact sum_congr rfl fun i _ => by
                dsimp only [need_mid]
                by_cases hS : xs i ∈ S_first
                · have hnb := hS_nb3 (xs i) hS
                  dsimp only [need_tot]; simp only [if_pos hS, if_neg hnb]; split_ifs <;> omega
                · rw [if_neg hS]; omega
            omega
          let f_av : Fin (Aset.card + Bset.card) → Finset (Fin 1) := fun i => if xs i ∈ b3 then ∅ else Finset.univ
          obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
            precover_from_parts_Fmax L (f := 1) (d := 5) (l := 0) (by omega) (by omega)
              c3 ord0 xs hxs_inj A_first (fun t => Fin.elim0 t)
              need_mid forbid_mid 2 hFmax hfeas
              (fun t i hi b hb => by
                have ht0 : t = 0 := Subsingleton.elim t 0; rw [ht0] at hb
                change c3 b = ord0 ⟨0, by omega⟩ at hb; rw [hord_0] at hb
                rw [h1blk5 b hb]; exact hS_nb3 (xs i) (mem_filter.mp hi).2)
              (fun j i hnf b hb => by
                change c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ at hb; rw [hord_mid j] at hb
                rw [h1blk4 j b hb]; exact fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩))
              (fun t => Fin.elim0 t)
              (fun t i hi => by
                have ht0 : t = 0 := Subsingleton.elim t 0; rw [ht0]
                change (A_first 0).card + 0 ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
                  ∀ b, c3 b = ord0 ⟨0, by omega⟩ → Disjoint e b.1).card
                rw [hord_0]
                have hS : xs i ∈ S_first := (mem_filter.mp hi).2
                have hnb := hS_nb3 (xs i) hS
                have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
                change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
                have h3i : d3 (xs i) = 0 := by rw [hd3_eq, if_neg hnb]
                have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
                have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨5, by omega⟩ b3 h1blk5 hnb
                dsimp only [A_first]; rw [hAfirst_card]; exact le_trans (by omega) hav)
              (fun t => Fin.elim0 t)
              io_mid
              (fun j i hnf => by
                change io_mid i ≤ ((L.filter fun e => e.card = 2 ∧ xs i ∈ e).filter fun e =>
                  ∀ b, c3 b = ord0 ⟨1 + j.1, by have := j.2; omega⟩ → Disjoint e b.1).card
                rw [hord_mid j]
                have hnot : xs i ∉ (eL4.symm j).1 := fun hm => hnf (mem_filter.mpr ⟨mem_univ j, hm⟩)
                have hjb4 : (eL4.symm j).1.card = 4 := (mem_filter.mp (eL4.symm j).2).2
                have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
                change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
                have h3i := hd3_eq (xs i); have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
                dsimp only [io_mid]
                by_cases hd0 : d4 (xs i) = 0
                · simp only [if_pos hd0]
                  have hav := avail_L2_ge_1blk L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eL4.symm j).1 (h1blk4 j) hnot
                  refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega
                · have hd1 : d4 (xs i) = 1 := by omega
                  simp only [if_neg hd0]
                  obtain ⟨B, hB⟩ := Finset.card_pos.mp (by change 0 < d4 (xs i); omega : 0 < (L.filter fun b => b.card = 4 ∧ xs i ∈ b).card)
                  obtain ⟨hBL, hB4, hxiB⟩ := mem_filter.mp hB
                  have hne : (eL4.symm j).1 ≠ B := fun heq => hnot (heq ▸ hxiB)
                  have hint := hall4 _ (eL4.symm j).2 B (mem_filter.mpr ⟨hBL, hB4⟩) hne
                  have hav := avail_L2_ge_1blk_inter L hlin c3 (xs i) ⟨j.1, by have := j.2; omega⟩ (eL4.symm j).1 B (h1blk4 j) hnot hBL (by omega) hxiB hint
                  refine le_trans ?_ hav; split_ifs at h3i ⊢ <;> omega)
              f_av
              (fun i u hav => by
                dsimp only [f_av]
                have hnb3 : xs i ∉ b3 := by
                  have hu0 : u = 0 := Subsingleton.elim u 0
                  have hb3_L3 : b3 ∈ L3 := hL3_sp ▸ mem_union_right _ hb3_mem
                  have hcb : c3 ⟨b3, hb3_L3⟩ = ord0 ⟨u.1, by have := u.2; omega⟩ := by
                    have h1 : ord0 ⟨u.1, by have := u.2; omega⟩ = ⟨5, by omega⟩ := by
                      have hu_eq : (⟨u.1, by have := u.2; omega⟩ : Fin 6) = ⟨0, by omega⟩ := Fin.ext (by simp [hu0])
                      rw [hu_eq]; exact hord_0
                    rw [h1]; dsimp only [c3]
                    have hnb : b3 ∉ L4 := fun hm => by have := (mem_filter.mp hm).2; omega
                    rw [dif_neg hnb]
                  exact hav ⟨b3, hb3_L3⟩ hcb
                rw [if_neg hnb3]; exact mem_univ u)
              (fun M q r s D hMm hq1 hqrs hdM h2s hDF hDsM hDsF hs0 i hnd_pos => by
                simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero]
                rw [hnm_add i]; rw [hsum_mid, hS_card] at hdM
                have hD_le : D ≤ W1.card := hDF.trans hforb_sum
                have hM_le : M ≤ W0.card + W1.card := by omega
                have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
                by_cases hd0 : d4 (xs i) = 0
                · by_cases hmb : xs i ∈ b3
                  · have h01p : 1 ≤ c01 := Finset.card_pos.mpr ⟨xs i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd0⟩, hmb⟩⟩
                    dsimp only [f_av, need_tot, io_mid]; simp only [if_pos hd0, if_pos hmb, card_empty]
                    exact hbal_51_c3_arith M q r s D W0.card W1.card c00 c01 c10 c11 _ hcW0 hcW1 hmag_b hc_b3_tight.1 hc_b3_tight.2.1 h99 hM_le hq1 hqrs hdM h2s hD_le hDsM hDsF true true h01p (fun h => by cases h) (by simp only [↓reduceIte]; split_ifs <;> omega)
                  · have h00p : 1 ≤ c00 := Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd0⟩, hmb⟩⟩
                    dsimp only [f_av, need_tot, io_mid]; simp only [if_pos hd0, if_neg hmb, card_univ, Fintype.card_fin]
                    exact hbal_51_c3_arith M q r s D W0.card W1.card c00 c01 c10 c11 _ hcW0 hcW1 hmag_b hc_b3_tight.1 hc_b3_tight.2.1 h99 hM_le hq1 hqrs hdM h2s hD_le hDsM hDsF true false h00p (fun h => by cases h) (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega)
                · have hd1 : d4 (xs i) = 1 := by omega
                  by_cases hmb : xs i ∈ b3
                  · have h11p : 1 ≤ c11 := Finset.card_pos.mpr ⟨xs i, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd1⟩, hmb⟩⟩
                    have hge2_or_W0 : 0 < W0.card ∨ 2 ≤ c11 := by
                      by_contra hnot; push Not at hnot
                      have hW0_0 : W0.card = 0 := by omega
                      have hc11_1 : c11 = 1 := by omega
                      have hW0e : ¬ W0.Nonempty := fun h => by have := Finset.card_pos.mpr h; omega
                      have h11ne : (W1 ∩ b3).Nonempty := Finset.card_pos.mp (by change 0 < c11; omega)
                      have hAeq : Aset = W1 ∩ b3 := by dsimp only [Aset]; rw [if_neg hW0e, if_pos h11ne]
                      have hiA : i.1 < Aset.card := (hxs_A i).mp (by rw [hAeq]; exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd1⟩, hmb⟩)
                      have hAc : Aset.card = 1 := by rw [hAeq]; exact hc11_1
                      have hi0 : i.1 = 0 := by omega
                      dsimp only [need_mid, need_tot] at hnd_pos; simp only [if_neg hd0, if_pos hmb, if_pos hi0] at hnd_pos; omega
                    dsimp only [f_av, need_tot, io_mid]; simp only [if_neg hd0, if_pos hmb, card_empty]
                    exact hbal_51_c3_arith M q r s D W0.card W1.card c00 c01 c10 c11 _ hcW0 hcW1 hmag_b hc_b3_tight.1 hc_b3_tight.2.1 h99 hM_le hq1 hqrs hdM h2s hD_le hDsM hDsF false true h11p (fun _ _ => hge2_or_W0) (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega)
                  · have h10p : 1 ≤ c10 := Finset.card_pos.mpr ⟨xs i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd1⟩, hmb⟩⟩
                    dsimp only [f_av, need_tot, io_mid]; simp only [if_neg hd0, if_neg hmb, card_univ, Fintype.card_fin]
                    exact hbal_51_c3_arith M q r s D W0.card W1.card c00 c01 c10 c11 _ hcW0 hcW1 hmag_b hc_b3_tight.1 hc_b3_tight.2.1 h99 hM_le hq1 hqrs hdM h2s hD_le hDsM hDsF false false h10p (fun _ h => by cases h) (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega))
          refine close_of_precover_P L hsize hlin hcov hb4 hMcore (by omega) hm_pos c3 hc3 xs
            (fun v hv => (hxs_ran v).mp (by rw [hAB_un]; exact mem_filter.mpr ⟨mem_univ v, hv⟩))
            N0 hN0_sub hN0_match hN0_disjB hN0_pdisj ?_ ?_
            (fun N _ _ => no_over_of_k_le_7 L hsize hlin hcov hb4 (by omega) N)
          · have hc := hN0_cov ⟨0, hm_pos⟩
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
            rw [hnm_add ⟨0, hm_pos⟩] at hc
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs ⟨0, hm_pos⟩)
            change _ + 3 * d4 (xs ⟨0, hm_pos⟩) + 2 * d3 (xs ⟨0, hm_pos⟩) = 12 at h12
            have h3i := hd3_eq (xs ⟨0, hm_pos⟩); have hp : d4 (xs ⟨0, hm_pos⟩) ≤ 1 := (mem_filter.mp (hxs_P ⟨0, hm_pos⟩)).2
            dsimp only [need_tot] at hc; split_ifs at hc h3i <;> omega
          · intro i hi
            have hc := hN0_cov i
            simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero] at hc
            rw [hnm_add i] at hc
            have h12 := deg_eq_12_gen L hsize hlin hcov hb4 (xs i)
            change _ + 3 * d4 (xs i) + 2 * d3 (xs i) = 12 at h12
            have h3i := hd3_eq (xs i); have hp : d4 (xs i) ≤ 1 := (mem_filter.mp (hxs_P i)).2
            have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
            dsimp only [need_tot] at hc; simp only [hi0, ↓reduceIte, Nat.sub_zero] at hc; split_ifs at hc h3i <;> omega

end E19H43H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro L L3 hsize hlin hcov hMcore hL3_6 _hL51 _hW12 hb4 hn4 _hno3
  exact (E19H43H2.close_n4_eq_5_n3_1 L hsize hlin hcov hb4 hMcore hL3_6 hn4).elim

end
