import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1.H1` (`n = 13`, `n_4 = 6`, `|W_0| = 2`)

The `L_4` is the `3 × 3` grid (rows through `9`, columns through `10`, `W_0 = {11, 12}`).
We build an explicit proper 8-coloring of `L_3` with `L_4 → {0..5}`: transversals get
`6`/`7` by parity, the triples through `11` and `12` are colored by a Hall-type `ValidUV6`
lemma, and in the two tight sub-cases one such triple takes a spare color `6` or `7`.
Then `close_n4_6_W0_2_of_col8` (via `extremal_close_of_precover` of `E19H43Core`) gives `False`.
-/

open Finset
open E19H43Core

namespace E19N46W02

private abbrev Block13 := Finset (Fin 13)

/-- Helper: `L4` shorthand. -/
abbrev L4of (L : Finset Block13) : Finset Block13 := L.filter fun b => b.card = 4
abbrev L3of (L : Finset Block13) : Finset Block13 := L.filter fun b => 3 ≤ b.card
abbrev d4of (L : Finset Block13) (v : Fin 13) : ℕ := (L.filter fun b => b.card = 4 ∧ v ∈ b).card
abbrev d3of (L : Finset Block13) (v : Fin 13) : ℕ := (L.filter fun b => b.card = 3 ∧ v ∈ b).card
abbrev d2of (L : Finset Block13) (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card

/-- Standard `3 × 3` grid `L4` blocks on `Fin 13`:
    grid cells `0..8` (`r * 3 + c`), row-point `9`, col-point `10`, `W0 = {11, 12}`. -/
def stdA (r : Fin 3) : Block13 :=
  match r.1 with
  | 0 => {0, 1, 2, 9}
  | 1 => {3, 4, 5, 9}
  | _ => {6, 7, 8, 9}

def stdB (c : Fin 3) : Block13 :=
  match c.1 with
  | 0 => {0, 3, 6, 10}
  | 1 => {1, 4, 7, 10}
  | _ => {2, 5, 8, 10}

def stdL4Fn (k : Fin 6) : Block13 :=
  if h : k.1 < 3 then stdA ⟨k.1, h⟩ else stdB ⟨k.1 - 3, by omega⟩

def stdL4 : Finset Block13 := Finset.univ.image stdL4Fn

/-- Helper: extract 2 distinct elements from a Finset of cardinality 2. -/
lemma exists_pair_of_card_eq_two {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 2) :
    ∃ x y, x ≠ y ∧ S = {x, y} := by
  exact Finset.card_eq_two.mp h

/-- Helper: extract 3 distinct elements from a Finset of cardinality 3. -/
lemma exists_triple_of_card_eq_three {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 3) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {x, y, z} := by
  exact Finset.card_eq_three.mp h

/-- **Lemma 1 (`w0_2_grid_iso`)**:
    When `n_4 = 6` and `W0 = 2`, there is a permutation `e : Fin 13 ≃ Fin 13` mapping `stdL4` onto `L4`,
    with `W0 = {e 11, e 12}`, `W3 = {e 9, e 10}`, `W2 = {e 0, ..., e 8}`, and `W1 = W4 = ∅`. -/
lemma w0_2_grid_iso (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L4of L).card = 6)
    (hW0 : (Finset.univ.filter fun v : Fin 13 => d4of L v = 0).card = 2) :
    ∃ e : Fin 13 ≃ Fin 13,
      L4of L = stdL4.image (fun B => B.image e) ∧
      (∀ v : Fin 13, d4of L (e v) =
        if v.1 < 9 then 2 else if v.1 < 11 then 3 else 0) := by
  have hm := magic_L4_identities L hsize hlin hcov hb4
  dsimp only at hm
  obtain ⟨hm1, hm2, hm3, hc2_le⟩ := hm
  have hmb := magic_w0_w1_bound L hsize hlin hcov hb4
  have hc2_le30 : ((L4of L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 30 := by
    have := hmb.2; change _ ≤ (L4of L).card * ((L4of L).card - 1) at this; rw [hn4] at this; omega
  have heq_f : ∀ m : ℕ, (Finset.univ.filter fun v : Fin 13 => ((L4of L).filter fun b => v ∈ b).card = m) =
      (Finset.univ.filter fun v : Fin 13 => d4of L v = m) := fun m => by
    ext v; simp only [mem_filter, mem_univ, true_and, d4of, L4of]
    have : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b) = (L.filter fun b => b.card = 4 ∧ v ∈ b) := by
      ext b; simp [and_assoc]
    rw [this]
  rw [heq_f 0, heq_f 1, heq_f 2, heq_f 3, heq_f 4] at hm1
  rw [heq_f 1, heq_f 2, heq_f 3, heq_f 4] at hm2
  rw [heq_f 2, heq_f 3, heq_f 4] at hm3
  set W0 := Finset.univ.filter fun v : Fin 13 => d4of L v = 0
  set W1 := Finset.univ.filter fun v : Fin 13 => d4of L v = 1
  set W2 := Finset.univ.filter fun v : Fin 13 => d4of L v = 2
  set W3 := Finset.univ.filter fun v : Fin 13 => d4of L v = 3
  set W4 := Finset.univ.filter fun v : Fin 13 => d4of L v = 4
  have hmb1 : 6 * W0.card + 2 * W1.card + 2 * W4.card + 16 * (L4of L).card =
      78 + ((L4of L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := hmb.1
  have hW1_0 : W1.card = 0 := by omega
  have hW4_0 : W4.card = 0 := by omega
  have hc2_30 : ((L4of L).offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 30 := by omega
  have hW3_2 : W3.card = 2 := by rw [hn4] at hm2; omega
  have hW2_9 : W2.card = 9 := by rw [hn4] at hm2; omega
  have hall_inter : ∀ A ∈ L4of L, ∀ B ∈ L4of L, A ≠ B → (A ∩ B).Nonempty :=
    all_L4_inter_of_c2_eq L (by change _ = (L4of L).card * ((L4of L).card - 1); rw [hn4]; exact hc2_30)
  have hd4_le3 : ∀ v : Fin 13, d4of L v ≤ 3 := by
    intro v
    have h12 : d2of L v + 3 * d4of L v + 2 * d3of L v = 12 := by
      convert deg_eq_12_gen L hsize hlin hcov hb4 v
    have hle4 : d4of L v ≤ 4 := by omega
    by_contra hgt
    have hv4 : v ∈ W4 := mem_filter.mpr ⟨mem_univ v, by omega⟩
    have : 0 < W4.card := card_pos.mpr ⟨v, hv4⟩
    omega
  have hd4_ne1 : ∀ v : Fin 13, d4of L v ≠ 1 := by
    intro v hv1
    have : 0 < W1.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hv1⟩⟩
    omega
  obtain ⟨a, b, hab, hW3_eq⟩ := exists_pair_of_card_eq_two hW3_2
  obtain ⟨u, v0, huv, hW0_eq⟩ := exists_pair_of_card_eq_two hW0
  have ha3 : d4of L a = 3 := (mem_filter.mp (show a ∈ W3 by rw [hW3_eq]; simp)).2
  have hb3 : d4of L b = 3 := (mem_filter.mp (show b ∈ W3 by rw [hW3_eq]; simp)).2
  have hu0 : d4of L u = 0 := (mem_filter.mp (show u ∈ W0 by rw [hW0_eq]; simp)).2
  have hv0_0 : d4of L v0 = 0 := (mem_filter.mp (show v0 ∈ W0 by rw [hW0_eq]; simp)).2
  -- Define LA = 4-blocks containing a, LB = 4-blocks containing b
  let LA := (L4of L).filter fun B => a ∈ B
  let LB := (L4of L).filter fun B => b ∈ B
  have hLA_card : LA.card = 3 := by
    convert ha3 using 2; ext B; simp [LA, L4of, and_assoc]
  have hLB_card : LB.card = 3 := by
    convert hb3 using 2; ext B; simp [LB, L4of, and_assoc]
  -- Show LA and LB are disjoint!
  have hLA_LB_disj : Disjoint LA LB := by
    rw [Finset.disjoint_left]
    intro B hBA hBB
    have hB_L4 : B ∈ L4of L := (mem_filter.mp hBA).1
    have haB : a ∈ B := (mem_filter.mp hBA).2
    have hbB : b ∈ B := (mem_filter.mp hBB).2
    have hInter_sub : LA ∩ LB ⊆ {B} := by
      intro B' hB'
      have h1 := mem_inter.mp hB'
      have hB'_L4 : B' ∈ L4of L := (mem_filter.mp h1.1).1
      rw [mem_singleton]
      by_contra hne
      have h2 := hlin B' (mem_filter.mp hB'_L4).1 B (mem_filter.mp hB_L4).1 hne
      have hsub : ({a, b} : Finset (Fin 13)) ⊆ B' ∩ B := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp h1.1).2, haB⟩
        · exact mem_inter.mpr ⟨(mem_filter.mp h1.2).2, hbB⟩
      have hcard2 : ({a, b} : Finset (Fin 13)).card = 2 := card_pair hab
      have := card_le_card hsub; omega
    have hInter_card : (LA ∩ LB).card = 1 := by
      have hle := card_le_card hInter_sub; simp at hle
      have hge : 1 ≤ (LA ∩ LB).card := card_pos.mpr ⟨B, mem_inter.mpr ⟨hBA, hBB⟩⟩
      omega
    have hUn_card : (LA ∪ LB).card = 5 := by
      have := card_union_add_card_inter LA LB; omega
    have hUn_sub : LA ∪ LB ⊆ L4of L := union_subset (filter_subset _ _) (filter_subset _ _)
    have hsdiff_pos : 0 < ((L4of L) \ (LA ∪ LB)).card := by
      rw [card_sdiff_of_subset hUn_sub, hn4, hUn_card]; omega
    obtain ⟨D, hD⟩ := card_pos.mp hsdiff_pos
    have hD_L4 : D ∈ L4of L := (mem_sdiff.mp hD).1
    have hD_not : D ∉ LA ∪ LB := (mem_sdiff.mp hD).2
    have haD : a ∉ D := fun haD' => hD_not (mem_union_left _ (mem_filter.mpr ⟨hD_L4, haD'⟩))
    have hbD : b ∉ D := fun hbD' => hD_not (mem_union_right _ (mem_filter.mpr ⟨hD_L4, hbD'⟩))
    -- Every x ∈ D has d4(x) = 2
    have hD_d2 : ∀ x ∈ D, d4of L x = 2 := by
      intro x hx
      have hge1 : 1 ≤ d4of L x := card_pos.mpr ⟨D, mem_filter.mpr ⟨(mem_filter.mp hD_L4).1, (mem_filter.mp hD_L4).2, hx⟩⟩
      have hne1 := hd4_ne1 x
      have hle3 := hd4_le3 x
      have hne3 : d4of L x ≠ 3 := by
        intro hx3
        have hxW3 : x ∈ W3 := mem_filter.mpr ⟨mem_univ x, hx3⟩
        rw [hW3_eq] at hxW3; simp only [mem_insert, mem_singleton] at hxW3
        rcases hxW3 with rfl | rfl
        · exact haD hx
        · exact hbD hx
      omega
    -- Count other 4-blocks intersecting D: must be 5, but ≤ ∑_{x ∈ D} (d4(x) - 1) = 4!
    have h5 : ((L4of L).erase D).card = 5 := by rw [card_erase_of_mem hD_L4, hn4]
    have hsub_bi : (L4of L).erase D ⊆ D.biUnion (fun x => ((L4of L).filter fun B' => x ∈ B').erase D) := by
      intro B' hB'
      have hne : B' ≠ D := (mem_erase.mp hB').1
      have hB'_L4 : B' ∈ L4of L := (mem_erase.mp hB').2
      obtain ⟨x, hx⟩ := hall_inter B' hB'_L4 D hD_L4 hne
      exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).2, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hB'_L4, (mem_inter.mp hx).1⟩⟩⟩
    have hle4 : ((L4of L).erase D).card ≤ 4 := by
      calc ((L4of L).erase D).card
        _ ≤ (D.biUnion (fun x => ((L4of L).filter fun B' => x ∈ B').erase D)).card := card_le_card hsub_bi
        _ ≤ ∑ x ∈ D, (((L4of L).filter fun B' => x ∈ B').erase D).card := card_biUnion_le
        _ = ∑ x ∈ D, 1 := by
          refine sum_congr rfl fun x hx => ?_
          have hmem : D ∈ (L4of L).filter fun B' => x ∈ B' := mem_filter.mpr ⟨hD_L4, hx⟩
          rw [card_erase_of_mem hmem]
          have hcard : ((L4of L).filter fun B' => x ∈ B').card = d4of L x := by
            congr 1; ext B'; simp [L4of, and_assoc]
          rw [hcard, hD_d2 x hx]
        _ = D.card := by simp
        _ = 4 := (mem_filter.mp hD_L4).2
    omega
  -- Therefore L4 = LA ⊔ LB!
  have hL4_eq : L4of L = LA ∪ LB := by
    refine (eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) ?_).symm
    rw [card_union_of_disjoint hLA_LB_disj, hLA_card, hLB_card, hn4]
  obtain ⟨A0, A1, A2, hA01, hA02, hA12, hLA_eq⟩ := exists_triple_of_card_eq_three hLA_card
  obtain ⟨B0, B1, B2, hB01, hB02, hB12, hLB_eq⟩ := exists_triple_of_card_eq_three hLB_card
  let Af : Fin 3 → Block13 := fun r => match r.1 with | 0 => A0 | 1 => A1 | _ => A2
  let Bf : Fin 3 → Block13 := fun c => match c.1 with | 0 => B0 | 1 => B1 | _ => B2
  have hAf_mem : ∀ r : Fin 3, Af r ∈ LA := fun r => by
    fin_cases r <;> simp [Af, hLA_eq]
  have hBf_mem : ∀ c : Fin 3, Bf c ∈ LB := fun c => by
    fin_cases c <;> simp [Bf, hLB_eq]
  have hAf_inj : Function.Injective Af := by
    intro r1 r2 h; fin_cases r1 <;> fin_cases r2 <;> simp [Af] at h <;> first | rfl | exact absurd h hA01 | exact absurd h hA02 | exact absurd h hA12 | exact absurd h.symm hA01 | exact absurd h.symm hA02 | exact absurd h.symm hA12
  have hBf_inj : Function.Injective Bf := by
    intro c1 c2 h; fin_cases c1 <;> fin_cases c2 <;> simp [Bf] at h <;> first | rfl | exact absurd h hB01 | exact absurd h hB02 | exact absurd h hB12 | exact absurd h.symm hB01 | exact absurd h.symm hB02 | exact absurd h.symm hB12
  have hAB_ne : ∀ r c : Fin 3, Af r ≠ Bf c := fun r c h =>
    Finset.disjoint_left.mp hLA_LB_disj (hAf_mem r) (h ▸ hBf_mem c)
  -- For each (r, c), Af r ∩ Bf c has cardinality 1, giving unique vertex g r c!
  have hAB_inter : ∀ r c : Fin 3, (Af r ∩ Bf c).Nonempty := fun r c =>
    hall_inter (Af r) (mem_filter.mp (hAf_mem r)).1 (Bf c) (mem_filter.mp (hBf_mem c)).1 (hAB_ne r c)
  let g : Fin 3 → Fin 3 → Fin 13 := fun r c => (hAB_inter r c).choose
  have hg_A : ∀ r c, g r c ∈ Af r := fun r c => (mem_inter.mp (hAB_inter r c).choose_spec).1
  have hg_B : ∀ r c, g r c ∈ Bf c := fun r c => (mem_inter.mp (hAB_inter r c).choose_spec).2
  have ha_Af : ∀ r, a ∈ Af r := fun r => (mem_filter.mp (hAf_mem r)).2
  have hb_Bf : ∀ c, b ∈ Bf c := fun c => (mem_filter.mp (hBf_mem c)).2
  have ha_not_Bf : ∀ c, a ∉ Bf c := fun c ha' =>
    Finset.disjoint_left.mp hLA_LB_disj (mem_filter.mpr ⟨(mem_filter.mp (hBf_mem c)).1, ha'⟩) (hBf_mem c)
  have hb_not_Af : ∀ r, b ∉ Af r := fun r hb' =>
    Finset.disjoint_left.mp hLA_LB_disj (hAf_mem r) (mem_filter.mpr ⟨(mem_filter.mp (hAf_mem r)).1, hb'⟩)
  have hg_ne_a : ∀ r c, g r c ≠ a := fun r c h => ha_not_Bf c (h ▸ hg_B r c)
  have hg_ne_b : ∀ r c, g r c ≠ b := fun r c h => hb_not_Af r (h ▸ hg_A r c)
  have hg_d4_ge2 : ∀ r c, 2 ≤ d4of L (g r c) := fun r c => by
    have hsub : ({Af r, Bf c} : Finset Block13) ⊆ L.filter fun B => B.card = 4 ∧ g r c ∈ B := by
      intro B hB; simp only [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (hAf_mem r)).1).1, (mem_filter.mp (mem_filter.mp (hAf_mem r)).1).2, hg_A r c⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (hBf_mem c)).1).1, (mem_filter.mp (mem_filter.mp (hBf_mem c)).1).2, hg_B r c⟩
    have := card_le_card hsub; rw [card_pair (hAB_ne r c)] at this; exact this
  have hg_ne_u : ∀ r c, g r c ≠ u := fun r c h => by have := hg_d4_ge2 r c; rw [h, hu0] at this; omega
  have hg_ne_v0 : ∀ r c, g r c ≠ v0 := fun r c h => by have := hg_d4_ge2 r c; rw [h, hv0_0] at this; omega
  have ha_ne_u : a ≠ u := fun h => by rw [h, hu0] at ha3; omega
  have ha_ne_v0 : a ≠ v0 := fun h => by rw [h, hv0_0] at ha3; omega
  have hb_ne_u : b ≠ u := fun h => by rw [h, hu0] at hb3; omega
  have hb_ne_v0 : b ≠ v0 := fun h => by rw [h, hv0_0] at hb3; omega
  -- g is injective on Fin 3 × Fin 3!
  have hg_inj : ∀ r1 c1 r2 c2, g r1 c1 = g r2 c2 → r1 = r2 ∧ c1 = c2 := by
    intro r1 c1 r2 c2 heq
    have hr : r1 = r2 := by
      by_contra hne
      have hneA : Af r1 ≠ Af r2 := fun h => hne (hAf_inj h)
      have h1 := hlin (Af r1) (mem_filter.mp (mem_filter.mp (hAf_mem r1)).1).1
        (Af r2) (mem_filter.mp (mem_filter.mp (hAf_mem r2)).1).1 hneA
      have hsub : ({a, g r1 c1} : Finset (Fin 13)) ⊆ Af r1 ∩ Af r2 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨ha_Af r1, ha_Af r2⟩
        · exact mem_inter.mpr ⟨hg_A r1 c1, heq ▸ hg_A r2 c2⟩
      have := card_le_card hsub; rw [card_pair (hg_ne_a r1 c1).symm] at this; omega
    have hc : c1 = c2 := by
      by_contra hne
      have hneB : Bf c1 ≠ Bf c2 := fun h => hne (hBf_inj h)
      have h1 := hlin (Bf c1) (mem_filter.mp (mem_filter.mp (hBf_mem c1)).1).1
        (Bf c2) (mem_filter.mp (mem_filter.mp (hBf_mem c2)).1).1 hneB
      have hsub : ({b, g r1 c1} : Finset (Fin 13)) ⊆ Bf c1 ∩ Bf c2 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨hb_Bf c1, hb_Bf c2⟩
        · exact mem_inter.mpr ⟨hg_B r1 c1, heq ▸ hg_B r2 c2⟩
      have := card_le_card hsub; rw [card_pair (hg_ne_b r1 c1).symm] at this; omega
    exact ⟨hr, hc⟩
  -- Build the bijection e : Fin 13 ≃ Fin 13!
  let fn : Fin 13 → Fin 13 := fun k =>
    if h9 : k.1 < 9 then g ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩
    else if k.1 = 9 then a
    else if k.1 = 10 then b
    else if k.1 = 11 then u
    else v0
  have hfn_inj : Function.Injective fn := by
    intro x y hxy
    by_cases hx9 : x.1 < 9 <;> by_cases hy9 : y.1 < 9
    · simp only [fn, dif_pos hx9, dif_pos hy9] at hxy
      obtain ⟨hr, hc⟩ := hg_inj _ _ _ _ hxy
      have hr' : x.1 / 3 = y.1 / 3 := congrArg Fin.val hr
      have hc' : x.1 % 3 = y.1 % 3 := congrArg Fin.val hc
      exact Fin.ext (by omega)
    · simp only [fn, dif_pos hx9, dif_neg hy9] at hxy
      split_ifs at hxy
      · exact absurd hxy (hg_ne_a _ _)
      · exact absurd hxy (hg_ne_b _ _)
      · exact absurd hxy (hg_ne_u _ _)
      · exact absurd hxy (hg_ne_v0 _ _)
    · simp only [fn, dif_neg hx9, dif_pos hy9] at hxy
      split_ifs at hxy
      · exact absurd hxy.symm (hg_ne_a _ _)
      · exact absurd hxy.symm (hg_ne_b _ _)
      · exact absurd hxy.symm (hg_ne_u _ _)
      · exact absurd hxy.symm (hg_ne_v0 _ _)
    · simp only [fn, dif_neg hx9, dif_neg hy9] at hxy
      have hx_cases : x.1 = 9 ∨ x.1 = 10 ∨ x.1 = 11 ∨ x.1 = 12 := by omega
      have hy_cases : y.1 = 9 ∨ y.1 = 10 ∨ y.1 = 11 ∨ y.1 = 12 := by omega
      rcases hx_cases with hx | hx | hx | hx <;> rcases hy_cases with hy | hy | hy | hy <;>
        simp [hx, hy] at hxy <;>
        first | exact Fin.ext (by omega) | exact absurd hxy hab | exact absurd hxy.symm hab |
                exact absurd hxy ha_ne_u | exact absurd hxy.symm ha_ne_u |
                exact absurd hxy ha_ne_v0 | exact absurd hxy.symm ha_ne_v0 |
                exact absurd hxy hb_ne_u | exact absurd hxy.symm hb_ne_u |
                exact absurd hxy hb_ne_v0 | exact absurd hxy.symm hb_ne_v0 |
                exact absurd hxy huv | exact absurd hxy.symm huv
  let e : Fin 13 ≃ Fin 13 := Equiv.ofBijective fn ((Finite.injective_iff_bijective).mp hfn_inj)
  have he_eq : ∀ k : Fin 13, e k = fn k := fun _ => rfl
  have he_lt9 : ∀ k : Fin 13, (hk : k.1 < 9) → e k = g ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩ := fun k hk => by
    rw [he_eq]; simp only [fn, dif_pos hk]
  have he_9 : e 9 = a := by rw [he_eq]; dsimp only [fn]; rw [dif_neg (by decide)]; rfl
  have he_10 : e 10 = b := by rw [he_eq]; dsimp only [fn]; rw [dif_neg (by decide)]; rfl
  -- Check Af r = (stdA r).image e and Bf c = (stdB c).image e
  have hAf_img : ∀ r : Fin 3, Af r = (stdA r).image e := by
    intro r
    have hsub : (stdA r).image e ⊆ Af r := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      fin_cases r <;> simp only [stdA, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        mem_insert, mem_singleton] at hk <;>
        rcases hk with rfl | rfl | rfl | rfl
      · rw [he_lt9 0 (by decide)]; exact hg_A 0 0
      · rw [he_lt9 1 (by decide)]; exact hg_A 0 1
      · rw [he_lt9 2 (by decide)]; exact hg_A 0 2
      · rw [he_9]; exact ha_Af 0
      · rw [he_lt9 3 (by decide)]; exact hg_A 1 0
      · rw [he_lt9 4 (by decide)]; exact hg_A 1 1
      · rw [he_lt9 5 (by decide)]; exact hg_A 1 2
      · rw [he_9]; exact ha_Af 1
      · rw [he_lt9 6 (by decide)]; exact hg_A 2 0
      · rw [he_lt9 7 (by decide)]; exact hg_A 2 1
      · rw [he_lt9 8 (by decide)]; exact hg_A 2 2
      · rw [he_9]; exact ha_Af 2
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_image_of_injective _ e.injective]
    have hstd4 : (stdA r).card = 4 := by fin_cases r <;> decide
    rw [hstd4, (mem_filter.mp (mem_filter.mp (hAf_mem r)).1).2]
  have hBf_img : ∀ c : Fin 3, Bf c = (stdB c).image e := by
    intro c
    have hsub : (stdB c).image e ⊆ Bf c := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      fin_cases c <;> simp only [stdB, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        mem_insert, mem_singleton] at hk <;>
        rcases hk with rfl | rfl | rfl | rfl
      · rw [he_lt9 0 (by decide)]; exact hg_B 0 0
      · rw [he_lt9 3 (by decide)]; exact hg_B 1 0
      · rw [he_lt9 6 (by decide)]; exact hg_B 2 0
      · rw [he_10]; exact hb_Bf 0
      · rw [he_lt9 1 (by decide)]; exact hg_B 0 1
      · rw [he_lt9 4 (by decide)]; exact hg_B 1 1
      · rw [he_lt9 7 (by decide)]; exact hg_B 2 1
      · rw [he_10]; exact hb_Bf 1
      · rw [he_lt9 2 (by decide)]; exact hg_B 0 2
      · rw [he_lt9 5 (by decide)]; exact hg_B 1 2
      · rw [he_lt9 8 (by decide)]; exact hg_B 2 2
      · rw [he_10]; exact hb_Bf 2
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_image_of_injective _ e.injective]
    have hstd4 : (stdB c).card = 4 := by fin_cases c <;> decide
    rw [hstd4, (mem_filter.mp (mem_filter.mp (hBf_mem c)).1).2]
  refine ⟨e, ?_, ?_⟩
  · ext B
    rw [hL4_eq, mem_union, hLA_eq, hLB_eq]
    simp only [mem_insert, mem_singleton, stdL4, mem_image, mem_univ, true_and]
    constructor
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
      · exact ⟨stdA 0, ⟨⟨0, by omega⟩, by simp [stdL4Fn]⟩, (hAf_img 0).symm⟩
      · exact ⟨stdA 1, ⟨⟨1, by omega⟩, by simp [stdL4Fn]⟩, (hAf_img 1).symm⟩
      · exact ⟨stdA 2, ⟨⟨2, by omega⟩, by simp [stdL4Fn]⟩, (hAf_img 2).symm⟩
      · exact ⟨stdB 0, ⟨⟨3, by omega⟩, by simp [stdL4Fn]⟩, (hBf_img 0).symm⟩
      · exact ⟨stdB 1, ⟨⟨4, by omega⟩, by simp [stdL4Fn]⟩, (hBf_img 1).symm⟩
      · exact ⟨stdB 2, ⟨⟨5, by omega⟩, by simp [stdL4Fn]⟩, (hBf_img 2).symm⟩
    · rintro ⟨S, ⟨k, rfl⟩, rfl⟩
      fin_cases k
      · left; left; exact (hAf_img 0).symm
      · left; right; left; exact (hAf_img 1).symm
      · left; right; right; exact (hAf_img 2).symm
      · right; left; exact (hBf_img 0).symm
      · right; right; left; exact (hBf_img 1).symm
      · right; right; right; exact (hBf_img 2).symm
  · intro k
    rw [he_eq]
    by_cases hk9 : k.1 < 9
    · simp only [fn, dif_pos hk9, if_pos hk9]
      have hge := hg_d4_ge2 ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩
      have hle := hd4_le3 (g ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩)
      have hne3 : d4of L (g ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩) ≠ 3 := by
        intro h3
        have hm3' : g ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩ ∈ W3 := mem_filter.mpr ⟨mem_univ _, h3⟩
        rw [hW3_eq] at hm3'; simp only [mem_insert, mem_singleton] at hm3'
        rcases hm3' with h | h
        · exact hg_ne_a _ _ h
        · exact hg_ne_b _ _ h
      omega
    · simp only [fn, dif_neg hk9, if_neg hk9]
      by_cases h9 : k.1 = 9
      · simp only [h9, ↓reduceIte, show (9 : ℕ) < 11 by omega]; exact ha3
      · by_cases h10 : k.1 = 10
        · simp only [h10, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte, show (10 : ℕ) < 11 by omega]; exact hb3
        · by_cases h11 : k.1 = 11
          · simp only [h11, show (11 : ℕ) ≠ 9 by omega, show (11 : ℕ) ≠ 10 by omega,
              show ¬ ((11 : ℕ) < 11) by omega, ↓reduceIte]; exact hu0
          · have h12 : k.1 = 12 := by omega
            simp only [h12, show (12 : ℕ) ≠ 9 by omega, show (12 : ℕ) ≠ 10 by omega,
              show (12 : ℕ) ≠ 11 by omega, show ¬ ((12 : ℕ) < 11) by omega, ↓reduceIte]; exact hv0_0

end E19N46W02

open Finset
open E19H43Core

namespace E19N46W02

/-- Helper: `card_filter_add_not` (clean 3-line version). -/
lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  rw [← card_union_of_disjoint hd]; congr 1; ext x; simp only [mem_union, mem_filter]; by_cases h : p x <;> simp [h]

/-- Helper: every pair of distinct blocks in `stdL4` intersects. -/
lemma stdL4_all_inter : ∀ A ∈ stdL4, ∀ B ∈ stdL4, A ≠ B → (A ∩ B).Nonempty := by
  intro A hA B hB hne
  obtain ⟨i, _, rfl⟩ := mem_image.mp hA
  obtain ⟨j, _, rfl⟩ := mem_image.mp hB
  have hij : i ≠ j := fun h => hne (by rw [h])
  have hcheck : ∀ i j : Fin 6, i ≠ j → (stdL4Fn i ∩ stdL4Fn j).Nonempty := by decide
  exact hcheck i j hij

/-- Helper: `stdL4` has cardinality 6. -/
lemma stdL4_card : stdL4.card = 6 := by
  have hinj : Function.Injective stdL4Fn := by decide
  rw [stdL4, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

lemma stdA_mem_stdL4 (r : Fin 3) : stdA r ∈ stdL4 :=
  mem_image.mpr ⟨⟨r.1, by omega⟩, mem_univ _, by simp [stdL4Fn, r.2]⟩

lemma stdB_mem_stdL4 (c : Fin 3) : stdB c ∈ stdL4 :=
  mem_image.mpr ⟨⟨3 + c.1, by omega⟩, mem_univ _, by
    have h1 : ¬ (3 + c.1 < 3) := by omega
    simp only [stdL4Fn, dif_neg h1]
    congr 1; exact Fin.ext (by simp)⟩

lemma mem_stdA_of_lt9 (w : Fin 13) (hw : w.1 < 9) : w ∈ stdA ⟨w.1 / 3, by omega⟩ := by
  fin_cases w <;> first | (simp [stdA]; done) | (exfalso; simp at hw)

lemma mem_stdB_of_lt9 (w : Fin 13) (hw : w.1 < 9) : w ∈ stdB ⟨w.1 % 3, by omega⟩ := by
  fin_cases w <;> first | (simp [stdB]; done) | (exfalso; simp at hw)

lemma mem9_stdA (r : Fin 3) : (9 : Fin 13) ∈ stdA r := by
  fin_cases r <;> decide

lemma mem10_stdB (c : Fin 3) : (10 : Fin 13) ∈ stdB c := by
  fin_cases c <;> decide

lemma stdL4_no_11_12 : ∀ B0 ∈ stdL4, (11 : Fin 13) ∉ B0 ∧ (12 : Fin 13) ∉ B0 := by
  intro B0 hB0
  obtain ⟨i, _, rfl⟩ := mem_image.mp hB0
  have hcheck : ∀ i : Fin 6, (11 : Fin 13) ∉ stdL4Fn i ∧ (12 : Fin 13) ∉ stdL4Fn i := by decide
  exact hcheck i

/-- Helper: if `S` is linear with `stdL4` and contains `9` (or `10`), then `S` contains no vertex `< 9`. -/
lemma std_no_grid_of_mem9 {S : Block13} (hlin : ∀ B ∈ stdL4, (S ∩ B).card ≤ 1)
    (h9 : (9 : Fin 13) ∈ S) : ∀ w ∈ S, ¬ w.1 < 9 := by
  intro w hw hlt
  let r : Fin 3 := ⟨w.1 / 3, by omega⟩
  have h1 := hlin (stdA r) (stdA_mem_stdL4 r)
  have hne : w ≠ 9 := fun h => by rw [h] at hlt; simp at hlt
  have hsub : ({w, 9} : Block13) ⊆ S ∩ stdA r := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨hw, mem_stdA_of_lt9 z hlt⟩
    · exact mem_inter.mpr ⟨h9, mem9_stdA r⟩
  have := card_le_card hsub; rw [card_pair hne] at this; omega

lemma std_no_grid_of_mem10 {S : Block13} (hlin : ∀ B ∈ stdL4, (S ∩ B).card ≤ 1)
    (h10 : (10 : Fin 13) ∈ S) : ∀ w ∈ S, ¬ w.1 < 9 := by
  intro w hw hlt
  let c : Fin 3 := ⟨w.1 % 3, by omega⟩
  have h1 := hlin (stdB c) (stdB_mem_stdL4 c)
  have hne : w ≠ 10 := fun h => by rw [h] at hlt; simp at hlt
  have hsub : ({w, 10} : Block13) ⊆ S ∩ stdB c := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨hw, mem_stdB_of_lt9 z hlt⟩
    · exact mem_inter.mpr ⟨h10, mem10_stdB c⟩
  have := card_le_card hsub; rw [card_pair hne] at this; omega

/-- Helper: any 3-subset linear with `stdL4` avoiding both `11` and `12` lies in `{0..8}`. -/
lemma std3_no_W0_sub_grid_set {S : Block13} (hS3 : S.card = 3)
    (hlin : ∀ B ∈ stdL4, (S ∩ B).card ≤ 1)
    (h11 : (11 : Fin 13) ∉ S) (h12 : (12 : Fin 13) ∉ S) :
    ∀ w ∈ S, w.1 < 9 := by
  intro w hw
  by_contra hge
  have hw910 : w = 9 ∨ w = 10 := by
    have h1 : w ≠ 11 := fun h => h11 (h ▸ hw)
    have h2 : w ≠ 12 := fun h => h12 (h ▸ hw)
    have : w.1 = 9 ∨ w.1 = 10 := by omega
    rcases this with h | h; left; exact Fin.ext h; right; exact Fin.ext h
  have hnogrid : ∀ z ∈ S, ¬ z.1 < 9 := by
    rcases hw910 with rfl | rfl
    · exact std_no_grid_of_mem9 hlin hw
    · exact std_no_grid_of_mem10 hlin hw
  have hsub : S ⊆ {9, 10} := by
    intro z hz
    have h1 := hnogrid z hz
    have h2 : z ≠ 11 := fun h => h11 (h ▸ hz)
    have h3 : z ≠ 12 := fun h => h12 (h ▸ hz)
    simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
  have := card_le_card hsub; rw [hS3] at this; have h2 : ({9, 10} : Block13).card ≤ 2 := card_le_two; omega

/-- Helper: any 3-subset `S` linear with `stdL4` and disjoint from some `B4 ∈ stdL4`
    must contain `11` or `12`. -/
lemma std3_disj_L4_hits_W0_set {S : Block13} (hS3 : S.card = 3)
    (hlin : ∀ B ∈ stdL4, (S ∩ B).card ≤ 1)
    (hdisj : ∃ B ∈ stdL4, Disjoint S B) :
    (11 : Fin 13) ∈ S ∨ (12 : Fin 13) ∈ S := by
  by_contra hno
  push Not at hno
  have hgrid := std3_no_W0_sub_grid_set hS3 hlin hno.1 hno.2
  let rowFn : Fin 13 → Fin 3 := fun w => ⟨(w.1 / 3) % 3, by omega⟩
  let colFn : Fin 13 → Fin 3 := fun w => ⟨w.1 % 3, by omega⟩
  have hrow_eq : ∀ w : Fin 13, (hw : w.1 < 9) → rowFn w = ⟨w.1 / 3, by omega⟩ := fun w hw => Fin.ext (by dsimp only [rowFn]; omega)
  have hrow_inj : Set.InjOn rowFn S := by
    intro x hx y hy heq
    by_contra hne
    let r : Fin 3 := rowFn x
    have h1 := hlin (stdA r) (stdA_mem_stdL4 r)
    have hx9 := hgrid x hx
    have hy9 := hgrid y hy
    have hxr : (⟨x.1 / 3, by omega⟩ : Fin 3) = r := (hrow_eq x hx9).symm
    have hyr : (⟨y.1 / 3, by omega⟩ : Fin 3) = r := (hrow_eq y hy9).symm.trans heq.symm
    have hsub : ({x, y} : Block13) ⊆ S ∩ stdA r := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hx, hxr ▸ mem_stdA_of_lt9 z (hgrid z hx)⟩
      · exact mem_inter.mpr ⟨hy, hyr ▸ mem_stdA_of_lt9 z (hgrid z hy)⟩
    have := card_le_card hsub; rw [card_pair hne] at this; omega
  have hcol_inj : Set.InjOn colFn S := by
    intro x hx y hy heq
    by_contra hne
    let c : Fin 3 := colFn x
    have h1 := hlin (stdB c) (stdB_mem_stdL4 c)
    have hxc : (⟨x.1 % 3, by omega⟩ : Fin 3) = c := rfl
    have hyc : (⟨y.1 % 3, by omega⟩ : Fin 3) = c := heq.symm
    have hsub : ({x, y} : Block13) ⊆ S ∩ stdB c := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hx, hxc ▸ mem_stdB_of_lt9 z (hgrid z hx)⟩
      · exact mem_inter.mpr ⟨hy, hyc ▸ mem_stdB_of_lt9 z (hgrid z hy)⟩
    have := card_le_card hsub; rw [card_pair hne] at this; omega
  have hrow_surj : S.image rowFn = Finset.univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn hrow_inj, hS3]; decide)
  have hcol_surj : S.image colFn = Finset.univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn hcol_inj, hS3]; decide)
  obtain ⟨B, hB_std, hSB⟩ := hdisj
  obtain ⟨k, _, rfl⟩ := mem_image.mp hB_std
  dsimp only [stdL4Fn] at hSB
  split_ifs at hSB with hk
  · let r : Fin 3 := ⟨k.1, hk⟩
    have hr : r ∈ S.image rowFn := by rw [hrow_surj]; exact mem_univ _
    obtain ⟨w, hwS, hwr⟩ := mem_image.mp hr
    have hwA : w ∈ stdA r := by
      have hw9 := hgrid w hwS
      have heq' : (⟨w.1 / 3, by omega⟩ : Fin 3) = r := (hrow_eq w hw9).symm.trans hwr
      rw [← heq']; exact mem_stdA_of_lt9 w hw9
    exact Finset.disjoint_left.mp hSB hwS hwA
  · let c : Fin 3 := ⟨k.1 - 3, by omega⟩
    have hc : c ∈ S.image colFn := by rw [hcol_surj]; exact mem_univ _
    obtain ⟨w, hwS, hwc⟩ := mem_image.mp hc
    have hwB : w ∈ stdB c := by
      have heq' : (⟨w.1 % 3, by omega⟩ : Fin 3) = c := hwc
      rw [← heq']; exact mem_stdB_of_lt9 w (hgrid w hwS)
    exact Finset.disjoint_left.mp hSB hwS hwB

/-- Helper: any 3-subset `S` linear with `stdL4`, disjoint from some `B4 ∈ stdL4`,
    containing `a ∈ {11, 12}` and NOT containing the other `b ∈ {11, 12}`, has its other 2 vertices in `{0..8}`. -/
lemma std3_disj_L4_one_W0_sub_grid {S : Block13} (hS3 : S.card = 3)
    (hlin : ∀ B ∈ stdL4, (S ∩ B).card ≤ 1)
    (hdisj : ∃ B ∈ stdL4, Disjoint S B)
    {a b : Fin 13} (hab : ({a, b} : Block13) = {11, 12}) (hne : a ≠ b)
    (ha : a ∈ S) (hb : b ∉ S) :
    ∀ w ∈ S, w ≠ a → w.1 < 9 := by
  intro w hw hwa
  by_contra hge
  have hw910 : w = 9 ∨ w = 10 := by
    have hwb : w ≠ b := fun h => hb (h ▸ hw)
    have hnot1112 : w ≠ 11 ∧ w ≠ 12 := by
      have hsub := Finset.ext_iff.mp hab w
      constructor <;> intro h <;> {
        have hm : w ∈ ({a, b} : Block13) := hsub.mpr (by simp [h])
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl; exact hwa rfl; exact hwb rfl
      }
    have : w.1 = 9 ∨ w.1 = 10 := by omega
    rcases this with h | h; left; exact Fin.ext h; right; exact Fin.ext h
  have hnogrid : ∀ z ∈ S, ¬ z.1 < 9 := by
    rcases hw910 with rfl | rfl
    · exact std_no_grid_of_mem9 hlin hw
    · exact std_no_grid_of_mem10 hlin hw
  have hsub : S ⊆ {9, 10, a} := by
    intro z hz
    by_cases hza : z = a
    · subst hza; simp
    · have h1 := hnogrid z hz
      have hzb : z ≠ b := fun h => hb (h ▸ hz)
      have hnot1112 : z ≠ 11 ∧ z ≠ 12 := by
        have hsub' := Finset.ext_iff.mp hab z
        constructor <;> intro h <;> {
          have hm : z ∈ ({a, b} : Block13) := hsub'.mpr (by simp [h])
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl; exact hza rfl; exact hzb rfl
        }
      simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
  have hcard3 : ({9, 10, a} : Block13).card ≤ 3 := by
    exact (card_insert_le _ _).trans (by have := card_le_two (a := (10 : Fin 13)) (b := a); omega)
  have hSeq : S = {9, 10, a} := eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨B, hB_std, hSB⟩ := hdisj
  obtain ⟨k, _, rfl⟩ := mem_image.mp hB_std
  dsimp only [stdL4Fn] at hSB
  split_ifs at hSB with hk
  · exact Finset.disjoint_left.mp hSB (hSeq ▸ mem_insert_self 9 _) (mem9_stdA ⟨k.1, hk⟩)
  · exact Finset.disjoint_left.mp hSB (hSeq ▸ mem_insert_of_mem (mem_insert_self 10 _)) (mem10_stdB ⟨k.1 - 3, by omega⟩)

/-- Helper: image preserves linearity, disjointness, and cardinality. -/
lemma preimage_3block_props (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (e : Fin 13 ≃ Fin 13)
    (hL4_iso : L4of L = stdL4.image (fun B => B.image e))
    {T : Block13} (hT_L : T ∈ L) (hT3 : T.card = 3) :
    let S := T.image e.symm
    S.card = 3 ∧
    (∀ B ∈ stdL4, (S ∩ B).card ≤ 1) ∧
    (∀ B ∈ stdL4, Disjoint T (B.image e) ↔ Disjoint S B) := by
  intro S
  refine ⟨by rw [card_image_of_injective _ e.symm.injective, hT3], ?_, ?_⟩
  · intro B hB
    have hBe : B.image e ∈ L4of L := by rw [hL4_iso]; exact mem_image.mpr ⟨B, hB, rfl⟩
    have hBe_L : B.image e ∈ L := (mem_filter.mp hBe).1
    have hBe4 : (B.image e).card = 4 := (mem_filter.mp hBe).2
    have hne : T ≠ B.image e := fun h => by rw [h, hBe4] at hT3; omega
    have h1 := hlin T hT_L (B.image e) hBe_L hne
    have heq : (S ∩ B).image e = T ∩ B.image e := by
      ext y; simp only [S, mem_image, mem_inter]
      constructor
      · rintro ⟨x, ⟨⟨w, hwT, rfl⟩, hxB⟩, rfl⟩
        exact ⟨by simpa using hwT, ⟨e.symm w, hxB, by simp⟩⟩
      · rintro ⟨hyT, ⟨x, hxB, rfl⟩⟩
        exact ⟨x, ⟨⟨e x, hyT, by simp⟩, hxB⟩, rfl⟩
    rw [← card_image_of_injective (S ∩ B) e.injective, heq]; exact h1
  · intro B _
    simp only [S, Finset.disjoint_left, mem_image]
    constructor
    · intro hd x ⟨w, hwT, hwx⟩ hxB
      subst hwx; exact hd hwT ⟨e.symm w, hxB, by simp⟩
    · intro hd w hwT ⟨x, hxB, hxw⟩
      subst hxw; exact hd ⟨e x, hwT, by simp⟩ hxB

/-- **Lemma 2 (`w0_2_Uc_bounds`)**: Structural size bounds on `Uc c` for any proper 8-coloring
    of `L3` mapping `L4` into `{0..5}` in the `W0 = 2` config. -/
lemma w0_2_Uc_bounds (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L3of L).card ≤ 13)
    (e : Fin 13 ≃ Fin 13)
    (hL4_iso : L4of L = stdL4.image (fun B => B.image e))
    (c3 : ↑(L3of L) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_L4 : ∀ A : ↑(L3of L), A.1.card = 4 → (c3 A).1 < 6)
    (u v : Fin 13) (huv_set : ({u, v} : Finset (Fin 13)) = {e 11, e 12}) (huv : u ≠ v) :
    let Uc : Fin 8 → Block13 := fun c =>
      ((L3of L).attach.filter fun A => c3 A = c).biUnion fun A => A.1
    let b3cnt : Fin 8 → ℕ := fun c =>
      ((L3of L).attach.filter fun A => A.1.card = 3 ∧ c3 A = c).card
    (∀ c : Fin 8, c.1 < 6 → u ∉ Uc c → v ∉ Uc c → (Uc c).card = 4) ∧
    (∀ c : Fin 8, c.1 < 6 → (u ∉ Uc c ∨ v ∉ Uc c) → (Uc c).card ≤ 7) ∧
    (∀ c : Fin 8, 6 ≤ c.1 → (Uc c).card = 3 * b3cnt c) ∧
    (∀ c : Fin 8, 6 ≤ c.1 → u ∉ Uc c → v ∉ Uc c → b3cnt c ≤ 3) ∧
    (∀ c : Fin 8, 6 ≤ c.1 → (u ∉ Uc c ∨ v ∉ Uc c) → b3cnt c ≤ 4) ∧
    (Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ u ∈ Uc c ∧ v ∉ Uc c).card ≤ 4 ∧
    (Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ u ∉ Uc c ∧ v ∈ Uc c).card ≤ 4 ∧
    (∀ x ∈ ({u, v} : Finset (Fin 13)),
      (Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ x ∉ Uc c ∧ 5 ≤ (Uc c).card).card +
      2 * (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 2 ≤ b3cnt c).card ≤
      7 - d3of L x) := by
  intro Uc b3cnt
  have hL4_card : (L4of L).card = 6 := by
    rw [hL4_iso, card_image_of_injective _ (fun A B h => by
      ext x; have hx := Finset.ext_iff.mp h (e x); simpa [mem_image] using hx), stdL4_card]
  -- Every c < 6 contains a unique 4-block B4_c!
  have hL4_all_inter : ∀ A ∈ L4of L, ∀ B ∈ L4of L, A ≠ B → (A ∩ B).Nonempty := by
    intro A hA B hB hne
    rw [hL4_iso] at hA hB
    obtain ⟨A0, hA0, rfl⟩ := mem_image.mp hA
    obtain ⟨B0, hB0, rfl⟩ := mem_image.mp hB
    have hne0 : A0 ≠ B0 := fun h => hne (by rw [h])
    obtain ⟨x, hx⟩ := stdL4_all_inter A0 hA0 B0 hB0 hne0
    exact ⟨e x, mem_inter.mpr ⟨mem_image.mpr ⟨x, (mem_inter.mp hx).1, rfl⟩,
      mem_image.mpr ⟨x, (mem_inter.mp hx).2, rfl⟩⟩⟩
  let L4att := (L3of L).attach.filter fun A => A.1.card = 4
  have hL4att_card : L4att.card = 6 := by
    have : L4att.image Subtype.val = L4of L := by
      ext B; simp only [L4att, L4of, L3of, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨B', ⟨hB'L, _⟩, h4, rfl⟩; exact ⟨hB'L, h4⟩
      · rintro ⟨hBL, h4⟩; exact ⟨B, ⟨hBL, by omega⟩, h4, rfl⟩
    rw [← hL4_card, ← this, card_image_of_injective _ Subtype.val_injective]
  have hL4_inj : Set.InjOn c3 L4att := by
    intro A hA B hB heq
    by_contra hne
    have hA4 : A.1 ∈ L4of L := mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp hA).2⟩
    have hB4 : B.1 ∈ L4of L := mem_filter.mpr ⟨(mem_filter.mp B.2).1, (mem_filter.mp hB).2⟩
    have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    exact hc3 A B hne (hL4_all_inter A.1 hA4 B.1 hB4 hne1) heq
  have hL4_img_eq : L4att.image c3 = Finset.univ.filter fun c : Fin 8 => c.1 < 6 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hc
      exact mem_filter.mpr ⟨mem_univ _, hc3_L4 A (mem_filter.mp hA).2⟩
    · rw [card_image_of_injOn hL4_inj, hL4att_card]
      have : (Finset.univ.filter fun c : Fin 8 => c.1 < 6).card = 6 := by decide
      omega
  have hex_B4 : ∀ c : Fin 8, c.1 < 6 → ∃ A ∈ L4att, c3 A = c := by
    intro c hc
    have hmem : c ∈ L4att.image c3 := by rw [hL4_img_eq]; exact mem_filter.mpr ⟨mem_univ _, hc⟩
    exact mem_image.mp hmem
  -- Pairwise disjointness within any color class
  have hcol_pdisj : ∀ c : Fin 8, ∀ A ∈ (L3of L).attach.filter (fun A => c3 A = c),
      ∀ B ∈ (L3of L).attach.filter (fun A => c3 A = c), A ≠ B → Disjoint A.1 B.1 := by
    intro c A hA B hB hne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_e
    exact hc3 A B hne (Finset.nonempty_iff_ne_empty.mpr hne_e)
      ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  -- Card of Uc c = sum of block cards in color c!
  have hUc_sum : ∀ c : Fin 8, (Uc c).card =
      ∑ A ∈ (L3of L).attach.filter (fun A => c3 A = c), A.1.card := fun c => by
    exact card_biUnion (fun A hA B hB hne => hcol_pdisj c A hA B hB hne)
  -- Membership in {e 11, e 12} <-> membership in {u, v}
  have he11_uv : ∀ x : Fin 13, (x = e 11 ∨ x = e 12) ↔ (x = u ∨ x = v) := fun x => by
    have := Finset.ext_iff.mp huv_set x
    simpa [mem_insert, mem_singleton] using this.symm
  -- Any 3-block in a color c < 6 contains u or v!
  have h3_in_lt6_hits_uv : ∀ (c : Fin 8), c.1 < 6 → ∀ A : ↑(L3of L),
      A.1.card = 3 → c3 A = c → u ∈ A.1 ∨ v ∈ A.1 := by
    intro c hc A hA3 hAc
    obtain ⟨B4, hB4_att, hB4_c⟩ := hex_B4 c hc
    have hB4_mem : B4.1 ∈ L4of L := mem_filter.mpr ⟨(mem_filter.mp B4.2).1, (mem_filter.mp hB4_att).2⟩
    rw [hL4_iso] at hB4_mem
    obtain ⟨B0, hB0_std, hB0_eq⟩ := mem_image.mp hB4_mem
    have hne : A ≠ B4 := fun h => by rw [h] at hA3; have := (mem_filter.mp hB4_att).2; omega
    have hdisj : Disjoint A.1 (B0.image e) := by
      rw [hB0_eq]
      exact hcol_pdisj c A (mem_filter.mpr ⟨mem_attach _ _, hAc⟩)
        B4 (mem_filter.mpr ⟨mem_attach _ _, hB4_c⟩) hne
    obtain ⟨hS3, hSlin, hSdisj⟩ := preimage_3block_props L hlin e hL4_iso (mem_filter.mp A.2).1 hA3
    have hhits := std3_disj_L4_hits_W0_set hS3 hSlin ⟨B0, hB0_std, (hSdisj B0 hB0_std).mp hdisj⟩
    rcases hhits with h11 | h12
    · obtain ⟨w, hwA, hw11⟩ := mem_image.mp h11
      have hwe : w = e 11 := by rw [← hw11]; simp
      rcases (he11_uv w).mp (Or.inl hwe) with rfl | rfl
      · exact Or.inl hwA
      · exact Or.inr hwA
    · obtain ⟨w, hwA, hw12⟩ := mem_image.mp h12
      have hwe : w = e 12 := by rw [← hw12]; simp
      rcases (he11_uv w).mp (Or.inr hwe) with rfl | rfl
      · exact Or.inl hwA
      · exact Or.inr hwA
  -- Any 3-block in a color c < 6 containing ONLY ONE of {u, v} has its other 2 vertices in e '' {0..8}
  have h3_in_lt6_one_grid : ∀ (c : Fin 8), c.1 < 6 → ∀ A : ↑(L3of L),
      A.1.card = 3 → c3 A = c → ∀ x y : Fin 13,
      ({x, y} : Finset (Fin 13)) = {e 11, e 12} → x ≠ y →
      x ∈ A.1 → y ∉ A.1 → ∀ w ∈ A.1, w ≠ x → (e.symm w).1 < 9 := by
    intro c hc A hA3 hAc x y hxy_set hxy hxA hyA w hwA hwx
    obtain ⟨B4, hB4_att, hB4_c⟩ := hex_B4 c hc
    have hB4_mem : B4.1 ∈ L4of L := mem_filter.mpr ⟨(mem_filter.mp B4.2).1, (mem_filter.mp hB4_att).2⟩
    rw [hL4_iso] at hB4_mem
    obtain ⟨B0, hB0_std, hB0_eq⟩ := mem_image.mp hB4_mem
    have hne : A ≠ B4 := fun h => by rw [h] at hA3; have := (mem_filter.mp hB4_att).2; omega
    have hdisj : Disjoint A.1 (B0.image e) := by
      rw [hB0_eq]
      exact hcol_pdisj c A (mem_filter.mpr ⟨mem_attach _ _, hAc⟩)
        B4 (mem_filter.mpr ⟨mem_attach _ _, hB4_c⟩) hne
    obtain ⟨hS3, hSlin, hSdisj⟩ := preimage_3block_props L hlin e hL4_iso (mem_filter.mp A.2).1 hA3
    have hab_set : ({e.symm x, e.symm y} : Block13) = {11, 12} := by
      have : ({x, y} : Block13).image e.symm = ({e 11, e 12} : Block13).image e.symm := congrArg (image e.symm) hxy_set
      simpa using this
    exact std3_disj_L4_one_W0_sub_grid hS3 hSlin ⟨B0, hB0_std, (hSdisj B0 hB0_std).mp hdisj⟩
      hab_set (fun h => hxy (e.symm.injective h))
      (mem_image.mpr ⟨x, hxA, rfl⟩)
      (fun hyS => by obtain ⟨z, hzA, hzeq⟩ := mem_image.mp hyS; exact hyA (e.symm.injective hzeq ▸ hzA))
      (e.symm w) (mem_image.mpr ⟨w, hwA, rfl⟩) (fun h => hwx (e.symm.injective h))
  -- Every block in L3 has card 3 or 4
  have hL3_34 : ∀ A : ↑(L3of L), A.1.card = 3 ∨ A.1.card = 4 := fun A => by
    have h3 := (mem_filter.mp A.2).2
    have h4 := hb4 A.1 (mem_filter.mp A.2).1
    omega
  -- Prove claim 1: c < 6, u ∉ Uc c, v ∉ Uc c -> (Uc c).card = 4
  have hc1 : ∀ c : Fin 8, c.1 < 6 → u ∉ Uc c → v ∉ Uc c → (Uc c).card = 4 := by
    intro c hc hu hv
    obtain ⟨B4, hB4_att, hB4_c⟩ := hex_B4 c hc
    have hfc_eq : (L3of L).attach.filter (fun A => c3 A = c) = {B4} := by
      ext A; simp only [mem_filter, mem_attach, true_and, mem_singleton]
      constructor
      · intro hAc
        rcases hL3_34 A with h3 | h4
        · rcases h3_in_lt6_hits_uv c hc A h3 hAc with huA | hvA
          · exact absurd (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc⟩, huA⟩) hu
          · exact absurd (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc⟩, hvA⟩) hv
        · exact hL4_inj (mem_filter.mpr ⟨mem_attach _ _, h4⟩) hB4_att (hAc.trans hB4_c.symm)
      · rintro rfl; exact hB4_c
    rw [hUc_sum c, hfc_eq, sum_singleton]; exact (mem_filter.mp hB4_att).2
  -- Prove claim 2: c < 6, (u ∉ Uc c ∨ v ∉ Uc c) -> (Uc c).card ≤ 7
  have hc2 : ∀ c : Fin 8, c.1 < 6 → (u ∉ Uc c ∨ v ∉ Uc c) → (Uc c).card ≤ 7 := by
    intro c hc huv_not
    obtain ⟨B4, hB4_att, hB4_c⟩ := hex_B4 c hc
    let Fc := (L3of L).attach.filter fun A => c3 A = c
    let Fc3 := Fc.filter fun A => A.1.card = 3
    have hFc3_le1 : Fc3.card ≤ 1 := by
      refine card_le_one.mpr fun A hA B hB => ?_
      by_contra hne
      have hA_fc := (mem_filter.mp hA).1; have hB_fc := (mem_filter.mp hB).1
      have hA3 := (mem_filter.mp hA).2; have hB3 := (mem_filter.mp hB).2
      have hdisj := hcol_pdisj c A hA_fc B hB_fc hne
      rcases huv_not with hu | hv
      · have hvA : v ∈ A.1 := by
          rcases h3_in_lt6_hits_uv c hc A hA3 (mem_filter.mp hA_fc).2 with huA | hvA
          · exact absurd (mem_biUnion.mpr ⟨A, hA_fc, huA⟩) hu
          · exact hvA
        have hvB : v ∈ B.1 := by
          rcases h3_in_lt6_hits_uv c hc B hB3 (mem_filter.mp hB_fc).2 with huB | hvB
          · exact absurd (mem_biUnion.mpr ⟨B, hB_fc, huB⟩) hu
          · exact hvB
        exact Finset.disjoint_left.mp hdisj hvA hvB
      · have huA : u ∈ A.1 := by
          rcases h3_in_lt6_hits_uv c hc A hA3 (mem_filter.mp hA_fc).2 with huA | hvA
          · exact huA
          · exact absurd (mem_biUnion.mpr ⟨A, hA_fc, hvA⟩) hv
        have huB : u ∈ B.1 := by
          rcases h3_in_lt6_hits_uv c hc B hB3 (mem_filter.mp hB_fc).2 with huB | hvB
          · exact huB
          · exact absurd (mem_biUnion.mpr ⟨B, hB_fc, hvB⟩) hv
        exact Finset.disjoint_left.mp hdisj huA huB
    have hFc_sub : Fc ⊆ insert B4 Fc3 := by
      intro A hA
      rcases hL3_34 A with h3 | h4
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hA, h3⟩)
      · have heq := hL4_inj (mem_filter.mpr ⟨mem_attach _ _, h4⟩) hB4_att ((mem_filter.mp hA).2.trans hB4_c.symm)
        rw [heq]; exact mem_insert_self _ _
    rw [hUc_sum c]
    calc ∑ A ∈ Fc, A.1.card
      _ ≤ ∑ A ∈ insert B4 Fc3, A.1.card := sum_le_sum_of_subset hFc_sub
      _ ≤ B4.1.card + ∑ A ∈ Fc3, A.1.card := by
        by_cases hm : B4 ∈ Fc3
        · rw [insert_eq_of_mem hm]; omega
        · rw [sum_insert hm]
      _ = 4 + 3 * Fc3.card := by
        rw [(mem_filter.mp hB4_att).2]
        have : ∑ A ∈ Fc3, A.1.card = ∑ _A ∈ Fc3, 3 := sum_congr rfl fun A hA => (mem_filter.mp hA).2
        rw [this, sum_const, smul_eq_mul]; ring
      _ ≤ 7 := by omega
  -- Prove claim 3: c ≥ 6 -> (Uc c).card = 3 * b3cnt c
  have hc3_ge6 : ∀ c : Fin 8, 6 ≤ c.1 → (Uc c).card = 3 * b3cnt c := by
    intro c hc
    have heq : (L3of L).attach.filter (fun A => c3 A = c) =
        (L3of L).attach.filter (fun A => A.1.card = 3 ∧ c3 A = c) := by
      ext A; simp only [mem_filter, mem_attach, true_and]
      constructor
      · intro hAc
        rcases hL3_34 A with h3 | h4
        · exact ⟨h3, hAc⟩
        · have := hc3_L4 A h4; omega
      · exact And.right
    rw [hUc_sum c, heq]
    have : ∑ A ∈ (L3of L).attach.filter (fun A => A.1.card = 3 ∧ c3 A = c), A.1.card =
        ∑ _A ∈ (L3of L).attach.filter (fun A => A.1.card = 3 ∧ c3 A = c), 3 :=
      sum_congr rfl fun A hA => (mem_filter.mp hA).2.1
    rw [this, sum_const, smul_eq_mul]; dsimp only [b3cnt]; ring
  -- Prove claim 4: c ≥ 6, u ∉ Uc c, v ∉ Uc c -> b3cnt c ≤ 3
  have hc4_ge6 : ∀ c : Fin 8, 6 ≤ c.1 → u ∉ Uc c → v ∉ Uc c → b3cnt c ≤ 3 := by
    intro c hc hu hv
    have hsub : Uc c ⊆ Finset.univ.filter fun w : Fin 13 => (e.symm w).1 < 9 := by
      intro w hw
      obtain ⟨A, hA_fc, hwA⟩ := mem_biUnion.mp hw
      have hA3 : A.1.card = 3 := by
        rcases hL3_34 A with h3 | h4
        · exact h3
        · have := hc3_L4 A h4; have := (mem_filter.mp hA_fc).2; omega
      obtain ⟨hS3, hSlin, _⟩ := preimage_3block_props L hlin e hL4_iso (mem_filter.mp A.2).1 hA3
      have h11 : (11 : Fin 13) ∉ A.1.image e.symm := by
        intro h; obtain ⟨z, hzA, hz⟩ := mem_image.mp h
        have hze : z = e 11 := by rw [← hz]; simp
        rcases (he11_uv z).mp (Or.inl hze) with rfl | rfl
        · exact hu (mem_biUnion.mpr ⟨A, hA_fc, hzA⟩)
        · exact hv (mem_biUnion.mpr ⟨A, hA_fc, hzA⟩)
      have h12 : (12 : Fin 13) ∉ A.1.image e.symm := by
        intro h; obtain ⟨z, hzA, hz⟩ := mem_image.mp h
        have hze : z = e 12 := by rw [← hz]; simp
        rcases (he11_uv z).mp (Or.inr hze) with rfl | rfl
        · exact hu (mem_biUnion.mpr ⟨A, hA_fc, hzA⟩)
        · exact hv (mem_biUnion.mpr ⟨A, hA_fc, hzA⟩)
      exact mem_filter.mpr ⟨mem_univ _, std3_no_W0_sub_grid_set hS3 hSlin h11 h12
        (e.symm w) (mem_image.mpr ⟨w, hwA, rfl⟩)⟩
    have hcard9 : (Finset.univ.filter fun w : Fin 13 => (e.symm w).1 < 9).card = 9 := by
      have : (Finset.univ.filter fun w : Fin 13 => (e.symm w).1 < 9) =
          (Finset.univ.filter fun k : Fin 13 => k.1 < 9).image e := by
        ext w; simp only [mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun h => ⟨e.symm w, h, by simp⟩, by rintro ⟨k, hk, rfl⟩; simpa using hk⟩
      rw [this, card_image_of_injective _ e.injective]; decide
    have hle := card_le_card hsub; rw [hcard9, hc3_ge6 c hc] at hle; omega
  -- Prove claim 5: c ≥ 6, (u ∉ Uc c ∨ v ∉ Uc c) -> b3cnt c ≤ 4
  have hc5_ge6 : ∀ c : Fin 8, 6 ≤ c.1 → (u ∉ Uc c ∨ v ∉ Uc c) → b3cnt c ≤ 4 := by
    intro c hc huv_not
    have hle12 : (Uc c).card ≤ 12 := by
      rcases huv_not with hx | hx
      · have hsub : Uc c ⊆ Finset.univ.erase u := fun w hw => mem_erase.mpr ⟨fun h => hx (h ▸ hw), mem_univ _⟩
        have := card_le_card hsub; simp at this; exact this
      · have hsub : Uc c ⊆ Finset.univ.erase v := fun w hw => mem_erase.mpr ⟨fun h => hx (h ▸ hw), mem_univ _⟩
        have := card_le_card hsub; simp at this; exact this
    rw [hc3_ge6 c hc] at hle12; omega
  -- Helper for claims 6 & 7: n10 ≤ 4 and n01 ≤ 4
  have h_one_W0_le4 : ∀ x y : Fin 13, ({x, y} : Finset (Fin 13)) = {e 11, e 12} → x ≠ y →
      (Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ x ∈ Uc c ∧ y ∉ Uc c).card ≤ 4 := by
    intro x y hxy_set hxy
    let S := Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ x ∈ Uc c ∧ y ∉ Uc c
    -- For each c ∈ S, pick a 3-block A_c containing x (note x ∉ any 4-block since x ∈ W0!)
    have hx_not_L4 : ∀ B ∈ L4of L, x ∉ B := by
      intro B hB hxB
      rw [hL4_iso] at hB
      obtain ⟨B0, hB0, rfl⟩ := mem_image.mp hB
      obtain ⟨k, hk, hkx⟩ := mem_image.mp hxB
      have hx_cases : x = e 11 ∨ x = e 12 := by have := Finset.ext_iff.mp hxy_set x; simpa using this
      have hk11 : k = 11 ∨ k = 12 := by
        rcases hx_cases with h | h
        · left; exact e.injective (hkx.trans h)
        · right; exact e.injective (hkx.trans h)
      have hno := stdL4_no_11_12 B0 hB0
      rcases hk11 with rfl | rfl
      · exact hno.1 hk
      · exact hno.2 hk
    have hex_A : ∀ c ∈ S, ∃ A : ↑(L3of L), A.1.card = 3 ∧ c3 A = c ∧ x ∈ A.1 ∧ y ∉ A.1 := by
      intro c hc
      obtain ⟨_, hclt, hxUc, hyUc⟩ := mem_filter.mp hc
      obtain ⟨A, hA_fc, hxA⟩ := mem_biUnion.mp hxUc
      have hAc := (mem_filter.mp hA_fc).2
      have hA3 : A.1.card = 3 := by
        rcases hL3_34 A with h3 | h4
        · exact h3
        · exact absurd hxA (hx_not_L4 A.1 (mem_filter.mpr ⟨(mem_filter.mp A.2).1, h4⟩))
      exact ⟨A, hA3, hAc, hxA, fun hyA => hyUc (mem_biUnion.mpr ⟨A, hA_fc, hyA⟩)⟩
    choose fA hfA3 hfAc hfAx hfAy using hex_A
    let pairOf : ∀ c ∈ S, Block13 := fun c hc => (fA c hc).1.erase x
    have hdisj_p : ∀ c₁ (h₁ : c₁ ∈ S) c₂ (h₂ : c₂ ∈ S), c₁ ≠ c₂ → Disjoint (pairOf c₁ h₁) (pairOf c₂ h₂) := by
      intro c₁ h₁ c₂ h₂ hne
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hwx : w ≠ x := (mem_erase.mp hw1).1
      have hwA1 : w ∈ (fA c₁ h₁).1 := (mem_erase.mp hw1).2
      have hwA2 : w ∈ (fA c₂ h₂).1 := (mem_erase.mp hw2).2
      have hneA : (fA c₁ h₁).1 ≠ (fA c₂ h₂).1 := fun h => hne ((hfAc c₁ h₁).symm.trans (congrArg c3 (Subtype.ext h) |>.trans (hfAc c₂ h₂)))
      have hlin1 := hlin _ (mem_filter.mp (fA c₁ h₁).2).1 _ (mem_filter.mp (fA c₂ h₂).2).1 hneA
      have hsub : ({x, w} : Block13) ⊆ (fA c₁ h₁).1 ∩ (fA c₂ h₂).1 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨hfAx c₁ h₁, hfAx c₂ h₂⟩
        · exact mem_inter.mpr ⟨hwA1, hwA2⟩
      have := card_le_card hsub; rw [card_pair hwx.symm] at this; omega
    have hsub9 : (S.attach.biUnion fun c => pairOf c.1 c.2) ⊆
        Finset.univ.filter fun w : Fin 13 => (e.symm w).1 < 9 := by
      intro w hw
      obtain ⟨⟨c, hc⟩, _, hw_p⟩ := mem_biUnion.mp hw
      have hclt := (mem_filter.mp hc).2.1
      exact mem_filter.mpr ⟨mem_univ _, h3_in_lt6_one_grid c hclt (fA c hc) (hfA3 c hc) (hfAc c hc)
        x y hxy_set hxy (hfAx c hc) (hfAy c hc) w (mem_erase.mp hw_p).2 (mem_erase.mp hw_p).1⟩
    have hcard9 : (Finset.univ.filter fun w : Fin 13 => (e.symm w).1 < 9).card = 9 := by
      have : (Finset.univ.filter fun w : Fin 13 => (e.symm w).1 < 9) =
          (Finset.univ.filter fun k : Fin 13 => k.1 < 9).image e := by
        ext w; simp only [mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun h => ⟨e.symm w, h, by simp⟩, by rintro ⟨k, hk, rfl⟩; simpa using hk⟩
      rw [this, card_image_of_injective _ e.injective]; decide
    have hbi_card : (S.attach.biUnion fun c => pairOf c.1 c.2).card = 2 * S.card := by
      rw [card_biUnion (fun a _ b _ hne => hdisj_p a.1 a.2 b.1 b.2 (fun h => hne (Subtype.ext h)))]
      have : ∑ c ∈ S.attach, (pairOf c.1 c.2).card = ∑ _c ∈ S.attach, 2 :=
        sum_congr rfl fun c _ => by dsimp only [pairOf]; rw [card_erase_of_mem (hfAx c.1 c.2), hfA3 c.1 c.2]
      rw [this, sum_const, card_attach, smul_eq_mul]; ring
    have hle := card_le_card hsub9; rw [hbi_card, hcard9] at hle; change S.card ≤ 4; omega
  -- Claim 8: counting 3-blocks not containing x (for x ∈ {u, v})
  have hc8 : ∀ x ∈ ({u, v} : Finset (Fin 13)),
      (Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ x ∉ Uc c ∧ 5 ≤ (Uc c).card).card +
      2 * (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 2 ≤ b3cnt c).card ≤
      7 - d3of L x := by
    intro x hx
    -- Total 3-blocks in L3: n3 = |L3| - |L4| ≤ 13 - 6 = 7
    let L3only := L.filter fun b => b.card = 3
    have hn3_le7 : L3only.card ≤ 7 := by
      have hdisj : Disjoint L3only (L4of L) := by
        rw [Finset.disjoint_left]; intro b hb3 hb4'
        have := (mem_filter.mp hb3).2; have := (mem_filter.mp hb4').2; omega
      have hun : L3only ∪ L4of L = L3of L := by
        ext b; simp only [L3only, L4of, L3of, mem_union, mem_filter]
        constructor
        · rintro (⟨hL, h3⟩ | ⟨hL, h4⟩) <;> exact ⟨hL, by omega⟩
        · rintro ⟨hL, hge3⟩; have := hb4 b hL
          rcases (by omega : b.card = 3 ∨ b.card = 4) with h3 | h4
          · exact Or.inl ⟨hL, h3⟩
          · exact Or.inr ⟨hL, h4⟩
      have hsum : L3only.card + (L4of L).card = (L3of L).card := by
        rw [← card_union_of_disjoint hdisj, hun]
      rw [hL4_card] at hsum; omega
    -- Partition L3only into those containing x (card = d3of L x) and those avoiding x (card = n3 - d3of L x)
    let L3_nox := L3only.filter fun b => x ∉ b
    have hL3_nox_card : L3_nox.card + d3of L x = L3only.card := by
      have h1 : (L3only.filter fun b => x ∈ b).card = d3of L x := by
        congr 1; ext b; simp [L3only, and_assoc]
      have htot := card_filter_add_not L3only (fun b => x ∈ b)
      have h2 : (L3only.filter fun b => ¬ x ∈ b) = L3_nox := rfl
      rw [h1, h2] at htot; omega
    -- Count 3-blocks in colors avoiding x via sum over colors!
    let C1 := Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ x ∉ Uc c ∧ 5 ≤ (Uc c).card
    let C2 := Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 2 ≤ b3cnt c
    have hC12_disj : Disjoint C1 C2 := by
      rw [Finset.disjoint_left]; intro c h1 h2
      have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    -- Each c ∈ C1 has b3cnt c ≥ 1!
    have hC1_ge1 : ∀ c ∈ C1, 1 ≤ b3cnt c := by
      intro c hc
      obtain ⟨_, hclt, hxUc, hge5⟩ := mem_filter.mp hc
      by_contra h0
      have hb0 : b3cnt c = 0 := by omega
      -- Then no 3-block in color c, so only B4_c -> (Uc c).card = 4 < 5!
      obtain ⟨B4, hB4_att, hB4_c⟩ := hex_B4 c hclt
      have hfc_eq : (L3of L).attach.filter (fun A => c3 A = c) = {B4} := by
        ext A; simp only [mem_filter, mem_attach, true_and, mem_singleton]
        constructor
        · intro hAc
          rcases hL3_34 A with h3 | h4
          · have hpos : 0 < b3cnt c := card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, h3, hAc⟩⟩
            omega
          · exact hL4_inj (mem_filter.mpr ⟨mem_attach _ _, h4⟩) hB4_att (hAc.trans hB4_c.symm)
        · rintro rfl; exact hB4_c
      have hcard4 : (Uc c).card = 4 := by rw [hUc_sum c, hfc_eq, sum_singleton]; exact (mem_filter.mp hB4_att).2
      omega
    -- Sum of b3cnt c over C1 ∪ C2 ≤ L3_nox.card!
    have hsum_le : ∑ c ∈ C1 ∪ C2, b3cnt c ≤ L3_nox.card := by
      have hsub_bi : ((C1 ∪ C2).biUnion fun c =>
          ((L3of L).attach.filter fun A => A.1.card = 3 ∧ c3 A = c).image Subtype.val) ⊆ L3_nox := by
        intro B hB
        obtain ⟨c, hc, hB_im⟩ := mem_biUnion.mp hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB_im
        have hA3 := (mem_filter.mp hA).2.1
        have hAc := (mem_filter.mp hA).2.2
        have hxUc : x ∉ Uc c := by
          rcases mem_union.mp hc with h1 | h2
          · exact (mem_filter.mp h1).2.2.1
          · exact (mem_filter.mp h2).2.2.1
        have hxA : x ∉ A.1 := fun hxA' => hxUc (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc⟩, hxA'⟩)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA3⟩, hxA⟩
      have hpw : Set.PairwiseDisjoint (↑(C1 ∪ C2)) (fun c : Fin 8 =>
          ((L3of L).attach.filter fun A => A.1.card = 3 ∧ c3 A = c).image Subtype.val) := by
        intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro B h1 h2
        obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp h1
        obtain ⟨A₂, hA₂, hAeq⟩ := mem_image.mp h2
        have : A₁ = A₂ := Subtype.ext hAeq.symm
        subst this
        exact hne ((mem_filter.mp hA₁).2.2.symm.trans (mem_filter.mp hA₂).2.2)
      have hcard_eq : ((C1 ∪ C2).biUnion fun c =>
          ((L3of L).attach.filter fun A => A.1.card = 3 ∧ c3 A = c).image Subtype.val).card =
          ∑ c ∈ C1 ∪ C2, b3cnt c := by
        rw [card_biUnion hpw]
        exact sum_congr rfl fun c _ => card_image_of_injective _ Subtype.val_injective
      rw [← hcard_eq]; exact card_le_card hsub_bi
    have hlow : C1.card + 2 * C2.card ≤ ∑ c ∈ C1 ∪ C2, b3cnt c := by
      rw [sum_union hC12_disj]
      have h1 : C1.card ≤ ∑ c ∈ C1, b3cnt c := by
        calc C1.card = ∑ _c ∈ C1, 1 := by simp
          _ ≤ ∑ c ∈ C1, b3cnt c := sum_le_sum hC1_ge1
      have h2 : 2 * C2.card ≤ ∑ c ∈ C2, b3cnt c := by
        calc 2 * C2.card = ∑ _c ∈ C2, 2 := by rw [sum_const, smul_eq_mul]; ring
          _ ≤ ∑ c ∈ C2, b3cnt c := sum_le_sum fun c hc => (mem_filter.mp hc).2.2.2
      omega
    change C1.card + 2 * C2.card ≤ 7 - d3of L x
    omega
  refine ⟨hc1, hc2, hc3_ge6, hc4_ge6, hc5_ge6,
    h_one_W0_le4 u v huv_set huv,
    by convert h_one_W0_le4 v u (by rw [Finset.pair_comm]; exact huv_set) huv.symm using 2; ext c; simp; tauto,
    hc8⟩

/-- Helper: rank-cutoff cardinality on `Finset (Fin 8)` via `max'` induction. -/
lemma rank_cutoff_card (S : Finset (Fin 8)) (sk : ℕ) (hsk : sk ≤ S.card) :
    (S.filter fun t => sk ≤ (S.filter fun s => s.1 < t.1).card).card = S.card - sk := by
  induction hn : S.card generalizing S sk with
  | zero =>
    have hSe : S = ∅ := card_eq_zero.mp hn
    subst hSe; simp
  | succ n ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    let m := S.max' hne
    have hmS : m ∈ S := max'_mem S hne
    let S' := S.erase m
    have hS'_card : S'.card = n := by rw [card_erase_of_mem hmS, hn]; omega
    have hlt_m : ∀ s ∈ S', s.1 < m.1 := fun s hs => by
      have hsne : s ≠ m := (mem_erase.mp hs).1
      have hsle : s ≤ m := le_max' S s (mem_erase.mp hs).2
      exact Fin.lt_def.mp (lt_of_le_of_ne hsle hsne)
    have hfilt_S' : ∀ t ∈ S', (S.filter fun s => s.1 < t.1) = (S'.filter fun s => s.1 < t.1) := fun t ht => by
      ext s; simp only [S', mem_filter, mem_erase]
      constructor
      · intro ⟨hsS, hst⟩
        have hsm : s ≠ m := fun h => by subst h; have := hlt_m t ht; omega
        exact ⟨⟨hsm, hsS⟩, hst⟩
      · intro ⟨⟨_, hsS⟩, hst⟩; exact ⟨hsS, hst⟩
    have hfilt_m : (S.filter fun s => s.1 < m.1) = S' := by
      ext s; simp only [S', mem_filter, mem_erase]
      exact ⟨fun ⟨hsS, hsm⟩ => ⟨fun h => by subst h; omega, hsS⟩, fun hs => ⟨hs.2, hlt_m s (mem_erase.mpr hs)⟩⟩
    by_cases hsk_top : sk = n + 1
    · subst hsk_top
      have hemp : (S.filter fun t => n + 1 ≤ (S.filter fun s => s.1 < t.1).card) = ∅ := by
        ext t; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro htS hge
        have hsub : (S.filter fun s => s.1 < t.1) ⊆ S.erase t := fun s hs =>
          mem_erase.mpr ⟨fun h => by subst h; exact lt_irrefl _ (mem_filter.mp hs).2, (mem_filter.mp hs).1⟩
        have := card_le_card hsub; rw [card_erase_of_mem htS, hn] at this; omega
      rw [hemp, card_empty]; omega
    · have hsk_le_n : sk ≤ n := by omega
      have hheq : (S.filter fun t => sk ≤ (S.filter fun s => s.1 < t.1).card) =
          insert m (S'.filter fun t => sk ≤ (S'.filter fun s => s.1 < t.1).card) := by
        ext t; simp only [mem_filter, mem_insert]
        constructor
        · intro ⟨htS, hge⟩
          by_cases htm : t = m
          · exact Or.inl htm
          · right; have htS' : t ∈ S' := mem_erase.mpr ⟨htm, htS⟩
            rw [hfilt_S' t htS'] at hge; exact ⟨htS', hge⟩
        · rintro (rfl | ⟨htS', hge⟩)
          · exact ⟨hmS, by rw [hfilt_m, hS'_card]; exact hsk_le_n⟩
          · exact ⟨(mem_erase.mp htS').2, by rw [hfilt_S' t htS']; exact hge⟩
      have hm_not : m ∉ S'.filter fun t => sk ≤ (S'.filter fun s => s.1 < t.1).card := by simp [S']
      rw [hheq, card_insert_of_notMem hm_not, ih S' sk (by omega) hS'_card]; omega

/-- Helper: build `N0` along `ord` given schedules `schedU, schedV` and exact capacity bounds. -/
lemma w0_2_build_N0_from_sched (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c3 : ↑(L3of L) → Fin 8) (ord : Fin 8 ≃ Fin 8)
    (u v : Fin 13) (huv : u ≠ v)
    (schedU schedV : Finset (Fin 8))
    (hu_av : ∀ t ∈ schedU, u ∉ ((L3of L).attach.filter fun A => c3 A = ord t).biUnion fun A => A.1)
    (hv_av : ∀ t ∈ schedV, v ∉ ((L3of L).attach.filter fun A => c3 A = ord t).biUnion fun A => A.1)
    (hv_cap : ∀ t ∈ schedV,
      1 + (schedV.filter fun s => s.1 < t.1).card +
        (((L3of L).attach.filter fun A => c3 A = ord t).biUnion fun A => A.1).card ≤ d2of L v)
    (hu_cap : ∀ t ∈ schedU,
      (if v ∉ ((L3of L).attach.filter fun A => c3 A = ord t).biUnion fun A => A.1 then 2 else 1) +
        (schedU.filter fun s => s.1 < t.1).card +
        (((L3of L).attach.filter fun A => c3 A = ord t).biUnion fun A => A.1).card ≤ d2of L u) :
    ∃ F : Fin 8 → Finset Block13,
      (∀ c, F c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
      schedU.card ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e) ∩ Finset.univ.biUnion F).card ∧
      schedV.card ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion F).card := by
  let Uc : Fin 8 → Block13 := fun c =>
    ((L3of L).attach.filter fun A => c3 A = c).biUnion fun A => A.1
  have havail_lb : ∀ (x : Fin 13) (t : Fin 8), x ∉ Uc (ord t) →
      d2of L x - (Uc (ord t)).card ≤
      ((L.filter fun e => e.card = 2 ∧ x ∈ e).filter fun e =>
        ∀ A : ↑(L3of L), c3 A = ord t → Disjoint e A.1).card := fun x t hx => by
    have h1 := avail_L2_ge_sub_card L hlin x (Uc (ord t)) hx
    refine h1.trans (card_le_card fun e he => ?_)
    obtain ⟨heL, hdisj⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨heL, fun A hAc =>
      Disjoint.mono_right (subset_biUnion_of_mem (u := fun B : ↑(L3of L) => B.1)
        (mem_filter.mpr ⟨mem_attach _ _, hAc⟩)) hdisj⟩
  have hbuild : ∀ m : ℕ, m ≤ 8 →
      ∃ (F : Fin 8 → Finset Block13) (bonus_u : ℕ),
        bonus_u ≤ 1 ∧
        (bonus_u = 1 → ({u, v} : Block13) ∈ Finset.univ.biUnion F) ∧
        (∀ t : Fin 8, m ≤ t.1 → F (ord t) = ∅) ∧
        (∀ c, F c ⊆ L.filter fun e => e.card = 2) ∧
        (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
        ((L.filter fun e => e.card = 2 ∧ u ∈ e) ∩ Finset.univ.biUnion F).card =
          (schedU.filter fun s => s.1 < m).card + bonus_u ∧
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion F).card =
          (schedV.filter fun s => s.1 < m).card := by
    intro m hm
    induction m with
    | zero =>
      have hbiE : (Finset.univ.biUnion fun _ : Fin 8 => (∅ : Finset Block13)) = ∅ := by ext; simp
      refine ⟨fun _ => ∅, 0, by omega, fun h => by omega, fun _ _ => rfl, fun _ => empty_subset _,
        fun _ _ h => absurd h (notMem_empty _), fun _ _ h => absurd h (notMem_empty _),
        fun _ _ _ => disjoint_empty_left _, by simp [hbiE], by simp [hbiE]⟩
    | succ m ih =>
      obtain ⟨F, bu, hbu_le1, hbu_uv, hF_emp, hF_sub, hF_match, hF_disjB, hF_pdisj, hF_ucnt, hF_vcnt⟩ := ih (by omega)
      let t : Fin 8 := ⟨m, by omega⟩
      let L2 := L.filter fun e => e.card = 2
      let U_used := Finset.univ.biUnion F
      let Av : Fin 13 → Finset Block13 := fun x =>
        ((L.filter fun e => e.card = 2 ∧ x ∈ e).filter fun e =>
          ∀ A : ↑(L3of L), c3 A = ord t → Disjoint e A.1) \ U_used
      have hAv_sub_L2 : ∀ x, Av x ⊆ L2 := fun x e he => by
        have := (mem_filter.mp (mem_sdiff.mp he).1).1
        exact mem_filter.mpr ⟨(mem_filter.mp this).1, (mem_filter.mp this).2.1⟩
      have hAv_mem_x : ∀ x, ∀ e ∈ Av x, x ∈ e := fun x e he =>
        (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2.2
      have hAv_disjB : ∀ x, ∀ e ∈ Av x, ∀ A : ↑(L3of L), c3 A = ord t → Disjoint A.1 e := fun x e he A hA =>
        ((mem_filter.mp (mem_sdiff.mp he).1).2 A hA).symm
      have hAv_not_U : ∀ x, ∀ e ∈ Av x, e ∉ U_used := fun x e he => (mem_sdiff.mp he).2
      have hAv_card_u : t ∈ schedU → bu = 0 →
          (if v ∉ Uc (ord t) then 2 else 1) ≤ (Av u).card := fun htU hbu0 => by
        have h1 := havail_lb u t (hu_av t htU)
        have h2 := hu_cap t htU
        set S := (L.filter fun e => e.card = 2 ∧ u ∈ e).filter fun e =>
          ∀ A : ↑(L3of L), c3 A = ord t → Disjoint e A.1
        have hsp := card_sdiff_add_card_inter S U_used
        have hint_le : (S ∩ U_used).card ≤ ((L.filter fun e => e.card = 2 ∧ u ∈ e) ∩ U_used).card :=
          card_le_card (inter_subset_inter (filter_subset _ _) Subset.rfl)
        have hAv_eq : Av u = S \ U_used := rfl
        have ht1 : t.1 = m := rfl
        rw [hAv_eq]; dsimp only [Uc, U_used] at h1 h2 hsp hint_le ⊢
        rw [ht1] at h2; rw [hF_ucnt] at hint_le; omega
      have hAv_card_v : t ∈ schedV → 1 ≤ (Av v).card := fun htV => by
        have h1 := havail_lb v t (hv_av t htV)
        have h2 := hv_cap t htV
        set S := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e =>
          ∀ A : ↑(L3of L), c3 A = ord t → Disjoint e A.1
        have hsp := card_sdiff_add_card_inter S U_used
        have hint_le : (S ∩ U_used).card ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ U_used).card :=
          card_le_card (inter_subset_inter (filter_subset _ _) Subset.rfl)
        have hAv_eq : Av v = S \ U_used := rfl
        have ht1 : t.1 = m := rfl
        rw [hAv_eq]; dsimp only [Uc, U_used] at h1 h2 hsp hint_le ⊢
        rw [ht1] at h2; rw [hF_vcnt] at hint_le; omega
      have hstep : ∀ (Mt : Finset Block13) (bu' : ℕ),
          bu' ≤ 1 →
          (bu' = 1 → ({u, v} : Block13) ∈ U_used ∪ Mt) →
          Mt ⊆ L2 →
          (∀ e₁ ∈ Mt, ∀ e₂ ∈ Mt, e₁ ≠ e₂ → Disjoint e₁ e₂) →
          (∀ A : ↑(L3of L), c3 A = ord t → ∀ e ∈ Mt, Disjoint A.1 e) →
          Disjoint Mt U_used →
          (Mt.filter fun e => u ∈ e).card + bu = (if t ∈ schedU then 1 else 0) + bu' →
          (Mt.filter fun e => v ∈ e).card = (if t ∈ schedV then 1 else 0) →
          ∃ (F' : Fin 8 → Finset Block13) (bonus_u : ℕ),
            bonus_u ≤ 1 ∧
            (bonus_u = 1 → ({u, v} : Block13) ∈ Finset.univ.biUnion F') ∧
            (∀ s : Fin 8, m + 1 ≤ s.1 → F' (ord s) = ∅) ∧
            (∀ c, F' c ⊆ L2) ∧
            (∀ c, ∀ e₁ ∈ F' c, ∀ e₂ ∈ F' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
            (∀ A, ∀ e ∈ F' (c3 A), Disjoint A.1 e) ∧
            (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F' c₁) (F' c₂)) ∧
            ((L.filter fun e => e.card = 2 ∧ u ∈ e) ∩ Finset.univ.biUnion F').card =
              (schedU.filter fun s => s.1 < m + 1).card + bonus_u ∧
            ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion F').card =
              (schedV.filter fun s => s.1 < m + 1).card := by
        intro Mt bu' hbu'_le1 hbu'_uv hMt_sub hMt_match hMt_disjB hMt_disjU hMu_eq hMv_eq
        let F' : Fin 8 → Finset Block13 := fun c => if c = ord t then Mt else F c
        have hU'_eq : Finset.univ.biUnion F' = U_used ∪ Mt := by
          ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, U_used, F']
          constructor
          · rintro ⟨c, hc⟩; by_cases hct : c = ord t
            · rw [if_pos hct] at hc; exact Or.inr hc
            · rw [if_neg hct] at hc; exact Or.inl ⟨c, hc⟩
          · rintro (⟨c, hc⟩ | hMt)
            · refine ⟨c, ?_⟩; by_cases hct : c = ord t
              · rw [hct, hF_emp t le_rfl] at hc; exact absurd hc (notMem_empty _)
              · rwa [if_neg hct]
            · exact ⟨ord t, by rwa [if_pos rfl]⟩
        have hfilt_step : ∀ S : Finset (Fin 8), (S.filter fun s => s.1 < m + 1).card =
            (S.filter fun s => s.1 < m).card + if t ∈ S then 1 else 0 := fun S => by
          by_cases htS : t ∈ S
          · simp only [if_pos htS]
            have heq : (S.filter fun s => s.1 < m + 1) = insert t (S.filter fun s => s.1 < m) := by
              ext s; simp only [mem_filter, mem_insert, Fin.ext_iff]; constructor
              · intro ⟨hs, hlt⟩; by_cases h : s.1 = m; left; exact h; right; exact ⟨hs, by omega⟩
              · rintro (h | ⟨hs, hlt⟩); exact ⟨by rwa [show s = t from Fin.ext h], by simp only [t] at h; omega⟩; exact ⟨hs, by omega⟩
            rw [heq, card_insert_of_notMem (by simp [t])]
          · simp only [if_neg htS, add_zero]
            congr 1; ext s; simp only [mem_filter]; constructor
            · intro ⟨hs, hlt⟩; refine ⟨hs, ?_⟩
              have : s.1 ≠ m := fun h => htS (by rwa [show t = s from Fin.ext h.symm])
              omega
            · intro ⟨hs, hlt⟩; exact ⟨hs, by omega⟩
        have hcnt_step : ∀ x : Fin 13,
            ((L.filter fun e => e.card = 2 ∧ x ∈ e) ∩ (U_used ∪ Mt)).card =
            ((L.filter fun e => e.card = 2 ∧ x ∈ e) ∩ U_used).card + (Mt.filter fun e => x ∈ e).card := fun x => by
          have heq : (L.filter fun e => e.card = 2 ∧ x ∈ e) ∩ (U_used ∪ Mt) =
              ((L.filter fun e => e.card = 2 ∧ x ∈ e) ∩ U_used) ∪ (Mt.filter fun e => x ∈ e) := by
            ext e; simp only [mem_inter, mem_union, mem_filter]
            constructor
            · rintro ⟨⟨hL, h2, hx⟩, hU | hM⟩
              · exact Or.inl ⟨⟨hL, h2, hx⟩, hU⟩
              · exact Or.inr ⟨hM, hx⟩
            · rintro (⟨⟨hL, h2, hx⟩, hU⟩ | ⟨hM, hx⟩)
              · exact ⟨⟨hL, h2, hx⟩, Or.inl hU⟩
              · have hM2 := hMt_sub hM; exact ⟨⟨(mem_filter.mp hM2).1, (mem_filter.mp hM2).2, hx⟩, Or.inr hM⟩
          have hdisj : Disjoint ((L.filter fun e => e.card = 2 ∧ x ∈ e) ∩ U_used) (Mt.filter fun e => x ∈ e) :=
            Disjoint.mono inter_subset_right (filter_subset _ _) hMt_disjU.symm
          rw [heq, card_union_of_disjoint hdisj]
        refine ⟨F', bu', hbu'_le1, fun h => hU'_eq ▸ hbu'_uv h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs; have hne : ord s ≠ ord t := fun h => by have := ord.injective h; have : s.1 = m := congrArg Fin.val this; omega
          simp only [F', if_neg hne]; exact hF_emp s (by omega)
        · intro c; dsimp only [F']; split_ifs; exact hMt_sub; exact hF_sub c
        · intro c; dsimp only [F']; split_ifs; exact hMt_match; exact hF_match c
        · intro A e he; dsimp only [F'] at he; split_ifs at he with hAc
          · exact hMt_disjB A hAc e he
          · exact hF_disjB A e he
        · intro c₁ c₂ hne; dsimp only [F']; split_ifs with h1 h2
          · exact absurd (h1.trans h2.symm) hne
          · exact Disjoint.mono_right (subset_biUnion_of_mem F (mem_univ c₂)) hMt_disjU
          · exact (Disjoint.mono_right (subset_biUnion_of_mem F (mem_univ c₁)) hMt_disjU).symm
          · exact hF_pdisj c₁ c₂ hne
        · rw [hU'_eq, hcnt_step u, hF_ucnt, hfilt_step schedU]; omega
        · rw [hU'_eq, hcnt_step v, hF_vcnt, hfilt_step schedV]; omega
      have hcard1 : ∀ (e : Block13) (x : Fin 13), (({e} : Finset Block13).filter fun a => x ∈ a).card = if x ∈ e then 1 else 0 := fun e x => by
        by_cases h : x ∈ e <;> simp [Finset.filter_singleton, h]
      have hcard2 : ∀ (e1 e2 : Block13) (x : Fin 13), e1 ≠ e2 →
          (({e1, e2} : Finset Block13).filter fun a => x ∈ a).card =
          (if x ∈ e1 then 1 else 0) + (if x ∈ e2 then 1 else 0) := fun e1 e2 x hne => by
        by_cases h1 : x ∈ e1 <;> by_cases h2 : x ∈ e2 <;> simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, hne]
      by_cases htU : t ∈ schedU <;> by_cases htV : t ∈ schedV
      · have hAvV_pos : 0 < (Av v).card := by have := hAv_card_v htV; omega
        by_cases hbu0 : bu = 0
        · have hv_not : v ∉ Uc (ord t) := hv_av t htV
          have hAvU_ge2 : 2 ≤ (Av u).card := by have := hAv_card_u htU hbu0; simp only [if_pos hv_not] at this; exact this
          by_cases huv_av : ({u, v} : Block13) ∈ Av v
          · refine hstep {{u, v}} 0 (by omega) (fun h => by omega)
              (by intro e he; rw [mem_singleton.mp he]; exact hAv_sub_L2 v huv_av)
              (fun e₁ h₁ e₂ h₂ hne => absurd ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm) hne)
              (fun A hA e he => hAv_disjB v e (mem_singleton.mp he ▸ huv_av) A hA)
              (by rw [Finset.disjoint_singleton_left]; exact hAv_not_U v _ huv_av)
              (by rw [hcard1]; simp [htU, hbu0]) (by rw [hcard1]; simp [htV])
          · obtain ⟨e1, he1⟩ := card_pos.mp hAvV_pos
            have he1_card : e1.card = 2 := (mem_filter.mp (hAv_sub_L2 v he1)).2
            have hv_e1 : v ∈ e1 := hAv_mem_x v e1 he1
            obtain ⟨y, hyv, he1_eq⟩ : ∃ y, y ≠ v ∧ e1 = {v, y} := by
              obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp he1_card
              rw [heq] at hv_e1; simp only [mem_insert, mem_singleton] at hv_e1
              rcases hv_e1 with rfl | rfl; exact ⟨b, hab.symm, heq⟩; exact ⟨a, hab, by rw [heq, Finset.pair_comm]⟩
            have hyu : y ≠ u := fun h => by subst h; apply huv_av; convert he1 using 1; rw [he1_eq, Finset.pair_comm]
            have hu_not_e1 : u ∉ e1 := by rw [he1_eq]; simp [huv, hyu.symm]
            have huv_not_u : ({u, v} : Block13) ∉ Av u := by
              intro hmem; apply huv_av
              refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hAv_sub_L2 u hmem)).1,
                (mem_filter.mp (hAv_sub_L2 u hmem)).2, mem_insert_of_mem (mem_singleton_self _)⟩,
                fun A hA => (hAv_disjB u _ hmem A hA).symm⟩, hAv_not_U u _ hmem⟩
            have hbad_sub : ((Av u).filter fun e => ¬ Disjoint e e1) ⊆ {{u, y}} := by
              intro e he; obtain ⟨he_av, hnd⟩ := mem_filter.mp he
              have he2 : e.card = 2 := (mem_filter.mp (hAv_sub_L2 u he_av)).2
              have hu_e : u ∈ e := hAv_mem_x u e he_av
              obtain ⟨z, hzu, he_eq⟩ : ∃ z, z ≠ u ∧ e = {u, z} := by
                obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp he2
                rw [heq] at hu_e; simp only [mem_insert, mem_singleton] at hu_e
                rcases hu_e with rfl | rfl; exact ⟨b, hab.symm, heq⟩; exact ⟨a, hab, by rw [heq, Finset.pair_comm]⟩
              rw [Finset.not_disjoint_iff] at hnd; obtain ⟨w, hwe, hwe1⟩ := hnd
              rw [he1_eq] at hwe1; simp only [mem_insert, mem_singleton] at hwe1
              rw [he_eq] at hwe; simp only [mem_insert, mem_singleton] at hwe
              rcases hwe1 with rfl | rfl
              · rcases hwe with h | h; exact absurd h huv.symm; subst h; exact absurd (he_eq ▸ he_av) huv_not_u
              · rcases hwe with h | h; exact absurd h hyu; subst h; rw [mem_singleton]; exact he_eq
            have hgood_pos : 0 < ((Av u).filter fun e => Disjoint e e1).card := by
              have htot := card_filter_add_not (Av u) (fun e => Disjoint e e1)
              have hle1 := card_le_card hbad_sub; simp at hle1; omega
            obtain ⟨e2, he2_f⟩ := card_pos.mp hgood_pos
            have he2 : e2 ∈ Av u := (mem_filter.mp he2_f).1
            have he12_disj : Disjoint e2 e1 := (mem_filter.mp he2_f).2
            have hv_not_e2 : v ∉ e2 := fun hv2 => Finset.disjoint_left.mp he12_disj hv2 hv_e1
            have hu_e2 : u ∈ e2 := hAv_mem_x u e2 he2
            have he12_ne : e1 ≠ e2 := fun h => hu_not_e1 (h ▸ hu_e2)
            refine hstep {e1, e2} 0 (by omega) (fun h => by omega)
              (by intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl; exact hAv_sub_L2 v he1; exact hAv_sub_L2 u he2)
              (fun a ha b hb hne => by
                simp only [mem_insert, mem_singleton] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · exact absurd rfl hne
                · exact he12_disj.symm
                · exact he12_disj
                · exact absurd rfl hne)
              (fun A hA e he => by
                simp only [mem_insert, mem_singleton] at he; rcases he with h | h
                · rw [h]; exact hAv_disjB v e1 he1 A hA
                · rw [h]; exact hAv_disjB u e2 he2 A hA)
              (by rw [Finset.disjoint_left]; intro e he; simp only [mem_insert, mem_singleton] at he
                  rcases he with h | h; rw [h]; exact hAv_not_U v e1 he1; rw [h]; exact hAv_not_U u e2 he2)
              (by rw [hcard2 _ _ _ he12_ne]; simp [htU, hbu0, hu_not_e1, hu_e2])
              (by rw [hcard2 _ _ _ he12_ne]; simp [htV, hv_e1, hv_not_e2])
        · have hbu1 : bu = 1 := by omega
          obtain ⟨e1, he1⟩ := card_pos.mp hAvV_pos
          have hu_not_e1 : u ∉ e1 := by
            intro hue1
            have he1_eq : e1 = {u, v} := by
              have hsub : ({u, v} : Block13) ⊆ e1 := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with h | h; rw [h]; exact hue1; rw [h]; exact hAv_mem_x v e1 he1
              exact (eq_of_subset_of_card_le hsub (by rw [(mem_filter.mp (hAv_sub_L2 v he1)).2, card_pair huv])).symm
            exact hAv_not_U v e1 he1 (he1_eq ▸ hbu_uv hbu1)
          refine hstep {e1} 0 (by omega) (fun h => by omega)
            (by intro e he; rw [mem_singleton.mp he]; exact hAv_sub_L2 v he1)
            (fun e₁ h₁ e₂ h₂ hne => absurd ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm) hne)
            (fun A hA e he => hAv_disjB v e (mem_singleton.mp he ▸ he1) A hA)
            (by rw [Finset.disjoint_singleton_left]; exact hAv_not_U v e1 he1)
            (by rw [hcard1]; simp [htU, hbu1, hu_not_e1]) (by rw [hcard1]; simp [htV, hAv_mem_x v e1 he1])
      · by_cases hbu0 : bu = 0
        · by_cases hv_not : v ∉ Uc (ord t)
          · have hAvU_ge2 : 2 ≤ (Av u).card := by have := hAv_card_u htU hbu0; simp only [if_pos hv_not] at this; exact this
            have hgood_pos : 0 < ((Av u).erase {u, v}).card := by
              by_cases hmem : ({u, v} : Block13) ∈ Av u
              · rw [card_erase_of_mem hmem]; omega
              · rw [erase_eq_of_notMem hmem]; omega
            obtain ⟨e2, he2_er⟩ := card_pos.mp hgood_pos
            have he2_ne : e2 ≠ {u, v} := (mem_erase.mp he2_er).1
            have he2 : e2 ∈ Av u := (mem_erase.mp he2_er).2
            have hv_not_e2 : v ∉ e2 := by
              intro hve2
              have hsub : ({u, v} : Block13) ⊆ e2 := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with h | h; rw [h]; exact hAv_mem_x u e2 he2; rw [h]; exact hve2
              exact he2_ne (eq_of_subset_of_card_le hsub (by rw [(mem_filter.mp (hAv_sub_L2 u he2)).2, card_pair huv])).symm
            refine hstep {e2} 0 (by omega) (fun h => by omega)
              (by intro e he; rw [mem_singleton.mp he]; exact hAv_sub_L2 u he2)
              (fun e₁ h₁ e₂ h₂ hne => absurd ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm) hne)
              (fun A hA e he => hAv_disjB u e (mem_singleton.mp he ▸ he2) A hA)
              (by rw [Finset.disjoint_singleton_left]; exact hAv_not_U u e2 he2)
              (by rw [hcard1]; simp [htU, hbu0, hAv_mem_x u e2 he2]) (by rw [hcard1]; simp [htV, hv_not_e2])
          · push Not at hv_not
            have hAvU_pos : 0 < (Av u).card := by have := hAv_card_u htU hbu0; simp only [if_neg (not_not.mpr hv_not)] at this; omega
            obtain ⟨e2, he2⟩ := card_pos.mp hAvU_pos
            have hv_not_e2 : v ∉ e2 := by
              intro hve2
              obtain ⟨A, hA_fc, hvA⟩ := mem_biUnion.mp hv_not
              exact Finset.disjoint_left.mp (hAv_disjB u e2 he2 A (mem_filter.mp hA_fc).2) hvA hve2
            refine hstep {e2} 0 (by omega) (fun h => by omega)
              (by intro e he; rw [mem_singleton.mp he]; exact hAv_sub_L2 u he2)
              (fun e₁ h₁ e₂ h₂ hne => absurd ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm) hne)
              (fun A hA e he => hAv_disjB u e (mem_singleton.mp he ▸ he2) A hA)
              (by rw [Finset.disjoint_singleton_left]; exact hAv_not_U u e2 he2)
              (by rw [hcard1]; simp [htU, hbu0, hAv_mem_x u e2 he2]) (by rw [hcard1]; simp [htV, hv_not_e2])
        · have hbu1 : bu = 1 := by omega
          refine hstep ∅ 0 (by omega) (fun h => by omega) (empty_subset _)
            (fun _ h => absurd h (notMem_empty _)) (fun _ _ _ h => absurd h (notMem_empty _))
            (disjoint_empty_left _) (by simp [htU, hbu1]) (by simp [htV])
      · have hAvV_pos : 0 < (Av v).card := by have := hAv_card_v htV; omega
        obtain ⟨e1, he1⟩ := card_pos.mp hAvV_pos
        by_cases hue1 : u ∈ e1
        · have he1_eq : e1 = {u, v} := by
            have hsub : ({u, v} : Block13) ⊆ e1 := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with h | h; rw [h]; exact hue1; rw [h]; exact hAv_mem_x v e1 he1
            exact (eq_of_subset_of_card_le hsub (by rw [(mem_filter.mp (hAv_sub_L2 v he1)).2, card_pair huv])).symm
          have hbu0 : bu = 0 := by
            by_contra hne; have hbu1 : bu = 1 := by omega
            exact hAv_not_U v e1 he1 (he1_eq ▸ hbu_uv hbu1)
          refine hstep {e1} 1 (by omega) (fun _ => mem_union_right _ (he1_eq ▸ mem_singleton_self e1))
            (by intro e he; rw [mem_singleton.mp he]; exact hAv_sub_L2 v he1)
            (fun e₁ h₁ e₂ h₂ hne => absurd ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm) hne)
            (fun A hA e he => hAv_disjB v e (mem_singleton.mp he ▸ he1) A hA)
            (by rw [Finset.disjoint_singleton_left]; exact hAv_not_U v e1 he1)
            (by rw [hcard1]; simp [htU, hbu0, hue1]) (by rw [hcard1]; simp [htV, hAv_mem_x v e1 he1])
        · refine hstep {e1} bu hbu_le1 (fun h => mem_union_left _ (hbu_uv h))
            (by intro e he; rw [mem_singleton.mp he]; exact hAv_sub_L2 v he1)
            (fun e₁ h₁ e₂ h₂ hne => absurd ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm) hne)
            (fun A hA e he => hAv_disjB v e (mem_singleton.mp he ▸ he1) A hA)
            (by rw [Finset.disjoint_singleton_left]; exact hAv_not_U v e1 he1)
            (by rw [hcard1]; simp [htU, hue1]) (by rw [hcard1]; simp [htV, hAv_mem_x v e1 he1])
      · refine hstep ∅ bu hbu_le1 (fun h => mem_union_left _ (hbu_uv h))
          (empty_subset _) (fun _ h => absurd h (notMem_empty _))
          (fun _ _ _ h => absurd h (notMem_empty _)) (disjoint_empty_left _)
          (by simp [htU]) (by simp [htV])
  obtain ⟨F, bu, _, _, _, hF_sub, hF_match, hF_disjB, hF_pdisj, hF_ucnt, hF_vcnt⟩ := hbuild 8 le_rfl
  have hf8 : ∀ S : Finset (Fin 8), (S.filter fun s => s.1 < 8) = S := fun S => by
    ext s; simp only [mem_filter, and_iff_left_iff_imp]; intro _; exact s.2
  rw [hf8 schedU] at hF_ucnt; rw [hf8 schedV] at hF_vcnt
  exact ⟨F, hF_sub, hF_match, hF_disjB, hF_pdisj, by omega, by omega⟩

set_option maxHeartbeats 800000 in
/-- **Lemma 3 (`w0_2_precover_uv`)**: Pure analytic greedy precover for `P = {u, v}` at `k = 8`. -/
lemma w0_2_precover_uv (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L3of L).card ≤ 13)
    (e : Fin 13 ≃ Fin 13)
    (hL4_iso : L4of L = stdL4.image (fun B => B.image e))
    (hd4_iso : ∀ v : Fin 13, d4of L (e v) = if v.1 < 9 then 2 else if v.1 < 11 then 3 else 0)
    (c3 : ↑(L3of L) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_L4 : ∀ A : ↑(L3of L), A.1.card = 4 → (c3 A).1 < 6)
    (u v : Fin 13) (huv_set : ({u, v} : Finset (Fin 13)) = {e 11, e 12}) (huv : u ≠ v)
    (hdu_le_dv : d3of L u ≤ d3of L v) :
    ∃ N0 : Fin 8 → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A, ∀ e ∈ N0 (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N0).card ≤ 5 ∧
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 4 := by
  let Uc : Fin 8 → Block13 := fun c =>
    ((L3of L).attach.filter fun A => c3 A = c).biUnion fun A => A.1
  let b3cnt : Fin 8 → ℕ := fun c =>
    ((L3of L).attach.filter fun A => A.1.card = 3 ∧ c3 A = c).card
  obtain ⟨hc1, hc2, hc3_ge6, hc4_ge6, hc5_ge6, hn10_le4, hn01_le4, hc8⟩ :=
    w0_2_Uc_bounds L hlin hb4 hL3_le13 e hL4_iso c3 hc3 hc3_L4 u v huv_set huv
  change ∀ c : Fin 8, c.1 < 6 → u ∉ Uc c → v ∉ Uc c → (Uc c).card = 4 at hc1
  change ∀ c : Fin 8, c.1 < 6 → (u ∉ Uc c ∨ v ∉ Uc c) → (Uc c).card ≤ 7 at hc2
  change ∀ c : Fin 8, 6 ≤ c.1 → (Uc c).card = 3 * b3cnt c at hc3_ge6
  change ∀ c : Fin 8, 6 ≤ c.1 → u ∉ Uc c → v ∉ Uc c → b3cnt c ≤ 3 at hc4_ge6
  change ∀ c : Fin 8, 6 ≤ c.1 → (u ∉ Uc c ∨ v ∉ Uc c) → b3cnt c ≤ 4 at hc5_ge6
  change (Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ u ∈ Uc c ∧ v ∉ Uc c).card ≤ 4 at hn10_le4
  change (Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ u ∉ Uc c ∧ v ∈ Uc c).card ≤ 4 at hn01_le4
  change ∀ x ∈ ({u, v} : Finset (Fin 13)),
    (Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ x ∉ Uc c ∧ 5 ≤ (Uc c).card).card +
    2 * (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 2 ≤ b3cnt c).card ≤ 7 - d3of L x at hc8
  have hu_d4 : d4of L u = 0 := by
    have : u = e 11 ∨ u = e 12 := by have := Finset.ext_iff.mp huv_set u; simpa using this
    rcases this with rfl | rfl <;> simp [hd4_iso]
  have hv_d4 : d4of L v = 0 := by
    have : v = e 11 ∨ v = e 12 := by have := Finset.ext_iff.mp huv_set v; simpa using this
    rcases this with rfl | rfl <;> simp [hd4_iso]
  have hu_12 : d2of L u + 2 * d3of L u = 12 := by
    have h12 : d2of L u + 3 * d4of L u + 2 * d3of L u = 12 := by convert deg_eq_12_gen L hsize hlin hcov hb4 u
    omega
  have hv_12 : d2of L v + 2 * d3of L v = 12 := by
    have h12 : d2of L v + 3 * d4of L v + 2 * d3of L v = 12 := by convert deg_eq_12_gen L hsize hlin hcov hb4 v
    omega
  -- Count colors containing x (for x ∈ {u, v}) equals d3of L x!
  have hcol_cnt_x : ∀ x ∈ ({u, v} : Finset (Fin 13)),
      (Finset.univ.filter fun c : Fin 8 => x ∈ Uc c).card = d3of L x := by
    intro x hx
    have hx_d4 : d4of L x = 0 := by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    let L3x := (L3of L).attach.filter fun A => x ∈ A.1
    have hL3x_card : L3x.card = d3of L x := by
      have : L3x.image Subtype.val = L.filter fun b => b.card = 3 ∧ x ∈ b := by
        ext b; simp only [L3x, L3of, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨b', ⟨hL, hge3⟩, hxb, rfl⟩
          have hb4' := hb4 b' hL
          have hne4 : b'.card ≠ 4 := fun h4 => by
            have : 0 < d4of L x := card_pos.mpr ⟨b', mem_filter.mpr ⟨hL, h4, hxb⟩⟩
            omega
          exact ⟨hL, by omega, hxb⟩
        · rintro ⟨hL, h3, hxb⟩; exact ⟨b, ⟨hL, by omega⟩, hxb, rfl⟩
      rw [← card_image_of_injective L3x Subtype.val_injective, this]
    have hL3x_inj : Set.InjOn c3 L3x := fun A hA B hB heq => by
      by_contra hne
      exact hc3 A B hne ⟨x, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ heq
    have hL3x_img : L3x.image c3 = Finset.univ.filter fun c : Fin 8 => x ∈ Uc c := by
      ext c; simp only [mem_image, L3x, mem_filter, mem_attach, true_and, mem_univ, Uc, mem_biUnion]
      constructor
      · rintro ⟨A, hxA, rfl⟩; exact ⟨A, rfl, hxA⟩
      · rintro ⟨A, hAc, hxA⟩; exact ⟨A, hxA, hAc⟩
    rw [← hL3x_img, card_image_of_injOn hL3x_inj, hL3x_card]
  have hcol_u : (Finset.univ.filter fun c : Fin 8 => u ∈ Uc c).card = d3of L u := hcol_cnt_x u (mem_insert_self _ _)
  have hcol_v : (Finset.univ.filter fun c : Fin 8 => v ∈ Uc c).card = d3of L v := hcol_cnt_x v (mem_insert_of_mem (mem_singleton_self _))
  -- Sort Fin 8 by DECREASING (Uc c).card using exists_antitone_perm
  obtain ⟨ord, hord_anti⟩ := exists_antitone_perm 8 (fun c => (Uc c).card)
  -- For x ∈ {u, v}, define avoiding indices in Fin 8 (ordered by ord):
  let avIdx : Fin 13 → Finset (Fin 8) := fun x => Finset.univ.filter fun t : Fin 8 => x ∉ Uc (ord t)
  have hav_card_u : (avIdx u).card = 8 - d3of L u := by
    have h1 : (Finset.univ.filter fun t : Fin 8 => u ∈ Uc (ord t)).card = d3of L u := by
      rw [← hcol_u]
      refine Finset.card_bij (fun t _ => ord t) (fun t ht => by simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact ht)
        (fun _ _ _ _ h => ord.injective h) (fun c hc => ⟨ord.symm c, by simp only [mem_filter, mem_univ, true_and] at hc ⊢; simpa using hc, by simp⟩)
    have h2 := card_filter_add_not (Finset.univ : Finset (Fin 8)) (fun t => u ∈ Uc (ord t))
    simp at h2; dsimp only [avIdx]; omega
  have hav_card_v : (avIdx v).card = 8 - d3of L v := by
    have h1 : (Finset.univ.filter fun t : Fin 8 => v ∈ Uc (ord t)).card = d3of L v := by
      rw [← hcol_v]
      refine Finset.card_bij (fun t _ => ord t) (fun t ht => by simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact ht)
        (fun _ _ _ _ h => ord.injective h) (fun c hc => ⟨ord.symm c, by simp only [mem_filter, mem_univ, true_and] at hc ⊢; simpa using hc, by simp⟩)
    have h2 := card_filter_add_not (Finset.univ : Finset (Fin 8)) (fun t => v ∈ Uc (ord t))
    simp at h2; dsimp only [avIdx]; omega
  let need_u : ℕ := d2of L u - 5
  let need_v : ℕ := d2of L v - 4
  have hneed_u_le : need_u ≤ (avIdx u).card := by dsimp only [need_u]; omega
  have hneed_v_le : need_v ≤ (avIdx v).card := by dsimp only [need_v]; omega
  -- Take the `need_x` LARGEST indices in `avIdx x` (i.e., smallest |Uc|)!
  let skip_u : ℕ := (avIdx u).card - need_u
  let skip_v : ℕ := (avIdx v).card - need_v
  let schedU : Finset (Fin 8) := (avIdx u).filter fun t => skip_u ≤ ((avIdx u).filter fun s => s.1 < t.1).card
  let schedV : Finset (Fin 8) := (avIdx v).filter fun t => skip_v ≤ ((avIdx v).filter fun s => s.1 < t.1).card
  have hschedU_card : schedU.card = need_u := by
    dsimp only [schedU, skip_u]; rw [rank_cutoff_card (avIdx u) _ (by omega)]; omega
  have hschedV_card : schedV.card = need_v := by
    dsimp only [schedV, skip_v]; rw [rank_cutoff_card (avIdx v) _ (by omega)]; omega
  -- Key counting lemma: for any t ∈ schedX, the number of avoiding colors with |Uc| ≥ |Uc(ord t)| is ≥ skip_x + prior_x(t) + 1!
  have hkge_lb : ∀ (x : Fin 13) (sk : ℕ) (t : Fin 8),
      t ∈ (avIdx x).filter (fun s => sk ≤ ((avIdx x).filter fun r => r.1 < s.1).card) →
      let prior := (((avIdx x).filter fun s => sk ≤ ((avIdx x).filter fun r => r.1 < s.1).card).filter fun s => s.1 < t.1).card
      sk + prior + 1 ≤ (Finset.univ.filter fun c : Fin 8 => x ∉ Uc c ∧ (Uc (ord t)).card ≤ (Uc c).card).card := by
    intro x sk t ht prior
    have ht_av : t ∈ avIdx x := (mem_filter.mp ht).1
    have hrank_t : sk ≤ ((avIdx x).filter fun r => r.1 < t.1).card := (mem_filter.mp ht).2
    -- Wait: ((avIdx x).filter (r < t)).card = sk + prior!
    have hprior_le : sk + prior ≤ ((avIdx x).filter fun r => r.1 < t.1).card := by
      let A := (avIdx x).filter fun r => r.1 < t.1
      let A1 := A.filter fun r => ((avIdx x).filter fun q => q.1 < r.1).card < sk
      let A2 := A.filter fun r => sk ≤ ((avIdx x).filter fun q => q.1 < r.1).card
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro r h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hA2_eq : A2.card = prior := by
        congr 1; ext r; simp only [A2, A, mem_filter]; tauto
      have hA1_eq : A1.card = sk := by
        -- The sk smallest elements of avIdx x all have rank < sk, and since rank(t) ≥ sk, they are all < t!
        have hsub : ((avIdx x).filter fun r => ((avIdx x).filter fun q => q.1 < r.1).card < sk) ⊆ A1 := by
          intro r hr
          obtain ⟨hr_av, hr_rk⟩ := mem_filter.mp hr
          have hrt : r.1 < t.1 := by
            by_contra hge
            have hsub_rk : ((avIdx x).filter fun q => q.1 < t.1) ⊆ ((avIdx x).filter fun q => q.1 < r.1) := by
              intro q hq; exact mem_filter.mpr ⟨(mem_filter.mp hq).1, lt_of_lt_of_le (mem_filter.mp hq).2 (by omega)⟩
            have := card_le_card hsub_rk; omega
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr_av, hrt⟩, hr_rk⟩
        have hsup : A1 ⊆ ((avIdx x).filter fun r => ((avIdx x).filter fun q => q.1 < r.1).card < sk) :=
          fun r hr => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hr).1).1, (mem_filter.mp hr).2⟩
        have heq_a1 : A1 = (avIdx x).filter fun r => ((avIdx x).filter fun q => q.1 < r.1).card < sk :=
          Subset.antisymm hsup hsub
        rw [heq_a1]
        have hsk_le : sk ≤ (avIdx x).card := by
          have h1 : ((avIdx x).filter fun r => r.1 < t.1).card ≤ (avIdx x).card := card_le_card (filter_subset _ _)
          omega
        have htot := card_filter_add_not (avIdx x)
          (fun r => sk ≤ ((avIdx x).filter fun q => q.1 < r.1).card)
        have hneg : ((avIdx x).filter fun r => ¬ sk ≤ ((avIdx x).filter fun q => q.1 < r.1).card) =
            (avIdx x).filter fun r => ((avIdx x).filter fun q => q.1 < r.1).card < sk := by ext r; simp
        rw [hneg, rank_cutoff_card (avIdx x) sk hsk_le] at htot; omega
      have hle_un : A1.card + A2.card ≤ A.card := by
        rw [← card_union_of_disjoint hdisj]; exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      dsimp only [A] at hle_un; omega
    -- Every r ∈ (avIdx x) with r ≤ t maps via ord to a color c avoiding x with |Uc c| ≥ |Uc(ord t)|!
    let B := insert t ((avIdx x).filter fun r => r.1 < t.1)
    have ht_not : t ∉ (avIdx x).filter fun r => r.1 < t.1 := by simp
    have hB_card : B.card = ((avIdx x).filter fun r => r.1 < t.1).card + 1 := card_insert_of_notMem ht_not
    have hB_img : B.image ord ⊆ Finset.univ.filter fun c : Fin 8 => x ∉ Uc c ∧ (Uc (ord t)).card ≤ (Uc c).card := by
      intro c hc
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hc
      rcases mem_insert.mp hr with rfl | hr'
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht_av).2, le_rfl⟩
      · have hr_av := (mem_filter.mp hr').1
        have hrt : r ≤ t := le_of_lt (mem_filter.mp hr').2
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr_av).2, hord_anti r t hrt⟩
    have hle := card_le_card hB_img
    rw [card_image_of_injective _ ord.injective, hB_card] at hle
    omega
  -- Universal upper bounds on k_ge(X) for x ∈ {u, v}!
  have hkge_10 : ∀ x ∈ ({u, v} : Finset (Fin 13)),
      (Finset.univ.filter fun c : Fin 8 => x ∉ Uc c ∧ 10 ≤ (Uc c).card).card ≤ 1 := by
    intro x hx
    -- Any c with x ∉ Uc c and 10 ≤ |Uc c| must have 6 ≤ c.1 (by hc2) and b3cnt c = 4 (by hc3_ge6, hc5_ge6)
    have hsub : (Finset.univ.filter fun c : Fin 8 => x ∉ Uc c ∧ 10 ≤ (Uc c).card) ⊆
        Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 4 ≤ b3cnt c := by
      intro c hc
      obtain ⟨_, hxUc, h10⟩ := mem_filter.mp hc
      have hge6 : 6 ≤ c.1 := by
        by_contra hlt
        have hle7 : (Uc c).card ≤ 7 := hc2 c (by omega) (by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact Or.inl hxUc; exact Or.inr hxUc)
        omega
      have h3b : (Uc c).card = 3 * b3cnt c := hc3_ge6 c hge6
      exact mem_filter.mpr ⟨mem_univ _, hge6, hxUc, by omega⟩
    -- At most 1 such c since total 3-blocks ≤ 7 and 4 + 4 = 8 > 7!
    by_contra hge2
    have h2 : 2 ≤ (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 4 ≤ b3cnt c).card := by
      have := card_le_card hsub; omega
    have h67 : (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 4 ≤ b3cnt c) ⊆ {⟨6, by omega⟩, ⟨7, by omega⟩} := by
      intro c hc; have hge6 := (mem_filter.mp hc).2.1
      simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
    have hcard_le2 := card_le_card h67
    have h6_mem : (⟨6, by omega⟩ : Fin 8) ∈ Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 4 ≤ b3cnt c := by
      by_contra h6n
      have hsub7 : (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 4 ≤ b3cnt c) ⊆ {⟨7, by omega⟩} := by
        intro c hc; have := h67 hc; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl; exact absurd hc h6n; rfl
      have := card_le_card hsub7; simp at this; omega
    have h7_mem : (⟨7, by omega⟩ : Fin 8) ∈ Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 4 ≤ b3cnt c := by
      by_contra h7n
      have hsub6 : (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 4 ≤ b3cnt c) ⊆ {⟨6, by omega⟩} := by
        intro c hc; have := h67 hc; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl; rfl; exact absurd hc h7n
      have := card_le_card hsub6; simp at this; omega
    have hb6 := (mem_filter.mp h6_mem).2.2.2
    have hb7 := (mem_filter.mp h7_mem).2.2.2
    have hdisj67 : Disjoint ((L3of L).attach.filter fun A => A.1.card = 3 ∧ c3 A = ⟨6, by omega⟩)
        ((L3of L).attach.filter fun A => A.1.card = 3 ∧ c3 A = ⟨7, by omega⟩) := by
      rw [Finset.disjoint_left]; intro A h6 h7
      have := (mem_filter.mp h6).2.2.symm.trans (mem_filter.mp h7).2.2; simp at this
    have h8 : 8 ≤ ((L3of L).attach.filter fun A => A.1.card = 3).card := by
      calc 8 ≤ b3cnt ⟨6, by omega⟩ + b3cnt ⟨7, by omega⟩ := by omega
        _ = (((L3of L).attach.filter fun A => A.1.card = 3 ∧ c3 A = ⟨6, by omega⟩) ∪
            ((L3of L).attach.filter fun A => A.1.card = 3 ∧ c3 A = ⟨7, by omega⟩)).card :=
            (card_union_of_disjoint hdisj67).symm
        _ ≤ ((L3of L).attach.filter fun A => A.1.card = 3).card :=
            card_le_card (union_subset (fun A hA => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA).2.1⟩)
              (fun A hA => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA).2.1⟩))
    have hL4_card : (L4of L).card = 6 := by
      rw [hL4_iso, card_image_of_injective _ (fun A B h => by
        ext z; have hz := Finset.ext_iff.mp h (e z); simpa [mem_image] using hz), stdL4_card]
    have h34_sum : ((L3of L).attach.filter fun A => A.1.card = 3).card +
        ((L3of L).attach.filter fun A => A.1.card = 4).card = (L3of L).card := by
      have htot := card_filter_add_not (L3of L).attach (fun A => A.1.card = 3)
      have hneg : ((L3of L).attach.filter fun A => ¬ A.1.card = 3) =
          (L3of L).attach.filter fun A => A.1.card = 4 := by
        ext A; simp only [mem_filter, mem_attach, true_and]
        have h3 := (mem_filter.mp A.2).2; have h4 := hb4 A.1 (mem_filter.mp A.2).1; omega
      rw [hneg, card_attach] at htot; exact htot
    have h4_eq : ((L3of L).attach.filter fun A => A.1.card = 4).card = 6 := by
      have : ((L3of L).attach.filter fun A => A.1.card = 4).image Subtype.val = L4of L := by
        ext B; simp only [L4of, L3of, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
        exact ⟨by rintro ⟨B', ⟨hL, _⟩, h4, rfl⟩; exact ⟨hL, h4⟩, by rintro ⟨hL, h4⟩; exact ⟨B, ⟨hL, by omega⟩, h4, rfl⟩⟩
      rw [← card_image_of_injective _ Subtype.val_injective, this, hL4_card]
    omega
  have hkge_8 : ∀ x ∈ ({u, v} : Finset (Fin 13)),
      (Finset.univ.filter fun c : Fin 8 => x ∉ Uc c ∧ 8 ≤ (Uc c).card).card ≤ 2 := by
    intro x hx
    have hsub : (Finset.univ.filter fun c : Fin 8 => x ∉ Uc c ∧ 8 ≤ (Uc c).card) ⊆
        {⟨6, by omega⟩, ⟨7, by omega⟩} := by
      intro c hc
      obtain ⟨_, hxUc, h8⟩ := mem_filter.mp hc
      have hge6 : 6 ≤ c.1 := by
        by_contra hlt
        have hle7 := hc2 c (by omega) (by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact Or.inl hxUc; exact Or.inr hxUc)
        omega
      simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
    exact (card_le_card hsub).trans card_le_two
  -- Helper: k_ge(5) bound for v (when d3of L v ≤ 3) and for u!
  have hkge_5_split : ∀ x ∈ ({u, v} : Finset (Fin 13)),
      (Finset.univ.filter fun c : Fin 8 => x ∉ Uc c ∧ 5 ≤ (Uc c).card).card =
      (Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ x ∉ Uc c ∧ 5 ≤ (Uc c).card).card +
      (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 2 ≤ b3cnt c).card := by
    intro x _
    let A := Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ x ∉ Uc c ∧ 5 ≤ (Uc c).card
    let B := Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ x ∉ Uc c ∧ 2 ≤ b3cnt c
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro c h1 h2; have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    have hun : A ∪ B = Finset.univ.filter fun c : Fin 8 => x ∉ Uc c ∧ 5 ≤ (Uc c).card := by
      ext c; simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨_, hxUc, h5⟩ | ⟨hge6, hxUc, h2⟩)
        · exact ⟨hxUc, h5⟩
        · have := hc3_ge6 c hge6; exact ⟨hxUc, by omega⟩
      · rintro ⟨hxUc, h5⟩
        by_cases hlt : c.1 < 6
        · left; exact ⟨hlt, hxUc, h5⟩
        · right; have hge6 : 6 ≤ c.1 := by omega
          have := hc3_ge6 c hge6; exact ⟨hge6, hxUc, by omega⟩
    rw [← hun, card_union_of_disjoint hdisj]
  -- Prove the EXACT capacity inequality for v at every t ∈ schedV!
  have hv_cap : ∀ t ∈ schedV,
      1 + (schedV.filter fun s => s.1 < t.1).card + (Uc (ord t)).card ≤ d2of L v := by
    intro t ht
    set pv := (schedV.filter fun s => s.1 < t.1).card
    set sz := (Uc (ord t)).card
    have hlb : skip_v + pv + 1 ≤ (Finset.univ.filter fun c : Fin 8 => v ∉ Uc c ∧ sz ≤ (Uc c).card).card :=
      hkge_lb v skip_v t ht
    have hv_not : v ∉ Uc (ord t) := (mem_filter.mp (mem_filter.mp ht).1).2
    have hpv_lt : pv < need_v := by
      have hsub : (schedV.filter fun s => s.1 < t.1) ⊆ schedV.erase t := by
        intro s hs; exact mem_erase.mpr ⟨fun h => by subst h; exact lt_irrefl _ (mem_filter.mp hs).2, (mem_filter.mp hs).1⟩
      have := card_le_card hsub; rw [card_erase_of_mem ht, hschedV_card] at this
      have hpos : 0 < need_v := by rw [← hschedV_card]; exact card_pos.mpr ⟨t, ht⟩
      omega
    have hd3v_le3 : d3of L v ≤ 3 := by dsimp only [need_v] at hpv_lt; omega
    have hskip_v : skip_v = d3of L v := by dsimp only [skip_v, need_v]; omega
    have hsz_le12 : sz ≤ 12 := by
      by_cases hlt : (ord t).1 < 6
      · exact (hc2 (ord t) hlt (Or.inr hv_not)).trans (by omega)
      · have := hc3_ge6 (ord t) (by omega); have := hc5_ge6 (ord t) (by omega) (Or.inr hv_not); omega
    have h10 := hkge_10 v (mem_insert_of_mem (mem_singleton_self _))
    have h8 := hkge_8 v (mem_insert_of_mem (mem_singleton_self _))
    have h5sp := hkge_5_split v (mem_insert_of_mem (mem_singleton_self _))
    have h8c := hc8 v (mem_insert_of_mem (mem_singleton_self _))
    -- Bound #(c < 6 : v ∉ Uc c ∧ 5 ≤ |Uc c|) ≤ d3of L u (every such color has u ∈ Uc c!)
    have hlt6_le_d3u : (Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ v ∉ Uc c ∧ 5 ≤ (Uc c).card).card ≤ d3of L u := by
      rw [← hcol_u]
      refine card_le_card fun c hc => ?_
      obtain ⟨_, hclt, hvUc, h5⟩ := mem_filter.mp hc
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra huUc; have := hc1 c hclt huUc hvUc; omega
    -- Also if d3of L v = 0 then d3of L u = 0 so k_ge(10) = 0!
    have h_mono : ∀ X : ℕ, X ≤ sz →
        (Finset.univ.filter fun c : Fin 8 => v ∉ Uc c ∧ sz ≤ (Uc c).card).card ≤
        (Finset.univ.filter fun c : Fin 8 => v ∉ Uc c ∧ X ≤ (Uc c).card).card := fun X hX =>
      card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.1, le_trans hX (mem_filter.mp hc).2.2⟩
    by_cases hdv0 : d3of L v = 0
    · have hdu0 : d3of L u = 0 := by omega
      have hsz_le9 : sz ≤ 9 := by
        by_cases hlt : (ord t).1 < 6
        · exact (hc2 (ord t) hlt (Or.inr hv_not)).trans (by omega)
        · have hu_not : u ∉ Uc (ord t) := by
            intro hu'; have : 0 < d3of L u := by rw [← hcol_u]; exact card_pos.mpr ⟨ord t, mem_filter.mpr ⟨mem_univ _, hu'⟩⟩
            omega
          have := hc3_ge6 (ord t) (by omega); have := hc4_ge6 (ord t) (by omega) hu_not hv_not; omega
      have hk67_le2 : (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ v ∉ Uc c ∧ 2 ≤ b3cnt c).card ≤ 2 := by
        have hsub : (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ v ∉ Uc c ∧ 2 ≤ b3cnt c) ⊆ {⟨6, by omega⟩, ⟨7, by omega⟩} := by
          intro c hc; have := (mem_filter.mp hc).2.1; simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
        exact (card_le_card hsub).trans card_le_two
      have hk5 : (Finset.univ.filter fun c : Fin 8 => v ∉ Uc c ∧ 5 ≤ (Uc c).card).card ≤ 2 := by omega
      by_cases h5 : 5 ≤ sz
      · have := h_mono 5 h5; omega
      · omega
    · have hk67_le2 : (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ v ∉ Uc c ∧ 2 ≤ b3cnt c).card ≤ 2 := by
        have hsub : (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ v ∉ Uc c ∧ 2 ≤ b3cnt c) ⊆ {⟨6, by omega⟩, ⟨7, by omega⟩} := by
          intro c hc; have := (mem_filter.mp hc).2.1; simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
        exact (card_le_card hsub).trans card_le_two
      have hk5_le3 : (Finset.univ.filter fun c : Fin 8 => v ∉ Uc c ∧ 5 ≤ (Uc c).card).card ≤ 3 := by omega
      by_cases h10s : 10 ≤ sz
      · have := h_mono 10 h10s; omega
      · by_cases h8s : 8 ≤ sz
        · have := h_mono 8 h8s; omega
        · by_cases h5s : 5 ≤ sz
          · have := h_mono 5 h5s; omega
          · omega
  -- Prove the EXACT capacity inequality for u at every t ∈ schedU!
  have hu_cap : ∀ t ∈ schedU,
      (if v ∉ Uc (ord t) then 2 else 1) + (schedU.filter fun s => s.1 < t.1).card + (Uc (ord t)).card ≤ d2of L u := by
    intro t ht
    set pu := (schedU.filter fun s => s.1 < t.1).card
    set sz := (Uc (ord t)).card
    have hlb : skip_u + pu + 1 ≤ (Finset.univ.filter fun c : Fin 8 => u ∉ Uc c ∧ sz ≤ (Uc c).card).card :=
      hkge_lb u skip_u t ht
    have hu_not : u ∉ Uc (ord t) := (mem_filter.mp (mem_filter.mp ht).1).2
    have hpu_lt : pu < need_u := by
      have hsub : (schedU.filter fun s => s.1 < t.1) ⊆ schedU.erase t := by
        intro s hs; exact mem_erase.mpr ⟨fun h => by subst h; exact lt_irrefl _ (mem_filter.mp hs).2, (mem_filter.mp hs).1⟩
      have := card_le_card hsub; rw [card_erase_of_mem ht, hschedU_card] at this
      have hpos : 0 < need_u := by rw [← hschedU_card]; exact card_pos.mpr ⟨t, ht⟩
      omega
    have hd3u_le3 : d3of L u ≤ 3 := by dsimp only [need_u] at hpu_lt; omega
    have hskip_u : skip_u = d3of L u + 1 := by dsimp only [skip_u, need_u]; omega
    have hsz_le12 : sz ≤ 12 := by
      by_cases hlt : (ord t).1 < 6
      · exact (hc2 (ord t) hlt (Or.inl hu_not)).trans (by omega)
      · have := hc3_ge6 (ord t) (by omega); have := hc5_ge6 (ord t) (by omega) (Or.inl hu_not); omega
    have h10 := hkge_10 u (mem_insert_self _ _)
    have h8 := hkge_8 u (mem_insert_self _ _)
    have h5sp := hkge_5_split u (mem_insert_self _ _)
    have h8c := hc8 u (mem_insert_self _ _)
    have hlt6_le4 : (Finset.univ.filter fun c : Fin 8 => c.1 < 6 ∧ u ∉ Uc c ∧ 5 ≤ (Uc c).card).card ≤ 4 := by
      refine (card_le_card ?_).trans hn01_le4
      intro c hc; obtain ⟨_, hclt, huUc, h5⟩ := mem_filter.mp hc
      refine mem_filter.mpr ⟨mem_univ _, hclt, huUc, ?_⟩
      by_contra hvUc; have := hc1 c hclt huUc hvUc; omega
    have hk67_le2 : (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ u ∉ Uc c ∧ 2 ≤ b3cnt c).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ u ∉ Uc c ∧ 2 ≤ b3cnt c) ⊆ {⟨6, by omega⟩, ⟨7, by omega⟩} := by
        intro c hc; have := (mem_filter.mp hc).2.1; simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
      exact (card_le_card hsub).trans card_le_two
    have h_mono : ∀ X : ℕ, X ≤ sz →
        (Finset.univ.filter fun c : Fin 8 => u ∉ Uc c ∧ sz ≤ (Uc c).card).card ≤
        (Finset.univ.filter fun c : Fin 8 => u ∉ Uc c ∧ X ≤ (Uc c).card).card := fun X hX =>
      card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.1, le_trans hX (mem_filter.mp hc).2.2⟩
    by_cases hv_not : v ∉ Uc (ord t)
    · simp only [if_pos hv_not]
      have hsz_avoid_both : sz ≤ 4 ∨ (6 ≤ (ord t).1 ∧ sz ≤ 9) := by
        by_cases hlt : (ord t).1 < 6
        · left; have := hc1 (ord t) hlt hu_not hv_not; omega
        · right; have hge6 : 6 ≤ (ord t).1 := by omega
          have := hc3_ge6 (ord t) hge6; have := hc4_ge6 (ord t) hge6 hu_not hv_not; exact ⟨hge6, by omega⟩
      by_cases h8s : 8 ≤ sz
      · have := h_mono 8 h8s
        rcases hsz_avoid_both with h4 | ⟨_, h9⟩
        · omega
        · omega
      · by_cases h5s : 5 ≤ sz
        · have := h_mono 5 h5s
          rcases hsz_avoid_both with h4 | ⟨hge6, _⟩
          · omega
          · have hsz6 : sz = 6 := by have := hc3_ge6 (ord t) hge6; omega
            have hk67_ge1 : 1 ≤ (Finset.univ.filter fun c : Fin 8 => 6 ≤ c.1 ∧ u ∉ Uc c ∧ 2 ≤ b3cnt c).card := by
              refine card_pos.mpr ⟨ord t, mem_filter.mpr ⟨mem_univ _, hge6, hu_not, ?_⟩⟩
              have := hc3_ge6 (ord t) hge6; omega
            omega
        · omega
    · simp only [if_neg hv_not]
      by_cases h10s : 10 ≤ sz
      · have := h_mono 10 h10s; omega
      · by_cases h8s : 8 ≤ sz
        · have := h_mono 8 h8s; omega
        · by_cases h5s : 5 ≤ sz
          · have := h_mono 5 h5s; omega
          · omega
  obtain ⟨F, hF_sub, hF_match, hF_disjB, hF_pdisj, hF_ucnt, hF_vcnt⟩ :=
    w0_2_build_N0_from_sched L hsize hlin c3 ord u v huv schedU schedV
      (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).2)
      (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).2)
      hv_cap hu_cap
  rw [hschedU_card] at hF_ucnt
  rw [hschedV_card] at hF_vcnt
  refine ⟨F, hF_sub, hF_match, hF_disjB, hF_pdisj, ?_, ?_⟩
  · have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ u ∈ e) (Finset.univ.biUnion F)
    have hu_le : (L.filter fun e => e.card = 2 ∧ u ∈ e).card - 5 ≤
        ((L.filter fun e => e.card = 2 ∧ u ∈ e) ∩ Finset.univ.biUnion F).card := by
      convert hF_ucnt using 2
    omega
  · have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion F)
    have hv_le : (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 4 ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion F).card := by
      convert hF_vcnt using 2
    omega

end E19N46W02

open Finset
open E19H43Core

namespace E19N46W02

lemma stdA_row_eq (r : Fin 3) (w : Fin 13) (hw : w.1 < 9) (h : w ∈ stdA r) : w.1 / 3 = r.1 := by
  fin_cases r <;> simp only [stdA, mem_insert, mem_singleton] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;> (dsimp only at *; omega)

lemma stdB_col_eq (c : Fin 3) (w : Fin 13) (hw : w.1 < 9) (h : w ∈ stdB c) : w.1 % 3 = c.1 := by
  fin_cases c <;> simp only [stdB, mem_insert, mem_singleton] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;> (dsimp only at *; omega)

/-- Helper: count grid vertices `y0 < 9` with different row AND different col from `w0 < 9` is 4. -/
lemma std_grid_Q_card : ∀ w0 : Fin 13, w0.1 < 9 →
    (Finset.univ.filter fun y0 : Fin 13 => y0.1 < 9 ∧ w0.1 / 3 ≠ y0.1 / 3 ∧ w0.1 % 3 ≠ y0.1 % 3).card = 4 := by
  decide

/-- Helper: count grid vertices `y0 < 9, y0 ≠ w0` sharing row or col with `w0 < 9` is 4. -/
lemma std_grid_R_card : ∀ w0 : Fin 13, w0.1 < 9 →
    (Finset.univ.filter fun y0 : Fin 13 => y0.1 < 9 ∧ y0 ≠ w0 ∧ (w0.1 / 3 = y0.1 / 3 ∨ w0.1 % 3 = y0.1 % 3)).card = 4 := by
  decide

set_option maxHeartbeats 1200000 in
/-- **Lemma 4 (`w0_2_no_over`)**: Pure swap + `12 + 4 + 8 = 24 < 26` proof that any extremal valid
    matching `N` for `k = 8, P = {u, v}` satisfies `rem N w ≤ 5` for all `w ∉ P`. -/
lemma w0_2_no_over (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L3of L).card ≤ 13)
    (e : Fin 13 ≃ Fin 13)
    (hL4_iso : L4of L = stdL4.image (fun B => B.image e))
    (hd4_iso : ∀ v : Fin 13, d4of L (e v) = if v.1 < 9 then 2 else if v.1 < 11 then 3 else 0)
    (c3 : ↑(L3of L) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (u v : Fin 13) (huv_set : ({u, v} : Finset (Fin 13)) = {e 11, e 12}) (huv : u ≠ v)
    (N0 : Fin 8 → Finset Block13)
    (N : Fin 8 → Finset Block13)
    (hN_val :
      (∀ c, N c ⊆ L.filter fun ed => ed.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A, ∀ ed ∈ N (c3 A), Disjoint A.1 ed) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
      (∀ x ∈ ({u, v} : Finset (Fin 13)),
        ((L.filter fun ed => ed.card = 2 ∧ x ∈ ed) \ Finset.univ.biUnion N).card ≤
        ((L.filter fun ed => ed.card = 2 ∧ x ∈ ed) \ Finset.univ.biUnion N0).card))
    (hN_min : ∀ N' : Fin 8 → Finset Block13,
      ((∀ c, N' c ⊆ L.filter fun ed => ed.card = 2) ∧
       (∀ c, ∀ e₁ ∈ N' c, ∀ e₂ ∈ N' c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
       (∀ A, ∀ ed ∈ N' (c3 A), Disjoint A.1 ed) ∧
       (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
       (∀ x ∈ ({u, v} : Finset (Fin 13)),
         ((L.filter fun ed => ed.card = 2 ∧ x ∈ ed) \ Finset.univ.biUnion N').card ≤
         ((L.filter fun ed => ed.card = 2 ∧ x ∈ ed) \ Finset.univ.biUnion N0).card)) →
      100 * (∑ x : Fin 13, (((L.filter fun ed => ed.card = 2 ∧ x ∈ ed) \ Finset.univ.biUnion N).card - 5)) +
        (78 - (Finset.univ.biUnion N).card) ≤
      100 * (∑ x : Fin 13, (((L.filter fun ed => ed.card = 2 ∧ x ∈ ed) \ Finset.univ.biUnion N').card - 5)) +
        (78 - (Finset.univ.biUnion N').card)) :
    ∀ w : Fin 13, w ∉ ({u, v} : Finset (Fin 13)) →
      ((L.filter fun ed => ed.card = 2 ∧ w ∈ ed) \ Finset.univ.biUnion N).card ≤ 5 := by
  intro w hw_notP
  by_contra hgt5
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩ := hN_val
  let rem := fun (F : Fin 8 → Finset Block13) (x : Fin 13) =>
    ((L.filter fun ed => ed.card = 2 ∧ x ∈ ed) \ Finset.univ.biUnion F).card
  let Phi := fun (F : Fin 8 → Finset Block13) => ∑ x : Fin 13, (rem F x - 5)
  let Uc : Fin 8 → Block13 := fun c =>
    ((L3of L).attach.filter fun A => c3 A = c).biUnion fun A => A.1
  have hw_rem6 : 6 ≤ rem N w := by dsimp only [rem]; omega
  -- Identify w0 = e.symm w < 9!
  let w0 : Fin 13 := e.symm w
  have hw_eq : e w0 = w := e.apply_symm_apply w
  have hw0_lt11 : w0.1 < 11 := by
    by_contra hge
    have h1112 : w0 = 11 ∨ w0 = 12 := by
      have : w0.1 = 11 ∨ w0.1 = 12 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hw_in : w ∈ ({e 11, e 12} : Block13) := by rcases h1112 with h | h <;> rw [← hw_eq, h] <;> simp
    rw [← huv_set] at hw_in; exact hw_notP hw_in
  have hw_d4_eq : d4of L w = if w0.1 < 9 then 2 else 3 := by
    rw [← hw_eq, hd4_iso w0]; split_ifs <;> omega
  have hw_12 : d2of L w + 3 * d4of L w + 2 * d3of L w = 12 := by convert deg_eq_12_gen L hsize hlin hcov hb4 w
  have hw_rem_le : rem N w ≤ d2of L w := card_le_card sdiff_subset
  have hw0_lt9 : w0.1 < 9 := by by_contra hge; rw [if_neg hge] at hw_d4_eq; omega
  have hw_d4 : d4of L w = 2 := by rw [hw_d4_eq, if_pos hw0_lt9]
  have hw_d2 : d2of L w = 6 := by omega
  have hw_d3 : d3of L w = 0 := by omega
  -- Therefore NO edge of N touches w!
  have hw_degN0 : ((L.filter fun ed => ed.card = 2 ∧ w ∈ ed) ∩ Finset.univ.biUnion N).card = 0 := by
    have hsp := card_sdiff_add_card_inter (L.filter fun ed => ed.card = 2 ∧ w ∈ ed) (Finset.univ.biUnion N)
    have hcard_eq : (L.filter fun ed => ed.card = 2 ∧ w ∈ ed).card = d2of L w := rfl
    dsimp only [rem] at hw_rem6; omega
  have hw_not_UN : ∀ c : Fin 8, ∀ ed ∈ N c, w ∉ ed := by
    intro c ed hed hw_ed
    have heL2 := hN_sub c hed
    have hmem : ed ∈ (L.filter fun ed => ed.card = 2 ∧ w ∈ ed) ∩ Finset.univ.biUnion N :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hw_ed⟩,
        mem_biUnion.mpr ⟨c, mem_univ _, hed⟩⟩
    have := card_pos.mpr ⟨ed, hmem⟩; omega
  -- Define Q (4 grid cells not in w's row/col), R (4 grid cells in w's row/col, ≠ w), and N2w = Q ∪ {u, v}!
  let Q0 := Finset.univ.filter fun y0 : Fin 13 => y0.1 < 9 ∧ w0.1 / 3 ≠ y0.1 / 3 ∧ w0.1 % 3 ≠ y0.1 % 3
  let R0 := Finset.univ.filter fun y0 : Fin 13 => y0.1 < 9 ∧ y0 ≠ w0 ∧ (w0.1 / 3 = y0.1 / 3 ∨ w0.1 % 3 = y0.1 % 3)
  let Q : Finset (Fin 13) := Q0.image e
  let R : Finset (Fin 13) := R0.image e
  have hQ_card : Q.card = 4 := by rw [card_image_of_injective _ e.injective]; exact std_grid_Q_card w0 hw0_lt9
  have hR_card : R.card = 4 := by rw [card_image_of_injective _ e.injective]; exact std_grid_R_card w0 hw0_lt9
  let N2w : Finset (Fin 13) := Q ∪ {u, v}
  have hQ_disj_P : Disjoint Q {u, v} := by
    rw [Finset.disjoint_left]; intro y hyQ hyP
    obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hyQ
    rw [huv_set] at hyP; simp only [mem_insert, mem_singleton] at hyP
    have hy0_lt9 := (mem_filter.mp hy0).2.1
    rcases hyP with h | h <;> { have := e.injective h; subst this; simp at hy0_lt9 }
  have hN2w_card : N2w.card = 6 := by rw [card_union_of_disjoint hQ_disj_P, hQ_card, card_pair huv]
  -- Every y ∈ N2w has {w, y} ∈ L with card 2!
  have hN2w_L2 : ∀ y ∈ N2w, y ≠ w ∧ ({w, y} : Block13) ∈ L ∧ ({w, y} : Block13).card = 2 := by
    intro y hy
    have hyw : y ≠ w := by
      rcases mem_union.mp hy with hyQ | hyP
      · obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hyQ
        intro h; have := e.injective (h.trans hw_eq.symm); subst this
        exact (mem_filter.mp hy0).2.2.1 rfl
      · exact fun h => hw_notP (h ▸ hyP)
    obtain ⟨ed, hedL, hwed, hyed⟩ := hcov w y hyw.symm
    have hed_not3 : ed.card ≠ 3 := fun h3 => by
      have : 0 < d3of L w := card_pos.mpr ⟨ed, mem_filter.mpr ⟨hedL, h3, hwed⟩⟩
      omega
    have hed_not4 : ed.card ≠ 4 := fun h4 => by
      have hed4 : ed ∈ L4of L := mem_filter.mpr ⟨hedL, h4⟩
      rw [hL4_iso] at hed4
      obtain ⟨B0, hB0_std, hB0_eq⟩ := mem_image.mp hed4
      have hw0_B0 : w0 ∈ B0 := by
        rw [← hB0_eq] at hwed; obtain ⟨k, hk, hke⟩ := mem_image.mp hwed
        have : k = w0 := e.injective (hke.trans hw_eq.symm); exact this ▸ hk
      rcases mem_union.mp hy with hyQ | hyP
      · obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hyQ
        have hy0_B0 : y0 ∈ B0 := by
          rw [← hB0_eq] at hyed; obtain ⟨k, hk, hke⟩ := mem_image.mp hyed
          exact (e.injective hke) ▸ hk
        obtain ⟨k, _, rfl⟩ := mem_image.mp hB0_std
        dsimp only [stdL4Fn] at hw0_B0 hy0_B0
        split_ifs at hw0_B0 hy0_B0 with hk
        · have hr1 : w0.1 / 3 = k.1 := stdA_row_eq ⟨k.1, hk⟩ w0 hw0_lt9 hw0_B0
          have hr2 : y0.1 / 3 = k.1 := stdA_row_eq ⟨k.1, hk⟩ y0 (mem_filter.mp hy0).2.1 hy0_B0
          exact (mem_filter.mp hy0).2.2.1 (hr1.trans hr2.symm)
        · have hc1 : w0.1 % 3 = k.1 - 3 := stdB_col_eq ⟨k.1 - 3, by omega⟩ w0 hw0_lt9 hw0_B0
          have hc2 : y0.1 % 3 = k.1 - 3 := stdB_col_eq ⟨k.1 - 3, by omega⟩ y0 (mem_filter.mp hy0).2.1 hy0_B0
          exact (mem_filter.mp hy0).2.2.2 (hc1.trans hc2.symm)
      · rw [huv_set] at hyP; simp only [mem_insert, mem_singleton] at hyP
        rw [← hB0_eq] at hyed; obtain ⟨k, hk, hke⟩ := mem_image.mp hyed
        rcases hyP with h | h
        · exact (stdL4_no_11_12 B0 hB0_std).1 ((e.injective (hke.trans h)) ▸ hk)
        · exact (stdL4_no_11_12 B0 hB0_std).2 ((e.injective (hke.trans h)) ▸ hk)
    have hed2 : ed.card = 2 := by have := hsize ed hedL; have := hb4 ed hedL; omega
    have hed_eq : ed = {w, y} := by
      have hsub : ({w, y} : Block13) ⊆ ed := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hwed; exact hyed
      exact (eq_of_subset_of_card_le hsub (by rw [hed2, card_pair hyw.symm])).symm
    exact ⟨hyw, hed_eq ▸ hedL, card_pair hyw.symm⟩
  -- AvC = colors avoiding w (card = 6!)
  let AvC := Finset.univ.filter fun c : Fin 8 => w ∉ Uc c
  have hAvC_card : AvC.card = 6 := by
    let L3w := (L3of L).attach.filter fun A => w ∈ A.1
    have hL3w_card : L3w.card = 2 := by
      have : L3w.image Subtype.val = L.filter fun b => b.card = 4 ∧ w ∈ b := by
        ext b; simp only [L3w, L3of, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨b', ⟨hL, hge3⟩, hwb, rfl⟩
          have h4 := hb4 b' hL
          have hne3 : b'.card ≠ 3 := fun h3 => by
            have : 0 < d3of L w := card_pos.mpr ⟨b', mem_filter.mpr ⟨hL, h3, hwb⟩⟩
            omega
          exact ⟨hL, by omega, hwb⟩
        · rintro ⟨hL, h4, hwb⟩; exact ⟨b, ⟨hL, by omega⟩, hwb, rfl⟩
      rw [← card_image_of_injective L3w Subtype.val_injective, this]; exact hw_d4
    have hL3w_inj : Set.InjOn c3 L3w := fun A hA B hB heq => by
      by_contra hne; exact hc3 A B hne ⟨w, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ heq
    have hL3w_img : L3w.image c3 = Finset.univ.filter fun c : Fin 8 => w ∈ Uc c := by
      ext c; simp only [mem_image, L3w, mem_filter, mem_attach, true_and, mem_univ, Uc, mem_biUnion]
      exact ⟨by rintro ⟨A, hwA, rfl⟩; exact ⟨A, rfl, hwA⟩, by rintro ⟨A, hAc, hwA⟩; exact ⟨A, hwA, hAc⟩⟩
    have hcomp := card_filter_add_not (Finset.univ : Finset (Fin 8)) (fun c => w ∈ Uc c)
    rw [← hL3w_img, card_image_of_injOn hL3w_inj, hL3w_card] at hcomp; simp at hcomp; dsimp only [AvC]; omega
  -- Helper: adding `{w, y}` to `N c` when `y` is uncovered in `N c` contradicts minimality!
  -- Helper: swapping `{y, z} ∈ N c` -> `{w, y}` when `z ∉ {u, v}` and `rem N z ≤ 4` contradicts minimality!
  have hclaimA : ∀ c ∈ AvC, ∀ y ∈ N2w, y ∉ Uc c →
      ∃ ed ∈ N c, y ∈ ed ∧ ∀ z ∈ ed, z ≠ y →
        z ∈ ({u, v} : Finset (Fin 13)) ∨
        (z ∈ Q ∪ R ∧ d3of L z = 0 ∧ ((L.filter fun f => f.card = 2 ∧ z ∈ f) ∩ Finset.univ.biUnion N).card = 1) := by
    intro c hc y hy hyUc
    obtain ⟨hyw, hwyL, hwy2⟩ := hN2w_L2 y hy
    have hwy_notUN : ({w, y} : Block13) ∉ Finset.univ.biUnion N := by
      intro hmem; obtain ⟨c', _, hc'⟩ := mem_biUnion.mp hmem
      exact hw_not_UN c' _ hc' (mem_insert_self w {y})
    have hwy_disjB : ∀ A : ↑(L3of L), c3 A = c → Disjoint A.1 {w, y} := by
      intro A hAc; rw [Finset.disjoint_right]; intro z hz hzA
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_filter.mp hc).2 (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc⟩, hzA⟩)
      · exact hyUc (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc⟩, hzA⟩)
    -- Step 1: some edge of N c must cover y!
    have hex_ed : ∃ ed ∈ N c, y ∈ ed := by
      by_contra hno
      push Not at hno
      let N' : Fin 8 → Finset Block13 := fun c' => if c' = c then insert {w, y} (N c) else N c'
      have hUN'_eq : Finset.univ.biUnion N' = insert {w, y} (Finset.univ.biUnion N) := by
        ext f; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
        constructor
        · rintro ⟨c', hc'⟩; by_cases hcc : c' = c
          · rw [if_pos hcc] at hc'; rcases mem_insert.mp hc' with rfl | hf
            · exact Or.inl rfl
            · exact Or.inr ⟨c, hf⟩
          · rw [if_neg hcc] at hc'; exact Or.inr ⟨c', hc'⟩
        · rintro (rfl | ⟨c', hc'⟩)
          · exact ⟨c, by simp⟩
          · refine ⟨c', ?_⟩; by_cases hcc : c' = c
            · rw [if_pos hcc]; exact mem_insert_of_mem (hcc ▸ hc')
            · rwa [if_neg hcc]
      have hN'_val : (∀ c', N' c' ⊆ L.filter fun ed => ed.card = 2) ∧
          (∀ c', ∀ e₁ ∈ N' c', ∀ e₂ ∈ N' c', e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
          (∀ A, ∀ ed ∈ N' (c3 A), Disjoint A.1 ed) ∧
          (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
          (∀ x ∈ ({u, v} : Finset (Fin 13)), rem N' x ≤ rem N0 x) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro c'; dsimp only [N']; split_ifs
          · intro f hf; rcases mem_insert.mp hf with rfl | hf; exact mem_filter.mpr ⟨hwyL, hwy2⟩; exact hN_sub c hf
          · exact hN_sub c'
        · intro c' e₁ h₁ e₂ h₂ hne; dsimp only [N'] at h₁ h₂; split_ifs at h₁ h₂ with hcc
          · rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with rfl | h₂
            · exact absurd rfl hne
            · rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [mem_insert, mem_singleton] at hz1
              rcases hz1 with h | h
              · rw [h] at hz2; exact hw_not_UN c e₂ h₂ hz2
              · rw [h] at hz2; exact hno e₂ h₂ hz2
            · rw [Finset.disjoint_right]; intro z hz2 hz1; simp only [mem_insert, mem_singleton] at hz2
              rcases hz2 with h | h
              · rw [h] at hz1; exact hw_not_UN c e₁ h₁ hz1
              · rw [h] at hz1; exact hno e₁ h₁ hz1
            · exact hN_match c e₁ h₁ e₂ h₂ hne
          · exact hN_match c' e₁ h₁ e₂ h₂ hne
        · intro A ed hed; dsimp only [N'] at hed; split_ifs at hed with hAc
          · rcases mem_insert.mp hed with rfl | hed; exact hwy_disjB A hAc; exact hN_disjB A ed (hAc ▸ hed)
          · exact hN_disjB A ed hed
        · intro c₁ c₂ hne; dsimp only [N']
          by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c <;> simp only [h1, h2, ↓reduceIte]
          · exact absurd (h1.trans h2.symm) hne
          · rw [Finset.disjoint_insert_left]; exact ⟨fun hm => hwy_notUN (mem_biUnion.mpr ⟨c₂, mem_univ _, hm⟩), hN_pdisj c c₂ (h1 ▸ hne)⟩
          · rw [Finset.disjoint_insert_right]; exact ⟨fun hm => hwy_notUN (mem_biUnion.mpr ⟨c₁, mem_univ _, hm⟩), hN_pdisj c₁ c (h2 ▸ hne)⟩
          · exact hN_pdisj c₁ c₂ hne
        · intro x hx
          have hle : rem N' x ≤ rem N x := by
            dsimp only [rem]; rw [hUN'_eq]; exact card_le_card (sdiff_subset_sdiff Subset.rfl (subset_insert _ _))
          exact hle.trans (hN_P x hx)
      have hrem_le : ∀ x : Fin 13, rem N' x ≤ rem N x := fun x => by
        dsimp only [rem]; rw [hUN'_eq]; exact card_le_card (sdiff_subset_sdiff Subset.rfl (subset_insert _ _))
      have hrem_w : rem N' w + 1 = rem N w := by
        dsimp only [rem]; rw [hUN'_eq]
        have hmem : ({w, y} : Block13) ∈ (L.filter fun ed => ed.card = 2 ∧ w ∈ ed) \ Finset.univ.biUnion N :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwyL, hwy2, mem_insert_self _ _⟩, hwy_notUN⟩
        have heq : ((L.filter fun ed => ed.card = 2 ∧ w ∈ ed) \ insert {w, y} (Finset.univ.biUnion N)) =
            ((L.filter fun ed => ed.card = 2 ∧ w ∈ ed) \ Finset.univ.biUnion N).erase {w, y} := by
          ext f; simp [mem_sdiff, mem_insert, mem_erase]; tauto
        rw [heq, card_erase_of_mem hmem]; omega
      have hPhi_lt : Phi N' + 1 ≤ Phi N := by
        dsimp only [Phi]
        rw [← add_sum_erase _ _ (mem_univ w), ← add_sum_erase _ _ (mem_univ w)]
        have hrest : ∑ x ∈ Finset.univ.erase w, (rem N' x - 5) ≤ ∑ x ∈ Finset.univ.erase w, (rem N x - 5) :=
          sum_le_sum fun x _ => Nat.sub_le_sub_right (hrem_le x) 5
        omega
      have hmin := hN_min N' hN'_val
      have hU_card : (Finset.univ.biUnion N').card = (Finset.univ.biUnion N).card + 1 := by
        rw [hUN'_eq, card_insert_of_notMem hwy_notUN]
      change 100 * Phi N + (78 - (Finset.univ.biUnion N).card) ≤
             100 * Phi N' + (78 - (Finset.univ.biUnion N').card) at hmin
      omega
    obtain ⟨ed, hedNc, hy_ed⟩ := hex_ed
    refine ⟨ed, hedNc, hy_ed, fun z hz_ed hzy => ?_⟩
    by_cases hzP : z ∈ ({u, v} : Finset (Fin 13))
    · exact Or.inl hzP
    · right
      -- Show rem N z ≥ 5 by swap!
      have hrem_z5 : 5 ≤ rem N z := by
        by_contra hle4
        have hed2 : ed.card = 2 := (mem_filter.mp (hN_sub c hedNc)).2
        have hed_eq : ed = {y, z} := by
          have hsub : ({y, z} : Block13) ⊆ ed := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl; exact hy_ed; exact hz_ed
          exact (eq_of_subset_of_card_le hsub (by rw [hed2, card_pair hzy.symm])).symm
        let N' : Fin 8 → Finset Block13 := fun c' => if c' = c then insert {w, y} ((N c).erase ed) else N c'
        have hed_not_other : ∀ c', c' ≠ c → ed ∉ N c' := fun c' hne hm =>
          Finset.disjoint_left.mp (hN_pdisj c c' hne.symm) hedNc hm
        have hUN'_eq : Finset.univ.biUnion N' = insert {w, y} ((Finset.univ.biUnion N).erase ed) := by
          ext f; simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_erase, N']
          constructor
          · rintro ⟨c', hc'⟩; by_cases hcc : c' = c
            · rw [if_pos hcc] at hc'; rcases mem_insert.mp hc' with rfl | hf
              · exact Or.inl rfl
              · exact Or.inr ⟨(mem_erase.mp hf).1, ⟨c, (mem_erase.mp hf).2⟩⟩
            · rw [if_neg hcc] at hc'
              exact Or.inr ⟨fun h => hed_not_other c' hcc (h ▸ hc'), ⟨c', hc'⟩⟩
          · rintro (rfl | ⟨hne, c', hc'⟩)
            · exact ⟨c, by simp⟩
            · refine ⟨c', ?_⟩; by_cases hcc : c' = c
              · rw [if_pos hcc]; exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hcc ▸ hc'⟩)
              · rwa [if_neg hcc]
        have hN'_val : (∀ c', N' c' ⊆ L.filter fun f => f.card = 2) ∧
            (∀ c', ∀ e₁ ∈ N' c', ∀ e₂ ∈ N' c', e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
            (∀ A, ∀ f ∈ N' (c3 A), Disjoint A.1 f) ∧
            (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂)) ∧
            (∀ x ∈ ({u, v} : Finset (Fin 13)), rem N' x ≤ rem N0 x) := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro c'; dsimp only [N']; split_ifs
            · intro f hf; rcases mem_insert.mp hf with rfl | hf; exact mem_filter.mpr ⟨hwyL, hwy2⟩; exact hN_sub c (mem_erase.mp hf).2
            · exact hN_sub c'
          · intro c' e₁ h₁ e₂ h₂ hne; dsimp only [N'] at h₁ h₂; split_ifs at h₁ h₂ with hcc
            · rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with rfl | h₂
              · exact absurd rfl hne
              · rw [Finset.disjoint_left]; intro q hq1 hq2; simp only [mem_insert, mem_singleton] at hq1
                rcases hq1 with h | h
                · rw [h] at hq2; exact hw_not_UN c e₂ (mem_erase.mp h₂).2 hq2
                · rw [h] at hq2; exact Finset.disjoint_left.mp (hN_match c ed hedNc e₂ (mem_erase.mp h₂).2 (mem_erase.mp h₂).1.symm) hy_ed hq2
              · rw [Finset.disjoint_right]; intro q hq2 hq1; simp only [mem_insert, mem_singleton] at hq2
                rcases hq2 with h | h
                · rw [h] at hq1; exact hw_not_UN c e₁ (mem_erase.mp h₁).2 hq1
                · rw [h] at hq1; exact Finset.disjoint_left.mp (hN_match c ed hedNc e₁ (mem_erase.mp h₁).2 (mem_erase.mp h₁).1.symm) hy_ed hq1
              · exact hN_match c e₁ (mem_erase.mp h₁).2 e₂ (mem_erase.mp h₂).2 hne
            · exact hN_match c' e₁ h₁ e₂ h₂ hne
          · intro A f hf; dsimp only [N'] at hf; split_ifs at hf with hAc
            · rcases mem_insert.mp hf with rfl | hf; exact hwy_disjB A hAc; exact hN_disjB A f (hAc ▸ (mem_erase.mp hf).2)
            · exact hN_disjB A f hf
          · intro c₁ c₂ hne; dsimp only [N']
            by_cases h1 : c₁ = c <;> by_cases h2 : c₂ = c <;> simp only [h1, h2, ↓reduceIte]
            · exact absurd (h1.trans h2.symm) hne
            · rw [Finset.disjoint_insert_left]
              exact ⟨fun hm => hwy_notUN (mem_biUnion.mpr ⟨c₂, mem_univ _, hm⟩),
                Disjoint.mono_left (erase_subset _ _) (hN_pdisj c c₂ (h1 ▸ hne))⟩
            · rw [Finset.disjoint_insert_right]
              exact ⟨fun hm => hwy_notUN (mem_biUnion.mpr ⟨c₁, mem_univ _, hm⟩),
                Disjoint.mono_right (erase_subset _ _) (hN_pdisj c₁ c (h2 ▸ hne))⟩
            · exact hN_pdisj c₁ c₂ hne
          · intro x hx
            have hxz : x ≠ z := fun h => hzP (h ▸ hx)
            have hxw : x ≠ w := fun h => hw_notP (h ▸ hx)
            have hle : rem N' x ≤ rem N x := by
              by_cases hxy : x = y
              · rcases hxy.symm with rfl
                -- rem N' y = rem N y (lost ed, gained {w, y})
                dsimp only [rem]; rw [hUN'_eq]
                have hed_mem : ed ∈ (L.filter fun f => f.card = 2 ∧ y ∈ f) := mem_filter.mpr ⟨(mem_filter.mp (hN_sub c hedNc)).1, hed2, hy_ed⟩
                have hed_UN : ed ∈ Finset.univ.biUnion N := mem_biUnion.mpr ⟨c, mem_univ _, hedNc⟩
                have hwy_mem : ({w, y} : Block13) ∈ (L.filter fun f => f.card = 2 ∧ y ∈ f) := mem_filter.mpr ⟨hwyL, hwy2, mem_insert_of_mem (mem_singleton_self _)⟩
                have hwy_ne : ({w, y} : Block13) ≠ ed := fun h => hw_not_UN c ed hedNc (h ▸ mem_insert_self _ _)
                have heq : ((L.filter fun f => f.card = 2 ∧ y ∈ f) \ insert {w, y} ((Finset.univ.biUnion N).erase ed)) =
                    insert ed (((L.filter fun f => f.card = 2 ∧ y ∈ f) \ Finset.univ.biUnion N).erase {w, y}) := by
                  ext f; simp only [mem_sdiff, mem_insert, mem_erase]
                  constructor
                  · intro ⟨hfL, hfnot⟩; push Not at hfnot
                    by_cases hfe : f = ed
                    · exact Or.inl hfe
                    · exact Or.inr ⟨hfnot.1, hfL, hfnot.2 hfe⟩
                  · rintro (rfl | ⟨hfw, hfL, hfnot⟩)
                    · exact ⟨hed_mem, by intro h; rcases h with h | ⟨h, _⟩; exact hwy_ne h.symm; exact h rfl⟩
                    · exact ⟨hfL, by intro h; rcases h with rfl | ⟨_, h⟩; exact hfw rfl; exact hfnot h⟩
                rw [heq, card_insert_of_notMem (by simp [hed_UN]),
                  card_erase_of_mem (mem_sdiff.mpr ⟨hwy_mem, hwy_notUN⟩)]
                have hpos : 0 < ((L.filter fun f => f.card = 2 ∧ y ∈ f) \ Finset.univ.biUnion N).card :=
                  card_pos.mpr ⟨{w, y}, mem_sdiff.mpr ⟨hwy_mem, hwy_notUN⟩⟩
                omega
              · -- x ∉ {w, y, z}, so x ∉ ed and x ∉ {w, y} => rem N' x = rem N x!
                have hx_not_ed : x ∉ ed := by rw [hed_eq]; simp [hxy, hxz]
                dsimp only [rem]; rw [hUN'_eq]
                refine card_le_card fun f hf => ?_
                obtain ⟨hfL, hfnot⟩ := mem_sdiff.mp hf
                refine mem_sdiff.mpr ⟨hfL, fun hfUN => hfnot ?_⟩
                have hfne : f ≠ ed := fun h => hx_not_ed (h ▸ (mem_filter.mp hfL).2.2)
                exact mem_insert_of_mem (mem_erase.mpr ⟨hfne, hfUN⟩)
            exact hle.trans (hN_P x hx)
        -- Compare Phi N' vs Phi N!
        have hrem_other : ∀ x : Fin 13, x ≠ w → x ≠ z → rem N' x ≤ rem N x := by
          intro x hxw hxz
          by_cases hxy : x = y
          · rcases hxy.symm with rfl
            dsimp only [rem]; rw [hUN'_eq]
            have hed_mem : ed ∈ (L.filter fun f => f.card = 2 ∧ y ∈ f) := mem_filter.mpr ⟨(mem_filter.mp (hN_sub c hedNc)).1, hed2, hy_ed⟩
            have hed_UN : ed ∈ Finset.univ.biUnion N := mem_biUnion.mpr ⟨c, mem_univ _, hedNc⟩
            have hwy_mem : ({w, y} : Block13) ∈ (L.filter fun f => f.card = 2 ∧ y ∈ f) := mem_filter.mpr ⟨hwyL, hwy2, mem_insert_of_mem (mem_singleton_self _)⟩
            have hwy_ne : ({w, y} : Block13) ≠ ed := fun h => hw_not_UN c ed hedNc (h ▸ mem_insert_self _ _)
            have heq : ((L.filter fun f => f.card = 2 ∧ y ∈ f) \ insert {w, y} ((Finset.univ.biUnion N).erase ed)) =
                insert ed (((L.filter fun f => f.card = 2 ∧ y ∈ f) \ Finset.univ.biUnion N).erase {w, y}) := by
              ext f; simp only [mem_sdiff, mem_insert, mem_erase]
              constructor
              · intro ⟨hfL, hfnot⟩; push Not at hfnot
                by_cases hfe : f = ed; exact Or.inl hfe; exact Or.inr ⟨hfnot.1, hfL, hfnot.2 hfe⟩
              · rintro (rfl | ⟨hfw, hfL, hfnot⟩)
                · exact ⟨hed_mem, by intro h; rcases h with h | ⟨h, _⟩; exact hwy_ne h.symm; exact h rfl⟩
                · exact ⟨hfL, by intro h; rcases h with rfl | ⟨_, h⟩; exact hfw rfl; exact hfnot h⟩
            rw [heq, card_insert_of_notMem (by simp [hed_UN]),
              card_erase_of_mem (mem_sdiff.mpr ⟨hwy_mem, hwy_notUN⟩)]
            have hpos : 0 < ((L.filter fun f => f.card = 2 ∧ y ∈ f) \ Finset.univ.biUnion N).card :=
              card_pos.mpr ⟨{w, y}, mem_sdiff.mpr ⟨hwy_mem, hwy_notUN⟩⟩
            omega
          · have hx_not_ed : x ∉ ed := by rw [hed_eq]; simp [hxy, hxz]
            dsimp only [rem]; rw [hUN'_eq]
            refine card_le_card fun f hf => ?_
            obtain ⟨hfL, hfnot⟩ := mem_sdiff.mp hf
            refine mem_sdiff.mpr ⟨hfL, fun hfUN => hfnot ?_⟩
            have hfne : f ≠ ed := fun h => hx_not_ed (h ▸ (mem_filter.mp hfL).2.2)
            exact mem_insert_of_mem (mem_erase.mpr ⟨hfne, hfUN⟩)
        have hrem_w : rem N' w + 1 = rem N w := by
          dsimp only [rem]; rw [hUN'_eq]
          have hmem : ({w, y} : Block13) ∈ (L.filter fun f => f.card = 2 ∧ w ∈ f) \ Finset.univ.biUnion N :=
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwyL, hwy2, mem_insert_self _ _⟩, hwy_notUN⟩
          have heq : ((L.filter fun f => f.card = 2 ∧ w ∈ f) \ insert {w, y} ((Finset.univ.biUnion N).erase ed)) =
              ((L.filter fun f => f.card = 2 ∧ w ∈ f) \ Finset.univ.biUnion N).erase {w, y} := by
            ext f; simp only [mem_sdiff, mem_insert, mem_erase]
            constructor
            · intro ⟨hfL, hfnot⟩; push Not at hfnot
              have hne : f ≠ ed := fun h => hw_not_UN c ed hedNc (h ▸ (mem_filter.mp hfL).2.2)
              exact ⟨hfnot.1, hfL, hfnot.2 hne⟩
            · intro ⟨hfw, hfL, hfnot⟩; exact ⟨hfL, by intro h; rcases h with rfl | ⟨_, h⟩; exact hfw rfl; exact hfnot h⟩
          rw [heq, card_erase_of_mem hmem]; omega
        have hrem_z : rem N' z ≤ rem N z + 1 := by
          dsimp only [rem]; rw [hUN'_eq]
          have hsub : ((L.filter fun f => f.card = 2 ∧ z ∈ f) \ insert {w, y} ((Finset.univ.biUnion N).erase ed)) ⊆
              insert ed ((L.filter fun f => f.card = 2 ∧ z ∈ f) \ Finset.univ.biUnion N) := by
            intro f hf; obtain ⟨hfL, hfnot⟩ := mem_sdiff.mp hf
            by_cases hfe : f = ed
            · rw [hfe]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hfL, fun h => hfnot (mem_insert_of_mem (mem_erase.mpr ⟨hfe, h⟩))⟩)
          exact (card_le_card hsub).trans (card_insert_le _ _)
        have hzw : z ≠ w := fun h => hw_not_UN c ed hedNc (h ▸ hz_ed)
        have hPhi_lt : Phi N' + 1 ≤ Phi N := by
          dsimp only [Phi]
          rw [← add_sum_erase _ _ (mem_univ w), ← add_sum_erase _ _ (mem_univ w)]
          have hz_er : z ∈ Finset.univ.erase w := mem_erase.mpr ⟨hzw, mem_univ z⟩
          rw [← add_sum_erase _ _ hz_er, ← add_sum_erase _ _ hz_er]
          have hrest : ∑ x ∈ (Finset.univ.erase w).erase z, (rem N' x - 5) ≤
              ∑ x ∈ (Finset.univ.erase w).erase z, (rem N x - 5) :=
            sum_le_sum fun x hx => Nat.sub_le_sub_right
              (hrem_other x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1) 5
          omega
        have hU_eq : (Finset.univ.biUnion N').card = (Finset.univ.biUnion N).card := by
          rw [hUN'_eq]
          have hed_UN : ed ∈ Finset.univ.biUnion N := mem_biUnion.mpr ⟨c, mem_univ _, hedNc⟩
          have hwy_not_er : ({w, y} : Block13) ∉ (Finset.univ.biUnion N).erase ed :=
            fun h => hwy_notUN (mem_erase.mp h).2
          rw [card_insert_of_notMem hwy_not_er, card_erase_of_mem hed_UN]
          have hpos : 0 < (Finset.univ.biUnion N).card := card_pos.mpr ⟨ed, hed_UN⟩
          omega
        have hmin := hN_min N' hN'_val
        change 100 * Phi N + (78 - (Finset.univ.biUnion N).card) ≤
               100 * Phi N' + (78 - (Finset.univ.biUnion N').card) at hmin
        rw [hU_eq] at hmin; omega
      -- From rem N z ≥ 5 and z ∉ P, deduce z ∈ Q ∪ R, d3 z = 0, deg_N z = 1!
      have hz_12 : d2of L z + 3 * d4of L z + 2 * d3of L z = 12 := by convert deg_eq_12_gen L hsize hlin hcov hb4 z
      have hz_degN_ge1 : 1 ≤ ((L.filter fun f => f.card = 2 ∧ z ∈ f) ∩ Finset.univ.biUnion N).card := by
        have heL2 := hN_sub c hedNc
        exact card_pos.mpr ⟨ed, mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hz_ed⟩,
          mem_biUnion.mpr ⟨c, mem_univ _, hedNc⟩⟩⟩
      have hz_sp := card_sdiff_add_card_inter (L.filter fun f => f.card = 2 ∧ z ∈ f) (Finset.univ.biUnion N)
      have hz_card_eq : (L.filter fun f => f.card = 2 ∧ z ∈ f).card = d2of L z := rfl
      have hz_d2_ge6 : 6 ≤ d2of L z := by dsimp only [rem] at hrem_z5; omega
      let z0 : Fin 13 := e.symm z
      have hz_eq : e z0 = z := e.apply_symm_apply z
      have hz0_lt11 : z0.1 < 11 := by
        by_contra hge
        have h1112 : z0 = 11 ∨ z0 = 12 := by
          have : z0.1 = 11 ∨ z0.1 = 12 := by omega
          rcases this with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have hz_in : z ∈ ({e 11, e 12} : Block13) := by rcases h1112 with h | h <;> rw [← hz_eq, h] <;> simp
        rw [← huv_set] at hz_in; exact hzP hz_in
      have hz_d4_eq : d4of L z = if z0.1 < 9 then 2 else 3 := by rw [← hz_eq, hd4_iso z0]; split_ifs <;> omega
      have hz0_lt9 : z0.1 < 9 := by by_contra hge; rw [if_neg hge] at hz_d4_eq; omega
      have hz_d4 : d4of L z = 2 := by rw [hz_d4_eq, if_pos hz0_lt9]
      have hz_d3 : d3of L z = 0 := by omega
      have hz_deg1 : ((L.filter fun f => f.card = 2 ∧ z ∈ f) ∩ Finset.univ.biUnion N).card = 1 := by
        dsimp only [rem] at hrem_z5; omega
      have hzw : z ≠ w := fun h => hw_not_UN c ed hedNc (h ▸ hz_ed)
      have hz0_ne : z0 ≠ w0 := fun h => hzw (by rw [← hz_eq, h, hw_eq])
      have hz_QR : z ∈ Q ∪ R := by
        by_cases hrc : w0.1 / 3 ≠ z0.1 / 3 ∧ w0.1 % 3 ≠ z0.1 % 3
        · exact mem_union_left _ (mem_image.mpr ⟨z0, mem_filter.mpr ⟨mem_univ _, hz0_lt9, hrc.1, hrc.2⟩, hz_eq⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨z0, mem_filter.mpr ⟨mem_univ _, hz0_lt9, hz0_ne, by omega⟩, hz_eq⟩)
      exact ⟨hz_QR, hz_d3, hz_deg1⟩
  -- NOW DO THE PAIR COUNT ON S_req = {(c, y) ∈ AvC ×ˢ N2w : y ∉ Uc c}!
  let S_req := (AvC ×ˢ N2w).filter fun p => p.2 ∉ Uc p.1
  -- Lower bound: S_req.card ≥ 28 - ∑_{y ∈ N2w} d3of L y
  have hS_lb : 28 ≤ S_req.card + ∑ y ∈ N2w, d3of L y := by
    have hcomp := card_filter_add_not (AvC ×ˢ N2w) (fun p => p.2 ∉ Uc p.1)
    rw [card_product, hAvC_card, hN2w_card] at hcomp
    have hneg_eq : ((AvC ×ˢ N2w).filter fun p => ¬ p.2 ∉ Uc p.1) = (AvC ×ˢ N2w).filter fun p => p.2 ∈ Uc p.1 := by
      ext p; simp
    rw [hneg_eq] at hcomp
    -- Bound #{(c, y) ∈ AvC ×ˢ N2w : y ∈ Uc c} ≤ ∑_{y ∈ N2w} (d4of L y + d3of L y) = 8 + ∑_{y ∈ N2w} d3of L y!
    have hhit_le : ((AvC ×ˢ N2w).filter fun p => p.2 ∈ Uc p.1).card ≤ ∑ y ∈ N2w, (d4of L y + d3of L y) := by
      have hbi : ((AvC ×ˢ N2w).filter fun p => p.2 ∈ Uc p.1) =
          N2w.biUnion fun y => (AvC.filter fun c => y ∈ Uc c).image fun c => (c, y) := by
        ext ⟨c, y⟩; simp only [mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hc, hy⟩, hyU⟩ => ⟨y, hy, c, ⟨hc, hyU⟩, rfl, rfl⟩,
               fun ⟨y', hy', c', ⟨hc', hyU'⟩, hc_eq, hy_eq⟩ => ⟨⟨hc_eq ▸ hc', hy_eq ▸ hy'⟩, hc_eq ▸ hy_eq ▸ hyU'⟩⟩
      rw [hbi, card_biUnion (fun y₁ _ y₂ _ hne => by
        show Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2; obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h2'⟩ := mem_image.mp h2
        exact hne (Prod.mk.inj h2').2.symm)]
      refine sum_le_sum fun y _ => ?_
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      -- Each c with y ∈ Uc c has a block A ∈ L3of L with y ∈ A.1 and c3 A = c!
      let L3y := (L3of L).attach.filter fun A => y ∈ A.1
      have hsub : AvC.filter (fun c => y ∈ Uc c) ⊆ L3y.image c3 := by
        intro c hc; obtain ⟨A, hA_fc, hyA⟩ := mem_biUnion.mp (mem_filter.mp hc).2
        exact mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hyA⟩, (mem_filter.mp hA_fc).2⟩
      have hL3y_card : L3y.card = d4of L y + d3of L y := by
        have h1 : L3y.image Subtype.val = (L.filter fun b => b.card = 4 ∧ y ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ y ∈ b) := by
          ext b; simp only [L3y, L3of, mem_image, mem_filter, mem_attach, true_and, mem_union, Subtype.exists]
          constructor
          · rintro ⟨b', ⟨hL, hge3⟩, hyb, rfl⟩; have := hb4 b' hL; by_cases h4 : b'.card = 4; left; exact ⟨hL, h4, hyb⟩; right; exact ⟨hL, by omega, hyb⟩
          · rintro (⟨hL, h4, hyb⟩ | ⟨hL, h3, hyb⟩); exact ⟨b, ⟨hL, by omega⟩, hyb, rfl⟩; exact ⟨b, ⟨hL, by omega⟩, hyb, rfl⟩
        have hdisj : Disjoint (L.filter fun b => b.card = 4 ∧ y ∈ b) (L.filter fun b => b.card = 3 ∧ y ∈ b) := by
          rw [Finset.disjoint_left]; intro b h4 h3; have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
        rw [← card_image_of_injective L3y Subtype.val_injective, h1, card_union_of_disjoint hdisj]
      exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq hL3y_card))
    have hsum_d4 : ∑ y ∈ N2w, d4of L y = 8 := by
      rw [sum_union hQ_disj_P, sum_pair huv]
      have hQ2 : ∑ y ∈ Q, d4of L y = 8 := by
        have : ∑ y ∈ Q, d4of L y = ∑ _y ∈ Q, 2 := sum_congr rfl fun y hy => by
          obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hy; rw [hd4_iso y0, if_pos (mem_filter.mp hy0).2.1]
        rw [this, sum_const, hQ_card, smul_eq_mul]
      have hu0 : d4of L u = 0 := by
        have : u = e 11 ∨ u = e 12 := by have := Finset.ext_iff.mp huv_set u; simpa using this
        rcases this with rfl | rfl <;> simp [hd4_iso]
      have hv0 : d4of L v = 0 := by
        have : v = e 11 ∨ v = e 12 := by have := Finset.ext_iff.mp huv_set v; simpa using this
        rcases this with rfl | rfl <;> simp [hd4_iso]
      omega
    rw [sum_add_distrib, hsum_d4] at hhit_le; dsimp only [S_req] at *; omega
  -- Upper bound on S_req.card: ≤ 2 + 2 * q0 + r0!
  let Q0_d3 := Q.filter fun z => d3of L z = 0
  let R0_d3 := R.filter fun z => d3of L z = 0
  -- Partition S_req into 3 pieces:
  -- S1: pairs (c, y) covered by {u, v} ∈ N c
  -- S2: pairs (c, y) covered by an edge in N c containing some z ∈ Q0_d3 with deg_N z = 1
  -- S3: pairs (c, y) covered by an edge in N c containing some z ∈ R0_d3 with deg_N z = 1
  let S1 := S_req.filter fun p => ({u, v} : Block13) ∈ N p.1 ∧ p.2 ∈ ({u, v} : Block13)
  let S2 := S_req.filter fun p => ∃ z ∈ Q0_d3, ((L.filter fun f => f.card = 2 ∧ z ∈ f) ∩ Finset.univ.biUnion N).card = 1 ∧
      ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed
  let S3 := S_req.filter fun p => ∃ z ∈ R0_d3, ((L.filter fun f => f.card = 2 ∧ z ∈ f) ∩ Finset.univ.biUnion N).card = 1 ∧
      ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed
  have hS_cov : S_req ⊆ S1 ∪ (S2 ∪ S3) := by
    intro ⟨c, y⟩ hp
    have hc := (mem_product.mp (mem_filter.mp hp).1).1
    have hy := (mem_product.mp (mem_filter.mp hp).1).2
    have hyUc := (mem_filter.mp hp).2
    obtain ⟨ed, hedNc, hy_ed, hed_z⟩ := hclaimA c hc y hy hyUc
    have hed2 : ed.card = 2 := (mem_filter.mp (hN_sub c hedNc)).2
    obtain ⟨z, hzy, hed_eq⟩ : ∃ z, z ≠ y ∧ ed = {y, z} := by
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hed2
      rw [heq] at hy_ed; simp only [mem_insert, mem_singleton] at hy_ed
      rcases hy_ed with rfl | rfl; exact ⟨b, hab.symm, heq⟩; exact ⟨a, hab, by rw [heq, Finset.pair_comm]⟩
    have hz_ed : z ∈ ed := hed_eq ▸ mem_insert_of_mem (mem_singleton_self z)
    rcases hed_z z hz_ed hzy with hzP | ⟨hzQR, hzd3, hzdeg1⟩
    · by_cases hyP : y ∈ ({u, v} : Finset (Fin 13))
      · -- Both y, z ∈ {u, v}, y ≠ z => ed = {u, v}!
        have heq_uv : ed = {u, v} := by
          have hsub : ed ⊆ {u, v} := by rw [hed_eq]; intro q hq; simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl; exact hyP; exact hzP
          exact eq_of_subset_of_card_le hsub (by rw [hed2, card_pair huv])
        exact mem_union_left _ (mem_filter.mpr ⟨hp, heq_uv ▸ hedNc, hyP⟩)
      · -- y ∈ Q, z ∈ {u, v}! Then z ∈ N2w and z ∉ Uc c (since ed ∈ N c is disjoint from Uc c)!
        have hz_N2w : z ∈ N2w := mem_union_right _ hzP
        have hz_notUc : z ∉ Uc c := by
          intro hzUc; obtain ⟨A, hA_fc, hzA⟩ := mem_biUnion.mp hzUc
          exact Finset.disjoint_left.mp (hN_disjB A ed ((mem_filter.mp hA_fc).2.symm ▸ hedNc)) hzA hz_ed
        -- Apply hclaimA to (c, z): the unique edge in N c covering z IS ed = {y, z}, so y ∉ P gives y ∈ Q0_d3 ∧ deg_N y = 1!
        obtain ⟨ed', hed'Nc, hz_ed', hed'_y⟩ := hclaimA c hc z hz_N2w hz_notUc
        have hed'_eq : ed' = ed := by
          by_contra hne
          exact Finset.disjoint_left.mp (hN_match c ed' hed'Nc ed hedNc hne) hz_ed' hz_ed
        subst hed'_eq
        rcases hed'_y y hy_ed hzy.symm with hyP' | ⟨hyQR, hyd3, hydeg1⟩
        · exact absurd hyP' hyP
        · have hyQ : y ∈ Q := by rcases mem_union.mp hy with h | h; exact h; exact absurd h hyP
          exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, y, mem_filter.mpr ⟨hyQ, hyd3⟩, hydeg1, ed', hed'Nc, hy_ed, hy_ed⟩))
    · rcases mem_union.mp hzQR with hzQ | hzR
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, z, mem_filter.mpr ⟨hzQ, hzd3⟩, hzdeg1, ed, hedNc, hy_ed, hz_ed⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, z, mem_filter.mpr ⟨hzR, hzd3⟩, hzdeg1, ed, hedNc, hy_ed, hz_ed⟩))
  -- Bound S1.card ≤ 2!
  have hS1_le2 : S1.card ≤ 2 := by
    by_cases hex : ∃ c0 : Fin 8, ({u, v} : Block13) ∈ N c0
    · obtain ⟨c0, hc0⟩ := hex
      have hsub : S1 ⊆ {(c0, u), (c0, v)} := by
        intro ⟨c, y⟩ hp
        obtain ⟨_, huv_c, hy_uv⟩ := mem_filter.mp hp
        have hceq : c = c0 := by
          by_contra hne; exact Finset.disjoint_left.mp (hN_pdisj c c0 hne) huv_c hc0
        subst hceq; simp only [mem_insert, mem_singleton] at hy_uv ⊢
        rcases hy_uv with rfl | rfl; left; rfl; right; rfl
      exact (card_le_card hsub).trans card_le_two
    · have h0 : S1 = ∅ := by
        ext ⟨c, y⟩; simp only [S1, mem_filter, notMem_empty, iff_false, not_and]
        intro _ hc; exact absurd ⟨c, hc⟩ hex
      rw [h0]; simp
  -- Bound S2.card ≤ 2 * Q0_d3.card!
  have hS2_le : S2.card ≤ 2 * Q0_d3.card := by
    let Q1 := Q0_d3.filter fun z => ((L.filter fun f => f.card = 2 ∧ z ∈ f) ∩ Finset.univ.biUnion N).card = 1
    have hsub : S2 ⊆ Q1.biUnion fun z => S2.filter fun p => ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed := by
      intro p hp; obtain ⟨_, z, hzQ, hz1, ed, hed, hy, hz⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨hzQ, hz1⟩, mem_filter.mpr ⟨hp, ed, hed, hy, hz⟩⟩
    have hterm : ∀ z ∈ Q1, (S2.filter fun p => ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed).card ≤ 2 := by
      intro z hz
      have hz1 := (mem_filter.mp hz).2
      obtain ⟨ed0, hed0_eq⟩ := Finset.card_eq_one.mp hz1
      have hed0_in : ed0 ∈ (L.filter fun f => f.card = 2 ∧ z ∈ f) ∩ Finset.univ.biUnion N := by rw [hed0_eq]; simp
      have hed0_2 : ed0.card = 2 := (mem_filter.mp (mem_inter.mp hed0_in).1).2.1
      obtain ⟨c0, _, hc0⟩ := mem_biUnion.mp (mem_inter.mp hed0_in).2
      have hsub_z : (S2.filter fun p => ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed) ⊆ ed0.image fun y => (c0, y) := by
        intro ⟨c, y⟩ hp
        obtain ⟨_, ed, hedNc, hy_ed, hz_ed⟩ := mem_filter.mp hp
        have hed_in : ed ∈ (L.filter fun f => f.card = 2 ∧ z ∈ f) ∩ Finset.univ.biUnion N :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hN_sub c hedNc)).1, (mem_filter.mp (hN_sub c hedNc)).2, hz_ed⟩,
            mem_biUnion.mpr ⟨c, mem_univ _, hedNc⟩⟩
        rw [hed0_eq, mem_singleton] at hed_in; subst hed_in
        have hceq : c = c0 := by by_contra hne; exact Finset.disjoint_left.mp (hN_pdisj c c0 hne) hedNc hc0
        subst hceq; exact mem_image.mpr ⟨y, hy_ed, rfl⟩
      exact (card_le_card hsub_z).trans (card_image_le.trans (le_of_eq hed0_2))
    calc S2.card ≤ (Q1.biUnion fun z => S2.filter fun p => ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed).card := card_le_card hsub
      _ ≤ ∑ z ∈ Q1, (S2.filter fun p => ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed).card := card_biUnion_le
      _ ≤ ∑ _z ∈ Q1, 2 := sum_le_sum hterm
      _ = 2 * Q1.card := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ 2 * Q0_d3.card := by have : Q1.card ≤ Q0_d3.card := card_le_card (filter_subset _ _); omega
  -- Bound S3.card ≤ R0_d3.card (each z ∈ R is NOT in N2w, so ed = {y, z} gives ONLY ONE y ∈ N2w!)
  have hS3_le : S3.card ≤ R0_d3.card := by
    let R1 := R0_d3.filter fun z => ((L.filter fun f => f.card = 2 ∧ z ∈ f) ∩ Finset.univ.biUnion N).card = 1
    have hsub : S3 ⊆ R1.biUnion fun z => S3.filter fun p => ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed := by
      intro p hp; obtain ⟨_, z, hzR, hz1, ed, hed, hy, hz⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨hzR, hz1⟩, mem_filter.mpr ⟨hp, ed, hed, hy, hz⟩⟩
    have hR_not_N2w : ∀ z ∈ R, z ∉ N2w := by
      intro z hzR hzN
      obtain ⟨z0, hz0, rfl⟩ := mem_image.mp hzR
      rcases mem_union.mp hzN with hzQ | hzP
      · obtain ⟨y0, hy0, hyeq⟩ := mem_image.mp hzQ
        have := e.injective hyeq; subst this
        have h1 := (mem_filter.mp hz0).2.2.2; have h2 := (mem_filter.mp hy0).2.2; tauto
      · rw [huv_set] at hzP; simp only [mem_insert, mem_singleton] at hzP
        have hz0_lt9 := (mem_filter.mp hz0).2.1
        rcases hzP with h | h <;> { have := e.injective h; subst this; simp at hz0_lt9 }
    have hterm : ∀ z ∈ R1, (S3.filter fun p => ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed).card ≤ 1 := by
      intro z hz
      have hz1 := (mem_filter.mp hz).2
      have hzR : z ∈ R := (mem_filter.mp (mem_filter.mp hz).1).1
      obtain ⟨ed0, hed0_eq⟩ := Finset.card_eq_one.mp hz1
      have hed0_in : ed0 ∈ (L.filter fun f => f.card = 2 ∧ z ∈ f) ∩ Finset.univ.biUnion N := by rw [hed0_eq]; simp
      have hed0_2 : ed0.card = 2 := (mem_filter.mp (mem_inter.mp hed0_in).1).2.1
      have hz_ed0 : z ∈ ed0 := (mem_filter.mp (mem_inter.mp hed0_in).1).2.2
      obtain ⟨c0, _, hc0⟩ := mem_biUnion.mp (mem_inter.mp hed0_in).2
      have hsub_z : (S3.filter fun p => ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed) ⊆ (ed0.erase z).image fun y => (c0, y) := by
        intro ⟨c, y⟩ hp
        obtain ⟨hp3, ed, hedNc, hy_ed, hz_ed⟩ := mem_filter.mp hp
        have hy_N2w : y ∈ N2w := (mem_product.mp (mem_filter.mp (mem_filter.mp hp3).1).1).2
        have hyz : y ≠ z := fun h => hR_not_N2w z hzR (h ▸ hy_N2w)
        have hed_in : ed ∈ (L.filter fun f => f.card = 2 ∧ z ∈ f) ∩ Finset.univ.biUnion N :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hN_sub c hedNc)).1, (mem_filter.mp (hN_sub c hedNc)).2, hz_ed⟩,
            mem_biUnion.mpr ⟨c, mem_univ _, hedNc⟩⟩
        rw [hed0_eq, mem_singleton] at hed_in; subst hed_in
        have hceq : c = c0 := by by_contra hne; exact Finset.disjoint_left.mp (hN_pdisj c c0 hne) hedNc hc0
        subst hceq; exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hyz, hy_ed⟩, rfl⟩
      exact (card_le_card hsub_z).trans (card_image_le.trans (by rw [card_erase_of_mem hz_ed0, hed0_2]))
    calc S3.card ≤ (R1.biUnion fun z => S3.filter fun p => ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed).card := card_le_card hsub
      _ ≤ ∑ z ∈ R1, (S3.filter fun p => ∃ ed ∈ N p.1, p.2 ∈ ed ∧ z ∈ ed).card := card_biUnion_le
      _ ≤ ∑ _z ∈ R1, 1 := sum_le_sum hterm
      _ = R1.card := by simp
      _ ≤ R0_d3.card := card_le_card (filter_subset _ _)
  -- Final 12 + 4 + 8 = 24 < 26!
  have hQ_12 : ∑ y ∈ Q, d3of L y + 2 * Q0_d3.card ≤ 12 := by
    have hq_eq : 2 * Q0_d3.card = ∑ y ∈ Q, (if d3of L y = 0 then 2 else 0) := by
      rw [sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul]; ring
    rw [hq_eq, ← sum_add_distrib]
    calc ∑ y ∈ Q, (d3of L y + if d3of L y = 0 then 2 else 0)
      _ ≤ ∑ _y ∈ Q, 3 := sum_le_sum fun y hy => by
        obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hy
        have hy_d4 : d4of L (e y0) = 2 := by rw [hd4_iso y0, if_pos (mem_filter.mp hy0).2.1]
        have hy_12 : d2of L (e y0) + 3 * d4of L (e y0) + 2 * d3of L (e y0) = 12 := by
          convert deg_eq_12_gen L hsize hlin hcov hb4 (e y0)
        split_ifs <;> omega
      _ = 12 := by rw [sum_const, hQ_card, smul_eq_mul]
  have hR_4 : R0_d3.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (le_of_eq hR_card)
  have huv_8 : d3of L u + d3of L v ≤ 8 := by
    let L3u := L.filter fun b => b.card = 3 ∧ u ∈ b
    let L3v := L.filter fun b => b.card = 3 ∧ v ∈ b
    have hinter_le1 : (L3u ∩ L3v).card ≤ 1 := card_le_one.mpr fun a ha b hb => by
      by_contra hne
      have ha1 := mem_filter.mp (mem_inter.mp ha).1; have ha2 := mem_filter.mp (mem_inter.mp ha).2
      have hb1 := mem_filter.mp (mem_inter.mp hb).1; have hb2 := mem_filter.mp (mem_inter.mp hb).2
      have h1 := hlin a ha1.1 b hb1.1 hne
      have hsub : ({u, v} : Block13) ⊆ a ∩ b := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact mem_inter.mpr ⟨ha1.2.2, hb1.2.2⟩; exact mem_inter.mpr ⟨ha2.2.2, hb2.2.2⟩
      have := card_le_card hsub; rw [card_pair huv] at this; omega
    have hun_le7 : (L3u ∪ L3v).card ≤ 7 := by
      have hL4_card : (L4of L).card = 6 := by
        rw [hL4_iso, card_image_of_injective _ (fun A B h => by
          ext z; have hz := Finset.ext_iff.mp h (e z); simpa [mem_image] using hz), stdL4_card]
      have hdisj : Disjoint (L3u ∪ L3v) (L4of L) := by
        rw [Finset.disjoint_left]; intro b hb h4
        have h3 : b.card = 3 := by rcases mem_union.mp hb with h | h; exact (mem_filter.mp h).2.1; exact (mem_filter.mp h).2.1
        have := (mem_filter.mp h4).2; omega
      have hsub : (L3u ∪ L3v) ∪ L4of L ⊆ L3of L := by
        intro b hb; rcases mem_union.mp hb with h | h
        · rcases mem_union.mp h with h1 | h1 <;> exact mem_filter.mpr ⟨(mem_filter.mp h1).1, by have := (mem_filter.mp h1).2.1; omega⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp h).1, by have := (mem_filter.mp h).2; omega⟩
      have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, hL4_card] at hle; omega
    have hadd := card_union_add_card_inter L3u L3v
    have hu_eq : L3u.card = d3of L u := rfl
    have hv_eq : L3v.card = d3of L v := rfl
    omega
  have hS_ub : S_req.card ≤ 2 + 2 * Q0_d3.card + R0_d3.card := by
    have h1 := (card_le_card hS_cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    omega
  have hsum_N2 : ∑ y ∈ N2w, d3of L y = ∑ y ∈ Q, d3of L y + d3of L u + d3of L v := by
    rw [sum_union hQ_disj_P, sum_pair huv]; ring
  omega

/-- **Closure of `W0 = 2` given any proper 8-coloring `c3` with `L4 → 0..5`**. -/
lemma close_n4_6_W0_2_of_col8 (L : Finset Block13)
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
    (hL3_le13 : (L3of L).card ≤ 13)
    (e : Fin 13 ≃ Fin 13)
    (hL4_iso : L4of L = stdL4.image (fun B => B.image e))
    (hd4_iso : ∀ v : Fin 13, d4of L (e v) = if v.1 < 9 then 2 else if v.1 < 11 then 3 else 0)
    (c3 : ↑(L3of L) → Fin 8)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_L4 : ∀ A : ↑(L3of L), A.1.card = 4 → (c3 A).1 < 6) :
    False := by
  -- Pick u, v ∈ {e 11, e 12} with d3 u ≤ d3 v!
  let u : Fin 13 := if d3of L (e 11) ≤ d3of L (e 12) then e 11 else e 12
  let v : Fin 13 := if d3of L (e 11) ≤ d3of L (e 12) then e 12 else e 11
  have huv_ne : u ≠ v := by
    dsimp only [u, v]; split_ifs
    · exact fun h => by have := e.injective h; simp at this
    · exact fun h => by have := e.injective h; simp at this
  have huv_set : ({u, v} : Finset (Fin 13)) = {e 11, e 12} := by
    dsimp only [u, v]; split_ifs; rfl; exact Finset.pair_comm _ _
  have hdu_le_dv : d3of L u ≤ d3of L v := by dsimp only [u, v]; split_ifs <;> omega
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_u, hN0_v⟩ :=
    w0_2_precover_uv L hsize hlin hcov hb4 hL3_le13 e hL4_iso hd4_iso c3 hc3 hc3_L4 u v huv_set huv_ne hdu_le_dv
  refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 N0
    hN0_sub hN0_match hN0_disjB hN0_pdisj {u, v} u ?_ ?_ ?_ ?_
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl; exact hN0_u; exact hN0_v.trans (by omega)
  · intro x hx hne; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl; exact absurd rfl hne; exact hN0_v
  · intro a ha b hb _
    have hge2 : ∀ x : Fin 13, x ∉ ({u, v} : Finset (Fin 13)) → 2 ≤ d4of L x := fun x hx => by
      have hx_eq : e (e.symm x) = x := e.apply_symm_apply x
      rw [← hx_eq, hd4_iso (e.symm x)]
      have hlt11 : (e.symm x).1 < 11 := by
        by_contra hge
        have h1112 : e.symm x = 11 ∨ e.symm x = 12 := by
          have : (e.symm x).1 = 11 ∨ (e.symm x).1 = 12 := by omega
          rcases this with h | h; left; exact Fin.ext h; right; exact Fin.ext h
        have hin : x ∈ ({e 11, e 12} : Block13) := by rcases h1112 with h | h <;> rw [← hx_eq, h] <;> simp
        rw [← huv_set] at hin; exact hx hin
      split_ifs <;> omega
    have ha2 := hge2 a ha; have hb2 := hge2 b hb
    have hgoal : 8 - 2 < (2 * d4of L a + d3of L a) + (2 * d4of L b + d3of L b) := by omega
    convert hgoal
  · intro N _ _ _ _ hval hmin w hw
    exact w0_2_no_over L hsize hlin hcov hb4 hL3_le13 e hL4_iso hd4_iso c3 hc3 u v huv_set huv_ne N0 N hval hmin w hw

end E19N46W02

open Finset
open E19H43Core

namespace E19N46W02

/-- The 18 valid grid pairs `(a, b)` on `Fin 9` with `a < b`, different row and different col. -/
def p18V (p : Fin 18) : Fin 9 × Fin 9 :=
  match p.1 with
  | 0 => (0, 4) | 1 => (0, 5) | 2 => (0, 7) | 3 => (0, 8)
  | 4 => (1, 3) | 5 => (1, 5) | 6 => (1, 6) | 7 => (1, 8)
  | 8 => (2, 3) | 9 => (2, 4) | 10 => (2, 6) | 11 => (2, 7)
  | 12 => (3, 7) | 13 => (3, 8) | 14 => (4, 6) | 15 => (4, 8)
  | 16 => (5, 6) | _ => (5, 7)

def p18Bit (p : Fin 18) : ℕ :=
  (1 <<< (p18V p).1.1) ||| (1 <<< (p18V p).2.1)

def p18Disj (p q : Fin 18) : Bool :=
  (p18Bit p &&& p18Bit q) == 0

def p18Row (p : Fin 18) : Fin 6 :=
  ⟨3 - (p18V p).1.1 / 3 - (p18V p).2.1 / 3, by fin_cases p <;> decide⟩

def p18Col (p : Fin 18) : Fin 6 :=
  ⟨3 + (3 - (p18V p).1.1 % 3 - (p18V p).2.1 % 3), by fin_cases p <;> decide⟩

def p18AvList (p : Fin 18) : List (Fin 6) :=
  [p18Row p, p18Col p]

def p18Av (p : Fin 18) : Finset (Fin 6) :=
  {p18Row p, p18Col p}

lemma mem_p18AvList_iff (p : Fin 18) (c : Fin 6) :
    c ∈ p18AvList p ↔ c ∈ p18Av p := by
  simp [p18AvList, p18Av]

def p18Set (p : Fin 18) : Finset (Fin 9) :=
  {(p18V p).1, (p18V p).2}

def p18Blk (p : Fin 18) (w : Fin 13) : Block13 :=
  {⟨(p18V p).1.1, by omega⟩, ⟨(p18V p).2.1, by omega⟩, w}

lemma p18_props : ∀ p : Fin 18,
    (p18V p).1.1 < (p18V p).2.1 ∧
    (p18V p).1.1 / 3 ≠ (p18V p).2.1 / 3 ∧
    (p18V p).1.1 % 3 ≠ (p18V p).2.1 % 3 := by
  decide

lemma p18_disj_iff (p q : Fin 18) :
    p18Disj p q = true ↔ Disjoint (p18Set p) (p18Set q) := by
  fin_cases p <;> fin_cases q <;> decide

lemma p18_disj_symm (p q : Fin 18) : p18Disj p q = p18Disj q p := by
  fin_cases p <;> fin_cases q <;> decide

lemma p18_set_inj : Function.Injective p18Set := by
  intro p q h
  fin_cases p <;> fin_cases q <;> first | rfl | (exfalso; revert h; decide)

lemma p18_of_grid_pair (a b : Fin 9) (hab : a ≠ b)
    (hr : a.1 / 3 ≠ b.1 / 3) (hc : a.1 % 3 ≠ b.1 % 3) :
    ∃ p : Fin 18, p18Set p = {a, b} := by
  fin_cases a <;> fin_cases b <;> simp_all <;>
    first
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
    | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩
    | exact ⟨8, by decide⟩ | exact ⟨9, by decide⟩ | exact ⟨10, by decide⟩ | exact ⟨11, by decide⟩
    | exact ⟨12, by decide⟩ | exact ⟨13, by decide⟩ | exact ⟨14, by decide⟩ | exact ⟨15, by decide⟩
    | exact ⟨16, by decide⟩ | exact ⟨17, by decide⟩

lemma p18_av_disj_stdL4 (p : Fin 18) (w : Fin 13) (hw : w = 11 ∨ w = 12) (c : Fin 6)
    (hc : c ∈ p18Av p) :
    Disjoint (p18Blk p w) (stdL4Fn c) := by
  revert hc
  rcases hw with rfl | rfl <;> fin_cases p <;> fin_cases c <;> decide

/-- Computable test: does `L` contain a pairwise-disjoint matching of size `k` disjoint from `used`? -/
def hasMatch : ℕ → ℕ → List (Fin 18) → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | k + 1, used, p :: ps =>
    let m := p18Bit p
    ((used &&& m == 0) && hasMatch k (used ||| m) ps) || hasMatch (k + 1) used ps

lemma bit_and_or_zero (a b c : ℕ) (h1 : (a &&& c) = 0) (h2 : (b &&& c) = 0) :
    ((a ||| b) &&& c) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  have ha := congrArg (fun n => Nat.testBit n i) h1
  have hb := congrArg (fun n => Nat.testBit n i) h2
  simp only [Nat.testBit_and, Nat.zero_testBit] at ha hb
  cases hci : Nat.testBit c i <;> simp_all

lemma hasMatch_of_matching : ∀ (L : List (Fin 18)) (S : Finset (Fin 18)) (used : ℕ),
    (∀ p ∈ S, p ∈ L) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p18Disj p q = true) →
    (∀ p ∈ S, (used &&& p18Bit p) = 0) →
    hasMatch S.card used L = true
  | [], S, used, hsub, _, _ => by
    have hSe : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => nomatch (hsub p hp)
    subst hSe; rfl
  | p :: ps, S, used, hsub, hdisj, hused => by
    by_cases hp : p ∈ S
    · have hcard : S.card = (S.erase p).card + 1 := (card_erase_add_one hp).symm
      rw [hcard]; dsimp only [hasMatch]
      have hu : (used &&& p18Bit p == 0) = true := beq_iff_eq.mpr (hused p hp)
      have hih : hasMatch (S.erase p).card (used ||| p18Bit p) ps = true := by
        refine hasMatch_of_matching ps (S.erase p) (used ||| p18Bit p) ?_ ?_ ?_
        · intro q hq
          have hqS := (mem_erase.mp hq).2
          rcases List.mem_cons.mp (hsub q hqS) with rfl | hqps
          · exact absurd rfl (mem_erase.mp hq).1
          · exact hqps
        · intro q1 hq1 q2 hq2 hne
          exact hdisj q1 (mem_erase.mp hq1).2 q2 (mem_erase.mp hq2).2 hne
        · intro q hq
          have hqne := (mem_erase.mp hq).1
          have hqS := (mem_erase.mp hq).2
          have hpq : (p18Bit p &&& p18Bit q) = 0 := beq_iff_eq.mp (hdisj p hp q hqS hqne.symm)
          exact bit_and_or_zero used (p18Bit p) (p18Bit q) (hused q hqS) hpq
      simp [hu, hih]
    · cases hcard : S.card with
      | zero => rfl
      | succ k =>
        dsimp only [hasMatch]
        have hih : hasMatch (k + 1) used ps = true := by
          rw [← hcard]
          refine hasMatch_of_matching ps S used ?_ hdisj hused
          intro q hq
          rcases List.mem_cons.mp (hsub q hq) with rfl | hqps
          · exact absurd hq hp
          · exact hqps
        simp [hih]

/-- Purely computable Dual Hall check on `Fin 6` bitmasks and `List (Fin 6)` allowed lists. -/
def maskPop6 (mask : ℕ) : ℕ :=
  ((List.finRange 6).filter fun c : Fin 6 => (mask &&& (1 <<< c.1)) != 0).length

def dualHallOk (maxU : ℕ) (allowed : Fin 18 → List (Fin 6)) (pool : List (Fin 18)) : Bool :=
  (List.range 64).all fun mask =>
    let k := maskPop6 mask
    if k < maxU then
      let B := pool.filter fun p => (allowed p).all fun c => (mask &&& (1 <<< c.1)) != 0
      !(hasMatch (k + 1) 0 B)
    else true

lemma mask6_bit_check : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (c : Fin 6),
    let mask := b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat
    ((mask &&& (1 <<< c.1)) != 0) =
      match c.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by
  decide

lemma exists_mask_of_finset6 (C : Finset (Fin 6)) :
    ∃ mask < 64, (∀ c : Fin 6, ((mask &&& (1 <<< c.1)) != 0) = decide (c ∈ C)) ∧ maskPop6 mask = C.card := by
  let b : Fin 6 → Bool := fun c => decide (c ∈ C)
  let mask := (b 0).toNat + 2 * (b 1).toNat + 4 * (b 2).toNat + 8 * (b 3).toNat + 16 * (b 4).toNat + 32 * (b 5).toNat
  have hlt : mask < 64 := by
    dsimp only [mask]; cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> cases b 4 <;> cases b 5 <;> decide
  have hbit : ∀ c : Fin 6, ((mask &&& (1 <<< c.1)) != 0) = decide (c ∈ C) := fun c => by
    have h := mask6_bit_check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) c
    dsimp only at h; change ((mask &&& (1 <<< c.1)) != 0) = _ at h
    rw [h]; fin_cases c <;> rfl
  have hpop : maskPop6 mask = C.card := by
    dsimp only [maskPop6]
    have hfilt : ((List.finRange 6).filter fun c : Fin 6 => (mask &&& (1 <<< c.1)) != 0) =
        ((List.finRange 6).filter fun c : Fin 6 => decide (c ∈ C)) := by
      congr 1; funext c; exact hbit c
    rw [hfilt]
    have hnodup : ((List.finRange 6).filter fun c : Fin 6 => decide (c ∈ C)).Nodup :=
      (List.nodup_finRange 6).filter _
    have hset : (((List.finRange 6).filter fun c : Fin 6 => decide (c ∈ C)).toFinset) = C := by
      ext c; simp
    rw [← List.toFinset_card_of_nodup hnodup, hset]
  exact ⟨mask, hlt, hbit, hpop⟩

lemma exists_inj_of_dualHallOk (maxU : ℕ) (allowed : Fin 18 → List (Fin 6)) (pool : List (Fin 18))
    (hok : dualHallOk maxU allowed pool = true)
    (U : Finset (Fin 18)) (hU_card : U.card ≤ maxU)
    (hU_pool : ∀ p ∈ U, p ∈ pool)
    (hU_match : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → p18Disj p q = true) :
    ∃ f : Fin 18 → Fin 6, (∀ p ∈ U, f p ∈ allowed p) ∧ Set.InjOn f U := by
  let alFin : Fin 18 → Finset (Fin 6) := fun p => (allowed p).toFinset
  have hhall : ∀ S : Finset (Fin 18), S ⊆ U → S.card ≤ (S.biUnion alFin).card := by
    intro S hSU
    set C := S.biUnion alFin
    by_cases hlt : C.card < maxU
    · by_contra hgt
      have hge : C.card + 1 ≤ S.card := by omega
      obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hge
      obtain ⟨mask, hmask_lt, hmask_bit, hmask_pop⟩ := exists_mask_of_finset6 C
      have hcheck := (List.all_eq_true.mp hok) mask (List.mem_range.mpr hmask_lt)
      dsimp only at hcheck
      rw [hmask_pop, if_pos hlt] at hcheck
      simp only [Bool.not_eq_true'] at hcheck
      have hm : hasMatch S'.card 0 (pool.filter fun p => (allowed p).all fun c => (mask &&& (1 <<< c.1)) != 0) = true := by
        refine hasMatch_of_matching _ S' 0 ?_ ?_ (fun _ _ => by simp)
        · intro p hp
          have hpS := hS'_sub hp
          have hpU := hSU hpS
          rw [List.mem_filter]
          refine ⟨hU_pool p hpU, List.all_eq_true.mpr fun c hc => ?_⟩
          rw [hmask_bit c, decide_eq_true_iff]
          exact mem_biUnion.mpr ⟨p, hpS, List.mem_toFinset.mpr hc⟩
        · intro p hp q hq hne
          exact hU_match p (hSU (hS'_sub hp)) q (hSU (hS'_sub hq)) hne
      rw [hS'_card] at hm; rw [hm] at hcheck; exact absurd hcheck (by decide)
    · have := card_le_card hSU; omega
  have hhall' : ∀ S : Finset ↑U, S.card ≤ (S.biUnion fun p => alFin p.1).card := by
    intro S
    have h1 := hhall (S.image Subtype.val) (by intro p hp; obtain ⟨q, _, rfl⟩ := mem_image.mp hp; exact q.2)
    rw [card_image_of_injective _ Subtype.val_injective] at h1
    have h2 : (S.image Subtype.val).biUnion alFin = S.biUnion fun p => alFin p.1 := by
      ext c; simp [mem_biUnion, mem_image]
    rw [h2] at h1; exact h1
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun p : ↑U => alFin p.1)).mp hhall'
  refine ⟨fun p => if hp : p ∈ U then g ⟨p, hp⟩ else 0, ?_, ?_⟩
  · intro p hp; simp only [dif_pos hp]; exact List.mem_toFinset.mp (hgmem ⟨p, hp⟩)
  · intro p hp q hq heq
    have hp' : p ∈ U := hp
    have hq' : q ∈ U := hq
    dsimp only at heq; rw [dif_pos hp', dif_pos hq'] at heq
    exact congrArg Subtype.val (hginj heq)

/-- Allowed colors for `u ∈ U` given a colored list `Vcol : List (Fin 18 × Fin 6)`. -/
def avWithV (Vcol : List (Fin 18 × Fin 6)) (p : Fin 18) : List (Fin 6) :=
  (p18AvList p).filter fun c => Vcol.all fun vc => p18Disj p vc.1 || (c != vc.2)

def poolExcept (banned : List (Fin 18)) : List (Fin 18) :=
  (List.finRange 18).filter fun p => !(banned.contains p)

lemma dh_V0 : dualHallOk 4 (avWithV []) (poolExcept []) = true := by decide
lemma dh_V1_one : dualHallOk 4 (avWithV [(0, 2)]) (poolExcept [0]) = true := by decide
lemma dh_V2_1 : dualHallOk 4 (avWithV [(0, 5), (4, 2)]) (poolExcept [0, 4]) = true := by decide
lemma dh_V2_2a : dualHallOk 4 (avWithV [(0, 5), (5, 2)]) (poolExcept [0, 5, 14]) = true := by decide
lemma dh_V2_2b : dualHallOk 4 (avWithV [(0, 2), (5, 3)]) (poolExcept [0, 5, 10]) = true := by decide
lemma dh_V2_3 : dualHallOk 4 (avWithV [(0, 2), (7, 1)]) (poolExcept [0, 7]) = true := by decide
lemma dh_V2_4a : dualHallOk 4 (avWithV [(0, 2), (11, 1)]) (poolExcept [0, 11, 1]) = true := by decide
lemma dh_V2_4b : dualHallOk 4 (avWithV [(0, 5), (11, 3)]) (poolExcept [0, 11, 17]) = true := by decide

/-- Grid symmetry `(r, c, tr)` acting on `Fin 9`, `Fin 18`, and `Fin 6`. -/
def gSym9 (r c : Equiv.Perm (Fin 3)) (tr : Bool) (x : Fin 9) : Fin 9 :=
  let rx : Fin 3 := r ⟨x.1 / 3, by omega⟩
  let cx : Fin 3 := c ⟨x.1 % 3, by omega⟩
  if tr then ⟨3 * cx.1 + rx.1, by omega⟩ else ⟨3 * rx.1 + cx.1, by omega⟩

def gSym6 (r c : Equiv.Perm (Fin 3)) (tr : Bool) (k : Fin 6) : Fin 6 :=
  if hk : k.1 < 3 then
    let r' := r ⟨k.1, hk⟩
    if tr then ⟨3 + r'.1, by omega⟩ else ⟨r'.1, by omega⟩
  else
    let c' := c ⟨k.1 - 3, by omega⟩
    if tr then ⟨c'.1, by omega⟩ else ⟨3 + c'.1, by omega⟩

lemma gSym9_inv (r c : Equiv.Perm (Fin 3)) (tr : Bool) :
    Function.LeftInverse
      (fun y => if tr then gSym9 c.symm r.symm true y else gSym9 r.symm c.symm false y)
      (gSym9 r c tr) := by
  intro x
  have hdiv : ∀ (a b : Fin 3), (⟨(3 * a.1 + b.1) / 3, by omega⟩ : Fin 3) = a := fun a b => Fin.ext (by dsimp; omega)
  have hmod : ∀ (a b : Fin 3), (⟨(3 * a.1 + b.1) % 3, by omega⟩ : Fin 3) = b := fun a b => Fin.ext (by dsimp; omega)
  cases tr <;> simp only [gSym9, Bool.false_eq_true, ↓reduceIte, hdiv, hmod, Equiv.symm_apply_apply]
  · exact Fin.ext (by dsimp; omega)
  · exact Fin.ext (by dsimp; omega)

lemma gSym9_inj (r c : Equiv.Perm (Fin 3)) (tr : Bool) : Function.Injective (gSym9 r c tr) :=
  (gSym9_inv r c tr).injective

lemma gSym6_inj (r c : Equiv.Perm (Fin 3)) (tr : Bool) : Function.Injective (gSym6 r c tr) := by
  intro a b hab
  cases tr <;> simp only [gSym6, Bool.false_eq_true, ↓reduceIte] at hab
  · split_ifs at hab with ha hb
    · have : (r ⟨a.1, ha⟩).1 = (r ⟨b.1, hb⟩).1 := by have := congrArg Fin.val hab; dsimp at this; omega
      have h1 := congrArg Fin.val (r.injective (Fin.ext this)); exact Fin.ext (by simpa using h1)
    · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
    · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
    · have : (c ⟨a.1 - 3, by omega⟩).1 = (c ⟨b.1 - 3, by omega⟩).1 := by have := congrArg Fin.val hab; dsimp at this; omega
      have h1 := congrArg Fin.val (c.injective (Fin.ext this)); dsimp at h1; exact Fin.ext (by omega)
  · split_ifs at hab with ha hb
    · have : (r ⟨a.1, ha⟩).1 = (r ⟨b.1, hb⟩).1 := by have := congrArg Fin.val hab; dsimp at this; omega
      have h1 := congrArg Fin.val (r.injective (Fin.ext this)); exact Fin.ext (by simpa using h1)
    · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
    · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
    · have : (c ⟨a.1 - 3, by omega⟩).1 = (c ⟨b.1 - 3, by omega⟩).1 := by have := congrArg Fin.val hab; dsimp at this; omega
      have h1 := congrArg Fin.val (c.injective (Fin.ext this)); dsimp at h1; exact Fin.ext (by omega)

noncomputable def gSym6_equiv (r c : Equiv.Perm (Fin 3)) (tr : Bool) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (gSym6 r c tr) (Finite.injective_iff_bijective.mp (gSym6_inj r c tr))

lemma gSym18_hab (r c : Equiv.Perm (Fin 3)) (tr : Bool) (p : Fin 18) :
    gSym9 r c tr (p18V p).1 ≠ gSym9 r c tr (p18V p).2 := fun h => by
  have := gSym9_inj r c tr h; have := (p18_props p).1; omega

lemma gSym18_hr (r c : Equiv.Perm (Fin 3)) (tr : Bool) (p : Fin 18) :
    (gSym9 r c tr (p18V p).1).1 / 3 ≠ (gSym9 r c tr (p18V p).2).1 / 3 := by
  have hp := p18_props p
  cases tr <;> simp only [gSym9, Bool.false_eq_true, ↓reduceIte]
  · intro h
    have h1 : (r ⟨(p18V p).1.1 / 3, by omega⟩).1 = (r ⟨(p18V p).2.1 / 3, by omega⟩).1 := by omega
    have := congrArg Fin.val (r.injective (Fin.ext h1)); dsimp at this; exact hp.2.1 this
  · intro h
    have h1 : (c ⟨(p18V p).1.1 % 3, by omega⟩).1 = (c ⟨(p18V p).2.1 % 3, by omega⟩).1 := by omega
    have := congrArg Fin.val (c.injective (Fin.ext h1)); dsimp at this; exact hp.2.2 this

lemma gSym18_hc (r c : Equiv.Perm (Fin 3)) (tr : Bool) (p : Fin 18) :
    (gSym9 r c tr (p18V p).1).1 % 3 ≠ (gSym9 r c tr (p18V p).2).1 % 3 := by
  have hp := p18_props p
  cases tr <;> simp only [gSym9, Bool.false_eq_true, ↓reduceIte]
  · intro h
    have h1 : (c ⟨(p18V p).1.1 % 3, by omega⟩).1 = (c ⟨(p18V p).2.1 % 3, by omega⟩).1 := by omega
    have := congrArg Fin.val (c.injective (Fin.ext h1)); dsimp at this; exact hp.2.2 this
  · intro h
    have h1 : (r ⟨(p18V p).1.1 / 3, by omega⟩).1 = (r ⟨(p18V p).2.1 / 3, by omega⟩).1 := by omega
    have := congrArg Fin.val (r.injective (Fin.ext h1)); dsimp at this; exact hp.2.1 this

/-- Induced action of `(r, c, tr)` on `Fin 18` via `p18Set`. -/
noncomputable def gSym18 (r c : Equiv.Perm (Fin 3)) (tr : Bool) (p : Fin 18) : Fin 18 :=
  (p18_of_grid_pair (gSym9 r c tr (p18V p).1) (gSym9 r c tr (p18V p).2)
    (gSym18_hab r c tr p) (gSym18_hr r c tr p) (gSym18_hc r c tr p)).choose

lemma gSym18_set (r c : Equiv.Perm (Fin 3)) (tr : Bool) (p : Fin 18) :
    p18Set (gSym18 r c tr p) = (p18Set p).image (gSym9 r c tr) := by
  have h := (p18_of_grid_pair (gSym9 r c tr (p18V p).1) (gSym9 r c tr (p18V p).2)
    (gSym18_hab r c tr p) (gSym18_hr r c tr p) (gSym18_hc r c tr p)).choose_spec
  change p18Set (gSym18 r c tr p) = {gSym9 r c tr (p18V p).1, gSym9 r c tr (p18V p).2} at h
  rw [h]; simp [p18Set]

lemma gSym18_inj (r c : Equiv.Perm (Fin 3)) (tr : Bool) : Function.Injective (gSym18 r c tr) := by
  intro p q h
  have h1 : (p18Set p).image (gSym9 r c tr) = (p18Set q).image (gSym9 r c tr) := by
    rw [← gSym18_set, ← gSym18_set, h]
  have h2 : p18Set p = p18Set q := by
    ext x
    have hx := Finset.ext_iff.mp h1 (gSym9 r c tr x)
    simp only [mem_image] at hx
    constructor
    · intro hxp; obtain ⟨y, hyq, hyx⟩ := hx.mp ⟨x, hxp, rfl⟩; exact (gSym9_inj r c tr hyx) ▸ hyq
    · intro hxq; obtain ⟨y, hyp, hyx⟩ := hx.mpr ⟨x, hxq, rfl⟩; exact (gSym9_inj r c tr hyx) ▸ hyp
  exact p18_set_inj h2

lemma gSym18_disj (r c : Equiv.Perm (Fin 3)) (tr : Bool) (p q : Fin 18) :
    p18Disj (gSym18 r c tr p) (gSym18 r c tr q) = p18Disj p q := by
  apply Bool.eq_iff_iff.mpr
  rw [p18_disj_iff, p18_disj_iff, gSym18_set, gSym18_set]
  constructor
  · intro hd; rw [Finset.disjoint_left]; intro x hxp hxq
    exact Finset.disjoint_left.mp hd (mem_image_of_mem _ hxp) (mem_image_of_mem _ hxq)
  · intro hd; rw [Finset.disjoint_left]; intro y hyp hyq
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp hyp
    obtain ⟨x2, hx2, heq⟩ := mem_image.mp hyq
    exact Finset.disjoint_left.mp hd hx1 ((gSym9_inj r c tr heq) ▸ hx2)

/-- Helper: sum of the 3 values of a permutation of `Fin 3` is 3, so `r (3 - a - b) = 3 - r a - r b`. -/
lemma perm3_compl (σ : Equiv.Perm (Fin 3)) (a b : Fin 3) (hab : a ≠ b) :
    (σ ⟨3 - a.1 - b.1, by omega⟩).1 = 3 - (σ a).1 - (σ b).1 := by
  have hsum : (σ 0).1 + (σ 1).1 + (σ 2).1 = 3 := by
    have h1 : ∑ x : Fin 3, (σ x).1 = ∑ x : Fin 3, x.1 := Equiv.sum_comp σ (fun x : Fin 3 => x.1)
    simp [Fin.sum_univ_three] at h1; exact h1
  let c : Fin 3 := ⟨3 - a.1 - b.1, by omega⟩
  have hca : c ≠ a := fun h => by have := congrArg Fin.val h; dsimp [c] at this; omega
  have hcb : c ≠ b := fun h => by have := congrArg Fin.val h; dsimp [c] at this; omega
  have htri : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
    refine eq_univ_of_card _ ?_
    rw [card_insert_of_notMem (by simp [hab, hca.symm]), card_insert_of_notMem (by simp [hcb.symm]), card_singleton]; rfl
  have hsum2 : ∑ x : Fin 3, (σ x).1 = (σ a).1 + (σ b).1 + (σ c).1 := by
    rw [← htri, sum_insert (by simp [hab, hca.symm]), sum_insert (by simp [hcb.symm]), sum_singleton]; ring
  have hsum3 : ∑ x : Fin 3, (σ x).1 = 3 := by simp [Fin.sum_univ_three, hsum]
  dsimp only [c] at hsum2; omega

lemma perm3_compl' (σ : Equiv.Perm (Fin 3)) (x y : ℕ) (hx : x < 3) (hy : y < 3) (hxy : x ≠ y) :
    (σ ⟨3 - x - y, by omega⟩).1 = 3 - (σ ⟨x, hx⟩).1 - (σ ⟨y, hy⟩).1 :=
  perm3_compl σ ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hxy (congrArg Fin.val h))

lemma gSym18_av (r c : Equiv.Perm (Fin 3)) (tr : Bool) (p : Fin 18) :
    p18Av (gSym18 r c tr p) = (p18Av p).image (gSym6 r c tr) := by
  set q := gSym18 r c tr p
  have hset : ({(p18V q).1, (p18V q).2} : Finset (Fin 9)) =
      {gSym9 r c tr (p18V p).1, gSym9 r c tr (p18V p).2} := by
    have := gSym18_set r c tr p; simpa [p18Set, q] using this
  have hp := p18_props p
  have hq := p18_props q
  have hpair : ((p18V q).1 = gSym9 r c tr (p18V p).1 ∧ (p18V q).2 = gSym9 r c tr (p18V p).2) ∨
      ((p18V q).1 = gSym9 r c tr (p18V p).2 ∧ (p18V q).2 = gSym9 r c tr (p18V p).1) := by
    have h1 : (p18V q).1 ∈ ({gSym9 r c tr (p18V p).1, gSym9 r c tr (p18V p).2} : Finset (Fin 9)) := by
      rw [← hset]; simp
    have h2 : (p18V q).2 ∈ ({gSym9 r c tr (p18V p).1, gSym9 r c tr (p18V p).2} : Finset (Fin 9)) := by
      rw [← hset]; simp
    simp only [Finset.mem_coe, mem_insert, mem_singleton] at h1 h2
    have hne : (p18V q).1 ≠ (p18V q).2 := fun h => by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne
  have hr_ne : (⟨(p18V p).1.1 / 3, by omega⟩ : Fin 3) ≠ ⟨(p18V p).2.1 / 3, by omega⟩ :=
    fun h => hp.2.1 (congrArg Fin.val h)
  have hc_ne : (⟨(p18V p).1.1 % 3, by omega⟩ : Fin 3) ≠ ⟨(p18V p).2.1 % 3, by omega⟩ :=
    fun h => hp.2.2 (congrArg Fin.val h)
  have hrc := perm3_compl' r ((p18V p).1.1 / 3) ((p18V p).2.1 / 3) (by omega) (by omega) hp.2.1
  have hcc := perm3_compl' c ((p18V p).1.1 % 3) ((p18V p).2.1 % 3) (by omega) (by omega) hp.2.2
  cases tr
  · have hrow_eq : p18Row q = gSym6 r c false (p18Row p) := by
      apply Fin.ext
      have hlt : (p18Row p).1 < 3 := by dsimp [p18Row]; omega
      dsimp only [gSym6]; rw [dif_pos hlt]
      simp only [p18Row, Bool.false_eq_true, ↓reduceIte]
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [gSym9, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hcol_eq : p18Col q = gSym6 r c false (p18Col p) := by
      apply Fin.ext
      have hge : ¬ (p18Col p).1 < 3 := by dsimp [p18Col]; omega
      dsimp only [gSym6]; rw [dif_neg hge]
      simp only [p18Col, Bool.false_eq_true, ↓reduceIte]
      have hsub3 : 3 + (3 - (p18V p).1.1 % 3 - (p18V p).2.1 % 3) - 3 = 3 - (p18V p).1.1 % 3 - (p18V p).2.1 % 3 := by omega
      simp only [hsub3]
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [gSym9, Bool.false_eq_true, ↓reduceIte] <;> omega
    simp only [p18Av, image_insert, image_singleton, hrow_eq, hcol_eq]
  · have hrow_eq : p18Row q = gSym6 r c true (p18Col p) := by
      apply Fin.ext
      have hge : ¬ (p18Col p).1 < 3 := by dsimp [p18Col]; omega
      dsimp only [gSym6]; rw [dif_neg hge]
      simp only [p18Row, p18Col, ↓reduceIte]
      have hsub3 : 3 + (3 - (p18V p).1.1 % 3 - (p18V p).2.1 % 3) - 3 = 3 - (p18V p).1.1 % 3 - (p18V p).2.1 % 3 := by omega
      simp only [hsub3]
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [gSym9, ↓reduceIte] <;> omega
    have hcol_eq : p18Col q = gSym6 r c true (p18Row p) := by
      apply Fin.ext
      have hlt : (p18Row p).1 < 3 := by dsimp [p18Row]; omega
      dsimp only [gSym6]; rw [dif_pos hlt]
      simp only [p18Col, p18Row, ↓reduceIte]
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [gSym9, ↓reduceIte] <;> omega
    simp only [p18Av, image_insert, image_singleton, hrow_eq, hcol_eq, Finset.pair_comm]

/-- A valid coloring of disjoint matchings `(U, V)` on `Fin 18` into `Fin 6`. -/
def ValidUV6 (U V : Finset (Fin 18)) (fU fV : Fin 18 → Fin 6) : Prop :=
  (∀ u ∈ U, fU u ∈ p18Av u) ∧
  (∀ v ∈ V, fV v ∈ p18Av v) ∧
  Set.InjOn fU U ∧
  Set.InjOn fV V ∧
  ∀ u ∈ U, ∀ v ∈ V, p18Disj u v = false → fU u ≠ fV v

lemma validUV6_pullback_exact (r c : Equiv.Perm (Fin 3)) (tr : Bool) (U V : Finset (Fin 18))
    (fU' fV' : Fin 18 → Fin 6)
    (h : ValidUV6 (U.image (gSym18 r c tr)) (V.image (gSym18 r c tr)) fU' fV') :
    ValidUV6 U V
      (fun u => (gSym6_equiv r c tr).symm (fU' (gSym18 r c tr u)))
      (fun v => (gSym6_equiv r c tr).symm (fV' (gSym18 r c tr v))) := by
  let e6 := gSym6_equiv r c tr
  have he6_apply : ∀ k : Fin 6, e6 k = gSym6 r c tr k := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hm := h.1 _ (mem_image_of_mem _ hu)
    rw [gSym18_av] at hm
    obtain ⟨k, hk, hkeq⟩ := mem_image.mp hm
    have hEq : e6.symm (fU' (gSym18 r c tr u)) = k := by
      apply e6.injective; rw [e6.apply_symm_apply, he6_apply]; exact hkeq.symm
    change e6.symm (fU' (gSym18 r c tr u)) ∈ p18Av u; rwa [hEq]
  · intro v hv
    have hm := h.2.1 _ (mem_image_of_mem _ hv)
    rw [gSym18_av] at hm
    obtain ⟨k, hk, hkeq⟩ := mem_image.mp hm
    have hEq : e6.symm (fV' (gSym18 r c tr v)) = k := by
      apply e6.injective; rw [e6.apply_symm_apply, he6_apply]; exact hkeq.symm
    change e6.symm (fV' (gSym18 r c tr v)) ∈ p18Av v; rwa [hEq]
  · intro u1 hu1 u2 hu2 heq
    exact gSym18_inj r c tr (h.2.2.1 (mem_image_of_mem _ hu1) (mem_image_of_mem _ hu2) (e6.symm.injective heq))
  · intro v1 hv1 v2 hv2 heq
    exact gSym18_inj r c tr (h.2.2.2.1 (mem_image_of_mem _ hv1) (mem_image_of_mem _ hv2) (e6.symm.injective heq))
  · intro u hu v hv hnd heq
    have hnd' : p18Disj (gSym18 r c tr u) (gSym18 r c tr v) = false := by rw [gSym18_disj]; exact hnd
    exact h.2.2.2.2 _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv) hnd' (e6.symm.injective heq)

/-- Helper: permutation of `Fin 3` sending distinct `a, b` to `0, 1`. -/
noncomputable def perm3_to01 (a b : Fin 3) (hab : a ≠ b) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun x : Fin 3 => if x = a then 0 else if x = b then 1 else 2)
    (Finite.injective_iff_bijective.mp fun x y h => by
      by_cases hxa : x = a <;> by_cases hxb : x = b <;>
      by_cases hya : y = a <;> by_cases hyb : y = b <;>
      simp_all
      have hx : x.1 ≠ a.1 ∧ x.1 ≠ b.1 := ⟨fun h1 => hxa (Fin.ext h1), fun h1 => hxb (Fin.ext h1)⟩
      have hy : y.1 ≠ a.1 ∧ y.1 ≠ b.1 := ⟨fun h1 => hya (Fin.ext h1), fun h1 => hyb (Fin.ext h1)⟩
      have hab1 : a.1 ≠ b.1 := fun h1 => hab (Fin.ext h1)
      exact Fin.ext (by omega))

lemma perm3_to01_a (a b : Fin 3) (hab : a ≠ b) : perm3_to01 a b hab a = 0 := by
  simp [perm3_to01]

lemma perm3_to01_b (a b : Fin 3) (hab : a ≠ b) : perm3_to01 a b hab b = 1 := by
  simp [perm3_to01, hab.symm]

/-- Any `p : Fin 18` can be mapped to `0 = (0, 4)` by `(r, c, false)`. -/
lemma exists_sym_to_0 (p : Fin 18) : ∃ r c : Equiv.Perm (Fin 3), gSym18 r c false p = 0 := by
  have hp := p18_props p
  let r := perm3_to01 ⟨(p18V p).1.1 / 3, by omega⟩ ⟨(p18V p).2.1 / 3, by omega⟩ (fun h => hp.2.1 (congrArg Fin.val h))
  let c := perm3_to01 ⟨(p18V p).1.1 % 3, by omega⟩ ⟨(p18V p).2.1 % 3, by omega⟩ (fun h => hp.2.2 (congrArg Fin.val h))
  refine ⟨r, c, p18_set_inj ?_⟩
  rw [gSym18_set]
  have h1 : gSym9 r c false (p18V p).1 = 0 := by
    apply Fin.ext; simp only [gSym9, Bool.false_eq_true, ↓reduceIte, r, c, perm3_to01_a]; rfl
  have h2 : gSym9 r c false (p18V p).2 = 4 := by
    apply Fin.ext; simp only [gSym9, Bool.false_eq_true, ↓reduceIte, r, c, perm3_to01_b]; rfl
  rw [show p18Set p = {(p18V p).1, (p18V p).2} from rfl, image_insert, image_singleton, h1, h2]
  decide

/-- Any `{0, q}` with `p18Disj 0 q = true` can be mapped to `{0, k}` with `k ∈ {4, 5, 7, 11}`. -/
lemma exists_sym_pair_canon (q : Fin 18) (hd : p18Disj 0 q = true) :
    ∃ (r c : Equiv.Perm (Fin 3)) (tr : Bool) (k : Fin 18),
      (k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 11) ∧
      ({gSym18 r c tr 0, gSym18 r c tr q} : Finset (Fin 18)) = {0, k} := by
  let sw01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let sw02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let sw12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hq : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 16 ∨ q = 17 := by
    revert hd; fin_cases q <;> decide
  have hcheck : ∀ (r c : Equiv.Perm (Fin 3)) (tr : Bool) (p p' : Fin 18),
      ((p18Set p).image (gSym9 r c tr) = p18Set p') → gSym18 r c tr p = p' := fun r c tr p p' h =>
    p18_set_inj ((gSym18_set r c tr p).trans h)
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, false, 4, Or.inl rfl, by
      rw [hcheck 1 1 false 0 0 (by decide), hcheck 1 1 false 4 4 (by decide)]⟩
  · exact ⟨1, 1, false, 5, Or.inr (Or.inl rfl), by
      rw [hcheck 1 1 false 0 0 (by decide), hcheck 1 1 false 5 5 (by decide)]⟩
  · exact ⟨sw01, sw01, true, 5, Or.inr (Or.inl rfl), by
      rw [hcheck sw01 sw01 true 0 0 (by decide), hcheck sw01 sw01 true 6 5 (by decide)]⟩
  · exact ⟨1, 1, false, 7, Or.inr (Or.inr (Or.inl rfl)), by
      rw [hcheck 1 1 false 0 0 (by decide), hcheck 1 1 false 7 7 (by decide)]⟩
  · exact ⟨1, sw01 * sw12, false, 5, Or.inr (Or.inl rfl), by
      rw [hcheck 1 (sw01 * sw12) false 0 5 (by decide), hcheck 1 (sw01 * sw12) false 8 0 (by decide), Finset.pair_comm]⟩
  · exact ⟨sw12, sw01 * sw12, false, 7, Or.inr (Or.inr (Or.inl rfl)), by
      rw [hcheck sw12 (sw01 * sw12) false 0 7 (by decide), hcheck sw12 (sw01 * sw12) false 10 0 (by decide), Finset.pair_comm]⟩
  · exact ⟨1, 1, false, 11, Or.inr (Or.inr (Or.inr rfl)), by
      rw [hcheck 1 1 false 0 0 (by decide), hcheck 1 1 false 11 11 (by decide)]⟩
  · exact ⟨1, 1, true, 5, Or.inr (Or.inl rfl), by
      rw [hcheck 1 1 true 0 0 (by decide), hcheck 1 1 true 12 5 (by decide)]⟩
  · exact ⟨1, 1, true, 7, Or.inr (Or.inr (Or.inl rfl)), by
      rw [hcheck 1 1 true 0 0 (by decide), hcheck 1 1 true 13 7 (by decide)]⟩
  · exact ⟨1, 1, true, 11, Or.inr (Or.inr (Or.inr rfl)), by
      rw [hcheck 1 1 true 0 0 (by decide), hcheck 1 1 true 16 11 (by decide)]⟩
  · exact ⟨sw02, sw12 * sw01, true, 7, Or.inr (Or.inr (Or.inl rfl)), by
      rw [hcheck sw02 (sw12 * sw01) true 0 7 (by decide), hcheck sw02 (sw12 * sw01) true 17 0 (by decide), Finset.pair_comm]⟩

/-- Helper: color `U` given an explicit coloring `Vcol` of `V` via `dualHallOk`. -/
lemma validUV6_of_dh (U V : Finset (Fin 18))
    (hU_card : U.card ≤ 4)
    (hU_match : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → p18Disj p q = true)
    (Vcol : List (Fin 18 × Fin 6)) (banned : List (Fin 18))
    (hdh : dualHallOk 4 (avWithV Vcol) (poolExcept banned) = true)
    (hU_ban : ∀ p ∈ U, !(banned.contains p) = true)
    (fV : Fin 18 → Fin 6)
    (hfV_av : ∀ v ∈ V, fV v ∈ p18Av v)
    (hfV_inj : Set.InjOn fV V)
    (hV_mem : ∀ v ∈ V, (v, fV v) ∈ Vcol) :
    ∃ fU, ValidUV6 U V fU fV := by
  obtain ⟨fU, hfU_av, hfU_inj⟩ := exists_inj_of_dualHallOk 4 (avWithV Vcol) (poolExcept banned) hdh U hU_card
    (fun p hp => List.mem_filter.mpr ⟨by simp, by simpa using hU_ban p hp⟩) hU_match
  refine ⟨fU, fun u hu => (mem_p18AvList_iff u _).mp (List.mem_filter.mp (hfU_av u hu)).1,
    hfV_av, hfU_inj, hfV_inj, fun u hu v hv hnd heq => ?_⟩
  have hall := List.all_eq_true.mp (List.mem_filter.mp (hfU_av u hu)).2 (v, fV v) (hV_mem v hv)
  simp [hnd, heq] at hall

/-- **Main UV 6-coloring lemma**: ANY disjoint matchings `U, V ⊆ Fin 18` with `|U| ≤ 4, |V| ≤ 2`
    admit a valid 6-coloring `ValidUV6 U V fU fV`. -/
lemma exists_validUV6_le4_le2 (U V : Finset (Fin 18))
    (hUV_disj : Disjoint U V)
    (hU_card : U.card ≤ 4) (hV_card : V.card ≤ 2)
    (hU_match : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → p18Disj p q = true)
    (hV_match : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → p18Disj p q = true) :
    ∃ fU fV, ValidUV6 U V fU fV := by
  have hV_cases : V.card = 0 ∨ V.card = 1 ∨ V.card = 2 := by omega
  rcases hV_cases with hV0 | hV1 | hV2
  · have hVe : V = ∅ := card_eq_zero.mp hV0
    subst hVe
    obtain ⟨fU, h⟩ := validUV6_of_dh U ∅ hU_card hU_match [] [] dh_V0
      (fun _ _ => rfl) (fun _ => 0) (fun _ h => absurd h (notMem_empty _))
      (fun _ h => absurd h (notMem_empty _)) (fun _ h => absurd h (notMem_empty _))
    exact ⟨fU, _, h⟩
  · obtain ⟨v0, rfl⟩ := card_eq_one.mp hV1
    obtain ⟨r, c, hr0⟩ := exists_sym_to_0 v0
    set U' := U.image (gSym18 r c false)
    have hV' : ({v0} : Finset (Fin 18)).image (gSym18 r c false) = {0} := by simp [hr0]
    have hU'_card : U'.card ≤ 4 := (card_image_le).trans hU_card
    have hU'_match : ∀ p ∈ U', ∀ q ∈ U', p ≠ q → p18Disj p q = true := by
      intro p hp q hq hne
      obtain ⟨p0, hp0, rfl⟩ := mem_image.mp hp; obtain ⟨q0, hq0, rfl⟩ := mem_image.mp hq
      rw [gSym18_disj]; exact hU_match p0 hp0 q0 hq0 (fun h => hne (congrArg _ h))
    have h0_not : (0 : Fin 18) ∉ U' := by
      intro hm; obtain ⟨u, hu, heq⟩ := mem_image.mp hm
      have : u = v0 := gSym18_inj r c false (heq.trans hr0.symm)
      exact Finset.disjoint_left.mp hUV_disj hu (this ▸ mem_singleton_self v0)
    obtain ⟨fU', h⟩ := validUV6_of_dh U' {0} hU'_card hU'_match [(0, 2)] [0] dh_V1_one
      (fun p hp => by simp; intro h; subst h; exact h0_not hp)
      (fun _ => 2) (fun v hv => by rw [mem_singleton.mp hv]; decide)
      (fun v1 h1 v2 h2 _ => (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)
      (fun v hv => by rw [mem_singleton.mp hv]; simp)
    exact ⟨_, _, validUV6_pullback_exact r c false U {v0} fU' _ (hV' ▸ h)⟩
  · obtain ⟨v0, v1, hv01, rfl⟩ := card_eq_two.mp hV2
    obtain ⟨r1, c1, hr1⟩ := exists_sym_to_0 v0
    set q1 := gSym18 r1 c1 false v1
    have hd1 : p18Disj 0 q1 = true := by
      rw [← hr1, gSym18_disj]; exact hV_match v0 (mem_insert_self _ _) v1 (mem_insert_of_mem (mem_singleton_self _)) hv01
    obtain ⟨r2, c2, tr2, k, hk_cases, hpair_eq⟩ := exists_sym_pair_canon q1 hd1
    set U1 := U.image (gSym18 r1 c1 false)
    have hV1_eq : ({v0, v1} : Finset (Fin 18)).image (gSym18 r1 c1 false) = {0, q1} := by simp [hr1, q1]
    have hUV1_disj : Disjoint U1 {0, q1} := by
      rw [Finset.disjoint_left]; intro p hp1 hpV
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hp1
      simp only [mem_insert, mem_singleton] at hpV
      rcases hpV with h | h
      · exact Finset.disjoint_left.mp hUV_disj hu ((gSym18_inj r1 c1 false (h.trans hr1.symm)) ▸ mem_insert_self _ _)
      · exact Finset.disjoint_left.mp hUV_disj hu ((gSym18_inj r1 c1 false h) ▸ mem_insert_of_mem (mem_singleton_self _))
    set U2 := U1.image (gSym18 r2 c2 tr2)
    have hV2_eq : ({0, q1} : Finset (Fin 18)).image (gSym18 r2 c2 tr2) = {0, k} := by
      simpa only [image_insert, image_singleton] using hpair_eq
    have hU2_card : U2.card ≤ 4 := card_image_le.trans (card_image_le.trans hU_card)
    have hU2_match : ∀ p ∈ U2, ∀ q ∈ U2, p ≠ q → p18Disj p q = true := by
      intro p hp q hq hne
      obtain ⟨p1, hp1, rfl⟩ := mem_image.mp hp; obtain ⟨q1', hq1', rfl⟩ := mem_image.mp hq
      obtain ⟨p0, hp0, rfl⟩ := mem_image.mp hp1; obtain ⟨q0, hq0, rfl⟩ := mem_image.mp hq1'
      rw [gSym18_disj, gSym18_disj]
      exact hU_match p0 hp0 q0 hq0 (fun h => hne (by subst h; rfl))
    have hUV2_disj : Disjoint U2 {0, k} := by
      rw [Finset.disjoint_left]; intro p hp2 hpV
      obtain ⟨p1, hp1, rfl⟩ := mem_image.mp hp2
      rw [← hV2_eq] at hpV; obtain ⟨q0, hq0, heq⟩ := mem_image.mp hpV
      exact Finset.disjoint_left.mp hUV1_disj hp1 ((gSym18_inj r2 c2 tr2 heq.symm) ▸ hq0)
    have h0_not : (0 : Fin 18) ∉ U2 := fun h => Finset.disjoint_left.mp hUV2_disj h (mem_insert_self _ _)
    have hk_not : k ∉ U2 := fun h => Finset.disjoint_left.mp hUV2_disj h (mem_insert_of_mem (mem_singleton_self _))
    have h2 : ∃ fU2 fV2, ValidUV6 U2 {0, k} fU2 fV2 := by
      rcases hk_cases with rfl | rfl | rfl | rfl
      · obtain ⟨fU, h⟩ := validUV6_of_dh U2 {0, 4} hU2_card hU2_match [(0, 5), (4, 2)] [0, 4] dh_V2_1
          (fun p hp => by simp; exact ⟨fun h => h0_not (h ▸ hp), fun h => hk_not (h ▸ hp)⟩)
          (fun v => if v = 0 then 5 else 2)
          (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> decide)
          (fun v1 h1 v2 h2 heq => by
            simp only [Finset.mem_coe, mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | (simp at heq))
          (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> simp)
        exact ⟨fU, _, h⟩
      · by_cases h14 : (14 : Fin 18) ∈ U2
        · have h10_not : (10 : Fin 18) ∉ U2 := fun h10 => by
            have := hU2_match 14 h14 10 h10 (by decide); revert this; decide
          obtain ⟨fU, h⟩ := validUV6_of_dh U2 {0, 5} hU2_card hU2_match [(0, 2), (5, 3)] [0, 5, 10] dh_V2_2b
            (fun p hp => by simp; exact ⟨fun h => h0_not (h ▸ hp), fun h => hk_not (h ▸ hp), fun h => h10_not (h ▸ hp)⟩)
            (fun v => if v = 0 then 2 else 3)
            (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> decide)
            (fun v1 h1 v2 h2 heq => by
              simp only [Finset.mem_coe, mem_insert, mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | (simp at heq))
            (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> simp)
          exact ⟨fU, _, h⟩
        · obtain ⟨fU, h⟩ := validUV6_of_dh U2 {0, 5} hU2_card hU2_match [(0, 5), (5, 2)] [0, 5, 14] dh_V2_2a
            (fun p hp => by simp; exact ⟨fun h => h0_not (h ▸ hp), fun h => hk_not (h ▸ hp), fun h => h14 (h ▸ hp)⟩)
            (fun v => if v = 0 then 5 else 2)
            (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> decide)
            (fun v1 h1 v2 h2 heq => by
              simp only [Finset.mem_coe, mem_insert, mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | (simp at heq))
            (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> simp)
          exact ⟨fU, _, h⟩
      · obtain ⟨fU, h⟩ := validUV6_of_dh U2 {0, 7} hU2_card hU2_match [(0, 2), (7, 1)] [0, 7] dh_V2_3
          (fun p hp => by simp; exact ⟨fun h => h0_not (h ▸ hp), fun h => hk_not (h ▸ hp)⟩)
          (fun v => if v = 0 then 2 else 1)
          (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> decide)
          (fun v1 h1 v2 h2 heq => by
            simp only [Finset.mem_coe, mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | (simp at heq))
          (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> simp)
        exact ⟨fU, _, h⟩
      · by_cases h1 : (1 : Fin 18) ∈ U2
        · have h17_not : (17 : Fin 18) ∉ U2 := fun h17 => by
            have := hU2_match 1 h1 17 h17 (by decide); revert this; decide
          obtain ⟨fU, h⟩ := validUV6_of_dh U2 {0, 11} hU2_card hU2_match [(0, 5), (11, 3)] [0, 11, 17] dh_V2_4b
            (fun p hp => by simp; exact ⟨fun h => h0_not (h ▸ hp), fun h => hk_not (h ▸ hp), fun h => h17_not (h ▸ hp)⟩)
            (fun v => if v = 0 then 5 else 3)
            (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> decide)
            (fun v1 h1' v2 h2' heq => by
              simp only [Finset.mem_coe, mem_insert, mem_singleton] at h1' h2'
              rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;> first | rfl | (simp at heq))
            (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> simp)
          exact ⟨fU, _, h⟩
        · obtain ⟨fU, h⟩ := validUV6_of_dh U2 {0, 11} hU2_card hU2_match [(0, 2), (11, 1)] [0, 11, 1] dh_V2_4a
            (fun p hp => by simp; exact ⟨fun h => h0_not (h ▸ hp), fun h => hk_not (h ▸ hp), fun h => h1 (h ▸ hp)⟩)
            (fun v => if v = 0 then 2 else 1)
            (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> decide)
            (fun v1 h1' v2 h2' heq => by
              simp only [Finset.mem_coe, mem_insert, mem_singleton] at h1' h2'
              rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;> first | rfl | (simp at heq))
            (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> simp)
          exact ⟨fU, _, h⟩
    obtain ⟨fU2, fV2, hf2⟩ := h2
    have hf1 := validUV6_pullback_exact r2 c2 tr2 U1 {0, q1} fU2 fV2 (hV2_eq ▸ hf2)
    exact ⟨_, _, validUV6_pullback_exact r1 c1 false U {v0, v1} _ _ (hV1_eq ▸ hf1)⟩

/- ### Part B: Forced `b0 → c0` lemma for `UV_g` (`|U| + |V| = 4`) -/

end E19N46W02

open Finset
open E19H43Core

namespace E19N46W02

/-- The 6 grid transversals: `0..2` even (`c - r` constant), `3..5` odd (`c + r` constant). -/
def transT (i : Fin 6) : Block13 :=
  match i.1 with
  | 0 => {0, 4, 8} | 1 => {1, 5, 6} | 2 => {2, 3, 7}
  | 3 => {0, 5, 7} | 4 => {1, 3, 8} | _ => {2, 4, 6}

def isEvenT (S : Block13) : Prop := S = transT 0 ∨ S = transT 1 ∨ S = transT 2
def isOddT (S : Block13) : Prop := S = transT 3 ∨ S = transT 4 ∨ S = transT 5

instance (S : Block13) : Decidable (isEvenT S) := by unfold isEvenT; infer_instance
instance (S : Block13) : Decidable (isOddT S) := by unfold isOddT; infer_instance

/-- Linearity of a 3-set with the standard `L4`, phrased over `Fin 6`. -/
def LinStd (S : Block13) : Prop := ∀ k : Fin 6, (S ∩ stdL4Fn k).card ≤ 1

instance (S : Block13) : Decidable (LinStd S) := by unfold LinStd; infer_instance

lemma linStd_of_forall {S : Block13} (h : ∀ B ∈ stdL4, (S ∩ B).card ≤ 1) : LinStd S :=
  fun k => h _ (mem_image_of_mem _ (mem_univ k))

def tcol (i : Fin 6) : Fin 8 := if i.1 < 3 then 6 else 7

/-- Classification of all 3-sets linear with `stdL4`. -/
lemma classify_triple : ∀ y z w : Fin 13, y ≠ z → y ≠ w → z ≠ w → LinStd {y, z, w} →
    (∃ i : Fin 6, ({y, z, w} : Block13) = transT i) ∨
    ((11 : Fin 13) ∈ ({y, z, w} : Block13) ∧ (12 : Fin 13) ∈ ({y, z, w} : Block13)) ∨
    ({y, z, w} : Block13) = {9, 10, 11} ∨ ({y, z, w} : Block13) = {9, 10, 12} ∨
    (∃ p : Fin 18, ({y, z, w} : Block13) = p18Blk p 11) ∨
    (∃ p : Fin 18, ({y, z, w} : Block13) = p18Blk p 12) := by
  decide

lemma classify3 (S : Block13) (h3 : S.card = 3) (hL : LinStd S) :
    (∃ i : Fin 6, S = transT i) ∨ ((11 : Fin 13) ∈ S ∧ (12 : Fin 13) ∈ S) ∨
    S = {9, 10, 11} ∨ S = {9, 10, 12} ∨
    (∃ p : Fin 18, S = p18Blk p 11) ∨ (∃ p : Fin 18, S = p18Blk p 12) := by
  obtain ⟨y, z, w, hyz, hyw, hzw, rfl⟩ := card_eq_three.mp h3
  exact classify_triple y z w hyz hyw hzw hL

lemma trans_disj_same : ∀ i j : Fin 6, i ≠ j → tcol i = tcol j → Disjoint (transT i) (transT j) := by
  decide

lemma trans_no_high : ∀ i : Fin 6, ∀ x : Fin 13, 9 ≤ x.1 → x ∉ transT i := by
  decide

lemma even_iff (i : Fin 6) : isEvenT (transT i) ↔ i.1 < 3 := by
  fin_cases i <;> decide

lemma odd_iff (i : Fin 6) : isOddT (transT i) ↔ 3 ≤ i.1 := by
  fin_cases i <;> decide

lemma blk_facts : ∀ p : Fin 18,
    (12 : Fin 13) ∉ p18Blk p 11 ∧ (11 : Fin 13) ∉ p18Blk p 12 ∧
    (11 : Fin 13) ∈ p18Blk p 11 ∧ (12 : Fin 13) ∈ p18Blk p 12 ∧
    (9 : Fin 13) ∉ p18Blk p 11 ∧ (9 : Fin 13) ∉ p18Blk p 12 ∧
    (10 : Fin 13) ∉ p18Blk p 11 ∧ (10 : Fin 13) ∉ p18Blk p 12 ∧
    Disjoint ({9, 10, 12} : Block13) (p18Blk p 11) ∧ Disjoint ({9, 10, 11} : Block13) (p18Blk p 12) := by
  decide

lemma blk11_inj : ∀ p q : Fin 18, p18Blk p 11 = p18Blk q 11 → p = q := by decide
lemma blk12_inj : ∀ p q : Fin 18, p18Blk p 12 = p18Blk q 12 → p = q := by decide

lemma blk_UV_inter : ∀ p q : Fin 18, (p18Blk p 11 ∩ p18Blk q 12).Nonempty → p18Disj p q = false := by
  decide

lemma Z_trans_disj : ∀ i : Fin 6,
    Disjoint ({9, 10, 11} : Block13) (transT i) ∧ Disjoint ({9, 10, 12} : Block13) (transT i) := by
  decide

lemma not_trans_of_mem {S : Block13} {x : Fin 13} (hx : x ∈ S) (h9 : 9 ≤ x.1) :
    ¬ isEvenT S ∧ ¬ isOddT S := by
  constructor
  · rintro (rfl | rfl | rfl) <;> exact trans_no_high _ x h9 hx
  · rintro (rfl | rfl | rfl) <;> exact trans_no_high _ x h9 hx

noncomputable def idxB (w : Fin 13) (S : Block13) : Fin 18 :=
  if h : ∃ p : Fin 18, p18Blk p w = S then h.choose else 0

lemma idxB_spec {w : Fin 13} {S : Block13} (h : ∃ p : Fin 18, p18Blk p w = S) :
    p18Blk (idxB w S) w = S := by
  unfold idxB; rw [dif_pos h]; exact h.choose_spec

noncomputable def colOf (gU gV : Fin 18 → Fin 8) (cW cZ : Fin 8) (S : Block13) : Fin 8 :=
  if isEvenT S then 6 else if isOddT S then 7
  else if (11 : Fin 13) ∈ S ∧ (12 : Fin 13) ∈ S then cW
  else if (9 : Fin 13) ∈ S ∧ (10 : Fin 13) ∈ S then cZ
  else if (11 : Fin 13) ∈ S then gU (idxB 11 S) else gV (idxB 12 S)

section colvals
variable (gU gV : Fin 18 → Fin 8) (cW cZ : Fin 8)

lemma col_trans (i : Fin 6) : colOf gU gV cW cZ (transT i) = tcol i := by
  unfold colOf tcol
  by_cases hi : i.1 < 3
  · rw [if_pos ((even_iff i).mpr hi), if_pos hi]
  · rw [if_neg (fun h => hi ((even_iff i).mp h)), if_pos ((odd_iff i).mpr (by omega)), if_neg hi]

lemma col_W {S : Block13} (h11 : (11 : Fin 13) ∈ S) (h12 : (12 : Fin 13) ∈ S) :
    colOf gU gV cW cZ S = cW := by
  have hn := not_trans_of_mem h11 (by decide)
  unfold colOf; rw [if_neg hn.1, if_neg hn.2, if_pos ⟨h11, h12⟩]

lemma col_Z11 : colOf gU gV cW cZ {9, 10, 11} = cZ := by
  have hn := not_trans_of_mem (S := {9, 10, 11}) (x := 11) (by decide) (by decide)
  unfold colOf; rw [if_neg hn.1, if_neg hn.2, if_neg (by decide), if_pos (by decide)]

lemma col_Z12 : colOf gU gV cW cZ {9, 10, 12} = cZ := by
  have hn := not_trans_of_mem (S := {9, 10, 12}) (x := 12) (by decide) (by decide)
  unfold colOf; rw [if_neg hn.1, if_neg hn.2, if_neg (by decide), if_pos (by decide)]

lemma col_U (p : Fin 18) : colOf gU gV cW cZ (p18Blk p 11) = gU p := by
  have hb := blk_facts p
  have hn := not_trans_of_mem hb.2.2.1 (by decide)
  unfold colOf
  rw [if_neg hn.1, if_neg hn.2, if_neg (fun h => hb.1 h.2), if_neg (fun h => hb.2.2.2.2.1 h.1),
    if_pos hb.2.2.1]
  congr 1
  exact blk11_inj _ _ (idxB_spec ⟨p, rfl⟩)

lemma col_V (p : Fin 18) : colOf gU gV cW cZ (p18Blk p 12) = gV p := by
  have hb := blk_facts p
  have hn := not_trans_of_mem hb.2.2.2.1 (by decide)
  unfold colOf
  rw [if_neg hn.1, if_neg hn.2, if_neg (fun h => hb.2.1 h.1), if_neg (fun h => hb.2.2.2.2.2.1 h.1),
    if_neg hb.2.1]
  congr 1
  exact blk12_inj _ _ (idxB_spec ⟨p, rfl⟩)

end colvals

lemma two_le_inter_of_W {S T : Block13} (h1 : (11 : Fin 13) ∈ S) (h2 : (12 : Fin 13) ∈ S)
    (h3 : (11 : Fin 13) ∈ T) (h4 : (12 : Fin 13) ∈ T) : 2 ≤ (S ∩ T).card := by
  have hsub : ({11, 12} : Block13) ⊆ S ∩ T := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨h1, h3⟩
    · exact mem_inter.mpr ⟨h2, h4⟩
  have := card_le_card hsub; rwa [card_pair (by decide)] at this

/-- Hypotheses on the color data `(gU, gV, cW, cZ)` making `colOf` proper on `F`. -/
structure ColData (F : Finset Block13) (gU gV : Fin 18 → Fin 8) (cW cZ : Fin 8) : Prop where
  U_av : ∀ p, p18Blk p 11 ∈ F → ∀ k : Fin 6, k.1 = (gU p).1 → Disjoint (p18Blk p 11) (stdL4Fn k)
  V_av : ∀ p, p18Blk p 12 ∈ F → ∀ k : Fin 6, k.1 = (gV p).1 → Disjoint (p18Blk p 12) (stdL4Fn k)
  U_inj : ∀ p q, p18Blk p 11 ∈ F → p18Blk q 11 ∈ F → p ≠ q → gU p ≠ gU q
  V_inj : ∀ p q, p18Blk p 12 ∈ F → p18Blk q 12 ∈ F → p ≠ q → gV p ≠ gV q
  UV : ∀ p q, p18Blk p 11 ∈ F → p18Blk q 12 ∈ F → p18Disj p q = false → gU p ≠ gV q
  U_t : ∀ p i, p18Blk p 11 ∈ F → transT i ∈ F → gU p = tcol i → Disjoint (p18Blk p 11) (transT i)
  V_t : ∀ p i, p18Blk p 12 ∈ F → transT i ∈ F → gV p = tcol i → Disjoint (p18Blk p 12) (transT i)
  W_U : ∀ S ∈ F, (11 : Fin 13) ∈ S → (12 : Fin 13) ∈ S → ∀ p, p18Blk p 11 ∈ F → gU p ≠ cW
  W_V : ∀ S ∈ F, (11 : Fin 13) ∈ S → (12 : Fin 13) ∈ S → ∀ p, p18Blk p 12 ∈ F → gV p ≠ cW
  W_av : ∀ S ∈ F, (11 : Fin 13) ∈ S → (12 : Fin 13) ∈ S → ∀ k : Fin 6, k.1 = cW.1 → Disjoint S (stdL4Fn k)
  W_t : ∀ S ∈ F, (11 : Fin 13) ∈ S → (12 : Fin 13) ∈ S → ∀ i, transT i ∈ F → cW = tcol i →
    Disjoint S (transT i)
  Z_67 : ({9, 10, 11} : Block13) ∈ F ∨ ({9, 10, 12} : Block13) ∈ F → cZ = 6 ∨ cZ = 7
  Z_W : ({9, 10, 11} : Block13) ∈ F ∨ ({9, 10, 12} : Block13) ∈ F →
    ∀ T ∈ F, (11 : Fin 13) ∈ T → (12 : Fin 13) ∈ T → cZ ≠ cW
  Z_U : ({9, 10, 11} : Block13) ∈ F → ∀ p, p18Blk p 11 ∈ F → gU p ≠ cZ
  Z_V : ({9, 10, 12} : Block13) ∈ F → ∀ p, p18Blk p 12 ∈ F → gV p ≠ cZ

/-- One-sided conflict lemma: `S` of the given type vs any `T`. -/
lemma colOf_ne_aux (F : Finset Block13)
    (hF3 : ∀ S ∈ F, S.card = 3) (hFL : ∀ S ∈ F, LinStd S)
    (hFF : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1)
    {gU gV : Fin 18 → Fin 8} {cW cZ : Fin 8} (hd : ColData F gU gV cW cZ)
    (S T : Block13) (hS : S ∈ F) (hT : T ∈ F) (hne : S ≠ T) (hint : (S ∩ T).Nonempty) :
    colOf gU gV cW cZ S ≠ colOf gU gV cW cZ T := by
  have hc6 : ∀ i : Fin 6, tcol i = 6 ∨ tcol i = 7 := fun i => by unfold tcol; split_ifs <;> simp
  have hcl := classify3 T (hF3 T hT) (hFL T hT)
  rcases classify3 S (hF3 S hS) (hFL S hS) with ⟨i, rfl⟩ | ⟨hS11, hS12⟩ | rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · -- S transversal
    rw [col_trans]
    rcases hcl with ⟨j, rfl⟩ | ⟨hT11, hT12⟩ | rfl | rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [col_trans]; intro h
      have hij : i ≠ j := fun h' => hne (by rw [h'])
      exact Finset.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp (trans_disj_same i j hij h)) hint
    · rw [col_W _ _ _ _ hT11 hT12]; intro h
      have := hd.W_t T hT hT11 hT12 i hS h.symm
      exact Finset.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp this.symm) hint
    · exfalso; exact Finset.not_nonempty_iff_eq_empty.mpr
        (disjoint_iff_inter_eq_empty.mp (Z_trans_disj i).1.symm) hint
    · exfalso; exact Finset.not_nonempty_iff_eq_empty.mpr
        (disjoint_iff_inter_eq_empty.mp (Z_trans_disj i).2.symm) hint
    · rw [col_U]; intro h
      have := hd.U_t q i hT hS h.symm
      exact Finset.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp this.symm) hint
    · rw [col_V]; intro h
      have := hd.V_t q i hT hS h.symm
      exact Finset.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp this.symm) hint
  · -- S = W
    rw [col_W _ _ _ _ hS11 hS12]
    rcases hcl with ⟨j, rfl⟩ | ⟨hT11, hT12⟩ | rfl | rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [col_trans]; intro h
      have := hd.W_t S hS hS11 hS12 j hT h
      exact Finset.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp this) hint
    · exfalso; have := hFF S hS T hT hne; have := two_le_inter_of_W hS11 hS12 hT11 hT12; omega
    · rw [col_Z11]; exact (hd.Z_W (Or.inl hT) S hS hS11 hS12).symm
    · rw [col_Z12]; exact (hd.Z_W (Or.inr hT) S hS hS11 hS12).symm
    · rw [col_U]; exact (hd.W_U S hS hS11 hS12 q hT).symm
    · rw [col_V]; exact (hd.W_V S hS hS11 hS12 q hT).symm
  · -- S = {9, 10, 11}
    rw [col_Z11]
    rcases hcl with ⟨j, rfl⟩ | ⟨hT11, hT12⟩ | rfl | rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exfalso; exact Finset.not_nonempty_iff_eq_empty.mpr
        (disjoint_iff_inter_eq_empty.mp (Z_trans_disj j).1) hint
    · rw [col_W _ _ _ _ hT11 hT12]; exact hd.Z_W (Or.inl hS) T hT hT11 hT12
    · exact absurd rfl hne
    · exfalso; have := hFF _ hS _ hT hne; revert this; decide
    · rw [col_U]; exact (hd.Z_U hS q hT).symm
    · exfalso; exact Finset.not_nonempty_iff_eq_empty.mpr
        (disjoint_iff_inter_eq_empty.mp (blk_facts q).2.2.2.2.2.2.2.2.2) hint
  · -- S = {9, 10, 12}
    rw [col_Z12]
    rcases hcl with ⟨j, rfl⟩ | ⟨hT11, hT12⟩ | rfl | rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exfalso; exact Finset.not_nonempty_iff_eq_empty.mpr
        (disjoint_iff_inter_eq_empty.mp (Z_trans_disj j).2) hint
    · rw [col_W _ _ _ _ hT11 hT12]; exact hd.Z_W (Or.inr hS) T hT hT11 hT12
    · exfalso; have := hFF _ hS _ hT hne; revert this; decide
    · exact absurd rfl hne
    · exfalso; exact Finset.not_nonempty_iff_eq_empty.mpr
        (disjoint_iff_inter_eq_empty.mp (blk_facts q).2.2.2.2.2.2.2.2.1) hint
    · rw [col_V]; exact (hd.Z_V hS q hT).symm
  · -- S = U-block
    rw [col_U]
    rcases hcl with ⟨j, rfl⟩ | ⟨hT11, hT12⟩ | rfl | rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [col_trans]; intro h
      have := hd.U_t p j hS hT h
      exact Finset.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp this) hint
    · rw [col_W _ _ _ _ hT11 hT12]; exact hd.W_U T hT hT11 hT12 p hS
    · rw [col_Z11]; exact hd.Z_U hT p hS
    · exfalso; exact Finset.not_nonempty_iff_eq_empty.mpr
        (disjoint_iff_inter_eq_empty.mp (blk_facts p).2.2.2.2.2.2.2.2.1.symm) hint
    · rw [col_U]; exact hd.U_inj p q hS hT (fun h => hne (by rw [h]))
    · rw [col_V]; exact hd.UV p q hS hT (blk_UV_inter p q hint)
  · -- S = V-block
    rw [col_V]
    rcases hcl with ⟨j, rfl⟩ | ⟨hT11, hT12⟩ | rfl | rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [col_trans]; intro h
      have := hd.V_t p j hS hT h
      exact Finset.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp this) hint
    · rw [col_W _ _ _ _ hT11 hT12]; exact hd.W_V T hT hT11 hT12 p hS
    · exfalso; exact Finset.not_nonempty_iff_eq_empty.mpr
        (disjoint_iff_inter_eq_empty.mp (blk_facts p).2.2.2.2.2.2.2.2.2.symm) hint
    · rw [col_Z12]; exact hd.Z_V hT p hS
    · rw [col_U]
      have hint' : (p18Blk q 11 ∩ p18Blk p 12).Nonempty := by rwa [inter_comm]
      exact (hd.UV q p hT hS (blk_UV_inter q p hint')).symm
    · rw [col_V]; exact hd.V_inj p q hS hT (fun h => hne (by rw [h]))

/-- The L4-side property of `colOf`. -/
lemma colOf_L4 (F : Finset Block13)
    (hF3 : ∀ S ∈ F, S.card = 3) (hFL : ∀ S ∈ F, LinStd S)
    {gU gV : Fin 18 → Fin 8} {cW cZ : Fin 8} (hd : ColData F gU gV cW cZ)
    (S : Block13) (hS : S ∈ F) (k : Fin 6) (hk : (colOf gU gV cW cZ S).1 = k.1) :
    Disjoint S (stdL4Fn k) := by
  rcases classify3 S (hF3 S hS) (hFL S hS) with ⟨i, rfl⟩ | ⟨hS11, hS12⟩ | rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [col_trans] at hk; unfold tcol at hk; split_ifs at hk <;> simp at hk <;> omega
  · rw [col_W _ _ _ _ hS11 hS12] at hk; exact hd.W_av S hS hS11 hS12 k hk.symm
  · rw [col_Z11] at hk
    rcases hd.Z_67 (Or.inl hS) with h | h <;> rw [h] at hk <;> simp at hk <;> omega
  · rw [col_Z12] at hk
    rcases hd.Z_67 (Or.inr hS) with h | h <;> rw [h] at hk <;> simp at hk <;> omega
  · rw [col_U] at hk; exact hd.U_av p hS k hk.symm
  · rw [col_V] at hk; exact hd.V_av p hS k hk.symm

end E19N46W02

open Finset
open E19H43Core

namespace E19N46W02

lemma blk_match11 : ∀ p q : Fin 18, p ≠ q → (p18Blk p 11 ∩ p18Blk q 11).card ≤ 1 → p18Disj p q = true := by
  decide

lemma blk_match12 : ∀ p q : Fin 18, p ≠ q → (p18Blk p 12 ∩ p18Blk q 12).card ≤ 1 → p18Disj p q = true := by
  decide

lemma blk_same : ∀ p : Fin 18, (p18Blk p 11 ∩ p18Blk p 12).card = 2 := by decide

lemma p18Set_card : ∀ p : Fin 18, (p18Set p).card = 2 := by decide

lemma avW_card : ∀ x : Fin 13, x.1 < 9 →
    (univ.filter fun k : Fin 6 => Disjoint ({11, 12, x} : Block13) (stdL4Fn k)).card = 4 := by
  decide

lemma q_split11 : ∀ p : Fin 18, ∀ i0 i1 : Fin 6, i0.1 < 3 → 3 ≤ i1.1 →
    ∀ x ∈ transT i0 ∩ transT i1,
    (({11, 12, x} : Block13) ∩ p18Blk p 11).card ≤ 1 → (p18Blk p 11 ∩ transT i0).card ≤ 1 →
    (p18Blk p 11 ∩ transT i1).card ≤ 1 →
    Disjoint (p18Blk p 11) (transT i0) ∨ Disjoint (p18Blk p 11) (transT i1) := by
  decide

lemma q_split12 : ∀ p : Fin 18, ∀ i0 i1 : Fin 6, i0.1 < 3 → 3 ≤ i1.1 →
    ∀ x ∈ transT i0 ∩ transT i1,
    (({11, 12, x} : Block13) ∩ p18Blk p 12).card ≤ 1 → (p18Blk p 12 ∩ transT i0).card ≤ 1 →
    (p18Blk p 12 ∩ transT i1).card ≤ 1 →
    Disjoint (p18Blk p 12) (transT i0) ∨ Disjoint (p18Blk p 12) (transT i1) := by
  decide

lemma trans_lt9 : ∀ i : Fin 6, ∀ x ∈ transT i, x.1 < 9 := by decide

lemma trans_no_1112 : ∀ i : Fin 6, (11 : Fin 13) ∉ transT i ∧ (12 : Fin 13) ∉ transT i ∧
    (9 : Fin 13) ∉ transT i := by decide

/-- At most 4 pairwise disjoint grid pairs. -/
lemma match_card_le4 (U : Finset (Fin 18)) (hU : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → p18Disj p q = true) :
    U.card ≤ 4 := by
  have hdisj : (U : Set (Fin 18)).PairwiseDisjoint p18Set := by
    intro p hp q hq hne
    exact (p18_disj_iff p q).mp (hU p (mem_coe.mp hp) q (mem_coe.mp hq) hne)
  have h1 := card_biUnion hdisj
  rw [sum_congr rfl (fun p _ => p18Set_card p), sum_const, smul_eq_mul] at h1
  have h2 : (U.biUnion p18Set).card ≤ 9 := (card_le_univ _).trans (by simp)
  omega

lemma validUV6_swap {U V : Finset (Fin 18)} {fU fV : Fin 18 → Fin 6} (h : ValidUV6 V U fV fU) :
    ValidUV6 U V fU fV :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun u hu v hv hd =>
    (h.2.2.2.2 v hv u hu (by rw [p18_disj_symm]; exact hd)).symm⟩

lemma exists_validUV6_of (U V : Finset (Fin 18)) (hUV : Disjoint U V)
    (hU4 : U.card ≤ 4) (hV4 : V.card ≤ 4) (hmin : U.card ≤ 2 ∨ V.card ≤ 2)
    (hUm : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → p18Disj p q = true)
    (hVm : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → p18Disj p q = true) :
    ∃ fU fV, ValidUV6 U V fU fV := by
  rcases hmin with h | h
  · obtain ⟨fV, fU, hv⟩ := exists_validUV6_le4_le2 V U hUV.symm hV4 h hVm hUm
    exact ⟨fU, fV, validUV6_swap hv⟩
  · exact exists_validUV6_le4_le2 U V hUV hU4 h hUm hVm

/-- Counting the block types of `F`. -/
lemma count_types (F : Finset Block13) :
    (univ.filter fun p : Fin 18 => p18Blk p 11 ∈ F).card +
    (univ.filter fun p : Fin 18 => p18Blk p 12 ∈ F).card +
    (univ.filter fun i : Fin 6 => transT i ∈ F).card +
    (F.filter fun S => (11 : Fin 13) ∈ S ∧ (12 : Fin 13) ∈ S).card +
    (F.filter fun S => S = {9, 10, 11} ∨ S = {9, 10, 12}).card ≤ F.card := by
  set A := (univ.filter fun p : Fin 18 => p18Blk p 11 ∈ F).image (fun p => p18Blk p 11)
  set B := (univ.filter fun p : Fin 18 => p18Blk p 12 ∈ F).image (fun p => p18Blk p 12)
  set C := (univ.filter fun i : Fin 6 => transT i ∈ F).image transT
  set D := F.filter fun S => (11 : Fin 13) ∈ S ∧ (12 : Fin 13) ∈ S
  set E := F.filter fun S => S = {9, 10, 11} ∨ S = {9, 10, 12}
  have hA : A.card = (univ.filter fun p : Fin 18 => p18Blk p 11 ∈ F).card :=
    card_image_of_injective _ (fun p q h => blk11_inj p q h)
  have hB : B.card = (univ.filter fun p : Fin 18 => p18Blk p 12 ∈ F).card :=
    card_image_of_injective _ (fun p q h => blk12_inj p q h)
  have hC : C.card = (univ.filter fun i : Fin 6 => transT i ∈ F).card :=
    card_image_of_injective _ (by decide)
  have hsub : A ∪ B ∪ C ∪ D ∪ E ⊆ F := by
    intro S hS
    simp only [mem_union] at hS
    rcases hS with (((hS | hS) | hS) | hS) | hS
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hS; exact (mem_filter.mp hp).2
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hS; exact (mem_filter.mp hp).2
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hS; exact (mem_filter.mp hi).2
    · exact (mem_filter.mp hS).1
    · exact (mem_filter.mp hS).1
  have hAB : Disjoint A B := by
    rw [disjoint_left]; intro S hA' hB'
    obtain ⟨p, _, rfl⟩ := mem_image.mp hA'; obtain ⟨q, _, hq⟩ := mem_image.mp hB'
    exact (blk_facts p).1 (hq ▸ (blk_facts q).2.2.2.1)
  have hABC : Disjoint (A ∪ B) C := by
    rw [disjoint_left]; intro S hS hC'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC'
    rcases mem_union.mp hS with hA' | hB'
    · obtain ⟨p, _, hp⟩ := mem_image.mp hA'; exact (trans_no_1112 i).1 (hp ▸ (blk_facts p).2.2.1)
    · obtain ⟨p, _, hp⟩ := mem_image.mp hB'; exact (trans_no_1112 i).2.1 (hp ▸ (blk_facts p).2.2.2.1)
  have hABCD : Disjoint (A ∪ B ∪ C) D := by
    rw [disjoint_left]; intro S hS hD'
    have h11 := (mem_filter.mp hD').2.1; have h12 := (mem_filter.mp hD').2.2
    rcases mem_union.mp hS with hS | hC'
    · rcases mem_union.mp hS with hA' | hB'
      · obtain ⟨p, _, rfl⟩ := mem_image.mp hA'; exact (blk_facts p).1 h12
      · obtain ⟨p, _, rfl⟩ := mem_image.mp hB'; exact (blk_facts p).2.1 h11
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hC'; exact (trans_no_1112 i).1 h11
  have hABCDE : Disjoint (A ∪ B ∪ C ∪ D) E := by
    rw [disjoint_left]; intro S hS hE'
    have h9 : (9 : Fin 13) ∈ S := by
      rcases (mem_filter.mp hE').2 with rfl | rfl <;> decide
    have hn : ¬ ((11 : Fin 13) ∈ S ∧ (12 : Fin 13) ∈ S) := by
      rcases (mem_filter.mp hE').2 with rfl | rfl <;> decide
    rcases mem_union.mp hS with hS | hD'
    · rcases mem_union.mp hS with hS | hC'
      · rcases mem_union.mp hS with hA' | hB'
        · obtain ⟨p, _, rfl⟩ := mem_image.mp hA'; exact (blk_facts p).2.2.2.2.1 h9
        · obtain ⟨p, _, rfl⟩ := mem_image.mp hB'; exact (blk_facts p).2.2.2.2.2.1 h9
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hC'; exact (trans_no_1112 i).2.2 h9
    · exact hn (mem_filter.mp hD').2
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hABCDE, card_union_of_disjoint hABCD, card_union_of_disjoint hABC,
    card_union_of_disjoint hAB, hA, hB, hC] at hcard
  exact hcard

def liftC (Q : Finset (Fin 18)) (α : Fin 8) (f : Fin 18 → Fin 6) : Fin 18 → Fin 8 :=
  fun p => if p ∈ Q then α else ⟨(f p).1, by omega⟩

lemma liftC_lt6 {Q : Finset (Fin 18)} {α : Fin 8} {f : Fin 18 → Fin 6} {p : Fin 18} (hp : p ∉ Q) :
    liftC Q α f p = ⟨(f p).1, by omega⟩ := by
  unfold liftC; rw [if_neg hp]

lemma liftC_Q {Q : Finset (Fin 18)} {α : Fin 8} {f : Fin 18 → Fin 6} {p : Fin 18} (hp : p ∈ Q) :
    liftC Q α f p = α := by
  unfold liftC; rw [if_pos hp]

/-- Generic builder of `ColData` from a `ValidUV6` coloring plus at most one special block. -/
lemma build_colData (F : Finset Block13)
    (fU fV : Fin 18 → Fin 6) (QU QV : Finset (Fin 18)) (α cW cZ : Fin 8)
    (hval : ValidUV6 ((univ.filter fun p : Fin 18 => p18Blk p 11 ∈ F) \ QU)
      ((univ.filter fun p : Fin 18 => p18Blk p 12 ∈ F) \ QV) fU fV)
    (hQ1 : QU.card + QV.card ≤ 1)
    (hα : α = 6 ∨ α = 7)
    (hQUt : ∀ q ∈ QU, ∀ i, transT i ∈ F → α = tcol i → Disjoint (p18Blk q 11) (transT i))
    (hQVt : ∀ q ∈ QV, ∀ i, transT i ∈ F → α = tcol i → Disjoint (p18Blk q 12) (transT i))
    (hW : ∀ S ∈ F, (11 : Fin 13) ∈ S → (12 : Fin 13) ∈ S →
      (cW.1 < 6 → (∀ p, p18Blk p 11 ∈ F → p ∉ QU → cW.1 ≠ (fU p).1) ∧
        (∀ p, p18Blk p 12 ∈ F → p ∉ QV → cW.1 ≠ (fV p).1) ∧
        ∀ k : Fin 6, k.1 = cW.1 → Disjoint S (stdL4Fn k)) ∧
      ((QU ∪ QV).Nonempty → cW ≠ α) ∧
      (∀ i, transT i ∈ F → cW = tcol i → Disjoint S (transT i)))
    (hZ : ({9, 10, 11} : Block13) ∈ F ∨ ({9, 10, 12} : Block13) ∈ F →
      (cZ = 6 ∨ cZ = 7) ∧ (∀ T ∈ F, (11 : Fin 13) ∈ T → (12 : Fin 13) ∈ T → cZ ≠ cW) ∧
      ((QU ∪ QV).Nonempty → cZ ≠ α)) :
    ColData F (liftC QU α fU) (liftC QV α fV) cW cZ := by
  have hα6 : 6 ≤ α.1 := by rcases hα with rfl | rfl <;> decide
  have hmemU : ∀ p, p18Blk p 11 ∈ F → p ∉ QU →
      p ∈ (univ.filter fun p : Fin 18 => p18Blk p 11 ∈ F) \ QU :=
    fun p hp hq => mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, hq⟩
  have hmemV : ∀ p, p18Blk p 12 ∈ F → p ∉ QV →
      p ∈ (univ.filter fun p : Fin 18 => p18Blk p 12 ∈ F) \ QV :=
    fun p hp hq => mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, hq⟩
  have hQU_ne : ∀ q ∈ QU, (QU ∪ QV).Nonempty := fun q hq => ⟨q, mem_union_left _ hq⟩
  have hQV_ne : ∀ q ∈ QV, (QU ∪ QV).Nonempty := fun q hq => ⟨q, mem_union_right _ hq⟩
  have hQU1 : ∀ p ∈ QU, ∀ q ∈ QU, p = q := fun p hp q hq =>
    card_le_one.mp (by omega) p hp q hq
  have hQV1 : ∀ p ∈ QV, ∀ q ∈ QV, p = q := fun p hp q hq =>
    card_le_one.mp (by omega) p hp q hq
  have hQUV : ∀ p ∈ QU, ∀ q ∈ QV, False := fun p hp q hq => by
    have h1 : 1 ≤ QU.card := card_pos.mpr ⟨p, hp⟩
    have h2 : 1 ≤ QV.card := card_pos.mpr ⟨q, hq⟩
    omega
  have hfU6 : ∀ p, (⟨(fU p).1, by omega⟩ : Fin 8) ≠ α := fun p h => by
    have := congrArg Fin.val h; simp at this; omega
  have hfV6 : ∀ p, (⟨(fV p).1, by omega⟩ : Fin 8) ≠ α := fun p h => by
    have := congrArg Fin.val h; simp at this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp k hk
    by_cases hq : p ∈ QU
    · rw [liftC_Q hq] at hk; omega
    · rw [liftC_lt6 hq] at hk
      have hkeq : k = fU p := Fin.ext hk
      exact p18_av_disj_stdL4 p 11 (Or.inl rfl) k (hkeq ▸ hval.1 p (hmemU p hp hq))
  · intro p hp k hk
    by_cases hq : p ∈ QV
    · rw [liftC_Q hq] at hk; omega
    · rw [liftC_lt6 hq] at hk
      have hkeq : k = fV p := Fin.ext hk
      exact p18_av_disj_stdL4 p 12 (Or.inr rfl) k (hkeq ▸ hval.2.1 p (hmemV p hp hq))
  · intro p q hp hq hne
    by_cases hpq : p ∈ QU <;> by_cases hqq : q ∈ QU
    · exact absurd (hQU1 p hpq q hqq) hne
    · rw [liftC_Q hpq, liftC_lt6 hqq]; exact (hfU6 q).symm
    · rw [liftC_lt6 hpq, liftC_Q hqq]; exact hfU6 p
    · rw [liftC_lt6 hpq, liftC_lt6 hqq]; intro h
      have h' : fU p = fU q := Fin.ext (by have := congrArg Fin.val h; simpa using this)
      exact hne (hval.2.2.1 (mem_coe.mpr (hmemU p hp hpq)) (mem_coe.mpr (hmemU q hq hqq)) h')
  · intro p q hp hq hne
    by_cases hpq : p ∈ QV <;> by_cases hqq : q ∈ QV
    · exact absurd (hQV1 p hpq q hqq) hne
    · rw [liftC_Q hpq, liftC_lt6 hqq]; exact (hfV6 q).symm
    · rw [liftC_lt6 hpq, liftC_Q hqq]; exact hfV6 p
    · rw [liftC_lt6 hpq, liftC_lt6 hqq]; intro h
      have h' : fV p = fV q := Fin.ext (by have := congrArg Fin.val h; simpa using this)
      exact hne (hval.2.2.2.1 (mem_coe.mpr (hmemV p hp hpq)) (mem_coe.mpr (hmemV q hq hqq)) h')
  · intro p q hp hq hd
    by_cases hpq : p ∈ QU <;> by_cases hqq : q ∈ QV
    · exact (hQUV p hpq q hqq).elim
    · rw [liftC_Q hpq, liftC_lt6 hqq]; exact (hfV6 q).symm
    · rw [liftC_lt6 hpq, liftC_Q hqq]; exact hfU6 p
    · rw [liftC_lt6 hpq, liftC_lt6 hqq]; intro h
      have h' : fU p = fV q := Fin.ext (by have := congrArg Fin.val h; simpa using this)
      exact hval.2.2.2.2 p (hmemU p hp hpq) q (hmemV q hq hqq) hd h'
  · intro p i hp hi h
    by_cases hpq : p ∈ QU
    · rw [liftC_Q hpq] at h; exact hQUt p hpq i hi h
    · rw [liftC_lt6 hpq] at h; exfalso
      have := congrArg Fin.val h; unfold tcol at this; split_ifs at this <;> simp at this <;> omega
  · intro p i hp hi h
    by_cases hpq : p ∈ QV
    · rw [liftC_Q hpq] at h; exact hQVt p hpq i hi h
    · rw [liftC_lt6 hpq] at h; exfalso
      have := congrArg Fin.val h; unfold tcol at this; split_ifs at this <;> simp at this <;> omega
  · intro S hS h11 h12 p hp
    have hw := hW S hS h11 h12
    by_cases hpq : p ∈ QU
    · rw [liftC_Q hpq]; exact (hw.2.1 (hQU_ne p hpq)).symm
    · rw [liftC_lt6 hpq]; intro h
      have hv := congrArg Fin.val h; simp only at hv
      exact (hw.1 (by omega)).1 p hp hpq hv.symm
  · intro S hS h11 h12 p hp
    have hw := hW S hS h11 h12
    by_cases hpq : p ∈ QV
    · rw [liftC_Q hpq]; exact (hw.2.1 (hQV_ne p hpq)).symm
    · rw [liftC_lt6 hpq]; intro h
      have hv := congrArg Fin.val h; simp only at hv
      exact (hw.1 (by omega)).2.1 p hp hpq hv.symm
  · intro S hS h11 h12 k hk
    exact ((hW S hS h11 h12).1 (by omega)).2.2 k hk
  · intro S hS h11 h12 i hi h
    exact (hW S hS h11 h12).2.2 i hi h
  · intro h; exact (hZ h).1
  · intro h T hT h11 h12; exact (hZ h).2.1 T hT h11 h12
  · intro hz p hp
    have hz' := hZ (Or.inl hz)
    by_cases hpq : p ∈ QU
    · rw [liftC_Q hpq]; exact (hz'.2.2 (hQU_ne p hpq)).symm
    · rw [liftC_lt6 hpq]; intro h
      have hv := congrArg Fin.val h; simp only at hv
      rcases hz'.1 with h6 | h6 <;> rw [h6] at hv <;> simp at hv <;> omega
  · intro hz p hp
    have hz' := hZ (Or.inr hz)
    by_cases hpq : p ∈ QV
    · rw [liftC_Q hpq]; exact (hz'.2.2 (hQV_ne p hpq)).symm
    · rw [liftC_lt6 hpq]; intro h
      have hv := congrArg Fin.val h; simp only at hv
      rcases hz'.1 with h6 | h6 <;> rw [h6] at hv <;> simp at hv <;> omega

end E19N46W02

open Finset
open E19H43Core

namespace E19N46W02

/-- Basic facts about the U/V/T/W/Z decomposition of `F`. -/
lemma ctx_facts (F : Finset Block13)
    (hFF : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1) (hFc : F.card ≤ 7) :
    let U := univ.filter fun p : Fin 18 => p18Blk p 11 ∈ F
    let V := univ.filter fun p : Fin 18 => p18Blk p 12 ∈ F
    let nT := (univ.filter fun i : Fin 6 => transT i ∈ F).card
    let nW := (F.filter fun S => (11 : Fin 13) ∈ S ∧ (12 : Fin 13) ∈ S).card
    let nZ := (F.filter fun S => S = {9, 10, 11} ∨ S = {9, 10, 12}).card
    U.card + V.card + nT + nW + nZ ≤ 7 ∧
    (∀ Q : Finset (Fin 18), ∀ p ∈ U \ Q, ∀ q ∈ U \ Q, p ≠ q → p18Disj p q = true) ∧
    (∀ Q : Finset (Fin 18), ∀ p ∈ V \ Q, ∀ q ∈ V \ Q, p ≠ q → p18Disj p q = true) ∧
    Disjoint U V ∧ U.card ≤ 4 ∧ V.card ≤ 4 ∧
    (∀ i j : Fin 6, i ≠ j → transT i ∈ F → transT j ∈ F → 2 ≤ nT) ∧
    (∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → transT i ∈ F → transT j ∈ F → transT k ∈ F → 3 ≤ nT) ∧
    (∀ i, transT i ∈ F → 1 ≤ nT) ∧
    (∀ S ∈ F, (11 : Fin 13) ∈ S → (12 : Fin 13) ∈ S → 1 ≤ nW) ∧
    (({9, 10, 11} : Block13) ∈ F ∨ ({9, 10, 12} : Block13) ∈ F → 1 ≤ nZ) ∧
    (∀ S ∈ F, ∀ T ∈ F, (11 : Fin 13) ∈ S → (12 : Fin 13) ∈ S → (11 : Fin 13) ∈ T →
      (12 : Fin 13) ∈ T → S = T) := by
  intro U V nT nW nZ
  have hUm : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → p18Disj p q = true := fun p hp q hq hne =>
    blk_match11 p q hne (hFF _ (mem_filter.mp hp).2 _ (mem_filter.mp hq).2 (fun h => hne (blk11_inj _ _ h)))
  have hVm : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → p18Disj p q = true := fun p hp q hq hne =>
    blk_match12 p q hne (hFF _ (mem_filter.mp hp).2 _ (mem_filter.mp hq).2 (fun h => hne (blk12_inj _ _ h)))
  refine ⟨(count_types F).trans hFc, fun Q p hp q hq => hUm p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1,
    fun Q p hp q hq => hVm p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1, ?_,
    match_card_le4 U hUm, match_card_le4 V hVm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]; intro p hpU hpV
    have h1 := hFF _ (mem_filter.mp hpU).2 _ (mem_filter.mp hpV).2
      (fun h => (blk_facts p).1 (h ▸ (blk_facts p).2.2.2.1))
    have := blk_same p; omega
  · intro i j hij hi hj
    have hsub : ({i, j} : Finset (Fin 6)) ⊆ univ.filter fun i => transT i ∈ F := by
      intro k hk; simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hi, hj]
    have := card_le_card hsub; rwa [card_pair hij] at this
  · intro i j k hij hik hjk hi hj hk
    have hsub : ({i, j, k} : Finset (Fin 6)) ⊆ univ.filter fun i => transT i ∈ F := by
      intro l hl; simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl <;> simp [hi, hj, hk]
    have := card_le_card hsub
    rwa [card_insert_of_notMem (by simp [hij, hik]), card_pair hjk] at this
  · intro i hi; exact card_pos.mpr ⟨i, by simp [hi]⟩
  · intro S hS h1 h2; exact card_pos.mpr ⟨S, mem_filter.mpr ⟨hS, h1, h2⟩⟩
  · rintro (h | h)
    · exact card_pos.mpr ⟨_, mem_filter.mpr ⟨h, Or.inl rfl⟩⟩
    · exact card_pos.mpr ⟨_, mem_filter.mpr ⟨h, Or.inr rfl⟩⟩
  · intro S hS T hT a b c d
    by_contra hne; have := hFF S hS T hT hne; have := two_le_inter_of_W a b c d; omega

lemma tcol_iff : ∀ i : Fin 6, (tcol i = 6 ↔ i.1 < 3) ∧ (tcol i = 7 ↔ 3 ≤ i.1) := by decide

/-- Case B: `|U| ≥ 3` and `|V| ≥ 3`, with a free special color `α`. -/
lemma caseB (F : Finset Block13)
    (hFF : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1) (hFc : F.card ≤ 7)
    (hB : 3 ≤ (univ.filter fun p : Fin 18 => p18Blk p 11 ∈ F).card ∧
      3 ≤ (univ.filter fun p : Fin 18 => p18Blk p 12 ∈ F).card)
    (α β : Fin 8) (hα67 : α = 6 ∨ α = 7) (hβ67 : β = 6 ∨ β = 7) (hαβ : α ≠ β)
    (hnoα : ∀ i, transT i ∈ F → α = tcol i → False) :
    ∃ gU gV cW cZ, ColData F gU gV cW cZ := by
  obtain ⟨hcount, hUmS, hVmS, hUV, hU4, hV4, _, _, hT1, hW1, hZ1, _⟩ := ctx_facts F hFF hFc
  set U := univ.filter fun p : Fin 18 => p18Blk p 11 ∈ F
  set V := univ.filter fun p : Fin 18 => p18Blk p 12 ∈ F
  have hβ6 : ¬ β.1 < 6 := by rcases hβ67 with h | h <;> rw [h] <;> decide
  have hW : ∀ (QU QV : Finset (Fin 18)) (fU fV : Fin 18 → Fin 6),
      ∀ S ∈ F, (11 : Fin 13) ∈ S → (12 : Fin 13) ∈ S →
      (β.1 < 6 → (∀ p, p18Blk p 11 ∈ F → p ∉ QU → β.1 ≠ (fU p).1) ∧
        (∀ p, p18Blk p 12 ∈ F → p ∉ QV → β.1 ≠ (fV p).1) ∧
        ∀ k : Fin 6, k.1 = β.1 → Disjoint S (stdL4Fn k)) ∧
      ((QU ∪ QV).Nonempty → β ≠ α) ∧
      (∀ i, transT i ∈ F → β = tcol i → Disjoint S (transT i)) := by
    intro QU QV fU fV S hS h11 h12
    have hnW := hW1 S hS h11 h12
    refine ⟨fun h => absurd h hβ6, fun _ => hαβ.symm, fun i hi _ => ?_⟩
    exfalso; have := hT1 i hi; omega
  have hZ : ∀ (QU QV : Finset (Fin 18)),
      ({9, 10, 11} : Block13) ∈ F ∨ ({9, 10, 12} : Block13) ∈ F →
      (β = 6 ∨ β = 7) ∧ (∀ T ∈ F, (11 : Fin 13) ∈ T → (12 : Fin 13) ∈ T → β ≠ β) ∧
      ((QU ∪ QV).Nonempty → β ≠ α) := by
    intro QU QV hz
    have := hZ1 hz
    refine ⟨hβ67, fun T hT h11 h12 => ?_, fun _ => hαβ.symm⟩
    exfalso; have := hW1 T hT h11 h12; omega
  rcases (show V.card = 3 ∨ U.card = 3 by omega) with hV3 | hU3
  · obtain ⟨q, hq⟩ := card_pos.mp (show 0 < V.card by omega)
    have hVq : (V \ {q}).card = 2 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hq), card_singleton]; omega
    obtain ⟨fU, fV, hval⟩ := exists_validUV6_of (U \ ∅) (V \ {q})
      (by rw [sdiff_empty]; exact hUV.mono_right sdiff_subset) (by rw [sdiff_empty]; exact hU4)
      (by omega) (Or.inr (by omega)) (hUmS ∅) (hVmS {q})
    exact ⟨_, _, β, β, build_colData F fU fV ∅ {q} α β β hval (by simp) hα67 (by simp)
      (fun _ _ i hi h => (hnoα i hi h).elim) (hW ∅ {q} fU fV) (hZ ∅ {q})⟩
  · obtain ⟨q, hq⟩ := card_pos.mp (show 0 < U.card by omega)
    have hUq : (U \ {q}).card = 2 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hq), card_singleton]; omega
    obtain ⟨fU, fV, hval⟩ := exists_validUV6_of (U \ {q}) (V \ ∅)
      (by rw [sdiff_empty]; exact hUV.mono_left sdiff_subset) (by omega) (by rw [sdiff_empty]; exact hV4)
      (Or.inl (by omega)) (hUmS {q}) (hVmS ∅)
    exact ⟨_, _, β, β, build_colData F fU fV {q} ∅ α β β hval (by simp) hα67
      (fun _ _ i hi h => (hnoα i hi h).elim) (by simp) (hW {q} ∅ fU fV) (hZ {q} ∅)⟩

/-- The W-color pick: a color of `avW` avoiding `≤ 3` used colors. -/
lemma pick_cW (SW : Block13) (x : Fin 13) (hx : x.1 < 9) (hSW : SW = {11, 12, x})
    (used : Finset (Fin 6)) (hused : used.card ≤ 3) :
    ∃ c : Fin 6, c ∉ used ∧ Disjoint SW (stdL4Fn c) := by
  have hav := avW_card x hx
  rw [← hSW] at hav
  have h := card_le_card_sdiff_add_card (s := univ.filter fun k : Fin 6 => Disjoint SW (stdL4Fn k)) (t := used)
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < ((univ.filter fun k : Fin 6 => Disjoint SW (stdL4Fn k)) \ used).card by omega)
  exact ⟨c, (mem_sdiff.mp hc).2, (mem_filter.mp (mem_sdiff.mp hc).1).2⟩

/-- Doubly blocked W with `|U| + |V| = 4`: one special block plus pigeonhole for `W`. -/
lemma caseA_dbl4 (F : Finset Block13)
    (hFF : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1) (hFc : F.card ≤ 7)
    (SW : Block13) (hSW : SW ∈ F) (hW11 : (11 : Fin 13) ∈ SW) (hW12 : (12 : Fin 13) ∈ SW)
    (x : Fin 13) (hx9 : x.1 < 9) (hSWx : SW = {11, 12, x})
    (i0 i1 : Fin 6) (hi03 : i0.1 < 3) (hi13 : 3 ≤ i1.1) (hi0F : transT i0 ∈ F) (hi1F : transT i1 ∈ F)
    (hx0 : x ∈ transT i0) (hx1 : x ∈ transT i1)
    (h4 : (univ.filter fun p : Fin 18 => p18Blk p 11 ∈ F).card +
      (univ.filter fun p : Fin 18 => p18Blk p 12 ∈ F).card = 4) :
    ∃ gU gV cW cZ, ColData F gU gV cW cZ := by
  obtain ⟨hcount, hUmS, hVmS, hUV, hU4, hV4, hT2, hT3, hT1, hW1, hZ1, hWuniq⟩ := ctx_facts F hFF hFc
  set U := univ.filter fun p : Fin 18 => p18Blk p 11 ∈ F
  set V := univ.filter fun p : Fin 18 => p18Blk p 12 ∈ F
  have hi01 : i0 ≠ i1 := fun h => by rw [h] at hi03; omega
  have hnT2 := hT2 i0 i1 hi01 hi0F hi1F
  have hnW1 := hW1 SW hSW hW11 hW12
  have honly : ∀ i, transT i ∈ F → i = i0 ∨ i = i1 := by
    intro i hi; by_contra hne; push Not at hne
    have := hT3 i0 i1 i hi01 (Ne.symm hne.1) (Ne.symm hne.2) hi0F hi1F hi; omega
  have hnoZ : ¬ (({9, 10, 11} : Block13) ∈ F ∨ ({9, 10, 12} : Block13) ∈ F) := fun hz => by
    have := hZ1 hz; omega
  have hx01 : x ∈ transT i0 ∩ transT i1 := mem_inter.mpr ⟨hx0, hx1⟩
  -- generic finisher once the special color and reduced coloring are known
  have hfin : ∀ (QU QV : Finset (Fin 18)) (α : Fin 8) (fU fV : Fin 18 → Fin 6),
      ValidUV6 (U \ QU) (V \ QV) fU fV → QU.card + QV.card ≤ 1 → (α = 6 ∨ α = 7) →
      (∀ q ∈ QU, ∀ i, transT i ∈ F → α = tcol i → Disjoint (p18Blk q 11) (transT i)) →
      (∀ q ∈ QV, ∀ i, transT i ∈ F → α = tcol i → Disjoint (p18Blk q 12) (transT i)) →
      ((U \ QU).card + (V \ QV).card ≤ 3) →
      ∃ gU gV cW cZ, ColData F gU gV cW cZ := by
    intro QU QV α fU fV hval hQ hα hQU hQV hsz
    set used := (U \ QU).image fU ∪ (V \ QV).image fV
    have hc1 := card_image_le (s := U \ QU) (f := fU)
    have hc2 := card_image_le (s := V \ QV) (f := fV)
    have hused : used.card ≤ 3 := (card_union_le _ _).trans (by omega)
    obtain ⟨c, hcu, hcd⟩ := pick_cW SW x hx9 hSWx used hused
    have hα6 : 6 ≤ α.1 := by rcases hα with rfl | rfl <;> decide
    refine ⟨_, _, _, _, build_colData F fU fV QU QV α ⟨c.1, by omega⟩ 6 hval hQ hα hQU hQV ?_ ?_⟩
    · intro S hS h11 h12
      have hSeq : S = SW := hWuniq S hS SW hSW h11 h12 hW11 hW12
      refine ⟨fun _ => ⟨fun p hp hpq h => ?_, fun p hp hpq h => ?_, fun k hk => ?_⟩, fun _ h => ?_, fun i _ h => ?_⟩
      · exact hcu (mem_union_left _ (mem_image.mpr ⟨p, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, hpq⟩,
          Fin.ext h.symm⟩))
      · exact hcu (mem_union_right _ (mem_image.mpr ⟨p, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, hpq⟩,
          Fin.ext h.symm⟩))
      · have hkc : k = c := Fin.ext hk
        rw [hSeq, hkc]; exact hcd
      · have := congrArg Fin.val h; simp only at this; omega
      · have := congrArg Fin.val h; unfold tcol at this; split_ifs at this <;> simp at this <;> omega
    · intro hz; exact absurd hz hnoZ
  by_cases hUne : U.Nonempty
  · obtain ⟨q, hq⟩ := hUne
    have hqF : p18Blk q 11 ∈ F := (mem_filter.mp hq).2
    have h1 : (({11, 12, x} : Block13) ∩ p18Blk q 11).card ≤ 1 := by
      rw [← hSWx]; exact hFF SW hSW _ hqF (fun h => (blk_facts q).1 (h ▸ hW12))
    have h2 := hFF _ hqF _ hi0F (fun h => (trans_no_1112 i0).1 (h ▸ (blk_facts q).2.2.1))
    have h3 := hFF _ hqF _ hi1F (fun h => (trans_no_1112 i1).1 (h ▸ (blk_facts q).2.2.1))
    have hsplit := q_split11 q i0 i1 hi03 hi13 x hx01 h1 h2 h3
    obtain ⟨α, hα, hαt⟩ : ∃ α : Fin 8, (α = 6 ∨ α = 7) ∧
        ∀ i, transT i ∈ F → α = tcol i → Disjoint (p18Blk q 11) (transT i) := by
      by_cases hd0 : Disjoint (p18Blk q 11) (transT i0)
      · refine ⟨6, Or.inl rfl, fun i hi h => ?_⟩
        rcases honly i hi with h' | h'
        · rw [h']; exact hd0
        · rw [h'] at h; have := (tcol_iff i1).1.1 h.symm; omega
      · refine ⟨7, Or.inr rfl, fun i hi h => ?_⟩
        rcases honly i hi with h' | h'
        · rw [h'] at h; have := (tcol_iff i0).2.1 h.symm; omega
        · rw [h']; exact hsplit.resolve_left hd0
    have hUq : (U \ {q}).card + 1 = U.card := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hq), card_singleton]
      have : 1 ≤ U.card := card_pos.mpr ⟨q, hq⟩; omega
    obtain ⟨fU, fV, hval⟩ := exists_validUV6_of (U \ {q}) (V \ ∅)
      (by rw [sdiff_empty]; exact hUV.mono_left sdiff_subset) (by omega) (by rw [sdiff_empty]; exact hV4)
      (by rw [sdiff_empty]; omega) (hUmS {q}) (hVmS ∅)
    exact hfin {q} ∅ α fU fV hval (by simp) hα
      (fun q' hq' i hi h => by rw [mem_singleton.mp hq']; exact hαt i hi h) (by simp) (by rw [sdiff_empty]; omega)
  · have hU0 : U.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hUne)
    obtain ⟨q, hq⟩ := card_pos.mp (show 0 < V.card by omega)
    have hqF : p18Blk q 12 ∈ F := (mem_filter.mp hq).2
    have h1 : (({11, 12, x} : Block13) ∩ p18Blk q 12).card ≤ 1 := by
      rw [← hSWx]; exact hFF SW hSW _ hqF (fun h => (blk_facts q).2.1 (h ▸ hW11))
    have h2 := hFF _ hqF _ hi0F (fun h => (trans_no_1112 i0).2.1 (h ▸ (blk_facts q).2.2.2.1))
    have h3 := hFF _ hqF _ hi1F (fun h => (trans_no_1112 i1).2.1 (h ▸ (blk_facts q).2.2.2.1))
    have hsplit := q_split12 q i0 i1 hi03 hi13 x hx01 h1 h2 h3
    obtain ⟨α, hα, hαt⟩ : ∃ α : Fin 8, (α = 6 ∨ α = 7) ∧
        ∀ i, transT i ∈ F → α = tcol i → Disjoint (p18Blk q 12) (transT i) := by
      by_cases hd0 : Disjoint (p18Blk q 12) (transT i0)
      · refine ⟨6, Or.inl rfl, fun i hi h => ?_⟩
        rcases honly i hi with h' | h'
        · rw [h']; exact hd0
        · rw [h'] at h; have := (tcol_iff i1).1.1 h.symm; omega
      · refine ⟨7, Or.inr rfl, fun i hi h => ?_⟩
        rcases honly i hi with h' | h'
        · rw [h'] at h; have := (tcol_iff i0).2.1 h.symm; omega
        · rw [h']; exact hsplit.resolve_left hd0
    have hVq : (V \ {q}).card + 1 = V.card := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hq), card_singleton]
      have : 1 ≤ V.card := card_pos.mpr ⟨q, hq⟩; omega
    obtain ⟨fU, fV, hval⟩ := exists_validUV6_of (U \ ∅) (V \ {q})
      (by rw [sdiff_empty]; exact hUV.mono_right sdiff_subset) (by rw [sdiff_empty]; exact hU4) (by omega)
      (by rw [sdiff_empty]; omega) (hUmS ∅) (hVmS {q})
    exact hfin ∅ {q} α fU fV hval (by simp) hα (by simp)
      (fun q' hq' i hi h => by rw [mem_singleton.mp hq']; exact hαt i hi h) (by rw [sdiff_empty]; omega)

/-- Existence of valid color data for every admissible `F`. -/
theorem exists_colData (F : Finset Block13) (hF3 : ∀ S ∈ F, S.card = 3)
    (hFF : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1) (hFc : F.card ≤ 7) :
    ∃ gU gV cW cZ, ColData F gU gV cW cZ := by
  obtain ⟨hcount, hUmS, hVmS, hUV, hU4, hV4, hT2, hT3, hT1, hW1, hZ1, hWuniq⟩ := ctx_facts F hFF hFc
  set U := univ.filter fun p : Fin 18 => p18Blk p 11 ∈ F
  set V := univ.filter fun p : Fin 18 => p18Blk p 12 ∈ F
  by_cases hB : 3 ≤ U.card ∧ 3 ≤ V.card
  · by_cases hex : ∃ i : Fin 6, i.1 < 3 ∧ transT i ∈ F
    · refine caseB F hFF hFc hB 7 6 (Or.inr rfl) (Or.inl rfl) (by decide) ?_
      intro i hi h; obtain ⟨j, hj3, hjF⟩ := hex
      have hi3 : 3 ≤ i.1 := (tcol_iff i).2.1 h.symm
      have hij : j ≠ i := fun h' => by rw [h'] at hj3; omega
      have := hT2 j i hij hjF hi; omega
    · refine caseB F hFF hFc hB 6 7 (Or.inl rfl) (Or.inr rfl) (by decide) ?_
      intro i hi h; exact hex ⟨i, (tcol_iff i).1.1 h.symm, hi⟩
  · have hmin : U.card ≤ 2 ∨ V.card ≤ 2 := by omega
    obtain ⟨fU, fV, hval0⟩ := exists_validUV6_of U V hUV hU4 hV4 hmin
      (by simpa only [sdiff_empty] using hUmS ∅) (by simpa only [sdiff_empty] using hVmS ∅)
    have hval : ValidUV6 (U \ ∅) (V \ ∅) fU fV := by simpa only [sdiff_empty] using hval0
    by_cases hWex : ∃ S ∈ F, (11 : Fin 13) ∈ S ∧ (12 : Fin 13) ∈ S
    · obtain ⟨SW, hSW, hW11, hW12⟩ := hWex
      have hSWeq : ∀ S ∈ F, (11 : Fin 13) ∈ S → (12 : Fin 13) ∈ S → S = SW :=
        fun S hS h1 h2 => hWuniq S hS SW hSW h1 h2 hW11 hW12
      by_cases hb6 : ∃ i : Fin 6, i.1 < 3 ∧ transT i ∈ F ∧ ¬ Disjoint SW (transT i)
      · by_cases hb7 : ∃ i : Fin 6, 3 ≤ i.1 ∧ transT i ∈ F ∧ ¬ Disjoint SW (transT i)
        · obtain ⟨i0, hi03, hi0F, hi0d⟩ := hb6
          obtain ⟨i1, hi13, hi1F, hi1d⟩ := hb7
          obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.mp hi0d
          have hxS := (mem_inter.mp hx).1; have hxT := (mem_inter.mp hx).2
          have hx9 := trans_lt9 i0 x hxT
          have hx11 : x ≠ 11 := fun h => by rw [h] at hx9; exact absurd hx9 (by decide)
          have hx12 : x ≠ 12 := fun h => by rw [h] at hx9; exact absurd hx9 (by decide)
          have hSWx : SW = {11, 12, x} := by
            have hsub : ({11, 12, x} : Block13) ⊆ SW := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact hW11
              · exact hW12
              · exact hxS
            have hc3 : ({11, 12, x} : Block13).card = 3 := by
              rw [card_insert_of_notMem (by simp [Ne.symm hx11]), card_pair (Ne.symm hx12)]
            exact (eq_of_subset_of_card_le hsub (by rw [hF3 SW hSW, hc3])).symm
          obtain ⟨y, hy⟩ := not_disjoint_iff_nonempty_inter.mp hi1d
          have hyS := (mem_inter.mp hy).1; have hyT := (mem_inter.mp hy).2
          have hx1 : x ∈ transT i1 := by
            rw [hSWx] at hyS; simp only [mem_insert, mem_singleton] at hyS
            rcases hyS with rfl | rfl | rfl
            · exact absurd hyT (trans_no_1112 i1).1
            · exact absurd hyT (trans_no_1112 i1).2.1
            · exact hyT
          have hi01 : i0 ≠ i1 := fun h => by rw [h] at hi03; omega
          have hnT2 := hT2 i0 i1 hi01 hi0F hi1F
          have hnW1 := hW1 SW hSW hW11 hW12
          by_cases h3 : U.card + V.card ≤ 3
          · set used := (U \ ∅).image fU ∪ (V \ ∅).image fV
            have hc1 := card_image_le (s := U \ ∅) (f := fU)
            have hc2 := card_image_le (s := V \ ∅) (f := fV)
            rw [sdiff_empty] at hc1 hc2
            have hused : used.card ≤ 3 := (card_union_le _ _).trans (by simp only [sdiff_empty]; omega)
            obtain ⟨c, hcu, hcd⟩ := pick_cW SW x hx9 hSWx used hused
            refine ⟨_, _, _, _, build_colData F fU fV ∅ ∅ 6 ⟨c.1, by omega⟩ 6 hval (by simp) (Or.inl rfl)
              (by simp) (by simp) ?_ ?_⟩
            · intro S hS h11 h12
              have hSeq := hSWeq S hS h11 h12
              refine ⟨fun _ => ⟨fun p hp hpq h => ?_, fun p hp hpq h => ?_, fun k hk => ?_⟩,
                fun h => by simp at h, fun i _ h => ?_⟩
              · exact hcu (mem_union_left _ (mem_image.mpr ⟨p, mem_sdiff.mpr
                  ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, hpq⟩, Fin.ext h.symm⟩))
              · exact hcu (mem_union_right _ (mem_image.mpr ⟨p, mem_sdiff.mpr
                  ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, hpq⟩, Fin.ext h.symm⟩))
              · have hkc : k = c := Fin.ext hk
                rw [hSeq, hkc]; exact hcd
              · have := congrArg Fin.val h; unfold tcol at this; split_ifs at this <;> simp at this <;> omega
            · intro _
              refine ⟨Or.inl rfl, fun T _ _ _ h => ?_, fun h => by simp at h⟩
              have := congrArg Fin.val h; simp only at this; omega
          · exact caseA_dbl4 F hFF hFc SW hSW hW11 hW12 x hx9 hSWx i0 i1 hi03 hi13 hi0F hi1F hxT hx1
              (by change U.card + V.card = 4; omega)
        · push Not at hb7
          refine ⟨_, _, _, _, build_colData F fU fV ∅ ∅ 6 7 6 hval (by simp) (Or.inl rfl)
            (by simp) (by simp) ?_ ?_⟩
          · intro S hS h11 h12
            refine ⟨fun h => absurd h (by decide), fun h => by simp at h, fun i hi h => ?_⟩
            rw [hSWeq S hS h11 h12]; exact hb7 i ((tcol_iff i).2.1 h.symm) hi
          · intro _; exact ⟨Or.inl rfl, fun _ _ _ _ => by decide, fun h => by simp at h⟩
      · push Not at hb6
        refine ⟨_, _, _, _, build_colData F fU fV ∅ ∅ 6 6 7 hval (by simp) (Or.inl rfl)
          (by simp) (by simp) ?_ ?_⟩
        · intro S hS h11 h12
          refine ⟨fun h => absurd h (by decide), fun h => by simp at h, fun i hi h => ?_⟩
          rw [hSWeq S hS h11 h12]; exact hb6 i ((tcol_iff i).1.1 h.symm) hi
        · intro _; exact ⟨Or.inr rfl, fun _ _ _ _ => by decide, fun h => by simp at h⟩
    · refine ⟨_, _, _, _, build_colData F fU fV ∅ ∅ 6 0 6 hval (by simp) (Or.inl rfl) (by simp) (by simp)
        (fun S hS h11 h12 => absurd ⟨S, hS, h11, h12⟩ hWex)
        (fun _ => ⟨Or.inl rfl, fun T hT h11 h12 => absurd ⟨T, hT, h11, h12⟩ hWex, fun h => by simp at h⟩)⟩

/-- **Standard-coordinate 8-coloring** of any admissible family of `≤ 7` triples. -/
theorem std_col8 (F : Finset Block13) (hF3 : ∀ S ∈ F, S.card = 3) (hFL : ∀ S ∈ F, LinStd S)
    (hFF : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1) (hFc : F.card ≤ 7) :
    ∃ col : Block13 → Fin 8,
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).Nonempty → col S ≠ col T) ∧
      (∀ S ∈ F, ∀ k : Fin 6, (col S).1 = k.1 → Disjoint S (stdL4Fn k)) := by
  obtain ⟨gU, gV, cW, cZ, hd⟩ := exists_colData F hF3 hFF hFc
  exact ⟨colOf gU gV cW cZ, fun S hS T hT hne hint => colOf_ne_aux F hF3 hFL hFF hd S T hS hT hne hint,
    fun S hS k hk => colOf_L4 F hF3 hFL hd S hS k hk⟩

end E19N46W02

open Finset
open E19H43Core

namespace E19N46W02

/-- **`W0 = 2` 8-coloring**: every `L` with standard grid `L4` (up to `e`) and `|L3| ≤ 13`
    has a proper 8-coloring of `L3` sending `L4` into `{0..5}`. -/
theorem w0_2_exists_col8 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L3of L).card ≤ 13)
    (e : Fin 13 ≃ Fin 13)
    (hL4_iso : L4of L = stdL4.image (fun B => B.image e)) :
    ∃ c3 : ↑(L3of L) → Fin 8,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ A : ↑(L3of L), A.1.card = 4 → (c3 A).1 < 6) := by
  have himg_inj : Function.Injective (fun B : Block13 => B.image e) := fun A B h => by
    ext x; have hx := Finset.ext_iff.mp h (e x); simpa [mem_image] using hx
  have hL4c : (L4of L).card = 6 := by
    rw [hL4_iso, card_image_of_injective _ himg_inj, stdL4_card]
  set L3' := (L3of L).filter fun b => b.card = 3 with hL3'
  have hsplit := card_filter_add_card_filter_not (s := L3of L) (p := fun b => b.card = 4)
  have hf4 : (L3of L).filter (fun b => b.card = 4) = L4of L := by
    ext b; simp only [mem_filter, L3of, L4of]
    constructor
    · rintro ⟨⟨hb, _⟩, h4⟩; exact ⟨hb, h4⟩
    · rintro ⟨hb, h4⟩; exact ⟨⟨hb, by omega⟩, h4⟩
  have hf3 : (L3of L).filter (fun b => ¬ b.card = 4) = L3' := by
    ext b; simp only [mem_filter, hL3', L3of]
    constructor
    · rintro ⟨⟨hb, h3⟩, h4⟩; exact ⟨⟨hb, h3⟩, by have := hb4 b hb; omega⟩
    · rintro ⟨⟨hb, h3⟩, h3'⟩; exact ⟨⟨hb, h3⟩, by omega⟩
  rw [hf4, hf3, hL4c] at hsplit
  set F := L3'.image (fun T => T.image e.symm) with hFdef
  have hFc : F.card ≤ 7 := card_image_le.trans (by omega)
  have hmemF : ∀ S ∈ F, ∃ T ∈ L, T.card = 3 ∧ S = T.image e.symm := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
    have hT' := mem_filter.mp hT
    exact ⟨T, (mem_filter.mp hT'.1).1, hT'.2, rfl⟩
  have hF3 : ∀ S ∈ F, S.card = 3 := by
    intro S hS; obtain ⟨T, _, hT3, rfl⟩ := hmemF S hS
    rw [card_image_of_injective _ e.symm.injective, hT3]
  have hFL : ∀ S ∈ F, LinStd S := by
    intro S hS; obtain ⟨T, hTL, hT3, rfl⟩ := hmemF S hS
    exact linStd_of_forall (preimage_3block_props L hlin e hL4_iso hTL hT3).2.1
  have hinter : ∀ T T' : Block13, (T.image e.symm ∩ T'.image e.symm) = (T ∩ T').image e.symm :=
    fun T T' => (image_inter T T' e.symm.injective).symm
  have hFF : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → (S ∩ T).card ≤ 1 := by
    intro S hS T hT hne
    obtain ⟨S0, hS0L, _, rfl⟩ := hmemF S hS
    obtain ⟨T0, hT0L, _, rfl⟩ := hmemF T hT
    have hne0 : S0 ≠ T0 := fun h => hne (by rw [h])
    rw [hinter, card_image_of_injective _ e.symm.injective]
    exact hlin S0 hS0L T0 hT0L hne0
  obtain ⟨col, hcol, hcolL4⟩ := std_col8 F hF3 hFL hFF hFc
  -- the L4 index of a 4-block
  have hk_ex : ∀ A : ↑(L3of L), A.1.card = 4 → ∃ k : Fin 6, A.1 = (stdL4Fn k).image e := by
    intro A hA4
    have hA4' : A.1 ∈ L4of L := mem_filter.mpr ⟨(mem_filter.mp A.2).1, hA4⟩
    rw [hL4_iso] at hA4'
    obtain ⟨B, hB, hBA⟩ := mem_image.mp hA4'
    obtain ⟨k, _, rfl⟩ := mem_image.mp hB
    exact ⟨k, hBA.symm⟩
  let kOf : ↑(L3of L) → Fin 6 := fun A =>
    if h : ∃ k : Fin 6, A.1 = (stdL4Fn k).image e then h.choose else 0
  have hkOf : ∀ A : ↑(L3of L), A.1.card = 4 → A.1 = (stdL4Fn (kOf A)).image e := by
    intro A hA4
    have h := hk_ex A hA4
    simp only [kOf, dif_pos h]; exact h.choose_spec
  have hcard34 : ∀ A : ↑(L3of L), A.1.card = 3 ∨ A.1.card = 4 := by
    intro A
    have h1 := (mem_filter.mp A.2).2
    have h2 := hb4 A.1 (mem_filter.mp A.2).1
    omega
  have hinF : ∀ A : ↑(L3of L), A.1.card = 3 → A.1.image e.symm ∈ F := fun A hA3 =>
    mem_image.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hA3⟩, rfl⟩
  have himg_back : ∀ T : Block13, (T.image e.symm).image e = T := fun T => by
    ext x; simp [mem_image]
  have hdisj_img : ∀ X Y : Block13, Disjoint X Y → Disjoint (X.image e) (Y.image e) :=
    fun X Y h => (disjoint_image e.injective).mpr h
  -- mixed 4-block / 3-block conflict
  have hmix : ∀ A B : ↑(L3of L), A.1.card = 4 → B.1.card = 3 → (A.1 ∩ B.1).Nonempty →
      (⟨(kOf A).1, by omega⟩ : Fin 8) ≠ col (B.1.image e.symm) := by
    intro A B hA4 hB3 hint h
    have hk : (col (B.1.image e.symm)).1 = (kOf A).1 := (congrArg Fin.val h).symm
    have hd := hcolL4 _ (hinF B hB3) (kOf A) hk
    have hd' := hdisj_img _ _ hd
    rw [himg_back, ← hkOf A hA4] at hd'
    exact Finset.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd'.symm) hint
  refine ⟨fun A => if A.1.card = 4 then ⟨(kOf A).1, by omega⟩ else col (A.1.image e.symm), ?_, ?_⟩
  · intro A B hne hint
    rcases hcard34 A with hA | hA <;> rcases hcard34 B with hB | hB
    · simp only [hA, hB, show (3 : ℕ) ≠ 4 by decide, if_false]
      apply hcol _ (hinF A hA) _ (hinF B hB)
      · intro h
        apply hne; apply Subtype.ext
        rw [← himg_back A.1, ← himg_back B.1, h]
      · obtain ⟨x, hx⟩ := hint
        exact ⟨e.symm x, by rw [hinter]; exact mem_image_of_mem _ hx⟩
    · simp only [hA, hB, show (3 : ℕ) ≠ 4 by decide, if_false, if_true]
      intro h
      exact hmix B A hB hA (by rwa [inter_comm]) h.symm
    · simp only [hA, hB, show (3 : ℕ) ≠ 4 by decide, if_false, if_true]
      exact hmix A B hA hB hint
    · simp only [hA, hB, if_true]
      intro h
      have hk : kOf A = kOf B := Fin.ext (by have := congrArg Fin.val h; simpa using this)
      apply hne; apply Subtype.ext
      rw [hkOf A hA, hkOf B hB, hk]
  · intro A hA4
    simp only [hA4, if_true]
    exact (kOf A).2

/-- **Closure of `n_4 = 6`, `W0 = 2`.** -/
theorem close_n4_6_W0_2 (L : Finset Block13)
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
    (hL3_le13 : (L3of L).card ≤ 13)
    (hn4 : (L4of L).card = 6)
    (hW0 : (Finset.univ.filter fun v : Fin 13 => d4of L v = 0).card = 2) : False := by
  obtain ⟨e, hL4_iso, hd4_iso⟩ := w0_2_grid_iso L hsize hlin hcov hb4 hn4 hW0
  obtain ⟨c3, hc3, hc3_L4⟩ := w0_2_exists_col8 L hlin hb4 hL3_le13 e hL4_iso
  exact close_n4_6_W0_2_of_col8 L hsize hlin hcov hb4 hMcore hL3_le13 e hL4_iso hd4_iso c3 hc3 hc3_L4

end E19N46W02

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hlo hhi hLlo hLhi hW12 hb4 hn4 hno3 hW0
  exact (E19N46W02.close_n4_6_W0_2 L hsize hlin hcov hb4 hMcore hhi hn4 hW0).elim
