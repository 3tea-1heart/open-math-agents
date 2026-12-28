import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1

-- Reduction Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H1.R1.H2.R2 of step Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H1.R1.H2
-- Hyperplane-rounding closure of m ≤ 77 (A ≤ 154) adapted from PR #268848 by @lastguru-net.
-- Balanced hub-cut / deg3_close and No-C5-apex lemmas carried from Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H1.R2.
-- 2-apex C5 closure (`two_apex_c5`, `c5_A_card_le_22`, `c5_deg_sum_le_47`) formalized by @apex-formalizer.

/-! Split the open range `150 ≤ A ≤ 199` (`75 ≤ m ≤ 99`) of the maximal triangle-free
leaf graph (`Δ ≤ 11`, no 1-apex `C5`, `W5 ≥ 597`) into:
* `sparse_hyperplane`: closes ALL `A ≤ 154` (`m ≤ 77`) via Gaussian hyperplane rounding on
  the `(10, -5, 1)` vertex embedding (angle ≥ `2π/3`, cut probability ≥ `2/3`).
* `deg3_close`: closes any graph with a degree-3 vertex for `A ≤ 178` (`m ≤ 89`), forcing
  minimum degree `δ ≥ 4` on `H1`.
* `two_apex_c5`: closes ALL 2-apex `C5` graphs (`G - {x, y} → C5`, `Δ ≤ 11`), yielding
  `c5_A_card_le_22` and `c5_deg_sum_le_47` (formalized by `@apex-formalizer`).
* Exports `c5_A_card_le_23`, `c5_deg_sum_le_48`, `c5_five_cut`, `c5_A_card_le_22`, and
  `c5_deg_sum_le_47`.
Open hypotheses:
* `H1`: `156 ≤ A ≤ 178` (`78 ≤ m ≤ 89`) with `∀ v, 4 ≤ G.degree v` and no 2-apex `C5`.
* `H2`: `180 ≤ A ≤ 199` (`90 ≤ m ≤ 99`) with no 2-apex `C5`. -/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Source: https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Optimization/Conic/HyperplaneRounding.lean
-- Adapted for Lean 4.33.1 and for reduction-file lint rules (inlined `let` bindings instead of
-- top-level `def`/`abbrev`/`instance` declarations), from PR #268848 by @lastguru-net.

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R2

open Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1 hiding H1 H2 H3 main

/-- Open, `78 ≤ m ≤ 89` (`156 ≤ A ≤ 178`) with minimum degree at least 4. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) →
    (∀ v, G.degree v ≤ 11) →
    (∀ v, 4 ≤ G.degree v) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    (¬ ∃ x y : Fin 25, x ≠ y ∧ ∃ g : Fin 25 → Fin 5, ∀ u w, u ≠ x → u ≠ y → w ≠ x → w ≠ y → G.Adj u w →
      g u + 1 = g w ∨ g w + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    156 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 178 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

/-- Open, `90 ≤ m ≤ 99` (`180 ≤ A ≤ 199`). -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    (¬ ∃ x y : Fin 25, x ≠ y ∧ ∃ g : Fin 25 → Fin 5, ∀ u w, u ≠ x → u ≠ y → w ≠ x → w ≠ y → G.Adj u w →
      g u + 1 = g w ∨ g w + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    180 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 199 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

/- ## 1. No-C5-apex degree-sum and C5-cut bounds -/

lemma fin5_ne_cases {i j : Fin 5} (hne : i ≠ j) :
    (i + 1 = j ∨ j + 1 = i) ∨ (i + 2 = j ∨ j + 2 = i) := by
  revert i j hne; decide

private lemma fin5_pair_cases {a b : Fin 5} (hne : a ≠ b) :
    (a + 1 = b ∨ b + 1 = a) ∨
      ∃ i : Fin 5, (a = i - 1 ∧ b = i + 1) ∨ (a = i + 1 ∧ b = i - 1) := by
  revert a b hne; decide

private lemma fin5_sub_add_ne (i : Fin 5) : i - 1 ≠ i + 1 := by
  revert i; decide

private lemma fin5_adj_of_A {i j : Fin 5}
    (h1 : i ≠ j) (h2 : i + 1 ≠ j - 1) (h3 : i - 1 ≠ j + 1)
    (h4 : i + 1 ≠ j + 1) (h5 : i - 1 ≠ j - 1) :
    i + 1 = j ∨ j + 1 = i := by
  revert i j h1 h2 h3 h4 h5; decide

private lemma fin5_unique_paint_pair : ∀ j k : Fin 5, (j + 1 = k ∨ k + 1 = j) →
    (∑ i : Fin 5, if decide (j = i ∨ j = i + 1 ∨ j = i + 3) =
      decide (k = i ∨ k = i + 1 ∨ k = i + 3) then 1 else 0 : ℕ) = 1 := by
  decide

private lemma fin5_four_add_one : (4 : Fin 5) + 1 = 0 := by decide

lemma c5_verts_inj (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (v : Fin 5 → Fin 25) (hcyc : ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) :
    Function.Injective v := by
  have tri : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a b c hab hac hbc =>
    ht {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  intro i j hij
  by_contra hne
  rcases fin5_ne_cases hne with (rfl | rfl) | (rfl | rfl)
  · exact G.loopless.irrefl (v i) (hij ▸ hcyc i)
  · exact G.loopless.irrefl (v j) (hij.symm ▸ hcyc j)
  · have h23 := hcyc (i + 2)
    have h34 := hcyc (i + 3)
    have h40 := hcyc (i + 4)
    rw [add_assoc i 2 1] at h23
    rw [add_assoc i 3 1] at h34
    rw [add_assoc i 4 1, fin5_four_add_one, add_zero] at h40
    rw [← hij] at h23
    exact tri (v i) (v (i + 3)) (v (i + 4)) h23 h40.symm h34
  · have h23 := hcyc (j + 2)
    have h34 := hcyc (j + 3)
    have h40 := hcyc (j + 4)
    rw [add_assoc j 2 1] at h23
    rw [add_assoc j 3 1] at h34
    rw [add_assoc j 4 1, fin5_four_add_one, add_zero] at h40
    rw [hij] at h23
    exact tri (v j) (v (j + 3)) (v (j + 4)) h23 h40.symm h34

lemma c5_nbr_le_two (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (v : Fin 5 → Fin 25) (hcyc : ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) (u : Fin 25) :
    (∑ i : Fin 5, if G.Adj u (v i) then 1 else 0 : ℕ) ≤ 2 ∧
    ((∑ i : Fin 5, if G.Adj u (v i) then 1 else 0 : ℕ) = 2 ↔
      ∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1))) := by
  have no_adj : ∀ a : Fin 5, ¬ (G.Adj u (v a) ∧ G.Adj u (v (a + 1))) := fun a ⟨h1, h2⟩ =>
    ht {u, v a, v (a + 1)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, hcyc a⟩)
  have hle : (∑ i : Fin 5, if G.Adj u (v i) then 1 else 0 : ℕ) ≤ 2 := by
    by_contra h
    have hsum : (∑ a : Fin 5, ((if G.Adj u (v a) then 1 else 0 : ℕ) +
        if G.Adj u (v (a + 1)) then 1 else 0)) =
        2 * (∑ i : Fin 5, if G.Adj u (v i) then 1 else 0 : ℕ) := by
      rw [sum_add_distrib, two_mul]
      congr 1
      exact Fintype.sum_equiv (Equiv.addRight (1 : Fin 5)) _ _ (fun _ => rfl)
    have hle1 : (∑ a : Fin 5, ((if G.Adj u (v a) then 1 else 0 : ℕ) +
        if G.Adj u (v (a + 1)) then 1 else 0)) ≤ 5 := by
      have pt : ∀ a : Fin 5, (if G.Adj u (v a) then 1 else 0 : ℕ) +
          (if G.Adj u (v (a + 1)) then 1 else 0) ≤ 1 := by
        intro a
        by_cases ha : G.Adj u (v a) <;> by_cases hb : G.Adj u (v (a + 1))
        · exact (no_adj a ⟨ha, hb⟩).elim
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      exact (sum_le_sum (fun a _ => pt a)).trans (by simp)
    omega
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    by_contra hno
    push Not at hno
    have hle1 : ∀ a b : Fin 5, a ≠ b → G.Adj u (v a) → G.Adj u (v b) → False := by
      intro a b hab ha hb
      rcases fin5_pair_cases hab with (rfl | rfl) | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact no_adj a ⟨ha, hb⟩
      · exact no_adj b ⟨hb, ha⟩
      · exact hno i ha hb
      · exact hno i hb ha
    have hcard : (univ.filter (fun i : Fin 5 => G.Adj u (v i))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      exact hle1 a b hab (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have hsum_eq : (∑ i : Fin 5, if G.Adj u (v i) then 1 else 0 : ℕ) =
        (univ.filter (fun i : Fin 5 => G.Adj u (v i))).card := by
      rw [card_filter]
    omega
  · rintro ⟨i, h1, h2⟩
    have hsub : ({i - 1, i + 1} : Finset (Fin 5)) ⊆ univ := subset_univ _
    have hs := sum_le_sum_of_subset (f := fun j : Fin 5 => if G.Adj u (v j) then 1 else 0) hsub
    rw [sum_pair (fin5_sub_add_ne i), if_pos h1, if_pos h2] at hs
    omega

lemma c5_A_hom (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (v : Fin 5 → Fin 25) :
    ∃ g : Fin 25 → Fin 5,
      ∀ u, (∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1))) →
        G.Adj u (v (g u - 1)) ∧ G.Adj u (v (g u + 1)) ∧
        (∀ w, (∃ j : Fin 5, G.Adj w (v (j - 1)) ∧ G.Adj w (v (j + 1))) →
          G.Adj u w → g u + 1 = g w ∨ g w + 1 = g u) := by
  have tri : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a b c hab hac hbc =>
    ht {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  have key : ∀ u : Fin 25, ∃ i : Fin 5,
      ∀ j : Fin 5, G.Adj u (v (j - 1)) → G.Adj u (v (j + 1)) →
      G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1)) := by
    intro u
    by_cases h : ∃ j : Fin 5, G.Adj u (v (j - 1)) ∧ G.Adj u (v (j + 1))
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, fun _ _ _ => hj⟩
    · exact ⟨0, fun j h1 h2 => (h ⟨j, h1, h2⟩).elim⟩
  choose g hg using key
  refine ⟨g, fun u ⟨i, hi1, hi2⟩ => ?_⟩
  obtain ⟨hu1, hu2⟩ := hg u i hi1 hi2
  refine ⟨hu1, hu2, fun w ⟨j, hj1, hj2⟩ huw => ?_⟩
  obtain ⟨hw1, hw2⟩ := hg w j hj1 hj2
  have h1 : g u ≠ g w := fun heq => tri u w (v (g w + 1)) huw (heq ▸ hu2) hw2
  have h2 : g u + 1 ≠ g w - 1 := fun heq => tri u w (v (g w - 1)) huw (heq ▸ hu2) hw1
  have h3 : g u - 1 ≠ g w + 1 := fun heq => tri u w (v (g w + 1)) huw (heq ▸ hu1) hw2
  have h4 : g u + 1 ≠ g w + 1 := fun heq => tri u w (v (g w + 1)) huw (heq ▸ hu2) hw2
  have h5 : g u - 1 ≠ g w - 1 := fun heq => tri u w (v (g w - 1)) huw (heq ▸ hu1) hw1
  exact fin5_adj_of_A h1 h2 h3 h4 h5

theorem c5_A_card_le_23 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hnoc5 : ∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u w, u ≠ x → w ≠ x → G.Adj u w →
      g u + 1 = g w ∨ g w + 1 = g u)
    (v : Fin 5 → Fin 25) :
    (univ.filter (fun u => ∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1)))).card ≤ 23 := by
  set A := univ.filter (fun u => ∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1)))
  by_contra hbig
  have hcompl : (univ \ A).card ≤ 1 := by
    have := card_sdiff_add_card_inter univ A
    simp only [univ_inter, card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨x, hx⟩ : ∃ x : Fin 25, ∀ u, u ≠ x → u ∈ A := by
    by_cases h0 : (univ \ A).card = 0
    · rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
      exact ⟨0, fun u _ => h0 (mem_univ u)⟩
    · have h1 : (univ \ A).card = 1 := by omega
      obtain ⟨x, hx⟩ := card_eq_one.mp h1
      refine ⟨x, fun u hu => ?_⟩
      by_contra huA
      have : u ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ u, huA⟩
      rw [hx, mem_singleton] at this
      exact hu this
  obtain ⟨g, hg⟩ := c5_A_hom G ht v
  apply hnoc5 x
  refine ⟨g, fun u w hu hw he => ?_⟩
  have huA : ∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1)) := (mem_filter.mp (hx u hu)).2
  have hwA : ∃ i : Fin 5, G.Adj w (v (i - 1)) ∧ G.Adj w (v (i + 1)) := (mem_filter.mp (hx w hw)).2
  exact (hg u huA).2.2 w hwA he

theorem c5_deg_sum_le_48 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hnoc5 : ∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u w, u ≠ x → w ≠ x → G.Adj u w →
      g u + 1 = g w ∨ g w + 1 = g u)
    (v : Fin 5 → Fin 25) (hcyc : ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) :
    (∑ i : Fin 5, (∑ w, if G.Adj (v i) w then 1 else 0 : ℕ)) ≤ 48 := by
  set A := univ.filter (fun u => ∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1)))
  have hA := c5_A_card_le_23 G ht hnoc5 v
  have swap : (∑ i : Fin 5, (∑ u, if G.Adj (v i) u then 1 else 0 : ℕ)) =
      ∑ u : Fin 25, ∑ i : Fin 5, if G.Adj u (v i) then 1 else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro i _
    simp [G.adj_comm]
  have pt : ∀ u : Fin 25, (∑ i : Fin 5, if G.Adj u (v i) then 1 else 0 : ℕ) ≤
      1 + if u ∈ A then 1 else 0 := by
    intro u
    obtain ⟨hle, heq⟩ := c5_nbr_le_two G ht v hcyc u
    by_cases hu : u ∈ A
    · rw [if_pos hu]; omega
    · rw [if_neg hu]
      have hne : (∑ i : Fin 5, if G.Adj u (v i) then 1 else 0 : ℕ) ≠ 2 := by
        intro h2
        exact hu (mem_filter.mpr ⟨mem_univ u, heq.mp h2⟩)
      omega
  have hsum : (∑ u : Fin 25, ∑ i : Fin 5, if G.Adj u (v i) then 1 else 0 : ℕ) ≤
      25 + ∑ u : Fin 25, if u ∈ A then 1 else 0 := by
    simpa [sum_add_distrib] using sum_le_sum (fun u (_ : u ∈ (univ : Finset (Fin 25))) => pt u)
  have hcard : (∑ u : Fin 25, if u ∈ A then 1 else 0 : ℕ) = A.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_one]
  rw [swap]
  have hA' : A.card ≤ 23 := hA
  omega

/-- Averaging the 5 `C5`-cuts on `A` via `part_bound_gen` gives
`10 * MONO(f) + 3 * E(A) ≤ 5 * A_edges`. -/
theorem c5_five_cut (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (v : Fin 5 → Fin 25) (hcyc : ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) :
    ∃ f : Fin 25 → Bool,
      10 * (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) +
        3 * (∑ u, ∑ w, if G.Adj u w ∧
          (∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1))) ∧
          (∃ j : Fin 5, G.Adj w (v (j - 1)) ∧ G.Adj w (v (j + 1))) then 1 else 0 : ℕ) ≤
      5 * (∑ u, ∑ w, if G.Adj u w then 1 else 0 : ℕ) := by
  let inA (u : Fin 25) : Prop := ∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1))
  have hv0 : inA (v 0) := ⟨0, by simpa using (hcyc (0 - 1)).symm, hcyc 0⟩
  let p (u : Fin 25) : Fin 25 := if inA u then v 0 else u
  have hp_eq : ∀ u w, p u = p w ↔ (inA u ∧ inA w) ∨ (¬ inA u ∧ ¬ inA w ∧ u = w) := by
    intro u w
    by_cases hu : inA u <;> by_cases hw : inA w <;> simp [p, hu, hw]
    · exact fun h => absurd (h ▸ hv0) hw
    · exact fun h => absurd (h.symm ▸ hv0) hu
  obtain ⟨g, hg⟩ := c5_A_hom G ht v
  let paint (i j : Fin 5) : Bool := decide (j = i ∨ j = i + 1 ∨ j = i + 3)
  have hcut : ∀ i : Fin 5, ∃ f : Fin 25 → Bool,
      2 * (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) ≤
      (∑ u, ∑ w, if G.Adj u w ∧ p u ≠ p w then 1 else 0 : ℕ) +
        2 * (∑ u, ∑ w, if G.Adj u w ∧ p u = p w ∧ paint i (g u) = paint i (g w) then 1 else 0 : ℕ) :=
    fun i => part_bound_gen G p (fun u => paint i (g u))
  choose fs hfs using hcut
  have hsum_le : (∑ i : Fin 5, 2 * (∑ u, ∑ w, if G.Adj u w ∧ fs i u = fs i w then 1 else 0 : ℕ)) ≤
      (∑ i : Fin 5, (∑ u, ∑ w, if G.Adj u w ∧ p u ≠ p w then 1 else 0 : ℕ)) +
      2 * (∑ i : Fin 5, (∑ u, ∑ w, if G.Adj u w ∧ p u = p w ∧ paint i (g u) = paint i (g w)
        then 1 else 0 : ℕ)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => hfs i)
  have inner_sum : (∑ i : Fin 5, (∑ u, ∑ w, if G.Adj u w ∧ p u = p w ∧ paint i (g u) = paint i (g w)
      then 1 else 0 : ℕ)) =
      ∑ u, ∑ w, if G.Adj u w ∧ inA u ∧ inA w then 1 else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro u _
    rw [sum_comm]; apply sum_congr rfl; intro w _
    by_cases he : G.Adj u w
    · have hne : u ≠ w := G.ne_of_adj he
      by_cases hu : inA u <;> by_cases hw : inA w
      · have hpeq : p u = p w := (hp_eq u w).mpr (Or.inl ⟨hu, hw⟩)
        have hadj : g u + 1 = g w ∨ g w + 1 = g u := (hg u hu).2.2 w hw he
        simp only [he, hu, hw, hpeq, true_and, if_true]
        exact fin5_unique_paint_pair (g u) (g w) hadj
      · have hpne : p u ≠ p w := by intro h; rw [hp_eq] at h; simp [hu, hw] at h
        simp [he, hu, hw, hpne]
      · have hpne : p u ≠ p w := by intro h; rw [hp_eq] at h; simp [hu, hw] at h
        simp [he, hu, hw, hpne]
      · have hpne : p u ≠ p w := by intro h; rw [hp_eq] at h; simp [hu, hw, hne] at h
        simp [he, hu, hw, hpne]
    · simp [he]
  have splitA : (∑ u, ∑ w, if G.Adj u w ∧ p u ≠ p w then 1 else 0 : ℕ) +
      (∑ u, ∑ w, if G.Adj u w ∧ inA u ∧ inA w then 1 else 0 : ℕ) =
      ∑ u, ∑ w, if G.Adj u w then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro w _
    by_cases he : G.Adj u w
    · have hne : u ≠ w := G.ne_of_adj he
      by_cases hpuw : p u = p w
      · have hA : inA u ∧ inA w := by
          rcases (hp_eq u w).mp hpuw with h | ⟨_, _, h⟩
          · exact h
          · exact (hne h).elim
        simp [he, hpuw, hA.1, hA.2]
      · have hnA : ¬ (inA u ∧ inA w) := fun h => hpuw ((hp_eq u w).mpr (Or.inl h))
        simp [he, hpuw, hnA]
    · simp [he]
  rw [inner_sum] at hsum_le
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
  obtain ⟨i, -, hi⟩ := exists_min_image (univ : Finset (Fin 5))
    (fun i => (∑ u, ∑ w, if G.Adj u w ∧ fs i u = fs i w then 1 else 0 : ℕ)) ⟨0, mem_univ _⟩
  refine ⟨fs i, ?_⟩
  have hmin : 5 * (2 * (∑ u, ∑ w, if G.Adj u w ∧ fs i u = fs i w then 1 else 0 : ℕ)) ≤
      ∑ j : Fin 5, 2 * (∑ u, ∑ w, if G.Adj u w ∧ fs j u = fs j w then 1 else 0 : ℕ) := by
    have : (∑ j : Fin 5, 2 * (∑ u, ∑ w, if G.Adj u w ∧ fs i u = fs i w then 1 else 0 : ℕ)) =
        5 * (2 * (∑ u, ∑ w, if G.Adj u w ∧ fs i u = fs i w then 1 else 0 : ℕ)) := by simp
    rw [← this]
    exact sum_le_sum (fun j _ => Nat.mul_le_mul_left 2 (hi j (mem_univ j)))
  change 10 * (∑ u, ∑ w, if G.Adj u w ∧ fs i u = fs i w then 1 else 0 : ℕ) +
      3 * (∑ u, ∑ w, if G.Adj u w ∧ inA u ∧ inA w then 1 else 0 : ℕ) ≤
      5 * (∑ u, ∑ w, if G.Adj u w then 1 else 0 : ℕ)
  omega

/- ## 2. Balanced Hub-Cut bounds and deg3_close -/

private lemma hub_map_of_maxTF (G : SimpleGraph (Fin 25))
    (hm : ∀ u w, u ≠ w → ¬ G.Adj u w → ∃ x, G.Adj u x ∧ G.Adj x w)
    (v : Fin 25) :
    ∃ p : Fin 25 → Fin 25, ∀ u, ¬ G.Adj v u → u ≠ v → G.Adj v (p u) ∧ G.Adj u (p u) := by
  have key : ∀ u, ∃ x, True ∧ (¬ G.Adj v u → u ≠ v → G.Adj v x ∧ G.Adj u x) := by
    intro u
    by_cases h1 : G.Adj v u
    · exact ⟨0, trivial, fun h _ => (h h1).elim⟩
    · by_cases h2 : u = v
      · exact ⟨0, trivial, fun _ h => (h h2).elim⟩
      · obtain ⟨x, hx1, hx2⟩ := hm u v h2 (fun h => h1 h.symm)
        exact ⟨x, trivial, fun _ _ => ⟨hx2.symm, hx1⟩⟩
  choose p hp using key
  exact ⟨p, fun u => (hp u).2⟩

private lemma hub_s_ge_24 (G : SimpleGraph (Fin 25)) (v : Fin 25) (p : Fin 25 → Fin 25)
    (hp : ∀ u, ¬ G.Adj v u → u ≠ v → G.Adj v (p u) ∧ G.Adj u (p u)) :
    24 ≤ ∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0 := by
  set k := (∑ y, if G.Adj v y then 1 else 0 : ℕ)
  set s := ∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0
  have hs_eq : s = ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u then 1 else 0 := by
    dsimp [s]; apply sum_congr rfl; intro u _
    by_cases hu : G.Adj v u
    · rw [if_pos hu]; apply sum_congr rfl; intro w _; simp [hu, G.adj_comm]
    · rw [if_neg hu]; symm; apply sum_eq_zero; intro w _; simp [hu]
  have hsub : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧
        (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u)) then 1 else 0 : ℕ) ≤ s := by
    rw [hs_eq]
    refine sum_le_sum (fun u _ => sum_le_sum (fun w _ => ?_))
    by_cases h1 : G.Adj u w ∧ G.Adj v u
    · by_cases h2 : w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u)
      · simp [h1, h2]
      · simp [h1, h2]
    · have h1' : ¬ (G.Adj u w ∧ G.Adj v u ∧ (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u))) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, h1']
  have hrow : ∀ w : Fin 25, (∑ u, if G.Adj u w ∧ G.Adj v u ∧
      (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u)) then 1 else 0 : ℕ) =
      if w = v then k else if G.Adj v w then 0 else 1 := by
    intro w
    by_cases hwv : w = v
    · have hrow_v : (∑ u, if G.Adj u w ∧ G.Adj v u ∧
          (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u)) then 1 else 0 : ℕ) =
          ∑ u, if G.Adj v u then 1 else 0 := by
        apply sum_congr rfl; intro u _
        by_cases h : G.Adj v u <;> simp [hwv, h, G.adj_comm]
      rw [hrow_v, if_pos hwv]
    · by_cases hvw : G.Adj v w
      · have h0 : (∑ u, if G.Adj u w ∧ G.Adj v u ∧
            (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u)) then 1 else 0 : ℕ) = 0 := by
          apply sum_eq_zero; intro u _; simp [hwv, hvw]
        rw [h0, if_neg hwv, if_pos hvw]
      · have hpw := hp w hvw hwv
        have h1 : (∑ u, if G.Adj u w ∧ G.Adj v u ∧
            (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u)) then 1 else 0 : ℕ) = 1 := by
          rw [sum_eq_single (p w)]
          · simp [hwv, hvw, hpw.1, hpw.2.symm]
          · intro u _ hu; simp [hwv, hvw, hu.symm]
          · simp
        rw [h1, if_neg hwv, if_neg hvw]
  rw [sum_comm] at hsub
  simp_rw [hrow] at hsub
  have htot25 : (∑ w : Fin 25, (if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ)) +
      (∑ w : Fin 25, if G.Adj v w then 1 else 0 : ℕ) = 25 := by
    have pt : ∀ w : Fin 25, ((if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ) +
        if G.Adj v w then 1 else 0) = 1 := by
      intro w; by_cases hwv : w = v
      · have hnv : ¬ G.Adj v w := hwv ▸ G.loopless.irrefl v
        simp [hwv, hnv]
      · by_cases hvw : G.Adj v w <;> simp [hwv, hvw]
    calc (∑ w : Fin 25, (if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ)) +
          (∑ w : Fin 25, if G.Adj v w then 1 else 0 : ℕ)
        = ∑ w : Fin 25, ((if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ) +
            if G.Adj v w then 1 else 0) := (sum_add_distrib).symm
      _ = ∑ _w : Fin 25, 1 := sum_congr rfl (fun w _ => pt w)
      _ = 25 := by simp
  have h1 : (∑ w : Fin 25, if w = v then k else if G.Adj v w then 0 else 1 : ℕ) =
      k + (∑ w : Fin 25, if w = v then 0 else if G.Adj v w then 0 else 1 : ℕ) := by
    have pt : ∀ w : Fin 25, (if w = v then k else if G.Adj v w then 0 else 1 : ℕ) =
        (if w = v then k else 0) + (if w = v then 0 else if G.Adj v w then 0 else 1) := by
      intro w; by_cases hwv : w = v <;> simp [hwv]
    simp_rw [pt, sum_add_distrib]; simp
  have h2 : (∑ w : Fin 25, if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ) =
      1 + (∑ w : Fin 25, if w = v then 0 else if G.Adj v w then 0 else 1 : ℕ) := by
    have pt : ∀ w : Fin 25, (if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ) =
        (if w = v then 1 else 0) + (if w = v then 0 else if G.Adj v w then 0 else 1) := by
      intro w; by_cases hwv : w = v <;> simp [hwv]
    simp_rw [pt, sum_add_distrib]; simp
  change _ ≤ s at hsub
  omega

private lemma hub_2s_le_A (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (v : Fin 25) :
    2 * (∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0) ≤
      ∑ u, ∑ w, if G.Adj u w then 1 else 0 := by
  have tri : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a b c hab hac hbc =>
    ht {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  set s := ∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0
  have hs1 : s = ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u then 1 else 0 := by
    dsimp [s]; apply sum_congr rfl; intro u _
    by_cases hu : G.Adj v u
    · rw [if_pos hu]; apply sum_congr rfl; intro w _; simp [hu, G.adj_comm]
    · rw [if_neg hu]; symm; apply sum_eq_zero; intro w _; simp [hu]
  have hs2 : s = ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w then 1 else 0 := by
    rw [hs1, sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro w _
    simp [G.adj_comm]
  have hsum : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u then 1 else 0 : ℕ) +
      (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w then 1 else 0 : ℕ) ≤
      ∑ u, ∑ w, if G.Adj u w then 1 else 0 := by
    rw [← sum_add_distrib]; apply sum_le_sum; intro u _
    rw [← sum_add_distrib]; apply sum_le_sum; intro w _
    by_cases e : G.Adj u w
    · by_cases h1 : G.Adj v u <;> by_cases h2 : G.Adj v w
      · exact (tri v u w h1 h2 e).elim
      · simp [e, h1, h2]
      · simp [e, h1, h2]
      · simp [e, h1, h2]
    · simp [e]
  omega

private lemma card_powersetCard_mem_nmem (D : Finset (Fin 25)) (a b : Fin 25)
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) (r : ℕ) (hr : 1 ≤ r) :
    ((D.powersetCard r).filter (fun S => a ∈ S ∧ b ∉ S)).card =
      (D.card - 2).choose (r - 1) := by
  let D' := (D.erase a).erase b
  have hcard : D'.card = D.card - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]
    omega
  rw [← hcard, ← Finset.card_powersetCard (r - 1) D']
  symm
  apply Finset.card_bij (fun T _ => insert a T)
  · intro T hT
    rw [mem_powersetCard] at hT
    rw [mem_filter, mem_powersetCard]
    have haT : a ∉ T := fun h => (notMem_erase a D) ((erase_subset b (D.erase a)) (hT.1 h))
    have hbT : b ∉ T := fun h => (notMem_erase b (D.erase a)) (hT.1 h)
    refine ⟨⟨insert_subset_iff.mpr ⟨ha, hT.1.trans ((erase_subset _ _).trans (erase_subset _ _))⟩,
      ?_⟩, mem_insert_self a T, fun h => ?_⟩
    · rw [card_insert_of_notMem haT, hT.2]; omega
    · rcases mem_insert.mp h with hba | hba
      · exact hab hba.symm
      · exact hbT hba
  · intro T1 hT1 T2 hT2 heq
    rw [mem_powersetCard] at hT1 hT2
    have h1 : a ∉ T1 := fun h => (notMem_erase a D) ((erase_subset b (D.erase a)) (hT1.1 h))
    have h2 : a ∉ T2 := fun h => (notMem_erase a D) ((erase_subset b (D.erase a)) (hT2.1 h))
    have := congrArg (fun S => S.erase a) heq
    simpa [erase_insert h1, erase_insert h2] using this
  · intro S hS
    rw [mem_filter, mem_powersetCard] at hS
    refine ⟨S.erase a, mem_powersetCard.mpr ⟨?_, ?_⟩, insert_erase hS.2.1⟩
    · intro x hx
      rw [mem_erase] at hx
      exact mem_erase.mpr ⟨fun h => hS.2.2 (h ▸ hx.2), mem_erase.mpr ⟨hx.1, hS.1.1 hx.2⟩⟩
    · rw [card_erase_of_mem hS.2.1, hS.1.2]

private lemma choose_even_id (r : ℕ) (hr : 1 ≤ r) :
    2 * (2 * r - 1) * (2 * (2 * r - 2).choose (r - 1)) = (2 * r) * (2 * r).choose r := by
  have h1 := Nat.add_one_mul_choose_eq (2 * r - 1) (r - 1)
  have h2 := Nat.add_one_mul_choose_eq (2 * r - 2) (r - 1)
  have e1 : 2 * r - 1 + 1 = 2 * r := by omega
  have e2 : r - 1 + 1 = r := by omega
  have e3 : 2 * r - 2 + 1 = 2 * r - 1 := by omega
  rw [e1, e2] at h1
  rw [e3, e2] at h2
  have hsym : (2 * r - 1).choose r = (2 * r - 1).choose (r - 1) := by
    have := (Nat.choose_symm (show r ≤ 2 * r - 1 by omega)).symm
    rw [show 2 * r - 1 - r = r - 1 by omega] at this
    exact this
  rw [hsym] at h2
  nlinarith

private lemma choose_odd_id (r : ℕ) (hr : 1 ≤ r) :
    2 * (2 * r + 1) * (2 * (2 * r - 1).choose (r - 1)) = (2 * r + 2) * (2 * r + 1).choose r := by
  have h1 := Nat.add_one_mul_choose_eq (2 * r - 1) (r - 1)
  have h2 := Nat.add_one_mul_choose_eq (2 * r) r
  have e1 : 2 * r - 1 + 1 = 2 * r := by omega
  have e2 : r - 1 + 1 = r := by omega
  rw [e1, e2] at h1
  have hsym : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
    have := Nat.choose_symm (show r ≤ 2 * r + 1 by omega)
    rw [show 2 * r + 1 - r = r + 1 by omega] at this
    exact this
  rw [hsym] at h2
  have hmul : r * (2 * r + 1) * (2 * r).choose r = (r + 1) * r * (2 * r + 1).choose r := by
    nlinarith [h2]
  have hmul2 : (2 * r) * (2 * r + 1) * (2 * r - 1).choose (r - 1) =
      r * (r + 1) * (2 * r + 1).choose r := by
    nlinarith [h1, hmul]
  have hmul3 : r * (2 * (2 * r + 1) * (2 * r - 1).choose (r - 1)) =
      r * ((r + 1) * (2 * r + 1).choose r) := by
    nlinarith [hmul2]
  have hdiv := Nat.eq_of_mul_eq_mul_left hr hmul3
  nlinarith [hdiv]

private lemma hub_hne_pair (D : Finset (Fin 25)) (r : ℕ) (hr : 1 ≤ r)
    (a b : Fin 25) (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) :
    (∑ S ∈ D.powersetCard r, if (a ∈ S ↔ b ∉ S) then 1 else 0 : ℕ) =
      2 * (D.card - 2).choose (r - 1) ∧
    (∑ S ∈ D.powersetCard r, if (a ∈ S ↔ b ∈ S) then 1 else 0 : ℕ) =
      D.card.choose r - 2 * (D.card - 2).choose (r - 1) := by
  have c1 := card_powersetCard_mem_nmem D a b ha hb hab r hr
  have c2 := card_powersetCard_mem_nmem D b a hb ha hab.symm r hr
  have eq_comm_f : (D.powersetCard r).filter (fun S => a ∉ S ∧ b ∈ S) =
      (D.powersetCard r).filter (fun S => b ∈ S ∧ a ∉ S) := by
    ext S; simp [and_comm]
  have hdisj : Disjoint ((D.powersetCard r).filter (fun S => a ∈ S ∧ b ∉ S))
      ((D.powersetCard r).filter (fun S => a ∉ S ∧ b ∈ S)) := by
    rw [disjoint_left]; intro S h1 h2
    exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
  have eqf1 : (D.powersetCard r).filter (fun S => a ∈ S ↔ b ∉ S) =
      ((D.powersetCard r).filter (fun S => a ∈ S ∧ b ∉ S)) ∪
      ((D.powersetCard r).filter (fun S => a ∉ S ∧ b ∈ S)) := by
    ext S; simp only [mem_filter, mem_union]; tauto
  have hpdiff : (∑ S ∈ D.powersetCard r, if (a ∈ S ↔ b ∉ S) then 1 else 0 : ℕ) =
      2 * (D.card - 2).choose (r - 1) := by
    rw [← card_filter, eqf1, card_union_of_disjoint hdisj, eq_comm_f, c1, c2]
    omega
  have htot : (∑ S ∈ D.powersetCard r, if (a ∈ S ↔ b ∉ S) then 1 else 0 : ℕ) +
      (∑ S ∈ D.powersetCard r, if (a ∈ S ↔ b ∈ S) then 1 else 0 : ℕ) = D.card.choose r := by
    rw [← sum_add_distrib]
    have : ∀ S : Finset (Fin 25), (if (a ∈ S ↔ b ∉ S) then 1 else 0 : ℕ) +
        (if (a ∈ S ↔ b ∈ S) then 1 else 0 : ℕ) = 1 := by
      intro S; by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;> simp [haS, hbS]
    simp_rw [this, sum_const, card_powersetCard, smul_eq_mul, mul_one]
  exact ⟨hpdiff, by omega⟩

private lemma hub_P1_cnt (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (v : Fin 25) (p : Fin 25 → Fin 25)
    (hp : ∀ u, ¬ G.Adj v u → u ≠ v → G.Adj v (p u) ∧ G.Adj u (p u)) :
    (∑ u, ∑ w, if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ w ≠ v ∧ p w ≠ u) ∨
        (G.Adj v w ∧ ¬ G.Adj v u ∧ u ≠ v ∧ p u ≠ w)) then 1 else 0 : ℕ) + 48 =
      2 * (∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0 : ℕ) := by
  have tri : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a b c hab hac hbc =>
    ht {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  set k := (∑ y, if G.Adj v y then 1 else 0 : ℕ)
  set s := (∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0 : ℕ)
  have hdir1 : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ ¬ G.Adj v w ∧ w ≠ v ∧ p w ≠ u
      then 1 else 0 : ℕ) + 24 = s := by
    have hs_eq : s = ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u then 1 else 0 := by
      dsimp [s]; apply sum_congr rfl; intro u _
      by_cases hu : G.Adj v u
      · rw [if_pos hu]; apply sum_congr rfl; intro w _; simp [hu, G.adj_comm]
      · rw [if_neg hu]; symm; apply sum_eq_zero; intro w _; simp [hu]
    have h24 : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u))
        then 1 else 0 : ℕ) = 24 := by
      rw [sum_comm]
      have hrow : ∀ w : Fin 25, (∑ u, if G.Adj u w ∧ G.Adj v u ∧
          (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u)) then 1 else 0 : ℕ) =
          if w = v then k else if G.Adj v w then 0 else 1 := by
        intro w
        by_cases hwv : w = v
        · have hrow_v : (∑ u, if G.Adj u w ∧ G.Adj v u ∧
              (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u)) then 1 else 0 : ℕ) =
              ∑ u, if G.Adj v u then 1 else 0 := by
            apply sum_congr rfl; intro u _
            by_cases h : G.Adj v u <;> simp [hwv, h, G.adj_comm]
          rw [hrow_v, if_pos hwv]
        · by_cases hvw : G.Adj v w
          · have h0 : (∑ u, if G.Adj u w ∧ G.Adj v u ∧
                (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u)) then 1 else 0 : ℕ) = 0 := by
              apply sum_eq_zero; intro u _; simp [hwv, hvw]
            rw [h0, if_neg hwv, if_pos hvw]
          · have hpw := hp w hvw hwv
            have h1 : (∑ u, if G.Adj u w ∧ G.Adj v u ∧
                (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u)) then 1 else 0 : ℕ) = 1 := by
              rw [sum_eq_single (p w)]
              · simp [hwv, hvw, hpw.1, hpw.2.symm]
              · intro u _ hu; simp [hwv, hvw, hu.symm]
              · simp
            rw [h1, if_neg hwv, if_neg hvw]
      rw [sum_congr rfl (fun w _ => hrow w)]
      have htot25 : (∑ w : Fin 25, (if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ)) +
          (∑ w : Fin 25, if G.Adj v w then 1 else 0 : ℕ) = 25 := by
        have pt : ∀ w : Fin 25, ((if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ) +
            if G.Adj v w then 1 else 0) = 1 := by
          intro w; by_cases hwv : w = v
          · have hnv : ¬ G.Adj v w := hwv ▸ G.loopless.irrefl v
            simp [hwv, hnv]
          · by_cases hvw : G.Adj v w <;> simp [hwv, hvw]
        calc (∑ w : Fin 25, (if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ)) +
              (∑ w : Fin 25, if G.Adj v w then 1 else 0 : ℕ)
            = ∑ w : Fin 25, ((if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ) +
                if G.Adj v w then 1 else 0) := (sum_add_distrib).symm
          _ = ∑ _w : Fin 25, 1 := sum_congr rfl (fun w _ => pt w)
          _ = 25 := by simp
      have h1 : (∑ w : Fin 25, if w = v then k else if G.Adj v w then 0 else 1 : ℕ) =
          k + (∑ w : Fin 25, if w = v then 0 else if G.Adj v w then 0 else 1 : ℕ) := by
        have pt : ∀ w : Fin 25, (if w = v then k else if G.Adj v w then 0 else 1 : ℕ) =
            (if w = v then k else 0) + (if w = v then 0 else if G.Adj v w then 0 else 1) := by
          intro w; by_cases hwv : w = v <;> simp [hwv]
        rw [sum_congr rfl (fun w _ => pt w), sum_add_distrib]; simp
      have h2 : (∑ w : Fin 25, if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ) =
          1 + (∑ w : Fin 25, if w = v then 0 else if G.Adj v w then 0 else 1 : ℕ) := by
        have pt : ∀ w : Fin 25, (if w = v then 1 else if G.Adj v w then 0 else 1 : ℕ) =
            (if w = v then 1 else 0) + (if w = v then 0 else if G.Adj v w then 0 else 1) := by
          intro w; by_cases hwv : w = v <;> simp [hwv]
        rw [sum_congr rfl (fun w _ => pt w), sum_add_distrib]; simp
      change _ + k = 25 at htot25
      omega
    have hs_split : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ ¬ G.Adj v w ∧ w ≠ v ∧ p w ≠ u
          then 1 else 0 : ℕ) +
        (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ (w = v ∨ (¬ G.Adj v w ∧ w ≠ v ∧ p w = u))
          then 1 else 0 : ℕ) = s := by
      rw [hs_eq, ← sum_add_distrib]; apply sum_congr rfl; intro u _
      rw [← sum_add_distrib]; apply sum_congr rfl; intro w _
      by_cases e : G.Adj u w
      · by_cases hvu : G.Adj v u
        · by_cases hvw : G.Adj v w
          · exact (tri v u w hvu hvw e).elim
          · by_cases hwv : w = v
            · simp [e, hvu, hvw, hwv]
            · by_cases hpu : p w = u <;> simp [e, hvu, hvw, hwv, hpu]
        · simp [e, hvu]
      · simp [e]
    omega
  have hdir2 : (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj v u ∧ u ≠ v ∧ p u ≠ w
      then 1 else 0 : ℕ) =
      ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ ¬ G.Adj v w ∧ w ≠ v ∧ p w ≠ u
        then 1 else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro w _
    simp [G.adj_comm, and_comm, and_left_comm, and_assoc]
  have hP1_split : (∑ u, ∑ w, if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ w ≠ v ∧ p w ≠ u) ∨
        (G.Adj v w ∧ ¬ G.Adj v u ∧ u ≠ v ∧ p u ≠ w)) then 1 else 0 : ℕ) =
      (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u ∧ ¬ G.Adj v w ∧ w ≠ v ∧ p w ≠ u then 1 else 0 : ℕ) +
      (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w ∧ ¬ G.Adj v u ∧ u ≠ v ∧ p u ≠ w then 1 else 0 : ℕ) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro w _
    by_cases e : G.Adj u w
    · by_cases h1 : G.Adj v u <;> by_cases h2 : G.Adj v w
      · exact (tri v u w h1 h2 e).elim
      · by_cases hwv : w = v <;> by_cases hpu : p w = u <;> simp [e, h1, h2, hwv, hpu]
      · by_cases huv : u = v <;> by_cases hpw : p u = w <;> simp [e, h1, h2, huv, hpw]
      · simp [e, h1, h2]
    · simp [e]
  omega

private lemma hub_P2_cnt (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) (v : Fin 25) :
    (∑ u, ∑ w, if G.Adj u w ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℕ) +
      2 * (∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0 : ℕ) =
      ∑ u, ∑ w, if G.Adj u w then 1 else 0 := by
  have tri : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a b c hab hac hbc =>
    ht {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  set s := ∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0
  have hs_eq1 : s = ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u then 1 else 0 := by
    dsimp [s]; apply sum_congr rfl; intro u _
    by_cases hu : G.Adj v u
    · rw [if_pos hu]; apply sum_congr rfl; intro w _; simp [hu, G.adj_comm]
    · rw [if_neg hu]; symm; apply sum_eq_zero; intro w _; simp [hu]
  have hs_eq2 : s = ∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w then 1 else 0 := by
    rw [hs_eq1, sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro w _
    simp [G.adj_comm]
  have hsplitA : (∑ u, ∑ w, if G.Adj u w ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℕ) +
      (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v u then 1 else 0 : ℕ) +
      (∑ u, ∑ w, if G.Adj u w ∧ G.Adj v w then 1 else 0 : ℕ) =
      ∑ u, ∑ w, if G.Adj u w then 1 else 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro w _
    by_cases e : G.Adj u w
    · by_cases h1 : G.Adj v u <;> by_cases h2 : G.Adj v w
      · exact (tri v u w h1 h2 e).elim
      · simp [e, h1, h2]
      · simp [e, h1, h2]
      · simp [e, h1, h2]
    · simp [e]
  omega

private lemma hub_sum_v (G : SimpleGraph (Fin 25)) (v : Fin 25) (p : Fin 25 → Fin 25)
    (r : ℕ) (S : Finset (Fin 25)) (hS : S ∈ (univ.filter (G.Adj v)).powersetCard r) :
    let f : Fin 25 → Bool := fun u =>
      if G.Adj v u then decide (u ∈ S) else if u = v then true else decide (p u ∉ S)
    (∑ u, ∑ w, if G.Adj u w ∧ (u = v ∨ w = v) ∧ f u = f w then 1 else 0 : ℕ) = 2 * r := by
  intro f
  rw [mem_powersetCard] at hS
  have h1 : (∑ u, ∑ w, if G.Adj u w ∧ u = v ∧ f u = f w then 1 else 0 : ℕ) = r := by
    rw [sum_eq_single v]
    · have hcongr : (∑ w, if G.Adj v w ∧ v = v ∧ f v = f w then 1 else 0 : ℕ) =
          ∑ w, if w ∈ S then 1 else 0 := by
        apply sum_congr rfl; intro w _
        by_cases hwS : w ∈ S
        · have hvw : G.Adj v w := (mem_filter.mp (hS.1 hwS)).2
          have hnv : ¬ G.Adj v v := G.loopless.irrefl v
          simp [f, hvw, hnv, hwS]
        · by_cases hvw : G.Adj v w
          · have hnv : ¬ G.Adj v v := G.loopless.irrefl v
            simp [f, hvw, hnv, hwS]
          · simp [hvw, hwS]
      rw [hcongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, mul_one, hS.2]
    · intro u _ hu; apply sum_eq_zero; intro w _; simp [hu]
    · simp
  have h2 : (∑ u, ∑ w, if G.Adj u w ∧ w = v ∧ f u = f w then 1 else 0 : ℕ) = r := by
    rw [← h1, sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro w _
    simp [G.adj_comm, eq_comm]
  have hsplit : (∑ u, ∑ w, if G.Adj u w ∧ (u = v ∨ w = v) ∧ f u = f w then 1 else 0 : ℕ) =
      (∑ u, ∑ w, if G.Adj u w ∧ u = v ∧ f u = f w then 1 else 0 : ℕ) +
      (∑ u, ∑ w, if G.Adj u w ∧ w = v ∧ f u = f w then 1 else 0 : ℕ) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro w _
    by_cases e : G.Adj u w
    · by_cases hu : u = v <;> by_cases hw : w = v
      · rw [hu, hw] at e; exact absurd e (G.loopless.irrefl v)
      · simp [e, hu, hw]
      · simp [e, hu, hw]
      · simp [e, hu, hw]
    · simp [e]
  rw [hsplit, h1, h2]; ring

private lemma hub_sum_rest (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (v : Fin 25) (p : Fin 25 → Fin 25)
    (hp : ∀ u, ¬ G.Adj v u → u ≠ v → G.Adj v (p u) ∧ G.Adj u (p u))
    (r : ℕ) (hr : 1 ≤ r) :
    let D := univ.filter (G.Adj v)
    let k := D.card
    let N := k.choose r
    let Pdiff := 2 * (k - 2).choose (r - 1)
    let Psame := N - Pdiff
    let f : Finset (Fin 25) → Fin 25 → Bool := fun S u =>
      if G.Adj v u then decide (u ∈ S) else if u = v then true else decide (p u ∉ S)
    (∑ S ∈ D.powersetCard r, ∑ u, ∑ w,
      if G.Adj u w ∧ ¬ (u = v ∨ w = v) ∧ f S u = f S w then 1 else 0 : ℕ) =
      Pdiff * (∑ u, ∑ w, if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ w ≠ v ∧ p w ≠ u) ∨
        (G.Adj v w ∧ ¬ G.Adj v u ∧ u ≠ v ∧ p u ≠ w)) then 1 else 0 : ℕ) +
      Psame * (∑ u, ∑ w, if G.Adj u w ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℕ) := by
  intro D k N Pdiff Psame f
  have tri : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a b c hab hac hbc =>
    ht {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  have hne_pair : ∀ a b : Fin 25, a ∈ D → b ∈ D → a ≠ b →
      (∑ S ∈ D.powersetCard r, if (a ∈ S ↔ b ∉ S) then 1 else 0 : ℕ) = Pdiff ∧
      (∑ S ∈ D.powersetCard r, if (a ∈ S ↔ b ∈ S) then 1 else 0 : ℕ) = Psame :=
    fun a b ha hb hab => hub_hne_pair D r hr a b ha hb hab
  let P1 (u w : Fin 25) : Prop :=
    G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ w ≠ v ∧ p w ≠ u) ∨
      (G.Adj v w ∧ ¬ G.Adj v u ∧ u ≠ v ∧ p u ≠ w))
  let P2 (u w : Fin 25) : Prop := G.Adj u w ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w
  rw [sum_comm]
  have step1 : (∑ u, ∑ S ∈ D.powersetCard r, ∑ w,
      if G.Adj u w ∧ ¬ (u = v ∨ w = v) ∧ f S u = f S w then 1 else 0 : ℕ) =
      ∑ u, ∑ w, ∑ S ∈ D.powersetCard r,
        if G.Adj u w ∧ ¬ (u = v ∨ w = v) ∧ f S u = f S w then 1 else 0 := by
    apply sum_congr rfl; intro u _; rw [sum_comm]
  rw [step1]
  have pt : ∀ u w, (∑ S ∈ D.powersetCard r,
      if G.Adj u w ∧ ¬ (u = v ∨ w = v) ∧ f S u = f S w then 1 else 0 : ℕ) =
      Pdiff * (if P1 u w then 1 else 0) + Psame * (if P2 u w then 1 else 0) := by
    intro u w
    by_cases he : G.Adj u w
    · by_cases huv : u = v ∨ w = v
      · have h1 : ¬ P1 u w := by
          rintro ⟨_, ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩⟩
          · rcases huv with huv | huv
            · exact G.loopless.irrefl v (huv ▸ h1)
            · exact h3 huv
          · rcases huv with huv | huv
            · exact h3 huv
            · exact G.loopless.irrefl v (huv ▸ h1)
        have h2 : ¬ P2 u w := by
          rintro ⟨_, h1, h2⟩
          rcases huv with huv | huv
          · exact h2 (huv ▸ he)
          · exact h1 (huv ▸ he.symm)
        simp [huv, h1, h2]
      · have hu_ne : u ≠ v := fun h => huv (Or.inl h)
        have hw_ne : w ≠ v := fun h => huv (Or.inr h)
        by_cases hvu : G.Adj v u <;> by_cases hvw : G.Adj v w
        · exact (tri v u w hvu hvw he).elim
        · have hpw := hp w hvw hw_ne
          have hp1 : ¬ P2 u w := by rintro ⟨_, h, _⟩; exact h hvu
          by_cases hpu : p w = u
          · have hp2 : ¬ P1 u w := by
              rintro ⟨_, ⟨_, _, _, h⟩ | ⟨h, _⟩⟩
              · exact h hpu
              · exact hvw h
            have hzero : ∀ S, f S u ≠ f S w := by
              intro S; simp [f, hvu, hvw, hw_ne, hpu]
            simp [he, huv, hp1, hp2, hzero]
          · have hp2 : P1 u w := ⟨he, Or.inl ⟨hvu, hvw, hw_ne, hpu⟩⟩
            have huD : u ∈ D := mem_filter.mpr ⟨mem_univ u, hvu⟩
            have hpwD : p w ∈ D := mem_filter.mpr ⟨mem_univ (p w), hpw.1⟩
            have hne : u ≠ p w := Ne.symm hpu
            have hfeq : ∀ S, (f S u = f S w ↔ (u ∈ S ↔ p w ∉ S)) := by
              intro S; simp only [f, hvu, hvw, hw_ne, if_true, if_false]
              by_cases huS : u ∈ S <;> by_cases hpwS : p w ∈ S <;> simp [huS, hpwS]
            simp only [he, huv, not_false_eq_true, true_and, hp2, hp1, if_true, if_false,
              mul_one, mul_zero, add_zero]
            calc (∑ S ∈ D.powersetCard r, if f S u = f S w then 1 else 0 : ℕ)
                = ∑ S ∈ D.powersetCard r, if (u ∈ S ↔ p w ∉ S) then 1 else 0 :=
                    sum_congr rfl (fun S _ => by simp only [hfeq S])
              _ = Pdiff := (hne_pair u (p w) huD hpwD hne).1
        · have hpu := hp u hvu hu_ne
          have hp1 : ¬ P2 u w := by rintro ⟨_, _, h⟩; exact h hvw
          by_cases hpw : p u = w
          · have hp2 : ¬ P1 u w := by
              rintro ⟨_, ⟨h, _⟩ | ⟨_, _, _, h⟩⟩
              · exact hvu h
              · exact h hpw
            have hzero : ∀ S, f S u ≠ f S w := by
              intro S; simp [f, hvu, hvw, hu_ne, hpw]
            simp [he, huv, hp1, hp2, hzero]
          · have hp2 : P1 u w := ⟨he, Or.inr ⟨hvw, hvu, hu_ne, hpw⟩⟩
            have hwD : w ∈ D := mem_filter.mpr ⟨mem_univ w, hvw⟩
            have hpuD : p u ∈ D := mem_filter.mpr ⟨mem_univ (p u), hpu.1⟩
            have hne : w ≠ p u := Ne.symm hpw
            have hfeq : ∀ S, (f S u = f S w ↔ (w ∈ S ↔ p u ∉ S)) := by
              intro S; simp only [f, hvu, hvw, hu_ne, if_true, if_false]
              by_cases hwS : w ∈ S <;> by_cases hpuS : p u ∈ S <;> simp [hwS, hpuS]
            simp only [he, huv, not_false_eq_true, true_and, hp2, hp1, if_true, if_false,
              mul_one, mul_zero, add_zero]
            calc (∑ S ∈ D.powersetCard r, if f S u = f S w then 1 else 0 : ℕ)
                = ∑ S ∈ D.powersetCard r, if (w ∈ S ↔ p u ∉ S) then 1 else 0 :=
                    sum_congr rfl (fun S _ => by simp only [hfeq S])
              _ = Pdiff := (hne_pair w (p u) hwD hpuD hne).1
        · have hpu := hp u hvu hu_ne
          have hpw := hp w hvw hw_ne
          have hp1 : ¬ P1 u w := by
            rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact hvu h
            · exact hvw h
          have hp2 : P2 u w := ⟨he, hvu, hvw⟩
          have hpuD : p u ∈ D := mem_filter.mpr ⟨mem_univ (p u), hpu.1⟩
          have hpwD : p w ∈ D := mem_filter.mpr ⟨mem_univ (p w), hpw.1⟩
          have hne : p u ≠ p w := fun h => tri (p u) u w hpu.2.symm (h ▸ hpw.2.symm) he
          have hfeq : ∀ S, (f S u = f S w ↔ (p u ∈ S ↔ p w ∈ S)) := by
            intro S; simp only [f, hvu, hvw, hu_ne, hw_ne, if_false]
            by_cases hpuS : p u ∈ S <;> by_cases hpwS : p w ∈ S <;> simp [hpuS, hpwS]
          simp only [he, huv, not_false_eq_true, true_and, hp1, hp2, if_false, if_true,
            mul_zero, mul_one, zero_add]
          calc (∑ S ∈ D.powersetCard r, if f S u = f S w then 1 else 0 : ℕ)
              = ∑ S ∈ D.powersetCard r, if (p u ∈ S ↔ p w ∈ S) then 1 else 0 :=
                  sum_congr rfl (fun S _ => by simp only [hfeq S])
            _ = Psame := (hne_pair (p u) (p w) hpuD hpwD hne).2
    · have hp1 : ¬ P1 u w := fun h => he h.1
      have hp2 : ¬ P2 u w := fun h => he h.1
      simp [he, hp1, hp2]
  rw [sum_congr rfl (fun u _ => sum_congr rfl (fun w _ => pt u w))]
  simp only [sum_add_distrib, ← mul_sum]
  dsimp only [P1, P2]

private lemma balanced_hub_cut_raw (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (v : Fin 25) (p : Fin 25 → Fin 25)
    (hp : ∀ u, ¬ G.Adj v u → u ≠ v → G.Adj v (p u) ∧ G.Adj u (p u))
    (r : ℕ) (hr : 1 ≤ r) (_hk2 : 2 ≤ (univ.filter (G.Adj v)).card)
    (hrk : r ≤ (univ.filter (G.Adj v)).card) :
    let D := univ.filter (G.Adj v)
    let k := D.card
    let N := k.choose r
    let Pdiff := 2 * (k - 2).choose (r - 1)
    let Psame := N - Pdiff
    let s := ∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0
    let A := ∑ u, ∑ w, if G.Adj u w then 1 else 0
    ∃ f : Fin 25 → Bool,
      N * (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) ≤
        2 * r * N + Pdiff * (2 * s - 2 * 24) + Psame * (A - 2 * s) := by
  intro D k N Pdiff Psame s A
  have hk_card : D.card = k := rfl
  let f (S : Finset (Fin 25)) (u : Fin 25) : Bool :=
    if G.Adj v u then decide (u ∈ S) else if u = v then true else decide (p u ∉ S)
  have hsum_v_tot : (∑ S ∈ D.powersetCard r, ∑ u, ∑ w,
      if G.Adj u w ∧ (u = v ∨ w = v) ∧ f S u = f S w then 1 else 0 : ℕ) = 2 * r * N := by
    rw [sum_congr rfl (fun S hS => hub_sum_v G v p r S hS), sum_const, card_powersetCard,
      smul_eq_mul, hk_card]
    change k.choose r * (2 * r) = 2 * r * k.choose r
    ring
  have hsum_rest := hub_sum_rest G ht v p hp r hr
  dsimp only at hsum_rest
  have hsum_split : (∑ S ∈ D.powersetCard r, ∑ u, ∑ w,
      if G.Adj u w ∧ f S u = f S w then 1 else 0 : ℕ) =
      (∑ S ∈ D.powersetCard r, ∑ u, ∑ w,
        if G.Adj u w ∧ (u = v ∨ w = v) ∧ f S u = f S w then 1 else 0 : ℕ) +
      (∑ S ∈ D.powersetCard r, ∑ u, ∑ w,
        if G.Adj u w ∧ ¬ (u = v ∨ w = v) ∧ f S u = f S w then 1 else 0 : ℕ) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro S _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [← sum_add_distrib]; apply sum_congr rfl; intro w _
    by_cases he : G.Adj u w <;> by_cases hfe : f S u = f S w <;>
      by_cases huv : u = v ∨ w = v <;> simp [he, hfe, huv]
  dsimp only [D, k, N, Pdiff, Psame, f] at hsum_split hsum_v_tot
  have hsum_split' : (∑ S ∈ (univ.filter (G.Adj v)).powersetCard r, ∑ u, ∑ w,
      if G.Adj u w ∧ (if G.Adj v u then decide (u ∈ S) else if u = v then true else decide (p u ∉ S)) =
        (if G.Adj v w then decide (w ∈ S) else if w = v then true else decide (p w ∉ S)) then 1 else 0 : ℕ) =
      2 * r * (univ.filter (G.Adj v)).card.choose r +
      2 * ((univ.filter (G.Adj v)).card - 2).choose (r - 1) *
        (∑ u, ∑ w, if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ w ≠ v ∧ p w ≠ u) ∨
          (G.Adj v w ∧ ¬ G.Adj v u ∧ u ≠ v ∧ p u ≠ w)) then 1 else 0 : ℕ) +
      ((univ.filter (G.Adj v)).card.choose r - 2 * ((univ.filter (G.Adj v)).card - 2).choose (r - 1)) *
        (∑ u, ∑ w, if G.Adj u w ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℕ) := by
    rw [hsum_split, hsum_v_tot, hsum_rest]
    ring
  have hP1_cnt := hub_P1_cnt G ht v p hp
  have hP2_cnt := hub_P2_cnt G ht v
  have hne_pow : (D.powersetCard r).Nonempty := by
    rw [← card_pos, card_powersetCard]
    exact Nat.choose_pos hrk
  obtain ⟨S0, -, hmin⟩ := exists_min_image (D.powersetCard r)
    (fun S => (∑ u, ∑ w, if G.Adj u w ∧ f S u = f S w then 1 else 0 : ℕ)) hne_pow
  have hN_card : (D.powersetCard r).card = N := by
    rw [card_powersetCard, hk_card]
  have hle_sum : N * (∑ u, ∑ w, if G.Adj u w ∧ f S0 u = f S0 w then 1 else 0 : ℕ) ≤
      ∑ S ∈ D.powersetCard r, ∑ u, ∑ w, if G.Adj u w ∧ f S u = f S w then 1 else 0 := by
    rw [← hN_card, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun S hS => hmin S hS)
  refine ⟨f S0, ?_⟩
  dsimp only [D, k, N, Pdiff, Psame, f] at hle_sum ⊢
  rw [hsum_split'] at hle_sum
  change _ + 48 = 2 * s at hP1_cnt
  change _ + 2 * s = A at hP2_cnt
  have h1 : (∑ u, ∑ w, if G.Adj u w ∧ ((G.Adj v u ∧ ¬ G.Adj v w ∧ w ≠ v ∧ p w ≠ u) ∨
      (G.Adj v w ∧ ¬ G.Adj v u ∧ u ≠ v ∧ p u ≠ w)) then 1 else 0 : ℕ) = 2 * s - 2 * 24 := by
    omega
  have h2 : (∑ u, ∑ w, if G.Adj u w ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w then 1 else 0 : ℕ) = A - 2 * s := by
    omega
  rw [h1, h2] at hle_sum
  exact hle_sum

/-- Balanced hub cut for even hub degree `k = 2 * r ≥ 2`.
Gives `2 * (k - 1) * MONO + 2 * k * (25 - k) ≤ (k - 2) * A + 4 * s`. -/
theorem balanced_hub_cut_even (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hm : ∀ u w, u ≠ w → ¬ G.Adj u w → ∃ x, G.Adj u x ∧ G.Adj x w)
    (v : Fin 25) (hk_pos : 2 ≤ (∑ y, if G.Adj v y then 1 else 0 : ℕ))
    (hk_even : (∑ y, if G.Adj v y then 1 else 0 : ℕ) % 2 = 0) :
    ∃ f : Fin 25 → Bool,
      2 * ((∑ y, if G.Adj v y then 1 else 0 : ℕ) - 1) *
          (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) +
        2 * (∑ y, if G.Adj v y then 1 else 0 : ℕ) *
          (25 - (∑ y, if G.Adj v y then 1 else 0 : ℕ)) ≤
      ((∑ y, if G.Adj v y then 1 else 0 : ℕ) - 2) *
          (∑ u, ∑ w, if G.Adj u w then 1 else 0 : ℕ) +
        4 * (∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0 : ℕ) := by
  set k := (∑ y, if G.Adj v y then 1 else 0 : ℕ)
  set s := ∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0
  set A := ∑ u, ∑ w, if G.Adj u w then 1 else 0
  have hk_card : (univ.filter (G.Adj v)).card = k := by rw [card_filter]
  obtain ⟨p, hp⟩ := hub_map_of_maxTF G hm v
  set r := k / 2
  have hk_eq : k = 2 * r := by omega
  have hr : 1 ≤ r := by omega
  have hrk : r ≤ (univ.filter (G.Adj v)).card := by omega
  obtain ⟨f, hf⟩ := balanced_hub_cut_raw G ht v p hp r hr (by omega) hrk
  simp only [hk_card] at hf
  set N := k.choose r
  set Pdiff := 2 * (k - 2).choose (r - 1)
  set Psame := N - Pdiff
  have hNpos : 0 < N := Nat.choose_pos (by omega)
  have hPdiff_id : 2 * (k - 1) * Pdiff = k * N := by
    dsimp only [Pdiff, N]; rw [hk_eq]; exact choose_even_id r hr
  have hPdiff_le : Pdiff ≤ N := by
    have hle : k * N ≤ 2 * (k - 1) * N := Nat.mul_le_mul_right N (by omega)
    rw [← hPdiff_id] at hle
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  have hPsame_id : 2 * (k - 1) * Psame = (k - 2) * N := by
    have : Psame + Pdiff = N := Nat.sub_add_cancel hPdiff_le
    zify [show 1 ≤ k by omega, show 2 ≤ k by omega] at hPdiff_id this ⊢
    nlinarith
  have hk_le_25 : k ≤ 25 := by
    rw [← hk_card]; exact (card_le_univ _).trans (by simp)
  have hs_ge_24 : 24 ≤ s := hub_s_ge_24 G v p hp
  have h48 : 48 ≤ 2 * s := by omega
  have h2s_le_A : 2 * s ≤ A := hub_2s_le_A G ht v
  have hmul : N * (2 * (k - 1) * (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) +
        2 * k * (25 - k)) ≤ N * ((k - 2) * A + 4 * s) := by
    have hmul0 := Nat.mul_le_mul_left (2 * (k - 1)) hf
    have hstep : 2 * (k - 1) * (2 * r * N + Pdiff * (2 * s - 2 * 24) + Psame * (A - 2 * s)) =
        N * (2 * (k - 1) * k + k * (2 * s - 48) + (k - 2) * (A - 2 * s)) := by
      calc 2 * (k - 1) * (2 * r * N + Pdiff * (2 * s - 2 * 24) + Psame * (A - 2 * s))
          = (2 * (k - 1) * (2 * r)) * N + (2 * (k - 1) * Pdiff) * (2 * s - 48) +
              (2 * (k - 1) * Psame) * (A - 2 * s) := by ring
        _ = (2 * (k - 1) * k) * N + (k * N) * (2 * s - 48) + ((k - 2) * N) * (A - 2 * s) := by
              rw [← hk_eq, hPdiff_id, hPsame_id]
        _ = N * (2 * (k - 1) * k + k * (2 * s - 48) + (k - 2) * (A - 2 * s)) := by ring
    have harith : 2 * (k - 1) * k + k * (2 * s - 48) + (k - 2) * (A - 2 * s) + 2 * k * (25 - k) =
        (k - 2) * A + 4 * s := by
      zify [show 1 ≤ k by omega, show 2 ≤ k by omega, hk_le_25, h48, h2s_le_A]
      ring
    nlinarith [hmul0, hstep, harith]
  exact ⟨f, Nat.le_of_mul_le_mul_left hmul hNpos⟩

/-- Balanced hub cut for odd hub degree `k = 2 * r + 1 ≥ 3`.
Gives `2 * k * MONO + 2 * (k + 1) * (25 - k) + 2 * (k - 1) ≤ (k - 1) * A + 4 * s`. -/
theorem balanced_hub_cut_odd (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hm : ∀ u w, u ≠ w → ¬ G.Adj u w → ∃ x, G.Adj u x ∧ G.Adj x w)
    (v : Fin 25) (hk_pos : 3 ≤ (∑ y, if G.Adj v y then 1 else 0 : ℕ))
    (hk_odd : (∑ y, if G.Adj v y then 1 else 0 : ℕ) % 2 = 1) :
    ∃ f : Fin 25 → Bool,
      2 * (∑ y, if G.Adj v y then 1 else 0 : ℕ) *
          (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) +
        2 * ((∑ y, if G.Adj v y then 1 else 0 : ℕ) + 1) *
          (25 - (∑ y, if G.Adj v y then 1 else 0 : ℕ)) +
        2 * ((∑ y, if G.Adj v y then 1 else 0 : ℕ) - 1) ≤
      ((∑ y, if G.Adj v y then 1 else 0 : ℕ) - 1) *
          (∑ u, ∑ w, if G.Adj u w then 1 else 0 : ℕ) +
        4 * (∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0 : ℕ) := by
  set k := (∑ y, if G.Adj v y then 1 else 0 : ℕ)
  set s := ∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0
  set A := ∑ u, ∑ w, if G.Adj u w then 1 else 0
  have hk_card : (univ.filter (G.Adj v)).card = k := by rw [card_filter]
  obtain ⟨p, hp⟩ := hub_map_of_maxTF G hm v
  set r := k / 2
  have hk_eq : k = 2 * r + 1 := by omega
  have hr : 1 ≤ r := by omega
  have hrk : r ≤ (univ.filter (G.Adj v)).card := by omega
  obtain ⟨f, hf⟩ := balanced_hub_cut_raw G ht v p hp r hr (by omega) hrk
  simp only [hk_card] at hf
  set N := k.choose r
  set Pdiff := 2 * (k - 2).choose (r - 1)
  set Psame := N - Pdiff
  have hNpos : 0 < N := Nat.choose_pos (by omega)
  have hPdiff_id : 2 * k * Pdiff = (k + 1) * N := by
    dsimp only [Pdiff, N]; rw [hk_eq]
    simpa [show 2 * r + 1 - 2 = 2 * r - 1 by omega,
      show 2 * r + 1 + 1 = 2 * r + 2 by omega] using choose_odd_id r hr
  have hPdiff_le : Pdiff ≤ N := by
    have : 2 * k * Pdiff ≤ 2 * k * N := by
      rw [hPdiff_id]; nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hPsame_id : 2 * k * Psame = (k - 1) * N := by
    have : Psame + Pdiff = N := Nat.sub_add_cancel hPdiff_le
    zify [show 1 ≤ k by omega] at hPdiff_id this ⊢
    nlinarith
  have hk_le_25 : k ≤ 25 := by
    rw [← hk_card]; exact (card_le_univ _).trans (by simp)
  have hs_ge_24 : 24 ≤ s := hub_s_ge_24 G v p hp
  have h48 : 48 ≤ 2 * s := by omega
  have h2s_le_A : 2 * s ≤ A := hub_2s_le_A G ht v
  have hmul : N * (2 * k * (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) +
        2 * (k + 1) * (25 - k) + 2 * (k - 1)) ≤ N * ((k - 1) * A + 4 * s) := by
    have hmul0 := Nat.mul_le_mul_left (2 * k) hf
    have hstep : 2 * k * (2 * r * N + Pdiff * (2 * s - 2 * 24) + Psame * (A - 2 * s)) =
        N * (2 * k * (k - 1) + (k + 1) * (2 * s - 48) + (k - 1) * (A - 2 * s)) := by
      calc 2 * k * (2 * r * N + Pdiff * (2 * s - 2 * 24) + Psame * (A - 2 * s))
          = (2 * k * (2 * r)) * N + (2 * k * Pdiff) * (2 * s - 48) +
              (2 * k * Psame) * (A - 2 * s) := by ring
        _ = (2 * k * (k - 1)) * N + ((k + 1) * N) * (2 * s - 48) + ((k - 1) * N) * (A - 2 * s) := by
              rw [show 2 * r = k - 1 by omega, hPdiff_id, hPsame_id]
        _ = N * (2 * k * (k - 1) + (k + 1) * (2 * s - 48) + (k - 1) * (A - 2 * s)) := by ring
    have harith : 2 * k * (k - 1) + (k + 1) * (2 * s - 48) + (k - 1) * (A - 2 * s) +
          2 * (k + 1) * (25 - k) + 2 * (k - 1) = (k - 1) * A + 4 * s := by
      zify [show 1 ≤ k by omega, show 3 ≤ k by omega, hk_le_25, h48, h2s_le_A]
      ring
    nlinarith [hmul0, hstep, harith]
  exact ⟨f, Nat.le_of_mul_le_mul_left hmul hNpos⟩

private lemma min_deg_ge_3 (G : SimpleGraph (Fin 25))
    (hm : ∀ u w, u ≠ w → ¬ G.Adj u w → ∃ x, G.Adj u x ∧ G.Adj x w)
    (hdeg : ∀ v, G.degree v ≤ 11) (a : Fin 25) :
    3 ≤ (∑ w, if G.Adj a w then 1 else 0 : ℕ) := by
  obtain ⟨p, hp⟩ := hub_map_of_maxTF G hm a
  have hs24 := hub_s_ge_24 G a p hp
  have hd_le : ∀ x, (∑ w, if G.Adj x w then 1 else 0 : ℕ) ≤ 11 := by
    intro x
    have := hdeg x
    rwa [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter] at this
  have hsa : (∑ x, if G.Adj a x then (∑ w, if G.Adj x w then 1 else 0 : ℕ) else 0 : ℕ) ≤
      11 * (∑ w, if G.Adj a w then 1 else 0 : ℕ) := by
    calc (∑ x, if G.Adj a x then (∑ w, if G.Adj x w then 1 else 0 : ℕ) else 0 : ℕ)
        ≤ ∑ x, (if G.Adj a x then 11 else 0 : ℕ) :=
          sum_le_sum (fun x _ => by
            by_cases hx : G.Adj a x
            · rw [if_pos hx, if_pos hx]; exact hd_le x
            · rw [if_neg hx, if_neg hx])
      _ = 11 * (∑ w, if G.Adj a w then 1 else 0 : ℕ) := by
          rw [mul_sum]; apply sum_congr rfl; intro x _; by_cases hx : G.Adj a x <;> simp [hx]
  omega

/-- Any maximal triangle-free graph with `Δ ≤ 11`, a degree-3 vertex, and `A ≤ 178`
(`m ≤ 89`) has a cut with `MONO ≤ 50`. -/
theorem deg3_close (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hm : ∀ u w, u ≠ w → ¬ G.Adj u w → ∃ x, G.Adj u x ∧ G.Adj x w)
    (hdeg : ∀ v, G.degree v ≤ 11)
    (v : Fin 25) (hv : (∑ y, if G.Adj v y then 1 else 0 : ℕ) = 3)
    (hA : (∑ u, ∑ w, if G.Adj u w then 1 else 0 : ℕ) ≤ 178) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ w, if G.Adj u w ∧ f u = f w then 1 else 0 : ℕ) ≤ 50 := by
  obtain ⟨f, hf⟩ := balanced_hub_cut_odd G ht hm v (by omega) (by omega)
  rw [hv] at hf
  have hs_le : (∑ a, if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0 : ℕ) ≤ 33 := by
    have h1 : ∀ a, (if G.Adj v a then (∑ w, if G.Adj a w then 1 else 0 : ℕ) else 0 : ℕ) ≤
        if G.Adj v a then 11 else 0 := by
      intro a
      by_cases ha : G.Adj v a
      · rw [if_pos ha, if_pos ha]
        have := hdeg a
        rwa [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter] at this
      · simp [ha]
    have h2 := sum_le_sum (fun a (_ : a ∈ (univ : Finset (Fin 25))) => h1 a)
    have h3 : (∑ a : Fin 25, if G.Adj v a then 11 else 0 : ℕ) = 11 * 3 := by
      rw [← hv, mul_sum]
      apply sum_congr rfl; intro a _
      by_cases ha : G.Adj v a <;> simp [ha]
    omega
  obtain ⟨j, hj⟩ := mono_even G f
  exact ⟨f, by omega⟩

/- ## 3. Hyperplane-rounding closure of `m ≤ 77` (`A ≤ 154`) -/

section HyperplaneRounding
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Real RealInnerProductSpace Topology

set_option maxHeartbeats 800000 in
/-- Assign each vertex a vector with coordinate `10` at itself, `-5` on neighbors, and `1`
elsewhere. For adjacent vertices in a triangle-free graph on 25 vertices, the angle between
their vectors is at least `2π/3`. Gaussian hyperplane rounding (Sheppard 1899; adapted from
PaperLib and PR #268848 by @lastguru-net) cuts every edge with probability at least `2/3`, so
for `A ≤ 154` (`m ≤ 77`) there exists a 2-coloring with at most `50` ordered monochromatic
edges. -/
theorem sparse_hyperplane (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (size : (∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0) ≤ 154) :
    ∃ c : Fin 25 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 50 := by
  let hyperplaneSign (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1
  have hyperplaneSign_of_nonneg : ∀ {t : ℝ}, 0 ≤ t → hyperplaneSign t = 1 :=
    fun ht => by simp [hyperplaneSign, ht]
  have hyperplaneSign_of_neg : ∀ {t : ℝ}, t < 0 → hyperplaneSign t = -1 :=
    fun ht => by simp [hyperplaneSign, not_le.mpr ht]
  have hyperplaneSign_mem_pair : ∀ t : ℝ, hyperplaneSign t = 1 ∨ hyperplaneSign t = -1 :=
    fun t => if ht : 0 ≤ t then Or.inl (hyperplaneSign_of_nonneg ht)
      else Or.inr (hyperplaneSign_of_neg (lt_of_not_ge ht))
  have abs_hyperplaneSign : ∀ t : ℝ, |hyperplaneSign t| = 1 := fun t => by
    rcases hyperplaneSign_mem_pair t with h | h <;> simp [h]
  have hyperplaneSign_neg_of_ne_zero : ∀ {t : ℝ}, t ≠ 0 →
      hyperplaneSign (-t) = -hyperplaneSign t := fun {t} ht => by
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · simp [hyperplaneSign_of_neg hlt, hyperplaneSign_of_nonneg (show 0 ≤ -t by linarith)]
    · simp [hyperplaneSign_of_nonneg hgt.le, hyperplaneSign_of_neg (show -t < 0 by linarith)]
  have hyperplaneSign_mul_pos : ∀ {c : ℝ}, 0 < c → ∀ t : ℝ,
      hyperplaneSign (c * t) = hyperplaneSign t := fun hc t => by
    simp only [hyperplaneSign, mul_nonneg_iff_of_pos_left hc]
  have measurable_hyperplaneSign : Measurable hyperplaneSign :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  let stdGaussianPi : Measure (Fin 25 → ℝ) := Measure.pi fun _ : Fin 25 ↦ gaussianReal 0 1
  have integral_radial_gaussian : ∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2 / 2) = 1 := by
    let g : ℝ → ℝ := fun r ↦ -Real.exp (-r ^ 2 / 2)
    have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g (r * Real.exp (-r ^ 2 / 2)) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-r) r :=
        ((hasDerivAt_pow 2 r).neg.div_const 2).congr_deriv (by ring)
      exact (((Real.hasDerivAt_exp _).comp r h1).neg).congr_deriv (by ring)
    have hsq : Tendsto (fun r : ℝ ↦ -r ^ 2 / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const (by positivity)
    have hlim : Tendsto g atTop (𝓝 0) := by simpa [g] using (Real.tendsto_exp_atBot.comp hsq).neg
    simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun r hr ↦ mul_nonneg hr.le (Real.exp_nonneg _)) hlim
  have angular_sign_prod_integrableOn : ∀ (θ a b : ℝ),
      IntervalIntegrable (fun φ ↦ hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)))
        volume a b := fun θ a b =>
    intervalIntegrable_iff.mpr <|
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        ((measurable_hyperplaneSign.comp Real.continuous_cos.measurable).mul
          (measurable_hyperplaneSign.comp (Real.continuous_cos.comp
            (continuous_id.sub continuous_const)).measurable)).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by simp [abs_hyperplaneSign])
  have intervalIntegral_eq_const_of_eqOn_Ioo : ∀ {f : ℝ → ℝ} {a b c : ℝ}, a ≤ b →
      EqOn f (fun _ ↦ c) (Ioo a b) → ∫ x in a..b, f x = (b - a) * c := fun hab h => by
    rw [intervalIntegral.integral_of_le hab,
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h, setIntegral_const,
      Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
  have intervalIntegral_angular_half : ∀ (θ : ℝ), θ ∈ Icc 0 Real.pi →
      ∫ φ in (-Real.pi / 2)..(Real.pi / 2),
        hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) = Real.pi - 2 * θ := by
    intro θ hθ
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (angular_sign_prod_integrableOn θ (-Real.pi / 2) (θ - Real.pi / 2))
      (angular_sign_prod_integrableOn θ (θ - Real.pi / 2) (Real.pi / 2))]
    have hleft : ∫ φ in (-Real.pi / 2)..(θ - Real.pi / 2),
        hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) =
        ((θ - Real.pi / 2) - (-Real.pi / 2)) * (-1) :=
      intervalIntegral_eq_const_of_eqOn_Ioo (by linarith [hθ.1]) fun φ hφ ↦ by
        have hc1 : 0 < Real.cos φ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2, hθ.2]⟩
        have hc2 : 0 < Real.cos (φ - θ + Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hθ.2], by linarith [hφ.2]⟩
        simp [hyperplaneSign_of_nonneg hc1.le, hyperplaneSign_of_neg
          (show Real.cos (φ - θ) < 0 by linarith [Real.cos_add_pi (φ - θ), hc2])]
    have hright : ∫ φ in (θ - Real.pi / 2)..(Real.pi / 2),
        hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) =
        (Real.pi / 2 - (θ - Real.pi / 2)) * 1 :=
      intervalIntegral_eq_const_of_eqOn_Ioo (by linarith [hθ.2]) fun φ hφ ↦ by
        have hc1 : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hθ.1], hφ.2⟩
        have hc2 : 0 < Real.cos (φ - θ) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2, hθ.1]⟩
        simp [hyperplaneSign_of_nonneg hc1.le, hyperplaneSign_of_nonneg hc2.le]
    rw [hleft, hright]; ring
  have ae_angular_shift_pi : ∀ (θ : ℝ), θ ∈ Icc 0 Real.pi →
      ∀ᵐ u ∂volume, u ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
        (hyperplaneSign (Real.cos (u - Real.pi)) * hyperplaneSign (Real.cos (u - Real.pi - θ)) =
          hyperplaneSign (Real.cos u) * hyperplaneSign (Real.cos (u - θ))) ∧
        (hyperplaneSign (Real.cos (u + Real.pi)) * hyperplaneSign (Real.cos (u + Real.pi - θ)) =
          hyperplaneSign (Real.cos u) * hyperplaneSign (Real.cos (u - θ))) := by
    intro θ hθ
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (θ - Real.pi / 2))] with u hne hu
    have hc1 : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩
    have hc2 : Real.cos (u - θ) ≠ 0 := by
      rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hne) with hlt | hgt
      · have hp : 0 < Real.cos (u - θ + Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, hθ.2], by linarith [hlt]⟩
        linarith [Real.cos_add_pi (u - θ)]
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hgt], by linarith [hu.2, hθ.1]⟩).ne'
    simp [Real.cos_sub_pi, Real.cos_add_pi, show u - Real.pi - θ = (u - θ) - Real.pi by ring,
      show u + Real.pi - θ = (u - θ) + Real.pi by ring,
      hyperplaneSign_neg_of_ne_zero hc1.ne', hyperplaneSign_neg_of_ne_zero hc2]
  have setIntegral_angular_full : ∀ (θ : ℝ), θ ∈ Icc 0 Real.pi →
      ∫ φ in Ioo (-Real.pi) Real.pi,
        hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ)) = 2 * Real.pi - 4 * θ := by
    intro θ hθ
    let f : ℝ → ℝ := fun φ ↦ hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ))
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← intervalIntegral.integral_add_adjacent_intervals
        (angular_sign_prod_integrableOn θ (-Real.pi) (-Real.pi / 2))
        (angular_sign_prod_integrableOn θ (-Real.pi / 2) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals
        (angular_sign_prod_integrableOn θ (-Real.pi / 2) (Real.pi / 2))
        (angular_sign_prod_integrableOn θ (Real.pi / 2) Real.pi)]
    have h1 : ∫ φ in (-Real.pi)..(-Real.pi / 2), f φ = ∫ u in (0 : ℝ)..(Real.pi / 2), f u := by
      have hs := intervalIntegral.integral_comp_sub_right f Real.pi (a := 0) (b := Real.pi / 2)
      rw [show (0 : ℝ) - Real.pi = -Real.pi by ring,
        show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring] at hs; rw [← hs]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_angular_shift_pi θ hθ,
        compl_mem_ae_iff.mpr (measure_singleton (Real.pi / 2))] with u hsh hne hm
      rw [uIoc_of_le (by positivity)] at hm
      exact (hsh ⟨by linarith [hm.1, Real.pi_pos], lt_of_le_of_ne hm.2 hne⟩).1
    have h2 : ∫ φ in (Real.pi / 2)..Real.pi, f φ = ∫ u in (-Real.pi / 2)..(0 : ℝ), f u := by
      have ha := intervalIntegral.integral_comp_add_right f Real.pi (a := -Real.pi / 2) (b := 0)
      rw [show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring,
        show (0 : ℝ) + Real.pi = Real.pi by ring] at ha; rw [← ha]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_angular_shift_pi θ hθ,
        compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hsh hne hm
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hm
      exact (hsh ⟨hm.1, by linarith [lt_of_le_of_ne hm.2 hne, Real.pi_pos]⟩).2
    have hcomb := intervalIntegral.integral_add_adjacent_intervals
      (angular_sign_prod_integrableOn θ (-Real.pi / 2) 0)
      (angular_sign_prod_integrableOn θ 0 (Real.pi / 2))
    linarith [intervalIntegral_angular_half θ hθ]
  have integral_hyperplaneSign_mul_prod_gaussianReal : ∀ {θ : ℝ}, θ ∈ Icc 0 Real.pi →
      ∫ p : ℝ × ℝ, hyperplaneSign p.1 * hyperplaneSign (Real.cos θ * p.1 + Real.sin θ * p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 1 - (2 / Real.pi) * θ := by
    intro θ hθ
    let g : ℝ × ℝ → ℝ := fun p ↦
      hyperplaneSign p.1 * hyperplaneSign (Real.cos θ * p.1 + Real.sin θ * p.2)
    have hg_meas : Measurable g := (measurable_hyperplaneSign.comp measurable_fst).mul
      (measurable_hyperplaneSign.comp
        ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
    have hg_int : Integrable g ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by simp [g, abs_hyperplaneSign])
    have hp_pdf := (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
    have hpdf_int : Integrable (fun p : ℝ × ℝ ↦
        gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 * g p) (volume.prod volume) :=
      hp_pdf.mono' (hp_pdf.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by simp [g, abs_hyperplaneSign, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)])
    have hdens : ∫ p, g p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
        ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * g p := by
      rw [MeasureTheory.integral_prod g hg_int]
      simp_rw [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul,
        ← MeasureTheory.integral_const_mul]
      have hvol := (MeasureTheory.integral_prod
        (fun p : ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 * g p) hpdf_int).symm
      change _ = ∫ p : ℝ × ℝ,
        (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * g p ∂(volume.prod volume)
      refine (Eq.trans (by congr 1 with x; congr 1 with y; ring) hvol).trans
        (integral_congr_ae (ae_of_all _ fun p ↦ ?_))
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      rw [show (√(2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2 / 2) *
          ((√(2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2 / 2)) * g p =
          ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
          (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) * g p by ring,
        ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add,
        show -p.1 ^ 2 / 2 + -p.2 ^ 2 / 2 = -(p.1 ^ 2 + p.2 ^ 2) / 2 by ring]
    rw [hdens, ← integral_comp_polarCoord_symm, polarCoord_target]
    have hpolar : EqOn
        (fun q : ℝ × ℝ ↦ q.1 • ((2 * Real.pi)⁻¹ *
          Real.exp (-((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2) / 2) *
            g (polarCoord.symm q)))
        (fun q : ℝ × ℝ ↦ (q.1 * Real.exp (-q.1 ^ 2 / 2)) * ((2 * Real.pi)⁻¹ *
          (hyperplaneSign (Real.cos q.2) * hyperplaneSign (Real.cos (q.2 - θ)))))
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
      rintro ⟨r, φ⟩ ⟨hr, _⟩; simp only [polarCoord_symm_apply, smul_eq_mul, g]
      have hrad : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
      rw [hrad, show Real.cos θ * (r * Real.cos φ) + Real.sin θ * (r * Real.sin φ) =
        r * Real.cos (φ - θ) by rw [Real.cos_sub]; ring,
        hyperplaneSign_mul_pos hr, hyperplaneSign_mul_pos hr]; ring
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpolar]
    have hprod_eq := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2))
      (fun φ : ℝ ↦ (2 * Real.pi)⁻¹ *
        (hyperplaneSign (Real.cos φ) * hyperplaneSign (Real.cos (φ - θ))))
      (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
    change ∫ z in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (z.1 * Real.exp (-z.1 ^ 2 / 2)) *
      ((2 * Real.pi)⁻¹ * (hyperplaneSign (Real.cos z.2) * hyperplaneSign (Real.cos (z.2 - θ))))
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = _
    rw [hprod_eq, integral_radial_gaussian, one_mul, MeasureTheory.integral_const_mul,
      setIntegral_angular_full θ hθ]
    field_simp [Real.pi_ne_zero]; ring
  have map_eval_stdGaussianPi : ∀ k : Fin 25,
      stdGaussianPi.map (Function.eval k) = gaussianReal 0 1 := fun k => by
    change (Measure.pi fun _ : Fin 25 ↦ gaussianReal 0 1).map (Function.eval k) = gaussianReal 0 1
    rw [Measure.pi_map_eval]; simp
  have iIndepFun_coord_stdGaussianPi :
      iIndepFun (fun (k : Fin 25) (r : Fin 25 → ℝ) ↦ r k) stdGaussianPi := by
    simpa [stdGaussianPi] using ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin 25 ↦ gaussianReal 0 1) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hasGaussianLaw_id_stdGaussianPi :
      HasGaussianLaw (fun r : Fin 25 → ℝ ↦ r) stdGaussianPi :=
    iIndepFun_coord_stdGaussianPi.hasGaussianLaw fun k ↦
      HasLaw.hasGaussianLaw ⟨(measurable_pi_apply k).aemeasurable, map_eval_stdGaussianPi k⟩
  have memLp_two_coord_stdGaussianPi : ∀ k : Fin 25,
      MemLp (fun r : Fin 25 → ℝ ↦ r k) 2 stdGaussianPi := fun k =>
    (hasGaussianLaw_id_stdGaussianPi.map_fun (ContinuousLinearMap.proj k)).memLp_two
  have integral_coord_stdGaussianPi : ∀ k : Fin 25,
      ∫ r, r k ∂stdGaussianPi = 0 := fun k => by
    have hid := integral_map (φ := Function.eval k) (f := fun y : ℝ ↦ y)
      (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id (μ := stdGaussianPi)
    rw [map_eval_stdGaussianPi k, ProbabilityTheory.integral_id_gaussianReal] at hid
    exact hid.symm
  have covariance_coord_stdGaussianPi : ∀ j k : Fin 25,
      cov[fun r : Fin 25 → ℝ ↦ r j, fun r : Fin 25 → ℝ ↦ r k; stdGaussianPi] =
        if j = k then 1 else 0 := fun j k => by
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]
      have hc := covariance_self (μ := stdGaussianPi) (measurable_pi_apply j).aemeasurable
      have hv := variance_id_map (μ := stdGaussianPi) (measurable_pi_apply j).aemeasurable
      rw [map_eval_stdGaussianPi j, ProbabilityTheory.variance_id_gaussianReal,
        NNReal.coe_one] at hv
      exact hc.trans hv.symm
    · simp only [hjk, ↓reduceIte]
      exact (iIndepFun_coord_stdGaussianPi.indepFun hjk).covariance_eq_zero
        (memLp_two_coord_stdGaussianPi j) (memLp_two_coord_stdGaussianPi k)
  have covariance_dotProduct_stdGaussianPi : ∀ u v : Fin 25 → ℝ,
      cov[fun r : Fin 25 → ℝ ↦ dotProduct u r, fun r : Fin 25 → ℝ ↦ dotProduct v r; stdGaussianPi] =
        dotProduct u v := fun u v => by
    simp only [dotProduct]
    rw [covariance_fun_sum_fun_sum (fun i ↦ (memLp_two_coord_stdGaussianPi i).const_mul (u i))
      (fun j ↦ (memLp_two_coord_stdGaussianPi j).const_mul (v j))]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, covariance_coord_stdGaussianPi]
    simp [mul_ite, mul_zero, Finset.sum_ite_eq]
  let dotProductCLM (u : Fin 25 → ℝ) : (Fin 25 → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ dotProduct u r
        map_add' := dotProduct_add u
        map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  have aemeasurable_dotProduct : ∀ u : Fin 25 → ℝ,
      AEMeasurable (fun r : Fin 25 → ℝ ↦ dotProduct u r) stdGaussianPi := fun u =>
    (dotProductCLM u).continuous.measurable.aemeasurable
  have stdGaussianPi_map_dotProduct : ∀ {u : Fin 25 → ℝ}, dotProduct u u = 1 →
      stdGaussianPi.map (fun r ↦ dotProduct u r) = gaussianReal 0 1 := fun {u} hu => by
    change stdGaussianPi.map (fun r ↦ dotProductCLM u r) = gaussianReal 0 1
    rw [(hasGaussianLaw_id_stdGaussianPi.map_fun (dotProductCLM u)).map_eq_gaussianReal]
    change gaussianReal (∫ r, dotProduct u r ∂stdGaussianPi)
        (Var[fun r : Fin 25 → ℝ ↦ dotProduct u r; stdGaussianPi]).toNNReal = gaussianReal 0 1
    have hmean : ∫ r, dotProduct u r ∂stdGaussianPi = 0 := by
      simp only [dotProduct]
      rw [integral_finsetSum _ fun k _ ↦
        ((memLp_two_coord_stdGaussianPi k).integrable one_le_two).const_mul (u k)]
      simp [integral_const_mul, integral_coord_stdGaussianPi]
    have hvar : Var[fun r : Fin 25 → ℝ ↦ dotProduct u r; stdGaussianPi] = 1 := by
      rw [← covariance_self (aemeasurable_dotProduct u), covariance_dotProduct_stdGaussianPi, hu]
    simp [hmean, hvar]
  have stdGaussianPi_map_dotProduct_pair : ∀ {e₁ e₂ : Fin 25 → ℝ},
      dotProduct e₁ e₁ = 1 → dotProduct e₂ e₂ = 1 → dotProduct e₁ e₂ = 0 →
      stdGaussianPi.map (fun r ↦ (dotProduct e₁ r, dotProduct e₂ r)) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := fun {e₁ e₂} he₁ he₂ horth => by
    have hgauss : HasGaussianLaw (fun r : Fin 25 → ℝ ↦ (dotProduct e₁ r, dotProduct e₂ r))
        stdGaussianPi :=
      hasGaussianLaw_id_stdGaussianPi.map_fun ((dotProductCLM e₁).prod (dotProductCLM e₂))
    have hcov : cov[fun r : Fin 25 → ℝ ↦ dotProduct e₁ r,
        fun r : Fin 25 → ℝ ↦ dotProduct e₂ r; stdGaussianPi] = 0 := by
      rw [covariance_dotProduct_stdGaussianPi, horth]
    rw [(indepFun_iff_map_prod_eq_prod_map_map (aemeasurable_dotProduct e₁)
      (aemeasurable_dotProduct e₂)).mp (hgauss.indepFun_of_covariance_eq_zero hcov),
      stdGaussianPi_map_dotProduct he₁, stdGaussianPi_map_dotProduct he₂]
  have inner_toLp_two : ∀ u v : Fin 25 → ℝ,
      ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = dotProduct u v := fun u v => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have norm_toLp_two_sq : ∀ u : Fin 25 → ℝ,
      ‖WithLp.toLp 2 u‖ ^ 2 = dotProduct u u := fun u => by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_two]
  have dotProduct_mem_Icc_of_unit : ∀ {u v : Fin 25 → ℝ},
      ‖WithLp.toLp 2 u‖ = 1 → ‖WithLp.toLp 2 v‖ = 1 →
      dotProduct u v ∈ Icc (-1 : ℝ) 1 := fun hu hv => abs_le.mp <| by
    rw [← inner_toLp_two]; exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hu, hv, mul_one])
  have integral_hyperplaneSign_mul_gaussian : ∀ {u v : Fin 25 → ℝ},
      ‖WithLp.toLp 2 u‖ = 1 → ‖WithLp.toLp 2 v‖ = 1 →
      ∫ r, hyperplaneSign (dotProduct u r) * hyperplaneSign (dotProduct v r) ∂stdGaussianPi =
        1 - (2 / Real.pi) * Real.arccos (dotProduct u v) := by
    intro u v hu hv
    have hu_dot : dotProduct u u = 1 := by rw [← norm_toLp_two_sq, hu, one_pow]
    have hmem : dotProduct u v ∈ Icc (-1 : ℝ) 1 := dotProduct_mem_Icc_of_unit hu hv
    rcases eq_or_lt_of_le hmem.2 with h1 | hlt1
    · have hdiff : ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, inner_toLp_two, hu, hv, h1]; ring
      have huv : u = v :=
        congr_arg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)))
      subst huv
      have hsq : ∀ t : ℝ, hyperplaneSign t * hyperplaneSign t = 1 := fun t => by
        rcases hyperplaneSign_mem_pair t with h | h <;> simp [h]
      simp [hsq, hu_dot]
    · rcases eq_or_lt_of_le hmem.1 with hm1 | hgt_m1
      · have hsum : ‖WithLp.toLp 2 u + WithLp.toLp 2 v‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, inner_toLp_two, hu, hv, ← hm1]; ring
        have hv_eq : v = -u := congr_arg WithLp.ofLp <| eq_neg_iff_add_eq_zero.mpr <| by
          rw [add_comm]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsum)
        rw [← hm1, hv_eq, Real.arccos_neg_one]; simp only [neg_dotProduct]
        have hf_meas : Measurable (fun x : ℝ ↦ hyperplaneSign x * hyperplaneSign (-x)) :=
          measurable_hyperplaneSign.mul (measurable_hyperplaneSign.comp measurable_neg)
        have hint := integral_map (aemeasurable_dotProduct u)
          hf_meas.aestronglyMeasurable (μ := stdGaussianPi)
        rw [stdGaussianPi_map_dotProduct hu_dot] at hint; rw [← hint]
        have hpi := integral_hyperplaneSign_mul_prod_gaussianReal
          (θ := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩
        simp only [Real.cos_pi, Real.sin_pi, zero_mul, add_zero, neg_one_mul] at hpi
        have hprod := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
          (fun x : ℝ ↦ hyperplaneSign x * hyperplaneSign (-x)) (fun _ : ℝ ↦ (1 : ℝ))
        simp only [mul_one, integral_const, probReal_univ, one_smul] at hprod
        exact hprod.symm.trans hpi
      · set c := dotProduct u v; set θ := Real.arccos c
        have hθ : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
        have hcos : Real.cos θ = c := Real.cos_arccos hmem.1 hmem.2
        have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith
        have hsin_pos : 0 < Real.sin θ := by rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr h1mc2
        let E₂ : EuclideanSpace ℝ (Fin 25) := (Real.sin θ)⁻¹ • (WithLp.toLp 2 v - c • WithLp.toLp 2 u)
        let e₂ : Fin 25 → ℝ := E₂.ofLp
        have horth : dotProduct u e₂ = 0 := by
          rw [← inner_toLp_two, show WithLp.toLp 2 e₂ = E₂ from rfl]
          simp [E₂, inner_toLp_two, hu_dot, show u ⬝ᵥ v = c from rfl]
        have he₂_dot : dotProduct e₂ e₂ = 1 := by
          rw [← norm_toLp_two_sq, show WithLp.toLp 2 e₂ = E₂ from rfl, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
            inner_smul_right, real_inner_comm, inner_toLp_two, hu, hv]
          have hsin_sq : Real.sin θ ^ 2 = 1 - c ^ 2 := by rw [Real.sin_arccos, Real.sq_sqrt h1mc2.le]
          rw [show dotProduct u v = c from rfl]; field_simp [hsin_pos.ne']
          linear_combination -hsin_sq
        have hv_decomp : ∀ r : Fin 25 → ℝ,
            dotProduct v r = Real.cos θ * dotProduct u r + Real.sin θ * dotProduct e₂ r := fun r ↦ by
          simp only [e₂, E₂, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [hcos]; field_simp [hsin_pos.ne']; ring
        simp_rw [hv_decomp]
        let F : ℝ × ℝ → ℝ := fun p ↦
          hyperplaneSign p.1 * hyperplaneSign (Real.cos θ * p.1 + Real.sin θ * p.2)
        have hF_meas : Measurable F := (measurable_hyperplaneSign.comp measurable_fst).mul
          (measurable_hyperplaneSign.comp
            ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
        have hint := integral_map
          ((aemeasurable_dotProduct u).prodMk (aemeasurable_dotProduct e₂))
          hF_meas.aestronglyMeasurable (μ := stdGaussianPi)
        rw [stdGaussianPi_map_dotProduct_pair hu_dot he₂_dot horth] at hint
        exact hint.symm.trans (integral_hyperplaneSign_mul_prod_gaussianReal hθ)
  -- The (10, -5, 1) embedding on Fin 25
  let vec (i k : Fin 25) : ℝ := if i = k then 10 else if G.Adj i k then -5 else 1
  let len (i : Fin 25) : ℝ := ‖WithLp.toLp 2 (vec i)‖
  let unitVec (i k : Fin 25) : ℝ := vec i k / len i
  have len_sq : ∀ i : Fin 25, len i ^ 2 = dotProduct (vec i) (vec i) :=
    fun i => norm_toLp_two_sq (vec i)
  have len_pos : ∀ i : Fin 25, 0 < len i := fun i => by
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg (fun w : EuclideanSpace ℝ (Fin 25) => w i) h
    change vec i i = 0 at he
    norm_num [vec] at he
  have normalized_dot : ∀ i j : Fin 25,
      dotProduct (unitVec i) (unitVec j) = dotProduct (vec i) (vec j) / (len i * len j) := by
    intro i j; simp only [dotProduct, unitVec, div_mul_div_comm, sum_div]
  have unit_len : ∀ i : Fin 25, ‖WithLp.toLp 2 (unitVec i)‖ = 1 := fun i => by
    have h : ‖WithLp.toLp 2 (unitVec i)‖ ^ 2 = 1 := by
      rw [norm_toLp_two_sq, normalized_dot, ← len_sq, sq,
        div_self (mul_pos (len_pos i) (len_pos i)).ne']
    nlinarith [norm_nonneg (WithLp.toLp 2 (unitVec i))]
  have vector_angle : ∀ {i j : Fin 25}, G.Adj i j →
      dotProduct (unitVec i) (unitVec j) ≤ -(1 / 2) := fun {i j} e => by
    have row (k : Fin 25) :
        4 * (vec i k * vec j k) + vec i k * vec i k + vec j k * vec j k =
        6 - (if i = k then 81 else 0) - (if j = k then 81 else 0) := by
      by_cases hi : i = k
      · subst k; norm_num [vec, e.symm, e.ne.symm]
      by_cases hj : j = k
      · subst k; norm_num [vec, e, e.ne]
      by_cases a : G.Adj i k
      · have b : ¬ G.Adj j k := fun h =>
          tri {i, j, k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e, a, h⟩)
        norm_num [vec, hi, hj, a, b]
      by_cases b : G.Adj j k <;> norm_num [vec, hi, hj, a, b]
    have s : 4 * dotProduct (vec i) (vec j) + len i ^ 2 + len j ^ 2 = -12 := by
      rw [len_sq, len_sq]
      simp only [dotProduct, mul_sum, ← sum_add_distrib, row]
      norm_num [sum_sub_distrib]
    rw [normalized_dot, div_le_iff₀ (mul_pos (len_pos i) (len_pos j))]
    nlinarith only [s, sq_nonneg (len i - len j)]
  have angular : ∀ {i j : Fin 25}, G.Adj i j →
      1 - 2 / Real.pi * Real.arccos (dotProduct (unitVec i) (unitVec j)) ≤ -(1 / 3) := fun e => by
    have h := Real.arccos_le_arccos (vector_angle e)
    have a : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three]
      exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
    rw [Real.arccos_neg, a] at h
    rw [div_mul_eq_mul_div]
    have hp := Real.pi_pos
    field_simp
    linarith only [h]
  let sgn (r : Fin 25 → ℝ) (i : Fin 25) : ℝ := hyperplaneSign (dotProduct (unitVec i) r)
  let col (r : Fin 25 → ℝ) (i : Fin 25) : Bool := decide (sgn r i = 1)
  let charge (i j : Fin 25) (r : Fin 25 → ℝ) : ℝ :=
    if G.Adj i j then (1 + sgn r i * sgn r j) / 2 else 0
  have charge_eq : ∀ i j r, charge i j r =
      if G.Adj i j ∧ col r i = col r j then (1 : ℝ) else 0 := fun i j r => by
    have pm (k : Fin 25) : sgn r k = 1 ∨ sgn r k = -1 := hyperplaneSign_mem_pair _
    by_cases e : G.Adj i j
    · rcases pm i with a | a <;> rcases pm j with b | b <;> norm_num [charge, col, e, a, b]
    · simp [charge, e]
  have sign_pair_integrable : ∀ i j : Fin 25,
      Integrable (fun r => sgn r i * sgn r j) stdGaussianPi := fun i j =>
    Integrable.of_bound
      ((measurable_hyperplaneSign.comp (dotProductCLM (unitVec i)).continuous.measurable).mul
        (measurable_hyperplaneSign.comp
          (dotProductCLM (unitVec j)).continuous.measurable)).aestronglyMeasurable 1
      (ae_of_all _ fun r => by simp [sgn, abs_hyperplaneSign])
  have charge_integrable : ∀ i j : Fin 25, Integrable (charge i j) stdGaussianPi := fun i j => by
    by_cases e : G.Adj i j
    · simp only [charge, e, if_true]
      exact ((integrable_const (1 : ℝ)).add (sign_pair_integrable i j)).div_const 2
    · simp [charge, e]
  have charge_bound : ∀ i j : Fin 25,
      (∫ r, charge i j r ∂stdGaussianPi) ≤ (if G.Adj i j then (1 : ℝ) else 0) / 3 := fun i j => by
    by_cases e : G.Adj i j
    · simp only [charge, e, if_true]
      rw [integral_div, integral_add (integrable_const _) (sign_pair_integrable i j)]
      have h := integral_hyperplaneSign_mul_gaussian (unit_len i) (unit_len j)
      simp only [integral_const, probReal_univ, one_smul, sgn, h]
      linarith only [angular e]
    · simp [charge, e]
  let F (r : Fin 25 → ℝ) : ℝ := ∑ i, ∑ j, charge i j r
  have hrow : ∀ i : Fin 25, Integrable (fun r => ∑ j, charge i j r) stdGaussianPi := fun i =>
    integrable_finsetSum _ fun j _ => charge_integrable i j
  have hF : Integrable F stdGaussianPi := integrable_finsetSum _ fun i _ => hrow i
  have upper : (∫ r, F r ∂stdGaussianPi) ≤ 154 / 3 := by
    have D : (∑ i, ∑ j, if G.Adj i j then (1 : ℝ) else 0) ≤ 154 := by exact_mod_cast size
    refine le_trans ?_ (div_le_div_of_nonneg_right D (by norm_num : (0 : ℝ) ≤ 3))
    change (∫ r, ∑ i, ∑ j, charge i j r ∂stdGaussianPi) ≤ _
    rw [integral_finsetSum _ (fun i _ => hrow i), sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => charge_integrable i j), sum_div]
    exact sum_le_sum fun j _ => charge_bound i j
  by_contra! h
  have lower : ∀ r : Fin 25 → ℝ, 52 ≤ F r := fun r => by
    have b : 50 < (∑ i, ∑ j, if G.Adj i j ∧ col r i = col r j then (1 : ℕ) else 0) := h (col r)
    obtain ⟨t, ht⟩ := mono_even G (col r)
    have bound : 52 ≤ (∑ i, ∑ j, if G.Adj i j ∧ col r i = col r j then (1 : ℕ) else 0) := by
      omega
    simp only [F, charge_eq]
    exact_mod_cast bound
  have low : (52 : ℝ) ≤ ∫ r, F r ∂stdGaussianPi := by
    have hconst : ∫ _r : Fin 25 → ℝ, (52 : ℝ) ∂stdGaussianPi = 52 := by
      simp [stdGaussianPi]
    rw [← hconst]
    exact integral_mono (integrable_const _) hF lower
  linarith only [low, upper]

end HyperplaneRounding

/- ## 4. 2-Apex `C5` closure (`two_apex_c5`, `c5_A_card_le_22`, `c5_deg_sum_le_47`) -/

section TwoApex
open SimpleGraph

private lemma fin5_sum_eq (f : Fin 5 → ℕ) :
    (∑ i : Fin 5, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_five]

private lemma txm_le_five {t : Fin 5 → ℕ} (hsum : ∑ i, t i ≤ 11) (i : Fin 5) :
    min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) ≤ 5 := by
  have h : t i + t (i + 1) + t (i + 3) + (t (i + 2) + t (i + 4)) = ∑ j : Fin 5, t j := by
    have : (∑ j : Fin 5, t j) = ∑ j : Fin 5, t (i + j) :=
      (Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)).symm
    rw [this, Fin.sum_univ_five]
    simp [add_assoc]
    omega
  omega

private lemma two_apex_shift {a t u add : Fin 5 → ℕ} (s : Fin 5)
    (h : ∃ i : Fin 5,
      a (s + i) * a (s + (i + 1)) + add (s + i) ≤
        25 + max (t (s + i) * t (s + (i + 1))) (u (s + i) * u (s + (i + 1)))) :
    ∃ i : Fin 5,
      a i * a (i + 1) + add i ≤ 25 + max (t i * t (i + 1)) (u i * u (i + 1)) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨s + i, ?_⟩
  simpa [add_assoc] using hi

private lemma single_shift {a t : Fin 5 → ℕ} (s : Fin 5)
    (h : ∃ i : Fin 5,
      a (s + i) * a (s + (i + 1)) + min (t (s + i) + t (s + (i + 1)) + t (s + (i + 3))) (t (s + (i + 2)) + t (s + (i + 4))) ≤
        20 + t (s + i) * t (s + (i + 1))) :
    ∃ i : Fin 5, a i * a (i + 1) + min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) ≤ 20 + t i * t (i + 1) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨s + i, ?_⟩
  simpa [add_assoc] using hi

private lemma fin5_11 : (1 : Fin 5) + 1 = 2 := by decide
private lemma fin5_21 : (2 : Fin 5) + 1 = 3 := by decide
private lemma fin5_31 : (3 : Fin 5) + 1 = 4 := by decide
private lemma fin5_41 : (4 : Fin 5) + 1 = 0 := by decide
private lemma fin5_22 : (2 : Fin 5) + 2 = 4 := by decide
private lemma fin5_23 : (2 : Fin 5) + 3 = 0 := by decide
private lemma fin5_24 : (2 : Fin 5) + 4 = 1 := by decide
private lemma fin5_12 : (1 : Fin 5) + 2 = 3 := by decide
private lemma fin5_13 : (1 : Fin 5) + 3 = 4 := by decide
private lemma fin5_14 : (1 : Fin 5) + 4 = 0 := by decide
private lemma fin5_32 : (3 : Fin 5) + 2 = 0 := by decide
private lemma fin5_33 : (3 : Fin 5) + 3 = 1 := by decide
private lemma fin5_34 : (3 : Fin 5) + 4 = 2 := by decide
private lemma fin5_42 : (4 : Fin 5) + 2 = 1 := by decide
private lemma fin5_43 : (4 : Fin 5) + 3 = 2 := by decide
private lemma fin5_44 : (4 : Fin 5) + 4 = 3 := by decide

private lemma txm_0 (t : Fin 5 → ℕ) : min (t 0 + t (0 + 1) + t (0 + 3)) (t (0 + 2) + t (0 + 4)) = min (t 0 + t 1 + t 3) (t 2 + t 4) := by
  simp
private lemma txm_1 (t : Fin 5 → ℕ) : min (t 1 + t (1 + 1) + t (1 + 3)) (t (1 + 2) + t (1 + 4)) = min (t 1 + t 2 + t 4) (t 3 + t 0) := by
  simp [fin5_11, fin5_12, fin5_13, fin5_14]
private lemma txm_2 (t : Fin 5 → ℕ) : min (t 2 + t (2 + 1) + t (2 + 3)) (t (2 + 2) + t (2 + 4)) = min (t 2 + t 3 + t 0) (t 4 + t 1) := by
  simp [fin5_21, fin5_22, fin5_23, fin5_24]
private lemma txm_3 (t : Fin 5 → ℕ) : min (t 3 + t (3 + 1) + t (3 + 3)) (t (3 + 2) + t (3 + 4)) = min (t 3 + t 4 + t 1) (t 0 + t 2) := by
  simp [fin5_31, fin5_32, fin5_33, fin5_34]
private lemma txm_4 (t : Fin 5 → ℕ) : min (t 4 + t (4 + 1) + t (4 + 3)) (t (4 + 2) + t (4 + 4)) = min (t 4 + t 0 + t 2) (t 1 + t 3) := by
  simp [fin5_41, fin5_42, fin5_43, fin5_44]

private lemma sum_shift (f : Fin 5 → ℕ) (s : Fin 5) :
    (∑ i : Fin 5, f (s + i)) = ∑ i : Fin 5, f i :=
  Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun _ => rfl)

/- ## Section 2: Classification of partitions of `23` with `min a_i * a_{i+1} ≥ 16` -/

private lemma classify_23_ge16 (a : Fin 5 → ℕ) (hsum : ∑ i, a i = 23)
    (hge : ∀ i : Fin 5, 16 ≤ a i * a (i + 1)) :
    ∃ s : Fin 5,
      (a (s + 0) = 4 ∧ a (s + 1) = 4 ∧ a (s + 2) = 6 ∧ a (s + 3) = 3 ∧ a (s + 4) = 6) ∨
      (a (s + 0) = 4 ∧ a (s + 1) = 4 ∧ a (s + 2) = 4 ∧ a (s + 3) = 4 ∧ a (s + 4) = 7) ∨
      (a (s + 0) = 4 ∧ a (s + 1) = 4 ∧ a (s + 2) = 4 ∧ a (s + 3) = 5 ∧ a (s + 4) = 6) ∨
      (a (s + 0) = 4 ∧ a (s + 1) = 4 ∧ a (s + 2) = 4 ∧ a (s + 3) = 6 ∧ a (s + 4) = 5) ∨
      (a (s + 0) = 4 ∧ a (s + 1) = 4 ∧ a (s + 2) = 5 ∧ a (s + 3) = 4 ∧ a (s + 4) = 6) ∨
      (a (s + 0) = 4 ∧ a (s + 1) = 4 ∧ a (s + 2) = 6 ∧ a (s + 3) = 4 ∧ a (s + 4) = 5) ∨
      (a (s + 0) = 4 ∧ a (s + 1) = 4 ∧ a (s + 2) = 5 ∧ a (s + 3) = 5 ∧ a (s + 4) = 5) ∨
      (a (s + 0) = 4 ∧ a (s + 1) = 5 ∧ a (s + 2) = 4 ∧ a (s + 3) = 5 ∧ a (s + 4) = 5) := by
  have hge3 : ∀ i : Fin 5, 3 ≤ a i := by
    intro i
    by_contra hlt
    have hi : a i ≤ 2 := by omega
    have h0 : 16 ≤ a i * a (i + 1) := hge i
    have h4 : 16 ≤ a (i + 4) * a i := by
      have := hge (i + 4); rwa [add_assoc, fin5_41, add_zero] at this
    have hs : a i + a (i + 1) + a (i + 2) + a (i + 3) + a (i + 4) = 23 := by
      rw [← hsum, ← sum_shift a i, Fin.sum_univ_five]; simp [add_assoc]
    have h2 := hge (i + 2); rw [add_assoc, fin5_21] at h2
    rcases (show a i = 0 ∨ a i = 1 ∨ a i = 2 by omega) with h | h | h
    · rw [h, zero_mul] at h0; omega
    · rw [h, one_mul] at h0; rw [h, mul_one] at h4; omega
    · have ha1 : 8 ≤ a (i + 1) := by rw [h] at h0; omega
      have ha4 : 8 ≤ a (i + 4) := by rw [h] at h4; omega
      have h23 : a (i + 2) + a (i + 3) ≤ 5 := by omega
      have : a (i + 2) * a (i + 3) ≤ 6 := by nlinarith
      omega
  by_cases h3 : ∃ i : Fin 5, a i = 3
  · obtain ⟨i, hi⟩ := h3
    have hs : a i + a (i + 1) + a (i + 2) + a (i + 3) + a (i + 4) = 23 := by
      rw [← hsum, ← sum_shift a i, Fin.sum_univ_five]; simp [add_assoc]
    have h0 := hge i
    have h2 := hge (i + 2); rw [add_assoc, fin5_21] at h2
    have h4 := hge (i + 4); rw [add_assoc, fin5_41, add_zero] at h4
    have h_next : 6 ≤ a (i + 1) := by rw [hi] at h0; omega
    have h_prev : 6 ≤ a (i + 4) := by rw [hi] at h4; omega
    have h_sum23 : a (i + 2) + a (i + 3) ≤ 8 := by omega
    have h23_eq : a (i + 2) = 4 ∧ a (i + 3) = 4 := by
      have hlo2 : 3 ≤ a (i + 2) := hge3 (i + 2)
      have hlo3 : 3 ≤ a (i + 3) := hge3 (i + 3)
      rcases (show a (i + 2) = 3 ∨ a (i + 2) = 4 ∨ a (i + 2) = 5 by omega) with k | k | k <;>
        rw [k] at h2 h_sum23 <;> omega
    refine ⟨i + 2, Or.inl ?_⟩
    simp only [add_assoc, add_zero, fin5_21, fin5_22, fin5_23, fin5_24]
    exact ⟨h23_eq.1, h23_eq.2, by omega, hi, by omega⟩
  · push Not at h3
    have hge4 : ∀ i : Fin 5, 4 ≤ a i := fun i => by have := hge3 i; have := h3 i; omega
    have h0 := hge4 0; have h1 := hge4 1; have h2 := hge4 2; have h3' := hge4 3; have h4 := hge4 4
    have hs : a 0 + a 1 + a 2 + a 3 + a 4 = 23 := by simpa [Fin.sum_univ_five] using hsum
    set b0 := a 0 - 4; set b1 := a 1 - 4; set b2 := a 2 - 4; set b3 := a 3 - 4; set b4 := a 4 - 4
    have hb : b0 + b1 + b2 + b3 + b4 = 3 := by omega
    by_cases h3m : b0 = 3 ∨ b1 = 3 ∨ b2 = 3 ∨ b3 = 3 ∨ b4 = 3
    · rcases h3m with h | h | h | h | h
      · refine ⟨1, Or.inr (Or.inl ?_)⟩; simp only [add_zero, fin5_11, fin5_12, fin5_13, fin5_14]; omega
      · refine ⟨2, Or.inr (Or.inl ?_)⟩; simp only [add_zero, fin5_21, fin5_22, fin5_23, fin5_24]; omega
      · refine ⟨3, Or.inr (Or.inl ?_)⟩; simp only [add_zero, fin5_31, fin5_32, fin5_33, fin5_34]; omega
      · refine ⟨4, Or.inr (Or.inl ?_)⟩; simp only [add_zero, fin5_41, fin5_42, fin5_43, fin5_44]; omega
      · refine ⟨0, Or.inr (Or.inl ?_)⟩; simp only [zero_add]; omega
    · by_cases h2m : b0 = 2 ∨ b1 = 2 ∨ b2 = 2 ∨ b3 = 2 ∨ b4 = 2
      · push Not at h3m
        rcases h2m with h | h | h | h | h
        · rcases (show b1 = 1 ∨ b2 = 1 ∨ b3 = 1 ∨ b4 = 1 by omega) with k | k | k | k
          · refine ⟨2, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩; simp only [add_zero, fin5_21, fin5_22, fin5_23, fin5_24]; omega
          · refine ⟨3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩; simp only [add_zero, fin5_31, fin5_32, fin5_33, fin5_34]; omega
          · refine ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩; simp only [add_zero, fin5_11, fin5_12, fin5_13, fin5_14]; omega
          · refine ⟨1, Or.inr (Or.inr (Or.inl ?_))⟩; simp only [add_zero, fin5_11, fin5_12, fin5_13, fin5_14]; omega
        · rcases (show b0 = 1 ∨ b2 = 1 ∨ b3 = 1 ∨ b4 = 1 by omega) with k | k | k | k
          · refine ⟨2, Or.inr (Or.inr (Or.inl ?_))⟩; simp only [add_zero, fin5_21, fin5_22, fin5_23, fin5_24]; omega
          · refine ⟨3, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩; simp only [add_zero, fin5_31, fin5_32, fin5_33, fin5_34]; omega
          · refine ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩; simp only [add_zero, fin5_41, fin5_42, fin5_43, fin5_44]; omega
          · refine ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩; simp only [add_zero, fin5_21, fin5_22, fin5_23, fin5_24]; omega
        · rcases (show b0 = 1 ∨ b1 = 1 ∨ b3 = 1 ∨ b4 = 1 by omega) with k | k | k | k
          · refine ⟨3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩; simp only [add_zero, fin5_31, fin5_32, fin5_33, fin5_34]; omega
          · refine ⟨3, Or.inr (Or.inr (Or.inl ?_))⟩; simp only [add_zero, fin5_31, fin5_32, fin5_33, fin5_34]; omega
          · refine ⟨4, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩; simp only [add_zero, fin5_41, fin5_42, fin5_43, fin5_44]; omega
          · refine ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩; simp only [zero_add]; omega
        · rcases (show b0 = 1 ∨ b1 = 1 ∨ b2 = 1 ∨ b4 = 1 by omega) with k | k | k | k
          · refine ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩; simp only [add_zero, fin5_11, fin5_12, fin5_13, fin5_14]; omega
          · refine ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩; simp only [add_zero, fin5_41, fin5_42, fin5_43, fin5_44]; omega
          · refine ⟨4, Or.inr (Or.inr (Or.inl ?_))⟩; simp only [add_zero, fin5_41, fin5_42, fin5_43, fin5_44]; omega
          · refine ⟨0, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩; simp only [zero_add]; omega
        · rcases (show b0 = 1 ∨ b1 = 1 ∨ b2 = 1 ∨ b3 = 1 by omega) with k | k | k | k
          · refine ⟨1, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩; simp only [add_zero, fin5_11, fin5_12, fin5_13, fin5_14]; omega
          · refine ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩; simp only [add_zero, fin5_21, fin5_22, fin5_23, fin5_24]; omega
          · refine ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩; simp only [zero_add]; omega
          · refine ⟨0, Or.inr (Or.inr (Or.inl ?_))⟩; simp only [zero_add]; omega
      · push Not at h3m h2m
        have hle1 : b0 ≤ 1 ∧ b1 ≤ 1 ∧ b2 ≤ 1 ∧ b3 ≤ 1 ∧ b4 ≤ 1 := by omega
        by_cases z0 : b0 = 0
        · by_cases z1 : b1 = 0
          · refine ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))⟩; simp only [zero_add]; omega
          · by_cases z2 : b2 = 0
            · refine ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))⟩; simp only [zero_add]; omega
            · by_cases z3 : b3 = 0
              · refine ⟨3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))⟩; simp only [add_zero, fin5_31, fin5_32, fin5_33, fin5_34]; omega
              · refine ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))⟩; simp only [add_zero, fin5_41, fin5_42, fin5_43, fin5_44]; omega
        · by_cases z1 : b1 = 0
          · by_cases z2 : b2 = 0
            · refine ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))⟩; simp only [add_zero, fin5_11, fin5_12, fin5_13, fin5_14]; omega
            · by_cases z3 : b3 = 0
              · refine ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))⟩; simp only [add_zero, fin5_11, fin5_12, fin5_13, fin5_14]; omega
              · refine ⟨4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))⟩; simp only [add_zero, fin5_41, fin5_42, fin5_43, fin5_44]; omega
          · by_cases z2 : b2 = 0
            · by_cases z3 : b3 = 0
              · refine ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))⟩; simp only [add_zero, fin5_21, fin5_22, fin5_23, fin5_24]; omega
              · refine ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))⟩; simp only [add_zero, fin5_21, fin5_22, fin5_23, fin5_24]; omega
            · refine ⟨3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))⟩; simp only [add_zero, fin5_31, fin5_32, fin5_33, fin5_34]; omega

/- ## Section 3: Single-vector bound for the 7 canonical `min = 16` partitions -/

private lemma single_16_zero0_arith (a1 a2 a3 a4 x1 x2 x3 x4 : ℕ)
    (h1 : x1 ≤ a1) (h2 : x2 ≤ a2) (h3 : x3 ≤ a3) (h4 : x4 ≤ a4)
    (hsum : x1 + x2 + x3 + x4 ≤ 11)
    (hp1 : 5 ≤ x1 + x3) (hp2 : 5 ≤ x2 + x4)
    (hcase :
      (a1 = 4 ∧ a2 = 6 ∧ a3 = 3 ∧ a4 = 6) ∨
      (a1 = 4 ∧ a2 = 4 ∧ a3 = 4 ∧ a4 = 7) ∨
      (a1 = 4 ∧ a2 = 4 ∧ a3 = 5 ∧ a4 = 6) ∨
      (a1 = 4 ∧ a2 = 4 ∧ a3 = 6 ∧ a4 = 5) ∨
      (a1 = 4 ∧ a2 = 5 ∧ a3 = 4 ∧ a4 = 6) ∨
      (a1 = 4 ∧ a2 = 6 ∧ a3 = 4 ∧ a4 = 5) ∨
      (a1 = 4 ∧ a2 = 5 ∧ a3 = 5 ∧ a4 = 5)) :
    (a1 * a2 + min (x1 + x2 + x4) x3 ≤ 20 + x1 * x2) ∨
    (a2 * a3 + min (x2 + x3) (x4 + x1) ≤ 20 + x2 * x3) ∨
    (a3 * a4 + min (x3 + x4 + x1) x2 ≤ 20 + x3 * x4) := by
  by_contra h
  push Not at h
  obtain ⟨f1, f2, f3⟩ := h
  have g1 : 21 + x1 * x2 ≤ a1 * a2 + x3 := by
    have := Nat.add_le_add_left (min_le_right (x1 + x2 + x4) x3) (a1 * a2); omega
  have g2a : 21 + x2 * x3 ≤ a2 * a3 + x2 + x3 := by
    have := Nat.add_le_add_left (min_le_left (x2 + x3) (x4 + x1)) (a2 * a3); omega
  have g2b : 21 + x2 * x3 ≤ a2 * a3 + x4 + x1 := by
    have := Nat.add_le_add_left (min_le_right (x2 + x3) (x4 + x1)) (a2 * a3); omega
  have g3 : 21 + x3 * x4 ≤ a3 * a4 + x2 := by
    have := Nat.add_le_add_left (min_le_right (x3 + x4 + x1) x2) (a3 * a4); omega
  clear f1 f2 f3
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · change 21 + x1 * x2 ≤ 24 + x3 at g1
    change 21 + x2 * x3 ≤ 18 + x2 + x3 at g2a
    change 21 + x3 * x4 ≤ 18 + x2 at g3
    rcases (show x3 = 1 ∨ x3 = 2 ∨ x3 = 3 by omega) with rfl | rfl | rfl <;>
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 2 ∨ x2 = 3 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · change 21 + x1 * x2 ≤ 16 + x3 at g1
    omega
  · change 21 + x1 * x2 ≤ 16 + x3 at g1
    change 21 + x2 * x3 ≤ 20 + x2 + x3 at g2a
    have hx3 : x3 = 5 := by omega
    rw [hx3] at g1 g2a g3 hsum
    have hmul : x1 * x2 = 0 := by omega
    rcases Nat.mul_eq_zero.mp hmul with hx1z | hx2z
    · rw [hx1z] at g1 hsum hp1; omega
    · rw [hx2z] at g1 g2a g2b g3 hsum hp2
      have hx4 : 5 ≤ x4 := by omega
      omega
  · change 21 + x1 * x2 ≤ 16 + x3 at g1
    change 21 + x2 * x3 ≤ 24 + x2 + x3 at g2a
    change 21 + x3 * x4 ≤ 30 + x2 at g3
    rcases (show x3 = 5 ∨ x3 = 6 by omega) with rfl | rfl <;>
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 2 ∨ x2 = 3 ∨ x2 = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> omega
  · change 21 + x1 * x2 ≤ 20 + x3 at g1
    change 21 + x2 * x3 ≤ 20 + x2 + x3 at g2a
    change 21 + x3 * x4 ≤ 24 + x2 at g3
    rcases (show x3 = 1 ∨ x3 = 2 ∨ x3 = 3 ∨ x3 = 4 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 2 ∨ x2 = 3 ∨ x2 = 4 ∨ x2 = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · change 21 + x1 * x2 ≤ 24 + x3 at g1
    change 21 + x2 * x3 ≤ 24 + x2 + x3 at g2a
    change 21 + x3 * x4 ≤ 20 + x2 at g3
    rcases (show x3 = 1 ∨ x3 = 2 ∨ x3 = 3 ∨ x3 = 4 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 2 ∨ x2 = 3 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · change 21 + x1 * x2 ≤ 20 + x3 at g1
    change 21 + x2 * x3 ≤ 25 + x2 + x3 at g2a
    change 21 + x3 * x4 ≤ 25 + x2 at g3
    rcases (show x3 = 1 ∨ x3 = 2 ∨ x3 = 3 ∨ x3 = 4 ∨ x3 = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 2 ∨ x2 = 3 ∨ x2 = 4 ∨ x2 = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma single_16_zero1_arith (a2 a3 a4 x0 x2 x3 x4 : ℕ)
    (h0 : x0 ≤ 4) (h2 : x2 ≤ a2) (h3 : x3 ≤ a3) (h4 : x4 ≤ a4)
    (hsum : x0 + x2 + x3 + x4 ≤ 11)
    (hp1 : 5 ≤ x0 + x3) (hp2 : 5 ≤ x2 + x4)
    (hcase :
      (a2 = 6 ∧ a3 = 3 ∧ a4 = 6) ∨
      (a2 = 4 ∧ a3 = 4 ∧ a4 = 7) ∨
      (a2 = 4 ∧ a3 = 5 ∧ a4 = 6) ∨
      (a2 = 4 ∧ a3 = 6 ∧ a4 = 5) ∨
      (a2 = 5 ∧ a3 = 4 ∧ a4 = 6) ∨
      (a2 = 6 ∧ a3 = 4 ∧ a4 = 5) ∨
      (a2 = 5 ∧ a3 = 5 ∧ a4 = 5)) :
    (a2 * a3 + min (x2 + x3 + x0) x4 ≤ 20 + x2 * x3) ∨
    (a3 * a4 + min (x3 + x4) (x0 + x2) ≤ 20 + x3 * x4) ∨
    (a4 * 4 + min (x4 + x0 + x2) x3 ≤ 20 + x4 * x0) := by
  by_contra h
  push Not at h
  obtain ⟨f2, f3, f4⟩ := h
  have g2 : 21 + x2 * x3 ≤ a2 * a3 + x4 := by
    have := Nat.add_le_add_left (min_le_right (x2 + x3 + x0) x4) (a2 * a3); omega
  have g3a : 21 + x3 * x4 ≤ a3 * a4 + x3 + x4 := by
    have := Nat.add_le_add_left (min_le_left (x3 + x4) (x0 + x2)) (a3 * a4); omega
  have g3b : 21 + x3 * x4 ≤ a3 * a4 + x0 + x2 := by
    have := Nat.add_le_add_left (min_le_right (x3 + x4) (x0 + x2)) (a3 * a4); omega
  have g4 : 21 + x4 * x0 ≤ a4 * 4 + x3 := by
    have := Nat.add_le_add_left (min_le_right (x4 + x0 + x2) x3) (a4 * 4); omega
  clear f2 f3 f4
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · change 21 + x2 * x3 ≤ 18 + x4 at g2
    change 21 + x3 * x4 ≤ 18 + x3 + x4 at g3a
    change 21 + x4 * x0 ≤ 24 + x3 at g4
    rcases (show x3 = 1 ∨ x3 = 2 ∨ x3 = 3 by omega) with rfl | rfl | rfl <;>
    rcases (show x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 ∨ x4 = 5 ∨ x4 = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · change 21 + x2 * x3 ≤ 16 + x4 at g2
    change 21 + x3 * x4 ≤ 28 + x3 + x4 at g3a
    change 21 + x3 * x4 ≤ 28 + x0 + x2 at g3b
    change 21 + x4 * x0 ≤ 28 + x3 at g4
    rcases (show x3 = 1 ∨ x3 = 2 ∨ x3 = 3 ∨ x3 = 4 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · change 21 + x2 * x3 ≤ 20 + x4 at g2
    change 21 + x3 * x4 ≤ 30 + x3 + x4 at g3a
    change 21 + x4 * x0 ≤ 24 + x3 at g4
    rcases (show x3 = 1 ∨ x3 = 2 ∨ x3 = 3 ∨ x3 = 4 ∨ x3 = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
    rcases (show x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 ∨ x4 = 5 ∨ x4 = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · change 21 + x2 * x3 ≤ 24 + x4 at g2
    change 21 + x3 * x4 ≤ 30 + x3 + x4 at g3a
    change 21 + x4 * x0 ≤ 20 + x3 at g4
    rcases (show x3 = 1 ∨ x3 = 2 ∨ x3 = 3 ∨ x3 = 4 ∨ x3 = 5 ∨ x3 = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 ∨ x4 = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · change 21 + x2 * x3 ≤ 20 + x4 at g2
    change 21 + x3 * x4 ≤ 24 + x3 + x4 at g3a
    change 21 + x4 * x0 ≤ 24 + x3 at g4
    rcases (show x3 = 1 ∨ x3 = 2 ∨ x3 = 3 ∨ x3 = 4 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 ∨ x4 = 5 ∨ x4 = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · change 21 + x2 * x3 ≤ 24 + x4 at g2
    change 21 + x3 * x4 ≤ 20 + x3 + x4 at g3a
    change 21 + x4 * x0 ≤ 20 + x3 at g4
    rcases (show x3 = 1 ∨ x3 = 2 ∨ x3 = 3 ∨ x3 = 4 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 ∨ x4 = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · change 21 + x2 * x3 ≤ 25 + x4 at g2
    change 21 + x3 * x4 ≤ 25 + x3 + x4 at g3a
    change 21 + x4 * x0 ≤ 20 + x3 at g4
    rcases (show x3 = 1 ∨ x3 = 2 ∨ x3 = 3 ∨ x3 = 4 ∨ x3 = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
    rcases (show x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 4 ∨ x4 = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma single_16 (a t : Fin 5 → ℕ)
    (ht : ∀ i, t i ≤ a i) (hsum : ∑ i, t i ≤ 11)
    (hcase :
      (a 0 = 4 ∧ a 1 = 4 ∧ a 2 = 6 ∧ a 3 = 3 ∧ a 4 = 6) ∨
      (a 0 = 4 ∧ a 1 = 4 ∧ a 2 = 4 ∧ a 3 = 4 ∧ a 4 = 7) ∨
      (a 0 = 4 ∧ a 1 = 4 ∧ a 2 = 4 ∧ a 3 = 5 ∧ a 4 = 6) ∨
      (a 0 = 4 ∧ a 1 = 4 ∧ a 2 = 4 ∧ a 3 = 6 ∧ a 4 = 5) ∨
      (a 0 = 4 ∧ a 1 = 4 ∧ a 2 = 5 ∧ a 3 = 4 ∧ a 4 = 6) ∨
      (a 0 = 4 ∧ a 1 = 4 ∧ a 2 = 6 ∧ a 3 = 4 ∧ a 4 = 5) ∨
      (a 0 = 4 ∧ a 1 = 4 ∧ a 2 = 5 ∧ a 3 = 5 ∧ a 4 = 5)) :
    ∃ i : Fin 5, a i * a (i + 1) + min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) ≤ 20 + t i * t (i + 1) := by
  have ha01 : a 0 = 4 ∧ a 1 = 4 := by rcases hcase with h | h | h | h | h | h | h <;> exact ⟨h.1, h.2.1⟩
  have hcase' :
      (a 1 = 4 ∧ a 2 = 6 ∧ a 3 = 3 ∧ a 4 = 6) ∨
      (a 1 = 4 ∧ a 2 = 4 ∧ a 3 = 4 ∧ a 4 = 7) ∨
      (a 1 = 4 ∧ a 2 = 4 ∧ a 3 = 5 ∧ a 4 = 6) ∨
      (a 1 = 4 ∧ a 2 = 4 ∧ a 3 = 6 ∧ a 4 = 5) ∨
      (a 1 = 4 ∧ a 2 = 5 ∧ a 3 = 4 ∧ a 4 = 6) ∨
      (a 1 = 4 ∧ a 2 = 6 ∧ a 3 = 4 ∧ a 4 = 5) ∨
      (a 1 = 4 ∧ a 2 = 5 ∧ a 3 = 5 ∧ a 4 = 5) := by
    rcases hcase with h | h | h | h | h | h | h
    · exact Or.inl ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · exact Or.inr (Or.inl ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)))))
  have hcase0 :
      (a 2 = 6 ∧ a 3 = 3 ∧ a 4 = 6) ∨
      (a 2 = 4 ∧ a 3 = 4 ∧ a 4 = 7) ∨
      (a 2 = 4 ∧ a 3 = 5 ∧ a 4 = 6) ∨
      (a 2 = 4 ∧ a 3 = 6 ∧ a 4 = 5) ∨
      (a 2 = 5 ∧ a 3 = 4 ∧ a 4 = 6) ∨
      (a 2 = 6 ∧ a 3 = 4 ∧ a 4 = 5) ∨
      (a 2 = 5 ∧ a 3 = 5 ∧ a 4 = 5) := by
    rcases hcase with h | h | h | h | h | h | h
    · exact Or.inl ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · exact Or.inr (Or.inl ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)))))
  have hs : t 0 + t 1 + t 2 + t 3 + t 4 ≤ 11 := by simpa [Fin.sum_univ_five] using hsum
  by_cases h0ok : a 0 * a 1 + min (t 0 + t (0 + 1) + t (0 + 3)) (t (0 + 2) + t (0 + 4)) ≤ 20 + t 0 * t 1
  · exact ⟨0, by simpa using h0ok⟩
  · have htxm0 := txm_le_five hsum 0
    have h16 : a 0 * a 1 = 16 := by rw [ha01.1, ha01.2]
    have h0eq : t 0 * t 1 = 0 := by omega
    have hge5 : 5 ≤ min (t 0 + t (0 + 1) + t (0 + 3)) (t (0 + 2) + t (0 + 4)) := by omega
    rw [txm_0] at hge5
    have hp1 : 5 ≤ t 0 + t 1 + t 3 := le_trans hge5 (min_le_left _ _)
    have hp2 : 5 ≤ t 2 + t 4 := le_trans hge5 (min_le_right _ _)
    rcases Nat.mul_eq_zero.mp h0eq with ht0 | ht1
    · rcases single_16_zero0_arith (a 1) (a 2) (a 3) (a 4) (t 1) (t 2) (t 3) (t 4)
          (ht 1) (ht 2) (ht 3) (ht 4) (by omega) (by omega) hp2 hcase' with r | r | r
      · exact ⟨1, by rw [txm_1, fin5_11, ht0, add_zero]; exact r⟩
      · exact ⟨2, by rw [txm_2, fin5_21, ht0, add_zero]; exact r⟩
      · exact ⟨3, by rw [txm_3, fin5_31, ht0, zero_add]; exact r⟩
    · rcases single_16_zero1_arith (a 2) (a 3) (a 4) (t 0) (t 2) (t 3) (t 4)
          (by have := ht 0; omega) (ht 2) (ht 3) (ht 4) (by omega) (by omega) hp2 hcase0 with r | r | r
      · exact ⟨2, by rw [txm_2, fin5_21, ht1, add_zero]; exact r⟩
      · exact ⟨3, by rw [txm_3, fin5_31, ht1, add_zero]; exact r⟩
      · exact ⟨4, by rw [txm_4, fin5_41, ha01.1, ht1, zero_add]; exact r⟩

/- ## Section 4: The single exceptional partition `(4, 5, 4, 5, 5)` -/

/-- Classification of `bad_t` for `(4, 5, 4, 5, 5)`: note `f3` is
`21 + t3*t4 ≤ 25 + txm(3)` (i.e. `t3*t4 ≤ 4 + txm(3)`). -/
private lemma bad_45455_classify' (t : Fin 5 → ℕ)
    (ht0 : t 0 ≤ 4) (ht1 : t 1 ≤ 5) (ht2 : t 2 ≤ 4) (ht3 : t 3 ≤ 5) (ht4 : t 4 ≤ 5)
    (hsum : t 0 + t 1 + t 2 + t 3 + t 4 ≤ 11)
    (f0 : 21 + t 0 * t 1 ≤ 20 + min (t 0 + t 1 + t 3) (t 2 + t 4))
    (f1 : 21 + t 1 * t 2 ≤ 20 + min (t 1 + t 2 + t 4) (t 3 + t 0))
    (f2 : 21 + t 2 * t 3 ≤ 20 + min (t 2 + t 3 + t 0) (t 4 + t 1))
    (f3 : 21 + t 3 * t 4 ≤ 25 + min (t 3 + t 4 + t 1) (t 0 + t 2))
    (f4 : 21 + t 4 * t 0 ≤ 20 + min (t 4 + t 0 + t 2) (t 1 + t 3)) :
    (t 0 = 0 ∧ t 2 = 0 ∧ t 3 = 1 ∧ 1 ≤ t 4 ∧ t 4 ≤ 4) ∨
    (t 0 = 0 ∧ t 2 = 0 ∧ t 4 = 1 ∧ 1 ≤ t 3 ∧ t 3 ≤ 4) ∨
    (t 0 = 0 ∧ t 2 = 0 ∧ t 3 = 2 ∧ t 4 = 2) ∨
    (t 0 = 0 ∧ 1 ≤ t 2 ∧ t 3 = 1 ∧ t 2 + 1 ≤ t 4 ∧ t 4 ≤ 5 ∧ t 1 = 0) ∨
    (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 1 ∧ t 3 = 2 ∧ t 4 = 2) ∨
    (1 ≤ t 0 ∧ t 2 = 0 ∧ t 4 = 1 ∧ t 0 + 1 ≤ t 3 ∧ t 3 ≤ 5 ∧ t 1 = 0) ∨
    (t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 0 ∧ t 3 = 2 ∧ t 4 = 2) ∨
    (t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 1 ∧ t 3 = 1 ∧ t 4 = 1) ∨
    (t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 1 ∧ t 3 = 2 ∧ t 4 = 2) ∨
    (t 0 = 1 ∧ t 1 = 2 ∧ t 2 = 1 ∧ t 3 = 2 ∧ t 4 = 2) ∨
    (t 0 = 1 ∧ t 1 = 2 ∧ t 2 = 1 ∧ t 3 = 2 ∧ t 4 = 3) ∨
    (t 0 = 1 ∧ t 1 = 2 ∧ t 2 = 1 ∧ t 3 = 3 ∧ t 4 = 2) := by
  have g0a : 1 + t 0 * t 1 ≤ t 0 + t 1 + t 3 := by have := min_le_left (t 0 + t 1 + t 3) (t 2 + t 4); omega
  have g0b : 1 + t 0 * t 1 ≤ t 2 + t 4 := by have := min_le_right (t 0 + t 1 + t 3) (t 2 + t 4); omega
  have g1a : 1 + t 1 * t 2 ≤ t 1 + t 2 + t 4 := by have := min_le_left (t 1 + t 2 + t 4) (t 3 + t 0); omega
  have g1b : 1 + t 1 * t 2 ≤ t 3 + t 0 := by have := min_le_right (t 1 + t 2 + t 4) (t 3 + t 0); omega
  have g2a : 1 + t 2 * t 3 ≤ t 2 + t 3 + t 0 := by have := min_le_left (t 2 + t 3 + t 0) (t 4 + t 1); omega
  have g2b : 1 + t 2 * t 3 ≤ t 4 + t 1 := by have := min_le_right (t 2 + t 3 + t 0) (t 4 + t 1); omega
  have g3b : t 3 * t 4 ≤ 4 + (t 0 + t 2) := by have := min_le_right (t 3 + t 4 + t 1) (t 0 + t 2); omega
  have g4a : 1 + t 4 * t 0 ≤ t 4 + t 0 + t 2 := by have := min_le_left (t 4 + t 0 + t 2) (t 1 + t 3); omega
  have g4b : 1 + t 4 * t 0 ≤ t 1 + t 3 := by have := min_le_right (t 4 + t 0 + t 2) (t 1 + t 3); omega
  clear f0 f1 f2 f3 f4
  by_cases z0 : t 0 = 0
  · by_cases z2 : t 2 = 0
    · rw [z0, z2] at g1b g0b g3b
      have ht3_pos : 1 ≤ t 3 := by omega
      have ht4_pos : 1 ≤ t 4 := by omega
      rcases (show t 3 = 1 ∨ t 3 = 2 ∨ 3 ≤ t 3 by omega) with h31 | h32 | h33
      · rw [h31, one_mul] at g3b; exact Or.inl ⟨z0, z2, h31, ht4_pos, by omega⟩
      · rw [h32] at g3b
        rcases (show t 4 = 1 ∨ t 4 = 2 by omega) with h41 | h42
        · exact Or.inr (Or.inl ⟨z0, z2, h41, ht3_pos, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨z0, z2, h32, h42⟩))
      · have h41 : t 4 = 1 := by nlinarith
        rw [h41, mul_one] at g3b
        exact Or.inr (Or.inl ⟨z0, z2, h41, ht3_pos, by omega⟩)
    · simp only [z0, zero_add, add_zero, mul_zero] at g1b g2a g3b g4b
      have ht3_pos : 1 ≤ t 3 := by omega
      have ht2_ge1 : 1 ≤ t 2 := by omega
      have ht4_pos : 1 ≤ t 4 := by
        by_contra h40; have hz4 : t 4 = 0 := by omega
        rw [hz4, zero_add] at g2b
        have h23 : t 3 ≤ t 2 * t 3 := by simpa using Nat.mul_le_mul_right (t 3) ht2_ge1
        have h12 : t 1 ≤ t 1 * t 2 := by simpa using Nat.mul_le_mul_left (t 1) ht2_ge1
        omega
      have ht1_le1 : t 1 ≤ 1 := by
        by_contra h12; have h1ge : 2 ≤ t 1 := by omega
        have h12m : 2 * t 2 ≤ t 1 * t 2 := Nat.mul_le_mul_right _ h1ge
        have hle : t 2 = 1 ∨ t 3 = 1 := by nlinarith
        rcases hle with h2e | h3e
        · rw [h2e] at h12m g1b g2a g2b g3b
          have : 3 * 2 ≤ t 3 * t 4 := Nat.mul_le_mul (by omega) (by omega)
          omega
        · rw [h3e] at g1b g2b g3b; omega
      rcases (show t 1 = 0 ∨ t 1 = 1 by omega) with z1 | ht1e
      · rw [z1, add_zero] at g2b
        have ht3e : t 3 = 1 := by
          rcases (show t 3 = 1 ∨ 2 ≤ t 3 by omega) with h | h
          · exact h
          · have : t 2 * 2 ≤ t 2 * t 3 := Nat.mul_le_mul_left _ h
            have : 2 * t 4 ≤ t 3 * t 4 := Nat.mul_le_mul_right _ h
            omega
        rw [ht3e, mul_one] at g2b
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z0, ht2_ge1, ht3e, by omega, ht4, z1⟩)))
      · simp only [ht1e, one_mul] at g1b g2b
        have ht2e : t 2 = 1 := by
          rcases (show t 2 = 1 ∨ 2 ≤ t 2 by omega) with h | h
          · exact h
          · have : 2 * t 3 ≤ t 2 * t 3 := Nat.mul_le_mul_right _ h
            have : t 2 * 2 ≤ t 2 * t 3 := Nat.mul_le_mul_left _ (show 2 ≤ t 3 by omega)
            have : 2 * t 4 ≤ t 3 * t 4 := Nat.mul_le_mul_right _ (show 2 ≤ t 3 by omega)
            omega
        simp only [ht2e, one_mul] at g1b g2a g2b g3b
        have ht3e : t 3 = 2 := by
          have hlo : 2 ≤ t 3 := by omega
          rcases (show t 3 = 2 ∨ 3 ≤ t 3 by omega) with h | h
          · exact h
          · have : 3 * t 4 ≤ t 3 * t 4 := Nat.mul_le_mul_right _ h
            omega
        have ht4e : t 4 = 2 := by rw [ht3e] at g2b g3b; omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z0, ht1e, ht2e, ht3e, ht4e⟩))))
  · by_cases z2 : t 2 = 0
    · simp only [z2, zero_add, add_zero, zero_mul] at g0b g2a g3b g4a
      have ht0_pos : 1 ≤ t 0 := by omega
      have ht4_pos : 1 ≤ t 4 := by omega
      have ht3_pos : 1 ≤ t 3 := by
        by_contra h30; have hz3 : t 3 = 0 := by omega
        rw [hz3, add_zero] at g4b
        have h40 : t 4 ≤ t 4 * t 0 := by simpa using Nat.mul_le_mul_left (t 4) ht0_pos
        have h01 : t 1 ≤ t 0 * t 1 := by simpa using Nat.mul_le_mul_right (t 1) ht0_pos
        omega
      have ht1_le1 : t 1 ≤ 1 := by
        by_contra h12; have h1ge : 2 ≤ t 1 := by omega
        have h01m : t 0 * 2 ≤ t 0 * t 1 := Nat.mul_le_mul_left _ h1ge
        have hle : t 0 = 1 ∨ t 4 = 1 := by nlinarith
        rcases hle with h0e | h4e
        · rw [h0e] at h01m g0b g4a g4b g3b
          have : 2 * 3 ≤ t 3 * t 4 := Nat.mul_le_mul (by omega) (by omega)
          omega
        · rw [h4e] at g0b g4b; omega
      rcases (show t 1 = 0 ∨ t 1 = 1 by omega) with z1 | ht1e
      · rw [z1, zero_add] at g4b
        have ht4e : t 4 = 1 := by
          rcases (show t 4 = 1 ∨ 2 ≤ t 4 by omega) with h | h
          · exact h
          · have : 2 * t 0 ≤ t 4 * t 0 := Nat.mul_le_mul_right _ h
            have : t 3 * 2 ≤ t 3 * t 4 := Nat.mul_le_mul_left _ h
            omega
        rw [ht4e, one_mul] at g4b
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht0_pos, z2, ht4e, by omega, ht3, z1⟩)))))
      · simp only [ht1e, mul_one] at g0a g0b g4b
        have ht0e : t 0 = 1 := by
          rcases (show t 0 = 1 ∨ 2 ≤ t 0 by omega) with h | h
          · exact h
          · have : t 4 * 2 ≤ t 4 * t 0 := Nat.mul_le_mul_left _ h
            have : 2 * t 0 ≤ t 4 * t 0 := Nat.mul_le_mul_right _ (show 2 ≤ t 4 by omega)
            have : t 3 * 2 ≤ t 3 * t 4 := Nat.mul_le_mul_left _ (show 2 ≤ t 4 by omega)
            omega
        simp only [ht0e, mul_one] at g0a g0b g3b g4a g4b
        have ht4e : t 4 = 2 := by
          have hlo : 2 ≤ t 4 := by omega
          rcases (show t 4 = 2 ∨ 3 ≤ t 4 by omega) with h | h
          · exact h
          · have : t 3 * 3 ≤ t 3 * t 4 := Nat.mul_le_mul_left _ h
            omega
        have ht3e : t 3 = 2 := by rw [ht4e] at g4b g3b; omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht0e, ht1e, z2, ht3e, ht4e⟩))))))
    · have ht0_pos : 1 ≤ t 0 := by omega
      have ht2_pos : 1 ≤ t 2 := by omega
      have ht3_pos : 1 ≤ t 3 := by
        by_contra h30; have hz3 : t 3 = 0 := by omega
        simp only [hz3, add_zero, zero_add, mul_zero] at g4b g1b g2b
        have h1pos : 1 ≤ t 1 := by omega
        by_cases h40 : t 4 = 0
        · rw [h40, add_zero] at g0b
          have h01 : t 0 ≤ t 0 * t 1 := by simpa using Nat.mul_le_mul_left (t 0) h1pos
          have h12 : t 2 ≤ t 1 * t 2 := by simpa using Nat.mul_le_mul_right (t 2) h1pos
          omega
        · have h4pos : 1 ≤ t 4 := by omega
          have h40m : t 0 ≤ t 4 * t 0 := by simpa using Nat.mul_le_mul_right (t 0) h4pos
          have h12m : t 1 ≤ t 1 * t 2 := by simpa using Nat.mul_le_mul_left (t 1) ht2_pos
          omega
      have ht4_pos : 1 ≤ t 4 := by
        by_contra h40; have hz4 : t 4 = 0 := by omega
        simp only [hz4, add_zero, zero_add] at g2b g0b
        have h01 : t 1 ≤ t 0 * t 1 := by simpa using Nat.mul_le_mul_right (t 1) ht0_pos
        have h23 : t 2 ≤ t 2 * t 3 := by simpa using Nat.mul_le_mul_left (t 2) ht3_pos
        omega
      have ht1_pos : 1 ≤ t 1 := by
        by_contra h0; have ht1z : t 1 = 0 := by omega
        simp only [ht1z, zero_add, add_zero] at g2b g4b
        have h23 : t 3 ≤ t 2 * t 3 := by simpa using Nat.mul_le_mul_right (t 3) ht2_pos
        have h40 : t 4 ≤ t 4 * t 0 := by simpa using Nat.mul_le_mul_left (t 4) ht0_pos
        omega
      have add_le_mul_succ : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ a * b + 1 := by
        intro a b ha hb
        have : 0 ≤ (a - 1) * (b - 1) := Nat.zero_le _
        have h : (a - 1) * (b - 1) + a + b = a * b + 1 := by
          zify [ha, hb]; ring
        omega
      have ht0e : t 0 = 1 := by
        rcases (show t 0 = 1 ∨ 2 ≤ t 0 by omega) with h | h
        · exact h
        · have h01 : 2 * t 1 ≤ t 0 * t 1 := Nat.mul_le_mul_right _ h
          have h40 : t 4 * 2 ≤ t 4 * t 0 := Nat.mul_le_mul_left _ h
          have h23 := add_le_mul_succ (t 2) (t 3) ht2_pos ht3_pos
          omega
      have ht2e : t 2 = 1 := by
        rcases (show t 2 = 1 ∨ 2 ≤ t 2 by omega) with h | h
        · exact h
        · have h12 : t 1 * 2 ≤ t 1 * t 2 := Nat.mul_le_mul_left _ h
          have h23 : 2 * t 3 ≤ t 2 * t 3 := Nat.mul_le_mul_right _ h
          have h40 := add_le_mul_succ (t 4) (t 0) ht4_pos ht0_pos
          omega
      simp only [ht0e, ht2e] at g0a g0b g1a g1b g2a g2b g3b g4a g4b
      simp only [one_mul, mul_one] at g0a g0b g1a g1b g2a g2b g3b g4a g4b
      clear g0a g1a g2a g4a z0 z2 ht0_pos ht2_pos ht0 ht1 ht2 ht3 ht4
      have ht1_le2 : t 1 ≤ 2 := by
        by_contra h13; have h1ge : 3 ≤ t 1 := by omega
        have h34 : 3 * 3 ≤ t 3 * t 4 := Nat.mul_le_mul (by omega) (by omega)
        omega
      rcases (show t 1 = 1 ∨ t 1 = 2 by omega) with h1v | h1v
      · rw [h1v] at g0b g1b g2b g4b
        have ht3_le2 : t 3 ≤ 2 := by
          rcases (show t 3 ≤ 2 ∨ 3 ≤ t 3 by omega) with h | h
          · exact h
          · have : 3 * t 4 ≤ t 3 * t 4 := Nat.mul_le_mul_right _ h
            omega
        rcases (show t 3 = 1 ∨ t 3 = 2 by omega) with h3v | h3v
        · have h4v : t 4 = 1 := by rw [h3v] at g2b g3b g4b hsum; omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht0e, h1v, ht2e, h3v, h4v⟩)))))))
        · have h4v : t 4 = 2 := by rw [h3v] at g2b g3b g4b hsum; omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht0e, h1v, ht2e, h3v, h4v⟩))))))))
      · rw [h1v] at g0b g1b g2b g4b
        have ht3_le3 : t 3 ≤ 3 := by
          rcases (show t 3 ≤ 3 ∨ 4 ≤ t 3 by omega) with h | h
          · exact h
          · have : 4 * t 4 ≤ t 3 * t 4 := Nat.mul_le_mul_right _ h
            omega
        rcases (show t 3 = 2 ∨ t 3 = 3 by omega) with h3v | h3v
        · rw [h3v] at g2b g3b g4b hsum
          rcases (show t 4 = 2 ∨ t 4 = 3 by omega) with h4v | h4v
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht0e, h1v, ht2e, h3v, h4v⟩)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht0e, h1v, ht2e, h3v, h4v⟩))))))))))
        · have h4v : t 4 = 2 := by rw [h3v] at g2b g3b g4b hsum; omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht0e, h1v, ht2e, h3v, h4v⟩))))))))))


private lemma bad_45455_pair (t u : Fin 5 → ℕ)
    (ht : ((t 0 = 0 ∧ t 2 = 0 ∧ t 3 = 1 ∧ 1 ≤ t 4 ∧ t 4 ≤ 4) ∨
  (t 0 = 0 ∧ t 2 = 0 ∧ t 4 = 1 ∧ 1 ≤ t 3 ∧ t 3 ≤ 4) ∨
  (t 0 = 0 ∧ t 2 = 0 ∧ t 3 = 2 ∧ t 4 = 2) ∨
  ((t 0 = 0 ∧ 1 ≤ t 2 ∧ t 3 = 1 ∧ t 2 + 1 ≤ t 4 ∧ t 4 ≤ 5 ∧ t 1 = 0) ∨
   (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 1 ∧ t 3 = 2 ∧ t 4 = 2)) ∨
  ((1 ≤ t 0 ∧ t 2 = 0 ∧ t 4 = 1 ∧ t 0 + 1 ≤ t 3 ∧ t 3 ≤ 5 ∧ t 1 = 0) ∨
   (t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 0 ∧ t 3 = 2 ∧ t 4 = 2)) ∨
  ((t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 1 ∧ t 3 = 1 ∧ t 4 = 1) ∨
   (t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 1 ∧ t 3 = 2 ∧ t 4 = 2) ∨
   (t 0 = 1 ∧ t 1 = 2 ∧ t 2 = 1 ∧ t 3 = 2 ∧ t 4 = 2) ∨
   (t 0 = 1 ∧ t 1 = 2 ∧ t 2 = 1 ∧ t 3 = 2 ∧ t 4 = 3) ∨
   (t 0 = 1 ∧ t 1 = 2 ∧ t 2 = 1 ∧ t 3 = 3 ∧ t 4 = 2)))) (hu : ((u 0 = 0 ∧ u 2 = 0 ∧ u 3 = 1 ∧ 1 ≤ u 4 ∧ u 4 ≤ 4) ∨
  (u 0 = 0 ∧ u 2 = 0 ∧ u 4 = 1 ∧ 1 ≤ u 3 ∧ u 3 ≤ 4) ∨
  (u 0 = 0 ∧ u 2 = 0 ∧ u 3 = 2 ∧ u 4 = 2) ∨
  ((u 0 = 0 ∧ 1 ≤ u 2 ∧ u 3 = 1 ∧ u 2 + 1 ≤ u 4 ∧ u 4 ≤ 5 ∧ u 1 = 0) ∨
   (u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 1 ∧ u 3 = 2 ∧ u 4 = 2)) ∨
  ((1 ≤ u 0 ∧ u 2 = 0 ∧ u 4 = 1 ∧ u 0 + 1 ≤ u 3 ∧ u 3 ≤ 5 ∧ u 1 = 0) ∨
   (u 0 = 1 ∧ u 1 = 1 ∧ u 2 = 0 ∧ u 3 = 2 ∧ u 4 = 2)) ∨
  ((u 0 = 1 ∧ u 1 = 1 ∧ u 2 = 1 ∧ u 3 = 1 ∧ u 4 = 1) ∨
   (u 0 = 1 ∧ u 1 = 1 ∧ u 2 = 1 ∧ u 3 = 2 ∧ u 4 = 2) ∨
   (u 0 = 1 ∧ u 1 = 2 ∧ u 2 = 1 ∧ u 3 = 2 ∧ u 4 = 2) ∨
   (u 0 = 1 ∧ u 1 = 2 ∧ u 2 = 1 ∧ u 3 = 2 ∧ u 4 = 3) ∨
   (u 0 = 1 ∧ u 1 = 2 ∧ u 2 = 1 ∧ u 3 = 3 ∧ u 4 = 2)))) :
    (min (t 0 + t (0 + 1) + t (0 + 3)) (t (0 + 2) + t (0 + 4)) + min (u 0 + u (0 + 1) + u (0 + 3)) (u (0 + 2) + u (0 + 4)) ≤ 4 + max (t 0 * t 1) (u 0 * u 1)) ∨
    (min (t 1 + t (1 + 1) + t (1 + 3)) (t (1 + 2) + t (1 + 4)) + min (u 1 + u (1 + 1) + u (1 + 3)) (u (1 + 2) + u (1 + 4)) ≤ 4 + max (t 1 * t 2) (u 1 * u 2)) ∨
    (min (t 2 + t (2 + 1) + t (2 + 3)) (t (2 + 2) + t (2 + 4)) + min (u 2 + u (2 + 1) + u (2 + 3)) (u (2 + 2) + u (2 + 4)) ≤ 4 + max (t 2 * t 3) (u 2 * u 3)) ∨
    (min (t 3 + t (3 + 1) + t (3 + 3)) (t (3 + 2) + t (3 + 4)) + min (u 3 + u (3 + 1) + u (3 + 3)) (u (3 + 2) + u (3 + 4)) ≤ max (t 3 * t 4) (u 3 * u 4) - 1 ∧ 1 ≤ max (t 3 * t 4) (u 3 * u 4)) ∨
    (min (t 4 + t (4 + 1) + t (4 + 3)) (t (4 + 2) + t (4 + 4)) + min (u 4 + u (4 + 1) + u (4 + 3)) (u (4 + 2) + u (4 + 4)) ≤ 4 + max (t 4 * t 0) (u 4 * u 0)) := by
  have ok3 : min (t 3 + t (3 + 1) + t (3 + 3)) (t (3 + 2) + t (3 + 4)) + min (u 3 + u (3 + 1) + u (3 + 3)) (u (3 + 2) + u (3 + 4)) + 1 ≤ max (t 3 * t 4) (u 3 * u 4) →
      min (t 3 + t (3 + 1) + t (3 + 3)) (t (3 + 2) + t (3 + 4)) + min (u 3 + u (3 + 1) + u (3 + 3)) (u (3 + 2) + u (3 + 4)) ≤ max (t 3 * t 4) (u 3 * u 4) - 1 ∧ 1 ≤ max (t 3 * t 4) (u 3 * u 4) := by
    intro h; omega
  have A_p : ∀ x : Fin 5 → ℕ, (x 0 = 0 ∧ x 2 = 0 ∧ x 3 = 1 ∧ 1 ≤ x 4 ∧ x 4 ≤ 4) →
      min (x 1 + x (1 + 1) + x (1 + 3)) (x (1 + 2) + x (1 + 4)) ≤ 1 ∧ min (x 3 + x (3 + 1) + x (3 + 3)) (x (3 + 2) + x (3 + 4)) = 0 ∧ 1 ≤ x 3 * x 4 := fun x h =>
    ⟨by rw [txm_1, h.1, h.2.2.1]; exact le_trans (min_le_right _ _) (by omega),
     by rw [txm_3, h.1, h.2.1]; exact Nat.eq_zero_of_le_zero (min_le_right _ _),
     by rw [h.2.2.1, one_mul]; exact h.2.2.2.1⟩
  have B_p : ∀ x : Fin 5 → ℕ, (x 0 = 0 ∧ x 2 = 0 ∧ x 4 = 1 ∧ 1 ≤ x 3 ∧ x 3 ≤ 4) →
      min (x 0 + x (0 + 1) + x (0 + 3)) (x (0 + 2) + x (0 + 4)) ≤ 1 ∧ min (x 3 + x (3 + 1) + x (3 + 3)) (x (3 + 2) + x (3 + 4)) = 0 ∧ 1 ≤ x 3 * x 4 := fun x h =>
    ⟨by rw [txm_0, h.2.1, h.2.2.1]; exact le_trans (min_le_right _ _) (by omega),
     by rw [txm_3, h.1, h.2.1]; exact Nat.eq_zero_of_le_zero (min_le_right _ _),
     by rw [h.2.2.1, mul_one]; exact h.2.2.2.1⟩
  have C_p : ∀ x : Fin 5 → ℕ, (x 0 = 0 ∧ x 2 = 0 ∧ x 3 = 2 ∧ x 4 = 2) →
      min (x 0 + x (0 + 1) + x (0 + 3)) (x (0 + 2) + x (0 + 4)) ≤ 2 ∧ min (x 1 + x (1 + 1) + x (1 + 3)) (x (1 + 2) + x (1 + 4)) ≤ 2 ∧ min (x 3 + x (3 + 1) + x (3 + 3)) (x (3 + 2) + x (3 + 4)) = 0 ∧ 4 ≤ x 3 * x 4 := fun x h =>
    ⟨by rw [txm_0, h.2.1, h.2.2.2]; exact le_trans (min_le_right _ _) (by omega),
     by rw [txm_1, h.1, h.2.2.1]; exact le_trans (min_le_right _ _) (by omega),
     by rw [txm_3, h.1, h.2.1]; exact Nat.eq_zero_of_le_zero (min_le_right _ _),
     by rw [h.2.2.1, h.2.2.2]⟩
  have D_p : ∀ x : Fin 5 → ℕ, ((x 0 = 0 ∧ 1 ≤ x 2 ∧ x 3 = 1 ∧ x 2 + 1 ≤ x 4 ∧ x 4 ≤ 5 ∧ x 1 = 0) ∨
      (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 2 ∧ x 4 = 2)) →
      min (x 1 + x (1 + 1) + x (1 + 3)) (x (1 + 2) + x (1 + 4)) ≤ 1 + x 1 * x 2 ∧ min (x 1 + x (1 + 1) + x (1 + 3)) (x (1 + 2) + x (1 + 4)) ≤ 2 ∧ min (x 3 + x (3 + 1) + x (3 + 3)) (x (3 + 2) + x (3 + 4)) + 1 ≤ x 3 * x 4 := by
    rintro x (h | h)
    · exact ⟨by rw [txm_1, h.1, h.2.2.1]; exact le_trans (min_le_right _ _) (by omega),
             by rw [txm_1, h.1, h.2.2.1]; exact le_trans (min_le_right _ _) (by omega),
             by rw [txm_3, h.1, h.2.2.1, one_mul, zero_add]
                exact le_trans (Nat.add_le_add_right (min_le_right _ _) 1) h.2.2.2.1⟩
    · exact ⟨by rw [txm_1, h.1, h.2.1, h.2.2.1, h.2.2.2.1]; omega,
             by rw [txm_1, h.1, h.2.2.2.1]; exact le_trans (min_le_right _ _) (by omega),
             by rw [txm_3, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
                exact le_trans (Nat.add_le_add_right (min_le_right _ _) 1) (by omega)⟩
  have E_p : ∀ x : Fin 5 → ℕ, ((1 ≤ x 0 ∧ x 2 = 0 ∧ x 4 = 1 ∧ x 0 + 1 ≤ x 3 ∧ x 3 ≤ 5 ∧ x 1 = 0) ∨
      (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 2 ∧ x 4 = 2)) →
      min (x 0 + x (0 + 1) + x (0 + 3)) (x (0 + 2) + x (0 + 4)) ≤ 1 + x 0 * x 1 ∧ min (x 0 + x (0 + 1) + x (0 + 3)) (x (0 + 2) + x (0 + 4)) ≤ 2 ∧ min (x 1 + x (1 + 1) + x (1 + 3)) (x (1 + 2) + x (1 + 4)) ≤ 3 := by
    rintro x (h | h)
    · exact ⟨by rw [txm_0, h.2.1, h.2.2.1]; exact le_trans (min_le_right _ _) (by omega),
             by rw [txm_0, h.2.1, h.2.2.1]; exact le_trans (min_le_right _ _) (by omega),
             by rw [txm_1, h.2.2.2.2.2, h.2.1, h.2.2.1]; exact le_trans (min_le_left _ _) (by omega)⟩
    · exact ⟨by rw [txm_0, h.1, h.2.1, h.2.2.1, h.2.2.2.2]; omega,
             by rw [txm_0, h.2.2.1, h.2.2.2.2]; exact le_trans (min_le_right _ _) (by omega),
             by rw [txm_1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]; decide⟩
  have F_p : ∀ x : Fin 5 → ℕ, ((x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1) ∨
      (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 2 ∧ x 4 = 2) ∨
      (x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 1 ∧ x 3 = 2 ∧ x 4 = 2) ∨
      (x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 1 ∧ x 3 = 2 ∧ x 4 = 3) ∨
      (x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 1 ∧ x 3 = 3 ∧ x 4 = 2)) →
      min (x 0 + x (0 + 1) + x (0 + 3)) (x (0 + 2) + x (0 + 4)) ≤ 2 + x 0 * x 1 ∧ min (x 1 + x (1 + 1) + x (1 + 3)) (x (1 + 2) + x (1 + 4)) ≤ 2 + x 1 * x 2 := by
    rintro x (h | h | h | h | h) <;>
      simp_rw [txm_0, txm_1] <;>
      simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2] <;> decide
  rcases ht with htA | htB | htC | htD | htE | htF <;>
  rcases hu with huA | huB | huC | huD | huE | huF
  · have p := A_p t htA; have q := A_p u huA; exact Or.inr (Or.inl (by omega))
  · have p := A_p t htA; have q := B_p u huB; exact Or.inr (Or.inr (Or.inr (Or.inl (ok3 (by omega)))))
  · have p := A_p t htA; have q := C_p u huC; exact Or.inr (Or.inl (by omega))
  · have p := A_p t htA; have q := D_p u huD; exact Or.inr (Or.inl (by omega))
  · have p := A_p t htA; have q := E_p u huE; exact Or.inr (Or.inl (by omega))
  · have p := A_p t htA; have q := F_p u huF; exact Or.inr (Or.inl (by omega))
  · have p := B_p t htB; have q := A_p u huA; exact Or.inr (Or.inr (Or.inr (Or.inl (ok3 (by omega)))))
  · have p := B_p t htB; have q := B_p u huB; exact Or.inl (by omega)
  · have p := B_p t htB; have q := C_p u huC; exact Or.inl (by omega)
  · have p := B_p t htB; have q := D_p u huD; exact Or.inr (Or.inr (Or.inr (Or.inl (ok3 (by omega)))))
  · have p := B_p t htB; have q := E_p u huE; exact Or.inl (by omega)
  · have p := B_p t htB; have q := F_p u huF; exact Or.inl (by omega)
  · have p := C_p t htC; have q := A_p u huA; exact Or.inr (Or.inl (by omega))
  · have p := C_p t htC; have q := B_p u huB; exact Or.inl (by omega)
  · have p := C_p t htC; have q := C_p u huC; exact Or.inl (by omega)
  · have p := C_p t htC; have q := D_p u huD; exact Or.inr (Or.inl (by omega))
  · have p := C_p t htC; have q := E_p u huE; exact Or.inl (by omega)
  · have p := C_p t htC; have q := F_p u huF; exact Or.inl (by omega)
  · have p := D_p t htD; have q := A_p u huA; exact Or.inr (Or.inl (by omega))
  · have p := D_p t htD; have q := B_p u huB; exact Or.inr (Or.inr (Or.inr (Or.inl (ok3 (by omega)))))
  · have p := D_p t htD; have q := C_p u huC; exact Or.inr (Or.inl (by omega))
  · have p := D_p t htD; have q := D_p u huD; exact Or.inr (Or.inl (by omega))
  · have p := D_p t htD; have q := E_p u huE; exact Or.inr (Or.inl (by omega))
  · have p := D_p t htD; have q := F_p u huF; exact Or.inr (Or.inl (by omega))
  · have p := E_p t htE; have q := A_p u huA; exact Or.inr (Or.inl (by omega))
  · have p := E_p t htE; have q := B_p u huB; exact Or.inl (by omega)
  · have p := E_p t htE; have q := C_p u huC; exact Or.inl (by omega)
  · have p := E_p t htE; have q := D_p u huD; exact Or.inr (Or.inl (by omega))
  · have p := E_p t htE; have q := E_p u huE; exact Or.inl (by omega)
  · have p := E_p t htE; have q := F_p u huF; exact Or.inl (by omega)
  · have p := F_p t htF; have q := A_p u huA; exact Or.inr (Or.inl (by omega))
  · have p := F_p t htF; have q := B_p u huB; exact Or.inl (by omega)
  · have p := F_p t htF; have q := C_p u huC; exact Or.inl (by omega)
  · have p := F_p t htF; have q := D_p u huD; exact Or.inr (Or.inl (by omega))
  · have p := F_p t htF; have q := E_p u huE; exact Or.inl (by omega)
  · rcases htF with h | h | h | h | h <;> rcases huF with g | g | g | g | g <;>
      simp_rw [txm_0, txm_1, txm_2, txm_3, txm_4] <;>
      simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
            g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2] <;> decide

/- ## Section 5: Combined arithmetic theorem `two_apex_arith_core` -/

theorem two_apex_arith_core (a t u add : Fin 5 → ℕ)
    (hsum_a : ∑ i, a i = 23)
    (ht : ∀ i, t i ≤ a i) (hsum_t : ∑ i, t i ≤ 11)
    (hu : ∀ i, u i ≤ a i) (hsum_u : ∑ i, u i ≤ 11)
    (hadd_t : ∀ i, add i ≤ min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) + 5)
    (hadd_u : ∀ i, add i ≤ min (u i + u (i + 1) + u (i + 3)) (u (i + 2) + u (i + 4)) + 5)
    (hadd_tu : ∀ i, add i ≤ min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) + min (u i + u (i + 1) + u (i + 3)) (u (i + 2) + u (i + 4)) + 1) :
    ∃ i : Fin 5,
      a i * a (i + 1) + add i ≤ 25 + max (t i * t (i + 1)) (u i * u (i + 1)) := by
  by_cases hsmall : ∃ i : Fin 5, a i * a (i + 1) ≤ 15
  · obtain ⟨i, hi⟩ := hsmall
    refine ⟨i, ?_⟩
    have h1 := hadd_t i
    have h2 := txm_le_five hsum_t i
    omega
  · push Not at hsmall
    obtain ⟨s, hs⟩ := classify_23_ge16 a hsum_a (fun i => by have := hsmall i; omega)
    let a' : Fin 5 → ℕ := fun i => a (s + i)
    let t' : Fin 5 → ℕ := fun i => t (s + i)
    let u' : Fin 5 → ℕ := fun i => u (s + i)
    let add' : Fin 5 → ℕ := fun i => add (s + i)
    have hsum_t' : ∑ i, t' i ≤ 11 := by simpa [t', sum_shift] using hsum_t
    have hsum_u' : ∑ i, u' i ≤ 11 := by simpa [u', sum_shift] using hsum_u
    have hadd_t' : ∀ i, add' i ≤ min (t' i + t' (i + 1) + t' (i + 3)) (t' (i + 2) + t' (i + 4)) + 5 := fun i => by
      simpa [add', t', add_assoc] using hadd_t (s + i)
    have hadd_u' : ∀ i, add' i ≤ min (u' i + u' (i + 1) + u' (i + 3)) (u' (i + 2) + u' (i + 4)) + 5 := fun i => by
      simpa [add', u', add_assoc] using hadd_u (s + i)
    have hadd_tu' : ∀ i, add' i ≤ min (t' i + t' (i + 1) + t' (i + 3)) (t' (i + 2) + t' (i + 4)) + min (u' i + u' (i + 1) + u' (i + 3)) (u' (i + 2) + u' (i + 4)) + 1 := fun i => by
      simpa [add', t', u', add_assoc] using hadd_tu (s + i)
    apply two_apex_shift s
    change ∃ i : Fin 5, a' i * a' (i + 1) + add' i ≤ 25 + max (t' i * t' (i + 1)) (u' i * u' (i + 1))
    rcases hs with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · obtain ⟨i, hi⟩ := single_16 a' t' (fun j => ht (s + j)) hsum_t' (Or.inl h1)
      exact ⟨i, by have := hadd_t' i; have := le_max_left (t' i * t' (i + 1)) (u' i * u' (i + 1)); omega⟩
    · obtain ⟨i, hi⟩ := single_16 a' t' (fun j => ht (s + j)) hsum_t' (Or.inr (Or.inl h2))
      exact ⟨i, by have := hadd_t' i; have := le_max_left (t' i * t' (i + 1)) (u' i * u' (i + 1)); omega⟩
    · obtain ⟨i, hi⟩ := single_16 a' t' (fun j => ht (s + j)) hsum_t' (Or.inr (Or.inr (Or.inl h3)))
      exact ⟨i, by have := hadd_t' i; have := le_max_left (t' i * t' (i + 1)) (u' i * u' (i + 1)); omega⟩
    · obtain ⟨i, hi⟩ := single_16 a' t' (fun j => ht (s + j)) hsum_t' (Or.inr (Or.inr (Or.inr (Or.inl h4))))
      exact ⟨i, by have := hadd_t' i; have := le_max_left (t' i * t' (i + 1)) (u' i * u' (i + 1)); omega⟩
    · obtain ⟨i, hi⟩ := single_16 a' t' (fun j => ht (s + j)) hsum_t' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
      exact ⟨i, by have := hadd_t' i; have := le_max_left (t' i * t' (i + 1)) (u' i * u' (i + 1)); omega⟩
    · obtain ⟨i, hi⟩ := single_16 a' t' (fun j => ht (s + j)) hsum_t' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
      exact ⟨i, by have := hadd_t' i; have := le_max_left (t' i * t' (i + 1)) (u' i * u' (i + 1)); omega⟩
    · obtain ⟨i, hi⟩ := single_16 a' t' (fun j => ht (s + j)) hsum_t' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))))
      exact ⟨i, by have := hadd_t' i; have := le_max_left (t' i * t' (i + 1)) (u' i * u' (i + 1)); omega⟩
    · -- a' = (4, 5, 4, 5, 5)
      by_cases hbt : ∃ i : Fin 5, a' i * a' (i + 1) + min (t' i + t' (i + 1) + t' (i + 3)) (t' (i + 2) + t' (i + 4)) ≤ 20 + t' i * t' (i + 1)
      · obtain ⟨i, hi⟩ := hbt
        exact ⟨i, by have := hadd_t' i; have := le_max_left (t' i * t' (i + 1)) (u' i * u' (i + 1)); omega⟩
      · by_cases hbu : ∃ i : Fin 5, a' i * a' (i + 1) + min (u' i + u' (i + 1) + u' (i + 3)) (u' (i + 2) + u' (i + 4)) ≤ 20 + u' i * u' (i + 1)
        · obtain ⟨i, hi⟩ := hbu
          exact ⟨i, by have := hadd_u' i; have := le_max_right (t' i * t' (i + 1)) (u' i * u' (i + 1)); omega⟩
        · push Not at hbt hbu
          have mk_bad : ∀ x : Fin 5 → ℕ, (∀ i, x i ≤ a' i) → (∑ i, x i ≤ 11) →
              (∀ i, 20 + x i * x (i + 1) < a' i * a' (i + 1) + min (x i + x (i + 1) + x (i + 3)) (x (i + 2) + x (i + 4))) → ((x 0 = 0 ∧ x 2 = 0 ∧ x 3 = 1 ∧ 1 ≤ x 4 ∧ x 4 ≤ 4) ∨
  (x 0 = 0 ∧ x 2 = 0 ∧ x 4 = 1 ∧ 1 ≤ x 3 ∧ x 3 ≤ 4) ∨
  (x 0 = 0 ∧ x 2 = 0 ∧ x 3 = 2 ∧ x 4 = 2) ∨
  ((x 0 = 0 ∧ 1 ≤ x 2 ∧ x 3 = 1 ∧ x 2 + 1 ≤ x 4 ∧ x 4 ≤ 5 ∧ x 1 = 0) ∨
   (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 2 ∧ x 4 = 2)) ∨
  ((1 ≤ x 0 ∧ x 2 = 0 ∧ x 4 = 1 ∧ x 0 + 1 ≤ x 3 ∧ x 3 ≤ 5 ∧ x 1 = 0) ∨
   (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 2 ∧ x 4 = 2)) ∨
  ((x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1) ∨
   (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 2 ∧ x 4 = 2) ∨
   (x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 1 ∧ x 3 = 2 ∧ x 4 = 2) ∨
   (x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 1 ∧ x 3 = 2 ∧ x 4 = 3) ∨
   (x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 1 ∧ x 3 = 3 ∧ x 4 = 2))) := by
            intro x hx hxs hbx
            have h0 := hbx 0; have h1 := hbx 1; have h2 := hbx 2; have h3 := hbx 3; have h4 := hbx 4
            change 20 + x 0 * x 1 < a (s + 0) * a (s + 1) + min (x 0 + x (0 + 1) + x (0 + 3)) (x (0 + 2) + x (0 + 4)) at h0
            change 20 + x 1 * x 2 < a (s + 1) * a (s + 2) + min (x 1 + x (1 + 1) + x (1 + 3)) (x (1 + 2) + x (1 + 4)) at h1
            change 20 + x 2 * x 3 < a (s + 2) * a (s + 3) + min (x 2 + x (2 + 1) + x (2 + 3)) (x (2 + 2) + x (2 + 4)) at h2
            change 20 + x 3 * x 4 < a (s + 3) * a (s + 4) + min (x 3 + x (3 + 1) + x (3 + 3)) (x (3 + 2) + x (3 + 4)) at h3
            change 20 + x 4 * x 0 < a (s + 4) * a (s + 0) + min (x 4 + x (4 + 1) + x (4 + 3)) (x (4 + 2) + x (4 + 4)) at h4
            rw [h8.1, h8.2.1, txm_0] at h0
            rw [h8.2.1, h8.2.2.1, txm_1] at h1
            rw [h8.2.2.1, h8.2.2.2.1, txm_2] at h2
            rw [h8.2.2.2.1, h8.2.2.2.2, txm_3] at h3
            rw [h8.2.2.2.2, h8.1, txm_4] at h4
            have f0 : 21 + x 0 * x 1 ≤ 20 + min (x 0 + x 1 + x 3) (x 2 + x 4) := by omega
            have f1 : 21 + x 1 * x 2 ≤ 20 + min (x 1 + x 2 + x 4) (x 3 + x 0) := by omega
            have f2 : 21 + x 2 * x 3 ≤ 20 + min (x 2 + x 3 + x 0) (x 4 + x 1) := by omega
            have f3 : 21 + x 3 * x 4 ≤ 25 + min (x 3 + x 4 + x 1) (x 0 + x 2) := by omega
            have f4 : 21 + x 4 * x 0 ≤ 20 + min (x 4 + x 0 + x 2) (x 1 + x 3) := by omega
            have hx0 : x 0 ≤ 4 := by have := hx 0; change x 0 ≤ a (s + 0) at this; rwa [h8.1] at this
            have hx1 : x 1 ≤ 5 := by have := hx 1; change x 1 ≤ a (s + 1) at this; rwa [h8.2.1] at this
            have hx2 : x 2 ≤ 4 := by have := hx 2; change x 2 ≤ a (s + 2) at this; rwa [h8.2.2.1] at this
            have hx3 : x 3 ≤ 5 := by have := hx 3; change x 3 ≤ a (s + 3) at this; rwa [h8.2.2.2.1] at this
            have hx4 : x 4 ≤ 5 := by have := hx 4; change x 4 ≤ a (s + 4) at this; rwa [h8.2.2.2.2] at this
            have hcl := bad_45455_classify' x hx0 hx1 hx2 hx3 hx4
              (by simpa [Fin.sum_univ_five] using hxs) f0 f1 f2 f3 f4
            rcases hcl with c | c | c | c | c | c | c | c | c | c | c | c
            · exact Or.inl c
            · exact Or.inr (Or.inl c)
            · exact Or.inr (Or.inr (Or.inl c))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl c))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr c))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl c)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr c)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c))))))))
          have hcl_t := mk_bad t' (fun j => ht (s + j)) hsum_t' hbt
          have hcl_u := mk_bad u' (fun j => hu (s + j)) hsum_u' hbu
          rcases bad_45455_pair t' u' hcl_t hcl_u with r | r | r | ⟨r, hpos⟩ | r
          · exact ⟨0, by
              have ha' := hadd_tu' 0
              change a (s + 0) * a (s + 1) + add' 0 ≤ 25 + max (t' 0 * t' 1) (u' 0 * u' 1)
              rw [h8.1, h8.2.1]; omega⟩
          · exact ⟨1, by
              have ha' := hadd_tu' 1
              change a (s + 1) * a (s + 2) + add' 1 ≤ 25 + max (t' 1 * t' 2) (u' 1 * u' 2)
              rw [h8.2.1, h8.2.2.1]; omega⟩
          · exact ⟨2, by
              have ha' := hadd_tu' 2
              change a (s + 2) * a (s + 3) + add' 2 ≤ 25 + max (t' 2 * t' 3) (u' 2 * u' 3)
              rw [h8.2.2.1, h8.2.2.2.1]; omega⟩
          · exact ⟨3, by
              have ha' := hadd_tu' 3
              change a (s + 3) * a (s + 4) + add' 3 ≤ 25 + max (t' 3 * t' 4) (u' 3 * u' 4)
              rw [h8.2.2.2.1, h8.2.2.2.2]; omega⟩
          · exact ⟨4, by
              have ha' := hadd_tu' 4
              change a (s + 4) * a (s + 0) + add' 4 ≤ 25 + max (t' 4 * t' 0) (u' 4 * u' 0)
              rw [h8.2.2.2.2, h8.1]; omega⟩

/- ## Section 6: Graph-theoretic `two_apex_c5` theorem -/

private lemma erase_total {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x ∈ W)
    (w : V → V → ℕ) (sym : ∀ i j, w i j = w j i) (diag : w x x = 0) :
    (∑ i ∈ W, ∑ j ∈ W, w i j) =
      (∑ i ∈ W.erase x, ∑ j ∈ W.erase x, w i j) + 2 * (∑ j ∈ W.erase x, w x j) := by
  let T := W.erase x
  have nx : x ∉ T := notMem_erase _ _
  have eqW : insert x T = W := insert_erase hx
  change (∑ i ∈ W, ∑ j ∈ W, w i j) = (∑ i ∈ T, ∑ j ∈ T, w i j) + 2 * ∑ j ∈ T, w x j
  conv_lhs => rw [← eqW]
  simp only [sum_insert nx, diag, zero_add, sum_add_distrib]
  have swap : (∑ i ∈ T, w i x) = ∑ i ∈ T, w x i := sum_congr rfl (fun i _ => sym i x)
  omega

/-- **2-Apex `C5` Theorem**: If `G : SimpleGraph (Fin 25)` is triangle-free with maximum degree
at most `11` and removing two distinct vertices `x, y` leaves a graph homomorphic to `C5`,
then `G` has a 2-coloring with at most `50` monochromatic ordered edges (`d_bip(G) ≤ 25`). -/
theorem two_apex_c5 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hdeg : ∀ v, G.degree v ≤ 11)
    (x y : Fin 25) (hxy : x ≠ y) (g : Fin 25 → Fin 5)
    (hom : ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ) := by
  let W : Finset (Fin 25) := (univ.erase x).erase y
  have hy_in : y ∈ univ.erase x := mem_erase.mpr ⟨hxy.symm, mem_univ y⟩
  have hWcard : W.card = 23 := by
    dsimp [W]
    rw [card_erase_of_mem hy_in, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  let tag (i : Fin 5) (v : Fin 25) : ℕ := if g v = i then 1 else 0
  let nbr (z : Fin 25) (i : Fin 5) (v : Fin 25) : ℕ := if G.Adj z v then tag i v else 0
  let a (i : Fin 5) : ℕ := ∑ v ∈ W, tag i v
  let t (i : Fin 5) : ℕ := ∑ v ∈ W, nbr x i v
  let u (i : Fin 5) : ℕ := ∑ v ∈ W, nbr y i v
  have hsum_a : ∑ i : Fin 5, a i = 23 := by
    dsimp [a]; rw [sum_comm]; simp [tag, hWcard]
  have sub_le : ∀ z i v, nbr z i v ≤ tag i v := by
    intro z i v; by_cases h : G.Adj z v <;> simp [nbr, h]
  have ht_le : ∀ i, t i ≤ a i := fun i => sum_le_sum fun v _ => sub_le x i v
  have hu_le : ∀ i, u i ≤ a i := fun i => sum_le_sum fun v _ => sub_le y i v
  have hdeg_sum : ∀ z : Fin 25, (∑ v : Fin 25, if G.Adj z v then (1 : ℕ) else 0) = G.degree z := by
    intro z; rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  have hsum_z : ∀ z : Fin 25, (∑ i : Fin 5, ∑ v ∈ W, nbr z i v) =
      ∑ v ∈ W, if G.Adj z v then (1 : ℕ) else 0 := by
    intro z; rw [sum_comm]; apply sum_congr rfl; intro v _
    by_cases h : G.Adj z v <;> simp [nbr, tag, h]
  have hsum_t : ∑ i : Fin 5, t i ≤ 11 := by
    rw [show ∑ i, t i = ∑ v ∈ W, if G.Adj x v then (1 : ℕ) else 0 from hsum_z x]
    have hle := sum_le_sum_of_subset (f := fun v : Fin 25 => if G.Adj x v then (1 : ℕ) else 0)
      (subset_univ W)
    rw [hdeg_sum x] at hle; exact le_trans hle (hdeg x)
  have hsum_u : ∑ i : Fin 5, u i ≤ 11 := by
    rw [show ∑ i, u i = ∑ v ∈ W, if G.Adj y v then (1 : ℕ) else 0 from hsum_z y]
    have hle := sum_le_sum_of_subset (f := fun v : Fin 25 => if G.Adj y v then (1 : ℕ) else 0)
      (subset_univ W)
    rw [hdeg_sum y] at hle; exact le_trans hle (hdeg y)
  have hsum_t_adj : G.Adj x y → ∑ i : Fin 5, t i ≤ 10 := by
    intro hxy_adj
    rw [show ∑ i, t i = ∑ v ∈ W, if G.Adj x v then (1 : ℕ) else 0 from hsum_z x]
    have hadd : (∑ v ∈ univ.erase x, if G.Adj x v then (1 : ℕ) else 0) =
        1 + ∑ v ∈ W, if G.Adj x v then (1 : ℕ) else 0 := by
      have h := add_sum_erase (univ.erase x) (fun v : Fin 25 => if G.Adj x v then (1 : ℕ) else 0) hy_in
      simp only [if_pos hxy_adj] at h
      exact h.symm
    have hle := sum_le_sum_of_subset (f := fun v : Fin 25 => if G.Adj x v then (1 : ℕ) else 0)
      (subset_univ (univ.erase x))
    rw [hadd, hdeg_sum x] at hle
    have := hdeg x; omega
  have hsum_u_adj : G.Adj x y → ∑ i : Fin 5, u i ≤ 10 := by
    intro hxy_adj
    rw [show ∑ i, u i = ∑ v ∈ W, if G.Adj y v then (1 : ℕ) else 0 from hsum_z y]
    have hx_in : x ∈ univ.erase y := mem_erase.mpr ⟨hxy, mem_univ x⟩
    have hW_eq : W = (univ.erase y).erase x := by
      ext v; simp [W, and_comm]
    have hadd : (∑ v ∈ univ.erase y, if G.Adj y v then (1 : ℕ) else 0) =
        1 + ∑ v ∈ W, if G.Adj y v then (1 : ℕ) else 0 := by
      have h := add_sum_erase (univ.erase y) (fun v : Fin 25 => if G.Adj y v then (1 : ℕ) else 0) hx_in
      simp only [if_pos hxy_adj.symm] at h
      rw [hW_eq]; exact h.symm
    have hle := sum_le_sum_of_subset (f := fun v : Fin 25 => if G.Adj y v then (1 : ℕ) else 0)
      (subset_univ (univ.erase y))
    rw [hadd, hdeg_sum y] at hle
    have := hdeg y; omega
  let paint (i j : Fin 5) : Bool := decide (j = i ∨ j = i + 1 ∨ j = i + 3)
  let add (i : Fin 5) : ℕ :=
    if G.Adj x y then
      min (min (t i + t (i + 1) + t (i + 3) + (u (i + 2) + u (i + 4)))
               (t (i + 2) + t (i + 4) + (u i + u (i + 1) + u (i + 3))))
          (min (t i + t (i + 1) + t (i + 3) + (u i + u (i + 1) + u (i + 3)) + 1)
               (t (i + 2) + t (i + 4) + (u (i + 2) + u (i + 4)) + 1))
    else
      min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) + min (u i + u (i + 1) + u (i + 3)) (u (i + 2) + u (i + 4))
  have hsum_split : ∀ (v : Fin 5 → ℕ) (i : Fin 5),
      (v i + v (i + 1) + v (i + 3)) + (v (i + 2) + v (i + 4)) = ∑ j : Fin 5, v j := by
    intro v i
    have : (∑ j : Fin 5, v j) = ∑ j : Fin 5, v (i + j) :=
      (sum_shift v i).symm
    rw [this, Fin.sum_univ_five]
    simp [add_assoc]; omega
  have hadd_t : ∀ i, add i ≤ min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) + 5 := by
    intro i; dsimp only [add]
    by_cases hxy_adj : G.Adj x y
    · rw [if_pos hxy_adj]
      have hts := hsum_split t i; have htl := hsum_t_adj hxy_adj
      have hus := hsum_split u i; have hul := hsum_u_adj hxy_adj
      omega
    · rw [if_neg hxy_adj]
      have := txm_le_five hsum_u i; omega
  have hadd_u : ∀ i, add i ≤ min (u i + u (i + 1) + u (i + 3)) (u (i + 2) + u (i + 4)) + 5 := by
    intro i; dsimp only [add]
    by_cases hxy_adj : G.Adj x y
    · rw [if_pos hxy_adj]
      have hts := hsum_split t i; have htl := hsum_t_adj hxy_adj
      have hus := hsum_split u i; have hul := hsum_u_adj hxy_adj
      omega
    · rw [if_neg hxy_adj]
      have := txm_le_five hsum_t i; omega
  have hadd_tu : ∀ i, add i ≤ min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) + min (u i + u (i + 1) + u (i + 3)) (u (i + 2) + u (i + 4)) + 1 := by
    intro i; dsimp only [add]
    by_cases hxy_adj : G.Adj x y
    · rw [if_pos hxy_adj]; omega
    · rw [if_neg hxy_adj]; omega
  obtain ⟨i, hsmall⟩ := two_apex_arith_core a t u add hsum_a ht_le hsum_t hu_le hsum_u hadd_t hadd_u hadd_tu
  have onlyPair : ∀ i j k : Fin 5, (j + 1 = k ∨ k + 1 = j) → paint i j = paint i k →
      (j = i ∧ k = i + 1) ∨ (j = i + 1 ∧ k = i) := by decide
  let col (v : Fin 25) : Bool := paint i (g v)
  let cost (v1 v2 : Fin 25) : ℕ := if G.Adj v1 v2 ∧ col v1 = col v2 then 1 else 0
  have box : ∀ (p q : Fin 25 → ℕ),
      (∑ v1 ∈ W, ∑ v2 ∈ W, p v1 * q v2) = (∑ v1 ∈ W, p v1) * (∑ v2 ∈ W, q v2) := by
    intro p q; simp only [mul_sum, sum_mul]; rw [sum_comm]
  have apex_edge_bound : ∀ z : Fin 25,
      (∑ v1 ∈ W, ∑ v2 ∈ W, cost v1 v2) +
        2 * ((∑ v ∈ W, nbr z i v) * (∑ v ∈ W, nbr z (i + 1) v)) ≤
      2 * (a i * a (i + 1)) := by
    intro z
    have bound : ∀ v1 ∈ W, ∀ v2 ∈ W,
        cost v1 v2 + (nbr z i v1 * nbr z (i + 1) v2 + nbr z (i + 1) v1 * nbr z i v2) ≤
        tag i v1 * tag (i + 1) v2 + tag (i + 1) v1 * tag i v2 := by
      intro v1 hv1 v2 hv2
      have h1ne : v1 ≠ x ∧ v1 ≠ y := by
        simp only [W, mem_erase, mem_univ, and_true] at hv1; exact ⟨hv1.2, hv1.1⟩
      have h2ne : v2 ≠ x ∧ v2 ≠ y := by
        simp only [W, mem_erase, mem_univ, and_true] at hv2; exact ⟨hv2.2, hv2.1⟩
      by_cases good : G.Adj v1 v2 ∧ col v1 = col v2
      · have no : ¬ (G.Adj z v1 ∧ G.Adj z v2) :=
          fun h => ht {z, v1, v2} (is3Clique_triple_iff.mpr ⟨h.1, h.2, good.1⟩)
        have vanish : ∀ j k : Fin 5, nbr z j v1 * nbr z k v2 = 0 := by
          intro j k
          by_cases e : G.Adj z v1
          · simp [nbr, e, show ¬ G.Adj z v2 from fun ev => no ⟨e, ev⟩]
          · simp [nbr, e]
        rw [vanish, vanish]
        rcases onlyPair i _ _ (hom v1 v2 h1ne.1 h1ne.2 h2ne.1 h2ne.2 good.1) good.2 with hh | hh <;>
          simp [cost, good, tag, hh.1, hh.2]
      · simp only [cost, if_neg good, zero_add]
        exact Nat.add_le_add (Nat.mul_le_mul (sub_le ..) (sub_le ..)) (Nat.mul_le_mul (sub_le ..) (sub_le ..))
    have core := sum_le_sum (s := W) (fun v1 hv1 => sum_le_sum (s := W) (fun v2 hv2 => bound v1 hv1 v2 hv2))
    simp only [sum_add_distrib, box] at core
    change _ + ((∑ v ∈ W, nbr z i v) * (∑ v ∈ W, nbr z (i + 1) v) +
        (∑ v ∈ W, nbr z (i + 1) v) * (∑ v ∈ W, nbr z i v)) ≤
      a i * a (i + 1) + a (i + 1) * a i at core
    rw [Nat.mul_comm (∑ v ∈ W, nbr z (i + 1) v), Nat.mul_comm (a (i + 1))] at core
    omega
  have core_x := apex_edge_bound x
  have core_y := apex_edge_bound y
  have core_max : (∑ v1 ∈ W, ∑ v2 ∈ W, cost v1 v2) + 2 * max (t i * t (i + 1)) (u i * u (i + 1)) ≤
      2 * (a i * a (i + 1)) := by
    change _ + 2 * (t i * t (i + 1)) ≤ _ at core_x
    change _ + 2 * (u i * u (i + 1)) ≤ _ at core_y
    omega
  -- Counting monochromatic edges from `x` and `y` into `W`
  let count (z : Fin 25) (b : Bool) : ℕ :=
    ∑ v ∈ W, if G.Adj z v ∧ b = col v then (1 : ℕ) else 0
  have rows : ∀ i j : Fin 5,
      (if true = paint i j then 1 else 0) =
        (if j = i then 1 else 0) + (if j = i + 1 then 1 else 0) + (if j = i + 3 then 1 else (0 : ℕ)) ∧
      (if false = paint i j then 1 else 0) =
        (if j = i + 2 then 1 else 0) + (if j = i + 4 then 1 else (0 : ℕ)) := by decide
  have ct : ∀ z : Fin 25, count z true =
      (∑ v ∈ W, nbr z i v) + (∑ v ∈ W, nbr z (i + 1) v) + (∑ v ∈ W, nbr z (i + 3) v) := by
    intro z; simp only [count, ← sum_add_distrib]
    apply sum_congr rfl; intro v _
    by_cases h : G.Adj z v
    · simpa [col, tag, nbr, h] using (rows i (g v)).1
    · simp [h, nbr]
  have cf : ∀ z : Fin 25, count z false =
      (∑ v ∈ W, nbr z (i + 2) v) + (∑ v ∈ W, nbr z (i + 4) v) := by
    intro z; simp only [count, ← sum_add_distrib]
    apply sum_congr rfl; intro v _
    by_cases h : G.Adj z v
    · simpa [col, tag, nbr, h] using (rows i (g v)).2
    · simp [h, nbr]
  have hpick : ∃ bx by_ : Bool,
      count x bx + count y by_ + (if G.Adj x y ∧ bx = by_ then 1 else 0) = add i := by
    have htx1 : count x true = t i + t (i + 1) + t (i + 3) := ct x
    have htx0 : count x false = t (i + 2) + t (i + 4) := cf x
    have huy1 : count y true = u i + u (i + 1) + u (i + 3) := ct y
    have huy0 : count y false = u (i + 2) + u (i + 4) := cf y
    dsimp only [add]
    by_cases hxy_adj : G.Adj x y
    · rw [if_pos hxy_adj]
      set v10 := count x true + count y false
      set v01 := count x false + count y true
      set v11 := count x true + count y true + 1
      set v00 := count x false + count y false + 1
      rw [← htx1, ← htx0, ← huy1, ← huy0]
      change ∃ bx by_ : Bool, _ = min (min v10 v01) (min v11 v00)
      by_cases h1 : min v10 v01 ≤ min v11 v00
      · rw [min_eq_left h1]
        by_cases h2 : v10 ≤ v01
        · exact ⟨true, false, by simp [hxy_adj, v10, min_eq_left h2]⟩
        · exact ⟨false, true, by simp [hxy_adj, v01, min_eq_right (le_of_not_ge h2)]⟩
      · rw [min_eq_right (le_of_not_ge h1)]
        by_cases h2 : v11 ≤ v00
        · exact ⟨true, true, by simp [hxy_adj, v11, min_eq_left h2]⟩
        · exact ⟨false, false, by simp [hxy_adj, v00, min_eq_right (le_of_not_ge h2)]⟩
    · rw [if_neg hxy_adj]
      have hx_pick : ∃ bx, count x bx = min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) := by
        rw [← htx1, ← htx0]
        rcases le_total (count x true) (count x false) with h | h
        · exact ⟨true, (min_eq_left h).symm⟩
        · exact ⟨false, (min_eq_right h).symm⟩
      have hy_pick : ∃ by_, count y by_ = min (u i + u (i + 1) + u (i + 3)) (u (i + 2) + u (i + 4)) := by
        rw [← huy1, ← huy0]
        rcases le_total (count y true) (count y false) with h | h
        · exact ⟨true, (min_eq_left h).symm⟩
        · exact ⟨false, (min_eq_right h).symm⟩
      obtain ⟨bx, hbx⟩ := hx_pick
      obtain ⟨by_, hby⟩ := hy_pick
      exact ⟨bx, by_, by simp [hxy_adj, hbx, hby]⟩
  obtain ⟨bx, by_, hxy_cost⟩ := hpick
  let f (v : Fin 25) : Bool := if v = x then bx else if v = y then by_ else col v
  let w (v1 v2 : Fin 25) : ℕ := if G.Adj v1 v2 ∧ f v1 = f v2 then 1 else 0
  have sy : ∀ v1 v2, w v1 v2 = w v2 v1 := fun v1 v2 => by simp [w, G.adj_comm v1 v2, eq_comm]
  have p1 := erase_total univ (mem_univ x) w sy (by simp [w])
  have p2 := erase_total (univ.erase x) hy_in w sy (by simp [w])
  have hkeep : (∑ v1 ∈ W, ∑ v2 ∈ W, w v1 v2) = ∑ v1 ∈ W, ∑ v2 ∈ W, cost v1 v2 := by
    apply sum_congr rfl; intro v1 hv1; apply sum_congr rfl; intro v2 hv2
    simp only [W, mem_erase, mem_univ, and_true] at hv1 hv2
    simp [w, cost, f, hv1.1, hv1.2, hv2.1, hv2.2]
  have hrow_y : (∑ v ∈ W, w y v) = count y by_ := by
    apply sum_congr rfl; intro v hv
    simp only [W, mem_erase, mem_univ, and_true] at hv
    simp [w, f, hv.1, hv.2, hxy.symm]
  have hrow_x : (∑ v ∈ univ.erase x, w x v) =
      (if G.Adj x y ∧ bx = by_ then 1 else 0) + count x bx := by
    rw [← add_sum_erase (univ.erase x) (w x) hy_in]
    refine congrArg₂ (· + ·) ?_ ?_
    · dsimp only [w, f]; simp only [if_true, if_neg hxy.symm]
    · apply sum_congr rfl; intro v hv
      have hv' : v ≠ y ∧ v ≠ x := by
        have := mem_erase.mp hv
        exact ⟨this.1, (mem_erase.mp this.2).1⟩
      dsimp only [w, f]; simp only [if_true, if_neg hv'.2, if_neg hv'.1]
  change (∑ v1, ∑ v2, w v1 v2) =
      (∑ v1 ∈ univ.erase x, ∑ v2 ∈ univ.erase x, w v1 v2) + 2 * (∑ v ∈ univ.erase x, w x v) at p1
  change (∑ v1 ∈ univ.erase x, ∑ v2 ∈ univ.erase x, w v1 v2) =
      (∑ v1 ∈ W, ∑ v2 ∈ W, w v1 v2) + 2 * (∑ v ∈ W, w y v) at p2
  rw [hkeep, hrow_y] at p2
  rw [p2, hrow_x] at p1
  exact ⟨f, by change (∑ v1, ∑ v2, w v1 v2) ≤ 50; omega⟩

theorem c5_A_card_le_22 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hno2 : ¬ ∃ x y : Fin 25, x ≠ y ∧ ∃ g : Fin 25 → Fin 5,
      ∀ u w, u ≠ x → u ≠ y → w ≠ x → w ≠ y → G.Adj u w →
        g u + 1 = g w ∨ g w + 1 = g u)
    (v : Fin 5 → Fin 25) :
    (univ.filter (fun u => ∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1)))).card ≤ 22 := by
  set A := univ.filter (fun u => ∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1)))
  by_contra hbig
  have hcompl : (univ \ A).card ≤ 2 := by
    have := card_sdiff_add_card_inter univ A
    simp only [univ_inter, card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨x, y, hxy, hcov⟩ : ∃ x y : Fin 25, x ≠ y ∧ ∀ u, u ≠ x → u ≠ y → u ∈ A := by
    rcases Nat.le_of_lt_succ (Nat.lt_succ_of_le hcompl) with hle2
    have hcases : (univ \ A).card = 0 ∨ (univ \ A).card = 1 ∨ (univ \ A).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
      exact ⟨0, 1, by decide, fun u _ _ => h0 (mem_univ u)⟩
    · obtain ⟨x, hx⟩ := card_eq_one.mp h1
      let y : Fin 25 := if x = 0 then 1 else 0
      refine ⟨x, y, by by_cases h : x = 0 <;> simp [y, h], fun u hu _ => ?_⟩
      by_contra huA
      have : u ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ u, huA⟩
      rw [hx, mem_singleton] at this
      exact hu this
    · obtain ⟨x, y, hxy, hset⟩ := card_eq_two.mp h2
      refine ⟨x, y, hxy, fun u hux huy => ?_⟩
      by_contra huA
      have : u ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ u, huA⟩
      rw [hset, mem_insert, mem_singleton] at this
      exact this.elim hux huy
  obtain ⟨g, hg⟩ := c5_A_hom G ht v
  apply hno2
  refine ⟨x, y, hxy, g, fun u w hux huy hwx hwy he => ?_⟩
  have huA := (mem_filter.mp (hcov u hux huy)).2
  have hwA := (mem_filter.mp (hcov w hwx hwy)).2
  exact (hg u huA).2.2 w hwA he

/-- Corollary: Under the absence of 2-apex `C5`, every 5-cycle `v` has `|A| ≤ 22` and
`∑ i : Fin 5, G.degree (v i) ≤ 47`. -/
theorem c5_deg_sum_le_47 (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hno2 : ¬ ∃ x y : Fin 25, x ≠ y ∧ ∃ g : Fin 25 → Fin 5,
      ∀ u w, u ≠ x → u ≠ y → w ≠ x → w ≠ y → G.Adj u w →
        g u + 1 = g w ∨ g w + 1 = g u)
    (v : Fin 5 → Fin 25) (hcyc : ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) :
    (univ.filter (fun u => ∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1)))).card ≤ 22 ∧
    (∑ i : Fin 5, G.degree (v i)) ≤ 47 := by
  set A := univ.filter (fun u => ∃ i : Fin 5, G.Adj u (v (i - 1)) ∧ G.Adj u (v (i + 1)))
  have hA : A.card ≤ 22 := c5_A_card_le_22 G ht hno2 v
  refine ⟨hA, ?_⟩
  have hdeg_eq : (∑ i : Fin 5, G.degree (v i)) =
      ∑ i : Fin 5, ∑ u : Fin 25, if G.Adj (v i) u then (1 : ℕ) else 0 := by
    apply sum_congr rfl; intro i _
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  have swap : (∑ i : Fin 5, ∑ u : Fin 25, if G.Adj (v i) u then (1 : ℕ) else 0) =
      ∑ u : Fin 25, ∑ i : Fin 5, if G.Adj u (v i) then (1 : ℕ) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro i _
    simp [G.adj_comm]
  have pt : ∀ u : Fin 25, (∑ i : Fin 5, if G.Adj u (v i) then (1 : ℕ) else 0) ≤
      1 + if u ∈ A then 1 else 0 := by
    intro u
    obtain ⟨hle, heq⟩ := c5_nbr_le_two G ht v hcyc u
    by_cases hu : u ∈ A
    · rw [if_pos hu]; omega
    · rw [if_neg hu]
      have hne : (∑ i : Fin 5, if G.Adj u (v i) then (1 : ℕ) else 0) ≠ 2 :=
        fun h2 => hu (mem_filter.mpr ⟨mem_univ u, heq.mp h2⟩)
      omega
  have hsum : (∑ u : Fin 25, ∑ i : Fin 5, if G.Adj u (v i) then (1 : ℕ) else 0) ≤
      25 + ∑ u : Fin 25, if u ∈ A then (1 : ℕ) else 0 := by
    simpa [sum_add_distrib] using sum_le_sum (fun u (_ : u ∈ (univ : Finset (Fin 25))) => pt u)
  have hcard : (∑ u : Fin 25, if u ∈ A then (1 : ℕ) else 0) = A.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_one]
  rw [hdeg_eq, swap]
  omega


end TwoApex

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 G ht hm hdeg hfive c5 _hA150 hA199
  have even := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum G
  by_cases h2ap : ∃ x y : Fin 25, x ≠ y ∧ ∃ g : Fin 25 → Fin 5,
      ∀ u w, u ≠ x → u ≠ y → w ≠ x → w ≠ y → G.Adj u w →
        g u + 1 = g w ∨ g w + 1 = g u
  · obtain ⟨x, y, hxy, g, hom⟩ := h2ap
    exact two_apex_c5 G ht hdeg x y hxy g hom
  by_cases s1 : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 154
  · exact sparse_hyperplane G ht s1
  by_cases s2 : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 178
  · by_cases h4 : ∀ v, 4 ≤ G.degree v
    · exact h1 G ht hm hdeg h4 hfive h2ap c5 (by omega) s2
    · push Not at h4
      obtain ⟨v, hv⟩ := h4
      have h3 := min_deg_ge_3 G hm hdeg v
      have hv_eq : (∑ w, if G.Adj v w then 1 else 0 : ℕ) = G.degree v := by
        rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
      exact deg3_close G ht hm hdeg v (by omega) s2
  · exact h2 G ht hm hdeg hfive h2ap c5 (by omega) hA199

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R2
