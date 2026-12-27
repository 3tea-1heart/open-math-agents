import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
import Mathlib

/-!
# Reduction for Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H4.R1.H3.R1.H3.R1.H1.R1.H4.R1.H2

Extends triple (4, 4, 1) to L1 and splits into small L1 cases, L1(1, 2), and L1(2, 2) (t = 0).
-/

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1

/-- L1 cases of (4, 4, 1) excluding (1, 2) and (2, 2). -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 → 8002 ≤ 1000 * ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card * (max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card + 1)) / 2 + min (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card) * 5 + (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) 0) →
    ∀ (f1 : Fin 23 ≃ Fin 23) (k1 k2 : ℕ), k1 ≤ 2 → k2 ≤ 2 → (¬ (k1 = 1 ∧ k2 = 2) ∧ ¬ (k1 = 2 ∧ k2 = 2)) →
      (∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f1 i) (f1 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7))))) →
      (∀ i : Fin 23, i.val < 11 → (C.Adj (f1 i) (f1 ⟨11, by omega⟩) ↔ i.val = 9 ∨ i.val = 4 ∨ (5 ≤ i.val ∧ i.val < 5 + k1) ∨ (7 ≤ i.val ∧ i.val < 7 + k2))) →
      ∃ g : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (g i) (g j)

/-- L1(1, 2) case of (4, 4, 1). -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 → 8002 ≤ 1000 * ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card * (max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card + 1)) / 2 + min (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card) * 5 + (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) 0) →
    ∀ (f1 : Fin 23 ≃ Fin 23) (k1 k2 : ℕ), k1 ≤ 2 → k2 ≤ 2 → (k1 = 1 ∧ k2 = 2) →
      (∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f1 i) (f1 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7))))) →
      (∀ i : Fin 23, i.val < 11 → (C.Adj (f1 i) (f1 ⟨11, by omega⟩) ↔ i.val = 9 ∨ i.val = 4 ∨ (5 ≤ i.val ∧ i.val < 5 + k1) ∨ (7 ≤ i.val ∧ i.val < 7 + k2))) →
      ∃ g : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (g i) (g j)

/-- L1(2, 2) case of (4, 4, 1). -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 → 8002 ≤ 1000 * ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card * (max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card + 1)) / 2 + min (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card) * 5 + (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) 0) →
    ∀ (f1 : Fin 23 ≃ Fin 23) (k1 k2 : ℕ), k1 ≤ 2 → k2 ≤ 2 → (k1 = 2 ∧ k2 = 2) →
      (∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f1 i) (f1 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7))))) →
      (∀ i : Fin 23, i.val < 11 → (C.Adj (f1 i) (f1 ⟨11, by omega⟩) ↔ i.val = 9 ∨ i.val = 4 ∨ (5 ≤ i.val ∧ i.val < 5 + k1) ∨ (7 ≤ i.val ∧ i.val < 7 + k2))) →
      ∃ g : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (g i) (g j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 C hC hM hmax hno
  dsimp only
  intro I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4 hmin hk
  let nb := fun (I : Finset (Fin 23)) (z : Fin 23) => I.filter (C.Adj z)
  let kv := fun (p q c : ℕ) => 1000 * (p + q) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max p q * (max p q + 1)) / 2 + min p q) * 5 + c) 0
  have hm' : ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ I.card := hIc ▸ hmax
  have h1c : 1 ≤ (nb I x).card := by
    simpa [nb] using M2A9DagSound.hall (J := {x}) hIi hm' (by simp [SimpleGraph.IsIndepSet]) (by simpa using ox)
  have h2c := M2A9DagSound.hall (J := {x, y}) hIi hm' (by
    simpa [SimpleGraph.IsIndepSet, Set.pairwise_insert, C.adj_comm y x] using fun _ => nxy) (by simp [ox, oy])
  rw [Finset.card_pair oxy] at h2c
  replace h2c := h2c.trans (Finset.card_le_card (t := nb I x ∪ nb I y) fun z hz => by
    simp only [nb, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left] at hz ⊢; tauto)
  have h3c := Finset.card_union_add_card_inter (nb I x) (nb I y)
  have h5c := Finset.card_le_card (Finset.inter_subset_left (s₁ := nb I x) (s₂ := nb I y))
  have huniq : ∀ p' q' c' : Fin 5, (1 ≤ p'.val ∧ p'.val ≤ q'.val ∧ c'.val ≤ p'.val ∧ 2 + c'.val ≤ p'.val + q'.val) →
      kv p'.val q'.val c'.val = 8002 → p'.val = 4 ∧ q'.val = 4 ∧ c'.val = 1 := by decide +kernel
  have hle' : (nb I x).card ≤ (nb I y).card := hle
  have h4' : (nb I y).card ≤ 4 := h4
  obtain ⟨hp_eq, hq_eq, hc_eq⟩ := huniq ⟨(nb I x).card, by omega⟩ ⟨(nb I y).card, by omega⟩
    ⟨(nb I x ∩ nb I y).card, by omega⟩ ⟨h1c, hle', h5c, by dsimp; omega⟩ hk
  dsimp only [nb] at hp_eq hq_eq hc_eq
  obtain ⟨f, hf⟩ := M2A9Size.exists_labelling_t hC (t := 0) (by norm_num) hIc hIi hUc hUI ox oy oxy nxy
    (p := 4) (q := 4) (c := 1) (by omega) (by omega) (by omega) (by omega) hp_eq hq_eq hc_eq
  obtain ⟨f1, k1, k2, hk1, hk2, hf1, hw1⟩ := M2A9Size.extend_l1 hC hM (t := 0) (p := 4) (q := 4) (c := 1)
    (by norm_num) (by omega) (by omega) (by omega) f hf
  have hmin' : ∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (nb J u).card ≤ 4 → (nb J v).card ≤ 4 → 8002 ≤ kv (nb J u).card (nb J v).card (nb J u ∩ nb J v).card := by
    intro J V u v hJc hJi hVc hVJ ou ov ouv nuv hu4 hv4
    rw [← hk]; exact hmin J V u v hJc hJi hVc hVJ ou ov ouv nuv hu4 hv4
  have hf1' : ∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f1 i) (f1 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7)))) := by
    intro i j hij hj; rw [hf1 i j hij hj]; constructor <;> intro h <;> omega
  have hw1' : ∀ i : Fin 23, i.val < 11 → (C.Adj (f1 i) (f1 ⟨11, by omega⟩) ↔ i.val = 9 ∨ i.val = 4 ∨ (5 ≤ i.val ∧ i.val < 5 + k1) ∨ (7 ≤ i.val ∧ i.val < 7 + k2)) := fun i hi => hw1 i hi
  by_cases h12 : k1 = 1 ∧ k2 = 2
  · exact h2 C hC hM hmax hno hmin' f1 k1 k2 (by omega) (by omega) h12 hf1' hw1'
  · by_cases h22 : k1 = 2 ∧ k2 = 2
    · exact h3 C hC hM hmax hno hmin' f1 k1 k2 (by omega) (by omega) h22 hf1' hw1'
    · exact h1 C hC hM hmax hno hmin' f1 k1 k2 (by omega) (by omega) ⟨h12, h22⟩ hf1' hw1'

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
