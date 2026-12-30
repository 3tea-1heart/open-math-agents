import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
# Reduction for Erdos1182 small_values m2 alpha = 9 (t = 0)

Splits universal-vertex count t = 0 for m2 with alpha = 9 into four key intervals.
-/

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1

/-- Order-A t = 0 key interval (lt 7003) for m2 with alpha = 9. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    let nb := fun (I : Finset (Fin 23)) (x : Fin 23) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 23)) (x y : Fin 23) => 1000 * ((nb I x).card + (nb I y).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (nb I x).card (nb I y).card * (max (nb I x).card (nb I y).card + 1)) / 2 + min (nb I x).card (nb I y).card) * 5 + (nb I x ∩ nb I y).card) 0
    ∀ (I U : Finset (Fin 23)) (x y : Fin 23),
      I.card = 9 → C.IsIndepSet (I : Set (Fin 23)) →
      U.card = 0 → (∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
      x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
      (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
      (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (nb J u).card ≤ 4 → (nb J v).card ≤ 4 → key I x y ≤ key J u v) →
      (key I x y < 7003) →
      ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Order-A t = 0 key eq 7003 for m2 with alpha = 9. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    let nb := fun (I : Finset (Fin 23)) (x : Fin 23) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 23)) (x y : Fin 23) => 1000 * ((nb I x).card + (nb I y).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (nb I x).card (nb I y).card * (max (nb I x).card (nb I y).card + 1)) / 2 + min (nb I x).card (nb I y).card) * 5 + (nb I x ∩ nb I y).card) 0
    ∀ (I U : Finset (Fin 23)) (x y : Fin 23),
      I.card = 9 → C.IsIndepSet (I : Set (Fin 23)) →
      U.card = 0 → (∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
      x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
      (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
      (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (nb J u).card ≤ 4 → (nb J v).card ≤ 4 → key I x y ≤ key J u v) →
      (key I x y = 7003) →
      ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Order-A t = 0 key eq 7004 for m2 with alpha = 9. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    let nb := fun (I : Finset (Fin 23)) (x : Fin 23) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 23)) (x y : Fin 23) => 1000 * ((nb I x).card + (nb I y).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (nb I x).card (nb I y).card * (max (nb I x).card (nb I y).card + 1)) / 2 + min (nb I x).card (nb I y).card) * 5 + (nb I x ∩ nb I y).card) 0
    ∀ (I U : Finset (Fin 23)) (x y : Fin 23),
      I.card = 9 → C.IsIndepSet (I : Set (Fin 23)) →
      U.card = 0 → (∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
      x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
      (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
      (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (nb J u).card ≤ 4 → (nb J v).card ≤ 4 → key I x y ≤ key J u v) →
      (key I x y = 7004) →
      ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Order-A t = 0 key interval (ge 8001) for m2 with alpha = 9. -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    let nb := fun (I : Finset (Fin 23)) (x : Fin 23) => I.filter (C.Adj x)
    let key := fun (I : Finset (Fin 23)) (x y : Fin 23) => 1000 * ((nb I x).card + (nb I y).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (nb I x).card (nb I y).card * (max (nb I x).card (nb I y).card + 1)) / 2 + min (nb I x).card (nb I y).card) * 5 + (nb I x ∩ nb I y).card) 0
    ∀ (I U : Finset (Fin 23)) (x y : Fin 23),
      I.card = 9 → C.IsIndepSet (I : Set (Fin 23)) →
      U.card = 0 → (∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
      x ∉ I → y ∉ I → x ≠ y → ¬ C.Adj x y →
      (nb I x).card ≤ (nb I y).card → (nb I y).card ≤ 4 →
      (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (nb J u).card ≤ 4 → (nb J v).card ≤ 4 → key I x y ≤ key J u v) →
      (8001 ≤ key I x y) →
      ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 C hC hM hmax hu hno
  obtain ⟨I, U, x, y, hIc, hIi, hUc, hUI, ox, oy, oxy, nxy, hle, h4y, hmin⟩ :=
    M2A9Size.exists_min_pair_t hC hmax hu
  let nb := fun (I : Finset (Fin 23)) (z : Fin 23) => I.filter (C.Adj z)
  let kv := fun (p q c : ℕ) => 1000 * (p + q) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max p q * (max p q + 1)) / 2 + min p q) * 5 + c) 0
  let k := kv (nb I x).card (nb I y).card (nb I x ∩ nb I y).card
  by_cases hk0 : k < 7003
  · exact h1 C hC hM hmax hno I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4y hmin hk0
  · by_cases hk1 : k = 7003
    · exact h2 C hC hM hmax hno I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4y hmin hk1
    · by_cases hk2 : k = 7004
      · exact h3 C hC hM hmax hno I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4y hmin hk2
      · have hge : 8001 ≤ k := by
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
          have hgap : ∀ p q c : Fin 5, (1 ≤ p.val ∧ p.val ≤ q.val ∧ c.val ≤ p.val ∧ 2 + c.val ≤ p.val + q.val) →
              ¬ (kv p.val q.val c.val < 7003) → kv p.val q.val c.val ≠ 7003 →
              kv p.val q.val c.val ≠ 7004 → 8001 ≤ kv p.val q.val c.val := by decide +kernel
          have hle' : (nb I x).card ≤ (nb I y).card := hle
          have h4y' : (nb I y).card ≤ 4 := h4y
          exact hgap ⟨(nb I x).card, by omega⟩ ⟨(nb I y).card, by omega⟩
            ⟨(nb I x ∩ nb I y).card, by omega⟩ ⟨h1c, hle', h5c, by dsimp; omega⟩ hk0 hk1 hk2
        exact h4 C hC hM hmax hno I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4y hmin hge

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1
