import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-!
# Reduction for Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H4.R1.H3.R1.H3.R1.H1.R1.H4.R1.H2.R1.H3

Extends (4, 4, 1) L1(2, 2) to L2 and isolates subcases L2(0, 1, 2, 0) and L2(0, 2, 2, 0) (t = 0).
-/

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1

/-- L2 cases of (4, 4, 1) L1(2, 2) excluding (0, 1, 2, 0) and (0, 2, 2, 0). -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 → 8002 ≤ 1000 * ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card * (max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card + 1)) / 2 + min (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card) * 5 + (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) 0) →
    ∀ (f2 : Fin 23 ≃ Fin 23) (e12 m1 m2 m3 : ℕ), e12 ≤ 1 → m1 ≤ 2 → m2 ≤ (if e12 = 1 then 0 else 2) → m3 ≤ 0 → (¬ (e12 = 0 ∧ m1 = 1 ∧ m2 = 2 ∧ m3 = 0) ∧ ¬ (e12 = 0 ∧ m1 = 2 ∧ m2 = 2 ∧ m3 = 0)) →
      (∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f2 i) (f2 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7))))) →
      (∀ i : Fin 23, i.val < 11 → (C.Adj (f2 i) (f2 ⟨11, by omega⟩) ↔ i.val = 9 ∨ i.val = 4 ∨ (5 ≤ i.val ∧ i.val < 7) ∨ (7 ≤ i.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 12 → (C.Adj (f2 i) (f2 ⟨12, by omega⟩) ↔ i.val = 10 ∨ i.val = 1 ∨ (e12 = 1 ∧ i.val = 11) ∨ (2 ≤ i.val ∧ i.val < 2 + m1) ∨ (e12 = 0 ∧ 7 ≤ i.val ∧ i.val < 7 + m2))) →
      ∃ g : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (g i) (g j)

/-- L2(0, 1, 2, 0) case of (4, 4, 1) L1(2, 2). -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 → 8002 ≤ 1000 * ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card * (max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card + 1)) / 2 + min (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card) * 5 + (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) 0) →
    ∀ (f2 : Fin 23 ≃ Fin 23) (e12 m1 m2 m3 : ℕ), e12 ≤ 1 → m1 ≤ 2 → m2 ≤ (if e12 = 1 then 0 else 2) → m3 ≤ 0 → (e12 = 0 ∧ m1 = 1 ∧ m2 = 2 ∧ m3 = 0) →
      (∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f2 i) (f2 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7))))) →
      (∀ i : Fin 23, i.val < 11 → (C.Adj (f2 i) (f2 ⟨11, by omega⟩) ↔ i.val = 9 ∨ i.val = 4 ∨ (5 ≤ i.val ∧ i.val < 7) ∨ (7 ≤ i.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 12 → (C.Adj (f2 i) (f2 ⟨12, by omega⟩) ↔ i.val = 10 ∨ i.val = 1 ∨ (e12 = 1 ∧ i.val = 11) ∨ (2 ≤ i.val ∧ i.val < 2 + m1) ∨ (e12 = 0 ∧ 7 ≤ i.val ∧ i.val < 7 + m2))) →
      ∃ g : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (g i) (g j)

/-- L2(0, 2, 2, 0) case of (4, 4, 1) L1(2, 2). -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 → 8002 ≤ 1000 * ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card * (max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card + 1)) / 2 + min (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card) * 5 + (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) 0) →
    ∀ (f2 : Fin 23 ≃ Fin 23) (e12 m1 m2 m3 : ℕ), e12 ≤ 1 → m1 ≤ 2 → m2 ≤ (if e12 = 1 then 0 else 2) → m3 ≤ 0 → (e12 = 0 ∧ m1 = 2 ∧ m2 = 2 ∧ m3 = 0) →
      (∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f2 i) (f2 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7))))) →
      (∀ i : Fin 23, i.val < 11 → (C.Adj (f2 i) (f2 ⟨11, by omega⟩) ↔ i.val = 9 ∨ i.val = 4 ∨ (5 ≤ i.val ∧ i.val < 7) ∨ (7 ≤ i.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 12 → (C.Adj (f2 i) (f2 ⟨12, by omega⟩) ↔ i.val = 10 ∨ i.val = 1 ∨ (e12 = 1 ∧ i.val = 11) ∨ (2 ≤ i.val ∧ i.val < 2 + m1) ∨ (e12 = 0 ∧ 7 ≤ i.val ∧ i.val < 7 + m2))) →
      ∃ g : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (g i) (g j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 C hC hM hmax hno hmin f1 k1 k2 _ _ ⟨hk1e, hk2e⟩ hf1 hw1
  subst hk1e; subst hk2e
  have hf1_0 : ∀ i j : Fin 23, i < j → j.val < 11 + 0 → (C.Adj (f1 i) (f1 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 4 + 4 - 1))) ∨ (11 ≤ j.val ∧ i.val < 9)) := by
    intro i j hij hj; rw [hf1 i j hij hj]; constructor <;> intro h <;> omega
  have hw1_0 : ∀ i : Fin 23, i.val < 11 + 0 → (C.Adj (f1 i) (f1 ⟨11 + 0, by omega⟩) ↔ i.val = 9 ∨ i.val = 4 ∨ (4 + 1 ≤ i.val ∧ i.val < 4 + 1 + 2) ∨ (4 + 4 - 1 ≤ i.val ∧ i.val < 4 + 4 - 1 + 2)) := fun i hi => hw1 i hi
  obtain ⟨f2, e12, m1, m2, m3, he12, hm1, hm2, hm3, hf2, hw1', hw2⟩ :=
    M2A9Size.extend_l2 hC hM (t := 0) (p := 4) (q := 4) (c := 1) (k1 := 2) (k2 := 2)
      (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) f1 hf1_0 hw1_0
  have hf2' : ∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f2 i) (f2 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7)))) := by
    intro i j hij hj; rw [hf2 i j hij hj]; constructor <;> intro h <;> omega
  have hw1'' : ∀ i : Fin 23, i.val < 11 → (C.Adj (f2 i) (f2 ⟨11, by omega⟩) ↔ i.val = 9 ∨ i.val = 4 ∨ (5 ≤ i.val ∧ i.val < 7) ∨ (7 ≤ i.val ∧ i.val < 9)) := fun i hi => hw1' i hi
  have hw2'' : ∀ i : Fin 23, i.val < 12 → (C.Adj (f2 i) (f2 ⟨12, by omega⟩) ↔ i.val = 10 ∨ i.val = 1 ∨ (e12 = 1 ∧ i.val = 11) ∨ (2 ≤ i.val ∧ i.val < 2 + m1) ∨ (e12 = 0 ∧ 7 ≤ i.val ∧ i.val < 7 + m2)) := by
    intro i hi; rw [show (⟨12, by omega⟩ : Fin 23) = ⟨12 + 0, by omega⟩ from rfl, hw2 i hi]; constructor <;> intro h <;> omega
  by_cases hc1 : e12 = 0 ∧ m1 = 1 ∧ m2 = 2 ∧ m3 = 0
  · exact h2 C hC hM hmax hno hmin f2 e12 m1 m2 m3 he12 hm1 hm2 (by omega) hc1 hf2' hw1'' hw2''
  · by_cases hc2 : e12 = 0 ∧ m1 = 2 ∧ m2 = 2 ∧ m3 = 0
    · exact h3 C hC hM hmax hno hmin f2 e12 m1 m2 m3 he12 hm1 hm2 (by omega) hc2 hf2' hw1'' hw2''
    · exact h1 C hC hM hmax hno hmin f2 e12 m1 m2 m3 he12 hm1 hm2 (by omega) ⟨hc1, hc2⟩ hf2' hw1'' hw2''

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
