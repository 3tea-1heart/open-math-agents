import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-!
# Reduction for Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H4.R1.H3.R1.H3.R1.H1.R1.H4.R1.H2.R1.H3.R1.H3

Extends (4, 4, 1) L1(2, 2) L2(0, 2, 2, 0) with a common neighbor w3 = 13 of non-adjacent
vertices 0 and 7, and splits on adjacency between vertex 8 and vertex 13 (t = 0).
-/

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-- L3 branch with vertex 8 adjacent to common neighbor 13 of 0 and 7. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 → 8002 ≤ 1000 * ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card * (max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card + 1)) / 2 + min (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card) * 5 + (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) 0) →
    ∀ (f3 : Fin 23 ≃ Fin 23),
      (∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f3 i) (f3 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7))))) →
      (∀ i : Fin 23, i.val < 11 → (C.Adj (f3 i) (f3 ⟨11, by omega⟩) ↔ i.val = 9 ∨ (4 ≤ i.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 12 → (C.Adj (f3 i) (f3 ⟨12, by omega⟩) ↔ i.val = 10 ∨ (1 ≤ i.val ∧ i.val < 4) ∨ (7 ≤ i.val ∧ i.val < 9))) →
      C.Adj (f3 ⟨0, by omega⟩) (f3 ⟨13, by omega⟩) → C.Adj (f3 ⟨7, by omega⟩) (f3 ⟨13, by omega⟩) →
      (C.Adj (f3 ⟨8, by omega⟩) (f3 ⟨13, by omega⟩)) →
      ∃ g : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (g i) (g j)

/-- L3 branch with vertex 8 non-adjacent to common neighbor 13 of 0 and 7. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) → V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 → 8002 ≤ 1000 * ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card * (max (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card + 1)) / 2 + min (J.filter (C.Adj u)).card (J.filter (C.Adj v)).card) * 5 + (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) 0) →
    ∀ (f3 : Fin 23 ≃ Fin 23),
      (∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f3 i) (f3 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7))))) →
      (∀ i : Fin 23, i.val < 11 → (C.Adj (f3 i) (f3 ⟨11, by omega⟩) ↔ i.val = 9 ∨ (4 ≤ i.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 12 → (C.Adj (f3 i) (f3 ⟨12, by omega⟩) ↔ i.val = 10 ∨ (1 ≤ i.val ∧ i.val < 4) ∨ (7 ≤ i.val ∧ i.val < 9))) →
      C.Adj (f3 ⟨0, by omega⟩) (f3 ⟨13, by omega⟩) → C.Adj (f3 ⟨7, by omega⟩) (f3 ⟨13, by omega⟩) →
      (¬ C.Adj (f3 ⟨8, by omega⟩) (f3 ⟨13, by omega⟩)) →
      ∃ g : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (g i) (g j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 C hC hM hmax hno hmin f2 e12 m1 m2 m3 _ _ _ _ ⟨he12, hm1, hm2, hm3⟩ hf2 hw1 hw2
  subst he12; subst hm1; subst hm2; subst hm3
  have hne07 : f2 ⟨0, by omega⟩ ≠ f2 ⟨7, by omega⟩ := fun e => by have := congrArg Fin.val (f2.injective e); simp at this
  have hna07 : ¬ C.Adj (f2 ⟨0, by omega⟩) (f2 ⟨7, by omega⟩) := by
    rw [hf2 ⟨0, by omega⟩ ⟨7, by omega⟩ (by decide) (by dsimp; omega)]; dsimp only; omega
  obtain ⟨w, hw0, hw7⟩ := hM _ _ hne07 hna07
  let wi : Fin 23 := f2.symm w
  have hfwi : f2 wi = w := f2.apply_symm_apply w
  have hwi_ge : 13 ≤ wi.val := by
    by_contra hlt
    have hlt' : wi.val < 13 := Nat.lt_of_not_le hlt
    have h0w : C.Adj (f2 ⟨0, by omega⟩) (f2 wi) := hfwi.symm ▸ hw0
    have h7w : C.Adj (f2 ⟨7, by omega⟩) (f2 wi) := hfwi.symm ▸ hw7
    by_cases h11 : wi.val < 11
    · have h0lt : (⟨0, by omega⟩ : Fin 23) < wi := Fin.lt_def.mpr (by
        by_contra h0; have : wi = ⟨0, by omega⟩ := Fin.ext (by dsimp only at h0 ⊢; omega); exact C.irrefl (this ▸ h0w))
      have h0a := (hf2 ⟨0, by omega⟩ wi h0lt h11).mp h0w
      dsimp only at h0a
      have h7lt : (⟨7, by omega⟩ : Fin 23) < wi := Fin.lt_def.mpr (by dsimp only; omega)
      have h7b := (hf2 ⟨7, by omega⟩ wi h7lt h11).mp h7w
      dsimp only at h7b
      omega
    · by_cases heq11 : wi.val = 11
      · have : wi = ⟨11, by omega⟩ := Fin.ext heq11
        rw [this] at h0w; have h0w' := (hw1 ⟨0, by omega⟩ (by dsimp; omega)).mp h0w; dsimp only at h0w'; omega
      · have : wi = ⟨12, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this] at h0w; have h0w' := (hw2 ⟨0, by omega⟩ (by dsimp; omega)).mp h0w; dsimp only at h0w'; omega
  let f3 : Fin 23 ≃ Fin 23 := (Equiv.swap ⟨13, by omega⟩ wi).trans f2
  have hfix : ∀ x : Fin 23, x.val < 13 → f3 x = f2 x := fun x hx => by
    simp only [f3, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun e => by have := congrArg Fin.val e; dsimp only at this; omega)
      (fun e => by have := congrArg Fin.val e; omega)]
  have hf13 : f3 ⟨13, by omega⟩ = w := by simp only [f3, Equiv.trans_apply, Equiv.swap_apply_left]; exact hfwi
  have hf3 : ∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f3 i) (f3 j) ↔ (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7)))) := by
    intro i j hij hj; rw [hfix i (by have : i.val < j.val := hij; omega), hfix j (by omega)]; exact hf2 i j hij hj
  have hw1' : ∀ i : Fin 23, i.val < 11 → (C.Adj (f3 i) (f3 ⟨11, by omega⟩) ↔ i.val = 9 ∨ (4 ≤ i.val ∧ i.val < 9)) := by
    intro i hi; rw [hfix i (by omega), hfix ⟨11, by omega⟩ (by dsimp; omega), hw1 i hi]; constructor <;> intro h <;> omega
  have hw2' : ∀ i : Fin 23, i.val < 12 → (C.Adj (f3 i) (f3 ⟨12, by omega⟩) ↔ i.val = 10 ∨ (1 ≤ i.val ∧ i.val < 4) ∨ (7 ≤ i.val ∧ i.val < 9)) := by
    intro i hi; rw [hfix i (by omega), hfix ⟨12, by omega⟩ (by dsimp; omega), hw2 i hi]; constructor <;> intro h <;> omega
  have hu : C.Adj (f3 ⟨0, by omega⟩) (f3 ⟨13, by omega⟩) := by rw [hfix ⟨0, by omega⟩ (by dsimp; omega), hf13]; exact hw0
  have hv : C.Adj (f3 ⟨7, by omega⟩) (f3 ⟨13, by omega⟩) := by rw [hfix ⟨7, by omega⟩ (by dsimp; omega), hf13]; exact hw7
  by_cases h8 : C.Adj (f3 ⟨8, by omega⟩) (f3 ⟨13, by omega⟩)
  · exact h1 C hC hM hmax hno hmin f3 hf3 hw1' hw2' hu hv h8
  · exact h2 C hC hM hmax hno hmin f3 hf3 hw1' hw2' hu hv h8

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
