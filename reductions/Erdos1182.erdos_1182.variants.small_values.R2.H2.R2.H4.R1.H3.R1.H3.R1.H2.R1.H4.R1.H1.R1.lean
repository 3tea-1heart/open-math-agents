import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-
Erdos 1182 small_values m2 (alpha = 9, t = 1) resolution-DAG reduction/proof.

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1

private theorem hR1_ok : ∀ a b : Fin 23, (0x7fc0003880000f00100000200000600000c0000180000280000500000a00001c00000000000000000000000000000000000000000000000000000000000000000000c00002e38006f80006ff000efe000efc001ef8003ef000bee0017ec002fe8001fe : ℕ).testBit (23 * a + b) = true →
    a ≠ b ∧ max a.val b.val < 12 ∧ ¬ ((max a.val b.val = 9 ∧ min a.val b.val < 4) ∨ (max a.val b.val = 10 ∧ (min a.val b.val < 1 ∨ (4 ≤ min a.val b.val ∧ min a.val b.val < 7))) ∨ (11 ≤ max a.val b.val ∧ min a.val b.val < 9)) := by decide +kernel

private theorem hR2_ok : ∀ a b : Fin 23, (0x7fc0003880000f00100000200000600000c0000180000280000500000a00001c00000000000000000000000000000000000000000000000000000000000000000000c00002e38006f80006ff000efe000efc001ef8003ef000bee0017ec002fe8001fe : ℕ).testBit (529 + (23 * a + b)) = true →
    a ≠ b ∧ max a.val b.val < 12 ∧ ((max a.val b.val = 9 ∧ min a.val b.val < 4) ∨ (max a.val b.val = 10 ∧ (min a.val b.val < 1 ∨ (4 ≤ min a.val b.val ∧ min a.val b.val < 7))) ∨ (11 ≤ max a.val b.val ∧ min a.val b.val < 9)) := by decide +kernel

def H1 : Prop :=
∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
  (∀ u v, u≠v → ¬C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
  (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
  ¬(∃ I U : Finset (Fin 23), I.card=9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card=2 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
  (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card=9 → C.IsIndepSet (J : Set (Fin 23)) → V.card=1 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u∉J → v∉J → u≠v → ¬C.Adj u v → let nu := J.filter (C.Adj u); let nv := J.filter (C.Adj v); nu.card ≤ 4 → nv.card ≤ 4 → 8 ≤ nu.card + nv.card ∧ (nu.card + nv.card = 8 → 1 ≤ (nu ∩ nv).card)) →
  let A : ℕ → Prop := fun M => ∃ f : Fin 23 ≃ Fin 23, (∀ a b : Fin 23, M.testBit (23*a+b)=true → ¬C.Adj (f a) (f b)) ∧ (∀ a b : Fin 23, M.testBit (529+(23*a+b))=true → C.Adj (f a) (f b))
  A 0x10078043f0000b1c0007fc0083880200f00700000e00001600002c0000580001680002d00005a00009c000000000000000000000000000000000000000000000000007fc000e07806a7100ec0001ae3802ef80046ff008efe014efc029ef8053ef004bee0097ec012fe8031fe → ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

def H2 : Prop :=
∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
  (∀ u v, u≠v → ¬C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
  (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
  ¬(∃ I U : Finset (Fin 23), I.card=9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card=2 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
  (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card=9 → C.IsIndepSet (J : Set (Fin 23)) → V.card=1 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u∉J → v∉J → u≠v → ¬C.Adj u v → let nu := J.filter (C.Adj u); let nv := J.filter (C.Adj v); nu.card ≤ 4 → nv.card ≤ 4 → 8 ≤ nu.card + nv.card ∧ (nu.card + nv.card = 8 → 1 ≤ (nu ∩ nv).card)) →
  let A : ℕ → Prop := fun M => ∃ f : Fin 23 ≃ Fin 23, (∀ a b : Fin 23, M.testBit (23*a+b)=true → ¬C.Adj (f a) (f b)) ∧ (∀ a b : Fin 23, M.testBit (529+(23*a+b))=true → C.Adj (f a) (f b))
  (∀ M ∈ ([0x10078043f0000b1c0007fc0083880200f00700000e00001600002c0000580001680002d00005a00009c000000000000000000000000000000000000000000000000007fc000e07806a7100ec0001ae3802ef80046ff008efe014efc029ef8053ef004bee0097ec012fe8031fe] : List ℕ), ¬A M) → A 0x2010f800400f8003f0000b1c0007fc0083880a00f01700002e0000560000ac0000d80001680002d00005a00029c000000000000000000000000000000000000004e0000783e04ff8006e0780ea7103ec0007ae380aef80046ff008efe014efc029ef8093ef014bee0297ec052fe80b1fe → ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

def H3 : Prop :=
∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
  (∀ u v, u≠v → ¬C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
  (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
  ¬(∃ I U : Finset (Fin 23), I.card=9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card=2 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
  (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card=9 → C.IsIndepSet (J : Set (Fin 23)) → V.card=1 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u∉J → v∉J → u≠v → ¬C.Adj u v → let nu := J.filter (C.Adj u); let nv := J.filter (C.Adj v); nu.card ≤ 4 → nv.card ≤ 4 → 8 ≤ nu.card + nv.card ∧ (nu.card + nv.card = 8 → 1 ≤ (nu ∩ nv).card)) →
  let A : ℕ → Prop := fun M => ∃ f : Fin 23 ≃ Fin 23, (∀ a b : Fin 23, M.testBit (23*a+b)=true → ¬C.Adj (f a) (f b)) ∧ (∀ a b : Fin 23, M.testBit (529+(23*a+b))=true → C.Adj (f a) (f b))
  (∀ M ∈ ([0x10078043f0000b1c0007fc0083880200f00700000e00001600002c0000580001680002d00005a00009c000000000000000000000000000000000000000000000000007fc000e07806a7100ec0001ae3802ef80046ff008efe014efc029ef8053ef004bee0097ec012fe8031fe,0x2010f800400f8003f0000b1c0007fc0083880a00f01700002e0000560000ac0000d80001680002d00005a00029c000000000000000000000000000000000000004e0000783e04ff8006e0780ea7103ec0007ae380aef80046ff008efe014efc029ef8093ef014bee0297ec052fe80b1fe] : List ℕ), ¬A M) → A 0x102e0040a38003f0000b1c0007fc0083880200f00f00002e0000360000ac0001580002680002d00005a00009c000000000000000000000000000000000000000000007e8e00fae006e0780ea7101ec0003ae3806ef80086ff008efe024efc029ef8053ef00cbee0297ec052fe80b1fe → ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

def H4 : Prop :=
∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
  (∀ u v, u≠v → ¬C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
  (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
  ¬(∃ I U : Finset (Fin 23), I.card=9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card=2 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
  (∀ (J V : Finset (Fin 23)) (u v : Fin 23), J.card=9 → C.IsIndepSet (J : Set (Fin 23)) → V.card=1 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) → u∉J → v∉J → u≠v → ¬C.Adj u v → let nu := J.filter (C.Adj u); let nv := J.filter (C.Adj v); nu.card ≤ 4 → nv.card ≤ 4 → 8 ≤ nu.card + nv.card ∧ (nu.card + nv.card = 8 → 1 ≤ (nu ∩ nv).card)) →
  let A : ℕ → Prop := fun M => ∃ f : Fin 23 ≃ Fin 23, (∀ a b : Fin 23, M.testBit (23*a+b)=true → ¬C.Adj (f a) (f b)) ∧ (∀ a b : Fin 23, M.testBit (529+(23*a+b))=true → C.Adj (f a) (f b))
  (∀ M ∈ ([0x10078043f0000b1c0007fc0083880200f00700000e00001600002c0000580001680002d00005a00009c000000000000000000000000000000000000000000000000007fc000e07806a7100ec0001ae3802ef80046ff008efe014efc029ef8053ef004bee0097ec012fe8031fe,0x2010f800400f8003f0000b1c0007fc0083880a00f01700002e0000560000ac0000d80001680002d00005a00029c000000000000000000000000000000000000004e0000783e04ff8006e0780ea7103ec0007ae380aef80046ff008efe014efc029ef8093ef014bee0297ec052fe80b1fe,0x102e0040a38003f0000b1c0007fc0083880200f00f00002e0000360000ac0001580002680002d00005a00009c000000000000000000000000000000000000000000007e8e00fae006e0780ea7101ec0003ae3806ef80086ff008efe024efc029ef8053ef00cbee0297ec052fe80b1fe] : List ℕ), ¬A M) → A 0x7fc0003880000f00100000200000600000c0000180000280000500000a00001c00000000000000000000000000000000000000000000000000000000000000000000c00002e38006f80006ff000efe000efc001ef8003ef000bee0017ec002fe8001fe → ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j → (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 C hC hM hmax hno
  dsimp only
  intro I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4y hmin hlo hhi
  have hm' : ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ I.card := hIc ▸ hmax
  have hl1 : 1 ≤ (I.filter (C.Adj x)).card := by
    simpa using M2A9DagSound.hall (J := {x}) hIi hm' (by simp [SimpleGraph.IsIndepSet]) (by simpa using ox)
  have hl2 := M2A9DagSound.hall (J := {x, y}) hIi hm' (by
    simpa [SimpleGraph.IsIndepSet, Set.pairwise_insert, C.adj_comm y x] using fun _ => nxy) (by simp [ox, oy])
  rw [Finset.card_pair oxy] at hl2
  replace hl2 := hl2.trans (Finset.card_le_card (t := I.filter (C.Adj x) ∪ I.filter (C.Adj y)) fun z hz => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left] at hz ⊢; tauto)
  have hl3 := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
  have hl5 := Finset.card_le_card (Finset.inter_subset_left (s₁ := I.filter (C.Adj x)) (s₂ := I.filter (C.Adj y)))
  have huniq : ∀ a b d : Fin 5, 1 ≤ a.val → a.val ≤ b.val → d.val ≤ a.val → 2 + d.val ≤ a.val + b.val →
      8002 ≤ 1000 * ((a.val) + (b.val)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (a.val) (b.val) * (max (a.val) (b.val) + 1)) / 2 + min (a.val) (b.val)) * 5 + (d.val)) 0 → 1000 * ((a.val) + (b.val)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (a.val) (b.val) * (max (a.val) (b.val) + 1)) / 2 + min (a.val) (b.val)) * 5 + (d.val)) 0 < 8003 → a.val = 4 ∧ b.val = 4 ∧ d.val = 1 := by decide
  obtain ⟨hp, hq, hc⟩ := huniq ⟨(I.filter (C.Adj x)).card, by omega⟩ ⟨(I.filter (C.Adj y)).card, by omega⟩
    ⟨(I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card, by omega⟩ hl1 hle hl5 (by dsimp only; omega) hlo hhi
  dsimp only at hp hq hc
  have hmin_s : ∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 1 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      let nu := J.filter (C.Adj u)
      let nv := J.filter (C.Adj v)
      nu.card ≤ 4 → nv.card ≤ 4 →
      8 ≤ nu.card + nv.card ∧ (nu.card + nv.card = 8 → 1 ≤ (nu ∩ nv).card) := by
    intro J V u v a1 a2 a3 a4 a5 a6 a7 a8
    dsimp only
    intro a9 a10
    have hle_k := hmin J V u v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have hkeq : 1000 * (((I.filter (C.Adj x)).card) + ((I.filter (C.Adj y)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) * (max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) + 1)) / 2 + min ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card)) * 5 + ((I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)) 0 = 8002 := by rw [hp, hq, hc]; decide
    have hge : 8002 ≤ 1000 * (((J.filter (C.Adj u)).card) + ((J.filter (C.Adj v)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) * (max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) + 1)) / 2 + min ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card)) * 5 + ((J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card)) 0 := hkeq ▸ hle_k
    have hd1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := J.filter (C.Adj u)) (s₂ := J.filter (C.Adj v)))
    have hd2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := J.filter (C.Adj u)) (s₂ := J.filter (C.Adj v)))
    have hbr : ∀ a b d : Fin 5, d.val ≤ a.val → d.val ≤ b.val →
        8002 ≤ 1000 * ((a.val) + (b.val)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (a.val) (b.val) * (max (a.val) (b.val) + 1)) / 2 + min (a.val) (b.val)) * 5 + (d.val)) 0 → 8 ≤ a.val + b.val ∧ (a.val + b.val = 8 → 1 ≤ d.val) := by decide
    simpa only using hbr ⟨(J.filter (C.Adj u)).card, by omega⟩ ⟨(J.filter (C.Adj v)).card, by omega⟩
      ⟨(J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card, by omega⟩ hd1 hd2 hge
  obtain ⟨f0, hf0⟩ := M2A9Size.exists_labelling_t hC (t := 1) (by norm_num) hIc hIi hUc hUI ox oy oxy nxy
    (by omega) (by omega) (by omega) (by omega) hp hq hc
  have hf0' : ∀ a b : Fin 23, a ≠ b → max a.val b.val < 12 → (C.Adj (f0 a) (f0 b) ↔ ((max a.val b.val = 9 ∧ min a.val b.val < 4) ∨ (max a.val b.val = 10 ∧ (min a.val b.val < 1 ∨ (4 ≤ min a.val b.val ∧ min a.val b.val < 7))) ∨ (11 ≤ max a.val b.val ∧ min a.val b.val < 9))) := by
    intro a b hab hm
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle' : a.val ≤ b.val := hlt.le
      rw [max_eq_right hle'] at hm ⊢; rw [min_eq_left hle']; exact hf0 a b hlt hm
    · have hle' : b.val ≤ a.val := hgt.le
      rw [max_eq_left hle'] at hm ⊢; rw [min_eq_right hle', C.adj_comm]; exact hf0 b a hgt hm
  by_contra hE
  have hc0 : ¬ (∃ f : Fin 23 ≃ Fin 23, (∀ a b : Fin 23, (0x10078043f0000b1c0007fc0083880200f00700000e00001600002c0000580001680002d00005a00009c000000000000000000000000000000000000000000000000007fc000e07806a7100ec0001ae3802ef80046ff008efe014efc029ef8053ef004bee0097ec012fe8031fe : ℕ).testBit (23 * a + b) = true → ¬ C.Adj (f a) (f b)) ∧ (∀ a b : Fin 23, (0x10078043f0000b1c0007fc0083880200f00700000e00001600002c0000580001680002d00005a00009c000000000000000000000000000000000000000000000000007fc000e07806a7100ec0001ae3802ef80046ff008efe014efc029ef8053ef004bee0097ec012fe8031fe : ℕ).testBit (529 + (23 * a + b)) = true → C.Adj (f a) (f b))) :=
    fun hf => hE (h1 C hC hM hmax hno hmin_s hf)
  have hc1 : ¬ (∃ f : Fin 23 ≃ Fin 23, (∀ a b : Fin 23, (0x2010f800400f8003f0000b1c0007fc0083880a00f01700002e0000560000ac0000d80001680002d00005a00029c000000000000000000000000000000000000004e0000783e04ff8006e0780ea7103ec0007ae380aef80046ff008efe014efc029ef8093ef014bee0297ec052fe80b1fe : ℕ).testBit (23 * a + b) = true → ¬ C.Adj (f a) (f b)) ∧ (∀ a b : Fin 23, (0x2010f800400f8003f0000b1c0007fc0083880a00f01700002e0000560000ac0000d80001680002d00005a00029c000000000000000000000000000000000000004e0000783e04ff8006e0780ea7103ec0007ae380aef80046ff008efe014efc029ef8093ef014bee0297ec052fe80b1fe : ℕ).testBit (529 + (23 * a + b)) = true → C.Adj (f a) (f b))) :=
    fun hf => hE (h2 C hC hM hmax hno hmin_s (by intro M hM'; rw [List.mem_singleton.mp hM']; exact hc0) hf)
  have hc2 : ¬ (∃ f : Fin 23 ≃ Fin 23, (∀ a b : Fin 23, (0x102e0040a38003f0000b1c0007fc0083880200f00f00002e0000360000ac0001580002680002d00005a00009c000000000000000000000000000000000000000000007e8e00fae006e0780ea7101ec0003ae3806ef80086ff008efe024efc029ef8053ef00cbee0297ec052fe80b1fe : ℕ).testBit (23 * a + b) = true → ¬ C.Adj (f a) (f b)) ∧ (∀ a b : Fin 23, (0x102e0040a38003f0000b1c0007fc0083880200f00f00002e0000360000ac0001580002680002d00005a00009c000000000000000000000000000000000000000000007e8e00fae006e0780ea7101ec0003ae3806ef80086ff008efe024efc029ef8053ef00cbee0297ec052fe80b1fe : ℕ).testBit (529 + (23 * a + b)) = true → C.Adj (f a) (f b))) :=
    fun hf => hE (h3 C hC hM hmax hno hmin_s (by intro M hM'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hM'; rcases hM' with rfl | rfl <;> assumption) hf)
  exact hE (h4 C hC hM hmax hno hmin_s (by intro M hM'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hM'; rcases hM' with rfl | rfl | rfl <;> assumption)
    ⟨f0, fun a b h => by obtain ⟨e1, e2, e3⟩ := hR1_ok a b h; exact fun ha => e3 ((hf0' a b e1 e2).mp ha),
         fun a b h => by obtain ⟨e1, e2, e3⟩ := hR2_ok a b h; exact (hf0' a b e1 e2).mpr e3⟩)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
