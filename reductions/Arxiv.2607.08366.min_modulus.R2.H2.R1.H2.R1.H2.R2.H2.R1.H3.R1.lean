import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-
Affine-invariant residue-profile partition of modulus-390 |E| = 3 target
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H2.R1.H3 into four subcases
according to the mod-3 and mod-5 image cardinalities of the 3-element even
subset E = B.filter (fun x => x.val % 2 = 0):
- H1: all 3 elements of E are congruent mod 3 (16 canonical E3 orbits),
- H2: E hits 2 classes mod 3 and 3 classes mod 5 (24 canonical E3 orbits),
- H3: E hits 2 classes mod 3 and at most 2 classes mod 5 (29 canonical E3 orbits),
- H4: E hits all 3 classes mod 3 (19 canonical E3 orbits).
-/

open Finset

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1

def H1 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → (0 : ZMod 390) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 3 →
    ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 3)).card = 1 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H2 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → (0 : ZMod 390) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 3 →
    ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 3)).card = 2 →
    ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 5)).card = 3 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H3 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → (0 : ZMod 390) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 3 →
    ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 3)).card = 2 →
    ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 5)).card ≤ 2 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H4 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → (0 : ZMod 390) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 3 →
    ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 3)).card = 3 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2 h3 h4 B hcard h0 hE3 hnu
  let E := B.filter (fun x => x.val % 2 = 0)
  have hEne : E.Nonempty := Finset.card_pos.mp (by dsimp only [E]; omega)
  have hge1 : 1 ≤ (E.image (fun x => x.val % 3)).card :=
    Finset.card_pos.mpr (Finset.image_nonempty.mpr hEne)
  have hle3 : (E.image (fun x => x.val % 3)).card ≤ 3 :=
    (Finset.card_image_le).trans (le_of_eq hE3)
  have hle5 : (E.image (fun x => x.val % 5)).card ≤ 3 :=
    (Finset.card_image_le).trans (le_of_eq hE3)
  dsimp only [E] at hge1 hle3 hle5
  by_cases hc1 : ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 3)).card = 1
  · exact h1 B hcard h0 hE3 hc1 hnu
  · by_cases hc2 : ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 3)).card = 2
    · by_cases hc5 : ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 5)).card = 3
      · exact h2 B hcard h0 hE3 hc2 hc5 hnu
      · exact h3 B hcard h0 hE3 hc2 (by omega) hnu
    · exact h4 B hcard h0 hE3 (by omega) hnu

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1
