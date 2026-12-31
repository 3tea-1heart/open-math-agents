import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-
Affine-invariant residue-profile partition of modulus-390 |E| = 4 target
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H2.R1.H4 into four balanced
subcases according to the mod-3 and mod-5 fiber structure of the 4-element even
subset E = B.filter (fun x => x.val % 2 = 0):
- H1: E hits all 3 residue classes mod 3 (profile (2,1,1); 468 canonical E4 orbits),
- H2: E hits at most 2 classes mod 3 with no fiber of size 3 (profiles (4) and (2,2);
  510 canonical E4 orbits),
- H3: E has a mod-3 fiber of size 3 (profile (3,1)) and hits exactly 3 classes mod 5
  (501 canonical E4 orbits),
- H4: E has a mod-3 fiber of size 3 (profile (3,1)) and hits != 3 classes mod 5
  (373 canonical E4 orbits).
-/

open Finset

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1

def H1 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → (0 : ZMod 390) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 4 →
    ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 3)).card = 3 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H2 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → (0 : ZMod 390) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 4 →
    ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 3)).card ≤ 2 →
    (∀ r < 3, ((B.filter (fun x => x.val % 2 = 0)).filter (fun x => x.val % 3 = r)).card ≠ 3) →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H3 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → (0 : ZMod 390) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 4 →
    (∃ r < 3, ((B.filter (fun x => x.val % 2 = 0)).filter (fun x => x.val % 3 = r)).card = 3) →
    ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 5)).card = 3 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

def H4 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → (0 : ZMod 390) ∈ B →
    (B.filter (fun x => x.val % 2 = 0)).card = 4 →
    (∃ r < 3, ((B.filter (fun x => x.val % 2 = 0)).filter (fun x => x.val % 3 = r)).card = 3) →
    ((B.filter (fun x => x.val % 2 = 0)).image (fun x => x.val % 5)).card ≠ 3 →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y - x)) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x - a)) = ∑ x ∈ T, (x - a)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1.H4 := by
  intro h1 h2 h3 h4 B hcard h0 hE4 hnu
  let E := B.filter (fun x => x.val % 2 = 0)
  have hsub3 : E.image (fun x => x.val % 3) ⊆ ({0, 1, 2} : Finset ℕ) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
    have : x.val % 3 < 3 := Nat.mod_lt _ (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hle3 : (E.image (fun x => x.val % 3)).card ≤ 3 :=
    (Finset.card_le_card hsub3).trans (by decide)
  by_cases hc3 : (E.image (fun x => x.val % 3)).card = 3
  · exact h1 B hcard h0 hE4 hc3 hnu
  · have hle2 : (E.image (fun x => x.val % 3)).card ≤ 2 := by omega
    by_cases hfib : ∃ r < 3, (E.filter (fun x => x.val % 3 = r)).card = 3
    · by_cases hc5 : (E.image (fun x => x.val % 5)).card = 3
      · exact h3 B hcard h0 hE4 hfib hc5 hnu
      · exact h4 B hcard h0 hE4 hfib hc5 hnu
    · push Not at hfib
      exact h2 B hcard h0 hE4 hle2 hfib hnu

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1_H4_R1
