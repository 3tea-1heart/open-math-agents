import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-
Cardinality split of Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4
into exactly four odd mod-3 outsiders (H1) versus at least five odd mod-3 outsiders (H2).
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ B : Finset (ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (∀ x ∈ B, x.val % 2 = 0 → x = 0) →
    (B.filter (fun x => x.val % 3 ≠ 0)).card = 4 →
    False

def H2 : Prop :=
  ∀ B : Finset (ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (∀ x ∈ B, x.val % 2 = 0 → x = 0) →
    5 ≤ (B.filter (fun x => x.val % 3 ≠ 0)).card →
    False

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1.H4 := by
  intro h1 h2 B hcard h0 hnu hnc hev houts
  by_cases h4 : (B.filter (fun x => x.val % 3 ≠ 0)).card = 4
  · exact h1 B hcard h0 hnu hnc hev h4
  · exact h2 B hcard h0 hnu hnc hev (by omega)

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1
