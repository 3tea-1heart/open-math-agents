import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-
Case split of Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H2
by the minimal odd mod-3 outsider b1.val <= 55 (H1) versus 55 < b1.val (H2).
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e b1 : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 = 0) →
    e ∈ B → e ≠ 0 → e.val % 2 = 0 →
    (∀ x ∈ B, x ≠ 0 → x.val % 2 = 0 → e.val ≤ x.val) →
    3 ≤ (B.filter (fun x => x.val % 3 ≠ 0)).card →
    b1 ∈ B → b1.val % 3 ≠ 0 →
    b1.val ≤ ((155 : ZMod 462) * b1).val →
    (∀ x ∈ B, x.val % 3 ≠ 0 → b1.val ≤ x.val) →
    b1.val ≤ 55 →
    False

def H2 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e b1 : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 = 0) →
    e ∈ B → e ≠ 0 → e.val % 2 = 0 →
    (∀ x ∈ B, x ≠ 0 → x.val % 2 = 0 → e.val ≤ x.val) →
    3 ≤ (B.filter (fun x => x.val % 3 ≠ 0)).card →
    b1 ∈ B → b1.val % 3 ≠ 0 →
    b1.val ≤ ((155 : ZMod 462) * b1).val →
    (∀ x ∈ B, x.val % 3 ≠ 0 → b1.val ≤ x.val) →
    55 < b1.val →
    False

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1.H2 := by
  intro h1 h2 B e b1 hcard h0 h3 hnu hnc hev heB he0 he2 hemin houts hb1 hb1m3 hb1can hb1min
  by_cases hle : b1.val ≤ 55
  · exact h1 B e b1 hcard h0 h3 hnu hnc hev heB he0 he2 hemin houts hb1 hb1m3 hb1can hb1min hle
  · exact h2 B e b1 hcard h0 h3 hnu hnc hev heB he0 he2 hemin houts hb1 hb1m3 hb1can hb1min (by omega)

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H2_R1
