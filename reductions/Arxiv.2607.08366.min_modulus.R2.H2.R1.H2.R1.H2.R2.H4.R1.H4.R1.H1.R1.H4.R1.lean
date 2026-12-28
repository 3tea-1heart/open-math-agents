import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-
Individual canonical-residue split of modulus-462 even mod-3 outsider branch
Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H1.R1.H4
across e.val in {220, 256, 262, 304}:
- H1: e.val = 220,
- H2: e.val = 256,
- H3: e.val = 262,
- H4: e.val = 304.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    5 ≤ (B.filter (fun x => x.val % 2 = 1)).card →
    e ∈ B → e.val = 220 →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 ≠ 0 → e.val ≤ x.val) →
    False

def H2 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    5 ≤ (B.filter (fun x => x.val % 2 = 1)).card →
    e ∈ B → e.val = 256 →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 ≠ 0 → e.val ≤ x.val) →
    False

def H3 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    5 ≤ (B.filter (fun x => x.val % 2 = 1)).card →
    e ∈ B → e.val = 262 →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 ≠ 0 → e.val ≤ x.val) →
    False

def H4 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    5 ≤ (B.filter (fun x => x.val % 2 = 1)).card →
    e ∈ B → e.val = 304 →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 ≠ 0 → e.val ≤ x.val) →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 B e hcard h0 h3B hnu hnc hO5 heB hev hemin
  simp only [Finset.mem_insert, Finset.mem_singleton] at hev
  rcases hev with he | he | he | he
  · exact h1 B e hcard h0 h3B hnu hnc hO5 heB he hemin
  · exact h2 B e hcard h0 h3B hnu hnc hO5 heB he hemin
  · exact h3 B e hcard h0 h3B hnu hnc hO5 heB he hemin
  · exact h4 B e hcard h0 h3B hnu hnc hO5 heB he hemin

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H1_R1_H4_R1
