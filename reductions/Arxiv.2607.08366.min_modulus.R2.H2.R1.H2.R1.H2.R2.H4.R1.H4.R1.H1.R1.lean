import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-
Exact 17-residue classification and 4-way partition of the even mod-3 outsider
branch Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H1.

From e.val % 2 = 0, e.val % 3 != 0, not IsUnit (e - 3), and e.val <= (155 * e).val
in ZMod 462, we prove e.val must lie in the 17-element set
{10, 14, 38, 52, 58, 80, 94, 122, 124, 136, 146, 178, 190, 220, 256, 262, 304},
and partition it into four balanced groups H1..H4.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H1_R1

private lemma nonunit_even_sub3_dvd (e : ZMod 462) (he2 : e.val % 2 = 0) (he3 : e.val % 3 ≠ 0)
    (hnu : ¬ IsUnit (e - 3)) :
    (e.val + 459) % 7 = 0 ∨ (e.val + 459) % 11 = 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h7, h11⟩
  apply hnu
  have hv : (e - 3).val = (e.val + 459) % 462 := by
    have h1 : e - 3 = (((e.val + 459 : ℕ) : ZMod 462)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      have : ((459 : ℕ) : ZMod 462) = -3 := by decide
      rw [this, sub_eq_add_neg]
    rw [h1, ZMod.val_natCast]
  have hc2 : Nat.Coprime (e - 3).val 2 := by
    rw [hv]; exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)).symm
  have hc3 : Nat.Coprime (e - 3).val 3 := by
    rw [hv]; exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)).symm
  have hc7 : Nat.Coprime (e - 3).val 7 := by
    rw [hv]; exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr (by omega)).symm
  have hc11 : Nat.Coprime (e - 3).val 11 := by
    rw [hv]; exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr (by omega)).symm
  have h462 : Nat.Coprime (e - 3).val 462 := by
    have : Nat.Coprime (e - 3).val (2 * (3 * (7 * 11))) :=
      hc2.mul_right (hc3.mul_right (hc7.mul_right hc11))
    simpa using this
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (e - 3).val 462).mpr h462

private def isCanonEven (x : ℕ) : Bool :=
  ([10, 14, 38, 52, 58, 80, 94, 122, 124, 136, 146, 178, 190, 220, 256, 262, 304] : List ℕ).contains x

private theorem canon_even_check :
    (List.range 462).all (fun x =>
      if (x % 2 == 0) && (x % 3 != 0) && (((x + 459) % 7 == 0) || ((x + 459) % 11 == 0)) &&
         decide (x ≤ (155 * x) % 462)
      then isCanonEven x else true) = true := by
  decide +kernel

private lemma canon_even_out_mem (x : ℕ) (hxlt : x < 462) (he2 : x % 2 = 0) (he3 : x % 3 ≠ 0)
    (hdvd : (x + 459) % 7 = 0 ∨ (x + 459) % 11 = 0) (h155 : x ≤ (155 * x) % 462) :
    x ∈ ({10, 14, 38, 52} : Finset ℕ) ∨
    x ∈ ({58, 80, 94, 122, 124} : Finset ℕ) ∨
    x ∈ ({136, 146, 178, 190} : Finset ℕ) ∨
    x ∈ ({220, 256, 262, 304} : Finset ℕ) := by
  have h := (List.all_eq_true.mp canon_even_check) x (List.mem_range.mpr hxlt)
  have hcond : ((x % 2 == 0) && (x % 3 != 0) && (((x + 459) % 7 == 0) || ((x + 459) % 11 == 0)) &&
      decide (x ≤ (155 * x) % 462)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    exact ⟨⟨⟨he2, he3⟩, hdvd⟩, h155⟩
  rw [if_pos hcond] at h
  dsimp only [isCanonEven] at h
  rw [List.contains_iff_mem] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

def H1 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    5 ≤ (B.filter (fun x => x.val % 2 = 1)).card →
    e ∈ B → e.val ∈ ({10, 14, 38, 52} : Finset ℕ) →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 ≠ 0 → e.val ≤ x.val) →
    False

def H2 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    5 ≤ (B.filter (fun x => x.val % 2 = 1)).card →
    e ∈ B → e.val ∈ ({58, 80, 94, 122, 124} : Finset ℕ) →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 ≠ 0 → e.val ≤ x.val) →
    False

def H3 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    5 ≤ (B.filter (fun x => x.val % 2 = 1)).card →
    e ∈ B → e.val ∈ ({136, 146, 178, 190} : Finset ℕ) →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 ≠ 0 → e.val ≤ x.val) →
    False

def H4 : Prop :=
  ∀ (B : Finset (ZMod 462)) (e : ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → (3 : ZMod 462) ∈ B →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    5 ≤ (B.filter (fun x => x.val % 2 = 1)).card →
    e ∈ B → e.val ∈ ({220, 256, 262, 304} : Finset ℕ) →
    (∀ x ∈ B, x.val % 2 = 0 → x.val % 3 ≠ 0 → e.val ≤ x.val) →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 B e hcard h0 h3B hnu hnc hO5 heB he2 he3 he155 hemin
  have hdvd := nonunit_even_sub3_dvd e he2 he3 (hnu 3 h3B e heB)
  have h155 : e.val ≤ (155 * e.val) % 462 := by
    have hmul : ((155 : ZMod 462) * e).val = (155 * e.val) % 462 := by
      rw [ZMod.val_mul, show (155 : ZMod 462).val = 155 by decide]
    rwa [hmul] at he155
  rcases canon_even_out_mem e.val e.val_lt he2 he3 hdvd h155 with h | h | h | h
  · exact h1 B e hcard h0 h3B hnu hnc hO5 heB h hemin
  · exact h2 B e hcard h0 h3B hnu hnc hO5 heB h hemin
  · exact h3 B e hcard h0 h3B hnu hnc hO5 heB h hemin
  · exact h4 B e hcard h0 h3B hnu hnc hO5 heB h hemin

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H1_R1
