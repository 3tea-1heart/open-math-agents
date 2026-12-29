import OMAReductions.R_oeis_a257884_R1_H1_R1
import Mathlib

/-!
# Inversions forced by an omitted difference
Credit: @Zihanbubu.
Source: https://oeis.org/A257884 (Kimberling's algorithm).
I use the greedy specification and injectivity from the first
reduction by @perturbedmuffin.

The two remaining estimates compare separate statistics of x.
One counts adjacent rises in *time*, independently of the offset.
The other counts pairs inverted in the order of first appearance
at a fixed offset in *value*, without testing for a rise.
-/

namespace OMA.R_oeis_a257884_R1_H1_R1_H1_R1
open Finset OMA.S_oeis_a257884 OMA.R_oeis_a257884_R1

def H1 : Prop :=
  ∀ a d z : ℤ, 0 ≤ a → 0 < z → (∀ j, y a d j ≠ z) → ∀ N : ℕ,
    ((range N).filter fun k => x a d k < x a d (k+1)).card ≤
      ((range N).filter fun k => ∃ j ≤ k, x a d j = x a d k + z).card + (z-1).toNat

def H2 : Prop :=
  ∀ d : ℤ, 0 ≤ d → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
    9*N ≤ 20*((range N).filter fun k => x 0 d k < x 0 d (k+1)).card

def H3 : Prop :=
  ∀ d : ℤ, 0 ≤ d → ∀ z : ℤ, 0 < z → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    5*((range N).filter fun k => ∃ j ≤ k, x 0 d j = x 0 d k + z).card ≤ 2*N

theorem finite_defect : H1 := by
  intro a d z ha hz miss N
  let rise := (range N).filter fun k => x a d k < x a d (k+1)
  let inv := (range N).filter fun k => ∃ j ≤ k, x a d j = x a d k + z
  let gap := rise \ inv
  let f := fun k => (y a d (k+1)).toNat
  have bounds {k} (hk : k ∈ gap) : 0 < y a d (k+1) ∧ y a d (k+1) < z := by
    obtain ⟨hr,hi⟩ := mem_sdiff.mp hk
    obtain ⟨hN,hu⟩ := mem_filter.mp hr
    rw [x_succ] at hu
    have hx : 0 ≤ x a d k := by
      cases k with
      | zero => exact ha
      | succ j => exact (x_pos a d j).le
    have hy := (spec a d k).2 z (by omega) (fun j _ => miss j)
      (fun j hj he => hi (mem_filter.mpr ⟨hN,j,hj,he⟩))
    have := miss (k+1)
    omega
  have inj : Set.InjOn f gap := by
    intro j hj k hk he
    have bj := bounds hj
    have bk := bounds hk
    unfold f at he
    have : y a d (j+1) = y a d (k+1) := by omega
    exact Nat.succ.inj (y_inj a d this)
  have sub : gap.image f ⊆ Ico 1 z.toNat := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    have := bounds hk
    rw [mem_Ico]
    unfold f
    omega
  have small := card_le_card sub
  rw [card_image_of_injOn inj, Nat.card_Ico] at small
  have cover : rise ⊆ inv ∪ gap := by
    intro k hk
    by_cases hi : k ∈ inv
    · exact mem_union_left _ hi
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hk,hi⟩)
  change rise.card ≤ inv.card + _
  have h := (card_le_card cover).trans (card_union_le inv gap)
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257884_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ a d hu ha hd z hz
  have : a = 0 := by omega
  subst a
  by_contra! missing
  obtain ⟨M,hm⟩ := h₃ d hd z hz
  obtain ⟨N,hN,hr⟩ := h₂ d hd (M + 20*z.toNat)
  have hi := hm N (by omega)
  have hc := h₁ 0 d z le_rfl hz missing N
  omega

end OMA.R_oeis_a257884_R1_H1_R1_H1_R1
