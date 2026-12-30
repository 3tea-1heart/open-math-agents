import OMAReductions.R_oeis_a118201_R2
import Mathlib

/-!
# Record jump gains and overshoots at doubling times
Credit: @Zihanbubu. Source: https://oeis.org/A118201. We use the jump
lemmas of @micmor624 in R2.

At a doubling from x to y let e = y - 2x. Write g for the increase in
the running maximum of jump lengths, zero on a non-record. Since n
distinct positive lengths have already been used, g ≤ (x-n) + e.
The two open estimates concern different statistics: the size-biased
mean record gain and the share of the second moment charged to overshoot.
No individual record is assumed to have small overshoot.
-/

namespace OMA.R_oeis_a118201_R2_H1_R1

open Finset OMA.S_oeis_a118201 OMA.R_oeis_a118201_R2

def H1 : Prop :=
  ∀ (S : Finset ℕ) (g e : ℕ → ℕ) (B C : ℕ),
    (C+1)*B*(∑ i ∈ S, g i) < (∑ i ∈ S, (g i)^2) →
    (C+1)*(∑ i ∈ S, g i * e i) ≤ C*(∑ i ∈ S, (g i)^2) →
    ∃ i ∈ S, e i + B < g i

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA118201 a →
    let d := fun i => Nat.dist (a (i+1)) (a i)
    let g := fun i => d i - (range i).sup d
    let S := fun N => (range N).filter (fun i => i < a i ∧ 2*a i ≤ a (i+1))
    ∀ K : ℕ, ∃ N ≥ K, K*(∑ i ∈ S N, g i) < ∑ i ∈ S N, (g i)^2

def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsA118201 a →
    let d := fun i => Nat.dist (a (i+1)) (a i)
    let g := fun i => d i - (range i).sup d
    let S := fun N => (range N).filter (fun i => i < a i ∧ 2*a i ≤ a (i+1))
    ∃ C N₀ : ℕ, ∀ N ≥ N₀,
      (C+1)*(∑ i ∈ S N, g i * (a (i+1) - 2*a i)) ≤ C*(∑ i ∈ S N, (g i)^2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a118201_R2.H1 := by
  intro extract spread share a ha B
  let d := fun i => Nat.dist (a (i+1)) (a i)
  let g := fun i => d i - (range i).sup d
  let S := fun N => (range N).filter (fun i => i < a i ∧ 2*a i ≤ a (i+1))
  obtain ⟨C, N₀, hC⟩ := share a ha
  obtain ⟨N, hN, hG⟩ := spread a ha (max N₀ ((C+1)*B))
  have hs : (C+1)*B*(∑ i ∈ S N, g i) < ∑ i ∈ S N, (g i)^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_right N₀ _)) hG
  obtain ⟨i, hi, hh⟩ := extract (S N) g (fun i => a (i+1) - 2*a i)
    B C hs (hC N (le_trans (le_max_left _ _) hN))
  have hi' := (mem_filter.mp hi).2
  have sub : (range i).image d ⊆ Icc 1 ((range i).sup d) := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr ⟨(jump ha j).1, le_sup hj⟩
  have hcard := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective d from jump_inj ha),
    card_range, Nat.card_Icc] at hcard
  have heq : d i = a (i+1) - a i := by unfold d Nat.dist; omega
  unfold g at hh
  exact ⟨i, hi'.2, by omega⟩

end OMA.R_oeis_a118201_R2_H1_R1
