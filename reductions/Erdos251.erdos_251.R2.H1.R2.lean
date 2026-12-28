import OMAReductions.R_Erdos251_erdos_251_R2
import Mathlib

-- Reduction Erdos251.erdos_251.R2.H1.R2 of step Erdos251.erdos_251.R2.H1
-- Credit: @TheBeems
-- Builds on the dyadic prefix observation in the earlier desk notes.
-- Separate mean cost from dispersion of large gaps across prefix classes.

open Finset
open scoped Classical

namespace OMA.R_Erdos251_erdos_251_R2_H1_R2

theorem select_light (U : Finset ℕ) (w cost : ℕ → ℕ) (M : ℕ)
    (light : 2 * (∑ i ∈ U, cost i) < U.card * M)
    (spread : U.card * (∑ i ∈ U, w i ^ 2) < 2 * (∑ i ∈ U, w i) ^ 2) :
    ∃ i ∈ U, 0 < w i ∧ cost i < M := by
  let T := U.filter (fun i => 0 < w i)
  have hsub : T ⊆ U := filter_subset _ _
  have hsum : (∑ i ∈ T, w i) = ∑ i ∈ U, w i := by
    apply Finset.sum_subset hsub
    intro i hi hout
    by_contra hn
    exact hout (mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero hn⟩)
  have hcs : (∑ i ∈ T, w i) ^ 2 ≤ T.card * (∑ i ∈ T, w i ^ 2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℕ)) w
  rw [hsum] at hcs
  have hcard : U.card < 2 * T.card := by
    by_contra! h
    apply (not_le_of_gt spread)
    calc
      _ ≤ 2 * (T.card * (∑ i ∈ T, w i ^ 2)) := Nat.mul_le_mul_left 2 hcs
      _ = (2 * T.card) * (∑ i ∈ T, w i ^ 2) := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul h (Finset.sum_le_sum_of_subset hsub)
  by_contra! bad
  have hcost : T.card * M ≤ ∑ i ∈ U, cost i := calc
    T.card * M = ∑ _i ∈ T, M := by simp
    _ ≤ ∑ i ∈ T, cost i := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hu, hw⟩ := mem_filter.mp hi
      exact bad i hu hw
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  apply (not_le_of_gt light)
  calc
    _ ≤ (2 * T.card) * M := Nat.mul_le_mul_right M hcard.le
    _ = 2 * (T.card * M) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left 2 hcost

-- Mean window cost only. Summing over the shifts reduces this to
-- ordinary nth-prime growth, with no large-gap or pattern condition.
def H1 : Prop := ∃ N : ℕ, ∀ t ≥ N, ∀ r : ℕ, 0 < r → 2*r+2 ≤ 2^t →
  let g (n : ℕ) := Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n
  let U := range (2^t)
  let M := 16*r*(t+1)
  2 * (∑ i ∈ U, ∑ k ∈ range r, g (i+r+k)) < U.card * M

-- A second moment of empirical large-gap rates. Scale by the sample
-- size before integer division. No small-gap window occurs here.
def H2 : Prop := ∀ A N : ℕ, ∃ t ≥ N, ∃ r : ℕ,
  0 < r ∧ 2*r+2 ≤ 2^t ∧ A*(t+2)^2 < 2^r ∧
  let g (n : ℕ) := Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n
  let U := range (2^t)
  let M := 16*r*(t+1)
  let C (i : ℕ) := U.filter fun j => ∀ k < r,
    (2 : ℤ)^(k+1) ∣ (g (i+k) : ℤ) - (g (j+k) : ℤ)
  let J (i : ℕ) := (C i).filter fun j => 4*M ≤ g (j+r)
  let w (i : ℕ) := (U.card * (J i).card) / (C i).card
  U.card * (∑ i ∈ U, w i ^ 2) < 2 * (∑ i ∈ U, w i) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos251_erdos_251_R2.H1 := by
  intro avg mix A
  obtain ⟨N, hN⟩ := avg
  obtain ⟨t, ht, r, hr, room, growth, spread⟩ := mix A N
  let g (n : ℕ) := Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n
  let U := range (2^t)
  let M := 16*r*(t+1)
  let C (i : ℕ) := U.filter fun j => ∀ k < r,
    (2 : ℤ)^(k+1) ∣ (g (i+k) : ℤ) - (g (j+k) : ℤ)
  let J (i : ℕ) := (C i).filter fun j => 4*M ≤ g (j+r)
  let w (i : ℕ) := (U.card * (J i).card) / (C i).card
  let cost (i : ℕ) := ∑ k ∈ range r, g (i+r+k)
  obtain ⟨i, hi, hw, cheap⟩ :=
    select_light U w cost M (hN t ht r hr room) spread
  have hJ : (J i).Nonempty := by
    by_contra he
    have hz : J i = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [w, hz] at hw
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨hc, jump⟩ := mem_filter.mp hj
  obtain ⟨hju, prefixEq⟩ := mem_filter.mp hc
  refine ⟨i, j, r, t+1, M, ?_, ?_, growth, prefixEq, ?_, jump⟩
  · dsimp [M]
    positivity
  · have hi' : i < 2^t := mem_range.mp hi
    have hj' : j < 2^t := mem_range.mp hju
    rw [pow_succ]
    omega
  · intro k hk
    have hb : g (i+r+k) ≤ cost i :=
      Finset.single_le_sum (f := fun l => g (i+r+l)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
    exact hb.trans cheap.le

end OMA.R_Erdos251_erdos_251_R2_H1_R2
