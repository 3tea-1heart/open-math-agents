import OMAReductions.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# A first-moment test for the upper median of A094870
Credit: @Zihanbubu. Source: https://oeis.org/A095689 and
P. Hegarty, Permutations avoiding arithmetic patterns, https://doi.org/10.37236/1792.

Packing the two groups separately detects the missing low values.
The asymptotic input uses the ordinary sum, allowing cancellations in
the signed displacement, and requires no inverse hitting times.
-/
namespace OMA.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1_H2_R1
open Finset
open OMA.S_oeis_a095689 (A094870)
open scoped Classical

def H1 : Prop :=
  ∀ (S : Finset ℕ) (t : ℕ), (∀ j ∈ S, 0 < j ∧ t ≤ A094870 j - 1) →
    S.card * (S.card+1+2*t) ≤ 2 * ∑ j ∈ S, A094870 j

def H2 : Prop :=
  ∀ L : ℕ, ∃ M : ℕ, ∀ N ≥ M,
    L * (2 * ∑ j ∈ Icc 1 N, A094870 j) ≤ (L+1)*N*(N+1)

theorem main : H1 → H2 → OMA.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro pack mean K hk
  obtain ⟨M, hm⟩ := mean (16*K)
  refine ⟨max M (8*K), fun N hn => ?_⟩
  have upper := hm N (le_trans (le_max_left _ _) hn)
  have large : 8*K ≤ N := le_trans (le_max_right _ _) hn
  let t := N/K/2
  let cut := (N+t)/2
  let P := fun r => N+t < 2*A094870 r
  let H := (Icc 1 N).filter P
  let B := (Icc 1 N).filter fun j => ¬ P j
  let S := ∑ j ∈ Icc 1 N, A094870 j
  have card : H.card+B.card = N := by
    simpa [H,B] using card_filter_add_card_filter_not (s := Icc 1 N) P
  have total : (∑ j ∈ H, A094870 j) + (∑ j ∈ B, A094870 j) = S :=
    sum_filter_add_sum_filter_not (Icc 1 N) P A094870
  have high := pack H cut (by
    intro j hj
    have hh : N+t < 2*A094870 j := (mem_filter.mp hj).2
    exact ⟨(mem_Icc.mp (mem_filter.mp hj).1).1, by unfold cut; omega⟩)
  have low := pack B 0 (by
    intro j hj
    exact ⟨(mem_Icc.mp (mem_filter.mp hj).1).1, Nat.zero_le _⟩)
  change 2*H.card ≤ N
  by_contra! many
  have c : 2*B.card + t ≤ 2*cut := by unfold cut; omega
  have gain : N*(N+1) + H.card*t ≤ 2*S := by
    rw [← total]
    have e := Nat.mul_le_mul_left H.card c
    rw [← card]
    nlinarith
  have p : N ≤ 4*K*t := by
    have r := Nat.mod_lt N hk
    have s := Nat.div_add_mod N K
    have q : N/K ≤ 2*t+1 := by unfold t; omega
    have e := Nat.mul_le_mul_left K q
    nlinarith
  have v : N*(N+1) < 16*K*(H.card*t) := by
    have u := Nat.mul_le_mul_left N p
    have w := Nat.mul_le_mul_right (K*t) (show N ≤ 2*H.card by omega)
    nlinarith
  change 16*K*(2*S) ≤ _ at upper
  nlinarith [Nat.mul_le_mul_left (16*K) gain]

end OMA.R_oeis_a095689_R2_H1_R1_H2_R1_H1_R1_H2_R1
