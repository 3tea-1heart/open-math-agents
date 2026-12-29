import OMAReductions.R_oeis_a327239_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Compare each translate of the sum with the original. The terms removed
from the left and added on the right cost at most the shift each.
Sum these estimates and exchange the two finite sums.
-/

open Finset

theorem OMA.solution : OMA.R_oeis_a327239_R1_H1_R1_H1_R1.H1 := by
  intro f hf m L
  have shift (j : ℕ) (hj : j ∈ range L) :
      (∑ i ∈ range m, f i) ≤ (∑ i ∈ range m, f (i+j)) + 2*(L:ℝ) := by
    have h := sum_range_add f m j
    have h' := sum_range_add f j m
    rw [Nat.add_comm j m] at h'
    simp_rw [Nat.add_comm j] at h'
    have left : (∑ i ∈ range j, f i) ≤ j := by
      simpa using (sum_le_sum (s := range j) (fun i _ => (hf i).2))
    have right : -(j:ℝ) ≤ ∑ i ∈ range j, f (m+i) := by
      simpa using (sum_le_sum (s := range j) (fun i _ => (hf (m+i)).1))
    have hj' : (j:ℝ) < L := by exact_mod_cast (mem_range.mp hj)
    linarith
  have total := sum_le_sum (s := range L) shift
  rw [sum_const, sum_add_distrib, sum_comm (s := range L) (t := range m)] at total
  simp only [sum_const, card_range, nsmul_eq_mul] at total
  exact total.trans (add_le_add (sum_le_sum (fun i _ => le_max_left _ 0)) (le_refl _))
