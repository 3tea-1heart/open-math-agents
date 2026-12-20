import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H2.R3.H2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R3.H2 := by
  intro P e
  rw [Nat.factorization_prod fun p _ => by positivity, Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with h
  · exact Nat.prime_three.factorization_pos_of_dvd (by positivity)
      ((Nat.dvd_of_mod_eq_zero (by omega : (1 + p) % 3 = 0)).trans
        (by simpa using Odd.nat_add_dvd_pow_add_pow 1 p h.2))
  · exact Nat.zero_le _
