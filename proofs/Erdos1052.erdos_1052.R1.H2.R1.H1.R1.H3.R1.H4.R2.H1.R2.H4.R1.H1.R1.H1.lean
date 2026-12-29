import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1_H1_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R2.H1.R2.H4.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R2.H1.R2.H4.R1.H1.R1
-- Credit: @yidakra
-- padicValNat 2 n ≤ Nat.log 2 n < 20 for 0 < n ≤ 300 and padicValNat 2 0 = 0, so 20 ≤ padicValNat 2 n is impossible.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1_H1_R1.H1 := by
  intro n h1 _ _ S _ h2
  exfalso
  have h3 := padicValNat_le_nat_log (p := 2) n
  have h4 : Nat.log 2 n < 20 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt h1 (by norm_num))
  omega
