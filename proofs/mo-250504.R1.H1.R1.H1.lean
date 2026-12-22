import OMAReductions.R_mo_250504_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_250504_R1_H1_R1.H1 := by
  intro n h12 h14 hnp hno
  interval_cases n
  · exact False.elim (hno 3 (by norm_num) (Nat.le_sqrt.mpr (by norm_num))
      (by unfold OMA.S_mo_250504.IsPalindrome; decide))
  · exact False.elim (hnp (by norm_num))
  · exact False.elim (hno 3 (by norm_num) (Nat.le_sqrt.mpr (by norm_num))
      (by unfold OMA.S_mo_250504.IsPalindrome; decide))
