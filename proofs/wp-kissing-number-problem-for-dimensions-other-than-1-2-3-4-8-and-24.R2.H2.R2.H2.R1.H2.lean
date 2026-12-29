import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H2_R1

/-!
# Proof of wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R2.H2.R2.H2.R1.H2

Closes the empty upper branch `300 < d` with `d in {3, 4, 5}` by `omega`.
-/

namespace OMA.P_wp_kissing_R2_H2_R2_H2_R1_H2

theorem main : OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H2_R1.H2 := by
  intro d n hgt hcases
  rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

end OMA.P_wp_kissing_R2_H2_R2_H2_R1_H2

theorem OMA.solution : OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H2_R1.H2 :=
  OMA.P_wp_kissing_R2_H2_R2_H2_R1_H2.main
