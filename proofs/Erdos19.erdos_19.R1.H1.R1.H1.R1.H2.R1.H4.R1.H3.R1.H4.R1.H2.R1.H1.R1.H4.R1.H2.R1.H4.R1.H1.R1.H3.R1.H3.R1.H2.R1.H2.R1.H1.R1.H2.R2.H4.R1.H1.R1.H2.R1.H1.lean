import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H1_R1_H2_R1


open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxHeartbeats 0 in
private def c9_0 : checkFast 3 0 9 1 0 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c9_1 : checkFast 3 0 9 1 10 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c9_2 : checkFast 3 0 9 1 20 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c10_0 : checkFast 3 0 10 1 0 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c10_1 : checkFast 3 0 10 1 10 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c10_2 : checkFast 3 0 10 1 20 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c11_0 : checkFast 3 0 11 1 0 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c11_1 : checkFast 3 0 11 1 10 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c11_2 : checkFast 3 0 11 1 20 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c12_0 : checkFast 3 0 12 1 0 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c12_1 : checkFast 3 0 12 1 10 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c12_2 : checkFast 3 0 12 1 20 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c13_0 : checkFast 3 0 13 1 0 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c13_1 : checkFast 3 0 13 1 10 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c13_2 : checkFast 3 0 13 1 20 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c14_0 : checkFast 3 0 14 1 0 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c14_1 : checkFast 3 0 14 1 10 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c14_2 : checkFast 3 0 14 1 20 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c15_0 : checkFast 3 0 15 1 0 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c15_1 : checkFast 3 0 15 1 10 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c15_2 : checkFast 3 0 15 1 20 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c16_0 : checkFast 3 0 16 1 0 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c16_1 : checkFast 3 0 16 1 10 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c16_2 : checkFast 3 0 16 1 20 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c17_0 : checkFast 3 0 17 1 0 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c17_1 : checkFast 3 0 17 1 10 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c17_2 : checkFast 3 0 17 1 20 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H1_R1_H2_R1.H1 := by
  intro b _ _ h i _ _
  interval_cases b <;>
  obtain _ | ⟨_, _⟩ | _ : i < 10 ∨ 10 ≤ i ∧ i < 20 ∨ 20 ≤ i := (by omega) <;>
  first | (apply checkFast_of_range c9_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c9_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c9_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c10_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c10_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c10_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c11_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c11_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c11_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c12_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c12_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c12_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c13_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c13_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c13_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c14_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c14_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c14_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c15_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c15_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c15_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c16_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c16_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c16_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c17_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c17_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c17_2 <;> (first | omega | with_reducible exact h))
