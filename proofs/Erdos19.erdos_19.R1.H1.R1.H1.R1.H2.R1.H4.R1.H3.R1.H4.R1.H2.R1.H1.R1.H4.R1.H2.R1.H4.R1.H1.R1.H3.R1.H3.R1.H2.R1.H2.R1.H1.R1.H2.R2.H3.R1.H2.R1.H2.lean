import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H2_R1


open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxHeartbeats 0 in
private def c7_0 : checkFast 2 0 7 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c7_1 : checkFast 2 0 7 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c7_2 : checkFast 2 0 7 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c7_3 : checkFast 2 0 7 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c8_0 : checkFast 2 0 8 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c8_1 : checkFast 2 0 8 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c8_2 : checkFast 2 0 8 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c8_3 : checkFast 2 0 8 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c9_0 : checkFast 2 0 9 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c9_1 : checkFast 2 0 9 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c9_2 : checkFast 2 0 9 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c9_3 : checkFast 2 0 9 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c10_0 : checkFast 2 0 10 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c10_1 : checkFast 2 0 10 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c10_2 : checkFast 2 0 10 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c10_3 : checkFast 2 0 10 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c11_0 : checkFast 2 0 11 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c11_1 : checkFast 2 0 11 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c11_2 : checkFast 2 0 11 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c11_3 : checkFast 2 0 11 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c12_0 : checkFast 2 0 12 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c12_1 : checkFast 2 0 12 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c12_2 : checkFast 2 0 12 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c12_3 : checkFast 2 0 12 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c13_0 : checkFast 2 0 13 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c13_1 : checkFast 2 0 13 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c13_2 : checkFast 2 0 13 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c13_3 : checkFast 2 0 13 1 35 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro b _ _ h i _ _
  interval_cases b <;>
  obtain _ | ⟨_, _⟩ | ⟨_, _⟩ | _ : i < 25 ∨ 25 ≤ i ∧ i < 30 ∨ 30 ≤ i ∧ i < 35 ∨ 35 ≤ i := (by omega) <;>
  first | (apply checkFast_of_range c7_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c7_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c7_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c7_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c8_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c8_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c8_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c8_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c9_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c9_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c9_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c9_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c10_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c10_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c10_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c10_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c11_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c11_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c11_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c11_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c12_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c12_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c12_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c12_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c13_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c13_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c13_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c13_3 <;> (first | omega | with_reducible exact h))
