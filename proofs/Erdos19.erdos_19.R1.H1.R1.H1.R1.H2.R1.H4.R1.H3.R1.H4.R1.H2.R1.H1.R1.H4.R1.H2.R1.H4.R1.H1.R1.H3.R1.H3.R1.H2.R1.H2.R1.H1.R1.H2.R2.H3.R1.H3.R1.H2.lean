import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H3_R1


open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxHeartbeats 0 in
private def c14_0 : checkFast 2 0 14 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c14_1 : checkFast 2 0 14 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c14_2 : checkFast 2 0 14 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c14_3 : checkFast 2 0 14 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c15_0 : checkFast 2 0 15 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c15_1 : checkFast 2 0 15 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c15_2 : checkFast 2 0 15 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c15_3 : checkFast 2 0 15 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c16_0 : checkFast 2 0 16 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c16_1 : checkFast 2 0 16 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c16_2 : checkFast 2 0 16 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c16_3 : checkFast 2 0 16 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c17_0 : checkFast 2 0 17 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c17_1 : checkFast 2 0 17 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c17_2 : checkFast 2 0 17 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c17_3 : checkFast 2 0 17 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c18_0 : checkFast 2 0 18 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c18_1 : checkFast 2 0 18 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c18_2 : checkFast 2 0 18 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c18_3 : checkFast 2 0 18 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c19_0 : checkFast 2 0 19 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c19_1 : checkFast 2 0 19 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c19_2 : checkFast 2 0 19 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c19_3 : checkFast 2 0 19 1 35 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c20_0 : checkFast 2 0 20 1 20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c20_1 : checkFast 2 0 20 1 25 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c20_2 : checkFast 2 0 20 1 30 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c20_3 : checkFast 2 0 20 1 35 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H3_R1.H2 := by
  intro b _ _ h i _ _
  interval_cases b <;>
  obtain _ | ⟨_, _⟩ | ⟨_, _⟩ | _ : i < 25 ∨ 25 ≤ i ∧ i < 30 ∨ 30 ≤ i ∧ i < 35 ∨ 35 ≤ i := (by omega) <;>
  first | (apply checkFast_of_range c14_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c14_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c14_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c14_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c15_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c15_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c15_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c15_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c16_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c16_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c16_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c16_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c17_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c17_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c17_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c17_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c18_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c18_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c18_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c18_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c19_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c19_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c19_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c19_3 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c20_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c20_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c20_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c20_3 <;> (first | omega | with_reducible exact h))
