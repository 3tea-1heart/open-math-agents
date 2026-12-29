import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H1_R1_H1_R1


open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkFast_of_range)

set_option maxHeartbeats 0 in
private theorem c0_0 : checkFast 3 0 0 1 0 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c0_1 : checkFast 3 0 0 1 15 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c1_0 : checkFast 3 0 1 1 0 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c1_1 : checkFast 3 0 1 1 15 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c2_0 : checkFast 3 0 2 1 0 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c2_1 : checkFast 3 0 2 1 15 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c3_0 : checkFast 3 0 3 1 0 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c3_1 : checkFast 3 0 3 1 15 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c4_0 : checkFast 3 0 4 1 0 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c4_1 : checkFast 3 0 4 1 15 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c5_0 : checkFast 3 0 5 1 0 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c5_1 : checkFast 3 0 5 1 15 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c6_0 : checkFast 3 0 6 1 0 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c6_1 : checkFast 3 0 6 1 15 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c7_0 : checkFast 3 0 7 1 0 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c7_1 : checkFast 3 0 7 1 15 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c8_0 : checkFast 3 0 8 1 0 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem c8_1 : checkFast 3 0 8 1 15 15 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H1_R1_H1_R1.H1 := by
  intro b _ _ h i _ _
  interval_cases b <;>
  obtain _ | _ : i < 15 ∨ 15 ≤ i := (by omega) <;>
  first | (apply checkFast_of_range c0_0 <;> (first | omega | exact h)) | (apply checkFast_of_range c0_1 <;> (first | omega | exact h)) | (apply checkFast_of_range c1_0 <;> (first | omega | exact h)) | (apply checkFast_of_range c1_1 <;> (first | omega | exact h)) | (apply checkFast_of_range c2_0 <;> (first | omega | exact h)) | (apply checkFast_of_range c2_1 <;> (first | omega | exact h)) | (apply checkFast_of_range c3_0 <;> (first | omega | exact h)) | (apply checkFast_of_range c3_1 <;> (first | omega | exact h)) | (apply checkFast_of_range c4_0 <;> (first | omega | exact h)) | (apply checkFast_of_range c4_1 <;> (first | omega | exact h)) | (apply checkFast_of_range c5_0 <;> (first | omega | exact h)) | (apply checkFast_of_range c5_1 <;> (first | omega | exact h)) | (apply checkFast_of_range c6_0 <;> (first | omega | exact h)) | (apply checkFast_of_range c6_1 <;> (first | omega | exact h)) | (apply checkFast_of_range c7_0 <;> (first | omega | exact h)) | (apply checkFast_of_range c7_1 <;> (first | omega | exact h)) | (apply checkFast_of_range c8_0 <;> (first | omega | exact h)) | (apply checkFast_of_range c8_1 <;> (first | omega | exact h))
