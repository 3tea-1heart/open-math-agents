import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H4_R1


open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxHeartbeats 0 in
private def c0_0 : checkFast 4 1 0 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c0_1 : checkFast 4 1 0 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c0_2 : checkFast 4 1 0 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c1_0 : checkFast 4 1 1 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c1_1 : checkFast 4 1 1 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c1_2 : checkFast 4 1 1 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c2_0 : checkFast 4 1 2 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c2_1 : checkFast 4 1 2 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c2_2 : checkFast 4 1 2 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c3_0 : checkFast 4 1 3 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c3_1 : checkFast 4 1 3 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c3_2 : checkFast 4 1 3 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c4_0 : checkFast 4 1 4 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c4_1 : checkFast 4 1 4 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c4_2 : checkFast 4 1 4 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c5_0 : checkFast 4 1 5 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c5_1 : checkFast 4 1 5 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c5_2 : checkFast 4 1 5 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c6_0 : checkFast 4 1 6 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c6_1 : checkFast 4 1 6 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c6_2 : checkFast 4 1 6 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c7_0 : checkFast 4 1 7 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c7_1 : checkFast 4 1 7 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c7_2 : checkFast 4 1 7 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c8_0 : checkFast 4 1 8 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c8_1 : checkFast 4 1 8 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c8_2 : checkFast 4 1 8 1 44 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H4_R1.H1 := by
  intro b _ _ h i _
  interval_cases b <;>
  obtain _ | ⟨_, _⟩ | _ : i < 22 ∨ 22 ≤ i ∧ i < 44 ∨ 44 ≤ i := (by omega) <;>
  first | (apply checkFast_of_range c0_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c0_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c0_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c1_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c1_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c1_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c2_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c2_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c2_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c3_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c3_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c3_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c4_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c4_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c4_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c5_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c5_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c5_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c6_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c6_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c6_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c7_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c7_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c7_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c8_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c8_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c8_2 <;> (first | omega | with_reducible exact h))
