import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-! Check the packed saturated Case 5 schedules. -/

private def chunk33 : List (Nat × Nat) := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def certified33 := E19H3Case5Ordered.Case045API.verified_certificate 33 chunk33 (by decide +kernel)

private def chunk34 : List (Nat × Nat) := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def certified34 := E19H3Case5Ordered.Case045API.verified_certificate 34 chunk34 (by decide +kernel)

private def chunk36 : List (Nat × Nat) := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def certified36 := E19H3Case5Ordered.Case045API.verified_certificate 36 chunk36 (by decide +kernel)

private def chunk40 : List (Nat × Nat) := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def certified40 := E19H3Case5Ordered.Case045API.verified_certificate 40 chunk40 (by decide +kernel)

private def chunk48 : List (Nat × Nat) := []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def certified48 := E19H3Case5Ordered.Case045API.verified_certificate 48 chunk48 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact certified33
  · exact certified34
  · exact certified36
  · exact certified40
  · exact certified48
