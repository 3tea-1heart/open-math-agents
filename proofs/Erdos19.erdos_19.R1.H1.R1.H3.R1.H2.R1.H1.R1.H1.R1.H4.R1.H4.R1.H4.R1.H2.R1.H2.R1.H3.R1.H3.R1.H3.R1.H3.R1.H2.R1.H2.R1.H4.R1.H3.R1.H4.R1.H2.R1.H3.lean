import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-! Check the packed saturated Case 5 schedules. -/

private def chunk12 : List (Nat × Nat) := [(64, 0x73100c7276767375758a0c75758c728c7070707272728e727295737376224b220c2a46462a482546104646262a32350c35563a35341d34373727363627273927), (14, 0x8c8c0c752a720c72727575750c0c)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def certified12 := E19H3Case5Ordered.Case045API.verified_certificate 12 chunk12 (by decide +kernel)

private def chunk17 : List (Nat × Nat) := [(61, 0x6e6e8eb91515b8a2a2a2a215b0afb0afaf6e8c156e6ea2a28ca2a26e8c8c6e6e6ea58c8ca46e6ea2a2a58ca48ea2a2a2a2a2a21717582a2a152a2a1557)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def certified17 := E19H3Case5Ordered.Case045API.verified_certificate 17 chunk17 (by decide +kernel)

private def chunk18 : List (Nat × Nat) := [(19, 0x6e6e4c154c156e3b6e6e9a9a6e1715583b3b15)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def certified18 := E19H3Case5Ordered.Case045API.verified_certificate 18 chunk18 (by decide +kernel)

private def chunk20 : List (Nat × Nat) := [(6, 0x156e6e171515)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def certified20 := E19H3Case5Ordered.Case045API.verified_certificate 20 chunk20 (by decide +kernel)

private def chunk24 : List (Nat × Nat) := [(1, 0x4c)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private def certified24 := E19H3Case5Ordered.Case045API.verified_certificate 24 chunk24 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact certified12
  · exact certified17
  · exact certified18
  · exact certified20
  · exact certified24
