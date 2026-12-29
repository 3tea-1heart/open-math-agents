import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1

namespace E19Case5GeometryWhole0

private noncomputable def C : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(6, 0)], C k

private def H2 : Prop := ∀ k ∈ [(9, 0)], C k

private def H3 : Prop := ∀ k ∈ [(12, 0)], C k

private def H4 : Prop := ∀ k ∈ [(3, 17), (3, 18), (3, 33), (3, 34), (3, 36), (3, 40), (24, 0), (34, 0), (40, 0)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 17)).mp (h4 (3, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 18)).mp (h4 (3, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 33)).mp (h4 (3, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 34)).mp (h4 (3, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 36)).mp (h4 (3, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 40)).mp (h4 (3, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (6, 0)).mp (h1 (6, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (9, 0)).mp (h2 (9, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (12, 0)).mp (h3 (12, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (24, 0)).mp (h4 (24, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (34, 0)).mp (h4 (34, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (40, 0)).mp (h4 (40, 0) (by decide))

end E19Case5GeometryWhole0

/-! Split the first outside mask 6 by the second outside mask. -/

namespace E19Case5GeometryWhole1

private noncomputable def Need : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec

private def H1 : Prop := ∀ k ∈ [9], Need (6,k)

private def H2 : Prop := ∀ k ∈ [6], Need (6,k)

private def H3 : Prop := ∀ k ∈ [10], Need (6,k)

private def H4 : Prop := ∀ k ∈ [12, 17, 18, 20, 24, 3, 5, 33, 34, 36, 40, 48], Need (6,k)

private theorem main : H1 → H2 → H3 → H4 → E19Case5GeometryWhole0.H1 := by
  intro h1 h2 h3 h4 key hk
  have he : key = (6,0) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (6,0)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.cover_first 6 (by decide)
  intro k hk
  change k ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,3)).mp (h4 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,5)).mp (h4 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,6)).mp (h2 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,9)).mp (h1 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,10)).mp (h3 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,12)).mp (h4 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,17)).mp (h4 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,18)).mp (h4 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,20)).mp (h4 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,24)).mp (h4 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,33)).mp (h4 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,34)).mp (h4 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,36)).mp (h4 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,40)).mp (h4 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,48)).mp (h4 48 (by decide))

end E19Case5GeometryWhole1

namespace E19Case5GeometryWhole2

/-! Verify the second masks under the first outside mask 6. -/

private def codes9 : List (Nat × Nat) := [(64,0x1e8f47a9d4f261249249279243c5128944a11d0ed283a1d0e9403a1d0e940941d28140944a251383a4b2593a3a4fa4924924e0e8743a4b2593a3a4fa49249249279243a1d0e93a9c), (64,0x4ea753e9e4fa753c9f4ea7546a21f0f8863f5126546a251289443f4ea793e9e4ea7944a21f0f87c4e4a8f52ca24b2592c9d51a9144a25128946a251a6128984c2607a3d4ea612496), (64,0x218f47a3d4b259364d1e8f48a9b229148a3f22aa55045270f52c444b25928a85411088984c2607aa74c0f528982710c863d5128944a65328944a3518f47ea3512887a3d1fa8d4a9d), (64,0x4ea753d014f4053d014ea753a9d510f8863e4ea552a967f28944fe7f2592c3d1e8f47a9d4ec013e92494013e92492487a92510e874964b2753a3a4fa49243a4fa492492490e87492), (64,0x7f0fd503f1fa147e954a8f52cfe603fdfcfe4b0f47a961e8f47a3d53a9d5492492a92492490f52443533fe04a31ea893d014ea7486437f3f944a2513f9fca4518fc7ea31fa8944fe), (64,0x49459443a1d0e874a04e0e92c964ea74749f4924941151d27d249249281383a4945475148a8e875144e0e874921d0e87a3d218f47a3d229148a43218fc7e7e4dbf9fcfe22aa08afe), (64,0x51a8c7e3f518fd3a9d4fa7d3aa2513f93a9d4f40603004f4053a9d4ec013d164ea8d443e80a82023e504547c434e8f87c9d1f27541151f0f92cfe512607a3d4ea7531004fa4a003d), (64,0x80a753c3e7f406029f4f27a03157f40525321d27125158a915fcfe22c5c7e3f53a59fcff4c0f47a3d53a6130aa490f524a6518f53a9d4fa75449d4f4053b008b0f9fcfe51289fca3), (64,0x4b3f9443d1e8f53a9d4c27d243d4928944fe7f0ea02941d2592a964b2552ca6532753a3a4fa49243a4fa492492490e8771a1d0e8769d4ea75fc927f115fd317f4c47a927fc693e9d), (64,0x1e8f6029d3f10c7e431f8fcfc7e7f3f9fca251289fc3f518fc7ea31fa887ea21f8fdfcfe4ea76030180a753a9d4ea8944a27f3f87d019a40486438110e36431f27d3a9d4e8f47a3d), (64,0x1e9147efe1ebf87a3d7fbfc7a3d1ea74fc3f7f3f87e3f4f3fa683d7f0f524fe9a259251a1e8f47a451f8fd36fe7f1147e3f1e8f47a967f3fc7a3d1e8f4863d1ea994c3d518f47aa2), (36,0x7fa9a34a680a76b50180c06b2fe80c6e34fe80c0669348ad622b1a7f4052959ac45636928ac6a2b57)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,9)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 9 codes9 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H1 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact checked9

end E19Case5GeometryWhole2

namespace E19Case5GeometryWhole3

/-! Verify the second masks under the first outside mask 6. -/

private def codes6 : List (Nat × Nat) := [(64,0x492491c8e7d8cdf6334726d369b47239369b472391c9b4da6d34954da65309a4aa412c994b241328e4c2393097482592a334724d288e48a39269248a391c8e47239203319a411e8e), (64,0x5524924924aa411c9a483f91c8e4aa5466964b3f9faff7f3f920967fa59fe964b259fcfc47239f8924923d549249249248e7ebed2c337da49f6964b0cdf88e473f124927dbed2492), (64,0x493ee26fb19a511c9148bed24fb492391c90473ec66fb47c49f6334724df6fb4a8cc669b4a8cc669b4da65329b4da5466964b3f950ff7f3f950967fa59fe964b259fca753aa92492), (64,0x7f2391c8f7f3f927304b3f1f8924924a5e9247a45f6fb9744d229297249252e4923e5c8e47bf51c8f4723d1efe4ca5130907f2391c977f239fe984c23954977dbed2c337dbed24fb), (64,0x7fa3954fd7da412c95198cdf6fb49249f6954a8cd288e48bed249247239208e7dbec663319bec668e49bedf69b7fbf950fe7f3fa63314b29d54924924924ff483fd1c8f47a3d1cfd), (64,0x4b2592a3319bf54cff7e2393499483f9f89919a59fefe7f2412c964b24924927ebf9fd4349a5866924b0cd2492493f11c33a1509f9427e3f12a9a4cbfd34994826526954cbf9feff), (64,0x7dbedfd567f3f9f8fc7e3f2a6fe7dbedf6fe7f25260fb7da51292e89cc25c337e3f1249297555f92e7e46e5d137e0cea943a9bedf6fc893f06695198cd32994c8cd2cff7f3f95096), (13,0xa67fbfdfea67fa4df89349bf12753)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,6)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 6 codes6 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H2 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact checked6

end E19Case5GeometryWhole3

namespace E19Case5GeometryWhole4

/-! Verify the second masks under the first outside mask 6. -/

private def codes10 : List (Nat × Nat) := [(64,0x8c11866954d91c66334da6c8c464da6d2a334b3f980a823119fc964b3fd2cff4b2592cfe53a9d5492492a9249249255449e432888c9e80a548c9b23a592ca82325130955111d3c9e), (64,0x80c048e472311a6331492488f014f26d36fe7f11950967f11930984b3fdfe9653a6130924b3f928984c2a9249251291fea28d27a029e8cc61fca22346d44468d27a03014f406329e), (64,0xacbfa3433199188c46232588c33532788c461991c8e464d91936464a91866334b259fc46232a1feff4b1188cfe7f2552a4719a89444723c060286431188d04512888c467f11a029e), (10,0x1feff5323603019a4691b01)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,10)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 10 codes10 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H3 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact checked10

end E19Case5GeometryWhole4

namespace E19Case5GeometryWhole5

/-! Verify the second masks under the first outside mask 6. -/

private def codes12 : List (Nat × Nat) := [(64,0x7f12492497f3fa36fe4b2492492492493aa37f3f950fe24a6130aa4c2a8663381a6d36957f3f92c9624a5892965524924954a924669b4ca6c92964b26536965412536494c26130aa), (28,0x7f3f94cfe7fbfdfe9d4ea7466334ca6466fe7f2592c961992466334ca6492fe)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,12)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 12 codes12 (by decide +kernel))

private def codes17 : List (Nat × Nat) := [(64,0x1e8fc7a45549307a451f9107a3d1e90c7a3d1e9148a45218fc7e431f8fcfc7e54aa48a4522aa48a3f1f8fd0a3f271387a4c2211098441e8f47a3d1e8f47a4f279348a4522a14884b), (3,0xf47e3d)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,17)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 17 codes17 (by decide +kernel))

private def codes18 : List (Nat × Nat) := [(20,0x198cc8c47741188c3323a208e33199190c46234108cab)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,18)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 18 codes18 (by decide +kernel))

private def codes20 : List (Nat × Nat) := [(6,0x6633198cc9249)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,20)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 20 codes20 (by decide +kernel))

private def codes24 : List (Nat × Nat) := [(2,0x7a3d)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,24)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 24 codes24 (by decide +kernel))

private def codes3 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,3)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 3 codes3 (by decide +kernel))

private def codes5 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,5)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 5 codes5 (by decide +kernel))

private def codes33 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,33)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 33 codes33 (by decide +kernel))

private def codes34 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,34)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 34 codes34 (by decide +kernel))

private def codes36 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,36)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 36 codes36 (by decide +kernel))

private def codes40 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,40)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 40 codes40 (by decide +kernel))

private def codes48 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (6,48)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 6 48 codes48 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H4 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked12
  · exact checked17
  · exact checked18
  · exact checked20
  · exact checked24
  · exact checked3
  · exact checked5
  · exact checked33
  · exact checked34
  · exact checked36
  · exact checked40
  · exact checked48

end E19Case5GeometryWhole5

private theorem E19Case5GeometryWhole1.checked : E19Case5GeometryWhole0.H1 := E19Case5GeometryWhole1.main E19Case5GeometryWhole2.checked E19Case5GeometryWhole3.checked E19Case5GeometryWhole4.checked E19Case5GeometryWhole5.checked

/-! Split the first outside mask 9 by the second outside mask. -/

namespace E19Case5GeometryWhole6

private noncomputable def Need : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec

private def H1 : Prop := ∀ k ∈ [10], Need (9,k)

private def H2 : Prop := ∀ k ∈ [9], Need (9,k)

private def H3 : Prop := ∀ k ∈ [12], Need (9,k)

private def H4 : Prop := ∀ k ∈ [17, 18, 20, 24, 3, 5, 6, 33, 34, 36, 40, 48], Need (9,k)

private theorem main : H1 → H2 → H3 → H4 → E19Case5GeometryWhole0.H2 := by
  intro h1 h2 h3 h4 key hk
  have he : key = (9,0) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (9,0)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.cover_first 9 (by decide)
  intro k hk
  change k ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,3)).mp (h4 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,5)).mp (h4 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,6)).mp (h4 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,9)).mp (h2 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,10)).mp (h1 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,12)).mp (h3 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,17)).mp (h4 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,18)).mp (h4 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,20)).mp (h4 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,24)).mp (h4 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,33)).mp (h4 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,34)).mp (h4 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,36)).mp (h4 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,40)).mp (h4 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,48)).mp (h4 48 (by decide))

end E19Case5GeometryWhole6

namespace E19Case5GeometryWhole7

/-! Verify the second masks under the first outside mask 9. -/

private def codes10 : List (Nat × Nat) := [(64,0x18388c46351188c460189006030180cae242b9188c460189006b5562b084b446a34847523a348e470a0e028143a91d1a470a2cc28141a9cc6ab21a8d46a731a8d4840f078508c2c), (64,0x2b95c065c0195d5842239d4ea421a9cc6ab2430c86446160506a2c160b4640f561188c462bad55847562b1588d352311a6a239a88e6a351186446231a90cac231188c574615cae6a), (64,0x1a9cc6ab2398d56520190c88c141683c580f078502835160b05a731a8d46a353a8c8c40f0783e3e0f9003c8cac561a8d46a431186446351188c6a160b058ac2b9a88c463515c0657), (64,0x8283e6a0f312008c2c2300cae5c07ac86a35900b06a0f351a8646a23118d462160b0582c2b9a88c463500c06570195cae571200c48031219cae674691cea750a2cc1e0f07908eab2), (64,0x191188c6a160b15883562b08e5723118d4032b95cae575611d58474691c8f373aad070752111d1a47398d5648d431188c46191186446231d4582c160508c46231d4582c168ca6c32), (50,0x11b0546c151b3707a3566354683c81208283ebc358283c1e0f18d75586a2311958465611c70bf211188c32232b08eac239a8d486231188cc5)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,10)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 10 codes10 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole6.H1 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact checked10

end E19Case5GeometryWhole7

namespace E19Case5GeometryWhole8

/-! Verify the second masks under the first outside mask 9. -/

private def codes9 : List (Nat × Nat) := [(64,0x578c864140a0b05832190b028630a0501e2c079681e2c07850582c16050582c161fc643257188c40f5683cb40f0783d5a0f079641eac2b850bc0e0a03c480f078f41c0f2b83c1e59), (64,0x1e8f47a572b838066a338381c6a2b8f47a3d01890063d1e9388643212bc9e422f2bd625e2110828141ea0428b00a0501e28079681e0f0a1787a3d1e97846112f1081e5a459f88632), (64,0x160b47a432f0f41e5a218c864320a0fc1e2c07968640f2d10c1e0f218f47a3d2b9387a43218f4d44554aa4d44535114d46a3510c6445190c8d485161a8582c1618cc462160b09cac), (64,0x1e99c845e2f0f4bc5a07968500f190c8645e2d0507e14078b01e5a1403c1e0f0797864622d03cb51f07968871e0783e3a0f0783cb31c2c9687a431e90c7e3235114646a400fe0a2c), (64,0x1e90c7a3d2f0f47a3d1403cb4431f8fc7e32192bc645e0a0b0583f828b01e5a2f0c95e328283d5a0f2d10d5e432183d5a0f2d1663c591e8c85a2c2d03c1e0f079a86445314145a2c), (38,0x26f375803eb840904145b0507c14620f078c639050783eb71c1e8fc643d1e8fc64321e8f47e83191145905)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,9)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 9 codes9 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole6.H2 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact checked9

end E19Case5GeometryWhole8

namespace E19Case5GeometryWhole9

/-! Verify the second masks under the first outside mask 9. -/

private def codes12 : List (Nat × Nat) := [(64,0x161a8582c162d558ac561255849352d8ae57351a8ce6a352d8d46a1380cae032b95c92572480c48030180c06242b80cae492b95c92671219d58423a978ea492f1d49235398d4bc35), (64,0x2f178d46a404145a2c351a8ae492b924060333890ce5a2f17892495c314d46a3520101055615c92572499cb8675612558492bab0924956124d46a352e570b85c0c8d4b7191a96e6a), (42,0x20b0582c166e359b90092b8350b158572492492495c31570c5351a8582c82ab092ac2495c924924924d42c3515c065c)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,12)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 12 codes12 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole6.H3 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact checked12

end E19Case5GeometryWhole9

namespace E19Case5GeometryWhole10

/-! Verify the second masks under the first outside mask 9. -/

private def codes17 : List (Nat × Nat) := [(64,0x549147e3d218f47a431f8fc7e835491552451f8fc7e851e90c7a3d1e8f49e4e418f47a431e8f48aa9549148a4545a0d06431f8fc8abb54a148a4522a0c9c3d1eae89844221107a3d), (9,0x3d1f8f47a3f22aa47e45)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,17)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 17 codes17 (by decide +kernel))

private def codes18 : List (Nat × Nat) := [(38,0x17c462311c8c4723235d046232208ebe23a308e86232f9d046233a10c46231191abc4191d1047462351a47)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,18)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 18 codes18 (by decide +kernel))

private def codes20 : List (Nat × Nat) := [(14,0x924924924a2495f2f89250249257abd)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,20)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 20 codes20 (by decide +kernel))

private def codes24 : List (Nat × Nat) := [(1,0x3d)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,24)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 24 codes24 (by decide +kernel))

private def codes3 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,3)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 3 codes3 (by decide +kernel))

private def codes5 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,5)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 5 codes5 (by decide +kernel))

private def codes6 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,6)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 6 codes6 (by decide +kernel))

private def codes33 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,33)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 33 codes33 (by decide +kernel))

private def codes34 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,34)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 34 codes34 (by decide +kernel))

private def codes36 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,36)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 36 codes36 (by decide +kernel))

private def codes40 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,40)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 40 codes40 (by decide +kernel))

private def codes48 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.second_spec (9,48)).mpr
    (E19H3Case5Ordered.Case036API.verifySecond 9 48 codes48 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole6.H4 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked17
  · exact checked18
  · exact checked20
  · exact checked24
  · exact checked3
  · exact checked5
  · exact checked6
  · exact checked33
  · exact checked34
  · exact checked36
  · exact checked40
  · exact checked48

end E19Case5GeometryWhole10

private theorem E19Case5GeometryWhole6.checked : E19Case5GeometryWhole0.H2 := E19Case5GeometryWhole6.main E19Case5GeometryWhole7.checked E19Case5GeometryWhole8.checked E19Case5GeometryWhole9.checked E19Case5GeometryWhole10.checked

namespace E19Case5GeometryWhole11

/-! Check a smaller group of saturated six-outside profiles. -/

private def chunk12_0 : List (Nat × Nat) := [(64, 0x249190c462311c8e46218f47a3d1e93c7a3d229148a8b418fc7ea922aa48a45228fc9c3d1e910984c22110884b1e8f492c34da6ca29b249a92c964b12492964b25892494b19d2492), (62, 0x8e461e8fc7a9b249248e461e8fc7ac54d9249249231147e441e9252492741147e441ec849292492488e47239190cbe1e8f4863f1fa0c8a45228fc7e3f429387a3d1e9247a49)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified12_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (12, 0)).mpr
    (E19H3Case5Ordered.Case036API.verify (12, 0) chunk12_0 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified12_0

end E19Case5GeometryWhole11

namespace E19Case5GeometryWhole12

/-! Check a smaller group of saturated six-outside profiles. -/

private def chunk3_17 : List (Nat × Nat) := [(54, 0x7a3d1f91552451f8f47a431e8f47a452290c7e3f1f8fc7ea9229155245228fc7e3f1f8fc7a3d221107a3d218f47a4f271347a45229389a3d221309644)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 17)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 17) chunk3_17 (by decide +kernel))

private def chunk3_18 : List (Nat × Nat) := [(27, 0x1188e4646ba08c4619a208e33198cd1847431188c4623119d0e823119d046)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 18)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 18) chunk3_18 (by decide +kernel))

private def chunk3_33 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 33)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 33) chunk3_33 (by decide +kernel))

private def chunk3_34 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 34)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 34) chunk3_34 (by decide +kernel))

private def chunk3_36 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 36)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 36) chunk3_36 (by decide +kernel))

private def chunk3_40 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 40)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 40) chunk3_40 (by decide +kernel))

private def chunk24_0 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (24, 0)).mpr
    (E19H3Case5Ordered.Case036API.verify (24, 0) chunk24_0 (by decide +kernel))

private def chunk34_0 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (34, 0)).mpr
    (E19H3Case5Ordered.Case036API.verify (34, 0) chunk34_0 (by decide +kernel))

private def chunk40_0 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (40, 0)).mpr
    (E19H3Case5Ordered.Case036API.verify (40, 0) chunk40_0 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3_17
  · exact verified3_18
  · exact verified3_33
  · exact verified3_34
  · exact verified3_36
  · exact verified3_40
  · exact verified24_0
  · exact verified34_0
  · exact verified40_0

end E19Case5GeometryWhole12

private theorem E19Case5GeometryWhole0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := E19Case5GeometryWhole0.main E19Case5GeometryWhole1.checked E19Case5GeometryWhole6.checked E19Case5GeometryWhole11.checked E19Case5GeometryWhole12.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := E19Case5GeometryWhole0.checked
