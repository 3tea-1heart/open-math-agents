import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1

namespace E19Case5GeometryWhole0

private noncomputable def C : Nat → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec

private def H1 : Prop := ∀ k ∈ [6], C k

private def H2 : Prop := ∀ k ∈ [5], C k

private def H3 : Prop := ∀ k ∈ [9], C k

private def H4 : Prop := ∀ k ∈ [10, 12, 17, 18, 20, 24, 3, 33, 34, 36, 40, 48], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.cover_five
  intro k hk
  change k ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 3).mp (h4 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 5).mp (h2 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 6).mp (h1 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 9).mp (h3 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 10).mp (h4 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 12).mp (h4 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 17).mp (h4 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 18).mp (h4 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 20).mp (h4 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 24).mp (h4 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 33).mp (h4 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 34).mp (h4 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 36).mp (h4 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 40).mp (h4 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 48).mp (h4 48 (by decide))

end E19Case5GeometryWhole0

namespace E19Case5GeometryWhole1

private noncomputable def Need : Nat → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec

private def H1 : Prop := ∀ t ∈ [6], Need t

private def H2 : Prop := ∀ t ∈ [9], Need t

private def H3 : Prop := ∀ t ∈ [10, 24, 3, 5, 33, 34, 36, 40, 48], Need t

private def H4 : Prop := ∀ t ∈ [17, 12, 18, 20], Need t

private theorem main : H1 → H2 → H3 → H4 → E19Case5GeometryWhole0.H1 := by
  intro h1 h2 h3 h4 k hk
  have he : k = 6 := List.mem_singleton.mp hk
  subst k
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 6).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.cover_five_six
  intro t ht
  change t ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 3).mp (h3 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 5).mp (h3 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 6).mp (h1 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 9).mp (h2 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 10).mp (h3 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 12).mp (h4 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 17).mp (h4 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 18).mp (h4 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 20).mp (h4 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 24).mp (h3 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 33).mp (h3 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 34).mp (h3 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 36).mp (h3 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 40).mp (h3 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 48).mp (h3 48 (by decide))

end E19Case5GeometryWhole1

namespace E19Case5GeometryWhole2

/-! Verify a third-mask group of the saturated six-outside case. -/

private def chunk6 : List (Nat × Nat) := [(64, 0x753a9e2ea291d5d4ea751d5d66d759cdd6f8759cdd66d75bacda5274ba8a4e936951f2ea753a9d2e936ba564eb7c3add2e936ba5d6e974bc1d2eb7bba5d252749d5d25229150a854), (64, 0x751b5d2b275be1d6f794ba5d26d75ba61ce974bc1ef267bba5d6e9873ddd2e974949d275773b9d27574c39d27574949d30e74948a4e974ba5d26679999d4ea75191d452293e8d452), (64, 0x29148a53374ba5d26475148a4fa351d4eb2b753a9e25236badd6eb753a9d46d759cdd6f8759ce5473759b5d673439b4ea52773b9d2ee74ba61ce975149d66e75ba4dae987151d4ea), (64, 0x2914a666a74ba5dae9753a9d533293a5d26d36951d4ea9e3a9d464751b5d2b275be1d6e9749b5d6e974bc1d6f875ba5d26d75bddd2e974948a452999d4a4e974bb5d27574ba666e9), (64, 0x749b5d6e9873de1ce974ba666e9773a698e9773dddcf774b15d2ec873a58af379cf0cc6632190c86475148a4527d1a9d4ea753c4a4ea754f9d4ea323a8daeb75be1d6eb36bacda52), (64, 0x751b5d6eb75bacdaf999cce66e9773b9d2ee74ba5dae974c39d2ee7bba9d533789b5d6eb75ba5d26d36ba61d29783adeeea753a8dae975bddd2eb74ba5d2f075be1d6f7933de4ce9), (9, 0xf175500aaea78badd4ea)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 6).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 6 chunk6 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H1 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified6

end E19Case5GeometryWhole2

namespace E19Case5GeometryWhole3

/-! Verify a third-mask group of the saturated six-outside case. -/

private def chunk9 : List (Nat × Nat) := [(64, 0x3a9d0da6d399cce6522994ca6722994ca452290cca653369b4dc53299b4a66e361c4d6702b9bcae332994cda6d369b8a6533694ca653369b4a66c361b0a653198cca66b3594c6653), (64, 0x753ad645274ba4a4ea753a9d2e936ba4dceb7c3add2e936ba5d6e974bc1d2eb293a9d2e974ba4f26130984a45234148a4522915ca4783b9b4da6d291d0a452291d4e86d3a9d0ec74), (64, 0x753a9d2e936ba5d2eb7bba5d2e975ba5d2e974bc1eef774badd30e74949d4e974ba5d2e9309bcc233753a9e8ea29149e8f4293a9d4ea7a3a9d475759b5d67375971d673759b5d6eb), (64, 0x75949d4e974ba5d2e97a148a4f47a1d656ea7a1b4e6eb2e3ace72a36a1ca4e9773a5d2e9873a5d46d373adf0eb7bc40db0e783de20f7873a9d4ea75949d47575bae1eeb39ba5d252), (64, 0x759b4a4527a3d1d2e976ba5d4ea2bbd0da6e75be1d66d783adf0eb7a184c261753a9d452293a9d6eb75949d252293a9d4ea753a9d2e936ba5d6e974ba5d6e974bc1d6eb74ba5e8e9), (61, 0xf47b1c9d46d75be5ecf47a3a5dce974bb5d2e9873a5dcf7753aa9cf436d35d6f875bde206d873c1d6f875bde20f7933d21d0e379a27e337a148a4f47a3a9d4577a1b5d65c)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 9).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 9 chunk9 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H2 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified9

end E19Case5GeometryWhole3

namespace E19Case5GeometryWhole4

/-! Verify a third-mask group of the saturated six-outside case. -/

private def chunk10 : List (Nat × Nat) := [(64, 0x75badd26d74ba4a86679998c8ea753d1d45229149e8f4753a9d4f4753d0eaea753a8eaeb36bace6eb7c3ace6eb36badd66d3a949d2ea7a3a4da5433198a452291d4e875319b4e673), (64, 0x3a3a9d6eb75949d2ea753a9e8e974ba4da547a148a4f47a1d6572b7a3e1d6ea369cdd6f8759ce546d43949dcee773a5d30e74bae1cea753a9d6ea759d4eaeb75c3dd673313a5d4f4), (64, 0x7cbd9e8f4313b9dc62313a5d26274ba61ce9773dde8f8759b61ceb7bbcde73c323d1e852293d1e8807a3a9d480321b5d6f8759b4a4527a3d1d2e976ba5e86d33198ccea753a9d475), (12, 0x7a3d9e8627a3add4f136badd66d)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 10).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 10 chunk10 (by decide +kernel))

private def chunk24 : List (Nat × Nat) := [(17, 0x33333d1e866330cc66f433198cc662b9a0ae64)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 24).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 24 chunk24 (by decide +kernel))

private def chunk3 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 3).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 3 chunk3 (by decide +kernel))

private def chunk5 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 5).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 5 chunk5 (by decide +kernel))

private def chunk33 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 33).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 33 chunk33 (by decide +kernel))

private def chunk34 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 34).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 34 chunk34 (by decide +kernel))

private def chunk36 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 36).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 36 chunk36 (by decide +kernel))

private def chunk40 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 40).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 40 chunk40 (by decide +kernel))

private def chunk48 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 48).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 48 chunk48 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H3 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified10
  · exact verified24
  · exact verified3
  · exact verified5
  · exact verified33
  · exact verified34
  · exact verified36
  · exact verified40
  · exact verified48

end E19Case5GeometryWhole4

namespace E19Case5GeometryWhole5

/-! Verify a third-mask group of the saturated six-outside case. -/

private def chunk17 : List (Nat × Nat) := [(64, 0x7a3d0cf2c2bbd8aef444970b85c2e3d8e46733984de61199a9ecf47a1a8cef47a208ce577b15cae677a3d1e8674499cb85c2e19cb8673395cce6a309a8d26834154e4723399cce67), (20, 0x7a3d9ec6f344fc66f433bd1e8f62bbd0c2f633bd0d467)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 17).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 17 chunk17 (by decide +kernel))

private def chunk12 : List (Nat × Nat) := [(64, 0x753add6eb36bae66e9773a5d266330cc66eaa01d5e2ea753c5d4ea75191d4eb36bae66ea3aba9d4eb75bacdaeb753add673759b5d67343ac9d266751d5d4ea753a8e6eb36baca474), (12, 0x75501d4ea78ba9d6eb75ba9d4f1)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 12).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 12 chunk12 (by decide +kernel))

private def chunk18 : List (Nat × Nat) := [(49, 0xf47b3cde73c323d1ecf47a3d0ccf67a1a9ecf47a4b650f4423d8c46679998cc6432191e86a7b3d1e8f6353d9e8f47b201ecf47a3d0cc65)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 18).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 18 chunk18 (by decide +kernel))

private def chunk20 : List (Nat × Nat) := [(16, 0x78998cc33199a8d46a35198cc33199a8d46a)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_third_spec 20).mpr
    (E19H3Case5Ordered.Case036API.verifyFiveThird 20 chunk20 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H4 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact verified17
  · exact verified12
  · exact verified18
  · exact verified20

end E19Case5GeometryWhole5

private theorem E19Case5GeometryWhole1.checked : E19Case5GeometryWhole0.H1 := E19Case5GeometryWhole1.main E19Case5GeometryWhole2.checked E19Case5GeometryWhole3.checked E19Case5GeometryWhole4.checked E19Case5GeometryWhole5.checked

namespace E19Case5GeometryWhole6

/-! Check second masks for the saturated six-outside case with first mask 5. -/

private def chunk5 : List (Nat × Nat) := [(64,0x29148a4572915ca4522f180ac562e17cbc5d2e148a4522915ca6532b158ac5b2d14cac532d14cb45a2d164ac5929148ac5229160a4572b94cac5329958a6522a950a8542a14ca452), (64,0x2b9a0ae6432988d461351a4d0683399cce5230198cc6529148c8522b158a46329158bc5d2e974bc632b158be5f31948a85431188a85429148a4562b16cb4542d150b4592b164c261), (64,0x74949d4ea753a5d25674969d65675ba5d25674badd2e9783a5d652753a5d2e974949de5274ba5dae92d3b8b4e974bb5d25a74bb1d252293a5d25a753add4e974ba5d2e974ba4cc66), (64,0x2b3add4eb2f149d2e9753a8ac5a75959d65675ba5d2f075949d4eb753a5d2e974999e666753a8c8ea29149e46a293a9d4ea78ba9d45e75959d65a75959d65a75959d6eb753aca4e9), (64,0x2b3adeeeb74ba5e0f77bbae1c52753a5d2e974ba5d2e974ba5d2be331997cf35f191e86a7b3d1e8807a3d108f542211e867333a9d45a75bccc8f429149e8f4753d1d4562d3acaceb), (64,0x933ddd70e293a9d2e974ba5d25277949d2e976ba5d25a77584b4f7b0ba5d2ed74969d30e74ba5d2ec7bd85eee9293a61ce9293a5d2e92d3dec25a2d3ddd2e974ba5d25a7bba5d2ea), (64,0x749a9e92842179d67a7a168ac7a2d438ad1088190a452791a8bc5a753c5d4562d3acaceb2f9e8aceb3d3a9d65e293a4b4e974ba61ce9753a8ac5a75959d6f793959d70e74ba5e0f7), (64,0x74bb5d25a77584b4e974bb5d25a74bb1dd61773a5d33374948a4e974ba4b4eeb0968b4f733ba5d2e974969ee5274ba9d45675badd2e9783add6f475949d4e974ba5d2e9293a5d2e9), (64,0x32148a4f2353a9d53d78ba8aceb2b3acaceb753aca452999a9d2e976ba5d4ea9e4cdd4562d3acaceb2b3add2e9783acaceb2b3aca4ea74ba5d2e974948a4ef9dd84a4529997a66e9), (64,0x74ba5dae974bb9eee9773a5d2ec77585dcf7b0bdec2e974ccdd2ee74c39d2f7873a5d2e974bb9ef617bbddd2e974ba5eebe9e3d100be7895a78f440159e8ed40158acf379cf17c64), (64,0x7bd2e212678d00aaea7552dd6eb753adf33399ccdd2ee74ba5dae974c39d2ee7bbaa66ea76badd6f776bae1ce974bc1d74b75bde4cf7934cdd70e7bc39d4e974ba5d2e97ccce7733), (12,0xa03c5d74b99ba5d2f47718a1cee)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 5).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 5 chunk5 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H2 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified5

end E19Case5GeometryWhole6

namespace E19Case5GeometryWhole7

/-! Check second masks for the saturated six-outside case with first mask 5. -/

private def chunk9 : List (Nat × Nat) := [(64,0x3415cae5e2f174bc5d2e978ae3d2b978c0562b168b8562b158f4572b8f47a3d2f170ac561e0f0b45a2d0f0ae572b8e876562b16876562b158ac582d16ce45a1d15874562c15c743a), (64,0x400fc7e801f8fc7e5e31958ac5f31958ac563d17cc662311fcfc7e3f1f87c7d31188c45a3e168b45a3e188b45a3e188b45a2d0f886432b168f8562b16cf63e2b0f8c24e1e984ae57), (64,0x1e978c0562b158be5a2f958bc5e1e8f4ba3d2f17cac562f1f8b45a3310ccc431f90d006540191006532190ac562f174ca5e2e974ba5d32978c6622f178c6801f8fcac5a31958bc5d), (64,0x22990d462311a90a452298cc4621fa10c66a30a0c7a611e8f4ae4435110ae57351a8ce6722208ce3d2b8f488673919cb83d2b8f47a673399886431ea04d06432204c85d2f1787a5d), (64,0x7a179ecf47a3a9e8ea2b168be562b158acea2b1f8b45a75158b47c2b158ac562d0f87a562b10c7a3d2190c7a3d1e95cae57331987a661e9a88a6a35114d46a350fccc4340114c86a), (64,0x2b1e9d4562f1f8c45a2d168f9112d3a8ac5a3e158ac7c88158ad102d1687d0d880fa21101e958ac5a1d0f4863d1e90c7e647a1a88af47a201e8f4423d508841e99c86ea1e968ac43), (64,0x2d1f0ac562b158b43e3e958acf47a0f4acea2b3d0d4f494210bc563d3d0b4563d16a225688440d4f422989e884318f4ceea750f4ac5a2b17de85e7b3d0bcea7a3a8ac5a31958be56), (64,0x1fbd07e3d1e9587ef41f959e94121958ac3d1e8fcc8f4228fde83d218f5d43d1e97cac431f8fcc8f42f3d9e8ea753d1d45631958ac5675158fcf67a3d0b47c31169d4ea21bd1d456), (24,0xa03c6974ba954622f431d3a96f4a098a2341a853a9710a5c429e3d)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 9).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 9 chunk9 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H3 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified9

end E19Case5GeometryWhole7

namespace E19Case5GeometryWhole8

/-! Check second masks for the saturated six-outside case with first mask 5. -/

private def chunk10 : List (Nat × Nat) := [(64,0x2e208ce462319d12672e198cc6619a04d064321908e75341d4ea813a91c8e473a9d0da6d369cce673369d4e66d369d5107c3e2188c643a9188c80231b4e673399b50e86431f0c47c), (64,0x36a19e87523119e8f47a3a9d46d399cdf0f8369b4da863e1b50c46231988c462b990cc662391cd468351a88c64231a8c28323118ae682b9a8d057351c8e46a339188c673399cd072), (64,0x439b4ea86311f0c47c3e446227c36c44f8463311c6633351a8d48623191e846351188cf4403d1e86f19bd0d446233d0aef62bbd1e8892e170b85c3395cce667511dd4ea751cce66d), (64,0x7a1b4da6a234a08d2c2b9708e737c1b50f11234adf12a3e444d4f423189e8f42319decf439170ce5733ba9d4ea369b5d46d399ccda7359445e8467a1d5e8f439ba8da73319ccda6d), (64,0x78990da88231188cf87a1c48c4735118c8f4233d106337a119ecf42b9988e33753a9d4ea753a9d47336a348c46323d08cf47a3d08c46751b4e663369b4da867b3d1e87c3e188c4f4), (25,0x8d78be11af836a36572b88bd2566288d06a033351188d3f2315c6647)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 10).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 10 chunk10 (by decide +kernel))

private def chunk12 : List (Nat × Nat) := [(64,0x2f3d0c6f42499cce3319998c8f47a3d1e8807a184ae497a3d0ce5c339989233330ccae6433198d465351a9146130924d468351a8d06a35208ce492499cce6733a08ce492499cc873), (29,0xf47a3d1e8ea36ba8da33323d1e8337a0cdd433333d1ec4924bd108f47a170b856)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 12).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 12 chunk12 (by decide +kernel))

private def chunk17 : List (Nat × Nat) := [(53,0x3d1f915523f1e90c7a3d218fc7e3f41aa48aa9228fc7e3f428f47a3d218f47a4f2793d068322915068b418fc8a4522a15064e418f488442212c963d)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 17).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 17 chunk17 (by decide +kernel))

private def chunk18 : List (Nat × Nat) := [(25,0x332311c8c464411c66334611d0c465f3a08c46741190c4646a35068c)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 18).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 18 chunk18 (by decide +kernel))

private def chunk20 : List (Nat × Nat) := [(7,0xcc663324924a050)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 20).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 20 chunk20 (by decide +kernel))

private def chunk24 : List (Nat × Nat) := [(3,0xf47a3d)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 24).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 24 chunk24 (by decide +kernel))

private def chunk3 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 3).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 3 chunk3 (by decide +kernel))

private def chunk33 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 33).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 33 chunk33 (by decide +kernel))

private def chunk34 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 34).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 34 chunk34 (by decide +kernel))

private def chunk36 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 36).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 36 chunk36 (by decide +kernel))

private def chunk40 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 40).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 40 chunk40 (by decide +kernel))

private def chunk48 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.five_spec 48).mpr
    (E19H3Case5Ordered.Case036API.verifyFive 48 chunk48 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H4 := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified10
  · exact verified12
  · exact verified17
  · exact verified18
  · exact verified20
  · exact verified24
  · exact verified3
  · exact verified33
  · exact verified34
  · exact verified36
  · exact verified40
  · exact verified48

end E19Case5GeometryWhole8

private theorem E19Case5GeometryWhole0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := E19Case5GeometryWhole0.main E19Case5GeometryWhole1.checked E19Case5GeometryWhole6.checked E19Case5GeometryWhole7.checked E19Case5GeometryWhole8.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := E19Case5GeometryWhole0.checked
