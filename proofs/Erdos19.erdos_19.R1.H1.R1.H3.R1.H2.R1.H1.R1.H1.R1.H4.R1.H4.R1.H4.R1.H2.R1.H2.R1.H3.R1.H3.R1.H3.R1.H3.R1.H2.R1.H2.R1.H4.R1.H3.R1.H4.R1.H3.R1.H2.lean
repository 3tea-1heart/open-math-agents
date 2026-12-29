import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1

namespace E19Case5GeometryWhole0

private noncomputable def C : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(3, 3)], C k

private def H2 : Prop := ∀ k ∈ [(3, 9)], C k

private def H3 : Prop := ∀ k ∈ [(10, 0)], C k

private def H4 : Prop := ∀ k ∈ [(3, 10)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 3)).mp (h1 (3, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 9)).mp (h2 (3, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 10)).mp (h4 (3, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (10, 0)).mp (h3 (10, 0) (by decide))

end E19Case5GeometryWhole0

/-! Split a saturated outside mask pair by the next mask. -/

namespace E19Case5GeometryWhole1

private noncomputable def Need : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec

private def H1 : Prop := ∀ t ∈ [6], Need (3,t)

private def H2 : Prop := ∀ t ∈ [5, 24, 33, 34, 36, 40, 48], Need (3,t)

private def H3 : Prop := ∀ t ∈ [3, 12, 18, 17], Need (3,t)

private def H4 : Prop := ∀ t ∈ [10, 9, 20], Need (3,t)

private theorem main : H1 → H2 → H3 → H4 → E19Case5GeometryWhole0.H1 := by
  intro h1 h2 h3 h4 key hk
  have he : key = (3,3) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3,3)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.cover_three 3
  intro t ht
  change t ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,3)).mp (h3 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,5)).mp (h2 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,6)).mp (h1 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,9)).mp (h4 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,10)).mp (h4 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,12)).mp (h3 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,17)).mp (h3 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,18)).mp (h3 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,20)).mp (h4 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,24)).mp (h2 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,33)).mp (h2 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,34)).mp (h2 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,36)).mp (h2 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,40)).mp (h2 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,48)).mp (h2 48 (by decide))

end E19Case5GeometryWhole1

namespace E19Case5GeometryWhole2

/-! Verify the next-mask group of saturated six-outside certificates. -/

private def codes6 : List (Nat × Nat) := [(64,0x10341a0263808040d068098e0d010099ecf0131c00020b31c280804020100201028140201008140a01008040fb08081e07050281413010080402010083e0705028141f000003e02), (64,0x402010160b028040a01008040f068081e0705028260f0d808040504020100701008140a01008040a05008040207d84040f03828140a078080402010140a150a8142c02010100802), (64,0xb05810080b058140a05028280704020280804326c2080401d9e080a01c140a0503c820a050281ecd07d841e14208502a14650542c160b0508214020501a1406844220d06834080d), (64,0x100804c7b08080a15028080404020080402010081a02014181b07010099e020031c04160131e0c026380004020101c3e000387c3ed10f87c2ad0040202c16040202c16050281008), (64,0x503c280804020100a050500e08040500e0a050259ace0a1042a1420810120d088201402010080e13028201002010281402010080402015840402b083c0e0a0504e0e0f010080400), (64,0x5008040201322c202028142a050a8582c0201010080201008040d0103404026780800c7010082c160131d8e160380804070f8000e160505028140b008140f010082a0d63b3d8ec7), (64,0x63b1c280a0507c3ed60f87c2a080405810080b02814140382010070502828410a90408080402804020384c0a07040201161040219e0801008140a010080402b08081e07050280402), (34,0x2c0a678342c020503c0402678358ecf63b1c14c7638542c0a0a0502c020503c04020a8358ecf)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,6)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 6 codes6 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H1 := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact checked6

end E19Case5GeometryWhole2

namespace E19Case5GeometryWhole3

/-! Verify the next-mask group of saturated six-outside certificates. -/

private def codes5 : List (Nat × Nat) := [(64,0x10081ecc0100814020102814020a32c040208040040263b2c040a65808040206b2d960b040280e07048140e08010080402038180402028100402010080402010040003010080200), (64,0x4040200a05008040f068081e060506c0a0804048101001008140a01008140a0103c040207b30040f05008040a050098ecb010418e0d0581c1008040200402050280402010281402), (64,0x500996c70104004c7658098e0d0332c0e020100804cb65b2c160b0582c100808040140804040200a050500e0804050100808040201403828140f0182814ce07b341ecc078981a08), (64,0x80281e0f0506c240a078298ec704020140201028040f0100814020a31c1ec7040201414038202807050259ace040280402028201002010281402010080402660080406050180402), (64,0x6382c160b04020200a0a01c1007050201402010140e0804020201001008140a0100804026600814020102804cb638080410080098ec713035960701008040265b2d961005050140f), (62,0x200a64828200a0783c14cb648281e0a63b1c100805008040a01008040a0131d8ec709040141405040140f0782836120503c14c763820101405008040a01008040a010518e0f)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,5)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 5 codes5 (by decide +kernel))

private def codes24 : List (Nat × Nat) := [(9,0x12058542c160902c2a16)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,24)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 24 codes24 (by decide +kernel))

private def codes33 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,33)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 33 codes33 (by decide +kernel))

private def codes34 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,34)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 34 codes34 (by decide +kernel))

private def codes36 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,36)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 36 codes36 (by decide +kernel))

private def codes40 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,40)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 40 codes40 (by decide +kernel))

private def codes48 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,48)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 48 codes48 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H2 := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked5
  · exact checked24
  · exact checked33
  · exact checked34
  · exact checked36
  · exact checked40
  · exact checked48

end E19Case5GeometryWhole3

namespace E19Case5GeometryWhole4

/-! Verify the next-mask group of saturated six-outside certificates. -/

private def codes3 : List (Nat × Nat) := [(64,0x4020100801008140a01008040a0500804020103ec2020781c140a01008140a0100828000100990c70e8280002010080a0406808040d0681000020231c0402010500414010502802), (64,0x3b3804020100ac202638740000038080402014198e020131c3a0864821920a0505010080a3240e0f20828140a6503410c905028040207834040f05028360864808140f010298e14), (64,0x382010020102804020100805610131c3a070501c0a040100808c7028098e0a050200e0a20b3814020102836080102804020783c140f0102804c7000098e0d638002802010080402), (32,0xe82192080501c100805008141b0282010c903808040a01008040a050098ec7650340814)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,3)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 3 codes3 (by decide +kernel))

private def codes12 : List (Nat × Nat) := [(64,0x68080c0a0d82c16150b0582c1604020201004020201005028140a07b341ecc079082a160b0101a11068341a110b034040a0d82c2c0805054280d0882010080103c0e0a0983c0402), (31,0x2c16160b020100a053342a04068582c0d0102836160b020100a053359c15020342216)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,12)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 12 codes12 (by decide +kernel))

private def codes18 : List (Nat × Nat) := [(56,0xf87c2a160a859aa2c160582a1617354582d168b05a2c0f87dacd60f87c2a150a85864150b05864d50b058642c0b0585a2d168b1a82c1634c582c160b05a2c)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,18)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 18 codes18 (by decide +kernel))

private def codes17 : List (Nat × Nat) := [(42,0x160b09040940301848202e2500c060301890060b0582c24120704820100712820100180c4e031380c24120800da403)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,17)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 17 codes17 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H3 := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact checked3
  · exact checked12
  · exact checked18
  · exact checked17

end E19Case5GeometryWhole4

namespace E19Case5GeometryWhole5

/-! Verify the next-mask group of saturated six-outside certificates. -/

private def codes10 : List (Nat × Nat) := [(64,0x100a0f070107c3e150b0202c080b0202c0a050281408040b192080383c580a050282814160b064160a0b0580d0a0201016050081402010081e0d0103c0e0a0503c0402040081402), (64,0x40219207050281e2c050299c0f07850282c0b050821416850580d088341a11040202c0a0102804020103c1a020103e0c0f0382814130786c041b010201402050081e0f0783c140f), (64,0x432410071602814142085058150b0b01a08040582c08040582c0a0102804020103c1a020781c140a078280402040219ec90401c04020502804020102814020b0202c0a04020140a), (21,0x1f0fb583e1f0a8542c08040582c080405810080b0281408)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,10)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 10 codes10 (by decide +kernel))

private def codes9 : List (Nat × Nat) := [(64,0x4040101005028280804050101007904140a07820200a05008040f0683c141b04048040a07808140c05848100a06844100808028040201008140f01008140201030040e06818180c), (64,0x8008040a0503c040205028180c040401408050501008080500e0a0503c480a670901e0f04040140a010081e0d0103c0c0a0d8202402050081402078081e0f01028040c658301612), (38,0x160b05848100808040100808028280704020101012028100808040140a010081e0d078283605040202408)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,9)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 9 codes9 (by decide +kernel))

private def codes20 : List (Nat × Nat) := [(14,0x160b0b0582c160584816150b0582c16)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (3,20)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 3 20 codes20 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole1.H4 := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact checked10
  · exact checked9
  · exact checked20

end E19Case5GeometryWhole5

private theorem E19Case5GeometryWhole1.checked : E19Case5GeometryWhole0.H1 := E19Case5GeometryWhole1.main E19Case5GeometryWhole2.checked E19Case5GeometryWhole3.checked E19Case5GeometryWhole4.checked E19Case5GeometryWhole5.checked

namespace E19Case5GeometryWhole6

/-! Check a smaller group of saturated six-outside profiles. -/

private def chunk3_9 : List (Nat × Nat) := [(64, 0x582c7a0b0402024100a0201010040402824050281e0d050287a0a078507a3d1e8501a140a0f01010040e8760a0503c1a0a050281e0f07834140a1d02874120503c1420070e81a3a), (64, 0x208507a16210f42c160a10428140a0341a1406844460d0690010080b028140a0503c1a0f0783c1a0a050287c1f1f85410080b0281e2c050b0581404058140f06828140a078f8143e), (64, 0xb0585c452280c061f0a8b05a2c0582c160b1e8f41c12090404e03018388810018900603070f47a030182c160b1e90c2c0804058100a0402010080b020140a040207a0a078a01414),
 (64, 0x40f47a3d050281e2807b641e166c834861604058140a04020583f040b01e2c0502814320b364100a0503c1a0f0683c1408078287c081e8281a3d058f47a3d0b0f4163d218588445), (64, 0x86b6c7c3e040f4140a078901ed907834740f0783c743d058f42c16218fc7e3f218fc2c16191142c160b0b45ad4160b07ed4160b19e2c160b4580b1e84020271e8f47a03058582c08), (64, 0x7859b223068e82c080b0281408040b07e0816028140f16028140a1403c1e0f078c82cd96c88c1ad96c844100a0503c1a0f0683db00f6c029b03e040281e0a6c03c1e0f078281e3e),
 (64, 0x21820860f6c028140a1f1f4140a0502c7a1008020103d1e828200d04040140a0b0582c450b0b4582c160b45a2c16040203d1e80c0624120582c08040f47a3d050281e2807b641e28), (64, 0x40207a3d1e828142807b641e166c8581a431f8fc7e431f8582c08040582c16050281008160fc10081633c580a05028643f0b059b208040582c16050281e0d078341e0a050201043), (27, 0xf47a3d1e8587e3f1f8582c450b0b0582c1e8f420101e8f4163d1e8f42c16)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 9)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 9) chunk3_9 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified3_9

end E19Case5GeometryWhole6

namespace E19Case5GeometryWhole7

/-! Check a smaller group of saturated six-outside profiles. -/

private def chunk10_0 : List (Nat × Nat) := [(64, 0x549155245229157645270f488ba2612c88446092582514d924929b60a6d369b24b052cc04b2581c0e5403950964b26d2c9624a592c031200c069249248a238248d46a9b5f8388c92), (64, 0x1f9387a4c22130883d1e8f47a4924a6d36c14d8392c494b1252caa492488c9b5f9193696071188c474b2592c4701a4924881c0d47ac2289258449249188e431e8f47a4f271347a3d), (64, 0x4d91c8c464b1188e0301a592c924911c480349249248d238e070141a8d46a111ab88582c1a9249249232fd10475f91c8c461e90c7a3d1e9148a45218fc7e3f3f2a55245549147e3f),
 (64, 0x1c11d1a47088d48046231188e45549307a2c072592492490d4464601a486a35469188aa9229147e4c221107a3d19070582c1626c1c9624a5892034924924924b00d2424492486a23), (64, 0x5f9188cbf1c1248c47239187a3d1e8fc7e3d1e924924960a6e70c14db0492c124a6c1c0e4b1252c4924a589249249197e47239188c462311d2c462311d2c964b1188c474411d7e47), (28, 0xb057ebf5fafd7c6a4046a346a354683c1e495f8f47e3d24b05820e4b2589249)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified10_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (10, 0)).mpr
    (E19H3Case5Ordered.Case036API.verify (10, 0) chunk10_0 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified10_0

end E19Case5GeometryWhole7

namespace E19Case5GeometryWhole8

/-! Check a smaller group of saturated six-outside profiles. -/

private def chunk3_10 : List (Nat × Nat) := [(64, 0x2311c060b0b05810080804010420b0d01a35068d41a350687c2c080b0b028320b0d4582c068b0100f051181616238488c240182c66160402010140b0506a0d1a8d46a080403c140f), (64, 0x160b01a3504028140f078286c0f8383c1e46058cc2c160b07c8c462307c8c160b05864460b0582c2c160b0160b23040200e2311820100180c4e0309041ce120804006d20180c1c46), (64, 0x180c0603121188c030189048160b020101008020140a0503c1e420b0d01a35068d41a35088d5c40d7103c0c1604058140a050b0140a0a0c82c140a0d4582c068b022351a8d46a35),
 (64, 0x507c8c462307c8c160405810080b058102c1602028462305864460b058582c068b010080b058100f06828140a678582c16191182c16168b05810080388c100800c4e03080482024), (61, 0x461982c1633198583e46231188c160b1182c161602c16332311820102304020030804820462302c1633198cc2c160b04010080804010420a8582c161a0341a35068d41a16)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 10)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 10) chunk3_10 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified3_10

end E19Case5GeometryWhole8

private theorem E19Case5GeometryWhole0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := E19Case5GeometryWhole0.main E19Case5GeometryWhole1.checked E19Case5GeometryWhole6.checked E19Case5GeometryWhole7.checked E19Case5GeometryWhole8.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := E19Case5GeometryWhole0.checked
