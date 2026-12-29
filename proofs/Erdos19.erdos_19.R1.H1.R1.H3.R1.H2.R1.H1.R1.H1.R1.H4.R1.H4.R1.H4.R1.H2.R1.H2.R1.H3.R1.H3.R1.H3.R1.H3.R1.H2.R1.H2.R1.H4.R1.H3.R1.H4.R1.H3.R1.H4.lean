import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1

namespace E19Case5Combined0

private noncomputable def C : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(3, 5)], C k

private def H2 : Prop := ∀ k ∈ [(3, 6)], C k

private def H3 : Prop := ∀ k ∈ [(3, 12)], C k

private def H4 : Prop := ∀ k ∈ [(17, 0), (18, 0), (3, 20), (3, 24), (20, 0), (3, 48), (33, 0), (36, 0), (48, 0)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 5)).mp (h1 (3, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 6)).mp (h2 (3, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 12)).mp (h3 (3, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 20)).mp (h4 (3, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 24)).mp (h4 (3, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 48)).mp (h4 (3, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (17, 0)).mp (h4 (17, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (18, 0)).mp (h4 (18, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (20, 0)).mp (h4 (20, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (33, 0)).mp (h4 (33, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (36, 0)).mp (h4 (36, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (48, 0)).mp (h4 (48, 0) (by decide))

end E19Case5Combined0

namespace E19Case5Combined1

/-! Check a smaller group of saturated six-outside profiles. -/

private def codes3_5_3 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_3 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,3) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,3)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 3 codes3_5_3 (by decide +kernel))

private def codes3_5_5 : List (Nat × Nat) := [(64,0x400c060201121b00201b2c04020804004d76b80804020e82c38070402036070d81c0e070d00c06020281c10020100804070c00804050280804190100804180100804020105c2e17), (64,0x104004d76b80804021036244d80436404020100820026bb5dae0b0584020080404020d96c8a050d96c8a020d86b820101008365b20201365b2026bb5db2cb0100820100135dae08), (64,0x402020030180804480100d96020104004d76b80804196c00a44d80436404020100820026bb5dae1008365b22208361ae106cb65aed965841aed70402006030100890026b80d9602), (54,0x20106cb6420d86b841b2d96bb6596106bb5c10082436004022400996cb0100820026bb5c040201489b01208041b2d908361ae106cb65aed965841aed7)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_5 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,5) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,5)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 5 codes3_5_5 (by decide +kernel))

private def codes3_5_6 : List (Nat × Nat) := [(64,0x4020040203920040201369b0020100890d8013600e076c35c04020100804020f81c0e486bb5dae020e87c38070406c0e070f0783402028142a02010080413098080413098582613), (64,0x6c008361b0282010080401d9e020101db20201009b2d90100804d96c809b00703b61aed76b80804020100804050a8582cd96c80804d96c809aed76cb6c04020b05804d76b87c1008), (64,0xf87da2d00a82010160b059b208040582c160d86c4a07040219e080434dba080401d9e250381db207140a1b2d96c8a050d96cb65b8150b059b2d91188db2d9118202c1b0d8080448), (64,0x1369b0020149090d76c01c0ed76b80804029209404d70f81c0ed76b81c04029180804086c81c0e1a0282004026c80804020101dae020100804d701055b2020100804160135daed7), (64,0xd82010cf0381c50286cb6450220b365b22104058361b0100890020135c361b0d8200e0701009b2020136c0ed70100804db01059b2d96bb65b6166bb5c3e08040200402038080402), (64,0x6c00890d80381dae02013684a02011203e0703b5dae070100a72020107c10d90381c0a070402004026c80804076b80804026c80804156c80804020105804d76bb5c2c08040582c1b), (64,0x433c0e0714365b2166cb6410080b058361b0100890020d86c36080433c0e0701009b20203b5c04026c80804166cb65aed96d859aed70f81c10089d37410080380804070100804da), (64,0x6d80a44166cb65aed96d859aed7a2d14100804008044801008040201361b0486b8080539a200805249200a44486bb5e89442435daed70100a44020f87dac150b02010160b06c3608), (46,0x2c080b12010cf6cd19b2166cb6410080b05890d80100890020135db0d717490100867b3db2020136404026d921ae02013640402)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_6 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,6) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,6)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 6 codes3_5_6 (by decide +kernel))

private def codes3_5_9 : List (Nat × Nat) := [(64,0x282010080800804070d808040201008041b0386c0e1b0106c3608040400e0201008040711008040c010081802028141c0e01008320201008420210884421810d84041910030180c), (64,0x6cb6444106c36010106cb6404026cb65b6d965808200c1582c160b150a40e080404010080802036070381c4e070402036070d81c1007120a04e1e130384d611289048241208c4761), (64,0x6c360100808041b2d901009b2d96db65960201040200c0604010080836450246c8a020d86c02020d96c80804d96c809b6d86cb2c041001031960c0584820100402020106cb645028), (10,0x160b0802010106c891b210)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_9 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,9) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,9)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 9 codes3_5_9 (by decide +kernel))

private def codes3_5_10 : List (Nat × Nat) := [(64,0x4058361b0100890d80106c36080401c0e0201009b2d90136404d80381db02201008041f0a8201016038940e080d81c0e2c168b046050402010020101c04020d81c0e130d8080402), (64,0x100804d901009b2026db600e076c36044d80100804db6d809b6020fb402a160b02010160b058361b0402058d3040200ecf0381c502c1636458d96c8c82a160b365b22311b65b221), (64,0x13600e076c08804026cb6404026c8082c1b160b0441b2449436d96db6c2c160406c10080433c0e07160a1b2320a859b22311b6446230405836020136004026c06c361b040200e07), (64,0x6db65b7476b058362c1605836480db3db2d90fb402adf0b058101b0402010cf0381c58d9190542cd911b6410080b058360201360041b0d86c10086b02010076781c04020136404d9), (12,0xb0b59ed90b360912518c919ed9)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_10 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,10) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,10)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 10 codes3_5_10 (by decide +kernel))

private def codes3_5_12 : List (Nat × Nat) := [(64,0xb041b2d911361b016043645028058982c1604020201008365b22814365b2d90b36446d80582c16080402010160406c0e25038204a07038943c150a8943c251288c46230d8080407), (19,0x5820d96c859b0d80905820d96c859b00b0b021b228)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_12 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,12) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,12)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 12 codes3_5_12 (by decide +kernel))

private def codes3_5_17 : List (Nat × Nat) := [(42,0x16100904024031202c1612080404e120804006036f349a41d0582c16260e0c0240e090405c2f1700c0627018980603)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_17 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,17) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,17)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 17 codes3_5_17 (by decide +kernel))

private def codes3_5_18 : List (Nat × Nat) := [(49,0xd60b0b02a16160585a2c16058582d0f87dacd6680542adf0b05864d50b0582c2d16b50582c69b50582c678b45a2c160b4581f0a8c4602e)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_18 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,18) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,18)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 18 codes3_5_18 (by decide +kernel))

private def codes3_5_20 : List (Nat × Nat) := [(15,0x482c160582c24260b058160b0a8545c2e)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_20 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,20) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,20)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 20 codes3_5_20 (by decide +kernel))

private def codes3_5_24 : List (Nat × Nat) := [(14,0x4c121302c160b0587c2a16190542c16)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_24 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,24) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,24)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 24 codes3_5_24 (by decide +kernel))

private def codes3_5_33 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_33 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,33) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,33)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 33 codes3_5_33 (by decide +kernel))

private def codes3_5_34 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_34 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,34) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,34)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 34 codes3_5_34 (by decide +kernel))

private def codes3_5_36 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_36 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,36) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,36)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 36 codes3_5_36 (by decide +kernel))

private def codes3_5_40 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_40 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,40) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,40)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 40 codes3_5_40 (by decide +kernel))

private def codes3_5_48 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_5_48 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,48) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,48)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 5 48 codes3_5_48 (by decide +kernel))

private theorem verified3_5 : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3,5) := by
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3,5)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.cover_three 5
  intro t ht
  change t ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,3)).mp third3_5_3

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,5)).mp third3_5_5

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,6)).mp third3_5_6

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,9)).mp third3_5_9

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,10)).mp third3_5_10

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,12)).mp third3_5_12

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,17)).mp third3_5_17

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,18)).mp third3_5_18

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,20)).mp third3_5_20

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,24)).mp third3_5_24

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,33)).mp third3_5_33

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,34)).mp third3_5_34

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,36)).mp third3_5_36

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,40)).mp third3_5_40

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (5,48)).mp third3_5_48

private theorem checked : E19Case5Combined0.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified3_5

end E19Case5Combined1

namespace E19Case5Combined2

/-! Check a smaller group of saturated six-outside profiles. -/

private def codes3_6_3 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_3 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,3) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,3)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 3 codes3_6_3 (by decide +kernel))

private def codes3_6_5 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_5 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,5) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,5)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 5 codes3_6_5 (by decide +kernel))

private def codes3_6_6 : List (Nat × Nat) := [(64,0x1a8d5c6351a0dc10080d81c3608040d40e35028140ad00a8582c02010d06802010086a34010080435718086ae31a8d02635710080402010080413098582c1370b8010130387c0e1f), (64,0x10d0040201009c6130100804027000826130b04dc1087007c3ed00f8541008040582c08040202c16040e0100803b3c10387239070150b05870391a0d06835718d468351ab8c6ae3), (64,0x70421c016040202c080386dc8161a0d5c6351a8dc6a351a82010020106c0e137086c0a161a0080435010086a351a8080402708082ce17080870380406c0e071cc240402098142a02), (64,0x1a8d46a0804058101b0381c0e1b028542a161a0080435010d46a02010d004020b385c2070381c3e080401c7239028200e05028542a02010d004027184c04020105804020984c2c13), (62,0x2c08040b9a6161a38c6a35040202c080100a90e38438dc2e17080804d30b0d00402010d46a02010d0040270809c21670b8404027087c2a150a85810080b021c8150a85868e3)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_6 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,6) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,6)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 6 codes3_6_6 (by decide +kernel))

private def codes3_6_9 : List (Nat × Nat) := [(64,0x1a0d004021ab8c6a3465808660c0582c10080801c70070406c0e07130d04837028201008010080e020106c0e071b06c0402010140a331a0080402010d46a02010d0040206008660c), (64,0x38d5bc351a0d46ade1ab486a0e130381c341a0d5c635718d410100d86c04026938c041b0d8141008040400402038d00402010d46802010086ad2010d40e071a0d40402010080a33), (64,0x100818cb01008040c658080a331a0d004021ab8c0435710d196021980818cb0602c160b058cc100808040201b0402020100806c36380382010120402020100402020101c01c0e34), (64,0x1c01c0e3403c244837120d46e0e1303868351238c6ee20404036020138c04028506c361b0282010080800804071a0080402010d00402010086ad2010086b0a1a81c0e341b0d61402), (64,0x690086a07038d06a02010d06802010080410080080a05198cc6834010086ae31a8d19602010cc660c0604036121a8d436d21b06c6a350602010100804036080d8e00e08040201010), (64,0x402020100806c101b1c01c1008040202007038d00e24120d41c26070d048e30402020100d80804e30106c361b0281c1008040202010040202010010080e34010080434010080435), (31,0x41c6d21b32d974a1a8d4690ba4848201b090d4201b6906c24351a02c160b0582c1633)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_9 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,9) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,9)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 9 codes3_6_9 (by decide +kernel))

private def codes3_6_10 : List (Nat × Nat) := [(64,0x10d40e131ac2c6a1f0fb403e15040202c160402010080b0581008040200ecf040e06432190b02c161c0e468341a0d4582c1a0b06ae31ab8c6a35160b068350402036070d8206a07), (64,0x38d00e16160b06a021b02010160b0200e080d81c1008678200e07160d47032190b02c381c8d06834848b06e3571b8c6a37710d458341bb88100801008041b0384c361b040080402), (64,0xb0b058160387c3e1568055be1f0ab7c2c08040582c080402010080433c10381c8b064150b0c858161c8d068341638dc635160d0100804058101b0386c0e1b040201007678206a07), (11,0x585acf1a85804311b0080415)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_10 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,10) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,10)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 10 codes3_6_10 (by decide +kernel))

private def codes3_6_12 : List (Nat × Nat) := [(64,0xb0402c341a858360b0b05810080a8d1c616080d468351a8083616040d00f0c1a38c6e0b198582c08040202010041082c341a0d5c635718d468e2058541008040e02a381c8d07237), (11,0x5820350b0d06a160138e1433)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_12 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,12) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,12)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 12 codes3_6_12 (by decide +kernel))

private def codes3_6_17 : List (Nat × Nat) := [(64,0x180c482601890160b0582c1633198382410080405e0e2504020100180c4e031380c24270904020e70904020037300c06036900c06de69349a40e130381c0301b95cae5090bc0603), (28,0x9040240b0582c1612080400612090982003093481c12080405c27018482403)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_17 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,17) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,17)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 17 codes3_6_17 (by decide +kernel))

private def codes3_6_18 : List (Nat × Nat) := [(50,0x2a160f87c2a150a8582c2c0b0b064150b0585c2c1687c3e1f0a855a0150ab7c3e150ab7c2c320a8582c166a8c858160b05858d4160b19e2c)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_18 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,18) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,18)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 18 codes3_6_18 (by decide +kernel))

private def codes3_6_20 : List (Nat × Nat) := [(13,0x330b058160b198cc66160b0581615)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_20 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,20) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,20)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 20 codes3_6_20 (by decide +kernel))

private def codes3_6_24 : List (Nat × Nat) := [(14,0x160b198cc2c160582c6633198581616)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_24 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,24) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,24)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 24 codes3_6_24 (by decide +kernel))

private def codes3_6_33 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_33 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,33) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,33)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 33 codes3_6_33 (by decide +kernel))

private def codes3_6_34 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_34 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,34) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,34)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 34 codes3_6_34 (by decide +kernel))

private def codes3_6_36 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_36 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,36) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,36)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 36 codes3_6_36 (by decide +kernel))

private def codes3_6_40 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_40 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,40) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,40)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 40 codes3_6_40 (by decide +kernel))

private def codes3_6_48 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem third3_6_48 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,48) :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,48)).mpr
    (E19H3Case5Ordered.Case036API.verifyThreeThird 6 48 codes3_6_48 (by decide +kernel))

private theorem verified3_6 : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3,6) := by
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3,6)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.cover_three 6
  intro t ht
  change t ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,3)).mp third3_6_3

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,5)).mp third3_6_5

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,6)).mp third3_6_6

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,9)).mp third3_6_9

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,10)).mp third3_6_10

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,12)).mp third3_6_12

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,17)).mp third3_6_17

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,18)).mp third3_6_18

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,20)).mp third3_6_20

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,24)).mp third3_6_24

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,33)).mp third3_6_33

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,34)).mp third3_6_34

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,36)).mp third3_6_36

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,40)).mp third3_6_40

  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.three_third_spec (6,48)).mp third3_6_48

private theorem checked : E19Case5Combined0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified3_6

end E19Case5Combined2

namespace E19Case5Combined3

/-! Check a smaller group of saturated six-outside profiles. -/

private def chunk3_12 : List (Nat × Nat) := [(64, 0x72841b2330f9246616249242c160a858580b0592492100704820101712894030180c48031380c06490189006030587c6616040201008210e092160b0d06835118d46a231a0d44648), (56, 0x198542c2c248409233080402cd90b0b05a102480c48106c8d5b223198cda0150ab7dbe160b059a6d4160b19e2c058cc20101392420100800c06de69349a449)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 12)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 12) chunk3_12 (by decide +kernel))

private theorem checked : E19Case5Combined0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified3_12

end E19Case5Combined3

namespace E19Case5Combined4

/-! Check a smaller group of saturated six-outside profiles. -/

private def chunk17_0 : List (Nat × Nat) := [(28, 0x198cc6683198cd06c45f2f906be41b117c33620cd883341b1588be41a0d0683)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified17_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (17, 0)).mpr
    (E19H3Case5Ordered.Case036API.verify (17, 0) chunk17_0 (by decide +kernel))

private def chunk18_0 : List (Nat × Nat) := [(8, 0x198cc66c6198cc66c6)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (18, 0)).mpr
    (E19H3Case5Ordered.Case036API.verify (18, 0) chunk18_0 (by decide +kernel))

private def chunk3_20 : List (Nat × Nat) := [(6, 0x6633199449250)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 20)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 20) chunk3_20 (by decide +kernel))

private def chunk3_24 : List (Nat × Nat) := [(1, 0x3d)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 24)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 24) chunk3_24 (by decide +kernel))

private def chunk20_0 : List (Nat × Nat) := [(1, 0x33)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (20, 0)).mpr
    (E19H3Case5Ordered.Case036API.verify (20, 0) chunk20_0 (by decide +kernel))

private def chunk3_48 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified3_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (3, 48)).mpr
    (E19H3Case5Ordered.Case036API.verify (3, 48) chunk3_48 (by decide +kernel))

private def chunk33_0 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (33, 0)).mpr
    (E19H3Case5Ordered.Case036API.verify (33, 0) chunk33_0 (by decide +kernel))

private def chunk36_0 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (36, 0)).mpr
    (E19H3Case5Ordered.Case036API.verify (36, 0) chunk36_0 (by decide +kernel))

private def chunk48_0 : List (Nat × Nat) := []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def verified48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.certificate_spec (48, 0)).mpr
    (E19H3Case5Ordered.Case036API.verify (48, 0) chunk48_0 (by decide +kernel))

private theorem checked : E19Case5Combined0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified17_0
  · exact verified18_0
  · exact verified3_20
  · exact verified3_24
  · exact verified20_0
  · exact verified3_48
  · exact verified33_0
  · exact verified36_0
  · exact verified48_0

end E19Case5Combined4

private theorem E19Case5Combined0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H4 := E19Case5Combined0.main E19Case5Combined1.checked E19Case5Combined2.checked E19Case5Combined3.checked E19Case5Combined4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H4 := E19Case5Combined0.checked
