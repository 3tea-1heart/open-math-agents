import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-! Check the saturated first-mask-3 schedules by near-point profile. -/

private def commands3_1 : List (Nat × Nat) := [(64,0x2010f0201010d060d010e0d0d0d0c0b0c080b0b0a0a080908020103030702000000060602050000000000020100000401000000000003000002010000000000), (15,0x40201040112020101111106011110)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid3_1 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands3_1) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands3_1)).mpr (by decide +kernel)

private def commands3_2 : List (Nat × Nat) := [(64,0x61615e5e6159595a59c359595961615e5e61636159595961616159625b605f5a615a5a6161605f5f5c5c5d5b5b5e59595d5b595a59595d5b595c5b5a5a595959), (64,0x5e5e59595f59615f5f59595fc35959595e63595a5b5a5a59595a5b59595d595b6859595a6759595b5b59595a67595a66655a5b64645a59595e595e59595d595b), (64,0x5d5b5b695b5b5b5b5b605e606060c55b5b5e5e5f5f5f6a5b5f5f5f5fc4655a62595e596161615e5e59595a596259655a5a595969695a5a5961615a605e5a5959), (64,0x69605f5f6f606e656562655b6e5e5f5f5f5b5f5a65596266606e5e59595f615f5f5961616e5a6d6d60605e656560655e65655e65656262655e5e6c5b5b5b5d6b), (64,0x7079787070777171727372727272737376606e62656b60606e6e5e6a5b5f5f5f5f7562745f72705e65705e715b7273727272725f5f5f5b655e71715e68717070), (14,0x726e7c6e6e7b7b7a747272727270)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid3_2 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_2) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_2)).mpr (by decide +kernel)

private def commands3_3 : List (Nat × Nat) := [(64,0x5c900595901595a000000025e595900005f5e5f5959005ea65a590000595900000059595959590259000000005e00a607590000c8005959590005630000c7), (64,0x595900000059595e6501036501590000110059590000005e5e085e08a7605e016565ca65650101016903c96902025e5e5f5f5e015e005959655a015900590000), (64,0x16565010101026e5e105f5f5f5e5e10656901720c0c72720c0c0c017369730c0c0c5e5e0c65010b0b110c0c0c0c0b0b6e655e5f5a01590169026e5900005e00), (27,0x6e22156e6e6e4949101072950c72720c0c76730c0c0a73015e606e)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid3_3 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_3) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_3)).mpr (by decide +kernel)

private def commands3_4 : List (Nat × Nat) := [(64,0x5b5b5b5b5f5f010000005a5a010000000000005a5a00005a000000005f5fc35fcc00090008000508055a5a5acb00005a5aa8000000005aa6000005a60500005a), (64,0x60d660c0201727272765f5f5b5f5f5f02010b0b0c0811110c0c1166660b0b0a080802095f5f5f5f5f5f0b6f080b005a5a0000000000005a5a5a0202015b5b02), (15,0x750c351d72767301025b5f5f060111)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid3_4 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands3_4) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands3_4)).mpr (by decide +kernel)

private def commands3_5 : List (Nat × Nat) := [(64,0x63cf59590159595a590059000000a8cf005901595a595a0000a8cf000002595900005e5e0063b25959005e00a6a605000000a60205020563590000b1ce000559), (64,0x590000000808005959590000080800005e085e08a60202030101165b69695e5e6a5f5f5f5e00b25959056959015a5900005f5f59655a59005900000005c90000), (64,0x6a5959590000a6a600595a0000005901595a59065901595a59a8a85e0301166969695e5e6a5e085905000859595908005e080865595900000511000008085959), (64,0x5f5e5f105e0d690c730c0c695e0c0b0c080b6e016565010101015b69026e5e6a5f5f5f5e5e5f5f6a6a6a00595a0000005901595a596902595900005f5e00005f), (14,0x2510100c0c730c01695e6a011010)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid3_5 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_5) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_5)).mpr (by decide +kernel)

private def commands3_6 : List (Nat × Nat) := [(64,0x15b5b025b5b025a0100005a040100000000005a5a025a5ad100005a00005f5fd200000900080508055a5a5ad15a005a5aa85a0000005aa6000005a60500005a), (64,0x101017272720c02020c017272725f5b0c02020c0c010b0b0c11110c0c0b0b0a0a6f020260605f5f5f0b0b6f6f0b5a5a025a00000000005a5a5a6d6d60020201), (15,0x721575720c35721501025b5f010101)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid3_6 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands3_6) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands3_6)).mpr (by decide +kernel)

private def commands3_7 : List (Nat × Nat) := [(64,0x5d60059590159590000000005d600595901595a5a000005d5000002025e5e595900005e5e595900005e5ea60500000502000502035959000005d4000559), (64,0x590000050900005959590000051100005e5e5e08a602020460015e01036501165b025e6a5e015e0059045a0159005900025e5959656503d55a5a010159005900), (64,0x5e00595900006e6e00595a5a01010159590159015959015901a8a804ba5e03011669695e5e5e5e0401590500595905005e5e5e65650364015959000005110059), (64,0x16e6e10010101720c0c0c735e0c0c0c0b0b60156e6e6e6e01656501010102026e6e6e5e6a5f5f5e5e6a01595a5a010101595901590102026e6e6e595900005f), (14,0x6e6e2510720c0c6e016e5e6e0101)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid3_7 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_7) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_7)).mpr (by decide +kernel)

private def commands3_8 : List (Nat × Nat) := [(64,0x1695900590005a8055e5959005f5f5959005ea60565655900000059590000d80000d80005d85959595959a8590259000000005e00a605a60563050000d80059), (64,0x596900000000026e590000005959595900006e6e0000a6a60005a6595959595959a801005959595905000800055e5e085e08a60000bc59a6bb01005900056959), (49,0x101106e105f015e010d01100101690d0d0c0c0b0c0b0c0c080c0b0b1d08bd0b6e6501025e5f6565010100005959590159)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid3_8 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands3_8) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands3_8)).mpr (by decide +kernel)

private def commands3_9 : List (Nat × Nat) := [(35,0x100010e000001a8a8035905085959050805000005000008000500080202020805a605)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid3_9 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands3_9) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands3_9)).mpr (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem certified3 : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 3).mpr (by
    apply E19H3Case5Ordered.Case045API.certificate_from_bases
    intro p hp
    rw [E19H3Case5Ordered.Case045API.saturated_bases_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands3_1)).mp valid3_1⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_2)).mp valid3_2⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_3)).mp valid3_3⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands3_4)).mp valid3_4⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_5)).mp valid3_5⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands3_6)).mp valid3_6⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands3_7)).mp valid3_7⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands3_8)).mp valid3_8⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 3 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands3_9)).mp valid3_9⟩
  )

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 3).mp certified3
