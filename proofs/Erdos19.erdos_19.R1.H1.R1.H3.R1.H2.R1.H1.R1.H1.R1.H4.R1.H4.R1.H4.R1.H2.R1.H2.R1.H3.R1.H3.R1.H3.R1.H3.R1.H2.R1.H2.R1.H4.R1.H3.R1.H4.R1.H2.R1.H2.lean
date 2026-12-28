import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-! Check the packed saturated Case 5 schedules. -/


private def commands5_1 : List (Nat × Nat) := [(64,0xd24230d201f201f1f1f0d2210211f201f101e0d0d0d0c0c0b0c0b0c1c0b0b1d1c1b1b1a15161216191913181713131613131513131313131314131313131313), (35,0x170c2a151523260f1b291515271927192719282515212327191927192726210f182525)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid5_1 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands5_1) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands5_1)).mpr (by decide +kernel)

private def commands5_2 : List (Nat × Nat) := [(64,0x85898888888985857e7e7e8882877d857d86857e857f7e857d807d80807e7e7e82828384c683837e7e7e82827e7e7e82827d7e827d7e82817d807e7f7e7d7d7d), (64,0x7e7e85857e7e7e888d7f7d7e6e7d7e6e7f807e827e82818c8c8586868080808b8b8685868685858a8a888a8385858086868585868a8a8585857d7e8286868685), (64,0x86866e6e6e8080808b8b8686808e80868686866e6e6e83848585858a8a888a838a8a85858a8a888a8d8f7e82868e7e82877d8686866e7e7e8585858988888889), (64,0x83858a8a88749391827272858680807070807072727285858a737373768572727272868a73858579917086868585918888889285918888826f86916f908c8c8c), (64,0x70797870707870727272727272728e7676737373767372727272957373767c6e7b868686866e8a8a85858594946e6e8080807474808686866e6e85858a8a888a), (28,0x726e8c8c6e6e6e6e6e7b8c6e8c6e6e93967474748e727272728c7070)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid5_2 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_2) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_2)).mpr (by decide +kernel)

private def commands5_3 : List (Nat × Nat) := [(25,0x6e6e7273226e8686868a8a85861f72720c1f0c860b0c0b1313)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid5_3 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_3) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_3)).mpr (by decide +kernel)

private def commands5_4 : List (Nat × Nat) := [(64,0x1f0b6f6f0b0b6f860b0b0b0b911c91910b6f6f0b868519ac851318131313851313131313ab138513181313131318138519851313ab85aa13131313131313a913), (64,0x85858a8a8a8a250d1f1f1f911f1f1faa0c0c352727728585738a7272868585738a73858a738a790b0b0c910b1f0c1f8686850b0b910b0b910caa1f910c0c91aa), (19,0x100c7276727673868585858a8a8a1010262786)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid5_4 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands5_4) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands5_4)).mpr (by decide +kernel)

private def commands5_5 : List (Nat × Nat) := [(64,0x858a8a8a85858ab38a1386851f8513137e138613881313137e1313137e1380271f1f13137e1313137e13271f871f7e7e27131f1313137e1313137e131f81d01f), (30,0x25100c0c730c858a251f1085b31f1f870c1f870b876f6e468686851f8586)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid5_5 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_5) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_5)).mpr (by decide +kernel)

private def commands5_6 : List (Nat × Nat) := [(64,0xc0b6f6f0b0b8586868685860b91850b0b6f850b2a861919861318b68686131313851313ab131385181313131813138619868513ab85aab68613131313851313), (64,0x868685858a8a251425251f911f1f1010727272940c0c0c35357272720c85857372727286738579350c790c0b910c0c86860c86860c0c850b0b910b0b0c1f910c), (19,0x751510720c72721586758686868a1515101026)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid5_6 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands5_6) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands5_6)).mpr (by decide +kernel)

private def commands5_7 : List (Nat × Nat) := [(64,0x808686866e6e8a85854686868e8613137e1386866e6e1313851313136e6e8080802a13137e1313137e138e85858585852780802713137e1313137e131f14d71f), (30,0x6e6e2510720c6e866e25106e85251010720c0c0c0c858c156e6e6e468686)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid5_7 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_7) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_7)).mpr (by decide +kernel)

private def commands5_8 : List (Nat × Nat) := [(36,0x251f1f1f0d0d0c0c0b0c0b0caa0b0b1daabd8c1613138eaa1513131313136e1313be13be)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid5_8 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands5_8) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands5_8)).mpr (by decide +kernel)

private def commands5_9 : List (Nat × Nat) := [(64,0x8e1f6e8888461f13138e1f88aa16166e8888beabab6ebebeb02a1f1f8213aa13c18127278213aa13be131f1f81b01f82aac18182aabe1f14d81f81d81fd881d8), (1,0x46)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid5_9 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands5_9) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands5_9)).mpr (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem certified5 : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 5).mpr (by
    apply E19H3Case5Ordered.Case045API.certificate_from_bases
    intro p hp
    rw [E19H3Case5Ordered.Case045API.saturated_bases_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands5_1)).mp valid5_1⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_2)).mp valid5_2⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_3)).mp valid5_3⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands5_4)).mp valid5_4⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_5)).mp valid5_5⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands5_6)).mp valid5_6⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands5_7)).mp valid5_7⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands5_8)).mp valid5_8⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 5 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands5_9)).mp valid5_9⟩
  )


private def commands6_1 : List (Nat × Nat) := [(64,0x250d2c0d3837350c2c362e3536342c351d3433320c0b312c0b300b300c0c2f0b1b0c1d0b300b0c2f0b0b0b0a0b2c2f0b0b2c2f1b152e2d152b2b2c2b2b2b2b2b), (31,0x150c0c3b15151526351d3a343837371515362e36362e2c39251036262c0f25)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid6_1 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands6_1) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands6_1)).mpr (by decide +kernel)

private def commands6_2 : List (Nat × Nat) := [(64,0x7079787070707272727673737376737c7c6e9975727079787070707272727699737373767373799e709b9d999c9c99999c9c6f9a9b6e99999a6e999999986e97), (8,0x727c9a6e6e6e7272)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid6_2 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_2) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_2)).mpr (by decide +kernel)

private def commands6_3 : List (Nat × Nat) := [(22,0x6e0c7273222536720c720c729973731b30370b0b0b2b)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid6_3 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_3) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_3)).mpr (by decide +kernel)

private def commands6_4 : List (Nat × Nat) := [(38,0x752cad0c352c2c73ad790b0c300c302f2f0b2f2c300b302c2f0b6f6f0b0b6f6f2c2b2c2b2b2b)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid6_4 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands6_4) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands6_4)).mpr (by decide +kernel)

private def commands6_5 : List (Nat × Nat) := [(50,0x25100c0c0c760c73737375362510102cb5360c0c760c737373b5992f0b0c2f2f0b0b2f0b6f0b3636992cb536992cb599b497)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid6_5 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_5) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_5)).mpr (by decide +kernel)

private def commands6_6 : List (Nat × Nat) := [(38,0x15152e720c35722c7379350c0c30300c0c0c0cb74f2c300b2c0b6f6f0b0b2c2c152b2b2c2b2b)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid6_6 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands6_6) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands6_6)).mpr (by decide +kernel)

private def commands6_7 : List (Nat × Nat) := [(50,0x6e6e6e724c0c0c0c720a6e6e6e6e6e6e101072370c0c0c720a73730c0c0c0c0c0a0a2c0b2c0b6e6e6e6e2c2c6e6e2c2c6e6e)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid6_7 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_7) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_7)).mpr (by decide +kernel)

private def commands6_8 : List (Nat × Nat) := [(38,0x106e2c10252c0d10100d0c0c0c2f0c0c0b0c0c0c2f2f0b0b0b0b0b0b2c0b2f0bbdbd6e2bbf97)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid6_8 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands6_8) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands6_8)).mpr (by decide +kernel)

private def commands6_9 : List (Nat × Nat) := []

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid6_9 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands6_9) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands6_9)).mpr (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem certified6 : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 6).mpr (by
    apply E19H3Case5Ordered.Case045API.certificate_from_bases
    intro p hp
    rw [E19H3Case5Ordered.Case045API.saturated_bases_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands6_1)).mp valid6_1⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_2)).mp valid6_2⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_3)).mp valid6_3⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands6_4)).mp valid6_4⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_5)).mp valid6_5⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands6_6)).mp valid6_6⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands6_7)).mp valid6_7⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands6_8)).mp valid6_8⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 6 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands6_9)).mp valid6_9⟩
  )


private def commands9_1 : List (Nat × Nat) := [(64,0x494648462a2546104726460f230f42424341402741272743402744451f441f40431f1f424225411027252640270f231f0f1f101018253fc2231f3e3d1f233c10), (6,0x224b220c2a4a)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid9_1 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands9_1) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands9_1)).mpr (by decide +kernel)

private def commands9_2 : List (Nat × Nat) := [(64,0x7b7b8c7493a2a27472727079a27070707272727273737672727c757ba37c755f5f5f75a37493a25ba25f5f5f5b93a17472707970725b73735b7279a1a069699f), (4,0x728c7575)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid9_2 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_2) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_2)).mpr (by decide +kernel)

private def commands9_3 : List (Nat × Nat) := [(37,0x75758c8c102549107272720c0c730c0c2210254310255f5f5f8a221f72720c1f0c431f0c9f)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid9_3 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_3) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_3)).mpr (by decide +kernel)

private def commands9_4 : List (Nat × Nat) := [(64,0x755f5f5f758a1f1025745b1f5b10235f5f5f105f5f5f5f25231f1f1fa1a11f0c271f76731f5b725f735f5f431d1f1fa1a10c1f431d1f0aa1a10ca19fcdae9f5f), (30,0x75104625230c350c1d720c7673767273737543435b1f2775278a5b5f5f5f)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid9_4 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands9_4) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands9_4)).mpr (by decide +kernel)

private def commands9_5 : List (Nat × Nat) := [(17,0x25100c0c730c758a1f105f5f1f691f6969)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid9_5 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_5) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_5)).mpr (by decide +kernel)

private def commands9_6 : List (Nat × Nat) := [(64,0x7575755f5f754322a3222210252674255b5b10105f5f10254174251fa1741f72720c350c0c720c731f727243350c0c1fa10c0c43350a0c1fa10a1f9fd33d9f0a), (30,0x722a75754b2210462572720c350c720c727ca3757575434343a3a34327a3)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid9_6 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands9_6) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands9_6)).mpr (by decide +kernel)

private def commands9_7 : List (Nat × Nat) := [(17,0x75222510720c7543222510a22510720c0c)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid9_7 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_7) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_7)).mpr (by decide +kernel)

private def commands9_8 : List (Nat × Nat) := [(32,0x431f272725101fa2105f251f1f1f101f10693dae0c0c1f0c1f0c693dae1daed8)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid9_8 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands9_8) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands9_8)).mpr (by decide +kernel)

private def commands9_9 : List (Nat × Nat) := []

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid9_9 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands9_9) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands9_9)).mpr (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem certified9 : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 9).mpr (by
    apply E19H3Case5Ordered.Case045API.certificate_from_bases
    intro p hp
    rw [E19H3Case5Ordered.Case045API.saturated_bases_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands9_1)).mp valid9_1⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_2)).mp valid9_2⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_3)).mp valid9_3⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands9_4)).mp valid9_4⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_5)).mp valid9_5⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands9_6)).mp valid9_6⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands9_7)).mp valid9_7⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands9_8)).mp valid9_8⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 9 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands9_9)).mp valid9_9⟩
  )


private def commands10_1 : List (Nat × Nat) := [(49,0x224b220c3b4a48494648464610463b32350a563a35341d34553737544f4e365436535136373652515039394f4e4d254c10)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid10_1 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands10_1) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands10_1)).mpr (by decide +kernel)

private def commands10_2 : List (Nat × Nat) := [(20,0x727c757272707978707072727373767c7c755f75)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid10_2 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_2) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_2)).mpr (by decide +kernel)

private def commands10_3 : List (Nat × Nat) := [(18,0x7575224c720c0c72720c0c7273737322255f)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid10_3 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_3) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_3)).mpr (by decide +kernel)

private def commands10_4 : List (Nat × Nat) := [(16,0x750c351d7673753636755b5b5f755f5f)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid10_4 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands10_4) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands10_4)).mpr (by decide +kernel)

private def commands10_5 : List (Nat × Nat) := [(10,0x250c0c7673737536105f)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid10_5 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_5) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_5)).mpr (by decide +kernel)

private def commands10_6 : List (Nat × Nat) := [(16,0x723b720c35727c5375365375755f5f75)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid10_6 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands10_6) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands10_6)).mpr (by decide +kernel)

private def commands10_7 : List (Nat × Nat) := [(10,0x7522720c0c7275752210)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid10_7 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_7) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_7)).mpr (by decide +kernel)

private def commands10_8 : List (Nat × Nat) := [(7,0x363699362523c0)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid10_8 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands10_8) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands10_8)).mpr (by decide +kernel)

private def commands10_9 : List (Nat × Nat) := []

set_option maxRecDepth 13000 in
set_option maxHeartbeats 12000000 in
private theorem valid10_9 : Classical.choose (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands10_9) :=
  (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands10_9)).mpr (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem certified10 : Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 10).mpr (by
    apply E19H3Case5Ordered.Case045API.certificate_from_bases
    intro p hp
    rw [E19H3Case5Ordered.Case045API.saturated_bases_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 1, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands10_1)).mp valid10_1⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 2, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_2)).mp valid10_2⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 4, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_3)).mp valid10_3⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 32, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands10_4)).mp valid10_4⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 32, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_5)).mp valid10_5⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 2, 2), (7, 4, 2), (7, 8, 2)] commands10_6)).mp valid10_6⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 4, 2), (7, 8, 2), (7, 8, 2)] commands10_7)).mp valid10_7⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 32, 2), (7, 4, 2), (7, 8, 2)] commands10_8)).mp valid10_8⟩
    · exact ⟨_, (Classical.choose_spec (E19H3Case5Ordered.Case045API.base_check_spec 10 [(7, 16, 1), (7, 32, 2), (7, 8, 2), (7, 8, 2)] commands10_9)).mp valid10_9⟩
  )


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 5).mp certified5
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 6).mp certified6
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 9).mp certified9
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.certificate_spec 10).mp certified10
