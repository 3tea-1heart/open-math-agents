import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupc9540433b2d7N0

private def H1 : Prop := ∀ m ∈ [704, 1216, 1344, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [584, 770, 1288, 1296, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [832, 1096, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [776, 1104, 648, 1282, 2368, 2816, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([584, 648, 704, 770, 776, 832, 1096, 1104, 1160, 1184, 1216, 1282, 1288, 1296, 1312, 1344, 2368, 2816, 3328] : List Nat).all (fun m => (([704, 1216, 1344, 1312] : List Nat).contains m || (([584, 770, 1288, 1296, 1160] : List Nat).contains m || (([832, 1096, 1184] : List Nat).contains m || ([776, 1104, 648, 1282, 2368, 2816, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([560] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 148, 560] [584, 648, 704, 770, 776, 832, 1096, 1104, 1160, 1184, 1216, 1282, 1288, 1296, 1312, 1344, 2368, 2816, 3328] [112, 112, 0, 257, 0, 0, 0, 929, 0, 0, 8, 8, 8, 120, 120, 0, 0, 265, 0, 0, 0, 0, 937, 0, 0, 0, 0, 384, 384, 384, 480, 1667, 388, 1569, 484, 0, 400, 496, 1697, 0, 408, 408, 504, 504, 1705, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupc9540433b2d7N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupc9540433b2d7N1

private def H1 : Prop := ∀ m ∈ [704], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([704, 1216, 1344, 1312] : List Nat).all (fun m => (([704] : List Nat).contains m || (([1216] : List Nat).contains m || (([1344] : List Nat).contains m || ([1312] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupc9540433b2d7N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([704, 1216, 1344, 1312] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupc9540433b2d7N1

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupc9540433b2d7N2

private def H1 : Prop := ∀ m ∈ [3328, 2816, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 704] ++ [m])

private def H2 : Prop := ∀ m ∈ [1288, 1296, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 704] ++ [m])

private def H3 : Prop := ∀ m ∈ [1344, 1312, 770, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 704] ++ [m])

private def H4 : Prop := ∀ m ∈ [1282, 1096, 776, 2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 704] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([770, 776, 1096, 1104, 1160, 1184, 1282, 1288, 1296, 1312, 1344, 2368, 2816, 3328] : List Nat).all (fun m => (([3328, 2816, 1104] : List Nat).contains m || (([1288, 1296, 1160] : List Nat).contains m || (([1344, 1312, 770, 1184] : List Nat).contains m || ([1282, 1096, 776, 2368] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupc9540433b2d7N1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([704] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 148, 560, 704] [770, 776, 1096, 1104, 1160, 1184, 1282, 1288, 1296, 1312, 1344, 2368, 2816, 3328] [0, 929, 0, 8, 8, 8, 120, 120, 0, 0, 265, 0, 0, 0, 937, 0, 0, 0, 0, 384, 384, 384, 480, 388, 1569, 484, 0, 400, 0, 408, 408, 504, 504, 1705, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupc9540433b2d7N2

namespace E19StarGroupc9540433b2d7N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(88155329804290,[(20,0xd0046202f0407810cc0465202684134100a044d011e80533004902248086280d10468505c208609150447)]),(72380018732423,[(20,0xd0066200b080b8404c0865102688094101a024cc012280b108a8825440aa1405088484114121a04890124)]),(56342120827786,[(21,0x1a003c0415201690054407a082cc012410720409015c5012220910848821440921403082b82444092a024d0122)]),(12853405852560,[(12,0xc404e100b0419480aa1065022e8097208190224808e220b024a)]),(56228430119443,[(20,0xc40561003040f8105a402510028419410ca046501326017120b8845c412e1415088882424108e024500c8)]),(108739383275670,[(9,0x1a00ac201d009a408d202a8a0344806111100c0)]),(84979789987993,[(17,0x18202c083e020a840b404aa0104820e4097202088824420e209708208283c11220495012a)]),(39726572295578,[(14,0x340038800c104d0832600320818904c440a204b0a0c8442414260895024a)]),(89808069482908,[(6,0x34001808090214482608570244)]),(17883451182493,[(4,0xa0464480e10450505)]),(76986409755294,[(2,0x281171024)]),(6862586810783,[(5,0x120808882c4096085100c0)]),(28263480268192,[(2,0x2105100c5)]),(91641886868643,[(3,0x520160a0700c5)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83207527087490,[(23,0x6202308158203c0866042301194809a2055082682134089a024500a6410520449010c501a210510468505c208609150120)]),(92470976240644,[(20,0xc201e081b02135003a406510028411402c9025c80862411104784454220e1043048a8222c0916024300c3)]),(45991789997447,[(18,0x380098802c10460433010d4409a080d0126410d120888454412a20550a0284424208a090d0244)]),(47546027805578,[(13,0x1820ac0415200a410720409015c5012220910248500c20ae0911024a)]),(12876546908940,[(16,0xc4026100304095006a402d042a409120238885c420a20850a0584434140208410247)]),(13518847717645,[(14,0x38017880bc201e0222840d20458a04c4822221510298500c140e025900c8)]),(3896252866704,[(7,0x50206809714058906444161103024a)]),(101923232529553,[(12,0xe003e040a840f410ba021c82162413110c88464111a084900c3)]),(109004988252691,[(5,0x15004a04648222084700c8)]),(23350832956309,[(9,0x18083a041d00824107110c84134140a088d0422)]),(20778448335382,[(4,0xe003c80aa11110241)]),(82567660974233,[(4,0xc0415401214150448)]),(92503130428826,[(5,0x18800a024440960a13044a)]),(31012301279904,[(2,0x2810b1028)]),(38485736793126,[(2,0x288091107)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(48160552009090,[(20,0xe004e80334011840cc101e043301195006a404d022680914029980248112280d10468505c208609050120)]),(48593590328324,[(21,0x19007c2036100f02135003a406508228059300b90454810e404712088823c280e1115082182454091604870121)]),(58144415886727,[(19,0x700131005840cc104540268411404998024502a2415110a88454412a2055088484114092204890124)]),(89325322308490,[(19,0x7001740078106c04152016840530049041c810240571404888244212208510248500c12220857024a)]),(81582326135953,[(16,0xd0056402f08158102a103d010e8049300c9042c443221190a0982234109a024500c3)]),(73820616163859,[(13,0x19005c4056081ea0094804a0464502e2417110b844441212084700c8)]),(3164792926742,[(9,0x1c007d0056081a810f4047901544826111100c0)]),(40786219143321,[(10,0x380058202c041d020e2409088c841641122049500c3)]),(48522665430426,[(8,0xc4005009e411320419013c4096089500ca)]),(77231297434015,[(4,0xa802d202a40430442)]),(30082355401376,[(4,0xc10550216410b1028)]),(13545279478695,[(2,0x30115420b)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N2.H1 := by
  intro m hm
  change m ∈ ([3328, 2816, 1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified2816
  · exact verified1104

end E19StarGroupc9540433b2d7N3

namespace E19StarGroupc9540433b2d7N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65615341047170,[(22,0x38013a00cd004610330407810cc0465202688154203a024500a6600920449010c501a220110468505c208609150120)]),(74879317087236,[(22,0x3200d8806c201e042690194400a021d00b28047300790454812e208f102185014222a1043048a8222c0916024300c3)]),(44223278810629,[(20,0xd0016400710058082a4035082a821140289041c81162803120c8885c220e104d0504824240902025500c3)]),(33164953445767,[(9,0x1c004c104504066009208b88254280a11090248)]),(22304205124621,[(15,0x7002f40058801c201e082e840d4108901144822208b10298500c140e048f00c5)]),(29840150462995,[(3,0x60416808d120b)]),(99805926797846,[(5,0x1c007a203c80aa24130888)]),(102358870274201,[(7,0x7001704058082a102c481a22090448)]),(144177282458,[(10,0x340039009c04250422809130019013c40960a13044a)]),(112415669522847,[(15,0x7002f100f820cc084e020290154204a084d012a240911058443c10a2048500c0)]),(22216164740512,[(3,0x4c00640870422)]),(56457515599011,[(3,0x6400614150425)]),(83645210856872,[(3,0x6801241090421)]),(92501165900714,[(2,0x2208d0424)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4642366334209,[(18,0x320098807c101d2032880d4042a013482024099140a890244092140b082582854122a08990242)]),(65615299104130,[(21,0x1c009d0066802308198203c086602329013440aa104d01228053300490224501a208d0a0b8410c122a024100c7)]),(4510044445700,[(23,0x6801b200d8806c201e081b0213480ca2065082281074043a011cc02e4115204b89044411e111508218222c0916024300c3)]),(28408143031687,[(17,0x1c004d0066200b04114809a204d0822810d404988454409e1405088484114092204890124)]),(101469042324493,[(17,0x1a002c400e100f04174806a10350222600520228a04c4822211310498814c28060a070247)]),(28805768002705,[(14,0x34015900bc0815081e808f40249804482164087108c8504c111a084d00c3)]),(56228430119443,[(8,0xc4056081e9009408c8905c412e11110423)]),(13338291649946,[(9,0x19009c04250122404f10258284c112a049500ca)]),(42046925345183,[(10,0x380178109c04048086241710258281c122e08510242)]),(74992722875808,[(6,0x3801544069010c4802110f0443)]),(65516828006689,[(2,0x3800b2084)]),(1733862590756,[(2,0x21109050a)]),(3615576564908,[(2,0x22815088b)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(48023154998658,[(23,0x700274019a008c406610330407810cc0465402688154203a084d012280533004902248086280d10468505c208609150120)]),(22359073980931,[(17,0x1c000c4006082e88154205a08250116804b30099043480a628191041881541106025100c1)]),(75978838676484,[(18,0x3800da006c803e100f02135003a200500b26017208b9025c4822140508218222c0916024300c3)]),(35427185788421,[(18,0x340059001c4016020a84154108a0144c016410720458a00c442e1419082682824122a048100c3)]),(98768348130695,[(17,0x1c004d0066200b0411810ca204d04068093402789044422a20550a0284114121204890124)]),(100305372515210,[(8,0xe002e020a4081202b8883442122049024a)]),(22314944409869,[(9,0x1c00bc201d081a241110898824c40a60a0700c8)]),(28805759614097,[(14,0x32017880ac0815081e821740479806482164087110c884642826088d0426)]),(29840152035859,[(2,0x2a00900c8)]),(11982355837462,[(3,0x6402e40551209)]),(84766147358873,[(8,0xc1016020aa009404b8903444120a0f0448)]),(29841705063834,[(5,0x18400a2044809e22050503)]),(90236218679580,[(4,0xd0006020208570244)]),(82728855572895,[(6,0x38017820ca802c482e085100c0)]),(92482953745056,[(2,0x220970422)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N2.H2 := by
  intro m hm
  change m ∈ ([1288, 1296, 1160] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1288
  · exact verified1296
  · exact verified1160

end E19StarGroupc9540433b2d7N4

namespace E19StarGroupc9540433b2d7N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(19485735560449,[(17,0x19004c403e080e9019410ba0134820640991204884044092140b082582854122a08990242)]),(61767184825730,[(22,0x38013a00cd004610330407810cc04652026821340489802481124043110888444411a20510a0b84444208609150120)]),(75978300251140,[(22,0x3400d9006c4036100f040d8109a4065042681074043a0165008e6017204b8823c2822104305098222c0916024300c3)]),(31756069973383,[(16,0xe0026200b08194208a024cc0122215108a8825440aa1109082282434092204890124)]),(39907151098893,[(13,0x1c00bd001620070807420690424810a404512078885441260a07012c)]),(72785092404369,[(18,0x34015900cc805e040a84134102a043d011e8049300c9042c812240570a098445c140a08870426)]),(65292933432211,[(13,0x1880ac1026041690194088a0234481221171046881242222084700c8)]),(99943290253846,[(7,0x7001f08074207a040480aa048300c0)]),(111367993491609,[(9,0x1c005c041508168041120488824141e0891024a)]),(22134384672154,[(3,0x50212220b00ca)]),(48502396359328,[(3,0x7002a08450240)]),(3944176851233,[(2,0x22209042c)]),(29481360963886,[(2,0x301170421)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72262293693697,[(19,0x64013100f8203a4065101a82174042a013482064099140a884044092140b082582854122a08990242)]),(39227060927874,[(19,0x700274011840cc101e043301194809a2055042681134047a014c81124043140688234280e09150120)]),(30930537339908,[(20,0xd0036401f08078206c084d20328801402c9805c822a4107204b9011c411e11150821824541116048b0121)]),(19672360332679,[(18,0x380098802c2066082290134101a044d01028053300a98024442a2095088484114121a04810124)]),(56342053718922,[(16,0xe002e800f020d8082a203d0222600920839015c4412210910248500c20ae04810122)]),(38911121981971,[(16,0xc802e202b040f8105a4065040a811940469800c422e208d0a0a84444108e024500c8)]),(20778453053974,[(11,0x7001f40158403a203d009a408d202a8a0344412111100c0)]),(5814952788121,[(7,0x700170105202088824412e0a0f0448)]),(61854277877146,[(7,0x680066003102584424209e0a1300ca)]),(90235120230684,[(10,0x31001840ba041c820e4043110588414142e08570244)]),(22216164742560,[(4,0xe0056021640870422)]),(30332455917857,[(2,0x34017042c)]),(36918201125156,[(2,0x281050444)]),(19418042222136,[(2,0x308011026)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(36593978942592,[(16,0xe0056802b1017820ac085d401e9013402b904448106220f1082821040906024700c2)]),(83207527087490,[(24,0xe004e80334011900cc2066080f0219808ca404d102a84134109a044d0122410520448a034420a208d0a0b8410c122a08550120)]),(91923998835203,[(22,0x380018800c1056042aa00b440aa102d0412804b20869020c50322417104185054220e105104828220c092e025100ca)]),(81244952243591,[(13,0x18802c2065202684114089a024c482222150a0284424208a090d0244)]),(3565562694538,[(4,0xc041540162209024a)]),(39080818713228,[(14,0x3400d9002c40260812a00d4805902444832210510428502c140208410247)]),(4722754695437,[(8,0xe005e100f01114206a013428060a0700c8)]),(11222156687633,[(7,0x6802b20174024888144232088d00c3)]),(73820616163859,[(3,0x6401611110420)]),(32196691374233,[(5,0x1808289034220e0a0f0448)]),(92511718266266,[(8,0xd000e1002a00b40489040c221210530503)]),(99031775893788,[(2,0x288051105)]),(66196613599904,[(3,0x5201a810b0443)]),(83638854945060,[(2,0x281050500)]),(1143043555621,[(2,0x2880d00c3)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89854478689537,[(18,0x320098807c101d101a82194042a013482064099140a8902442022049082582854122a08990242)]),(109595806154114,[(22,0x38013a00cd004610330407810cc0465402688154109a044d012280533004902248086280d120688234208609150120)]),(32490591006726,[(15,0x64017040d810ba08250216808940229040481162815108c82254108a048f00c5)]),(2011324689799,[(19,0x7001340198802c2066082302194409a080d0126804f300489044422a2095102a84434221204890124)]),(3548349270922,[(17,0x1c005d001e202704138082a0444820e4081202b888344212208510248415c122204950122)]),(4722754171917,[(9,0x1c00bd0016100e808b402c90114442a20930503)]),(46606251572369,[(6,0x32017880a8225c109a024500c3)]),(21039763063315,[(12,0xe002e401710155004a0464c02e2417104b84444108e048f00c8)]),(14397940052121,[(10,0x3800b8082a8024812e2209088c84164141e089100c3)]),(66114848210330,[(10,0x340039009c20054016410320278812c2212089500ca)]),(28681797017884,[(6,0x2880530058882c142e085700c3)]),(29928675119519,[(3,0x6803301010428)]),(84738366998820,[(4,0xa0414500211090500)]),(12110409737254,[(2,0x2600f0449)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N2.H3 := by
  intro m hm
  change m ∈ ([1344, 1312, 770, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1344
  · exact verified1312
  · exact verified770
  · exact verified1184

end E19StarGroupc9540433b2d7N5

namespace E19StarGroupc9540433b2d7N6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4401835582721,[(21,0x1a007c8026201f04078107a4065101a821740429800c8206409920218a05448121407082582854122a08990242)]),(65615341043074,[(22,0x38013a008c806610330407810cc0465202688154209a084d020a80913004902248086280d10468505c208609150120)]),(30898325085188,[(21,0x1a006c803e100f040d8109a406510028411408a9805c822a409712088822c222a110708218222c0916024300c3)]),(28468402498951,[(19,0x7003380098802c2066082290134208a080d02268093120888854412a1405088484114121a04890124)]),(56341582388106,[(15,0x7001740078106c04152006880f4205a082c8102405711048842420ae04950122)]),(15441276773900,[(18,0x3400d9002c40260812900b420ca0854c00a4091120c8885c420a20850a0582804111e08410247)]),(4712019080205,[(4,0xe005e100e21130503)]),(56833872026128,[(2,0x241031105)]),(56229101208083,[(9,0x1880ac082d04328119404c850542222084700c6)]),(99942887600662,[(7,0x7001f0807808b90154501a241300c0)]),(111154963296409,[(8,0xe002e020a2209088c8283c1122085100c3)]),(39735160133018,[(4,0x9040c809e11090423)]),(13897505442971,[(2,0x280811087)]),(30792941126434,[(2,0x281010504)]),(36918201125156,[(2,0x228010884)]),(22072697621928,[(2,0x380152087)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(75978838676484,[(24,0xe0036801b200f8403c084d400e90194109a0164c02e4117204b8a03c4822210f104785014220e104305098222c0916024300c3)]),(17834999744005,[(20,0xd0016400710054806a10550422805130059041c81162803110b8441c209a0a09044a8120404ae025500c3)]),(31756136983943,[(21,0x1c004c4016103304115009a10450406809330049045c502a2415110a88454412a20550a0284424208a04890124)]),(22314915050509,[(19,0x7002f40058801c201d201a840d410890424810a4045140989044442a211310498814c28060a07042c)]),(29840151052819,[(8,0xc802e081f020b5004a40250832809900c8)]),(22154787331482,[(17,0x1a001c804e0212a00b4108a0245009e600320419013c440a204b08848414c142608870122)]),(85782670385822,[(12,0xc201e040f01074202901445012208d10248505c111a048d00cb)]),(50843018158495,[(11,0x6403304198109c0405202a808520218905c1426085100c0)]),(30910210314912,[(9,0x1820aa8015009a601720428443c10a608450240)]),(53342053829670,[(2,0x304030444)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4042689887618,[(24,0xe004e80334011840cc101e043301195009a404d102a84134109a044d0122805320449010c501a208d0a0b8445c208609150120)]),(75978301824004,[(20,0xd0036401f08078206c084d400e90194400a104500b2408b102185044220e104304458122c0486018b00c3)]),(61782463383045,[(20,0xd0016400710058082a4035082a821140289022c80a62217104a8810c220e104d0504824240902025500c3)]),(81004499076487,[(20,0xe002680331005840cc1046043301194809a080d0126805320408a024482222150a0284424208a090b0124)]),(22758397425937,[(13,0x1a00ac805e0826840f410ba021c810e2413110c822341092049300c3)]),(47432336507411,[(6,0x310155004a0465013224171023)]),(92503185483162,[(9,0x1c000c04054016809110258506414260895024a)]),(77231297434015,[(11,0x7002f100f8109c04054016901520218905c221e085100c0)]),(72243984700064,[(8,0xc8056200a880d40858905c410e08450240)]),(109497293117729,[(5,0x18804a042c808e22090448)]),(82522865239203,[(4,0x8a05c282a084b00c2)]),(10517037160740,[(5,0x18204a041450020a010248)]),(3541882971174,[(2,0x2240d050c)]),(62336098602164,[(2,0x2880d110b)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(54186164664832,[(18,0x38013880bc1056042ea00f4809a024d00ae601120889020c808221050a0b8285c1082024700c2)]),(19485735035521,[(18,0x34019810ca4065101a808540269806482064099120488864420220490a0582854122a08550242)]),(39694418100612,[(20,0xd0036042701155003a200508228059300b90454812e2411108a84454220e1043048a8241c1116048b0121)]),(54143084960650,[(15,0x7001701054202a082d0222411120409015c4412210910248440c122204950122)]),(39080624955536,[(11,0x7002e8817420ca085d0206809720238882c22061047050a)]),(65024523141651,[(8,0xd000d08328219408c8905c2222084700c8)]),(66114853977498,[(6,0x3010911028812c209e0a1300ca)]),(44270653623069,[(2,0x30115042b)]),(40172191326245,[(2,0x2880d00c3)])] [(0,[(21,0x0)]),(0,[(22,0x867000000000000000)]),(0,[(22,0x867000000000000000000000000000000000000000000000000000000000)]),(0,[(21,0x867000000000000000000000000000000000000000000000867000000)]),(2151,[]),(0,[(20,0x867867000000000000000000000000000000000000867000000000)]),(0,[(22,0x867867000000000000000000000000000000000867000867000000000000)]),(0,[(18,0x867000000000000000000000000000000000867000000867)]),(0,[(17,0x867867000000000000000000000000000867000867000)]),(2151,[]),(0,[(14,0x867867867000000000000000000000000000)]),(2151,[]),(0,[(13,0x867867867867867867867000000000000000000)]),(2151,[]),(2151,[]),(0,[(12,0x867867867867000000000000000000000)]),(0,[(12,0x867867867867867867867867000000000000)]),(0,[(11,0x867867867000000000000000000000)]),(2151,[]),(0,[(5,0x867867867867867)]),(0,[(5,0x867867867867867)]),(0,[(4,0x867867867867)]),(0,[(4,0x867867867867)]),(0,[(4,0x867867867867)]),(2151,[]),(2151,[]),(2151,[]),(2151,[]),(2151,[]),(2151,[]),(2151,[]),(2151,[]),(2151,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 704, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 704, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 704, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N2.H4 := by
  intro m hm
  change m ∈ ([1282, 1096, 776, 2368] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1282
  · exact verified1096
  · exact verified776
  · exact verified2368

end E19StarGroupc9540433b2d7N6

private theorem E19StarGroupc9540433b2d7N2.checked : E19StarGroupc9540433b2d7N1.H1 := E19StarGroupc9540433b2d7N2.main E19StarGroupc9540433b2d7N3.checked E19StarGroupc9540433b2d7N4.checked E19StarGroupc9540433b2d7N5.checked E19StarGroupc9540433b2d7N6.checked

namespace E19StarGroupc9540433b2d7N7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(2202812327169,[(15,0x6401304078107a085cc006500b240a9040c8086281512048501c142a09150242)]),(92170428875267,[(15,0x700031001840ac105d0816820930099404c80a22819120c8505c120a049700ca)]),(19440448357767,[(17,0x1c00cc4016082284114101a044d01265005140a89044442a140508848242c092204890124)]),(12344440720266,[(13,0x1a003c0836020a841530039041c8102280910848500c092a024d0122)]),(6372021285901,[(11,0x6800b10038403c105d081a480512078844c140e0911012a)]),(55184604584464,[(13,0x18806c1066022a8419410aa040cc012410311058504c141e0847024a)]),(1325486717201,[(17,0x1900bc40560826840f410b98044a02e4811208590244440a2119082482234109a024900c5)]),(1415622167314,[(10,0x32015810ac082e021248110a0784424112e084b012c)]),(48527545369107,[(4,0xa0464482e088d0423)]),(14032490088980,[(5,0x1c00cc200422120a010440)]),(72867841585686,[(6,0x3800fa00ac201c2222084b00c0)]),(30547423899801,[(5,0x18107c041448120a1100c3)]),(20496928292250,[(2,0x340030443)])] [(0,[(21,0x0)]),(0,[(24,0x10f000000000000000)]),(0,[(22,0x10f000000000)]),(0,[(21,0x10f00000000000000000000010f000000)]),(0,[(20,0x10f00000000000000010f)]),(0,[(18,0x10f00000010f10f00000010f00010f)]),(0,[(20,0x10f10f00000010f10f00000010f00000010f)]),(271,[]),(0,[(17,0x10f10f00010f10f00000000010f)]),(0,[(18,0x10f10f00000010f10f00010f00010f)]),(271,[]),(0,[(13,0x10f10f10f00000000000010f10f10f00010f10f)]),(271,[]),(0,[(14,0x10f00010f10f00000010f10f)]),(0,[(14,0x10f10f10f10f00010f10f)]),(271,[]),(271,[]),(271,[]),(0,[(10,0x10f10f10f00000000000010f10f10f)]),(271,[]),(271,[]),(271,[]),(271,[]),(271,[]),(0,[(6,0x10f10f10f000000000)]),(0,[]),(0,[]),(0,[]),(0,[]),(271,[]),(271,[]),(271,[]),(271,[])],
skip 936,
finish [(91509279493002,[(19,0x7001740078106c04150416805728029041c81024057140488834410a20490a018415c092a024d0122)]),(23953472533517,[(21,0x1a002c400e100f04174206a084500b2500324029011450262411110a8822c40a61059050382444091e025900c5)]),(1156884765198,[(16,0xd001e403310078407c101ca002410d20408a05c482a22091047881642216104b044b)]),(10112990329105,[(22,0x32019900bc40560826840f410ba021d00926011280b920448216409120248881428261049048682234109a04930124)]),(29292533744147,[(8,0xc082d081e8219404c9805c482e09090446)]),(99256170983958,[(17,0x1c007d0056100e840f4047a0134900e404b14038904c410a140308888241c1096048300c0)]),(100916167553177,[(13,0x1c005c083e020a840b280192054822a40951204850341422089100c3)]),(67222951337370,[(8,0xc80061003010140489800c40960a0500ca)]),(2219652620958,[(6,0x302078083a080c411a1115012b)]),(106918111383967,[(3,0x6042701010428)]),(19365340842656,[(3,0x7002a60030887)]),(102407858788644,[(2,0x211090500)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(68364078173570,[(19,0x700274019a008c101e043301194209a024500a6600920448a044411a1417082182454111e024100c7)]),(73917093448586,[(18,0x3800ba003c0836020a841528029041c81024057140488424410a20490a018415c092a024d0122)]),(31553464974481,[(20,0xc8066402f10158102a103d022e808f402498044a02e481120859024480922119082482814111a084d0122)]),(83726950826515,[(19,0x7001710158405c102e0416840f408c9805c482e211710468811c282a1047048482234091e024500c8)]),(3597866519060,[(23,0x700072019880ac200608070203808ca100d0212808f40219042482064085202b8a044410a20510a0984424141608810121)]),(30547421270169,[(12,0xe0016080b010740259400c902a409512048825c1422049500c3)]),(14448540695962,[(9,0x1a001c804e10028109280b9013c140a049500ca)]),(36549367206303,[(12,0xe005e80332019820cc0405012a4043120b8245c10a2048500c0)]),(1773247074976,[(8,0x9200c8216240510438503c221e08450240)]),(5642291218724,[(6,0x3400f280792004409211090489)]),(3065823601836,[(2,0x2600b088b)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(72915128722689,[(16,0xc8026080f020f410ba0215009a500b240c9040c502a210110248501c209609150242)]),(19440448882055,[(18,0x380098802c1045040681134040a013cc0125005140a88854412a1411088484114121604810124)]),(55242542091146,[(22,0x3800ba003c0836020a820b408898024a00a4107202b8a03c4412210910448821440921403082b828340902024d0122)]),(15157379544077,[(19,0x6800b10038403c105d0422808b402c98014a0064045110a8844441262053082c8281c1222048b012c)]),(22757334202641,[(20,0xe0056802b20178209a085d010e804930089405c9022409120248886442321049050282234109a04930124)]),(40006330253843,[(14,0x3800b9005c4056081e8205408c9800ca012208d0a0a82234108e024500c8)]),(20091283452438,[(17,0x1c007d0056402f08074080a0134900e408d20258a04c501a22090a01844442096084b00c0)]),(30547423932569,[(11,0x6041f010540259400c902a4095102082844120e089100c3)]),(67225098829210,[(7,0x6200308018084a024c820640830443)]),(89135633834268,[(2,0x30215042b)]),(19365340844704,[(7,0x6200a601724019042c410e110f0422)]),(74462303257514,[(5,0x1810a8444c221a0a0d0124)]),(55816729957171,[(2,0x211090442)]),(19963504510520,[(2,0x2204d088b)]),(111609188726866,[(2,0x301150429)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 1568,
skip 483,
finish [(55285675768320,[(20,0xe004e202f0415810ba803d040e8093402b9804490164111204190104440e21170a0b8281c1082024700c2)]),(12344442293130,[(18,0x3800ba003c0836020a84154105a0444a00a410720409015c441a210910248415c092a024d0122)]),(23953475154957,[(15,0x7001a840d4108a0164a0064045120888854421220530a078281c1212048f012c)]),(35782089875600,[(8,0xd0036022aa015408ba025d008e10530507)]),(31339200222357,[(14,0x38001a004a100d041a810140209804c900a240d088384134111a08450125)]),(30547423867033,[(8,0xc04154012840b2801890241082049500c3)]),(67225103023514,[(13,0x1a001a802d0126600320419013c440a204b08848413c140a049500ca)]),(19349118296476,[(7,0x6042a808d300592044408609170244)]),(63345805955744,[(3,0x5400a40850485)]),(26779265074339,[(2,0x340010482)]),(90263344662072,[(2,0x2104d0483)])] [(0,[(21,0x0)]),(0,[(22,0x86f000000000000000)]),(0,[(22,0x86f000000000000000000000000000000000000000000000000000000000)]),(0,[(21,0x86f00000000000000000000000000000000000000000000086f000000)]),(2159,[]),(0,[(20,0x86f86f00000000000000000000000000000000000086f000000000)]),(0,[(22,0x86f86f00000000000000000000000000000000086f00086f000000000000)]),(0,[(18,0x86f00000000000000000000000000000000086f00000086f)]),(0,[(17,0x86f86f00000000000000000000000000086f00086f000)]),(2159,[]),(0,[(14,0x86f86f86f000000000000000000000000000)]),(2159,[]),(0,[(13,0x86f86f86f86f86f86f86f86f000000000000000)]),(2159,[]),(2159,[]),(0,[(10,0x86f86f86f86f000000000000000)]),(0,[(10,0x86f86f86f86f86f000000000000000)]),(0,[(9,0x86f86f86f86f00000000086f000)]),(0,[(11,0x86f86f86f86f86f86f00000000086f000)]),(0,[(10,0x86f86f86f86f86f86f00000086f000)]),(0,[(10,0x86f86f86f86f86f86f86f00086f000)]),(0,[(5,0x86f86f86f86f)]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[])],
skip 399,
skip 495,
skip 1696,
finish [(47528814381962,[(20,0xc1056041b0105420aa082d0222500520839020480ae2809110688424410a20490a018415c092a024d0122)]),(11227279631116,[(20,0xc402e10030409500aa8035042a8113240090244808e2405110b88414410a140b088682804121a08410123)]),(15168114831629,[(21,0x18403c105e0222840d402c94014900a408b140989044442a211310498814c20b20a0704888224410a2025900c8)]),(597717786768,[(19,0x6202708058206c04550832809740239402490124055140589064441621030a098414c141e04950127)]),(108457388770195,[(19,0x7001310158102a0865023280994044a0124811a241710888825c408e14150823824441212088d0122)]),(19501333386133,[(11,0x6101b010742019041c80a6281712068443c111a08450241)]),(19816375824918,[(15,0x7001ea0134047a0134a02a480720258a0344826141108888412c1202048300c0)]),(56935702966425,[(9,0x1c005c083e020aa0092408888241422089100c3)]),(93613379474842,[(8,0xc40054016809340279040c409611090502)]),(98513955496348,[(4,0xe0036042a808d042b)]),(1365070713247,[(3,0x6201e085100c0)]),(49622714386724,[(4,0xc0855040a110900c9)]),(63811691512357,[(2,0x380172083)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 407,
skip 407,
skip 503,
finish [(88155380103170,[(14,0x308198203c0866023284134109a044d00a6600920218a044208609150447)]),(59623442287498,[(18,0x340078082a10550416811128029041c8102405714048842440921403082b82834092a024d0122)]),(110814865994765,[(16,0xc400e100f04174084980148212404512088885440a61403082c8281c1222048f012c)]),(12853405852560,[(17,0x1a004c1066022a8419410aa045d008e60092804920248206408911058504c20a60847024a)]),(57596353020819,[(17,0x1880ac20060813020b4207a0264c02e241712048845c408e1415082382424111a024500c8)]),(31339208610965,[(15,0x6100b04094201a08350082480520838a014481a211710258441c111a08450125)]),(108052213674134,[(9,0x1a00ac0825009a480720258a0342222084b00c0)]),(30547423899801,[(8,0xc083d009650031104828441122049500c3)]),(40836821341594,[(4,0x8881422120a05024a)]),(72588363244190,[(2,0x250150487)]),(54141553250719,[(2,0x2821300c0)])] [(0,[(21,0x0)]),(0,[(22,0x88f000000000000000)]),(0,[(22,0x88f000000000000000000000000000000000000000000000000000000000000)]),(0,[(19,0x88f00000000000000000088f00000000000000000000088f000000)]),(0,[(20,0x88f88f000000000000000000000000000000000000000000000000000000)]),(0,[(18,0x88f88f00000000000088f00000000088f00000000088f000000000)]),(0,[(20,0x88f88f00000000000088f00088f00000088f00000000088f000000000000)]),(0,[(18,0x88f00000000000000000000088f88f00000088f00000000000088f)]),(0,[(17,0x88f00000088f00000088f00088f00088f00000000000088f000)]),(0,[(18,0x88f00088f00000000088f00088f00000088f00000088f00088f000)]),(0,[(14,0x88f88f00000088f00000088f00088f88f00000088f)]),(2191,[]),(0,[(13,0x88f88f88f88f88f00088f88f00088f00088f000)]),(2191,[]),(0,[(14,0x88f88f00088f88f88f00088f00088f00000088f000)]),(0,[(14,0x88f88f00088f88f00088f88f88f00088f00088f000)]),(0,[(9,0x88f00000088f88f00088f88f88f)]),(2191,[]),(2191,[]),(0,[(9,0x88f88f88f88f00088f88f88f000)]),(2191,[]),(2191,[]),(0,[(6,0x88f88f88f00088f88f)]),(2191,[]),(2191,[]),(2191,[]),(0,[(5,0x88f88f88f88f88f)]),(2191,[]),(2191,[]),(2191,[]),(2191,[]),(2191,[]),(2191,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N1.H2 := by
  intro m hm
  change m ∈ ([1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1216

end E19StarGroupc9540433b2d7N7

namespace E19StarGroupc9540433b2d7N8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 387,
skip 483,
skip 399,
skip 495,
skip 1696,
finish [(12309544297228,[(21,0x18805c2006081301094805a1065042a480120489011c480a22171082882142816110d05008244c108204990123)]),(11319849300237,[(23,0x7002f10178403c105e022290034206a0844a00a480520849022c481e221510898824c40a60a0704888224410a2025900c8)]),(66188031026321,[(19,0x6082f0205808ba104d040a810f40439405c8216409112098845c40ae1803082482814111a08490122)]),(109565475652115,[(13,0x1880ac202e040a9009408890444411a20470a0a8411c1212048f00c8)]),(21701562041237,[(16,0xe0026101b04098083a01049026410d12018841c4096110f082682814120a088d0241)]),(17617357418646,[(13,0x1c007c201e041282094087a023d009a48072025860342806111100c0)]),(54736679678105,[(8,0xa012ca0064095110486054281a0891024a)]),(89215331548570,[(8,0xc40050212809340279013c4416104f0443)]),(49081544841508,[(2,0x280491048)]),(54978411209766,[(4,0xa024c122a085700c9)]),(89817441376553,[(3,0x4413218050243)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 407,
skip 407,
skip 503,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N1.H3 := by
  intro m hm
  change m ∈ ([1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1344

end E19StarGroupc9540433b2d7N8

namespace E19StarGroupc9540433b2d7N9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 387,
skip 1357,
skip 399,
skip 495,
skip 1696,
finish [(83910245000449,[(20,0xc101e041e90194406a085d010a804d28059206482062815110c88404413220490c0a8502c209609150242)]),(47545960696714,[(21,0x1820ac0836020a900b4407a082d0222500520839015c50122209108488224410a20490a018415c0902024d0122)]),(3342052090636,[(20,0xc402e0832900b410a940349022480d208690244442e21051042860042816110d050082434108204990123)]),(105601078370448,[(20,0xe003620270805808aa4055042e8103404b9402490124089202a8a02c4416210310458504c20a604950127)]),(55405906592275,[(6,0x38019880ac202c822220470484)]),(53065143962132,[(22,0x38003880ac200608070203808ca080d0212808f40219405c8206409720238a04444162109102384424140208810121)]),(20602050249621,[(6,0x380098083a0244209a0a050422)]),(17892257345686,[(14,0x3800f8403c103604129011402694054900e404b14068500c1202024900c0)]),(41302062014871,[(10,0x310134107a0414440e20510a09841141132084900c2)]),(91964110618010,[(5,0x1480b8413c140e088700ca)]),(102349100720412,[(8,0xe0006042b010744029010c301e085700c3)]),(39975686000029,[(3,0x5101e40850881)]),(80388317450912,[(2,0x2810b0c07)]),(40135004234790,[(2,0x310054404)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 407,
skip 407,
skip 503,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N1.H4 := by
  intro m hm
  change m ∈ ([1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1312

end E19StarGroupc9540433b2d7N9

private theorem E19StarGroupc9540433b2d7N1.checked : E19StarGroupc9540433b2d7N0.H1 := E19StarGroupc9540433b2d7N1.main E19StarGroupc9540433b2d7N2.checked E19StarGroupc9540433b2d7N7.checked E19StarGroupc9540433b2d7N8.checked E19StarGroupc9540433b2d7N9.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupc9540433b2d7N10

private def H1 : Prop := ∀ m ∈ [584], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [1296, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([584, 770, 1288, 1296, 1160] : List Nat).all (fun m => (([584] : List Nat).contains m || (([770] : List Nat).contains m || (([1288] : List Nat).contains m || ([1296, 1160] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupc9540433b2d7N0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([584, 770, 1288, 1296, 1160] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupc9540433b2d7N10

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupc9540433b2d7N11

private def H1 : Prop := ∀ m ∈ [3328, 2816, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 584] ++ [m])

private def H2 : Prop := ∀ m ∈ [1344, 1312, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 584] ++ [m])

private def H3 : Prop := ∀ m ∈ [1282, 1296, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 584] ++ [m])

private def H4 : Prop := ∀ m ∈ [1216, 1288, 1104, 2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 584] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([770, 1104, 1160, 1184, 1216, 1282, 1288, 1296, 1312, 1344, 2368, 2816, 3328] : List Nat).all (fun m => (([3328, 2816, 1184] : List Nat).contains m || (([1344, 1312, 770] : List Nat).contains m || (([1282, 1296, 1160] : List Nat).contains m || ([1216, 1288, 1104, 2368] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupc9540433b2d7N10.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([584] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 148, 560, 584] [770, 1104, 1160, 1184, 1216, 1282, 1288, 1296, 1312, 1344, 2368, 2816, 3328] [257, 0, 929, 8, 8, 8, 120, 120, 0, 265, 0, 0, 0, 0, 937, 0, 0, 0, 0, 384, 384, 480, 1667, 388, 1569, 484, 0, 1697, 0, 408, 408, 504, 504, 1705, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupc9540433b2d7N11

namespace E19StarGroupc9540433b2d7N12

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(19596531597827,[(14,0x31001820ba20550412408320298820c40b220550a038220c092e025100ca)]),(53043585944458,[(20,0xd001e022701054805a203d0416600928029015c50122209108488224410a20490a018415c092a024d0122)]),(76114923923982,[(25,0x1a003c402e102f080f8203c041d082a82034087a0214c0324081140c890544412210d104c8823c282a110d082582824110a0857024a)]),(12688050762640,[(20,0xd0026100b040d808aa40550832820f408ba025cc01250132048901545016220b10458604c20a6049500c1)]),(55740662383507,[(19,0x61003020b4400a103d02328099300b9405450122417108b8825c408e18150a0a84444208e024500c6)]),(1937174317588,[(8,0xc080ca02a4085202b8814422120a010440)]),(109701481115798,[(12,0xd0056100f02094808a0134809628131201882142806111100c0)]),(83323982065817,[(14,0x304058107c04152032804b280190254441221070c0a828441122049500c3)]),(41386577323418,[(3,0x62002804f3001)]),(94687194161564,[(2,0x30205042b)]),(3564051927455,[(2,0x2085100c0)]),(92749987906723,[(2,0x250010425)]),(92911562381862,[(2,0x290010428)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(37976743981062,[(19,0x6081b02138105c044d1012840b402294044811e220b108c8822c3022140d082582254108a048f00c7)]),(44247476145034,[(20,0xc1056041b01138082a402d0416811128029015c50122209108488224410a20490a018415c092a024d0122)]),(3342127405836,[(17,0x18805c1065401a900b410a90244808e22171082882143002140b05008223c1082048f012b)]),(15168115192077,[(20,0xe005e202f08078088a4035081a821128029022c4822221510898824c40a6140305038224410a2025900c8)]),(49604246678030,[(16,0xc401e101f01074101a021481024053140c890544412208f08868412c14120885042b)]),(3891957739664,[(19,0x6201b08058206a1065042e8103404b9404c81224055140589064420618130a098414c092a024f00c8)]),(108517218419603,[(5,0x18102a0264482e20470c0a)]),(21151806030741,[(12,0xe00260812840140209012c502e2403088784134140a04830125)]),(21740546175510,[(2,0x308074026)]),(56935702999193,[(7,0x70017020f8082a8024a006181500c3)]),(85367042434458,[(11,0x6200308015005a2045009e404f12058812c221210530127)]),(81644698541345,[(2,0x30217088a)]),(92440750261411,[(4,0xa044c142e08970425)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(112496472528129,[(16,0xc8026080f020f4406a0215009a500b20428a054441221010c0a8412c142e0485012c)]),(112344585354626,[(21,0x1c009d0046080f02195009a2055042681134048a014cc012501720449010c501a240d10468445c2086088f0120)]),(37132864193027,[(17,0x1c000d005620030417810aa20150416808b30099404c8106405310418816440aa088300ca)]),(64365693906950,[(19,0x6401710138206c084d4012820b4084a022d008a50112047884643022104b050b82254108a048b00c7)]),(249814387594,[(17,0x1c005d001e202701138082a082d02225005202b8a024441a210910428812420ae04950122)]),(6372021646349,[(20,0xe005e800b10038403a084501168059280190214808a2411110a8844c412620530c0384164140e048b012c)]),(111298742365582,[(14,0x320198407c041d04068085300c90204482a2209102c8443414120885024a)]),(28254753930385,[(9,0x1c00ad0056402e6019202489064443218030426)]),(20008820081171,[(10,0x3080b5004a046448122209104b84444108e024500c6)]),(39664854665748,[(5,0x1808ca800d100218150423)]),(12955237888153,[(2,0x301054025)]),(67774853234074,[(2,0x3400300ca)]),(29928675119519,[(2,0x2280b00cb)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N11.H1 := by
  intro m hm
  change m ∈ ([3328, 2816, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified2816
  · exact verified1184

end E19StarGroupc9540433b2d7N12

namespace E19StarGroupc9540433b2d7N13

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(67814498778498,[(21,0x1c009d0066802308198203c0866023290134109a0244c01240892021888444222208d10288505c222210430120)]),(64058049528323,[(22,0x380018800c2056082f0415810aa0824a00e408320298906444122083102c88154302a14150883828541106049700ca)]),(72679765367812,[(23,0x6801b200d8806c201e081b02134109a041d010e805940239805c8116210f10478504420860a1304458122c0486018b00c3)]),(41556418540557,[(20,0xe005e800b10038403c105d2006840d41089400c810a40451207888544226209310298601c140e0859012c)]),(71686662765713,[(13,0x1900cc805e040a840f404398064a02e22190c0184124111a084900c3)]),(64202028515859,[(13,0x19005c042d201284094088a0264a02a2409110486054281208470247)]),(90460025541142,[(12,0xc805e100e90114207a0405011e804d280a9012c4826111100c0)]),(30547423867033,[(7,0x6020a9019402588824302a0a110448)]),(23794389695898,[(5,0x14084a024c4816204b0827)]),(48502396359328,[(2,0x2110f0422)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(77312101487873,[(20,0xc8026080f020f480ca2035042e808540269402c810a281511048840440a618150a058412c142e0485012c)]),(1935609299459,[(17,0x1a00ac4006082f0415810aa20150412501520419014c41062059102a8501c1106049700ca)]),(29281269898244,[(17,0x1a006c803e100f040d8109a200500b26017204b9011c501e210f1047850442086048b0121)]),(2792371597318,[(18,0x3200b8109c044d1012820b4045a0114a022408f108c881143022140d08258285c112a048b00c7)]),(55242609134474,[(18,0x3800ba003c044e020a900b40409401481024057140788824410a20490a018415c092a024500c0)]),(23338365790734,[(23,0x6800f20198805c205e101f04078083a080d021e601920408a0644412210d104c8823c282a110d082582824110a0857024a)]),(37813749449235,[(12,0xd002e202b020b480ca046501326003280a88234302a08470122)]),(1697335099924,[(16,0xe000e202b08014081a023d00866011280a9015c421220470c0a84424140208810125)]),(21740550894102,[(3,0x6100e901100c0)]),(67774854741402,[(4,0xa405cc006088700ca)]),(94652519325980,[(5,0x1c000c0854220a085700c3)]),(84115469345830,[(2,0x28809088a)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92095545705859,[(16,0xe0006200304158104a802d100a500720418a064482e20830a0a8441c1106024900ca)]),(48454138125316,[(21,0x1a006c803e100f040d8109a801d10028411402c9025c501e241110878823c2822110508218222c0916024300c5)]),(81957209092102,[(20,0xc802e081b02138089a80251012840b402294044811e2217108c86044281a104b044a82114091e025700c7)]),(2466034289546,[(17,0x1c005d001e041b01138082a402d04168111280288824410a1403082b82204092a024500c0)]),(83152195137931,[(11,0x6800720194804a081d020e4097140c89014412e18050420)]),(98007095909004,[(15,0x6801b2005820cc0425401a900b410a9402c8122240510428600428160a010247)]),(6372022169869,[(13,0x1c00bc400e100e900d4206a0845009a5003110a8844c140e085100c8)]),(14542239214094,[(13,0x18805c205e080f01074101a043c5032220908868412c14120857024a)]),(90925032375187,[(14,0x32009880ac20260817020b404c8a024482e21170c0a85054208e08410122)]),(45643457628180,[(11,0x700334003840cc04254006808f280188844302a11090505)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N11.H2 := by
  intro m hm
  change m ∈ ([1344, 1312, 770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1344
  · exact verified1312
  · exact verified770

end E19StarGroupc9540433b2d7N13

namespace E19StarGroupc9540433b2d7N14

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(6599785092353,[(19,0x6401304078107a4065101a821740429800ca016408520218a054441218150a058412c142a0485012c)]),(30898727719940,[(20,0xd0036401f08078206c084d10028411408a9805c8116280f12088843c4116140508838410c1116024300c3)]),(108723353006086,[(19,0x64017040d8109c044d1012840b300094044811e2403110186044281a104b044a82114091e025700c7)]),(9063102483338,[(19,0x7001740078089c04152016820b40889801ca00e5005202b8a0244412210910428500c20ae04950122)]),(3987357938059,[(9,0x1c007d000d20128207408389014300a084d00c2)]),(6361286521869,[(19,0x7002f40058801c201d201a840d410898014a0064045120888854422620930c038281c10b2048f012a)]),(56947655268880,[(9,0x1a006c404e100b010d404b9024480aa280b00c1)]),(6913180357394,[(9,0x18807c2055201e8093404590144221208970425)]),(55200490095123,[(4,0xc4055023280991204)]),(74517109027350,[(4,0xe003c811a11110241)]),(41386577323418,[(7,0x62003010944088881422120a0700ca)]),(14446992821403,[(5,0x1c008a08450102210f044b)]),(30910387000736,[(2,0x2820d0887)]),(38086428563748,[(2,0x281050500)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3960271854596,[(22,0x3400d9006c4036100f040d8109a1045020e8087402ca011cc02e409712088823c2822104304458122c0486018b00c3)]),(2805253648390,[(19,0x64017040d8109c044d1012840b4044a0114a022408f140a88464411e18110a068412c108a048f00c7)]),(70635755211658,[(19,0x7001740078106c044e020a900b440798024a00a4057140488424410a20490a018415c092a024d0122)]),(103118309766157,[(21,0x1a002c400e100f04174806a2045081a811130029400c808a241110898824c40a618070a018281c10b2048f012c)]),(37745029972499,[(4,0xc802e02169015120b)]),(1879192128020,[(18,0x380199001c200608330203808ca023cc022501520429015c421220510c0a84424141608810125)]),(14998296673690,[(8,0xa2045009e404f12058812c209e0a0700ca)]),(38748390461855,[(5,0x1c00bc403c500e085100c0)]),(24311060183712,[(2,0x380151200)]),(62802406154529,[(3,0x5202a408300c7)]),(72162699094308,[(8,0xd003d080a810540258a0042212084b0241)]),(28107377674537,[(4,0xa403441321105044c)]),(10733413441969,[(2,0x288150887)]),(18905416338612,[(2,0x2240f0885)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108633733873026,[(20,0xe004e803340118203c0865402688154203a024500a66009280b902248086280d10468505c2086088f0120)]),(98692590600707,[(19,0x7000340158800c105e082b02155005a20150412501520298846441062059102a8501c1106049700c1)]),(73230059607044,[(19,0x7001b400d9007c201e04268801402c9805ca02e4097140789044421e208f0a028410c0916024300c3)]),(42049236828293,[(21,0x1a002c4016083301055001a1055042280513005940348102280312018880c4206104d0504822540902025500c3)]),(20384515993606,[(16,0xc802e081b02138089a80251012840b410b94044423218110a0682254108a048f00c7)]),(97006837631882,[(11,0x7001740078089c041480ae220d104288124301e14030122)]),(23414456037645,[(17,0x1c00bd005e200708074206a084500b2600512088824c40a618070a018281c10b2085100c8)]),(2329546893838,[(9,0x1900cc401e101f0107500ca021481022209042b)]),(29352379646867,[(7,0x64012840f404c8905c422e20470c0a)]),(5545634581012,[(6,0x3080140479021480ae20510500)]),(12944453677590,[(3,0x6402e404b1209)]),(83323042541721,[(2,0x240970c0a)]),(91414356368794,[(2,0x288071102)]),(97309650822182,[(2,0x32009050c)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N11.H3 := by
  intro m hm
  change m ∈ ([1282, 1296, 1160] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1282
  · exact verified1296
  · exact verified1160

end E19StarGroupc9540433b2d7N14

namespace E19StarGroupc9540433b2d7N15

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111794829409666,[(21,0x1c009d006680230407810cc0465402684134109a044d012280533004902248086280d10468505c2086088f0120)]),(98692666098179,[(20,0xe000620030815820bc1056042aa00b41049020c80a62083102c88154280e1051050a8220c10a2049700ca)]),(73229522754564,[(21,0x1a006c803e100f040d8109a801d04268059300b9405c812e280f12088843c411e110708218284c0916024300c3)]),(63401590293895,[(20,0xe002680331005840cc1045402684114089a024d00a66009280290204502a22150a0284424208a04890124)]),(53026372520842,[(13,0x1c005d001e02270105420aa0444a00a405711068842440921403024a)]),(111925137552397,[(7,0x7002f1003420690114482221130503)]),(23215967611406,[(9,0x1900cc041cc0322415110484434141208970429)]),(80482755787921,[(10,0x34015900ba103d010e5017110c88464111a084900c3)]),(72991536513555,[(8,0xc802e10168119404c890242812084700c6)]),(94163135288730,[(6,0x3201340499013c409611090502)]),(30910212936352,[(2,0x380150887)]),(90862986696996,[(2,0x281050500)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(63508218511875,[(16,0xe0006802b1001820bc1056042a880541049405480a6208310288501c1106049700c1)]),(73230049645572,[(18,0x3200d8806c201e042688014043a0165008e600f204b8a03c411e20430a028410c0916024300c3)]),(2792371892230,[(18,0x3200b8206c084e022688094205a085d008a5011204786044281a1111082582254108a048f00c7)]),(33184146490759,[(21,0x1c004c8066200b04114409a104504068093300a98024a02e4081120a88854412a20550a0284424208a04890124)]),(23953472566285,[(21,0x1c00bd001620070807820ba4035081a82112801901144822221510458814c300e1403050382164091e025900c5)]),(5917855754766,[(17,0x1a003c8066101f04078083a080d010a500120408a05c482a220910478816420960a090442)]),(29017521619475,[(7,0x64017020b4804a0264c02e24090c0a)]),(10493495755284,[(11,0x700330801808ca023cc0224057140084424140208810125)]),(100905438425622,[(8,0xd00552022840f402690234500e24130888)]),(67772707315098,[(8,0xc80060202901140289013c440a0a130443)]),(109117134639519,[(2,0x280950428)]),(57565615817891,[(2,0x260030425)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(50359575657858,[(19,0x700274019a008c101e043301195006a404d022680914029980248112280d10468505c2086088f0120)]),(107488708724099,[(17,0x1c000d0056200302095005a4054a02a408320298906441062059102a8501c1106024900ca)]),(74432096803844,[(20,0xc803e101b08078109a803d400e8059300b9401c810e404712088823c280e104304458122c090e024300c5)]),(54137422250117,[(19,0x7000b400b8802c1065082a80513005940348102280312018880c281a11070826822540902025500c3)]),(29193532715014,[(18,0x380139005c204e081b02138089a102d0112804528089023c423218110a068412c108a048f00c7)]),(88225793772426,[(15,0x6800f01054805a0444c0125005202b8a0244412210910428812410ae04950122)]),(76740765463565,[(16,0xd001620070807820ba400d081a40451208888544226209310298601c11160859012c)]),(23215967611406,[(10,0x320198407c041d20166019120a8823c3016110d042b)]),(41662073700883,[(10,0x3200b880ac082d081e8111404c89024442e18150884)]),(2477572993558,[(7,0x6100e90114087a023c80aa111100c0)]),(30409579696281,[(3,0x540121815088c)]),(73932762327455,[(2,0x280851025)]),(31181866996384,[(4,0xa801440a2110f0429)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(37119964611971,[(16,0xe0006802b1001810aa802d100a501520419014c41062059102a8501c1106024900ca)]),(72679766933892,[(20,0xd0036081b0213808aa801d10028411402c9805c8116210f10478601c2822110708218222c0916024300c5)]),(47322590717958,[(8,0xa802508168045280886044108a048f00c7)]),(9063104056202,[(13,0x1c005a402d0416811128029015c4412208510248500c20ae04950122)]),(111925137728525,[(12,0xe0035201a820d40869400c810a4045110a8824c300e14030503)]),(40808153656718,[(9,0x14101a0214482a221908868412c141e08850124)]),(39080624857232,[(12,0xc404d202a8217404b9402480aa220b0c098504c142a049500c8)]),(38148476339091,[(4,0xe0064481e111100c6)]),(67774859001242,[(6,0x2a00b40279013c22120a07024c)]),(81460015208737,[(2,0x290150448)]),(92749987972259,[(2,0x28113044b)])] [(0,[(23,0x0)]),(0,[(22,0x1e4000000000000000000000000000000000000000000000000000000)]),(0,[(22,0x1e4)]),(484,[]),(0,[(22,0x1e40001e4000000000000000000000000000000000000000000000000)]),(0,[(22,0x1e41e41e41e41e41e40001e40000000001e40000000001e41e40001e4000000000)]),(0,[(17,0x1e41e41e4000000000000000000000000000000000000)]),(0,[(17,0x1e41e40000000000000000000000000000000000001e4)]),(0,[(17,0x1e41e40000000000000000000000000000000000001e4)]),(0,[(19,0x1e41e41e40000000000000000000000000001e40001e40001e4)]),(484,[]),(0,[(14,0x1e41e41e4000000000000000000000000)]),(484,[]),(484,[]),(484,[]),(0,[(12,0x1e41e41e41e41e41e40001e41e4000000000)]),(0,[(12,0x1e41e41e41e4000000000000000000000)]),(0,[(11,0x1e41e41e4000000000000000000000)]),(484,[]),(0,[(5,0x1e41e41e41e41e4)]),(0,[(5,0x1e41e41e41e41e4)]),(0,[(4,0x1e41e41e41e4)]),(0,[(4,0x1e41e41e41e4)]),(484,[]),(484,[]),(0,[(4,0x1e41e41e41e4)]),(484,[]),(484,[]),(484,[]),(484,[]),(484,[]),(484,[]),(484,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 584, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 584, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 584, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N11.H4 := by
  intro m hm
  change m ∈ ([1216, 1288, 1104, 2368] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1216
  · exact verified1288
  · exact verified1104
  · exact verified2368

end E19StarGroupc9540433b2d7N15

private theorem E19StarGroupc9540433b2d7N11.checked : E19StarGroupc9540433b2d7N10.H1 := E19StarGroupc9540433b2d7N11.main E19StarGroupc9540433b2d7N12.checked E19StarGroupc9540433b2d7N13.checked E19StarGroupc9540433b2d7N14.checked E19StarGroupc9540433b2d7N15.checked

namespace E19StarGroupc9540433b2d7N16

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 119,
skip 119,
finish [(62784715920388,[(20,0xe0036801b200f8403c084d400e8411402c9045c812e2411104585014220e104305098222c0916024300c3)]),(84157163251718,[(19,0x64017040d8109a80250816804528089205490164101110b884643022140d08258285c112a08450247)]),(89972191505799,[(19,0x7001310058208c08654026841140499401490164809208b8a024482220950a0284424208a04890121)]),(14982071562635,[(20,0xd000e4033080f8102a801d2012820724009044448322405110c88464300a104d04208122c04aa019700c2)]),(41931902229132,[(13,0x1820ca402d042a500b20488885c420a20850c008502c1402088f0420)]),(17916869062925,[(21,0x1c00bc400e100f01114806a10350422804d28029201c442a211310498600c28060a0704488216410a2025900c8)]),(31001646105491,[(10,0x320098404a40650432809914048845c2222084100c6)]),(108315620427796,[(13,0x18801c100e0212a0034047902145002221108848410c1416088300c4)]),(23734553590044,[(5,0x18080a0855011a180f0249)]),(82484135502494,[(2,0x228170246)]),(50843018158495,[(2,0x30101120b)]),(17688068626721,[(5,0x1c005d005d01228049140c)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(50909331471746,[(23,0x7002740118203c08660232a00d4809a044d01228053240a9041481122811108288234302e1417082182414111e08550120)]),(111887073772035,[(26,0x38001900ac4006102b0417820ac08554016840b40259401c9026410d140a89064482a2215104186054220e1055048282154092e025500ca)]),(45293042177028,[(8,0xc803e100e8411204b89044280a10430121)]),(54787819253127,[(9,0x18802a104501265005140489044422a11090244)]),(88225793772426,[(10,0x340078082a402d0222500514048882428060857024a)]),(101843758506379,[(12,0xd000e4033080f4804a101d020e24050c02841341082024d00c2)]),(35919451329164,[(6,0x32005204889014442e18010447)]),(70693452034317,[(9,0x18801c201e0222840d2801888544226088b00c8)]),(75154178343827,[(10,0x32009880ac082d0232809920468a05c282a111100c8)]),(55534767456276,[(2,0x301091208)]),(97035572752918,[(4,0xd0056100e808f0888)]),(23768896559388,[(5,0x140468882c301e104f00c3)]),(30632111182496,[(2,0x2110f0449)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 259,
skip 260,
finish [(109197937665281,[(16,0xc8026080f020f4406a0214a016481920818a054441221010c0a8412c122a0485012b)]),(57918793596290,[(21,0x1c009d006680232019880cc101e043301194109a044d0122410520448a044420a208d082182454111e08550120)]),(40968540226051,[(16,0xe000620030417820ac08554016880540259401c5032241710418441c120a049700ca)]),(67114472679430,[(15,0x68027200b5004a0114a022480b20808885c42321811082582254108a048b012b)]),(63583912406407,[(10,0x380098802a020490164809120888254221210450121)]),(249814387594,[(9,0x1c005c404e020aa00b4105a0444a00a220d024a)]),(57863293362571,[(17,0x1a001c8065400e88074103a041c90024103204b89064480a20970c028225c1082024d00c2)]),(81480064901772,[(14,0x3400d9002c40260812a00d40239402c81222405110b88414410a0a010247)]),(324708184333,[(17,0x1c00bc201e022282114045a0134a006480512088885442262093082c8281c0916025900c8)]),(106350923262478,[(14,0x34007900cc205e101f01074101a043c821a4081120a88824221a0885042b)]),(27124273133841,[(3,0x7002a180300c3)]),(22411175637907,[(5,0x18105a046422220a0100c8)]),(37397111947284,[(4,0xc20660212a0034400)]),(67225097420186,[(2,0x241030503)]),(33227210002847,[(2,0x301010c0b)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(110695351336322,[(23,0x700274019a008c8066080f0219808ca8035082682134089a0244820a4089140888414411a1417082182454111e08550120)]),(93579782128131,[(19,0x700031001820bc1056042a840b4104a022d0096501320868a064482e20830a0b8441c120a049700ca)]),(28236465882503,[(20,0xe0026200b04115009a10450226809340279401490122411110a88254280a110908228242c092204890121)]),(53026372520842,[(7,0x6800f010528029041c441a2109024a)]),(112193711616652,[(22,0x3400d9002c20260832a00d410aa044ca0164801204889014442e210510428502c2226104d0500822341082048d0123)]),(97081731100941,[(15,0x6200708078088a1035009a50032402888544226105905038224410a2025900c8)]),(18367908559121,[(9,0x1c00ad0056402f10154024920448122084d00c5)]),(75188539065235,[(5,0x18405c082d0132480100c8)]),(93613379474842,[(4,0xc2005012641030502)]),(24454739300767,[(4,0xc04054016241700c0)]),(17635717972261,[(2,0x38017050a)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 259,
skip 260,
skip 260,
finish [(74014640350465,[(18,0x320098203c083d2032880d410ba0214a016481920818a054420218150a058412c122a0485012b)]),(40326606503298,[(21,0x1c009d0066802320198203c0866023290134109a044d011e410520448a044420a208d0a0382454111e08550120)]),(5784168137219,[(15,0x620030417820ac0855100a820940259401c503220830a0a8441c120a049700ca)]),(33129560595460,[(11,0x6801b0807440094014812e208b0a088410c1116048b0121)]),(19440372860295,[(16,0xe0026200b04114089a020500a6500524048880c412a1411088484114121604810121)]),(59640588602250,[(8,0xd001e020a900b44079041c441210570240)]),(57862068756875,[(17,0x1a001c8066101f02054804a081d020e808520819025c412e18050826821040916024d00cb)]),(59417145094796,[(17,0x1a004c80160832900b280592004812222171082882143002140b082682804111a0841024c)]),(40012772704787,[(3,0x6202a21170420)]),(37946859077652,[(14,0x38003880ac0425021e808f40219405c82124103204b844241416088300c4)]),(23664268718614,[(10,0x3800fa00ac201e022e804d2403888244202140300c0)]),(67225098993050,[(3,0x6402680510443)]),(94102763512092,[(5,0x1c000c205c9022180f0882)]),(21564445364896,[(5,0x1900aa0134301e110f0422)]),(105596648194341,[(4,0xd005e022e18150888)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(66715154922882,[(23,0x700274019a008c806610330407810cc0465202684134109a044d01224105204488844420a208d0c0b8505c222210430120)]),(41518329594371,[(25,0x1c000c805620030815820bc1056042a840b40259401c821a2419120a88854410618150a0a8441c20aa0a15048282154092e025500ca)]),(59417153483404,[(21,0x1a006c80160832900b420ca0854a0164801204889014442e210510428502c209a0a010489821040932048d0123)]),(35509105111309,[(19,0x7002f10038403c105e022290034206a0845009a5003240290424481e221510898281c1122025900c8)]),(18292746739985,[(17,0x1a00ac8066402e820f4087a021d009250172406902444826180308248225c1092049300c5)]),(66126173864467,[(7,0x6202b020b4088a0264900209090420)]),(6072082674198,[(7,0x6022e810f40478500c1412048300c0)]),(23244633882010,[(8,0xc40060212809320418882c283208870423)]),(23734553598236,[(5,0x1810aa02349022110500c3)]),(92200232158371,[(2,0x3020b044b)]),(36600979563692,[(2,0x211170442)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 387,
skip 483,
skip 741,
skip 399,
skip 495,
skip 643,
skip 407,
skip 407,
skip 503,
skip 503,
skip 643,
skip 643]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N10.H2 := by
  intro m hm
  change m ∈ ([770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified770

end E19StarGroupc9540433b2d7N16

namespace E19StarGroupc9540433b2d7N17

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 483,
finish [(36945639031172,[(21,0x1c006d0036081b02138086a200508228059300b9045c812e241110478810c300e14110821824541116048b0121)]),(15110418008970,[(22,0x3800ba003c0836020a900b4407a082cc012500520839020480ae2415110488224410a20490a018415c092a024d0122)]),(63377394205203,[(19,0x700334003880ac102e041690194804a103d04328099300b9200c482e208d0a0a8411c1212048f0122)]),(61725452082586,[(22,0x340018800c104e021290114403a08450122805130019405c820640831205888144096141908298284c110e049900ca)]),(87981559587486,[(16,0xd004e040e84054102a023500a26013280a882344092180b088a8243c112e025700cb)]),(42046925345183,[(20,0xe005e8033100f820cc084e020288154204a084d012a4043120b8882c300e110f048b82144090a025300c0)]),(92455128813857,[(5,0x1c005a102c808e10550506)]),(91650476344483,[(11,0x5202a600328009200481024041110185054112e084b00c2)]),(107796451412005,[(9,0x18202c045c9012410720488814c22020a150429)]),(98649638765094,[(5,0x140209202c411e0a190428)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 399,
skip 495,
skip 1696,
skip 1696,
skip 407,
skip 503,
skip 503,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N10.H3 := by
  intro m hm
  change m ∈ ([1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1288

end E19StarGroupc9540433b2d7N17

namespace E19StarGroupc9540433b2d7N18

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 483,
finish [(108906186390016,[(18,0x380138806c1056042e84134041a015cc022500d20889025c808221050c06844141106024100c2)]),(35296371589508,[(26,0x3400d8206c084e022a90074403a1045020e808b402c9805c822e4097120888454420e208f0c0385044220e1043048a8241c1116048b0121)]),(13461150567306,[(16,0xe002e800f020d8082a402d101e500520839020480ae208910428812428061057024a)]),(23953472861197,[(17,0x1c006c400d201a880d4206a0444a0064045120888424412620530c038500c140e09090247)]),(66675934331411,[(17,0x1c00cc40560817020b4804a103d0232809924018905c422e208d102385054208e048f0122)]),(62277296668058,[(15,0x6800704138084a024d009e501720819020c4816204b0a0c8413c140e088700ca)]),(81011951272348,[(13,0x1a002c0815100a840d404698044820e40850a098285c1086048900c4)]),(35449889132959,[(6,0x380178807c1066020224170428)]),(91905372999969,[(2,0x2901500c7)]),(92200232158371,[(6,0x290154089940049002084b00c2)]),(110095852341540,[(3,0x5100a11090500)]),(36877146116133,[(3,0x4413211010429)]),(107409660977449,[(2,0x280432407)]),(97074065155244,[(4,0xc041490162045088b)]),(27672840379960,[(2,0x221110425)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 399,
skip 495,
skip 1696,
skip 1696,
skip 407,
skip 503,
skip 503,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 268,
skip 808,
skip 808,
skip 808,
skip 808,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 808,
skip 483,
finish [(35484521302659,[(17,0x1a00ac401e082f04158100a802d100a840b4105a020ca00e410d202985054120a024900ca)]),(41344215060868,[(18,0x3100d8208c084e022aa00f5003a20050822805930079025c422a18070a028410c120e088b0245)]),(15093221362570,[(14,0x3800ba003c04150416500520839020480ae220d10248603c2806090f024a)]),(19016409527309,[(13,0x1c006c400d081a8059280190214808a241110848601c28060a070484)]),(67222955695514,[(15,0x6800701095005a084501226003280b9040c809e240b11028812c14260887024c)]),(91280094470814,[(7,0x68026601310248602c282a105500cb)]),(67194186306208,[(19,0x7001b1005820ac0825401a820d4043a01348216408510858825c281e0a0904438214c108a048100c3)]),(92454858791201,[(6,0x3401742059400c4412085900c7)]),(91641863865507,[(8,0xc081e021ea00b420492004282a084b00c5)]),(21585164211748,[(2,0x280850c0c)]),(41275192627237,[(3,0x44822085300c3)]),(74087138483111,[(5,0x1c002c4066082e480f0241)]),(32091999181097,[(2,0x3800d3008)]),(108556107484208,[(2,0x2600b0427)])] [(0,[(23,0x0)]),(809,[]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x329)]),(0,[(20,0x329329000329)]),(0,[(20,0x329329000329)]),(809,[]),(0,[(18,0x329000329000329329329329329000000000000000329329329329)]),(0,[(19,0x329329329329)]),(809,[]),(809,[]),(809,[]),(809,[]),(809,[]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x329329)]),(0,[(10,0x329329329)]),(0,[(10,0x329000000329329329)]),(0,[(10,0x329329329329)]),(809,[]),(809,[]),(809,[]),(809,[]),(809,[]),(809,[]),(0,[]),(809,[]),(0,[]),(809,[]),(0,[]),(809,[])],
skip 399,
skip 495,
skip 1696,
skip 1696,
skip 407,
skip 503,
skip 503,
skip 808]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N10.H4 := by
  intro m hm
  change m ∈ ([1296, 1160] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1296
  · exact verified1160

end E19StarGroupc9540433b2d7N18

private theorem E19StarGroupc9540433b2d7N10.checked : E19StarGroupc9540433b2d7N0.H2 := E19StarGroupc9540433b2d7N10.main E19StarGroupc9540433b2d7N11.checked E19StarGroupc9540433b2d7N16.checked E19StarGroupc9540433b2d7N17.checked E19StarGroupc9540433b2d7N18.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupc9540433b2d7N19

private def H1 : Prop := ∀ m ∈ [832], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([832, 1096, 1184] : List Nat).all (fun m => (([832] : List Nat).contains m || (([1096] : List Nat).contains m || ([1184] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19StarGroupc9540433b2d7N0.H3 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([832, 1096, 1184] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19StarGroupc9540433b2d7N19

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupc9540433b2d7N20

private def H1 : Prop := ∀ m ∈ [3328, 1184, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 832] ++ [m])

private def H2 : Prop := ∀ m ∈ [1096, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 832] ++ [m])

private def H3 : Prop := ∀ m ∈ [1160, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 832] ++ [m])

private def H4 : Prop := ∀ m ∈ [1216, 1104, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 832] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1096, 1104, 1160, 1184, 1216, 1282, 1288, 1296, 1312, 3328] : List Nat).all (fun m => (([3328, 1184, 1312] : List Nat).contains m || (([1096, 1288] : List Nat).contains m || (([1160, 1282] : List Nat).contains m || ([1216, 1104, 1296] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupc9540433b2d7N19.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([832] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 148, 560, 832] [1096, 1104, 1160, 1184, 1216, 1282, 1288, 1296, 1312, 3328] [8, 8, 8, 120, 120, 0, 0, 265, 0, 0, 0, 0, 937, 0, 0, 0, 384, 384, 384, 480, 1667, 388, 388, 484, 400, 1697, 408, 408, 504, 504, 1705, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupc9540433b2d7N20

namespace E19StarGroupc9540433b2d7N21

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21325055331841,[(16,0xd000e102b04078107a4065042e804d28019020c4412210110298502c20960915042a)]),(19903207234564,[(24,0xd0036201b08078206c084e022a88014208a041d010e8059402394014812e2411108a8823c28221043048a8222c0916024300c3)]),(111625601527958,[(18,0x340158403c1036041281014047a0134811a404b120188404410a180d0a01844441202024900c0)]),(86072761069721,[(20,0xd0056082b0105480ca102d012a804b28019025c812a240911048841c302a140d050782244092a025500c3)]),(88639838280092,[(13,0x18080a2015081a81074046901444826220b0c078222410ae048900c4)]),(76436653941406,[(9,0x18083a1015040a81174046882344092180b088a)]),(3564051927455,[(17,0x18807c205e08330213440aa084d012a41012021890244416204b0c0382144090a025300c0)]),(29261029380768,[(6,0x2820d104b8443c110e08450240)]),(93004884627745,[(6,0x2840b40239042441221415082a)]),(13888584911140,[(8,0xa2015020a404b104888124221210590500)]),(72225255332137,[(4,0x9042c40860a0f044c)]),(81574748128170,[(2,0x2220f0886)]),(28904344003756,[(2,0x31017050a)]),(82260067582254,[(2,0x290172028)]),(65024645237552,[(2,0x290071049)]),(62960299647409,[(2,0x290072087)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 832, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 832, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(109197937665281,[(19,0x6401304078107a2055010a804d28059040c81324059110488404410a1815082582454110a08590242)]),(37459021847556,[(18,0x3400d9007c201e081b02135003a200500b25017204b8903c411e11050821824541116048b0121)]),(64915449423878,[(8,0xd004d4012808b20809022c423218110422)]),(5822266323213,[(20,0xe005e200708078088a08450116805928018904442122093102984164140e09090448821440916025900c8)]),(107465484049806,[(20,0xc8066200f080f8203c08250406810f40429402c821a4081120a888244132205908858412c141208850124)]),(38015587467796,[(17,0x1c00cc405620070801808ca800d1002810f20819025c80ae2411102886054140208810121)]),(88605206421788,[(9,0x1c000c0855100a405111058603c220a085700c3)]),(31028186747295,[(12,0xd0066403304198080a802d0426404311058812c302e0a1700cb)]),(39774032958112,[(5,0x14106a042c482e08450240)]),(14608012418337,[(2,0x2240100c7)]),(84265916930340,[(2,0x340074082)]),(55945196624807,[(2,0x301150423)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 832, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 832, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21238082217217,[(18,0x320098203c083d20328815410ba0134a0164103204c88404409218150a058412c143209150442)]),(39694416534532,[(21,0x1a006c8036201b08078206c084d100281074043a0165008e5005204b8823c28221043048a8222c0916024300c3)]),(20222116146567,[(15,0x700131005840cc1045040681134040a014ca00a2215104a84424208a090d0240)]),(3037364898324,[(26,0x38019c001c4056100304038101c0465101e82034084a023d0086501520849040c812e4047108488214408e1815088482804110204850121)]),(23664671306262,[(12,0xe003e802b080720469012c441221010c068500c2222090100c0)]),(67225098927514,[(16,0xd000e402708018084a405c820640832027888144096141708278281c110e049500ca)]),(88605205373212,[(11,0x7000302154402a02348112220b10828441410ae048900c3)]),(20464933737120,[(10,0x320158807c10550412810b104b8503c221e084500c3)]),(32201003769121,[(5,0x1a00ba4055041a20910126)]),(3586466841763,[(3,0x5202a50010425)]),(48798371044263,[(3,0x6022a410b0423)]),(35570027923529,[(2,0x340030424)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 832, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 832, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N20.H1 := by
  intro m hm
  change m ∈ ([3328, 1184, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified1184
  · exact verified1312

end E19StarGroupc9540433b2d7N21

namespace E19StarGroupc9540433b2d7N22

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72643393936388,[(21,0x1c006d0036401f08078206c084e021aa0074109a0164812e241110878823c2822110508218284c1116048b0121)]),(82506964903942,[(20,0xd004e4027200b8206c084d4012840b410ba0114a02241012045884643022140d082582254111608450247)]),(20115892318477,[(21,0x1c00bc400e100f01114806a1035042250051208888544226209310298600c28060a0704488216410a2025900c8)]),(29017673204243,[(17,0x19005c4056081f020b4804a103d08128099280a90234481e21110c0a850242212048f0122)]),(97057145868822,[(17,0x1c007d0056402f08078206a40450412808f40269012c482620850a01844441412048300c0)]),(48643994902943,[(13,0x1a00cc403e083302138080a8055010a40431105884044096180700c0)]),(29260942873248,[(7,0x6200a804d204288144221e08450240)]),(76181500140833,[(16,0xe002d202a840120849020c808e2401110488114222a1047050c822640902024d00c7)]),(49081544841508,[(5,0x18803c201d400a410f1048)]),(20760824437671,[(2,0x280830423)]),(64016946987946,[(2,0x280830824)]),(20686879555886,[(2,0x280411107)]),(15144635419695,[(2,0x2808f208a)]),(27700970622132,[(2,0x2410f110b)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 832, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 832, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72680293831684,[(20,0xc8036201b08078109a2005010e8059402394014822e409710478810c280a1043048a8222c0916024300c3)]),(29018164604295,[(20,0xe0026200b08198208c0465082282034049a014ca02e4117120888854412a1405088484114121a04890124)]),(23414452367629,[(18,0x380178801c201e0222900d4206a0844a006240f10458814c28060a0704848224410a2025900c5)]),(2325105650190,[(10,0x320198083a103d04064081120a8886440b2110d0442)]),(97057147957782,[(18,0x3800fa00ac201e082f040d4808a023d009a408d20258904c410a180d0a0184444120e048300c0)]),(61830657809818,[(15,0x6800701014403a0144820640831205888144096110908278284c110e049900ca)]),(110216646267295,[(15,0x68033100f820cc084e020288154204a084c8086240911058812c300e110f0129)]),(20464933735072,[(13,0x1900ac1055041a80874026902148086180f08878221c10a208450240)]),(75962454397217,[(4,0xc085d202a41091104)]),(3030259489703,[(8,0xc801604030115480ca022480a60a150423)]),(80896431787432,[(5,0x1a004c105482120a010421)]),(107236744173865,[(2,0x2410b0c0b)]),(82259530711342,[(2,0x2220f0428)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 832, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 832, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N20.H2 := by
  intro m hm
  change m ∈ ([1096, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1096
  · exact verified1288

end E19StarGroupc9540433b2d7N22

namespace E19StarGroupc9540433b2d7N23

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(849961650691,[(21,0x1a00ac401e082f04158100a2015081682094041a012ca00e410d20298905c44122099102a850541412090500ca)]),(72645944056836,[(23,0x7001b400d9007c201e0426a0074400a0164a02e5007208b9025c810e404712088823c280e1043048a8222c091604870121)]),(23414452367629,[(18,0x380178801c201e0222840d4108a0164a006210910498814c2806105905038224410a2025900c8)]),(3037373811220,[(24,0xe0066202b10038400c100e040701195007a800d101e808f20819021480ae2109102886054280610470821828041102024b0121)]),(14868574089750,[(7,0x6802aa013120988404301a048300c0)]),(88606278564124,[(13,0x1840bc08560202840d4046902244816220b0c078285c10ae049300c3)]),(57440088134047,[(12,0xe005e803320198807c04050426809511058812c300e048500c0)]),(29261029380768,[(10,0x32015820aa805d041a804d20428821c301e08870422)]),(75962184374561,[(5,0x1a00b9042444121047042c)]),(56457491711139,[(4,0xc800d08122203044b)]),(55945196624807,[(2,0x3200d050a)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 832, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 832, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3300847592705,[(22,0x320098203c083d2032821740429402c82324099202c89024410a18150a058412c142a0915044c821640932025900cc)]),(68364221037954,[(20,0xe004e80230407810cc0465202688154109a024481124043110888414411a141708888410c122a088f0120)]),(36020176160131,[(20,0xe0006802b20158800c0825100a840b280a9043480a62417120a8885441321807082a82824120a025500ca)]),(28699301829636,[(19,0x6801b200f8403c1036042688014208a0454a00a409712088822c2822110708218222c0916024300c3)]),(29018158312839,[(10,0x380198802c20650406811340499405c442a11090244)]),(2523756605709,[(15,0x7002f10038403c0445201a840d40849400c481e221510898281c1122085100c8)]),(968945863442,[(11,0x6201f010948079042c8122405108848225c10ae084b0241)]),(67234277982739,[(4,0xc202c822221170247)]),(6072082608662,[(9,0x1a00ac201e022e810f40479012c301a084d00c0)]),(77276668047513,[(2,0x221070c0a)]),(14447257062555,[(2,0x340051103)]),(40276865124644,[(2,0x211090500)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 832, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 832, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N20.H3 := by
  intro m hm
  change m ∈ ([1160, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1160
  · exact verified1282

end E19StarGroupc9540433b2d7N23

namespace E19StarGroupc9540433b2d7N24

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72679766940676,[(20,0xd0036401f08078206c084d400e8213402c94014812e241110478441c20860a13048a8222c0916024300c3)]),(38749934783370,[(24,0xe002e800f20138409c0836020aa00b420aa082ca00a410720409015c4412210910448821440921403082b82444092a024d0122)]),(102579289239821,[(18,0x310038403c105e0222840d4108a0164a006241110848824c40a60a0704848224410a2025900c8)]),(40281912229009,[(17,0x1900bc4056040aa00f4102a021ca02e410b20438886442321413050282234109a024500c3)]),(48800259179411,[(17,0x19004c40560813020b4207a044501325015204689024412e2049088882424111a08470122)]),(49633990622618,[(15,0x6800710018400c04250126804f20819013c4816220508848413c140e0887024c)]),(22255716045215,[(5,0x1c00bc10648086220b00c0)]),(29260945494688,[(10,0x38015a00aa80150216804d20218503c221e08450240)]),(93053423683876,[(4,0xc201d020a104b0500)]),(100058387948582,[(3,0x700020a190444)]),(11964731513767,[(4,0xe0016022a240d0423)]),(45893281518387,[(2,0x304032080)]),(37005787405880,[(2,0x281151107)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 832, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 832, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(45514986634626,[(20,0xe004e802308198203c0465401a901340489022444222111104688144302e141708888410c122a088f0120)]),(46394567072772,[(20,0xc803e101b08078109a801d0822805928029045c810e404712088823c28221407082182454091604870121)]),(55071501233543,[(19,0x7001340198802c20660822a0134208a044d01268053280b88854412a1805088484114092204890124)]),(76191010173197,[(15,0x7002f10038403c105e0222900342069400c482221091029824241116025900c8)]),(66126207418899,[(18,0x3200b880ac103e0416a0094804a10650222809920468903c442e2117104b86054282a08470247)]),(6325995297302,[(14,0x3800fa00ac405e081a90114087a023d009a4101202a8904c4202111100c0)]),(22255716057503,[(14,0x34019900cc084e0202a00b404aa01448086241711058812c300e048500c0)]),(29532599554720,[(10,0x38015a00ac80550216804d202188144221e08930422)]),(67142475323681,[(6,0x3021720848411c1132085900c7)]),(21281732101283,[(2,0x250010425)]),(11896012037031,[(4,0xc04542832084700c5)]),(44015932873001,[(4,0x9042c441220490c02)]),(63364107764650,[(2,0x302150886)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 832, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 832, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21066283525377,[(16,0xc8026080f020f4805a01348206409912038840440921815082582854122a08850242)]),(2311021190148,[(23,0x6801b200d8806c201e081b02134208a041d01168087402ca011ca00a409712088823c28221043048a8222c0916024300c3)]),(28957898845575,[(20,0xe0026803310058208a204d0822810d40499405c422a2095102785014221210450486812440912024f0124)]),(83829894744970,[(20,0xe002e800f08138106c04152016880f40889041c81024057108488224410a20490a018415c092a024d0122)]),(102579289567501,[(18,0x380118801c201e0222900d4408a10350222809128018903c4212209310298500c140e085100c8)]),(81031437999249,[(11,0x6802b20178102a105d021e8087208590244300608490122)]),(40493809041939,[(7,0x6202b040f208888234302a08470247)]),(4045258373654,[(15,0x7001f4015900bc201e081a840f4047a012c811a4055120984444141a090d00c0)]),(24500109914265,[(6,0x3800b8082a012c302a089100c3)]),(39847902089631,[(8,0xc8066201f0101440aa02548086180700c0)]),(20462769486496,[(5,0x1c00a9010c110e084500c3)]),(75469823908132,[(2,0x302150884)]),(2516064937132,[(2,0x211170442)]),(20618696950062,[(3,0x6022e11130421)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 832, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 832, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 832, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N20.H4 := by
  intro m hm
  change m ∈ ([1216, 1104, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1216
  · exact verified1104
  · exact verified1296

end E19StarGroupc9540433b2d7N24

private theorem E19StarGroupc9540433b2d7N20.checked : E19StarGroupc9540433b2d7N19.H1 := E19StarGroupc9540433b2d7N20.main E19StarGroupc9540433b2d7N21.checked E19StarGroupc9540433b2d7N22.checked E19StarGroupc9540433b2d7N23.checked E19StarGroupc9540433b2d7N24.checked

namespace E19StarGroupc9540433b2d7N25

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 264,
finish [(94294434743683,[(20,0xe0006802b1001840ac08254016808340259401c902a410d20298a06448322083102c88154220e0a1500c1)]),(67674292135942,[(18,0x380139005c1036042f01134104a0225008a5011240590404502a21190c088412c112a08450245)]),(99205877599114,[(20,0xe002e800f10138209c0836020a820b404098024a00a410720409015c441a2085102481254049a024500c0)]),(6921618037773,[(16,0xd001620070807410692014810a2411110a8844c412620530c0184164108e048b012c)]),(2810046716430,[(16,0xd001e403310078407c101d403282093000902044412205908868412c110a0857024a)]),(27156450262161,[(17,0x1a00ac805d0092601924089024480922419110c88464301a1049050282234109a024500c3)]),(19456774013843,[(3,0x4501211110122)]),(41863877935636,[(6,0x3040350019025c50020a010125)]),(67775926705562,[(5,0x18084a802c48160a13024c)]),(13763719406238,[(4,0xc045d4012208d0c05)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(6050029288705,[(19,0x7001f20098203a4065010a600328059205482064043140488824302a140b082582854090a025900cc)]),(92095269110275,[(17,0x1c000d005620030417810aa102d04128083280a9043480a62819120c8820c300e049700c1)]),(110923315554310,[(17,0x19005c10360426840b410b98004a022480b20808900c4406140d08258285c112a08450247)]),(32247839436167,[(15,0x7003310058208c08650822820340499802490162411104a85014221210450124)]),(688420401547,[(19,0x7001f4003900cc203e040a90094203a081c90024111120288864423218050826821340916025500c2)]),(12138117832204,[(20,0xe0026801b20058805c202520168419410aa023c8122404712028885c420a20850c008502c140208410126)]),(1424218960909,[(5,0x18403c105ca00640851089)]),(55023543376400,[(16,0xc2016021a9015420ca025cc0125009202a8a02c4416208b0a098414c141e04950127)]),(4714157443858,[(14,0x320158807c20560417010948079205c8122405108848225c10960483012c)]),(54582014804499,[(3,0x4811a2809082a)]),(76166292582934,[(4,0xd0054501a11110504)]),(20606448394655,[(4,0xc0405042624090c03)]),(33109234094752,[(4,0xe0054c02e110f0443)]),(38086428563748,[(2,0x3400f0444)]),(32987641783334,[(4,0x8883c422a11150444)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 936,
finish [(100799805801858,[(20,0xe004e803340118203c0866023290134203a0244c01248092084902245022208d0c0b8505c282210430120)]),(3960817095684,[(21,0x19006c4036100f02134208a022d010e805940239803c822e409712088823c280a104305098222c0916024300c3)]),(106912634045957,[(21,0x1a002c800e040a900d420aa0144c016500d20408a00c422a20830c0a8441c209a0a09044a8120404ae025500c3)]),(5004276901894,[(16,0xc802e081b02134205a0225008a5011240590404502a2119104786044281a08450247)]),(32256433565063,[(13,0x1c004c40160822841140499405c90164117102785014221204910244)]),(22323507605773,[(14,0x38017900bc400e100f0211480694014900a241110898814c30060a07042c)]),(80969580839443,[(4,0xc4054501224170884)]),(3014295896479,[(17,0x1c00bd00664033100f820cc084e0202808540289010c500e240910258601c140e085100c0)]),(19363190749856,[(12,0xe0056082a601720429010c412e20510a078224c10a608450240)]),(62768314863905,[(3,0x5202a84012023)]),(73270800652580,[(2,0x2404b0884)]),(19447613530409,[(5,0x1240790144422e089900cc)]),(4715088422060,[(7,0x70013081580829012c222e049900c0)]),(27016746379693,[(2,0x301090442)]),(21786391216430,[(4,0xc045ca0261113042b)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(76762345684225,[(19,0x7001f20098203a4065010a804d2805920648206280911048840440a618150a058412c090a025900cc)]),(4991386462214,[(16,0xc802e081b02134045a0114a022480b208088464408a18110a068412c142e08950245)]),(23451797269895,[(16,0xe0026200b0411810ca080d0102600928029202c822e2095102a84424208a04810124)]),(53043611110282,[(19,0x7001740078106c04152016820b30049020450122209108488224410a20490a018415c0902024d0122)]),(10220312310797,[(20,0xe005e800b10038403a40350422808b280190214808a2811110a88444412620530c018281c10b2048b012c)]),(37263993635347,[(9,0x19005a4065040a600324048602422120a090122)]),(6885655300628,[(17,0x1c001c4056100304038101a40550406804320819025c808e2811104284424140208810121)]),(23389734449686,[(14,0x34015900bc201d2022820940269201c811a404b11048500c22220a0900c0)]),(27248889049241,[(11,0x6041f0105404ba012ca00622090c0a8283c1122025500c3)]),(67773780794778,[(8,0xd000e1003010940289800c809e10530443)]),(89154961187100,[(5,0x1810a9802c221e085700c3)]),(106918111390111,[(4,0xc403e0202085100c0)]),(19365069787808,[(5,0x1900bc10548216140f0422)]),(53064611105201,[(2,0x301152404)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 1568,
skip 483,
finish [(39145191805316,[(20,0xc4036042701155003a10450426805930079045c812e211510478601c280a110708218284c1116048b0121)]),(58145901684742,[(11,0x54012501124058880c411618110a068412c142e08950247)]),(10220287144973,[(15,0x7001b40054806a103504225011208490214808a241110498601c28060a07012c)]),(36881601601680,[(10,0x38017a006a025ca01240550a098414c141e04950127)]),(39247987966867,[(19,0x700334003880ac102e04168419410ca0265008e601724018903c412e20470a0a84444208e024500c6)]),(21548141552028,[(3,0x4808620430244)]),(92929495966366,[(10,0x340135004a0234a02a410f2029881243016088d00cb)]),(63345803334304,[(3,0x5400a40430887)]),(88351941476387,[(7,0x70026901530018880c1122084b00c2)]),(47982033312036,[(2,0x20a0100c9)]),(37976657743909,[(2,0x22411044c)]),(98971803159078,[(5,0x148009202c441211150246)])] [(0,[(23,0x0)]),(0,[(22,0x1ec000000000000000000000000000000000000000000000000000000)]),(0,[(22,0x1ec)]),(492,[]),(0,[(22,0x1ec0001ec000000000000000000000000000000000000000000000000)]),(0,[(22,0x1ec1ec1ec1ec1ec1ec1ec1ec0001ec0000000000000001ec1ec0001ec000000000)]),(0,[(17,0x1ec1ec1ec000000000000000000000000000000000000)]),(0,[(17,0x1ec1ec0000000000000000000000000000000000001ec)]),(0,[(17,0x1ec1ec0000000000000000000000000000000000001ec)]),(0,[(19,0x1ec1ec1ec0000000000000000000000000001ec0001ec0001ec)]),(492,[]),(0,[(14,0x1ec1ec1ec000000000000000000000000)]),(492,[]),(492,[]),(492,[]),(0,[(10,0x1ec1ec1ec1ec000000000000000)]),(0,[(10,0x1ec1ec1ec1ec0000000000001ec)]),(0,[(10,0x1ec1ec1ec1ec0000000000000001ec)]),(0,[(11,0x1ec1ec1ec1ec1ec0000001ec0000001ec)]),(0,[(9,0x1ec1ec1ec1ec0001ec1ec0001ec)]),(0,[(10,0x1ec1ec1ec1ec1ec0001ec1ec0001ec)]),(492,[]),(0,[(5,0x1ec1ec1ec1ec)]),(492,[]),(492,[]),(492,[]),(492,[]),(492,[]),(492,[]),(492,[]),(492,[]),(492,[]),(492,[])],
skip 399,
skip 495,
skip 1696,
finish [(40175767234566,[(16,0xc10360426840b410ba0114a022480b208088464411618110a068412c112a08450247)]),(11210099759884,[(21,0x18805c20060812a0155006a402d042a480120489011c480a2217108288214301a140b08868280410820499012b)]),(10220312506637,[(22,0x38017880bc201e082f01114801a10350422500524039022c4822221510898824c40a60a0704488216410a2025900c8)]),(1692934484112,[(20,0xc4036100b040d808aa405508328217404b9042480aa280b120c8882c4206208b0a098414c141e04950127)]),(107357876683283,[(10,0x302055004a4025081e809920468a024482e18090884)]),(23350829482901,[(12,0xe0026101b010740209204c821a2403088784134140a088d0241)]),(23939611669014,[(10,0x3800f4104a023d009a501524039012c501a111100c0)]),(100712978751900,[(7,0x7001b02158080a023480861413042b)]),(3014337847711,[(7,0x7002f021340428905c4096180700c0)]),(75116350348577,[(12,0xa80150092500320849020c808e2045088a8411c1132048100c7)]),(72583524092454,[(5,0x18801a01044412140900c9)]),(71888115129255,[(2,0x301155004)]),(26972395346217,[(2,0x220490a02)]),(54221959037230,[(2,0x280411401)]),(61607443108409,[(2,0x301170c03)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 407,
skip 503,
skip 1704,
finish [(92003704391042,[(21,0x1a00cd0046080f0201808ca404d080e82134048980249012410920449010c5022208d0c0b8505c282210430120)]),(103621104044938,[(23,0x6800f020d8082a402d082a820b300494014820e4081202b8a0244412210910448812428061057044081254049a024500c0)]),(10220311983117,[(19,0x6800b10178403c105d201a840d41089400c810a40451207888544226209310298601c140e0859012c)]),(12688050729872,[(17,0x1a004c4036100b040d808aa025d008e60092404904245016220b10458504c20a6049500c1)]),(54641146102675,[(13,0x18400c082d081e8219404c9805c50122417108b8825c2222024500c6)]),(111350748557462,[(13,0x1a00ac10360412808f40269201c811a404b12018500c22220a0900c0)]),(91916885205404,[(8,0xc04050112600b24088841c142e08570244)]),(75337276367518,[(7,0x6020e808d280a881243016048d00cb)]),(6312830773663,[(7,0x6042701192080890241426085100c0)]),(31135883140385,[(14,0x3100940249400c81062401110488414408a1819088a8411c143208990240)]),(90175710136870,[(5,0x1820185024222a08910428)]),(33191510448425,[(2,0x2480f1024)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N19.H2 := by
  intro m hm
  change m ∈ ([1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1096

end E19StarGroupc9540433b2d7N25

namespace E19StarGroupc9540433b2d7N26

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 268,
skip 936,
finish [(94904286493953,[(17,0x1c007c8026080e880d410ba0215009a500b240c9040c4412181508858412c090a025900cc)]),(12930574288259,[(17,0x1c000d0056200304158104a20150096500720869014c50322419104c88144220e090500ca)]),(74329292837892,[(22,0x3200d8806c201e081b02138086a2005010e805940239803ca02e4117204b8823c40861043048a8222c0916024300c3)]),(3903288879110,[(15,0x64017040d810ba08250112501124058a05430221111082582454112a08450245)]),(26758875393415,[(9,0x18802c04650406600924058825440aa110d0124)]),(17906158613517,[(21,0x1c00bd001620070807820ba0845011680592801901144822221510458814c300e10590503824440916025900c5)]),(6722759469582,[(11,0x6200f010741019043481022817120a88824411e0885042b)]),(10869265283345,[(11,0x7002b4015900b98044901a409120248600c141a088d00c3)]),(102004946383382,[(3,0x6100e408d0888)]),(64029641743770,[(3,0x6020241030509)]),(569579872926,[(3,0x6022e40530c05)]),(107227382059423,[(5,0x1c00bd0064c006085100c0)]),(27187733136422,[(4,0x8a03c222a0a19012b)]),(22716688217656,[(2,0x248091208)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(94732487812353,[(14,0x320098203c083d101a808540269205482062407108086054209609150242)]),(65065543683458,[(19,0x700274019a008c4066080f0219808ca2055012280533004902245022208d082182454111e024100c7)]),(56911039399299,[(18,0x38001a00ac4006082b02094402a012ca00e410d20298a06448322083102c88154220e090500ca)]),(3992603104260,[(15,0x6801b200f8403a022d00b2600f280b9045c812e241110478410c1116048b0121)]),(3903288879110,[(17,0x19005c1036042e808940229404490164101140a88464411e1811082582854112a08450245)]),(26750284934535,[(18,0x380098802c10460432810d404998024a02e480b120888454412a2055088684424208a04890124)]),(70618558565258,[(8,0xe002e800f010520409015c42122049024a)]),(97070995813389,[(13,0x1a002c400e100e8111404598014808a241110898814c300e0a07012c)]),(29562747632785,[(12,0xc8066402f1015408b98044901a409120248600c112e084d00c5)]),(80419826008595,[(2,0x3800b0c00)]),(2487608855060,[(6,0x3011940879405c502220510440)]),(22736958140950,[(5,0x1900bc201c811a111100c0)]),(110271898592408,[(7,0x6022e408112038604c221e0a150426)]),(62277296655770,[(2,0x20a0700ca)]),(29711812301215,[(3,0x7002f40190428)]),(19980684573344,[(4,0xe005422160a130443)]),(21310579301287,[(2,0x301152407)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(20138569540865,[(16,0xc8026080f020f410ba0265009a500b240c9040c442e2101102486054209609150242)]),(65065770040706,[(21,0x1c009d0046203308198203c08660232821340489802481124043110888444411a20510c0b84444208609150120)]),(67356414018947,[(19,0x7000340158800c20560412820940259804ca00e481520298906441062059102a8441c1412090500ca)]),(39176975193092,[(18,0x3400d9007c201e081b02134109a0164c01e5017208b9025c4822208f08218284c1116048b0121)]),(35509104587789,[(14,0x38017a002c400d01164805208490114481e221510898601c140e048b012c)]),(72236427000977,[(20,0xe0056802b2017880ac0815040a808f300c9405c81224049120c8886442321803082482234109a024500c3)]),(62827639964179,[(13,0x1880ac202e0817020b40889805c482e208d102386004208e048f0122)]),(27248888983705,[(6,0x30105402589024141e0891024a)]),(21595364867482,[(16,0xd000e402708018084a04250126501720419013c4416204b08848281c110e049900ca)]),(23184259326236,[(5,0x12408844141086048900c3)]),(46371018838688,[(3,0x6082a20970422)]),(645105260833,[(2,0x24109042c)]),(92749962806435,[(2,0x281050425)]),(98958876320806,[(2,0x3040300c9)]),(39899460510892,[(3,0x6020a81012405)]),(27855715795246,[(2,0x301170421)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 1666,
skip 387,
skip 1568,
skip 483,
finish [(24535542325889,[(17,0x18203c083d101a808540269402c90324103110488404413220590c0582454112a08550242)]),(37510427230596,[(20,0xd0036081b0213808aa801d10028059300b9045c481e211510478601c220e1043048a8241c1116048b0121)]),(56679847012358,[(17,0x1c005c102d401682094044940449016410112058846441161811082582454112a08450245)]),(9045907409802,[(20,0xe002e800f10138209c0836020a820b408894014820e4081202b888344212208510248415c092a024d0122)]),(17906161529869,[(16,0xe00362006880d4045a0164a0064045120888424412620530c038281c1212048b012c)]),(65575829978522,[(19,0x6800710018209c04254016809340289405c8206408320278902c440a204b08848414c140e088700ca)]),(63963297157792,[(13,0x1c006c4015041a810b204390214482e110b05048242c110e08530422)]),(88606605777185,[(7,0x7001740178106a083410b2024d00c7)]),(88799691802659,[(10,0x380135005a0244c006480110218605c142e084b00c2)]),(22684675839524,[(2,0x2408f0c0c)]),(41240832888869,[(6,0x301174408a082cc006085300c3)]),(74087138483111,[(7,0x62033011540859203c482e208d0c0c)]),(27145312147753,[(2,0x2480f0121)]),(98173596130476,[(2,0x281013005)]),(31512513355320,[(2,0x2880b2044)]),(13229977440825,[(5,0x1880a9804c900e11190821)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 399,
skip 495,
skip 1696,
finish [(39076926171142,[(20,0xe002e081b040b8109a802d0116804528089202c8202281512058846441161811082582454112a08450245)]),(44230279498634,[(19,0x6202704138106c04150416811128029041c810240571404888344212208510248415c092a024d0122)]),(5162715570956,[(18,0x3100b8204c0425401a8215240890244480a22171082882143002110d050082434108204990123)]),(9120801206541,[(22,0x38017880bc201e022282114045a0164a00a4805204589044442a211310498814c20b20a070488822440916025900c8)]),(50703221434894,[(11,0x6101f01074101a0214821a4053140c8905440b2110d0442)]),(108465930469907,[(10,0x3080b8207c081540128119120b8811c3002104700c8)]),(55058017468948,[(20,0xe0066200704038101c04654006880140879405c82064097202b890444416210910288410c140208810121)]),(22233180111765,[(5,0x1c004a010480a618050887)]),(22840057803286,[(5,0x140809201c8096280d00c0)]),(53602404151449,[(5,0x18107a8025041e111900c3)]),(28778919301792,[(2,0x2810b0422)]),(71267220987169,[(4,0x9011c121e085900c7)]),(35749851014182,[(4,0xa2024222a048d00c9)]),(100675588209459,[(2,0x288051049)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 407,
skip 407,
skip 503,
skip 2188]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N19.H3 := by
  intro m hm
  change m ∈ ([1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1184

end E19StarGroupc9540433b2d7N26

private theorem E19StarGroupc9540433b2d7N19.checked : E19StarGroupc9540433b2d7N0.H3 := E19StarGroupc9540433b2d7N19.main E19StarGroupc9540433b2d7N20.checked E19StarGroupc9540433b2d7N25.checked E19StarGroupc9540433b2d7N26.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupc9540433b2d7N27

private def H1 : Prop := ∀ m ∈ [776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [1282, 2368, 2816, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 1104, 648, 1282, 2368, 2816, 3328] : List Nat).all (fun m => (([776] : List Nat).contains m || (([1104] : List Nat).contains m || (([648] : List Nat).contains m || ([1282, 2368, 2816, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupc9540433b2d7N0.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([776, 1104, 648, 1282, 2368, 2816, 3328] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupc9540433b2d7N27

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupc9540433b2d7N28

private def H1 : Prop := ∀ m ∈ [1216, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 776] ++ [m])

private def H2 : Prop := ∀ m ∈ [1344, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 776] ++ [m])

private def H3 : Prop := ∀ m ∈ [2368, 1160, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 776] ++ [m])

private def H4 : Prop := ∀ m ∈ [1096, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 776] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1096, 1104, 1160, 1184, 1216, 1296, 1312, 1344, 2368] : List Nat).all (fun m => (([1216, 1184] : List Nat).contains m || (([1344, 1296] : List Nat).contains m || (([2368, 1160, 1312] : List Nat).contains m || ([1096, 1104] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupc9540433b2d7N27.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([776] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 148, 560, 776] [1096, 1104, 1160, 1184, 1216, 1296, 1312, 1344, 2368] [8, 8, 8, 120, 120, 0, 0, 265, 0, 0, 0, 269, 937, 0, 0, 0, 384, 384, 384, 480, 1667, 388, 484, 0, 496, 1697, 408, 408, 504, 504, 1705, 1705] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupc9540433b2d7N28

namespace E19StarGroupc9540433b2d7N29

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92480002064899,[(20,0xe0006802b1001820bc1056042a820940459404c80a62819120b8820c40b220550a0b8441c120a049700ca)]),(28236545557895,[(25,0x1c004c8066200b0411808ca804d082282034089a024d009e5005240490204502a2809110a88254280a110908228242c092204890124)]),(98732071760909,[(19,0x6800b10038403a103504228059280192014810a404512088885441162053082c8281c108e025900c5)]),(20398335105550,[(12,0xd001e403310078407c101d40322415110488164221a104b044b)]),(18909074962705,[(15,0x7002b20178209a103d042e808740249405c902240490a0982234109a04930124)]),(46884736565779,[(9,0x18105a8025081e811920468905c408e10470446)]),(67381063430297,[(14,0x3800b8202c083e020aa0094083a012c902224090a06828441122049500c3)]),(154975004058,[(10,0x320138084a802d0126404f102584424140a024f00ca)]),(22255716045215,[(9,0x1840cc084e0202a00b404a9201c221e08510242)]),(88651082209572,[(3,0x6801e81052025)]),(35947023771048,[(2,0x3080d0a05)]),(68414989304746,[(3,0x6101a81030426)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 776, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 776, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(93530031170817,[(19,0x6401304078107a8035101a8219408ca0215009a500b240c8902440921119082c828540932025900c2)]),(39937479639555,[(16,0xe0006200304175005a2014a00e4053140c8905c41062055088382414092e025100ca)]),(66014961051654,[(16,0xd004e4017040d8109a80250116804520478a0543022104b048a82254108a048b00c7)]),(63592498146695,[(17,0x1c004c40160232a0134409a080d0126500524059202450122095102a84424208a04810124)]),(2999130327946,[(19,0x7001740078809c0836020a820b4088a012ca00a4081202b8a024482a220d10428812420ae04950122)]),(73552850098702,[(16,0xd001e200f08178407c101d40328203404290204482a2209104788164221a104b0442)]),(27911695513873,[(14,0x38015a00ac805e202a821740479405c8122404912098600c141a088d0124)]),(46944295682963,[(8,0xc202d040a8119104b8811c3002090900c6)]),(85512263938582,[(7,0x6100e810f402694054900e404b0241)]),(14621741285529,[(7,0x6020a481111048825c302a0a0f00c3)]),(67225097420186,[(2,0x301010443)]),(89258041549084,[(6,0x380014402a0434442a0917042b)]),(31028186747295,[(6,0x3100f8080a084c482e110f0428)]),(28230186896032,[(4,0xa042c412e08870422)]),(75707532510371,[(2,0x250010425)]),(9045835918374,[(2,0x340034404)]),(94803268371370,[(2,0x3080d0124)]),(109554961500589,[(2,0x28807204a)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 776, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 776, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N28.H1 := by
  intro m hm
  change m ∈ ([1216, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1216
  · exact verified1184

end E19StarGroupc9540433b2d7N29

namespace E19StarGroupc9540433b2d7N30

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23161288041729,[(15,0x6401304078107a4065042e804d280592064481220490c0a828540932025900c2)]),(64058049528323,[(18,0x380018800c2056082b021541049401c80a62417104188144302a1415088382824120a049700ca)]),(93175743581066,[(20,0xe002e800f08138106c04152016820b40889401481024057110488224410a20490a018415c092a024d0122)]),(37159445771277,[(21,0x1c00bd0016200708074801a103504225003240290214808a240f110a8822c40a61807050382444108e025900c5)]),(45878219942414,[(16,0xc8066201708078203a080d021e8085280590204482a2209102c85054221a104b0442)]),(71685633095953,[(17,0x1a00ac805e0826840f4043a012481224049110c8600c20920a05048682234109a04930124)]),(64476905832979,[(3,0x604168419404c)]),(1674438816278,[(11,0x6802b08074207a043d009a20850c068500c22220a0900c0)]),(32196691308697,[(14,0x3800b8107c04152032840b40259400c902224090c0a85034141e0891024a)]),(23244633882010,[(4,0xc4006020280934027)]),(5593712892193,[(4,0xa042c9012104700c7)]),(93299743786147,[(6,0x3020b408285054222a08570425)]),(11414975679399,[(4,0xc04550112480f0423)]),(37150682424492,[(2,0x211170126)]),(20629101978033,[(2,0x248090887)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 776, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 776, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5673137513729,[(15,0x6401304078107a402d101a804d240c8901c4092181508858412c142a048500c2)]),(66713737381250,[(23,0x700274019a008c101e043301194809a20550826809140299405c8112281110468505c28221117082182454111e024300c7)]),(1280363256836,[(19,0x6801b200d8806c201d0822808b4043a0164812e408712088823c408614050821824541116024300c5)]),(110762266919045,[(12,0xd0016020a841528069020450062403104a8282412120481012a)]),(30976669681031,[(19,0x7001310058208c0866023284114086a024ca02e480920408a024412a204f0a02841140912024f0124)]),(67953263227149,[(18,0x38017c008c400e100e900d4408a1035022280912801920144822208b0a018281c10a2048f00c5)]),(99754289711630,[(7,0x6800f20198407a043c482a110d0442)]),(27705167984913,[(17,0x1a00ac8066402f04134207a045d011e501720489012448261803048682234109a04930124)]),(1846237213206,[(8,0xe003e100e40551406882142806111100c0)]),(37099123020191,[(9,0x1c00bc403e0427010120218601c221e0a070428)]),(68265604555041,[(2,0x290152023)]),(70612092265510,[(2,0x28809202b)]),(10102883359017,[(2,0x220990c0b)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 776, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 776, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N28.H2 := by
  intro m hm
  change m ∈ ([1344, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1344
  · exact verified1296

end E19StarGroupc9540433b2d7N30

namespace E19StarGroupc9540433b2d7N31

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(20413447971457,[(19,0x6080f020f5006a4065101a808540269205448122219104c881243016140b050a82454112a085500c2)]),(39937462863235,[(13,0x1c000c40054016880528039014c482e2083102a8441c120a024900ca)]),(90271952978308,[(21,0x1a006c10360426a0074400a104500b25005204589044411e20430c0385044220e104304838222c0916024300c5)]),(14010906381194,[(21,0x1c005d001e041b01055005a402d0416811128029020480ae2415110488224410a20490a018415c092a024d0122)]),(91961967236506,[(15,0x6800710018209c04050422809140279405c8106220508848414c140e0887024a)]),(93299743786147,[(9,0x1a000940049002408120208605c222a08970425)]),(18282336458276,[(10,0x310078083a101502268085202586064140208890125)]),(35227878672421,[(9,0x1808ba2045041648150c008245410a6048500c3)]),(46422162745894,[(8,0xe00060806481120258286411220851012b)]),(72987626834855,[(6,0x38005880ca105c901e18190423)]),(98723333579948,[(2,0x304194080)]),(71071959204656,[(5,0x14206a044c901e220b0829)]),(88068650059320,[(2,0x281150423)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 776, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 776, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111122215642369,[(17,0x1c007c8026080f020f8087a2035010a804d280592064481220490c0a828540932025900c2)]),(4766032300547,[(15,0x6200f04178100a20150412808328039014c50322417104188154120a025100ca)]),(71580792183812,[(21,0x1c006d0036401f08078109a801d10028059280b9022c4822208f1021850142086091504458122c0486018b00c3)]),(40399969386629,[(17,0x1a002c4016083301055001a10550422805128069020450062203082682824122a048100c3)]),(98596680926599,[(12,0xe002640331005808ca804d04068093240488854412a14050822)]),(19567238788109,[(19,0x7002f40058801c201d081a8211280190214808a241110458814c300e1403050382444108e025900c5)]),(108737222187534,[(8,0xd001e200f080f8203a080d010a22090442)]),(27706241726737,[(12,0xc805e0826840f404792044809222190c0182234109a04870124)]),(29558804939667,[(2,0x3020b4207)]),(10745430422038,[(5,0x1c007c201d4026404b1406)]),(67380123938969,[(6,0x3010550048a044302a140d0448)]),(94103836729628,[(7,0x6042b01015006a20148086220b042b)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 776, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 776, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(75937846174977,[(16,0xc8026080f020f480ca2035042e808540269402c903220490c0a828540932025900c2)]),(4753107550723,[(14,0x31001820ba20150412500720298a06441062055088382414092e025100ca)]),(19431775069575,[(19,0x7001320198802c1045040681134049a014ca00a4809140488854412a110908228242c0902024900c0)]),(45944778863629,[(20,0xe005e800b10038403a40350422500320228a044442a209310298601c28060a0704888211c091e025900c5)]),(37975480154638,[(18,0x34007900cc402e101f04078083a200d010a4081140b88864410a20590a0a8443420960897024a)]),(38362967802387,[(8,0xc202e0416811910468811c282a10470484)]),(838346885652,[(17,0x1c001c2006040701194801a080d0212808f40219025c808e281108848410c140208810121)]),(19541527638550,[(6,0x34015900ba0405009a404b0a01)]),(67225098993050,[(3,0x6020250170443)]),(94102763512092,[(8,0xe0006042a810d404692044301e1105042b)]),(5235734283427,[(7,0x640069015240b90204302e09170425)]),(79408185287718,[(3,0x490221405012b)]),(46599347768231,[(2,0x301152407)]),(30521389369773,[(2,0x301050c08)]),(55813390180785,[(3,0x6082b01150424)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 776, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 776, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N28.H3 := by
  intro m hm
  change m ∈ ([2368, 1160, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified2368
  · exact verified1160
  · exact verified1312

end E19StarGroupc9540433b2d7N31

namespace E19StarGroupc9540433b2d7N32

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(62784688282628,[(19,0x6401b100d8403c084d400e84114109a016481162411104785014220e104505098210c0486018b00c3)]),(83606476531718,[(18,0x340139009c802e081b02135004a102d042e804524059023c3022140d082582254108a048f00c7)]),(89800457815431,[(21,0x1c004c401608230219808ca804d0406809328029202481022809120888854412a20550a0284424208a04890124)]),(98730863801357,[(17,0x1a002c201e082e900342069400c900a4085120888854411620530c038281c108e025900c5)]),(49913350101518,[(11,0x6800f20198803c203d010a500b140b8882440b2110d0442)]),(10112981940497,[(15,0x6402f04134207a0815010e8049280b9012448262219050282234109a04930124)]),(38088643543571,[(4,0xc202e041690190247)]),(5650356968858,[(10,0x320138084a4045012280510c0b84424140a0887024c)]),(84750536057502,[(10,0x302078083a801480a6281710468602c282a048d00cb)]),(48815793584543,[(10,0x380178807c0404900e40430c038284c10a2025300c0)]),(38725581351974,[(11,0x7000308038081a103490224049140784454091a024900c9)]),(22409555008423,[(2,0x290192029)]),(64056494016941,[(2,0x380090441)]),(22336146997550,[(3,0x5202e80411401)]),(93192497663290,[(2,0x30803500c)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 776, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 776, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44312261705090,[(22,0x38013a00cd0046080f0219808ca8035202681134048a014ca02e4089140888234302e1417088b8410c120a088f0120)]),(110065689101699,[(18,0x38001a00ac40060412a00b480a9405490264053120b8820c40b220550c038441c120a024900ca)]),(45293042437124,[(17,0x19007c2036100f02135003a104500b2408b12088823c408614050821824541086048b00c5)]),(57985704558725,[(20,0xd002e200b0805820cc0415082a81074028940348102280312018880c281a11070826824240902025500c3)]),(54624690177415,[(17,0x1c004c8066200b0411808ca10450126500524048a024482a2215102a84424208a04910124)]),(72343792692237,[(16,0xe005e800b10038403a400d081a810d280192014808a2411110a8814c300e088b0423)]),(20776291965454,[(4,0xc80652016180b044b)]),(73504910312339,[(6,0x320098405a40550232809900c8)]),(98684840194582,[(4,0xc1035011e40551406)]),(40854940127385,[(3,0x5009648110a0c)]),(75204072651167,[(4,0xc8066020240430a07)]),(22930999542947,[(2,0x211150425)]),(35427720191014,[(3,0x5200240490246)]),(97389777167784,[(2,0x280850421)]),(28073022660905,[(2,0x218050243)]),(75113242001710,[(3,0x6081301170421)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 776, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 776, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 776, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N28.H4 := by
  intro m hm
  change m ∈ ([1096, 1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1096
  · exact verified1104

end E19StarGroupc9540433b2d7N32

private theorem E19StarGroupc9540433b2d7N28.checked : E19StarGroupc9540433b2d7N27.H1 := E19StarGroupc9540433b2d7N28.main E19StarGroupc9540433b2d7N29.checked E19StarGroupc9540433b2d7N30.checked E19StarGroupc9540433b2d7N31.checked E19StarGroupc9540433b2d7N32.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupc9540433b2d7N33

private def H1 : Prop := ∀ m ∈ [2368, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 1104] ++ [m])

private def H2 : Prop := ∀ m ∈ [2816, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 1104] ++ [m])

private def H3 : Prop := ∀ m ∈ [3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 1104] ++ [m])

private def H4 : Prop := ∀ m ∈ [1288, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 560, 1104] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1184, 1282, 1288, 1312, 2368, 2816, 3328] : List Nat).all (fun m => (([2368, 1312] : List Nat).contains m || (([2816, 1184] : List Nat).contains m || (([3328] : List Nat).contains m || ([1288, 1282] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupc9540433b2d7N27.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([1104] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 148, 560, 1104] [1184, 1282, 1288, 1312, 2368, 2816, 3328] [265, 809, 0, 0, 937, 0, 0, 384, 384, 480, 1667, 388, 1569, 484, 0, 400, 496, 1697, 0, 408, 504, 1705, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupc9540433b2d7N33

namespace E19StarGroupc9540433b2d7N34

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(58328659900928,[(19,0x700271017820ac085d401e84134041a015cc022480b20889025c808222071082844141106024100c2)]),(19965697641089,[(20,0xc101e041f01194805a0215009a481520818906444322101104c8814c30160915044a8214c090a025900cc)]),(38045150658948,[(21,0x1a006c1036041b01155003a104500b26017208b9025c4822211510478601c28221107082182454120e048b0121)]),(14008758897546,[(21,0x1c005d001e041b01054805a10550222600928029020480ae2209108488224410a20490a018215c092a024d0122)]),(11319798772749,[(15,0x7001b4005880ba0444a02248052042901144822209310298601c280609110445)]),(41829403828368,[(13,0x1c00bd00362027040d808aa040d0122804728048882c28261053024a)]),(38767215136148,[(5,0x150019405c902e10430440)]),(9177853641238,[(5,0x1a00a940442822090d00c0)]),(28898153894041,[(4,0xa041ca006240900c3)]),(83169092636058,[(2,0x2204b0884)]),(63617460015776,[(7,0x6200aa00d50028604c221e08530422)]),(111338727383473,[(2,0x2105900c7)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 1104, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 1104, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72742256299265,[(18,0x320098203c083d201680854026920548206281510808814c302a104b048a8214c090a025900cc)]),(38264947752322,[(20,0xe004e803340118203c0866023290134089a023d00a64089140888234408618170a0b8410c120a088f0120)]),(29352136842244,[(16,0xc803e101b08078109a0164c02e5007208b9021c808e208f0a088410c122a048b0121)]),(21089716323719,[(18,0x380098802c104502268081402998024a00a2815110a88254300a1411088484114121604810124)]),(58538929490826,[(17,0x1c005d001e020a900b408898024a00a4107202b8a02444122109104288124280608570240)]),(73442230580237,[(13,0x1c00bc400e100f0417480192014810a4045110a8844c412620530c03)]),(39987002901011,[(11,0x6401710158105a0464c00650090a0a84444108e024500c8)]),(3460419174932,[(12,0xe000e202b08014084a023cc0224103202388424408e11090440)]),(23918048981526,[(10,0x3800fa00ac201d020248072046901544412111100c0)]),(107925149421721,[(3,0x6020e50030448)]),(89189304148252,[(2,0x248110a02)]),(19636994904736,[(4,0xc805c810e08930422)]),(30308833466657,[(2,0x222090448)]),(62473546914727,[(2,0x301152407)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 1104, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 1104, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N33.H1 := by
  intro m hm
  change m ∈ ([2368, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2368
  · exact verified1312

end E19StarGroupc9540433b2d7N34

namespace E19StarGroupc9540433b2d7N35

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(81538348797441,[(17,0x1840ac101e041ea00d4805a0215009a481520818906444322101082582454112a08530242)]),(82211187342722,[(22,0x31011840ac101e043301198088a803520268091208290224502a2811108288234302e141708888410c120a088f0120)]),(49573909540231,[(20,0xe0026200b04118086a804d082281134049a014ca02e4809140488254300a1109082282434092204890124)]),(49742886800266,[(19,0x7002704158106c04152016811128029041c810240571404888244212208510248500c10ae04950122)]),(11759855473420,[(17,0x1c004c402e100301095002920048122404712028885c301a140b088682434111e08410123)]),(13518847389965,[(16,0xe005e202f0807820ba400d081a500524029022c4822221510898814c1116025900c8)]),(6645031739536,[(8,0xc20150206809140239022480aa24190a09)]),(110338552988563,[(11,0x6040a840f404c90444502e2409102385054208e090900c8)]),(21151806227349,[(2,0x284010422)]),(17789151392278,[(4,0xa103d0096405500c0)]),(39755932537239,[(2,0x2810f044c)]),(81536870355097,[(2,0x2181500c3)]),(28435238032032,[(3,0x440ae180f0887)]),(74289300904225,[(3,0x5400a085900c7)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 1104, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 1104, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90334441301249,[(14,0x320098203c083d010a804d240a9040c502a210108258245410a604850129)]),(55857133796738,[(20,0xe004e80334011880cc101e043301195009a044d012280533004902245022208d0c0b8410c120a088f0120)]),(94844190557571,[(19,0x7000340158800c20560412a00b4086a012ca00e481320869014c48322083102c88154220e090500ca)]),(38163262249988,[(13,0x19007c2036100ea007300b9401c810e404712078410c091604870121)]),(63276916779014,[(13,0x1c009c802e1027040d40449404482022815108c86044112a08450245)]),(3394454728071,[(17,0x1c004c4016082281134049a013cc012501724058a054442a1805088684424208a04890124)]),(81628673674122,[(12,0xd001e020a811130049041c80ae220d108488214409208570240)]),(4722728809485,[(11,0x620070807820ba022c810a4045120888854422620530c01)]),(106778314451470,[(10,0x320198803c041c81022415110488164221a0897042b)]),(32104252587153,[(11,0x6802b2017300c9012444321803082482234109a024500c3)]),(22377620210579,[(5,0x19004c10250232281700c8)]),(99038482579988,[(2,0x240571400)]),(85490700661270,[(2,0x3080700c0)]),(67226170899866,[(2,0x30109280b)]),(22015272587679,[(2,0x2220b048b)]),(37023022518944,[(2,0x2a0170422)]),(53677453892519,[(2,0x301152407)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 1104, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 1104, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N33.H2 := by
  intro m hm
  change m ∈ ([2816, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2816
  · exact verified1184

end E19StarGroupc9540433b2d7N35

namespace E19StarGroupc9540433b2d7N36

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91041505851394,[(19,0x680334011880bc2066080f0219808ca404d0226808f4029980248112281110468410c120a088f0121)]),(20986640772487,[(19,0x6101708098208a104502268093402998024a02e480b140588854412a1805088484114092204890124)]),(13518846866445,[(18,0x34005880bc201e082e900d42069400c900a408520228903c442a211310498814c300e088b012c)]),(15441124762512,[(21,0x1a004c404e100b040d808aa4055022e8091402398024a01248092044901545016220b10458504c20a6049500c1)]),(57561992299411,[(18,0x310158204c082d202a840f408ca0264811a2409108b8825c40921415088882424108e024500c8)]),(105750086332566,[(7,0x6802b020940259201c80aa24030888)]),(28760312221849,[(13,0x18107a406500965003120488454302a1419088c841641122049500c3)]),(89189568913820,[(12,0xd00160202840d3005901444826220b10838603c122e08570244)]),(83583479521950,[(4,0xc041ca02a20490487)]),(4663563555231,[(13,0x18807c205e083302134042904044812220b10258601c110a04850129)]),(89451453023395,[(2,0x250010425)]),(36836469351462,[(2,0x2600f088a)]),(72958929440168,[(7,0x52032840340299043c502e104b0421)]),(30314291415981,[(2,0x241150a07)]),(81399698362937,[(2,0x241131048)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 1104, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 1104, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N33.H3 := by
  intro m hm
  change m ∈ ([3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified3328

end E19StarGroupc9540433b2d7N36

namespace E19StarGroupc9540433b2d7N37

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46353977228545,[(17,0x1c007c8026080e90194042a0134902a4103140a8814c302a104b048a8214c090a025300cc)]),(64652153079170,[(22,0x38013a00cd0046080f0219808ca404d080e809140299802481122811110088234302e14170a088410c120a088f0121)]),(73230049645572,[(18,0x3200d8806c2036100f020d4043a011cc01e4117204b8823c408614050821824540916024300c3)]),(44755863111173,[(20,0xd002e400710058402c0415201a841540289041c81022419110b8820c301a11070826824240902025500c3)]),(29782733794695,[(16,0xe0026403310058208c04650822809340299405c90162815110a88254221204890124)]),(94275255208842,[(13,0x1c005d001e041b010548059401480ae280911048821440921403024a)]),(22304179956749,[(12,0xe005e20070807820ba1034a022410920228904440a618030445)]),(1225603983886,[(4,0xc8064a0022415044b)]),(30950391120403,[(4,0xc082cc02e24170888)]),(96932593971734,[(10,0x3800f810ba023ca0224807202a850442222090700c0)]),(99129056399513,[(2,0x211190448)]),(4418675876510,[(2,0x22049088a)]),(110388444739999,[(3,0x5010a48031204)]),(19636994902688,[(9,0x1900bc403cc006408720218825c281e110f0422)]),(54267080934563,[(7,0x6041e840b28008902c440608570425)]),(46570617867688,[(2,0x340090421)]),(75593741467950,[(2,0x301170428)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 1104, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 1104, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2201738595585,[(19,0x6401304078107a402d010a600328059205482064043140a860542816104b048a8214c090a025900cc)]),(62866520423810,[(21,0x1c009d0066802320198203c0866023290134209a044d0122600920448a044411a18170a0b8410c122a088f0120)]),(94844048179715,[(15,0x7000340158800c08550816501524099043480a6241910418601c120a049700ca)]),(49693234598916,[(15,0x6201b080d8403a1045010e6017208b9021c4822208f0a028410c1116048b0121)]),(108527403507845,[(22,0x3400b8802c2016083301054806a1055020e600b20839020450062403110188204301a11070826824540932025500c3)]),(21252773326215,[(12,0xe0067001310058208c086501265005240588454221204890124)]),(14558513138570,[(14,0x3800ba003c04152016811128039401481024057110488424410a1403042b)]),(6186246889867,[(2,0x281072400)]),(4722753844237,[(9,0x18403a1034a0064805202288854422618070445)]),(55023543376400,[(2,0x280911105)]),(1415622560530,[(9,0x1900ac403e0212840d240890144221208970425)]),(94163720372755,[(2,0x224170423)]),(28760312221849,[(2,0x22115082c)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 560, 1104, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 560, 1104, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 560, 1104, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N33.H4 := by
  intro m hm
  change m ∈ ([1288, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1288
  · exact verified1282

end E19StarGroupc9540433b2d7N37

private theorem E19StarGroupc9540433b2d7N33.checked : E19StarGroupc9540433b2d7N27.H2 := E19StarGroupc9540433b2d7N33.main E19StarGroupc9540433b2d7N34.checked E19StarGroupc9540433b2d7N35.checked E19StarGroupc9540433b2d7N36.checked E19StarGroupc9540433b2d7N37.checked

namespace E19StarGroupc9540433b2d7N38

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree648 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 260,
skip 800,
finish [(23332949890305,[(21,0x19004c403e080e90194406a0435010a804d204c901644412210110298502c20960a15048c8226410b2048500cc)]),(10181929436547,[(11,0x7000340158104a802d100a4053120b850541412024900ca)]),(39694418107396,[(14,0x3400d9007c201e0426a0074208a016481162411048a8222c0916018b00c3)]),(97918170890373,[(8,0xa4035082a82112029828241212048100c3)]),(79526892023175,[(4,0xe0026803214050486)]),(92683684917517,[(12,0xe005e802f10038403c045d201a840d10498500c140e08910428)]),(36891143547406,[(7,0x6400f0207404290204482a1817042b)]),(50730740318739,[(7,0x6081ea009420ca0864302a048d00c6)]),(2636507230742,[(7,0x7001f40158403a04048096180d0241)]),(8891685576988,[(4,0xa08541112085700c3)]),(72283495109023,[(4,0xc0405102a40430242)]),(46405406397088,[(6,0x301155002a0134808608870428)]),(63318069104929,[(2,0x280490c0a)]),(81448418384164,[(2,0x302094082)]),(74359224042410,[(2,0x3010d0c0c)])] [(0,[(23,0x0)]),(801,[]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x321)]),(0,[(20,0x321321000321)]),(0,[(20,0x321321000321)]),(801,[]),(0,[(18,0x321000321000321000321000321000321000321321321321)]),(0,[(19,0x321321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(14,0x0)]),(801,[]),(0,[(7,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[(6,0x0)]),(0,[(6,0x0)]),(801,[]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[]),(801,[]),(801,[]),(0,[]),(0,[])],
skip 7,
skip 7,
skip 7,
skip 119,
skip 119,
finish [(9957241192581,[(17,0x1c002d002e100b04194806a105504228051300590204442e104d0504822540902025500c3)]),(20934313748486,[(17,0x1c009c802e1027040d8109c044d4012840b410b9202c811e21190c0884114112a048f00c7)]),(88322987502983,[(16,0xe0026200b0411810ca080d01266009240589044412a20550c0485014208a04890124)]),(22314944082189,[(20,0xe005e802f10038403c105e022e90034206a0844c00a241110898824c40a6180705038224410b20851012c)]),(33138685936147,[(18,0x3400b9005c4056081f020b8085a802520128419410ca0264811a2809120b88424282a024500c8)]),(42081427927574,[(16,0xe003e402f08078206a4045081e808f40269201c8096281314068904c2806048300c0)]),(17687778599196,[(12,0xc0855042a808d24089010c4416180f0a098285c10ae048900c3)]),(55545966404254,[(8,0xc041d40124051140b882344092105100cb)]),(81079587907999,[(6,0x320198807a802c808621010428)]),(28711187059360,[(8,0xc4016022a804d20428825c40a2180f0429)]),(1470540028193,[(5,0x18804c085d009222051087)]),(92749987972259,[(5,0x18087901044406140b0448)]),(46264046295332,[(2,0x2a0090500)]),(107205213529126,[(2,0x2240d0444)]),(21722360241063,[(2,0x3200d050a)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(47061040774530,[(21,0x1c009d006680230407810cc0465401a90134089a024500a6600920448a044411a18170a0b8410c120a088f0120)]),(91011989209603,[(19,0x7000340158800c105e082aa00b4205a022d0096481320298a064410620550c0285054120a049700ca)]),(46392419605508,[(18,0x3200f8406c201e0426a0074208a0164c02e408b202389044411e14110821824540916024300c5)]),(53931263819909,[(13,0x1c002d002e100b0419420aa0144810222170a06841341212048100c3)]),(57923359278471,[(7,0x6200a8093300490204442a18090124)]),(92213670906762,[(17,0x1c005d001e041b01054802a0444c0124081110488424410a20490a018415c10ae04950122)]),(75092575951117,[(15,0x7002f40178801c201d2006840d4086920144822211310298601c11160847012c)]),(19642554821134,[(7,0x64033040748058882430160897042b)]),(77119151047187,[(11,0x64017040f8085a802520128419404c8905c422e084700c8)]),(99234591289878,[(7,0x6402f08074808a0405011e4807202a)]),(38037440073881,[(2,0x2804b108a)]),(17722121560348,[(3,0x6042a48111105)]),(72283495109023,[(8,0xc0404900640431105884044096088500c0)]),(63294446784801,[(2,0x24803082a)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 264,
finish [(111293881685249,[(16,0xc8026201f04074406a0435010a804d240c90214502a220910808412c142a048500cc)]),(36583108084227,[(14,0x38001a00ac4006082b02154402a082d0116601320298a0644832205900ca)]),(29741770188806,[(15,0x64017040d810ba08250232808940229202c42321811048a82254108a048b00c7)]),(66341277740423,[(11,0x70013100530049202c482220550c04824240902024900c0)]),(5197616712586,[(11,0x7001740078082a044481024057140488834301e090f024a)]),(4722758365453,[(16,0xe005e802f10038403c045d00b26005240289044412620530c038281c112208510245)]),(77090963631502,[(6,0x2a019240b89054441218170442)]),(32652800441489,[(9,0x1a00ac805c81224049120c88864111a084d00c3)]),(24342459679251,[(6,0x3080b50049805c1212048d00c6)]),(39080729690644,[(7,0x6100301035001a2004808e0a010480)]),(81801344201238,[(2,0x308074080)]),(54667686744479,[(2,0x2a00b0428)])] [(0,[(23,0x0)]),(801,[]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(18,0x321)]),(0,[(18,0x321321321)]),(0,[(18,0x321321321)]),(801,[]),(0,[(19,0x321321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(12,0x321000321000321000321000321000)]),(0,[(12,0x0)]),(801,[]),(0,[(11,0x0)]),(801,[]),(0,[(7,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[]),(801,[]),(801,[]),(0,[]),(0,[])],
finish [(49122716958082,[(22,0x38013a008c406610330407810cc0465401a84134109a024500a6600920449010c5022208d0a0b8410c122a088f0120)]),(91072118751747,[(17,0x1c000c4006082ea00b4205a08250116804b20288a064410620550a0b8241410a2049700ca)]),(17653822398597,[(15,0x6800b04198082a105500a2600b20458a00c442e140d08268285c122a025500c3)]),(31535080441223,[(9,0x1c004c401501266009110a84114092204890124)]),(101480855017741,[(18,0x340178801c201d081a820d4086a0164c00a48051409890444226209310298416411220847012c)]),(19505157810702,[(13,0x1900cc203e080f02074101a043c902e4081120a88824209608970429)]),(85429400517777,[(15,0x6402f10158102a103d010e804924089024480922219108c82814090e024900c3)]),(73270860349971,[(10,0x3800b9005c103d02328099120b8845c282a090900c8)]),(56831167973908,[(11,0x7003340038101c04654006810940479021480ae20510505)]),(81801344201238,[(11,0x7001f40158403a0404900e404b12098500c1412048300c0)]),(64638749376665,[(6,0x30105500492054412e0a11024a)]),(19506936975775,[(5,0x180808905c4096085100c0)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 268,
skip 800,
skip 800,
skip 800,
skip 800,
finish [(23332952511745,[(17,0x19004c403e080e900d410ba0435009a4819204288824420220530a058412c142a048500cc)]),(36570258833923,[(13,0x1c000c4006102b0417820ac085480a624190c0a85054142a049700ca)]),(39908229028109,[(17,0x1c00bd005e200708074801a1035041a810d300292014481e211310498814c300e08910423)]),(18909034170641,[(18,0x34015900cc805e082684134107a043d010e601924089024480ae22190c018505c111a08490249)]),(65576418050579,[(17,0x1a005c802e202b040f8105c042d20328419410ca044501326017120b85054121208470247)]),(99393532334614,[(13,0x1c007d0056100e840f4047a0134c02a480720258500c1412090d00c0)]),(29241351155865,[(8,0xc083e020a804b0c0a8283c1122025500c3)]),(21034873208218,[(4,0xc0425202248072027)]),(17687778599196,[(6,0x3021524088882c122e084300c3)]),(55546075718302,[(2,0x240970487)]),(89706348171553,[(2,0x280470484)])] [(0,[(23,0x0)]),(801,[]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x321)]),(0,[(20,0x321321000321)]),(0,[(20,0x321321000321)]),(801,[]),(0,[(18,0x321000321000321000321000321000321000321321321321)]),(0,[(19,0x321321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(12,0x0)]),(801,[]),(0,[(12,0x0)]),(801,[]),(0,[(7,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[]),(801,[]),(801,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 800,
skip 483,
finish [(36570208503171,[(13,0x1c000d005620030415810aa802d100a4053120c88164282a024900ca)]),(37503984785796,[(19,0x6801b040d8109c0455400e88014208a0164c02e408b120888454300e1043048a8241c1116048b00c5)]),(53937706401925,[(15,0x6801704195008a4035082a821140289802c810222170a06828241212048100c3)]),(22305280564237,[(16,0xe0036802f10034806a0835021a4045120888424412620530c038500c121208470247)]),(68323058024979,[(16,0xe0066202b020b8085a802520128419410ca0264c02e48032046850541212084700c8)]),(65015342513562,[(10,0x310018209c04250122804f24039013c48160a13024c)]),(107492571892509,[(11,0x7000b04158105a0464902e404111058285c140a0897042b)]),(28813219304096,[(2,0x2210b0504)]),(19875767229988,[(7,0x6200ea0094802a0214409618190444)]),(41836491153445,[(2,0x2820b044c)]),(45632967649830,[(2,0x214090448)]),(74636894296999,[(2,0x284172029)])] [(0,[(23,0x0)]),(801,[]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x321)]),(0,[(20,0x321321000321)]),(0,[(20,0x321321000321)]),(801,[]),(0,[(18,0x321000321000321000321000321000321000321321321321)]),(0,[(19,0x321321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(12,0x0)]),(801,[]),(0,[(12,0x0)]),(801,[]),(0,[(5,0x0)]),(801,[]),(0,[(4,0x0)]),(801,[]),(0,[(4,0x0)]),(0,[(5,0x0)]),(801,[]),(801,[]),(0,[]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[])],
skip 495,
skip 800,
skip 407,
skip 407,
skip 503,
skip 503,
skip 800,
skip 800]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified648 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 648] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 648]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 648]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 648] tree648 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N27.H3 := by
  intro m hm
  change m ∈ ([648] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified648

end E19StarGroupc9540433b2d7N38

namespace E19StarGroupc9540433b2d7N39

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 387,
skip 483,
skip 749,
skip 399,
skip 495,
skip 651,
skip 651,
skip 407,
skip 407,
skip 503,
skip 503,
skip 651]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 399,
skip 1477,
skip 407,
skip 407,
skip 491,
skip 1485]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 407,
skip 407,
skip 503,
skip 503,
skip 1411]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 560, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 560, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 560, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupc9540433b2d7N27.H4 := by
  intro m hm
  change m ∈ ([1282, 2368, 2816, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1282
  · exact verified2368
  · exact verified2816
  · exact verified3328

end E19StarGroupc9540433b2d7N39

private theorem E19StarGroupc9540433b2d7N27.checked : E19StarGroupc9540433b2d7N0.H4 := E19StarGroupc9540433b2d7N27.main E19StarGroupc9540433b2d7N28.checked E19StarGroupc9540433b2d7N33.checked E19StarGroupc9540433b2d7N38.checked E19StarGroupc9540433b2d7N39.checked

private theorem E19StarGroupc9540433b2d7N0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := E19StarGroupc9540433b2d7N0.main E19StarGroupc9540433b2d7N1.checked E19StarGroupc9540433b2d7N10.checked E19StarGroupc9540433b2d7N19.checked E19StarGroupc9540433b2d7N27.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := E19StarGroupc9540433b2d7N0.checked
