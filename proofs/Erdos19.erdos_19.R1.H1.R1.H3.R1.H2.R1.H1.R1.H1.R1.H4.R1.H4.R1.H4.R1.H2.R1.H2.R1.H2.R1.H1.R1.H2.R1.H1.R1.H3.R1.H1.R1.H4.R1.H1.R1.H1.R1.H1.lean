import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup162cd0e7e39cN0

private def H1 : Prop := ∀ m ∈ [656], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 82, 140] ++ [m])

private def H2 : Prop := ∀ m ∈ [304], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 82, 140] ++ [m])

private def H3 : Prop := ∀ m ∈ [580], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 82, 140] ++ [m])

private def H4 : Prop := ∀ m ∈ [548, 276], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 82, 140] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([656, 304, 580, 548, 276] : List Nat).all (fun m => (([656] : List Nat).contains m || (([304] : List Nat).contains m || (([580] : List Nat).contains m || ([548, 276] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([656, 304, 580, 548, 276] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup162cd0e7e39cN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup162cd0e7e39cN1

private def H1 : Prop := ∀ m ∈ [3328, 3104, 1288, 2320, 3080, 1184, 2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 656] ++ [m])

private def H2 : Prop := ∀ m ∈ [1312, 2368, 800, 1296, 3088, 1216, 2240], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 656] ++ [m])

private def H3 : Prop := ∀ m ∈ [1344, 2816, 832, 772, 2592, 3200, 2568], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 656] ++ [m])

private def H4 : Prop := ∀ m ∈ [1284, 2336, 3136, 1282, 2624, 776, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 656] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([770, 772, 776, 800, 832, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2208, 2240, 2320, 2336, 2368, 2568, 2592, 2624, 2816, 3080, 3088, 3104, 3136, 3200, 3328] : List Nat).all (fun m => (([3328, 3104, 1288, 2320, 3080, 1184, 2208] : List Nat).contains m || (([1312, 2368, 800, 1296, 3088, 1216, 2240] : List Nat).contains m || (([1344, 2816, 832, 772, 2592, 3200, 2568] : List Nat).contains m || ([1284, 2336, 3136, 1282, 2624, 776, 770] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup162cd0e7e39cN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([656] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 82, 140, 656] [770, 772, 776, 800, 832, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2208, 2240, 2320, 2336, 2368, 2568, 2592, 2624, 2816, 3080, 3088, 3104, 3136, 3200, 3328] [0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 0, 0, 1568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup162cd0e7e39cN1

namespace E19InsideTwelveTwoGroup162cd0e7e39cN2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(18953223635459,[(19,0x620030801820bc0856022a88154104a022d0096601322099043450322083102a824140c2e04970141)]),(88654899328009,[(18,0x3100f8401c103e041f010f4802a0865022260012405904548116404b0c0a8413412060493014c)]),(65838515858186,[(20,0xd001e020a900b4205a08350222804b30039041c8102404714048883442122085102485014111e060d024a)]),(39471607022483,[(13,0x1880ac20051002840f22049010c442e2117104685054209209090144)]),(1109209791124,[(11,0x6202b04038101a403d011e4417202388844421208850441)]),(84126734100633,[(20,0xc083e020a900b4405a102d042a8095402591054820e4097120688824421220890c0a8503420b20897014a)]),(28326696697248,[(15,0x680071005810aa2015020a808d22009010c482e205110228603c120a06050144)]),(92552419247267,[(6,0x2804b240b8880c409614150303)]),(6168807355303,[(4,0xa105c901e240d1046)]),(77179800731945,[(3,0x50132480f1084)]),(27780706304938,[(4,0xd0046101a240f0823)]),(46798702260668,[(2,0x228030827)]),(89289217858496,[(2,0x210430306)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46771256153474,[(24,0xd004610330201808ca8035202688154109a0244c012440920449010c5022220d104688134302a1417082882414112a06010140)]),(71729764991491,[(18,0x310018400c0856022a88054104a022d0096601322099014450322083102a824140c2e04830141)]),(19907772322820,[(22,0x3400d9007c201e0426a0074400a046501328059300b9205c880e4115202b89044441e208f102785044208609150308)]),(9490062128137,[(15,0x64003100d8087a4015043282154088a015490164115204586054209a0493014c)]),(54295367592842,[(9,0x1a003a0445008a4107140488834301e10570240)]),(28880879635217,[(15,0x680232019840ac0815101a82174087a0124882221190c018225c0c0a04930142)]),(39037916433044,[(13,0x1880ac400d4006808f20849025c808e221110888500c208608830242)]),(11558968271257,[(7,0x6020a8215204189024302a0897014a)]),(29969520213408,[(2,0x31005120b)]),(88257699326758,[(2,0x290051206)]),(77179800731945,[(2,0x2480f1084)]),(74338645717933,[(2,0x2900d1089)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 3104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 3104] tree3104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(63017407057283,[(18,0x380018800c0826020288054041a012cc026481322099043480a22819104188144120a06170144)]),(76016945634180,[(25,0x19006c4036100f040d8109c0435200e8801404ca021d00b2804730079205c880e4117202b8883c410e20470a088411c122a06110248)]),(74098313822472,[(19,0x7001b10118207c0455102a804d300b9200c812e4095120788854409218030a008241c0c1e048f0149)]),(54123761849098,[(18,0x3800ba003c203e020a900b4105a0114c01244072083902045012241510428812420ae060d024a)]),(5619349719566,[(19,0x64033100b8407c081d08068083240b9043c81024041140c890544412208f102c8412c110a060f0142)]),(30675513213843,[(7,0x52012840f300b8a05c282a09090146)]),(101718920145049,[(13,0x1c005c1016041f01054805a102d00964415208388224302a140d044b)]),(65833552629914,[(11,0x680032013880ba084501226003240188814300e0907044a)]),(21173427178912,[(3,0x4880240430c07)]),(28062833715489,[(3,0x6802e840b0148)]),(57368047158435,[(3,0x5042640410a0a)]),(89353357460394,[(2,0x340110a00)]),(30388245383597,[(2,0x3040f4102)]),(14158984380719,[(2,0x3400b4403)]),(19467570628152,[(2,0x304011408)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2320 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90276248085508,[(22,0x38019a006c201e081aa0074400a104501328059300b9205c880e4115202b8a0044822208f102785044208609150308)]),(45396492592645,[(18,0x340158806c0415201a84154108a0144c006480b22059042c810220430c0685064122a0617014a)]),(64958623416712,[(17,0x1c006c4006022aa005440aa0435009a4803204b90254422a20450c0185004120e048f0149)]),(79858802635785,[(17,0x1a00ac403e1007040f8087a8055040a81113000904548116404b108a86054209a0493014c)]),(26805853072138,[(20,0xe002e101f01054805a102d041a8111402598024820e4047140488424410a20490c0785014111e060d024a)]),(19405379623056,[(12,0xd0026201b0419808aa40550832809714058840c20a608910147)]),(13757991496089,[(8,0xc4066020aa009440591054420e2089044b)]),(82875961364634,[(2,0x280910c03)]),(58655027011999,[(7,0x6201f01014109a0454880624170c03)]),(65170132685600,[(4,0x90214480208870143)]),(45203768148260,[(2,0x2408f1400)]),(44305106537899,[(4,0xc200d201a44111209)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2320 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2320] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2320]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 2320]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 2320] tree2320 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(36525679676803,[(19,0x680271001810aa20150106804b30099204c882a410d140c8906442322083102c88154120a06170144)]),(5648205126532,[(21,0x19006c4016100f040d8109a803d400e90054208a026500b2600f240b9101c822e405711078410c122a06110248)]),(693969105545,[(19,0x6402b100f8401c103e041e9005410ca085500aa600124059042c812e40550c0a8413412060493014c)]),(19076954532746,[(15,0x6800e900b4205a012c880e40811404888344212208510248603c0c2a04950146)]),(21045398510862,[(22,0x320198803c205e101f0209420aa080d01064801220a902045032241511048823c40b218170a0a8412c110a060f0142)]),(1349727439508,[(15,0x60806a003480aa082d009e601120819025c808e2811108488214280610430440)]),(111638423286294,[(8,0xd0056100e9011202a8904c422614110442)]),(29969520213408,[(13,0x1a001c1005400a881320429010c442e20510c078503c120a04810144)]),(89635484862753,[(4,0xd000d1032820b082a)]),(39775919834275,[(2,0x320034409)]),(27780706304938,[(2,0x241170a00)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(36545392902659,[(19,0x7000310018400c105e042b01154402a022d0096601322099014450322083102a824140c2e04970141)]),(62266511209481,[(19,0x6801f20018401c083e021e88034082a025d008a600124059102c8116404b0c0a8413412220493014c)]),(1519245667082,[(23,0x7001740078809c203e082701054106a0445008a480f22039041c81022809110688424410a20490c078415c111e060d024a)]),(73788135837070,[(21,0x1900cc402e101f0207500ca200d0412808330009205c882a408120208905440b218170825822140c1e04950142)]),(28880879637649,[(8,0xe0056802b02054087a0124483221190142)]),(39209847147028,[(12,0xc1066040701195001a2005011e410920819011c442221090480)]),(98718012420630,[(4,0xd0056022ea0131209)]),(13757989922969,[(3,0x4820e240d014a)]),(41445672828320,[(3,0x5041a24170482)]),(58944157528999,[(2,0x3200d2089)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(99624770937472,[(18,0x380138103c0455401e90134049a015cc022441120889025c80822207108786034121606070244)]),(36545376126339,[(18,0x380018400c0856021a88054045a012cc026441320869014450322083102a824140c2e04830141)]),(63889176957956,[(20,0xd0036100f02135003a200508228119404ca0164c02e48172203904544822220f10478813c208609150308)]),(27082248172553,[(18,0x320018401c043d200a82154088a0154c002480b2205904548116404b0c0a8413412060493014c)]),(48245788781322,[(18,0x340079004c203e020a820d4088a012cc01248072040888344212208510248415c111e060d024a)]),(108602980586641,[(13,0x1a008c805e040a840f410ba021c882e41172028884643006088d0142)]),(111269821291922,[(10,0x301094809a10350402410b20489012c480e20830140)]),(12649384788884,[(13,0x1c00cc80461002a0034400a103d021e4085140089044421208830145)]),(37947245764761,[(8,0xe002d4012280912068822430221059044b)]),(30649156423834,[(3,0x52022204b044a)]),(47561706257824,[(2,0x220510c02)]),(97973883928868,[(2,0x3400f1400)]),(70478816750374,[(2,0x282191407)]),(41353179313063,[(2,0x380052407)]),(79523838365099,[(3,0x6801e900d1409)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2208] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2208]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 2208]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 2208] tree2208 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN1.H1 := by
  intro m hm
  change m ∈ ([3328, 3104, 1288, 2320, 3080, 1184, 2208] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified3104
  · exact verified1288
  · exact verified2320
  · exact verified3080
  · exact verified1184
  · exact verified2208

end E19InsideTwelveTwoGroup162cd0e7e39cN2

namespace E19InsideTwelveTwoGroup162cd0e7e39cN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(62932059036163,[(24,0xe0006200f0801820bc0806022a900b4402a08250116804b30099104c80a2211910418816440aa18070a03824140c2e04970141)]),(54295770245898,[(21,0x1c005d001e101f01054805a203d0222804530049203c880e4107140488424410a20490c078415c111e06150240)]),(23210592570766,[(21,0x1900cc402e101f02074401a0825021e8083240b9043c81024041140c8843440b218170825822140c1e04950142)]),(37388781763092,[(18,0x38003880ac2006080701194807a2005011e8043220b9040c812e4047140088844121208830242)]),(97708695106070,[(11,0x6802b040d4080a0214900e408d140688824282208850142)]),(46958508778647,[(2,0x304050828)]),(110515013167257,[(6,0x30405208388824302a140d082c)]),(65833529561242,[(4,0xc804d202280510a0b)]),(28056391047457,[(5,0x1a00bc805d041610550487)]),(79275446315814,[(2,0x320092205)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(36545378222723,[(17,0x1c000c4006082f0215808aa802d2016880522099043480a22083102a824140c2e04970141)]),(93604847731076,[(24,0xd0036081b020d5003a200508228119404ca0164c02e481722039045c80ae241111078823c409e18070a088410c120e06130248)]),(35878341194761,[(25,0x1c00ad0056201f040f8107c043d402a9005410aa044500aa60012405904548116404b110a8845440aa181508268240c112e0493014c)]),(13061957724938,[(15,0x7001740078082a102d041a804b208390204441a2109104288124280a088f0306)]),(68413252797971,[(10,0x38009880aa20650832440920468905c422e14150144)]),(39038066511252,[(6,0x31003808ca023c882e14030441)]),(47577946641184,[(8,0xe0055400a808722008905c422e18130443)]),(18807973021220,[(2,0x301091206)]),(44091074554662,[(4,0xa08648816240d0c02)]),(324641426859,[(2,0x2900d1209)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(19392242029572,[(22,0x3400d9007c201e081b0213500ca801d10028411408ca026500b24817208a9015c441e208f102785044208609150308)]),(71062713283593,[(21,0x19000c403e1007040f8107c043d200a82154088a0154901641152045901244432181508268240c0c320493014c)]),(59241174514442,[(19,0x7001740078407c04150416811124079041c81024047140488424410a20490c0785014111e0615024a)]),(10724970868877,[(16,0xe005e800b2011880bc105d201a840d20428a01c442a2113104988144281e088b0145)]),(73346871628951,[(8,0xc042d080a2809108b8826428261045044c)]),(90572542759066,[(9,0x18800c0425401684114048a013c42161807044a)]),(32099826613664,[(8,0xe0055400a808740268a04c120a04810144)]),(103379111778593,[(4,0xe002d400a40830823)]),(67329208752935,[(2,0x302011085)]),(27769968952234,[(2,0x3020d140c)]),(20116388742571,[(6,0x31015808aa2034810204830141)]),(57899672052908,[(2,0x3020d0442)]),(19912836395949,[(2,0x2880d1089)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5648212466692,[(27,0x6801b200f8403c1036042690074208a046501168087402ca011cc02e481722039045c80ae241110478821c409e20470a088410c122a06110145)]),(44777509757961,[(18,0x320018401c103e041e81114024980049016411520459012c482618150a098412412060493014c)]),(71888015010570,[(22,0x3800ba003c203e042701054805a102d0096804530049101c820e4081140488424410a20490c078415c111e060d024a)]),(101503399735437,[(21,0x1c008d0016202f01114408a10350222809140289804c880a408512078844c412620530c038503c1222088b0145)]),(72864616827153,[(12,0xc805e082701154087a021c90224051140c88464282e088d0143)]),(83452072395667,[(5,0x1c004c405482064043140b)]),(109175997029400,[(3,0x620064801024c)]),(13056971427994,[(2,0x31001030c)]),(73949985324448,[(8,0xe0056042b010b44029010c120a06010240)]),(92378473086243,[(2,0x3800f240b)]),(26496335692582,[(3,0x6401288112084)]),(21562089157549,[(2,0x288070822)]),(67357049624770,[(2,0x3040f4406)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23240398511108,[(24,0xd0036401f08078206a801d10028411408ca022d00b26017240b9101c822e405712088883c411e204f0a088410c122a06110145)]),(64958573085064,[(19,0x6400b1011808aa8015102a810d40249205c881e4097204a8903c442a20450c0185004120e048f0149)]),(35878341194761,[(17,0x19000c403e1007040f8087a4014c002480b208a9022c8096181508268240c0c260493014c)]),(105972732865418,[(21,0x1a003c0415201690054205a0445008a480f22039041c808a2809110688424410a20490c07841140c2a04950146)]),(8955918193676,[(17,0x1a006c8016201704198089a801520168115404a90444808e2405110b88214301a088f0446)]),(4746376481805,[(13,0x18801c201d4026881142069804c880a408510898814c281e10430445)]),(107357686356880,[(4,0xc40350122280b0a0c)]),(81656414360337,[(5,0x14043a0124423208970302)]),(55754652030103,[(5,0x1820a9021450122805108b)]),(90723266990233,[(2,0x301074405)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89302607076739,[(20,0xe0006200302098080a105d0116804b30099204c8826410d20288a064410620550a0384144120a06170141)]),(84813049666564,[(23,0x6801b200f8403c10360426a0074208a046501328059300b9205c880e4117202b89044441e208f102785044208609150308)]),(71062713283593,[(18,0x320018807c200e081f020f8087a0855022a805530009202c822a408b20258413412060493014c)]),(54295803800330,[(19,0x7001740078407c04150816811140229203c880e410720408a024441a210910248415c111e060d024a)]),(81729420412049,[(15,0x6402f02054102a021cc032441720859024480a22819108c88164282e088d0142)]),(23484973619986,[(8,0xc403e0212820120488901c421620830140)]),(54980976720404,[(13,0x1880ac400e10030403808ca800c882e4085140088844421208830145)]),(41544615735830,[(8,0xe003e802b040d50098904c110a04830142)]),(98425135356193,[(2,0x340174105)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(96875991869952,[(16,0xe004e042b01155007a404d0126805730089202c88224111204b8881c421e088b0304)]),(45341471245699,[(17,0x1c000c0826021aa00b4402a022d0096441320869014450322083102a84144120a06170141)]),(32036491533316,[(24,0xd0036401f040d8109a801d203288014208a046501328059300b9205c880e4117202b89044441e208f102785044208609150308)]),(27086543139849,[(19,0x64003040f8107c043d200a8815410aa044500aa6001240a904548116405508268240c112e0493014c)]),(54295686359946,[(14,0x3800ba003c04152016840b4088902045012220d10848812420ae04950146)]),(31903791454994,[(9,0x18084a10350402480b20488901c4106140d044b)]),(39587822321044,[(8,0xe00660806880120238a004421214030145)]),(48942362011801,[(3,0x7002a240d014a)]),(61766253207706,[(6,0x2a00b41089040c5016204b024a)]),(90785974508700,[(5,0x1a000a0834880a40431085)]),(77312364945823,[(2,0x2204b044b)]),(36852484200737,[(2,0x34017044c)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN1.H2 := by
  intro m hm
  change m ∈ ([1312, 2368, 800, 1296, 3088, 1216, 2240] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1312
  · exact verified2368
  · exact verified800
  · exact verified1296
  · exact verified3088
  · exact verified1216
  · exact verified2240

end E19InsideTwelveTwoGroup162cd0e7e39cN3

namespace E19InsideTwelveTwoGroup162cd0e7e39cN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(62933655192963,[(22,0x380018800c200604130115480aa0855022a808b40259804c8826410d202888824410620550c0a82414112a06170141)]),(22324524654855,[(19,0x700134017880cc1046043284114101a014cc012480b220b9025c4822180908248242c092204890140)]),(44777510810633,[(19,0x6400308038207c083d200a82154088a0154c002411520459012c4826180d0a098413412060493014c)]),(73418608465041,[(19,0x6802b2019900bc2056040a84134102a043d010e4417208b90144423218030a0b84124111a06050142)]),(65851296154515,[(13,0x1c004c402520128419410ca044500922217108b88234409214150824)]),(29150617346201,[(10,0x3800b8082a4064812e2409108a8605428321059044b)]),(21853064450202,[(15,0x6402701094808a0845021280912401890644216208b10258601c112a0619024a)]),(21173385248160,[(6,0x2408720428885c40a206050240)]),(22183677691043,[(3,0x4902e22030a0a)]),(6168807355303,[(2,0x30115420b)]),(29791277498665,[(6,0x3040740468842441322049044c)]),(26541455919406,[(2,0x340154809)]),(22955073743151,[(3,0x6801622151029)]),(4822387232819,[(4,0xd000e080622171049)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83922053549569,[(19,0x6201f08158203a4065101a810d4042a0134902a440720818a0544832220910808412c0c320487014b)]),(88654899328009,[(20,0xe0016201f08038207c083e021e9005410aa044500aa480b20889022c809621110c0a8413412060493014c)]),(48246329813770,[(21,0x18407c1056020a900b4205a08350222804b220a9041c8102404714048883442122085102485014111e060d024a)]),(105717042403472,[(11,0x6201b020d808aa1065012e4047140585064208e08910147)]),(58493162626066,[(16,0xc403e040301094809a10350116480b22059012c480e220110418503c209e0909044b)]),(38162499539351,[(2,0x209090303)]),(54750171454488,[(7,0x62006480120408901c408e09110142)]),(31350177540249,[(19,0x7001704058107c04154012880b4205a012c9022440d204b8a044441220890c0a8506420b20897014a)]),(44121188216219,[(7,0x7002288174108a0204808e24130c0b)]),(31555573765280,[(10,0x3800d8807a8035400a808720218815c120a06050240)]),(76991101147425,[(2,0x2a0052084)]),(36983498998178,[(2,0x220510c06)]),(83754178741539,[(2,0x218150303)]),(76537551532967,[(2,0x302011026)]),(72433088604463,[(4,0xc2065400e88071029)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree832 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10157097059715,[(18,0x380018800c2006041301154402a022d00964413208690144482e2209104c88154120a06170141)]),(40832592944004,[(20,0xd0036100f040d8109a803d400e8801408ca026500b24407208b9015c4822220f0a088410c122a06110248)]),(42074779787527,[(17,0x1c004d005e103304114409a080d01264097202b89044422a20550c0284124121604890140)]),(71165789877257,[(19,0x6400308038207c083d200a82154088a01548826411520459012c482618150a098413412060493014c)]),(89889808167053,[(18,0x38017a002c405e100e900d4206a0844880a40852028890444212209310298503c1212088b0145)]),(20569373906071,[(10,0x301174202a083d021e20990a0a84144208a0899024c)]),(101716772593817,[(14,0x3800b9002c083e020aa0094805a102c820e211510448605420b2060d014a)]),(92771566014618,[(12,0xc804e200301095005a20450122804f11028842c40961807024a)]),(76080289103264,[(11,0x7002b20158085a8015009a408720428885c112606050240)]),(57368047158435,[(6,0x3100f8105a405502262203044b)]),(29791243944233,[(5,0x18203a042c82162043044c)]),(49631200084270,[(2,0x304091043)]),(98821367671087,[(2,0x284151109)]),(73236725585076,[(2,0x2820d2087)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified832 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 832] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 832]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 832]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 832] tree832 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64131917990401,[(19,0x64033100f840ac101d2032880d4086a0215009a481522039040c502a240910808814c20960487014b)]),(27489404047875,[(17,0x18803c105d100a82094045a012c9026441320869014450322417102a824140c2e04970141)]),(58424712928132,[(21,0x18806c201e081b02135007a801d08228119404ca0164902e4407208b9015c441e1043048a822040c2204910149)]),(12182064235784,[(18,0x3800d9002c103d400a88154086a0134902e410712078882c408a18030a008241c0c1e048f0149)]),(53470526713993,[(17,0x19000c203e041f010f4802a085500aa480b20258a00c482618150a098413412060493014c)]),(10315221248906,[(23,0x7001740078106c04154016a0054805a102d0222808540229101c5012220d108488124408a180f082b8243c0c2a04950146)]),(111269771090450,[(6,0x290134100a022c480e140f044b)]),(97518710211094,[(5,0x1c007d005480aa21010a08)]),(99735150695575,[(5,0x1a002c042d041e2415044c)]),(92683322612760,[(2,0x320174208)]),(31350177540249,[(8,0xe002e800b020f8082a202d01162109044b)]),(82260167270815,[(6,0x3201941098840440961807044b)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(32127985687043,[(19,0x7000320198800c0405102a82094045a012cc026410d20288a064410620550c02824140c2e04830141)]),(98996954835462,[(19,0x6401708158109c044d4012840940229800c901624031101884643022140d082282454112a060d014b)]),(35878341194761,[(21,0x1c002c8006201b08038107c043d200a82154088a0154c002480b208a9022c809618150a068413412060493014c)]),(67865199389450,[(14,0x3800b4805a102d041a8111240390204441a2109104288124280a060d024a)]),(88120084316940,[(16,0xc402d401a900b408aa0254901a410d20479011c480a2217108288214281a088f0247)]),(64622515475601,[(9,0x1840ac08150826821740439045c80a210490446)]),(19565799365656,[(9,0x18801c204d20068409408490204502620470826)]),(48942362011801,[(13,0x1c00ac083d4012880b208390254481a2209108488224281a1059044b)]),(28999891603610,[(2,0x2204b044a)]),(79554701435035,[(2,0x308171049)]),(31550068178080,[(6,0x3021541068a05c482e20510a07)]),(13216320457891,[(2,0x288131021)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2592] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2592]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 2592]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 2592] tree2592 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(98118060835331,[(17,0x18400c0856021a88054104a022d0096601322099043450322083102a824140c2e04970141)]),(106247085372425,[(19,0x6400308038207c083e021e82154088a025d00aa60012405904548116404b0c0a8413412060493014c)]),(71887989844746,[(20,0xd001e101f01054205a0835008a480f22039041c81022809110688424410a20490c078415c111e060d024a)]),(28879847836433,[(23,0x640332017840ac104e040b01154406a103d021e8049300c9105c82164057140c88864423220590a0b8415c112e06050142)]),(111445906692882,[(17,0x18105c0425081a82014041a014c9016410b20489012c480e2201104185034209e09090140)]),(2444936759828,[(11,0x60417011950019105c810a40570a018411c120208810145)]),(6360243646998,[(12,0xd0056100f040d5009a043d011e480712098500c110a04830142)]),(40146268989593,[(8,0xc101510168095204b89034421220890c0a)]),(92221807579290,[(4,0xa802c82061807030c)]),(32655085393312,[(2,0x340030482)]),(96867632687910,[(2,0x281151047)]),(75731640069423,[(2,0x3400b4403)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(106894390599043,[(17,0x1c000c4005100a810b4045a012cc0264813220a90144410620550c038501c120a06170141)]),(28628210657798,[(17,0x19005c10354012840940229202c881a408f1101884643022140d082282454112a060d014b)]),(18297026785929,[(16,0xc8006201f08034802a08550222804530009202c812e40550c0a8413412060493014c)]),(21860093340554,[(16,0xe002d201690054205a081481022809110688424410a2049082b841140c2a04950146)]),(82585305745934,[(11,0x64033100b4401a020cc0024041140c8882420960885024a)]),(45954078432280,[(7,0x62006900320408901c209a09110142)]),(57738455034009,[(7,0x70016900b44058903442121815044b)]),(79305293966747,[(7,0x50422808112098843c412618170a03)]),(3443802193056,[(6,0x3100550028a05c422e140f0240)]),(30811612776737,[(2,0x2820b044c)]),(92552419247267,[(2,0x28113044b)]),(4719180624296,[(2,0x220570446)])] [(0,[(23,0x0)]),(0,[(21,0x190000000000000000000000000000000000000000000000000)]),(0,[(22,0x190190190190000190190190000190000190000190000000000000000000000000)]),(0,[(20,0x190190000000000000000000000000000000000000000000000)]),(0,[(21,0x190190190190190000190190190000190000190000190000000000000000000)]),(0,[(20,0x190190190000000000000000000000000000000000000000000000)]),(0,[(19,0x190190000000000000000000000000000190000000000000000)]),(0,[(19,0x190190000000000000000000000190000190000000000000000)]),(0,[(14,0x190190190000000000000000000190190000)]),(0,[(14,0x190190190000000000000000190190190190)]),(0,[(15,0x190000190190190000000000000000190190190000190)]),(0,[(14,0x190000190190000000000190000190190190000190)]),(0,[(13,0x190000190190000000190190000190190000190)]),(0,[(13,0x190000190190000190190190000190190000190)]),(400,[]),(0,[(13,0x190000000190190190000000190190190190190)]),(400,[]),(400,[]),(0,[(12,0x190190190190190000190190190190000190)]),(400,[]),(0,[(5,0x190190190190)]),(400,[]),(400,[]),(400,[]),(400,[]),(400,[]),(0,[(4,0x190190190190)]),(400,[]),(400,[]),(400,[]),(400,[]),(400,[]),(400,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN1.H3 := by
  intro m hm
  change m ∈ ([1344, 2816, 832, 772, 2592, 3200, 2568] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1344
  · exact verified2816
  · exact verified832
  · exact verified772
  · exact verified2592
  · exact verified3200
  · exact verified2568

end E19InsideTwelveTwoGroup162cd0e7e39cN4

namespace E19InsideTwelveTwoGroup162cd0e7e39cN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(80525841237379,[(15,0x7000310018400c0826022a880540259104c821a4051140c88154120a06170141)]),(32036491533316,[(22,0x3400d9007c201e081b02134400a104502328043300b9205c880e4117202b89044441e204f0a088410c122a06110149)]),(29727719140102,[(18,0x340019005c084e022684094104a0114c002480b140a8880c42321811082282454112a0617014b)]),(100246072623368,[(19,0x7001b10118207c0455102a820b4086a01349006409512078882c420a20490a008241c1106060f0247)]),(27082248171657,[(20,0xc8006201f080f8207c083e021e9005410aa0444c002480b208a9022c809628030c0a8413412060493014c)]),(19111456877322,[(18,0x3800ba003c203d2016840b410698024880e4107204088834421220490c078415c111e060d024a)]),(37675957638289,[(5,0x1202b8a064423214170446)]),(2444978178580,[(4,0xc4055080624130c00)]),(57738455034009,[(2,0x2880b204b)]),(11319759799723,[(2,0x2900d1209)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10155484126595,[(24,0xe0006200f08018100c04554016900b4402a022d0096601322099043480a22805108c8826440b220550c038501c120a06170141)]),(99073683264516,[(20,0xd0036100f0213808aa801d10028411404c9205c880e4115202b8883c422a208f102785014208609150308)]),(53470527239177,[(26,0x38015a00ac403e1007020f8087a8055200a82154088a0154c002480b208a9022c80962219110a8845440aa181508268240c0c320493014c)]),(30653875362570,[(15,0x7001701054805a082d0222600920409011c441a2109104288124280a088f0306)]),(99806887564433,[(10,0x340118102a103d042e6019208b8600c2092088d0142)]),(39038066510740,[(10,0x310158801a2005081e810f220b90214500210430441)]),(73966225707808,[(5,0x15002a2034502608870240)]),(80832949901601,[(5,0x1a00ba082d00924109044c)]),(30979768091811,[(2,0x282132200)]),(37708039914923,[(2,0x2820d1405)]),(111302780684592,[(2,0x340131407)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89321967813123,[(15,0x6200304174104a022d0096601322099043450322083102a824140c2e04970141)]),(84813049676164,[(26,0x3400d9007c4016081aa0074802a104502328099402c9805c902e4407208b9015c4822220f10478813c300e1411082182454120e06130248)]),(107072244493194,[(25,0x1a003c400e041b01054805a102d0222804b402298024901e44072083902045012220d10848821440921803082b8243c0c2a04950146)]),(45330192551316,[(21,0x18801c100e040701095001a083d009e6011240b9105c82064047140888844421220850a018410c110206030145)]),(31350175967385,[(15,0x6080b020f8082a80252016840b410aa0254812e240d108486054281a0897014a)]),(28256996939168,[(3,0x68006810b0449)]),(4589341541667,[(3,0x640064081044b)]),(10023691026724,[(2,0x2204d0440)]),(88071539665702,[(4,0xd002e401282190c02)]),(27267349325356,[(2,0x320130147)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(28875420769156,[(19,0x6801b08078206c084d10028411408ca0264c01e481722039045c80ae241111078822c208609150308)]),(44674458334217,[(20,0xe003e801f20018401c103e041f010f4802a104d0222600124059022c482618150a098413412060493014c)]),(10315362282250,[(21,0x1c005d001e101f01054805a102d041a811130039101c820e4081140488834421220850c078415c111e060d024a)]),(56195550292494,[(21,0x1c003c8066201702074401a080d01066001240b9105481024041140c890644412208f0c0b822140c1e04950142)]),(39471607022483,[(12,0xc802e202b100942079040c80862217108b88234282a09090144)]),(88894080037398,[(7,0x6082f040d810ba023c900e280d1089)]),(47026406069399,[(8,0xc042d041e809920218a014282a0909044c)]),(110515013167257,[(7,0x6080b01054405884244112140d044b)]),(61713326025883,[(2,0x290112023)]),(21173410938272,[(2,0x310054085)]),(112364172820777,[(2,0x304074106)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(106914122400387,[(19,0x700031001820bc0826022aa00b4805a20148826410d2041901444106205504828220c0c2e04970141)]),(14444313877380,[(22,0x310078206c084d401ea0074400a04650132805930079101c822e405712088883c300e1411082182454110e06110248)]),(98996954835462,[(18,0x320038206c084e02268409402291034811628031101884643022140d0822824541116060d014b)]),(59666965864711,[(19,0x7001304114409a080d0126601530049105c812e405712088845440aa180508248242c110204890140)]),(97450992350217,[(14,0x380059000c403e021e9005410aa0444c002411520459012c209a0493014c)]),(108595464230033,[(8,0xe003e402f010b4207a043d010e2219102c)]),(89310657662356,[(11,0x7003310034107a013c82064047140888424410a14030821)]),(10769706343448,[(8,0xc405d2006841140849013450262407024c)]),(48942362011801,[(9,0x18082a402d08164107120688824421220890c0a)]),(66383286947994,[(2,0x3200b4408)]),(31555571143840,[(4,0xa1035010e6017140b)]),(1799126909346,[(2,0x220510a05)]),(36576799327146,[(2,0x281131046)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2624] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 2624]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 2624]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 2624] tree2624 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(71729748215171,[(17,0x1c000c400610030209808aa20150216808b40259104c50322417104188154120a06170141)]),(26673158611207,[(20,0xe0026802f2019880cc1045402690134101a044d0126805324059105c812e4057120886014121606110244)]),(38776501731592,[(17,0x1c006c8046081f01155002a2055021a804d24019025c812a220b0c0185004120e048f0149)]),(27082248172553,[(17,0x19000c200e081f020f8087a4015042a811124059022c809620970c0a8413412060493014c)]),(57042151265034,[(17,0x1c005d001e101f01054105a044481024047140489054410a20490a028415c111e060d024a)]),(47400799439374,[(19,0x64033100b8407c081d1006840340419205c882a408120208a05c4412208f102c8605c209608850142)]),(20083748524305,[(11,0x6802b04134207a021d00922819110c88164282e090d0446)]),(22314578435096,[(4,0xa400c502622071023)]),(29832083869088,[(4,0xc0855400a140f0449)]),(83756326225059,[(2,0x29015044b)]),(1216994943268,[(4,0xd003d401288010825)]),(70478277204774,[(4,0xc20454002208f0a04)]),(41353178919847,[(2,0x30115420b)]),(48048089309617,[(2,0x340150142)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(32004671612032,[(21,0x1c00ac405e102f0417810bc0455401e9013402b9202c88124111204b89024421e180d0a0684134111606170244)]),(98289154884867,[(19,0x7000310018400c105e041288054045a012c8826410d140c89064442a21151041824140c2e04970141)]),(19908443411460,[(21,0x1a006c803e100f040d8109a801d10028411408ca026500b248172203904544822220f104585014208609150308)]),(82504277273990,[(15,0x68003200b8206c044d0812820940449202c502a2203108c86044208a0915044a)]),(28880710964615,[(12,0xc4015402690134208a044c901628090c0284114121204890140)]),(62266645427209,[(12,0xc8006201f08038207c083e021e900540889022c12060493014c)]),(48246324046602,[(15,0x6800f080f4805a102d041a81112083902045012220d104285014111e060d024a)]),(35344197337740,[(4,0x882143016140b0146)]),(3578548033677,[(5,0x1a002c405d042244050145)]),(47386530425358,[(4,0xa200d04064081120c)]),(46184858532372,[(2,0x2804f2042)]),(55754685584535,[(2,0x3010b104c)]),(31350177540249,[(2,0x301054405)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 656, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 656, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 656, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN1.H4 := by
  intro m hm
  change m ∈ ([1284, 2336, 3136, 1282, 2624, 776, 770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1284
  · exact verified2336
  · exact verified3136
  · exact verified1282
  · exact verified2624
  · exact verified776
  · exact verified770

end E19InsideTwelveTwoGroup162cd0e7e39cN5

private theorem E19InsideTwelveTwoGroup162cd0e7e39cN1.checked : E19InsideTwelveTwoGroup162cd0e7e39cN0.H1 := E19InsideTwelveTwoGroup162cd0e7e39cN1.main E19InsideTwelveTwoGroup162cd0e7e39cN2.checked E19InsideTwelveTwoGroup162cd0e7e39cN3.checked E19InsideTwelveTwoGroup162cd0e7e39cN4.checked E19InsideTwelveTwoGroup162cd0e7e39cN5.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup162cd0e7e39cN6

private def H1 : Prop := ∀ m ∈ [2624, 580, 2576, 532, 642], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 304] ++ [m])

private def H2 : Prop := ∀ m ∈ [2688, 772, 2592, 548, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 304] ++ [m])

private def H3 : Prop := ∀ m ∈ [2816, 2568, 584, 672, 2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 304] ++ [m])

private def H4 : Prop := ∀ m ∈ [704, 832, 656, 776, 328, 2240], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 304] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([328, 532, 548, 580, 584, 642, 656, 672, 704, 770, 772, 776, 832, 2208, 2240, 2568, 2576, 2592, 2624, 2688, 2816] : List Nat).all (fun m => (([2624, 580, 2576, 532, 642] : List Nat).contains m || (([2688, 772, 2592, 548, 770] : List Nat).contains m || (([2816, 2568, 584, 672, 2208] : List Nat).contains m || ([704, 832, 656, 776, 328, 2240] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup162cd0e7e39cN0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([304] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 82, 140, 304] [328, 532, 548, 580, 584, 642, 656, 672, 704, 770, 772, 776, 832, 2208, 2240, 2568, 2576, 2592, 2624, 2688, 2816] [103, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 384, 1568, 0, 0, 388, 487, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup162cd0e7e39cN6

namespace E19InsideTwelveTwoGroup162cd0e7e39cN7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(50075749891458,[(28,0xe004e202304078108c0466022288154209a044d01228053300494044882242012088902248086281110468810c302a1411090884144120a088f0140)]),(108563389842051,[(20,0xe0006400310018200c0826022a900b44029104c821a408320288843441062055090a82414110604970141)]),(70520740548996,[(18,0x3200f8206c084d4032a0074208a0264c02e4407208b9010c300e140509038410c120e088b0245)]),(99306188286470,[(12,0xc800e042690094205a0114a0222803108186044281a12110825)]),(1797797415945,[(13,0x1900ac403e021e820540889104c811618150a0984134122208970249)]),(98117097858576,[(11,0x620269015410ba025cc012500922049083c80aa280b024a)]),(26680774969617,[(7,0x60826821740439042c50322119102c)]),(87970628910484,[(4,0xc0425400650170145)]),(24021308553750,[(7,0x62022a00f402690854811a21130241)]),(14068241206296,[(2,0x32007210a)]),(43994024648857,[(2,0x2820b1044)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2624] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2624]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 2624]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 2624] tree2624 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree580 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(32758437821826,[(20,0xe004e802308198203c0465402688154048a014cc012420120218a044411a18150a088484420a209050140)]),(57725973795331,[(20,0xc8006200f0401808aa2015081682094045a012ca02644152104901445032210d104188154242a04970141)]),(70486322090884,[(18,0x3400d8403c10360426a00f5003a10450132600f22039045c80ae18050a028484c208609150245)]),(6671580300552,[(17,0x1c006c80161023040f4806a0435009a6015220790854822a2115102485004120e048f0149)]),(80962634386441,[(13,0x1c007c8006201f08034102a0444c002500d0c0a8504c241a104d0488)]),(62672879789584,[(11,0x680130115480aa085d02064409202a8a02c412214190829)]),(88253426157841,[(12,0xc0856022a821740879405c82162819108c88164300612050824)]),(35852342450962,[(7,0x6201f020b8084a404d00a6410b2025)]),(68001773664790,[(6,0x34015500794054821a21131049)]),(32644666238103,[(2,0x3400b1028)]),(14068240976920,[(2,0x302171043)]),(75179379959962,[(2,0x310015005)]),(8817736869027,[(2,0x3020b4409)]),(47005347059906,[(2,0x2880d2080)])] [(0,[(25,0x0)]),(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified580 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 580] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 580]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 580]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 580] tree580 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29398552642947,[(21,0x1c000c8006200308018200c0455201688054045a012cc03244132086901445032210d104188154242a09050141)]),(8946747218948,[(24,0xe0066401f08078206a8065400e88014208a086502328099402c9805c902e4407208b9015c411e204f09028410c122a088b0245)]),(91026220942853,[(19,0x6400701054806a10550422805128069202c821640811083882544086180d0a0c8483420aa09090240)]),(55325723175430,[(8,0xa102ca022480b140a86044281a104b0147)]),(19389958065161,[(12,0xc403e1007040f410aa0444c002408b202a8605428260493014b)]),(7016552139658,[(10,0x3800b820aa08150222500522038a024301e1403024a)]),(6395643834509,[(11,0x7002f10178403c0445201a840d2808902144222140f0445)]),(105845612169489,[(3,0x5010e50170c01)]),(44750038767634,[(6,0x3100f404592044812228170a07)]),(24021283387926,[(4,0xa803ca02a408d0a01)]),(44004759187865,[(9,0x1880cc04154012880b20419010c302a140d014a)]),(85361466281371,[(2,0x288072801)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree532 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(70419752196609,[(18,0x32019840ac101d201a880d4086a0215009a6009240a9101c42122053090b8412c122a08950242)]),(75318159839747,[(20,0xc8006200f0401808aa2015081682094045a012ca00e4813220a9043480a6281910868820c40aa1207024b)]),(52937891027844,[(18,0x3080d8403c10360426a00f5003a104502328099402c9803c880e411709028410c122a08810245)]),(73429765162501,[(18,0x340059001c0816020a84154083a01449016410710838820c40aa180d0a0c8483420aa09090240)]),(30530037653767,[(18,0x38009a00bc1045402682034089a024cc02a6009280b9202c882e404f104a86014240a10490485)]),(1797772020745,[(9,0x18807c200e041e820540889403480aa14130488)]),(42200924228490,[(13,0x1c005d001e041b010540889101c820e280910848812428061057024a)]),(67968294989965,[(13,0x1c00bd0016202f08078088a4035042260132808901644122140f0445)]),(10044766314000,[(2,0x280970a09)]),(15227337849366,[(2,0x2a00f0a01)]),(49252613295128,[(3,0x6042e90032087)]),(66383286937754,[(3,0x6200301095005)]),(4130996827552,[(2,0x302154406)]),(96778667091107,[(2,0x288130a0a)]),(85433716510123,[(2,0x290171409)]),(76281387690287,[(2,0x3400b4403)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified532 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 532] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 532]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 532]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 532] tree532 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree642 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(20773583029635,[(21,0x1c000c8006200308018200c0826022a900b4402a022d009660132209904345032210d102c88154242a09050141)]),(79282473833476,[(21,0x1a006c803e100f040d8109a8065400e88014208a0264c02e4817220390454411e204f0c0085014122a088b0245)]),(48147938453767,[(14,0x38009a00bc10454026841140299085c812e1805090182434092204890140)]),(1797797186569,[(17,0x1c007c8006201f08038207c043d040a8111240190864811618030a098483412220493014b)]),(24608738184074,[(16,0xe002e800f020d4102a0444c012440720839020450122109104288124301e1403024a)]),(57845617854990,[(8,0xc402d1006840320408a064410a1209044b)]),(97049519147281,[(10,0x34015808aa403d081e82174087a013c4232088d0249)]),(44650582956818,[(6,0x2901340299205c8122210b0a06)]),(111981570298390,[(11,0x7001e90114107a023d009a421514068844c410a20530442)]),(26401435691161,[(6,0x310058083a8025101642031044)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified642 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 642] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 642]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 642]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 642] tree642 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN6.H1 := by
  intro m hm
  change m ∈ ([2624, 580, 2576, 532, 642] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified2624
  · exact verified580
  · exact verified2576
  · exact verified532
  · exact verified642

end E19InsideTwelveTwoGroup162cd0e7e39cN7

namespace E19InsideTwelveTwoGroup162cd0e7e39cN8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(66089666290304,[(21,0x1c009c205e082f0215808aa803d202684134109a024d00ae480b210390444812e210f10208602c242e090b0244)]),(108563371491843,[(23,0x7000320018400c1006021a900b440aa08250116804b30099104c8412410d20288a064410620550c0284854120a04970141)]),(8913729655812,[(22,0x3200f8403c10360426a0195003a200508228099300b9205c880e4115202b8823c409e1405090984114122a088b0245)]),(99306188286470,[(10,0x302138089a102d008a480b140a8840c281a104b0147)]),(10593890208777,[(14,0x380059000c203e081e8205408898004811618150a0984834209a0493014b)]),(106223133448978,[(7,0x602129013402990244502e210b044b)]),(43994559686809,[(10,0x380155004a202c881a420310848503420b20897014a)]),(6196629081499,[(2,0x240471087)]),(23986050994591,[(2,0x28213044b)]),(18885004922019,[(8,0xc082d1026811321009020480962043044b)]),(54543174574372,[(4,0xa0414880628011048)]),(106763521835305,[(2,0x2810b2407)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(101706438906371,[(20,0xc8006200f0401808aa2015081682094045a012ca0264813220a90824821a4051140c8843440aa12150141)]),(105670694179716,[(19,0x6801b08078206c084d401ea007420894014902e4407208b9015c280a12130821824541102048b0149)]),(54574338551945,[(21,0x1c007c8006201f080f8207c043d040a8115402a90854822a4055140188444302a1413090c8413412060493014b)]),(15812645161866,[(22,0x3800ba003c0836020aa00b5002a081502228085402294014880e4107140488424409220450c078500c20ae090f024a)]),(35476909740305,[(12,0xc8056102a840f410ba043d010e8049108c88164300612050446)]),(103470161103378,[(13,0x18206c082d202648112206908448212404b10848812c121204830140)]),(97539482985623,[(3,0x5021e42052021)]),(49252613295128,[(6,0x320178409c045d200681092400)]),(43994561259673,[(14,0x3800ba002c083e020aa0094805a202c9022420314088605428321059044b)]),(22196663396506,[(3,0x62002a00b044a)]),(85593061888415,[(2,0x240510c03)]),(80931453640996,[(2,0x288010248)]),(49049495023655,[(2,0x3080f220a)])] [(0,[(25,0x0)]),(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(88772178445699,[(21,0x1c000c8006200308018104a20150816820b4045a012cc02650132086901445032210d104c88154242a09050144)]),(8913595569156,[(20,0xc803e100f0213500ca801d10028411408ca026500b26017240b9081c808e208f10278501424261043048a)]),(99306188286470,[(18,0x3200b840ac084e022690094205a0114c006501124058a054420620830c08850342422104b0147)]),(38627141749769,[(19,0x7000b20018806c200e021e82054088980049016420b20459012c302a1413090c8413412220493014b)]),(42200924228490,[(14,0x3020d8082a0445008a50052083902045012210910248603c28061057024a)]),(56844131411212,[(15,0x6400b10095006a402d102a8415408a90844822240912023884143002120b0447)]),(61869441960209,[(10,0x30115410ba021ca02e4211140c88164300610490446)]),(97427040426770,[(8,0xc08052026805330058812c281a0909044b)]),(108085031152533,[(2,0x380090448)]),(31351729818648,[(2,0x290030242)]),(43994561259673,[(6,0x301055004a202ca0060495014a)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2592] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2592]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 2592]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 2592] tree2592 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree548 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92910345884163,[(21,0x19000c401e080301154402a102d0412808b40259404c902642092086901445032210d104188154242a08850141)]),(52927287825284,[(22,0x308078208c084d401ea0074208a04650132805930079401c902e4207208b9015c280a121309038410c122a08810143)]),(77195924768008,[(14,0x3800d9002c2045102a6015280090854822a2115104288124280209070149)]),(37085248490505,[(13,0x1c007c80061007040f4102a0444c00218150a098483420920911014b)]),(13613621906314,[(18,0x3800ba003c0836020a82054088a0114c0124107202b8a0244212208510248603c20ae090f0146)]),(902231758987,[(15,0x7000f200f8407c0815201288074203a021c842a4103108c8821440b21801044b)]),(13864884308494,[(9,0x1a003a200d010a2819102c850542412104f044b)]),(53069053741329,[(4,0xd0056022a840f0902)]),(35854489934610,[(10,0x3100f8084a404cc016481720258a05c281a09090140)]),(31759304328083,[(2,0x28819300b)]),(98739190704533,[(4,0xc40260812900f4083)]),(17606282223769,[(3,0x6020aa0090c0a)]),(22403895568538,[(2,0x310015005)]),(13068013732898,[(2,0x3400b5008)]),(66641546860583,[(2,0x38005240a)]),(67253596333616,[(2,0x340134803)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified548 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 548] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 548]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 548]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 548] tree548 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55957959312643,[(18,0x380019000c4006100304018104a402d100a808b40259104c50322115104184854120a04970141)]),(17709420024836,[(23,0x6801b200f8403c10360426a0195003a200508228119404ca0164902e440721099045c4116140509098410c122a088b0245)]),(83363270569350,[(20,0xd00064017040d8109c044d081282094044a0114a022480b210b8a054420620830c0885034242210450447)]),(30521388476679,[(20,0xe0026802f04115009a104502268053280b9402490164417210b90424812e21090c028480c121a04890140)]),(107350913453065,[(14,0x3800f9000c403e1007010f4102a04448222408b0a098413412220493014b)]),(50997149895562,[(8,0xc0836020a820540859101c820e40811404)]),(22660440467982,[(8,0xc402e101ea00344019402c90024081044b)]),(97427141581586,[(8,0xc403e0212901342069202c82164091044b)]),(103735272716822,[(5,0x1c007d0055202242150442)]),(53559017874583,[(2,0x3100b2102)]),(92771566004378,[(2,0x301095005)]),(70390388024483,[(2,0x3010f4409)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN6.H2 := by
  intro m hm
  change m ∈ ([2688, 772, 2592, 548, 770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified2688
  · exact verified772
  · exact verified2592
  · exact verified548
  · exact verified770

end E19InsideTwelveTwoGroup162cd0e7e39cN8

namespace E19InsideTwelveTwoGroup162cd0e7e39cN9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(99765681493507,[(20,0xe0006200f08018100c0455201688054045a012ca0264413208690144500a210d104188154242a04970141)]),(19389986901001,[(19,0x7001f100f8401c103e042b010f4802a08150222411120458844440aa181509068413412220493014b)]),(50997017250698,[(19,0x6082b020d8082a08150222804528029101c820e4081140488424410a20490c078500c20ae090f0146)]),(1538642321552,[(25,0x18809c2016083301155005a4055042e8103404b940249012440921079022480aa28151081882444096141309098414c112204950147)]),(79457333102865,[(15,0x7001f0215808aa103d010e501720858a064422e20570c01848142092088d0143)]),(670118337298,[(9,0x18807c0855081a80532405902448096090b044b)]),(21843761172630,[(5,0x1c007a0134900e42150a01)]),(35966831829399,[(3,0x610168405104c)]),(49252613295128,[(3,0x5082242150488)]),(79178933348505,[(8,0xc1016041ea00944059080c302a1419082c)]),(92771566004378,[(2,0x2a00b2081)]),(76565369589147,[(4,0xa0204808e1803048b)]),(3679923835295,[(2,0x2a00b0480)]),(82742991377184,[(2,0x2880d2042)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(110742141506947,[(20,0xe0006200f04018104a802d201688054105a022ca0264813220a901445032210d10418816440aa12150141)]),(64121816197638,[(18,0x3200b8206c084d2012840b40229404490164217140a8840c410618110a068484420a2104b0147)]),(18840365304841,[(16,0xe003e4003100f8401c103d200a81114022980048116181509068413412220493014b)]),(67968353710221,[(17,0x19008c405e100e900d4206a084502126013280891014810a2111104888144281e12030445)]),(84234573187598,[(14,0x320198407c081d10068403404198004a002408120208a064209608850242)]),(61865147058449,[(11,0x6402b0413410ba021c840a2119102c8600c2092088d0249)]),(62243440570386,[(14,0x380138105a1035040281134045a014c90164201140b85034122e08970246)]),(24021308553750,[(11,0x6100ea00f4080a013488064209204690154280608850241)]),(50044098579480,[(7,0x620064419210a90104408e18130488)]),(52790654281881,[(10,0x2a00944059400c882a4203104486054283210590488)]),(48653661950106,[(2,0x320132401)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree584 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44098110133124,[(17,0x1a006c201e081b02135007a801d1002809930079101c80ae280f108785014242610430245)]),(99837346350597,[(16,0xd0016400702058082a4035082a821140289106481022107104a8810c301a14190240)]),(28186076253193,[(17,0x1c007c8006201f08038207c043d040a811130009104c811618150a0984834209a0493014b)]),(6844770224906,[(17,0x1c005c203e022701054106a0815008a60092802908345012210910428812428061057024a)]),(94390992515213,[(19,0x6800b20118403c0445201a840d4108a0424c02650112202884444126209110288503c2406088b0145)]),(40494621039118,[(11,0x6403310074101a040d0106408120208a064410a104b0442)]),(71728818791952,[(10,0x310138086a405508328103404b94024841e40551405)]),(26681848711441,[(14,0x320158209c0855081e810f40439405c840a2819102c8600c2092088d0143)]),(9466211351314,[(8,0xc403d2026805328079012c421208970140)]),(65802750415382,[(9,0x1c007c105e081a9011402690154412612090442)]),(14068241226776,[(2,0x310031023)]),(61586747334809,[(7,0x6020aa00928019080c302a0897014a)]),(57587193915546,[(10,0x320138800c042540168811280b9084c4116204b014a)]),(59205319692703,[(2,0x240570c03)]),(10562709463332,[(3,0x5401288012047)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified584 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 584] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 584]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 584]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 584] tree584 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38194628887043,[(25,0x1c000d0056400310018400c1006022a900b440aa08250116804b20869025480a2281910868820c40aa1805090a82414092e04950141)]),(26540275438596,[(22,0x3400d9007c201e081b0213500ca801d10028411404c9805c902e4115202b8823c409e12130821824541116048b0143)]),(37085248490505,[(14,0x3800f9000c200e081e82054088980049006408b0c0184834209a0493014b)]),(103773575383946,[(21,0x1c005d001e202704138106c0415200a8111402298024840a408120228a0244212208510248603c208a090f024a)]),(53069054036241,[(10,0x301154207a085d021e2819108c8600c240a10490446)]),(79834955537170,[(8,0xc403e0212840d40299202c81222109044b)]),(32817401575958,[(11,0x7001f08075007a4045081e808f402690854811a20930442)]),(48943915863064,[(4,0xc805e022e42150826)]),(26402375215257,[(6,0x301055004a202c840640950c08)]),(57587193915546,[(4,0xc4005401690112401)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83750571811200,[(14,0x380158405c0856022aa00f41099202c82224097108788104301a12170244)]),(35995620312451,[(20,0xe0006400308018086a20150816820b40459804ca02644132086901445032210d104c88154242a09050144)]),(44097967526916,[(14,0x3400d9007c201e0426a019300b9205c880e208f10278484c208609150445)]),(50980520755464,[(12,0xd005e042aa0054806a0434a0024417204a88414120e048f0149)]),(29831048727561,[(17,0x1c007c80061007010f4088980049016440b21059022c80961815090c8413412220493014b)]),(33404699609994,[(9,0x18106a102c820e4081140488214301e1057024a)]),(105845612169489,[(9,0x1a008c0454a02e410b140c88464300610490446)]),(111720792722194,[(6,0x3021548099202c8216404b044b)]),(41962937961364,[(4,0xa800d100240972023)]),(32817401575958,[(8,0xa803d2022840f210a8a034422620930442)]),(49252613295128,[(2,0x242151023)]),(98523639685412,[(2,0x288012107)])] [(0,[(23,0x8000000000000008008008008008008000000000000000000000000000000000000)]),(0,[(25,0x8000000000000000008008008008008008000000000000000000000000000000000000000)]),(0,[(21,0x8000000000000008008008008008008000000000000000000000000000000)]),(0,[(20,0x8000000000008008008008008008000000000000000000000000000000)]),(0,[(21,0x8000000000000000008008008008008008000000000000000000000000000)]),(0,[(21,0x8000000000000008008008008008008000000000000000000000000000000)]),(0,[(20,0x8000000000000008008008008008008000000000000000000000000000)]),(0,[(17,0x8000000000000008008008008008008000000000000000000)]),(0,[(17,0x8000000000000008008008008008008000000000000000000)]),(0,[(16,0x8000000000008008008008008008000000000000000000)]),(0,[(16,0x8000000000008008008008008008000000000000000000)]),(0,[(12,0x0)]),(0,[(12,0x8)]),(0,[(11,0x8008)]),(0,[(11,0x8008008)]),(0,[(12,0x8008008008)]),(0,[(11,0x8008008008008)]),(0,[(12,0x8008008008008008)]),(0,[(11,0x8008008008008008008)]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(8,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2208] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2208]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 2208]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 2208] tree2208 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN6.H3 := by
  intro m hm
  change m ∈ ([2816, 2568, 584, 672, 2208] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified2816
  · exact verified2568
  · exact verified584
  · exact verified672
  · exact verified2208

end E19InsideTwelveTwoGroup162cd0e7e39cN9

namespace E19InsideTwelveTwoGroup162cd0e7e39cN10

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree704 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(67975424523650,[(22,0x38013a008c2066080f01195009a404d102a84134089a024500a660092100902248086280d104688134240209050140)]),(73379000975875,[(24,0xe0006400310018400c1006022a900b440aa08250116804b220990824821a4083140c8843441062055090a82414110604970141)]),(88078575244164,[(17,0x1a006c201e081b02135007a801d20328801404c9803c880e4117202b850142086088b0245)]),(80962634386441,[(12,0xe003e4003100f8087a08150222600120458413412220493014b)]),(59621328358154,[(17,0x1c005d001e020a820d4102a0114840a408120228a0244212208510248500c20ae10450488)]),(62829646372368,[(9,0x18809a10650206440920238504c208e08910147)]),(26681848175761,[(10,0x320158102a103d021e410b140c88464410e20590a09)]),(44548174666514,[(4,0xc082d00a640830484)]),(57346675626138,[(2,0x310015005)]),(85558702248351,[(2,0x32019202b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified704 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 704] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 704]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 704]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 704] tree704 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree832 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23996704505218,[(22,0x38013a008c2066080f01195009a404d102a84134089a024500a6420120449010c4222208d10288484420a2088f0140)]),(11806366598531,[(20,0xe0006400310018400c1006041301154805a20150116804b22099043480a2210d104c88154242a09050141)]),(70486380811268,[(22,0x3400d9007c201e081b0213500ca801d10028411404c94014880e4117202b8823c409e140509098410c122a088b0245)]),(72166541364233,[(16,0xe003e4003100f8401c103e021e820540889104c811620490c0a8504c209a0493014b)]),(77385296317322,[(18,0x3800ba003c0835401682054088a0114a00a4107204088424410a180f0a018415c121e04950146)]),(106913190880784,[(10,0x31013808aa1065042e500921079015428260891024a)]),(88243628132625,[(6,0x320174209a021c842240510c01)]),(53446676470546,[(2,0x3100f5009)]),(68001773664790,[(6,0x29011402694054842a090d0241)]),(23415134132279,[(2,0x282171044)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified832 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 832] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 832]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 832]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 832] tree832 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree656 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(20600844590467,[(21,0x1c000c401e10030201808aa402d100a808b40259804c8826410d20288843441062059102a8601c280e09050141)]),(35302008722436,[(22,0x3400d9007c201e081b0213500ca801d10028411404c9805c902e4407208a9015c411e204f0a028410c122a088b0245)]),(10593865053193,[(19,0x64003100f8401c103e041f010f4102a044500aa6001208a9022c80aa18150a098413412060493014b)]),(24608738184074,[(21,0x1c005d001e041b01054805a082d0222804524079101c820e4081140488424410a20490c078500c20ae04950146)]),(44272961014033,[(12,0xc104e022a840f410ba043d010e4057140c884643006088d0143)]),(88631048559378,[(8,0xc403d2026840d40299202c81222817044b)]),(79178931775641,[(10,0x3800b8202c04154012900b44059025c302a0897014a)]),(4110615357594,[(2,0x310175005)]),(71661563055267,[(2,0x32003480a)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified656 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 656] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 656]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 656]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 656] tree656 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(75557769418115,[(21,0x1c000c401e080302098080a802d201688054105a022ca0264813220b9105480a6281910418816440aa12150141)]),(105703770463236,[(22,0x3400d9007c201e081b02135003a200508228099402c94014902e440720459015c411e204309028410c122a088b0245)]),(32579827797001,[(19,0x7001f20018807c200e081f010f4102a04449016420b20459012c302a141309068413412220493014c)]),(50997151468426,[(19,0x6800f020d8089c0415081682054088a0114a00a440720408a024410a20490c078500c20ae04950146)]),(32784786925709,[(13,0x1a002c8046202f08078088a4035081a820d408491014810a140f0445)]),(49050061703694,[(3,0x5100680830a0a)]),(17884723687697,[(2,0x280870c01)]),(53446676462354,[(4,0xc403d202680530485)]),(39414379354646,[(9,0x1c007a4045011e804d210a8a01c412608850241)]),(49252613295128,[(4,0xa1044842a42111023)]),(92771566004378,[(2,0x2a00b2109)]),(32816503755167,[(2,0x2a00b0c03)]),(79187823201443,[(2,0x2a00b0a0a)]),(107319732707620,[(2,0x288012107)]),(13495084557626,[(2,0x30811500c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38194645665155,[(17,0x1c000c8006200308018200c0826022a900b4402a022c8826410d20288820c40a212150141)]),(35302006232068,[(19,0x6801b200d8806c201e081b0213500ca801d08226017240b9101c822e405710478813c280a12130822)]),(91036958361093,[(17,0x1a002c800e040b01055008a4035082a480b2085902044086180d0a0c8485420aa0481014a)]),(41479000034313,[(16,0xe003e400308038207a08150222600124059082c8116404b0c0a8504c20920493014c)]),(93030526814734,[(14,0x320078805c081d10064401208690204808220590a0a8482420960897024a)]),(88184706550033,[(12,0xd0056402f0413810aa803d042e5011208588164112e04930143)]),(44650585543442,[(4,0xc20560212500b044b)]),(57006657378838,[(6,0x3800f480894054842a20930442)]),(40456520272920,[(8,0xc400e022e8411300890854410a20470c08)]),(8808041619609,[(2,0x2a0092101)]),(94389154910623,[(2,0x244030c03)]),(61595637157027,[(2,0x260030448)]),(19358802485540,[(2,0x288012107)])] [(0,[(23,0x8000000000000000000008008008008008008000000000000000000000000000000)]),(0,[(23,0x8000000000000000000008008008008008008000000000000000000000000000000)]),(0,[(23,0x8000000000000000000008008008008008008000000000000000000000000000000)]),(0,[(20,0x8000000000000000000008008008008008008000000000000000000000)]),(0,[(20,0x8000000000000000008008008008008008000000000000000000000000)]),(0,[(20,0x8000000000000000008008008008008008000000000000000000000000)]),(0,[(20,0x8000000000000000008008008008008008000000000000000000000000)]),(0,[(19,0x8000000000000000000008008008008008008000000000000000000)]),(0,[(19,0x8000000000000000000008008008008008008000000000000000000)]),(0,[(14,0x0)]),(0,[(14,0x8)]),(0,[(13,0x8008)]),(0,[(13,0x8008008)]),(0,[(13,0x8008008008)]),(0,[(13,0x8008008008008)]),(0,[(13,0x8008008008008008)]),(0,[(13,0x8008008008008008008)]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(8,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 328] tree328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4596472035840,[(15,0x700270417808aa803d2026841341099202c8222409714078845c408212170143)]),(46990737114499,[(14,0x320014402a022cc026501322099043480a22083102a8485420a209050141)]),(44132461482372,[(15,0x6801b200f8109a801d20326017240b9045c80ae208f10278481c208609070245)]),(28186076253193,[(12,0xc8006021e811130009022c2826120d082682444112e0493014b)]),(59793110272906,[(9,0x1a00394014880e408114048842420ae04950146)]),(79457333102865,[(7,0x6802a501720858846440b212050446)]),(35854487771922,[(5,0x141009102c80962109044b)]),(70378442866068,[(2,0x2a003280b)]),(6429122771478,[(11,0x5401e90114207a0404842a405510898824c209608850241)]),(83369888401821,[(2,0x2880f2042)]),(76796968866207,[(3,0x48426204b0480)])] [(0,[(23,0x8000000000000008008008008008008000000000000000000000000000000000000)]),(0,[(23,0x8000000000000008008008008008008000000000000000000000000000000000000)]),(0,[(23,0x80000001e31e3000008008008008008008000000000000000000000000000000000)]),(0,[(22,0x81e31e31e31e30080080080080080080000001e30000000000000001e3000000)]),(0,[(21,0x81e31e31e31e31e30080080080080080080001e31e30000000001e3000000)]),(0,[(21,0x80000001e31e3008008008008008008000000000000000000000000000000)]),(483,[]),(0,[(17,0x81e31e31e31e30080080080080080080001e31e3000000000)]),(0,[(17,0x80001e31e31e3008008008008008008000000000000000000)]),(0,[(16,0x80001e31e3008008008008008008000000000000000000)]),(483,[]),(0,[(12,0x1e31e31e31e31e30000001e31e3000000000)]),(0,[(12,0x1e31e31e31e3000000000000000000008)]),(0,[(11,0x1eb1e31e31e3000000000000000008008)]),(0,[(11,0x1eb1e31e31e30000001eb000008008008)]),(483,[]),(483,[]),(0,[(12,0x1e31e31e31e31e3000008008008008008008)]),(0,[(11,0x1e31e31e31e3008008008008008008008)]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(483,[]),(483,[]),(483,[]),(483,[]),(483,[]),(8,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 304, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 304, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 304, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN6.H4 := by
  intro m hm
  change m ∈ ([704, 832, 656, 776, 328, 2240] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified704
  · exact verified832
  · exact verified656
  · exact verified776
  · exact verified328
  · exact verified2240

end E19InsideTwelveTwoGroup162cd0e7e39cN10

private theorem E19InsideTwelveTwoGroup162cd0e7e39cN6.checked : E19InsideTwelveTwoGroup162cd0e7e39cN0.H2 := E19InsideTwelveTwoGroup162cd0e7e39cN6.main E19InsideTwelveTwoGroup162cd0e7e39cN7.checked E19InsideTwelveTwoGroup162cd0e7e39cN8.checked E19InsideTwelveTwoGroup162cd0e7e39cN9.checked E19InsideTwelveTwoGroup162cd0e7e39cN10.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup162cd0e7e39cN11

private def H1 : Prop := ∀ m ∈ [1296, 2208, 2368, 1284, 642], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [2320, 784, 656, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [2336, 800, 776, 1282, 2688], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [2816, 1288, 770, 2240], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([642, 656, 770, 776, 784, 800, 1282, 1284, 1288, 1296, 2208, 2240, 2320, 2336, 2368, 2688, 2816, 3328] : List Nat).all (fun m => (([1296, 2208, 2368, 1284, 642] : List Nat).contains m || (([2320, 784, 656, 3328] : List Nat).contains m || (([2336, 800, 776, 1282, 2688] : List Nat).contains m || ([2816, 1288, 770, 2240] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup162cd0e7e39cN0.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([580] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 82, 140, 580] [642, 656, 770, 776, 784, 800, 1282, 1284, 1288, 1296, 2208, 2240, 2320, 2336, 2368, 2688, 2816, 3328] [0, 0, 115, 0, 0, 0, 0, 8, 8, 8, 115, 115, 115, 115, 115, 0, 0, 0, 0, 115, 115, 384, 384, 1568, 0, 0, 1568, 0, 0, 0, 115, 115, 115, 0, 0, 115, 115, 115, 115, 115, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup162cd0e7e39cN11

namespace E19InsideTwelveTwoGroup162cd0e7e39cN12

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49072502213641,[(21,0x1c007c8006201f08038207c043d100a81114042a0124c002500d20258904c302a141309068413412220495014c)]),(97105378390157,[(25,0x1c008d0016202f08078108c0445201a88114206a042501228051300994044880a4215202c8903c4226209310298503c240609110145)]),(76165231563921,[(18,0x320178102a103d021e809740249405c82164049140c88464410e20590c01841240c0a04970142)]),(63892037032722,[(12,0xc403e042b010948099102c82162817120385034209e090b0306)]),(46938317235351,[(6,0x2420721028a014240e1045024c)]),(106427217720344,[(13,0x1900bc204e082e9003300890854821e281310438811c24220615024c)]),(82258300184860,[(7,0x640030215440291014842a180f030a)]),(70479510786718,[(8,0xd001d100a410f140b8602c20aa06030246)]),(38863817720223,[(4,0xe005e083228071080)]),(75132284155296,[(3,0x7002a410b0300)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(106840315928960,[(19,0x7002740178405c0856022aa00f4809a024d00ae6011220b9084482222207108786034242e06070244)]),(45676092970370,[(20,0xe004e802308198082a204d012680913004908048086280d120388834411a204d0c0a84144120a06010140)]),(35445864432387,[(17,0x1c000c0455100a808b40259404c8826410d20288a06441062055090a824140c2e04970141)]),(83680327537540,[(13,0x1a006c201d400e8411408ca0164c01e440712078883c300a1043048a)]),(90784890334726,[(22,0x340019005c084e022684094104a04650112804928089085c8232281510818820c3022121108288412c122a0617014b)]),(31480319838985,[(11,0x6400308034802a20150222500b22059012c12220495014c)]),(57222981786126,[(10,0x3080f410191004821a4041120a881642412104b024a)]),(32179397743761,[(8,0xc0815081e810f280b9012448322119102c)]),(107872502134162,[(5,0x1480994044480e22011041)]),(41962803740820,[(7,0x540068801410798044a02a40471084)]),(1832434842775,[(4,0xa803d201e2805014c)]),(79901499710488,[(2,0x290031023)]),(98553167649060,[(2,0x302154400)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2208] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2208]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 2208]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 2208] tree2208 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(27260883352962,[(18,0x38013a008c0465402688154048a014cc0124407210088234302a14170821824140c0204870140)]),(35445866594947,[(17,0x1c000c4006082f01155005a402d100a441320869014441062055090a824140c2e04970141)]),(39733014207364,[(22,0x3400d8803c1036042701155003a104502328099402c9803c880e4117202b89044441e21150c0284814208609150309)]),(52872543503624,[(15,0x7002310018207a4035102a840f40869085c822a240f110a881142802048f0149)]),(40276412861449,[(18,0x3800f8207c0856021e90054402a0445010a600128069082c442a2115102a8483412220495014c)]),(27355659279114,[(18,0x310038082a1015041a810b402598024a00e500522039011c4212208510248603c1222060d024a)]),(99798289110161,[(8,0xd0056040aa00f410b9405c40b21049024b)]),(53650659597336,[(2,0x284111043)]),(85773855563929,[(8,0xd0016041e900b280189024420e20890a0c)]),(13434932679194,[(4,0xc104d042241031209)]),(88874772801820,[(2,0x2820d0a09)]),(88071698334366,[(2,0x240570a0c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64872799375875,[(15,0x6200f0417808aa20150412804b30099404c88264051140c88154242a06170141)]),(30936921185156,[(18,0x3400d8403c103604268411408ca010cc01e4407208b89044441e180509028410c122a06130149)]),(29212239178502,[(22,0x340019005c084e022684094104a04650092600128089085c82322815108186044281a121108288412c122a0617014b)]),(31480319848585,[(11,0x7001f100f4802a2014c00228030c0a84864209a0903014c)]),(4751730249227,[(7,0x7000f080f4804a081ca00624051088)]),(56625566211216,[(10,0x340098402c04552026841940818811c302614190907)]),(40974417024145,[(3,0x6040a2059048b)]),(2869141680658,[(2,0x3100f1203)]),(37066333791383,[(2,0x30105120a)]),(85055393352728,[(4,0xe005e200622151023)]),(57736308859033,[(4,0xe002e080a21070a06)]),(39788849451162,[(7,0x62003010948089405c440a210b0a0c)]),(70479513862814,[(3,0x5100a21090a0b)])] [(0,[(25,0x0)]),(115,[]),(0,[(20,0x73073000000073000073073073073000000073073000000000000000000)]),(0,[(21,0x73073000000073000073073073073000000073073073000000000000000000)]),(0,[(19,0x0)]),(0,[(18,0x73000000000000)]),(0,[(18,0x73000000000000)]),(0,[(19,0x73073000073000000000000)]),(0,[(16,0x73073073)]),(0,[(15,0x73000073073073)]),(0,[(15,0x73000000073000073073073)]),(0,[(15,0x73000000073000073073073)]),(0,[(16,0x73073000073000073073073073)]),(115,[]),(115,[]),(115,[]),(115,[]),(0,[(11,0x73000073073000000073073073073073)]),(0,[(12,0x73073073073073)]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(0,[]),(0,[]),(115,[]),(115,[]),(0,[]),(0,[]),(115,[]),(115,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree642 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64917711665538,[(21,0x1c009d0046202f0819808ca8035202681134048a014c880e420114088901c441a204d0c0a8505c120a06010140)]),(3713956151811,[(21,0x1c000c401e10030417808aa802d201688154104a022d0096601322098a06448322059102a86014242a0905030b)]),(83713479318404,[(13,0x1a006c10360426a0074208a0464c01e411512088883c30021205048a)]),(50896717518215,[(4,0xc1045082260090140)]),(5092040772617,[(7,0x64003010f44028600c241a0911014c)]),(21441194122768,[(5,0x1a004980248212280b0a0c)]),(102547068179601,[(12,0xc805e040a900f4207a085c82162819108c88164300606050142)]),(46299848815506,[(8,0xd0056202b040d8105a08044216140d0907)]),(68179922794644,[(3,0x7003308011084)]),(102409231846165,[(8,0xe0026100b01074807a0834412e180d0482)]),(97631124708376,[(9,0x1900bc400e082e841140848821c28321211030a)]),(19805303906457,[(2,0x3020f104b)]),(108318089750812,[(2,0x288050a09)]),(53059121795742,[(4,0xd001d100a21091044)])] [(0,[(23,0x0)]),(115,[]),(0,[(20,0x73073000000073000000073073073073073000073000000000000000000)]),(0,[(21,0x73073000000073000000073073073073073000073073000000000000000000)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x73073000000000000000000)]),(0,[(16,0x73073073)]),(0,[(16,0x73073073073)]),(0,[(14,0x73073073073)]),(0,[(14,0x73000000073073073073)]),(0,[(14,0x73000000073073073073)]),(0,[(15,0x73073000073073073073073)]),(115,[]),(115,[]),(115,[]),(0,[(13,0x73073073073073073)]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(0,[(6,0x73000073073000000)]),(0,[]),(0,[]),(115,[]),(115,[]),(0,[]),(0,[]),(115,[]),(115,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified642 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 642] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 642]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 642]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 642] tree642 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN11.H1 := by
  intro m hm
  change m ∈ ([1296, 2208, 2368, 1284, 642] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified2208
  · exact verified2368
  · exact verified1284
  · exact verified642

end E19InsideTwelveTwoGroup162cd0e7e39cN12

namespace E19InsideTwelveTwoGroup162cd0e7e39cN13

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2320 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(36881611144578,[(23,0x700274011840ac101e0232a0134809a2055022680934048a014c8402404314088901c411a1417090b84144120a06010140)]),(17847236003203,[(20,0xe0006200301154402a022d0096601328099104c8426410d20288a064421a2083102a84854120a06170141)]),(92509572340612,[(22,0x38019a006c201e081aa00f5003a104504328119404ca0164c01e4407208b9015c500224110c0284814208609150309)]),(61649309173000,[(19,0x7001b10018408c041d201a88154207a0435009a6015220790854822a2805108a881142802048f0149)]),(84256874302473,[(18,0x3100f8401c103e021e82054088940348416404b108a88154302a141309068413412220495014c)]),(21441194104976,[(6,0x34009420c9402442061813024a)]),(14586137957521,[(5,0x14207a085c410e20570c01)]),(72681687603986,[(2,0x3100f1203)]),(32581653552277,[(2,0x250131206)]),(47829976996888,[(2,0x340011023)]),(13757991526809,[(3,0x62032a0092801)]),(83975472992410,[(2,0x2a00b024a)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2320 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2320] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2320]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 2320]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 2320] tree2320 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92704187914753,[(19,0x64033080f8203c083d2032880d4086a0215009a500322039040c480e210110298485c20960487014b)]),(12096241242627,[(18,0x31007820bc0455100a82094045a012ca00e441320288a064482e210d104c88154240e0617024b)]),(22140828162948,[(20,0xd0036100f040d8109a803d400e8411408ca026500b24407208b9015c500224110c028484c208609150309)]),(33270228358535,[(18,0x380098802a804d04068113280b9105c8212404f12088813c300a120308228242c0c2204890140)]),(57868570070025,[(17,0x19000c200e041f010f4402a081502228085402a90444809621110c0a8504c209a0911014c)]),(21441160568336,[(11,0x680131013808aa802d202a841928048a02c28320619024a)]),(84954891276561,[(7,0x6402e840f140c8846440b206050143)]),(100175920738834,[(9,0x18105a404d081a410920258820c281a104f0484)]),(108510968386711,[(4,0xd0015041e21170143)]),(44854566575128,[(5,0x1900bc204d200681091043)]),(101718921748633,[(9,0x1c005d0016020a900b14048841c411218150a0c)]),(101567659036826,[(2,0x301091025)]),(61683417764510,[(4,0xd001d100a20490a0b)]),(109232561889695,[(2,0x380170244)]),(17711413548212,[(2,0x380052087)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree656 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(45677700496770,[(23,0x700274011840cc101e0232a0134809a2055042681134049a024500a6600920218a044411a18150a0b84144120a06010140)]),(20892334281219,[(16,0xc401e082e88054104a022d0096601322099014450322083102a824140c2e04970141)]),(92509572340612,[(21,0x1a006c201e081b02135007a801d08228119404ca0164c01e4407208b9015c4822220f0c0285044208609150308)]),(110794256556295,[(13,0x1c004d005e08228203220b9013c48222115102a86014209204890140)]),(52863953569032,[(19,0x7001b20058808a2055081e810d40269103c822a2805120788854408a18030a008241c0c1e048f0149)]),(13888108639241,[(12,0xc80061007020f8087a4015100a82154042904548096104d024a)]),(40974417024145,[(11,0x6040a840f410ba012482162819108c88164282e10570302)]),(101021322850838,[(7,0x6802b080742079100c501a21131049)]),(45858132890775,[(4,0xc045d080a8099108b)]),(62438162914328,[(2,0x290031203)]),(48942362042521,[(6,0x3020f808291054820e24091044)]),(107478504919710,[(5,0x18083a2014441221091024)]),(47625550995871,[(4,0xc403d401621010244)]),(30255414368545,[(2,0x290151104)]),(73795080695847,[(2,0x3080f1026)]),(67741575951277,[(3,0x5201a44051089)]),(65028657742126,[(2,0x290011027)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified656 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 656] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 656]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 656]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 656] tree656 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(17853712007683,[(18,0x31001820bc0455102a82094045a012cc026501322099043450322083102a84854120a06170141)]),(74917386296196,[(22,0x3400d8802c201e081b0213808aa40150232808740239803c880e4117110788454410e20470c0284814208609150309)]),(12645101100560,[(17,0x1a004c2016041f0115480aa1065041e80973004940248412410914058604c2832120f0829)]),(63889797428242,[(13,0x18105c04252026840d4100a014c8096240711008820c281a090b0140)]),(6606768093844,[(4,0xa082ca02a22111084)]),(100239750504855,[(4,0xa043c500a1045014c)]),(80038921886744,[(8,0xc400e102e8411408489064410e20470908)]),(84126735704217,[(10,0x3400540859400c481221070c0c8605428321059014a)]),(39995007881370,[(2,0x284191085)]),(70479512289950,[(6,0x28805108488124282e1215082a)]),(54140783513654,[(2,0x308090149)])] [(0,[(23,0x0)]),(115,[]),(0,[(20,0x73000073000073073073073073000000073073000000000000000000000)]),(0,[(21,0x73000073000073073073073073000000073073073000000000000000000000)]),(0,[(19,0x0)]),(0,[(18,0x73000000000000000)]),(0,[(18,0x73000000000000000)]),(0,[(19,0x73073000073000000000000000)]),(0,[(16,0x73073073)]),(0,[(17,0x73000073073073073)]),(0,[(15,0x73073000073073073)]),(0,[(15,0x73000000073073000073073073)]),(0,[(15,0x73000000073073000073073073)]),(0,[(16,0x73073000073073000073073073073)]),(115,[]),(115,[]),(115,[]),(115,[]),(0,[(10,0x73073000000073073073073073073)]),(0,[(12,0x73073073073073073)]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(0,[]),(0,[]),(115,[]),(115,[]),(0,[]),(115,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN11.H2 := by
  intro m hm
  change m ∈ ([2320, 784, 656, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified2320
  · exact verified784
  · exact verified656
  · exact verified3328

end E19InsideTwelveTwoGroup162cd0e7e39cN13

namespace E19InsideTwelveTwoGroup162cd0e7e39cN14

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89933042466178,[(20,0xe004e80230819808ca804d102a809140299802484024043140888234302a14170828824140c02048f0140)]),(12354476151299,[(22,0x310018400c0806022a88054104a022d0096601328099104c8412405114028846441322059102a848540c2e04970141)]),(101272647799684,[(20,0xd0036100f0213808aa803d400e8411404c9803c880e4117202b8883c422a18050a028484c208609150309)]),(57868598905865,[(23,0x7001f100f8401c0856021e90054402a0444c002500d21059012c44322215108a88154302a120d0826824440c320495014c)]),(74217751730320,[(12,0xd002620269015420ca040ca012420920848a02c28321053024a)]),(102547068179601,[(11,0x68022840f410ba043d00924411208588164300610490142)]),(37503757956498,[(10,0x290134206a080500a6440b2085888044106140d0485)]),(41791006197908,[(7,0x7001f10155001a2004a02a44172081)]),(80038938663960,[(2,0x281091043)]),(83803674861722,[(2,0x2204b0a0c)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10493331651970,[(22,0x38013a00cd0046080f01194409a104d022680934048a014c84024105140888414411a18150a0b84144120a06010140)]),(3560027293059,[(20,0xe000620030801820ac0826022a88054045a012ca026411520288a06441062055090a824140c2e04950141)]),(106803357717380,[(22,0x3400d8403c10360426a00f5003a104502328099402c9401c840e4117202b8883c280a12070821824540c2604910143)]),(75460784950281,[(21,0x1c007c8006201f08038207c043d200a88054088a0214a01a420b202488864302a120d0826824440c320495014c)]),(38603269583378,[(12,0xc403e081b020b4809a10350402410b20258820c281a104f0484)]),(29146488256660,[(13,0x1a00cc4056100304198084a800ca02a4103202b8842440a218150901)]),(107435079017623,[(15,0x68017080b8105c0415080a820f40879404c840a280914028845c40a214130822)]),(62446752619544,[(7,0x6402e90034204a012450262047024c)]),(90572542726298,[(5,0x19009a4045042241031085)]),(71068217248795,[(2,0x320130a03)]),(88071696831134,[(4,0xc085c4212180b0246)]),(89357240974752,[(3,0x5041a180f0240)]),(85537541101623,[(2,0x34015480b)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73668892398083,[(20,0xc401e082f01154402a08250216808b40259404c8826420920298a064482e2083102a848540c2e04970141)]),(71618848791428,[(20,0xd0036401b100d8403c10360426a00f5003a104502328099402c9101c80ae220f09028411c122a06130248)]),(31480319839241,[(19,0x7001f20018401c103e021e90054402a0445010a500d21059012c412e181509068413412220495014c)]),(11792572568330,[(17,0x1c005d001e101f01055005a0814a00a440721068a024482a220d10428812420ae09110306)]),(35851632380430,[(8,0xc081d08065001140b89064411e20590904)]),(83013845278224,[(16,0xd0026100b0115480aa106502068097220c9082480aa280b120c8604c28320619024a)]),(23382233073937,[(6,0x32019810aa085d009220590c01)]),(12214990516754,[(9,0x18105a404d081a8201402988804281a09090140)]),(50587636086932,[(5,0x15001a2004442218150145)]),(92771566045338,[(2,0x290111025)]),(76006759083035,[(7,0x6800b20134408a201c410214070140)]),(17701744693918,[(4,0xc085d100a20490a0b)]),(79737579015331,[(2,0x2a00b0a0a)]),(75873426889510,[(2,0x380010a04)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4756836207105,[(22,0x32019840ac101d201a880d410ba0435010a6009220c9086482324059140a89024442e2109090b8412c12320619014b)]),(30936921185156,[(17,0x1a006c201e081b02134208a04550132600f208b89044441e208b0c0284814208609150309)]),(108377076379014,[(21,0x1a000c802e042701134204a08250112600128089085c82322815110b8840c410618110a068484420960915030b)]),(49072504835081,[(14,0x3800f8401c043d100a8413408898004a01a24130c0a8504c241a104d014c)]),(348355145869,[(11,0x7002f4005880ba4034c026240f110a8844c412609110145)]),(53446771223054,[(4,0xe001e201628190307)]),(37270436250515,[(2,0x288191046)])] [(0,[(23,0x0)]),(115,[]),(0,[(20,0x73073000000073000073073073073000000073073000000000000000000)]),(0,[(21,0x73073000000073000073073073073000000073073073000000000000000000)]),(0,[(21,0x0)]),(0,[(18,0x73000000000000)]),(0,[(18,0x73000000000000)]),(0,[(19,0x73073000073000000000000)]),(0,[(17,0x73073073073)]),(0,[(15,0x73000073073073)]),(0,[(15,0x73000000073000073073073)]),(0,[(15,0x73000000073000073073073)]),(0,[(16,0x73073000073000073073073073)]),(115,[]),(115,[]),(115,[]),(115,[]),(0,[(11,0x73000073073000000073073073073073)]),(0,[(12,0x73073073073073)]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(0,[]),(0,[]),(115,[]),(115,[]),(0,[]),(0,[]),(115,[]),(115,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(62791131341440,[(16,0xe004e102b0415810ac0455401e90134049a015cc022411111038843c301612170485)]),(53038033764867,[(19,0x700032019820bc0455102a82094045a012cc026441320288a064410620550c0284854120a06170141)]),(13344735140740,[(17,0x18403c10360426a00f5003a1045023280993007904544822220f0c0284814208e09150309)]),(99580986501638,[(17,0x19005c084e0226a0094804a102504128119208c8840c4106140d08288412c122a0617014b)]),(10039843097609,[(6,0x3800584079104c8416104d014c)]),(3986447031824,[(9,0x18402a405502068097300490824501614190823)]),(5790044935313,[(8,0xe003e040a840f4087a0124503220590a0b)]),(107872401482514,[(6,0x3010948098901c4402140d0140)]),(49639116163989,[(6,0x380098402a0834482e240d104b)]),(22402821836954,[(3,0x6021290111025)]),(6943953397147,[(5,0x14408a201c421e14070824)]),(70445149405854,[(3,0x5100a2049090a)]),(15267037315490,[(2,0x3080d1028)])] [(0,[(23,0x0)]),(115,[]),(0,[(20,0x73000073000000073073073073073000073073000000000000000000000)]),(0,[(21,0x73000073000000073073073073073000073073073000000000000000000000)]),(0,[(21,0x0)]),(0,[(20,0x73000000000000000)]),(0,[(20,0x73000000000000000)]),(0,[(21,0x73073000073000000000000000)]),(0,[(14,0x73073073)]),(0,[(15,0x73073073073073)]),(0,[(13,0x73073073073073)]),(0,[(13,0x73000000073073073073073)]),(0,[(13,0x73000000073073073073073)]),(0,[(14,0x73073000073073073073073073)]),(115,[]),(115,[]),(115,[]),(115,[]),(0,[(12,0x73073073073073073)]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(115,[]),(0,[(4,0x73073000000)]),(0,[]),(0,[]),(115,[]),(115,[]),(0,[]),(115,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN11.H3 := by
  intro m hm
  change m ∈ ([2336, 800, 776, 1282, 2688] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified2336
  · exact verified800
  · exact verified776
  · exact verified1282
  · exact verified2688

end E19InsideTwelveTwoGroup162cd0e7e39cN14

namespace E19InsideTwelveTwoGroup162cd0e7e39cN15

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(100057171464707,[(18,0x310078402c0455100a82094045a012ca0264413210490144500a2083102a848540c2e04970141)]),(71618851412868,[(20,0xc201e081b0213808aa803d400e8411408ca026500b24407208b9010c441e211509028410c122a06130248)]),(50102963251718,[(17,0x18206c084e0226a0094804a102504128119280890464420620830c088503420960915030b)]),(3849008076944,[(22,0x310138402c1066022a9015420ca040d012e5009220c9082482124055140589064420618130a0c8483c20a60499024a)]),(84954882133393,[(19,0x7001f0205808aa103d021e8049280b9042c80922817120b8845c40b2180308248245c0c0a04930142)]),(55096615088146,[(9,0x18807a404d0402805321008901c4402140d048b)]),(37066332742807,[(5,0x18805a803d201e42052021)]),(81138383412248,[(8,0xc105d1026410f120388844408e18030908)]),(85776003145881,[(8,0xe002e080aa00948059103441121419014a)]),(92771566014618,[(4,0xa4044a02e22051025)]),(71067811450267,[(5,0x14408a201c421e14070821)]),(3679487566239,[(3,0x7002e42130907)]),(76537978280225,[(2,0x3800b1104)]),(45777179842852,[(2,0x302154400)]),(89834890926377,[(2,0x220430a02)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64872799373827,[(19,0x6200f0417808aa20150412808340259804ca026441321049014450322083102884854120a0617024b)]),(57325197630340,[(24,0xd0036201b08078206c084d200e8411404ca021d00b2804730079101c822e405712088883c410e20470c0284814208e09150309)]),(667258194446,[(20,0xc8066102f080f8103a100d010a500121049043480822817120a88824411e20590a0a848242096060f024a)]),(14586140051729,[(13,0x1900cc805e022a840f410ba0124821622050c01848142092090d0249)]),(46961603945623,[(10,0x3100b8205c0415080a6001208b9010c500a10450143)]),(101716774494361,[(15,0x7001740058082a402ca0064415140489024442a2089102a8605420b2060d014a)]),(70478302827166,[(21,0x1c00bd001e400f0217808ba2015042e804522099085c821e4053110488124301614190a0b84154121e048d0141)]),(109232561889695,[(6,0x3801741099802c842624090907)]),(18979906882976,[(5,0x1840aa204c880224170144)]),(76537978267937,[(3,0x5202a42030240)]),(44929821869219,[(2,0x32003480a)]),(32167166356262,[(4,0xc20450432600b0a04)]),(3426335993895,[(2,0x3080f480c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(100056500376067,[(20,0xc8056200f0417808aa20150412808b40259404c88264209140c89064423221151041848540c2e04970141)]),(71585431196548,[(20,0xd0036100f040d8109a803d400e8411408ca026500b2440721099045c441e208b0a028484c208609150248)]),(81988797312390,[(24,0xd00064017040d8109c044d08128209408ca022500925011210b90464502a221710818820c3022140d09088414420960915030b)]),(33270167541127,[(17,0x1c004c40154026841140899405ca0124417210b9042448221805090184114121604890140)]),(57868597857289,[(15,0x7001f20018401c103e021e900544029082c8222241310888504c12220495014c)]),(55964162136970,[(8,0xe002e800f010550058a024410a060d0146)]),(89097857385100,[(5,0x1a004a402d102a2405110b)]),(44646341290510,[(9,0x18805c205e101f0207410194004483222090307)]),(100606031322640,[(5,0x18402a40548832280b030c)]),(37955700930708,[(2,0x380191105)]),(97631124708376,[(2,0x290031043)]),(99865592015132,[(2,0x302154402)]),(17702550000286,[(2,0x28805082a)]),(65234590654008,[(2,0x30207480b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1287199736320,[(17,0x1c009d005e082f0215808aa803d20268093402b980448822220710878485c0c1204970143)]),(18499150297474,[(20,0xe004e802301194409a104d022680934048a014cc012440721008a044480e208d0a0b84804208606110140)]),(53038050542979,[(19,0x700030209808aa20150116804b30099404c8826410d20288a06441062055090a84144120a06170141)]),(30936921185156,[(16,0xd0036081b02135003a406510328411408ca0164822e405712088883c240a1043048a)]),(2823960112646,[(21,0x19001c1036042701134204a082502328089402494044842e411914018840c4106140d09088412c122a0617014b)]),(96853008450824,[(17,0x19002c103d201a88154207a0435009a440f210b90454500a2215102285004209209070247)]),(31484614806537,[(3,0x4a01a120d024a)]),(27355522440074,[(8,0xc0415041a600722039011c42122049024a)]),(39033380054544,[(3,0x6401640550a0c)]),(29429544932497,[(5,0x1a00aa085c50322059024b)]),(55095941247890,[(6,0x2901341008902c4106204b0907)]),(76975512598676,[(6,0x2a003440094054442221090a09)]),(40146270593177,[(2,0x250031204)]),(66142766157978,[(2,0x2a00b2102)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 580, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 580, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 580, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN11.H4 := by
  intro m hm
  change m ∈ ([2816, 1288, 770, 2240] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified2816
  · exact verified1288
  · exact verified770
  · exact verified2240

end E19InsideTwelveTwoGroup162cd0e7e39cN15

private theorem E19InsideTwelveTwoGroup162cd0e7e39cN11.checked : E19InsideTwelveTwoGroup162cd0e7e39cN0.H3 := E19InsideTwelveTwoGroup162cd0e7e39cN11.main E19InsideTwelveTwoGroup162cd0e7e39cN12.checked E19InsideTwelveTwoGroup162cd0e7e39cN13.checked E19InsideTwelveTwoGroup162cd0e7e39cN14.checked E19InsideTwelveTwoGroup162cd0e7e39cN15.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup162cd0e7e39cN16

private def H1 : Prop := ∀ m ∈ [548], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 82, 140] ++ [m])

private def H2 : Prop := ∀ m ∈ [276], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 82, 140] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([548, 276] : List Nat).all (fun m => (([548] : List Nat).contains m || ([276] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19InsideTwelveTwoGroup162cd0e7e39cN0.H4 := by
  intro h1 h2
  intro m hm
  change m ∈ ([548, 276] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19InsideTwelveTwoGroup162cd0e7e39cN16

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup162cd0e7e39cN17

private def H1 : Prop := ∀ m ∈ [1296, 2240, 2336, 1284, 642], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 548] ++ [m])

private def H2 : Prop := ∀ m ∈ [2320, 784, 656, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 548] ++ [m])

private def H3 : Prop := ∀ m ∈ [2368, 832, 776, 1282, 2688], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 548] ++ [m])

private def H4 : Prop := ∀ m ∈ [2816, 1288, 770, 2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 82, 140, 548] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([642, 656, 770, 776, 784, 832, 1282, 1284, 1288, 1296, 2208, 2240, 2320, 2336, 2368, 2688, 2816, 3328] : List Nat).all (fun m => (([1296, 2240, 2336, 1284, 642] : List Nat).contains m || (([2320, 784, 656, 3328] : List Nat).contains m || (([2368, 832, 776, 1282, 2688] : List Nat).contains m || ([2816, 1288, 770, 2208] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup162cd0e7e39cN16.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([548] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 82, 140, 548] [642, 656, 770, 776, 784, 832, 1282, 1284, 1288, 1296, 2208, 2240, 2320, 2336, 2368, 2688, 2816, 3328] [112, 0, 0, 112, 0, 0, 0, 0, 8, 112, 112, 112, 112, 112, 112, 112, 0, 0, 0, 0, 112, 112, 384, 112, 1568, 0, 0, 1568, 0, 0, 0, 112, 112, 112, 0, 0, 112, 112, 112, 112, 112, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup162cd0e7e39cN17

namespace E19InsideTwelveTwoGroup162cd0e7e39cN18

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(61618969465218,[(21,0x1c009d006680231017840cc10660232881540489802450222407104688134302a1417090b8415c20a2088f0308)]),(29837543773060,[(21,0x18403c104604268411408ca022d00b2600f28039205c822e4057140089044280a1213082182454110206130145)]),(49622207695881,[(16,0xe003e4003100f8401c043d0222805528069202c809618150a0984834209a0911014c)]),(103702448156813,[(23,0x700234005880bc201e042301114806a2045081a81094048a0144c026500312078844c412620530a018480c1222088b0145)]),(53447308085774,[(11,0x64033100b8103a200d010a410d20208823c40a608850307)]),(73964069636369,[(12,0xc805e0826840f402b9204482164051108c88164301a10490302)]),(9208715858074,[(16,0xe0006402710018084a40450122804f2401908148206210910458812c20a60895030c)]),(64340004329761,[(4,0xc205c840624010487)]),(89629694016803,[(6,0x3040f8105a042c840218150a0a)]),(91593492312616,[(2,0x30415480c)]),(105766834610473,[(2,0x284072108)]),(2511099110700,[(2,0x2420b140a)]),(94127473570996,[(2,0x29019140b)]),(68455353227458,[(2,0x2900b2029)]),(100425496500559,[(2,0x28801210a)])] [(0,[(25,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3005186648576,[(20,0xe004e802f0417810ac0455401e90134049a015cc0224817210890444481e2207108b8485c112e06090143)]),(49479638684163,[(19,0x6082f010d5005a20150412808b40259204c8412410d20288a06441062055090a84144110a06170141)]),(29837543773060,[(23,0x6082302135003a406510328411408ca026500b2600f240b9081c822e405712088883c280a1213082182454110206130143)]),(110353608638728,[(18,0x3800da00bd0056081f01155002a2055011a5001202a8903c441621050a008482c120e060f0149)]),(28838914952201,[(12,0xe003e40029005408894034282a120d082482444112a0615014a)]),(99034852497547,[(18,0x38007900cc0815201288074203a0855010e60032801920048406410312028846440b212150440)]),(9466838026766,[(11,0x6800f20198103901045032208f102c85054209e090f0442)]),(54806770975635,[(7,0x6800720094207a046500b250031024)]),(76749494823317,[(9,0x1c000a403d041a810140208a014420e104b0482)]),(36297979895961,[(7,0x70016900b4105a042ca00620890a0a)]),(62845305020570,[(2,0x250171405)]),(47093330848028,[(2,0x301014206)]),(21587748930206,[(2,0x2208d0487)]),(41519895066912,[(2,0x2840d140b)]),(46747820906785,[(2,0x340174105)]),(67737314140452,[(2,0x284051048)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(6303587312000,[(21,0x1c009c4036102f0215808aa803d20268093402b980449016421120888881c422e180d0a068485c209a088b0303)]),(9057585430787,[(20,0xe0006802b10018400c0826022a88054045a012cc0265013208690144500a2099102a84854120a06170141)]),(91376908931972,[(18,0x340178403c084d401ea0074208a0464c01e481721039011c441e140509098410c122a08810303)]),(6690278475016,[(10,0x340115002a4034a0022215102285054120e08930149)]),(90407271140105,[(9,0x14802a0444a01a480b20258605420920299014a)]),(32852932172682,[(11,0x6020a840540889400c900e40471084882144092180f0146)]),(36637584398475,[(15,0x6101e88074203a0855008a600328019200484064103108c88414408a18010440)]),(93063590621196,[(13,0x1a006c402d20168815408a8a004442e2105104286004281a120b0826)]),(19591497661071,[(7,0x602068417410b9084c411a14030488)]),(36550889152656,[(8,0xd003620268419410b9083c80aa280b0829)]),(36843069784980,[(2,0x220470901)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(67071822631427,[(16,0xc401e082f01154402a08250096601328099204c821a4051140c88154242a06170141)]),(29837543773060,[(20,0xc201e082302134208a04650086600f28039205c840e411712088883c280a121309038410c122a06130149)]),(27013215922950,[(20,0xd0006401702138089a102504128119402498004a0224217140a8840c3022140d09088414420960617014b)]),(27635208197511,[(11,0x7001310058208a4014c02a6009108686014240610450140)]),(101248278496520,[(11,0x7001b08114806a205504162803120788854408a14010307)]),(2552707160203,[(8,0xc203e040a8807420389014422220590c00)]),(62243392719374,[(8,0xd001e20168803120c8882440b212090827)]),(72368056318095,[(4,0xc0464481a22030c08)]),(54039995899024,[(3,0x6022a81031023)])] [(0,[(25,0x0)]),(0,[(22,0x70)]),(112,[]),(112,[]),(0,[(19,0x0)]),(0,[(18,0x70000000000000)]),(0,[(19,0x70000000070000000000000)]),(0,[(18,0x70070000000000000)]),(0,[(16,0x70070070)]),(0,[(15,0x70000070070070)]),(0,[(15,0x70000070000070070070)]),(0,[(16,0x70000000070000070070070070)]),(0,[(15,0x70000070070000070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(11,0x70000070070000000070070070070070)]),(0,[(12,0x70070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree642 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(61619042335106,[(19,0x700274019a008c405e10330419808ca80352026809114088901c441a208d102686054282e09150308)]),(4280220746243,[(24,0xe0006802b10078400c105e082b01155005a402d102a82094045a012cc026420920868a06448322059102a86014242a06170141)]),(82614101906308,[(17,0x18109a801d08228119402c9803c902e4207208a89044441e18010a028481c122a06130143)]),(10216412849669,[(10,0x3400b9001c0415042220950c0685064242a0617014a)]),(13287348274440,[(2,0x288150a00)]),(2002951346315,[(11,0x7000f080f8102a401d100e8215108c88164300a14090305)]),(53447266142734,[(8,0xc081d1006810f140c88824411e20590904)]),(100348053214353,[(5,0x1a00aa103c423220590142)]),(45200337187346,[(4,0xc403e081a210b0907)]),(102581039114645,[(2,0x28107104b)]),(105766297747753,[(2,0x284071044)])] [(0,[(23,0x0)]),(0,[(22,0x70)]),(112,[]),(112,[]),(0,[(20,0x0)]),(0,[(21,0x70000000000000000000000)]),(0,[(20,0x70000000000000000)]),(0,[(16,0x70070070)]),(0,[(16,0x70070070070)]),(0,[(14,0x70070070070)]),(0,[(14,0x70000070070070070)]),(0,[(15,0x70000000070070070070070)]),(0,[(14,0x70000070070070070070)]),(112,[]),(112,[]),(112,[]),(0,[(13,0x70070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(6,0x70000070070000000)]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified642 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 642] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 642]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 642]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 642] tree642 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN17.H1 := by
  intro m hm
  change m ∈ ([1296, 2240, 2336, 1284, 642] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified2240
  · exact verified2336
  · exact verified1284
  · exact verified642

end E19InsideTwelveTwoGroup162cd0e7e39cN18

namespace E19InsideTwelveTwoGroup162cd0e7e39cN19

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2320 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23349894415747,[(22,0x38001a000c4006100301154402a022d0096601328099043480a22819120c8843441062059102a84854110a06170141)]),(89760793271172,[(22,0x38019a006c201e081aa00f5003a104504328119404ca0164c01e4817208b9015c5002241109028410c122a08810309)]),(45396492588549,[(16,0xd0056200b01074806a10550422809140289202c821620430c068506412120617014a)]),(66063906406792,[(18,0x3800d8800c2046022aa0054806a2055011a601528009085480aa2115104a88114280209070149)]),(81611174448137,[(19,0x7001f040f808aa08150222600128069202c8416404b120a88454412a20550c0a8504c241a1049014a)]),(11039629646091,[(11,0x6201290094403a101d020a420512028846430020881014a)]),(71022309411342,[(5,0x18203a200c282a104f0442)]),(10795404638863,[(5,0x1420ba015ca01e42131046)]),(18855623792784,[(5,0x18206a40548412280b0a0c)]),(9907553411481,[(3,0x5401220890c0a)])] [(0,[(25,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2320 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2320] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2320]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 2320]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 2320] tree2320 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29496496409089,[(17,0x1900cc2056080e90194406a0214a006481520818a0544812210110298485c20960619014b)]),(58275729609219,[(18,0x31007820bc0455100a82094045a012ca00e481320288a064482e2083102a8481c110a06170141)]),(19392049093508,[(20,0xd0036100f040d8109a803d400e8411408ca026500b24817208b9015c5002241109098410c122a08810309)]),(21213142361605,[(16,0xd002e400710054806a10550422809140289202c82164053102185064120e0617014a)]),(27780454847879,[(20,0xe0026200b04115009a080d0226809340299405c9016404f120888454409e1805090184114121608890140)]),(92452184425736,[(8,0xe00361022a005440aa0834820e14010307)]),(55222870215689,[(9,0x19000c083d082a8111208888444302a1413014c)]),(81717544360075,[(14,0x380079007c203e040a90094403a101ca0064103104b88164300208810305)]),(15760824545421,[(12,0xe005e800b01114806a1034500e211310498814c280609110445)]),(44651215063566,[(2,0x340074401)]),(82755867693329,[(2,0x340150c06)]),(98625387371026,[(2,0x220830827)]),(97870631051417,[(6,0x301055004a042c41121815082c)])] [(0,[(25,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree656 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38155957881345,[(19,0x6801f20198807c2056080e90194406a1035010a804d240a9040c4812210110298412c122a0895014b)]),(23090015541763,[(22,0x31007820bc0856022a88054104a022d0096601320869014450322419108c8820c40b220550c038501c110a06170141)]),(89760793271172,[(21,0x1a006c201e081b02135007a801d08228119404ca0164c01e4817208b9015c4822220f0a088410c122a08810308)]),(65193607472645,[(11,0x6800b20038802a40350422600324058885c28320907030b)]),(57261370934536,[(15,0x7001b20058808a801490064115202b8903c442a20450c0185004120e060f0149)]),(14437864453129,[(13,0x19000c403e1007020f8087a4015042a8111240590124302a104d014c)]),(101022347143946,[(16,0xe002e800f080f8082a402d0816811130049201c5012220d1084882144092180f0487)]),(28940986081419,[(2,0x380070440)]),(53447308085774,[(4,0xa200c503222090827)]),(63660846056339,[(2,0x220970824)]),(45094071345305,[(4,0xe002e020aa009082c)])] [(0,[(25,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified656 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 656] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 656]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 656]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 656] tree656 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23349927969283,[(21,0x1a000c400610030417808aa20550412808b40259804ca026410d140c8906442322083102c88154242a06170141)]),(73818007311236,[(22,0x310058403c084e022a90054103a0465010e805930079205c840e4117202b8883c422a140509098410c122a06130143)]),(624936856582,[(20,0xc1036042701134808a1025041281194044a0124a0224217140a8840c411618110a068484420960617014b)]),(39675627341064,[(8,0xc103d201a881528008903c442a20450a00)]),(37737076103307,[(10,0x302054400a101d02226003120c89014409a18050826)]),(13894457409548,[(5,0x1a006a2054442e18010905)]),(71039482596622,[(3,0x6800e14150827)]),(80278445007001,[(2,0x22089082c)])] [(0,[(23,0x0)]),(0,[(22,0x70)]),(112,[]),(112,[]),(0,[(19,0x0)]),(0,[(18,0x70000000000000000)]),(0,[(19,0x70000000070000000000000000)]),(0,[(18,0x70070000000000000000)]),(0,[(16,0x70070070)]),(0,[(17,0x70000070070070070)]),(0,[(15,0x70070000070070070)]),(0,[(15,0x70000070070000070070070)]),(0,[(16,0x70000000070070000070070070070)]),(0,[(15,0x70000070070070000070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(10,0x70070000000070070070070070070)]),(0,[(12,0x70070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN17.H2 := by
  intro m hm
  change m ∈ ([2320, 784, 656, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified2320
  · exact verified784
  · exact verified656
  · exact verified3328

end E19InsideTwelveTwoGroup162cd0e7e39cN19

namespace E19InsideTwelveTwoGroup162cd0e7e39cN20

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55781744257536,[(21,0x1c009d005e202b0417810ac0455401e90134049a015cc0224817210890444481e220710828485c110606090143)]),(40943422636291,[(18,0x38001a000c4006082f01154402a022d0096601328099043480a22083102a84854120a06170141)]),(38633636795268,[(30,0x340078803c104604270207808aa803d400e8411408ca026500b2600f28039205c900e4207208b9015c4822220f108a8601c280a1207082182454110206130143)]),(45407230010885,[(10,0x340158082a4035082a420b10218603428320907014a)]),(57408070910216,[(8,0xe0045102a4817210b8903c420a20490a00)]),(37630713007113,[(12,0xe003d200a811124059082c80962095102a86054241a1049044b)]),(36550889250960,[(15,0x6801b10138206c0455102e8419410b9402480aa2215108188254283210530448)]),(21157774075031,[(2,0x2820f3000)]),(89424528615836,[(7,0x5041a481112058822c4086180f048b)]),(107276754492189,[(5,0x18105a203d041e41131023)]),(100731114439326,[(2,0x302071044)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree832 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(26436249401730,[(25,0x1c009d006680231017840cc10660232a0134809a2055082681134048a014c820a4043108288234302a1417082b824541222088f0308)]),(14295264498179,[(19,0x6200f0417808aa20150412808b40259404c8412410d20288905c44122099102a84854110a06170141)]),(73818008884100,[(20,0xc201e0426a00f5003a104502328099402c94014840e4117202b8883c280a121309038410c122a08810143)]),(30879492375816,[(15,0x7001b20058408a4035101a840f404694004822a240f110a881142802060f0149)]),(72815082474505,[(12,0xe003e400308034802a04448416404b120986054241a104d014c)]),(90513637382283,[(14,0x320198407c081520128807410a9400c84062419108c8825c40b218010440)]),(35855116896782,[(4,0xd001c482a20590904)]),(40697869912596,[(8,0xc04650212220b108888144302a12030145)]),(109035893925015,[(6,0x3400b41078504c208a09050143)]),(40147757845528,[(3,0x4480e20470488)]),(21551243350686,[(5,0x1a003c801d008a22090487)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified832 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 832] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 832]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 832]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 832] tree832 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47639260350977,[(16,0xc8066102b0407480ca20350202804d280192054502a240910298502c242e104b014b)]),(75867915653635,[(20,0xc401e082f01154402a08250216808b40259404c9026420920298a064482e2083102a84854110a06170141)]),(39675626292488,[(18,0x3800d9002c2046081f01115002a4035102a808d28008903c441620450a008482c120e060f0149)]),(28834619984905,[(15,0x7001f20018401c103d200a811124059082c809620970c0a8412412220615014c)]),(15262889366410,[(19,0x7001740078106c0415401682054088a0114a00a2809120a88834410a20490c078415c121e060d0146)]),(99309864622219,[(16,0xe001e801f20198407c0816021e90094403a101d042a8087280192004840618010440)]),(44652017224334,[(9,0x1a003c081d010a404110478502c2416104f0442)]),(21183218108689,[(6,0x2840f140c88164240a10490486)]),(89074538029209,[(6,0x2a009410592044841e1419044b)]),(66351608406431,[(6,0x3100f5005a105480ae208b0480)]),(108320472049953,[(4,0xc405490062209044c)]),(44953851102242,[(4,0xa100480a622090144)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46985651758208,[(23,0x7002b4017880ac205e082f0215808aa404d102e8417404b98044902e421120889015c481e2207108b86034242e090b0143)]),(2971610958337,[(17,0x1900cc2056080e880d4206a085d010a600328019205482062409110b88424242e104b014b)]),(73818007311236,[(21,0x19006c4036100f04118109a081d022a808730079205c840e4117202b8883c4116140509098410c122a06130143)]),(110026335432070,[(15,0x68003200b8206c084e0226840941048a054420620830c08850342422104b030b)]),(30517101897095,[(7,0x700338009408989044301214050824)]),(101243983594760,[(7,0x7001a9001440a94004412614010307)]),(46495524457481,[(2,0x3010f2806)]),(56492384689034,[(4,0xe002e041a50051404)]),(53447271386510,[(3,0x6201628190144)]),(106666724073625,[(2,0x2900b1404)])] [(0,[(23,0x0)]),(0,[(22,0x70)]),(112,[]),(112,[]),(0,[(21,0x0)]),(0,[(18,0x70000000000000)]),(0,[(19,0x70000000070000000000000)]),(0,[(18,0x70070000000000000)]),(0,[(17,0x70070070070)]),(0,[(15,0x70000070070070)]),(0,[(15,0x70000070000070070070)]),(0,[(16,0x70000000070000070070070070)]),(0,[(15,0x70000070070000070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(11,0x70000070070000000070070070070070)]),(0,[(12,0x70070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83132096520832,[(17,0x1c00ac803e102f0417810ac0455401e8093402b980449016420720888881c421e180b090b)]),(58534249726467,[(21,0x1c000c806610030417808aa20550412808b40259804c80a22819120c8846441062059102a86014242a06170141)]),(12245357728644,[(21,0x18403c10460426a00f5003a104502328099402c9803c902e4207208a89044441e1405090384114122a06130143)]),(97381963246086,[(13,0x19005c044d201284094104a0464420618110a068414420960617014b)]),(11242433940489,[(4,0xe0015200a60010824)]),(28940986226827,[(5,0x18102a4025080e2405102c)]),(97427773196814,[(8,0xc081d20068803140c88824411e12090827)]),(3591029970065,[(5,0x1c007a043c503220590a0b)]),(45091923927193,[(5,0x14205a042c4112140d082c)]),(2545906886043,[(2,0x288170a03)])] [(0,[(23,0x0)]),(0,[(22,0x70)]),(112,[]),(112,[]),(0,[(21,0x0)]),(0,[(20,0x70000000000000000)]),(0,[(21,0x70000000070000000000000000)]),(0,[(20,0x70070000000000000000)]),(0,[(14,0x70070070)]),(0,[(15,0x70070070070070)]),(0,[(13,0x70070070070070)]),(0,[(13,0x70000070070070070070)]),(0,[(14,0x70000000070070070070070070)]),(0,[(13,0x70000070070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(12,0x70070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(4,0x70070000000)]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN17.H3 := by
  intro m hm
  change m ∈ ([2368, 832, 776, 1282, 2688] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified2368
  · exact verified832
  · exact verified776
  · exact verified1282
  · exact verified2688

end E19InsideTwelveTwoGroup162cd0e7e39cN20

namespace E19InsideTwelveTwoGroup162cd0e7e39cN21

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(102516073791747,[(18,0x380018800c2006041301154402a022d00965013208690144500a2083102a84854120a06170141)]),(4491254203656,[(16,0xe00361023040f5002a4035102a808d20838903c441620450a008482c120e060f0149)]),(99309730404491,[(21,0x1c003c4026101f02054804a201d080e821540439400c9002420320819013448322405108c88164300208810305)]),(12386922835980,[(22,0x3100b8406c10660212a0155006a402d102a8115404aa015482264047140089014442e21051042860042416104d0447)]),(44651215063566,[(6,0x308178203c081ca00222090827)]),(108961177156239,[(15,0x60206a017420ba085d00ae500f24019084c440614150a018484c122208910144)]),(1263437764752,[(11,0x6081a841940819082480aa280b10818506420a606150147)]),(80278445007001,[(16,0xe002e081b020f8082a80250416810b280192044842a2809104486054283210590147)]),(88373561446554,[(4,0xc0424900622051025)]),(4778999194015,[(4,0xa10550202208b1025)]),(53545731852715,[(2,0x21043048c)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(61622744339842,[(22,0x38013a00cd004610330407808ca20550826809140299802480862811120388804411a204d0c0a8505c20a208950308)]),(67070480452099,[(20,0xc401e082f01154402a08250106804b30099404c9026420920869014450322419104188144242a0885030b)]),(52927310500740,[(23,0x6801b100d8403c1036042688014208a026500b2600f240b9045c80ae241111038821c280a1213090384114122a06130143)]),(75203596812552,[(16,0xe0036802b08118207c0455201a601728009045480aa240f110a88124120e060f0149)]),(68039447499658,[(10,0x340078106a0814a0064107140488124301e10570146)]),(81717541214347,[(17,0x1c003c8066101f02054804a2005080e821540439400c90024203208186014209a08810305)]),(671543724686,[(5,0x1900c901042816120b0144)]),(12387125086481,[(5,0x1900bc0455042e12050486)]),(46946639029399,[(3,0x5040e42050a09)]),(97868483633305,[(3,0x5201628091044)]),(61985270321306,[(4,0xc804d00a242050483)]),(82859223527976,[(2,0x380150905)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(41487959401600,[(21,0x1c00ad0056202b0817810ac0455401e9013402b9202c8422411112078881c422e180d0a068485c209a088b0143)]),(105599510067586,[(21,0x1c009d0046202f0819820cc0465401a809120828a044480e220d108288234302a1417082b84144122a088f0308)]),(101037262865667,[(19,0x7000340018800c2006082f02094402a022d0096501320868a064482a2115104184854110a06170141)]),(21041450750852,[(22,0x308078208c084d401e8411408ca026500b25007240b9081c822e241111078822c280a1207082182454110206130143)]),(79789774056838,[(24,0xd00064017040d8089a1025041281194044a0124a022481524059085c82322815108186044281a121108288412c122a0895030b)]),(27635170448391,[(3,0x6200a84114089)]),(48471719314696,[(9,0x19002c103d201a8815104985004120e060f0149)]),(99309864622219,[(5,0x18407a201d042a42031202)]),(93201027543692,[(4,0xc0425102a22170826)]),(45784507620750,[(3,0x6200e82031047)]),(2752319740193,[(2,0x29015140c)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111856703578496,[(20,0xe004e10170215808aa803d20268093402b980449016421120888903c440e21170c058485c209a088b0303)]),(40942080460163,[(21,0x1c000d00061003010d4402a022d0096601328099043480a22819120c8846441062059102a84854110a06170141)]),(47429729981316,[(20,0xd005e100f02135007a801d0822811930079401c902e4207208b9015c481e220f09038410c110206130143)]),(101523156402440,[(15,0x7001b40158105a8015201a881540469400480aa240f110a88124120e060b0149)]),(28834619984649,[(15,0x640029005408898004a016480b21059012c302a120d0824824440c2a0299014a)]),(81717544327307,[(16,0xc8065100e8407410aa021cc006500324009080c82062405108c88164300209110440)]),(53447308085774,[(7,0x6040e900344018a0644412208f0827)]),(29980382778513,[(9,0x1a008c2055081e821740878a06440b2180d0824)]),(41962669523860,[(7,0x60232840f4107a043c808e20850480)]),(38257496906776,[(5,0x1900ba0124842a28130488)]),(36295832477849,[(4,0x9085441121811082c)]),(10137466365338,[(2,0x248031045)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2208] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 82, 140, 548, 2208]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 82, 140, 548, 2208]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 82, 140, 548, 2208] tree2208 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN17.H4 := by
  intro m hm
  change m ∈ ([2816, 1288, 770, 2208] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified2816
  · exact verified1288
  · exact verified770
  · exact verified2208

end E19InsideTwelveTwoGroup162cd0e7e39cN21

private theorem E19InsideTwelveTwoGroup162cd0e7e39cN17.checked : E19InsideTwelveTwoGroup162cd0e7e39cN16.H1 := E19InsideTwelveTwoGroup162cd0e7e39cN17.main E19InsideTwelveTwoGroup162cd0e7e39cN18.checked E19InsideTwelveTwoGroup162cd0e7e39cN19.checked E19InsideTwelveTwoGroup162cd0e7e39cN20.checked E19InsideTwelveTwoGroup162cd0e7e39cN21.checked

namespace E19InsideTwelveTwoGroup162cd0e7e39cN22

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree276 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 6,
finish [(26538874674052,[(20,0xd0036100f040d8109a803d400e8411408ca026500b2600f240b9085c822e4057120884814208609150309)]),(20103430313477,[(16,0xd002e400710054806a10550422809140289802c8416410b12018603428320907030b)]),(72660976174344,[(21,0x1c006c80161023040f5002a4035102a808d300a94004842a4117208a8a00c481e2115102285004120e08830307)]),(3443847303305,[(17,0x1c007c8006201f010f5002a4015080a81114022940349016420b20248a004302a12190826)]),(98276017251210,[(13,0x1a003c0836020a8111402298024a0062809108888124301e10570306)]),(39386346690699,[(13,0x18407c0815201288074203a0854c006500324009080c422220590440)]),(55268076992785,[(12,0xd005608270115410ba021c50322119102c86034240a1049044b)]),(38257496892440,[(4,0xc400e022e24071023)]),(18153890095513,[(7,0x6041f010540859010c420e140d0448)]),(59236461367450,[(4,0xc4005009e210b0443)]),(81195057291295,[(2,0x28213202b)]),(46198333526305,[(2,0x248030a0a)]),(28849464312995,[(3,0x6202a88132020)]),(103460704559396,[(3,0x6801288010824)]),(15168050596651,[(2,0x301154406)]),(76281390582063,[(2,0x288070902)])] [(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(72279504029059,[(22,0x38001a00ac4006100304158104c0455100a840b4105a022d00966013280390434812a2819108688154242a0905024a)]),(2511244269061,[(16,0xd0016400710054806a1055042280513005940348216408b1201860342832120d0483)]),(97450988680201,[(21,0x19000c403e1007040f8107c043d040a8111402a9800490164115204590124482618150a0984864209a09030249)]),(63091645156234,[(14,0x3800ba003c04150222500520409015c5012210910248603c28061057024a)]),(10254676471949,[(21,0x1c00bd0016100f0417810bc0445401a900d4206a0845011a60132802901144822211310298503c1222088b0247)]),(108176034595731,[(11,0x640171009440ca103d00b24103202185024240a10490440)]),(38257497017368,[(8,0xc805d20068411404492004502620470908)]),(89624293812377,[(5,0x15004a022c812e1815082c)]),(67826395949210,[(4,0xc4005401648032081)]),(30070375713181,[(3,0x7000a48131083)]),(26668837846432,[(4,0xa8015021a12090443)]),(98978227424419,[(2,0x288131201)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 6,
skip 6,
skip 799,
skip 799,
finish [(32586247347204,[(19,0x6801b200f8403c10360426a0074400a104502328099402c9205c822a405714008903c409e09150309)]),(11307337291269,[(14,0x340059001c4015201a84114108a0144c016420b208590204301a0907030b)]),(28399634720774,[(8,0xc404e081a8209240590804502a2103030b)]),(35981441905673,[(16,0xe003e400308038207a08150222600124019082c809624130c0184864209a09030249)]),(98276017251210,[(15,0x7001740078809c0836020a900540229041c808a2809108888124301e060d024a)]),(55268077353233,[(15,0x6802b20178209c0856022a840f410ba021c82164057108c881643006088d0302)]),(47053590045720,[(6,0x301174801a0124900242152026)]),(44544317073817,[(9,0x1c005c04154012880b40259085430220891024a)]),(59236461367450,[(4,0xc4005202260030443)]),(29864259246493,[(2,0x28119044b)]),(105773548027296,[(2,0x224170449)]),(24295330586916,[(2,0x310094400)])] [(0,[(25,0x0)]),(0,[(24,0x320000000)]),(0,[(22,0x320320)]),(0,[(20,0x320320320)]),(800,[]),(800,[]),(0,[(20,0x320320)]),(800,[]),(800,[]),(800,[]),(0,[(16,0x320000000000320000000000320000000000320000)]),(0,[(14,0x0)]),(800,[]),(0,[(13,0x320320000000000320320000000000320000)]),(0,[(13,0x320320000000000320320000000000320000)]),(0,[(13,0x0)]),(800,[]),(0,[(7,0x0)]),(800,[]),(0,[(6,0x320320000000000)]),(0,[(6,0x320320000000000)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(0,[]),(800,[]),(800,[]),(0,[]),(0,[])],
finish [(46777214975362,[(23,0x700274011840cc101e04330119440aa104d022680914029980248402408920218a044480e1417090084144120a088f0308)]),(94158906891140,[(21,0x1a006c201e081b02135007a801d20328801408ca026500b2600f22039045c80ae2801120884814208606130248)]),(2534866587781,[(13,0x19002c4015201a84154108a01448832420b208585064120e0617024c)]),(79858827801609,[(8,0xe003e4003100f8087a08150222404b0249)]),(54123770225418,[(9,0x1c005c203e020a44072083884444092060d024a)]),(55849615959064,[(4,0xc805e200688130442)]),(44544317073817,[(5,0x1500491054820e14190448)]),(58995943198874,[(3,0x5202282110443)]),(79522533777823,[(2,0x2a00b0480)])] [(0,[(23,0x0)]),(0,[(22,0x327000000000)]),(0,[(24,0x327327000000000)]),(0,[(22,0x327000000327)]),(807,[]),(807,[]),(0,[(20,0x327327)]),(807,[]),(807,[]),(0,[(16,0x327000327000327000327000327000327000327000)]),(807,[]),(0,[(14,0x0)]),(807,[]),(0,[(13,0x0)]),(807,[]),(0,[(13,0x0)]),(807,[]),(0,[(7,0x0)]),(807,[]),(0,[(6,0x0)]),(807,[]),(0,[(6,0x0)]),(0,[(6,0x0)]),(807,[]),(807,[]),(0,[]),(807,[]),(0,[]),(0,[]),(807,[]),(807,[]),(0,[]),(0,[])],
skip 6,
skip 6,
skip 6,
skip 6,
skip 7,
skip 7,
skip 6,
skip 6,
skip 7,
skip 7,
skip 7,
skip 7,
skip 6,
skip 6,
skip 6,
skip 6,
skip 383,
skip 6,
skip 799,
finish [(111238362505600,[(16,0xe004e101701155007a404cc022480b22089084482224097108786034241a06070244)]),(67737467655172,[(10,0x3400d8109a2004902e4407140089044409e09150309)]),(99268267513349,[(12,0xd00164006841141089802c8416410b20408900c301a0907030c)]),(98768378898438,[(7,0x640170213808c9100484024101140a)]),(46582474244360,[(11,0x6802f021528009105c5006240f10828241c1106060f0247)]),(27082810201097,[(13,0x1c007c80061007010f5002a4015080a811124059012c302a09030249)]),(27909423176586,[(6,0x3020d20238603c20ae060d024a)]),(108048930322705,[(11,0x6402f0115410ba021c8422410b20288a06440b2088d0249)]),(40347627709332,[(5,0x1440098044820640470440)]),(54997225235619,[(2,0x288132100)])] [(0,[(25,0x8000000000000000008008008008008008000000000000000000000000000000000000000)]),(0,[(24,0x8000000000000008008008008008008000000000000000000000000000000320000000)]),(0,[(22,0x8000000000000008008008008008008000000000000000000000000000320320)]),(0,[(20,0x8000000000008008008008008008000000000000000000000320320320)]),(800,[]),(800,[]),(0,[(20,0x8000000000000008008008008008008000000000000000000000320320)]),(800,[]),(800,[]),(800,[]),(0,[(16,0x8000000000008008008008008008320000000000320000)]),(0,[(12,0x0)]),(800,[]),(0,[(11,0x320000000320320000000000008008)]),(0,[(11,0x320000000320320000000008008008)]),(0,[(12,0x8008008008)]),(0,[(11,0x328008008008008008)]),(800,[]),(800,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(0,[]),(0,[]),(0,[]),(800,[]),(0,[]),(8,[])],
finish [(5695983663616,[(13,0x1c009c105e022aa00f4809980449016441120889025c501e21170304)]),(32586247347204,[(19,0x6801b200f8206c084d400e90194400a104502328099240b9101c822e4057120884814208609150309)]),(99268267513349,[(12,0xd00164006821130059082c82164081120185064120e0881030b)]),(27086564635657,[(11,0x64003040f80879800448261413090a84134120608970249)]),(27703264746378,[(9,0x1c005c0836020a5005202388424121e060d024a)]),(41901801724690,[(11,0x6042b020b41009402c902e440b20258a05c281a140b044b)]),(67792033599642,[(5,0x124019040c5016204b024a)]),(70680935440799,[(2,0x242130244)]),(22322040975528,[(2,0x340090243)])] [(0,[(23,0x8000000000000008008008008008008000000000000000000000000000000000000)]),(0,[(22,0x8000000000008008008008008008000000000000000000000000327000000000)]),(0,[(24,0x8000000000000000008008008008008008000000000000000000000327327000000000)]),(0,[(22,0x8000000000000008008008008008008000000000000000000000327000000327)]),(807,[]),(807,[]),(0,[(20,0x8000000000000008008008008008008000000000000000000000327327)]),(807,[]),(807,[]),(0,[(16,0x8000327000008008008008008008327000327000327000)]),(807,[]),(0,[(12,0x0)]),(807,[]),(0,[(11,0x8008)]),(807,[]),(0,[(11,0x8008008008)]),(0,[(12,0x32f000008008008008008)]),(807,[]),(807,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(0,[]),(807,[]),(0,[]),(807,[]),(0,[]),(8,[])],
skip 6,
skip 6,
skip 6,
finish [(63583201503238,[(16,0xe00264017040d8109a1025041280894022940449016440121008a0544206140d030b)]),(18290605831177,[(18,0x3800f9000c403e1007040f4202a08150222804530009022c482618150a0984864209a09030249)]),(63065652539533,[(20,0xc805e100f0417810ba8035201a840d4108a0425011a60132802901144822211310298503c1222088b0247)]),(67740227226386,[(9,0x1c009a404c9016440b20489012c40b209090306)]),(47053590045720,[(11,0x6400f100384099801c90024419210a8a04c12220619024c)]),(44542169067929,[(9,0x1c00ac083d4012808b22069083c808618150448)]),(50234209910938,[(6,0x310015005a013c90060887030c)]),(17904377307551,[(7,0x6201e811524039100c842640571403)]),(150770275488,[(2,0x2810d0302)]),(56945399955874,[(2,0x2180f0303)]),(90181597324451,[(9,0x19001c403e0813020b440990804808214150303)]),(59480239448356,[(3,0x5100244030241)])] [(0,[(23,0x0)]),(0,[(22,0x320000000)]),(0,[(22,0x320320)]),(0,[(22,0x320000320320)]),(800,[]),(800,[]),(0,[(18,0x320000000320000000000320000320000000320000000320320)]),(0,[(18,0x320320)]),(800,[]),(800,[]),(800,[]),(0,[(15,0x320000000320000000000320000320000000320000)]),(0,[(13,0x0)]),(800,[]),(0,[(12,0x320320000000320320000000000320000)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(800,[]),(800,[]),(0,[(5,0x0)]),(800,[]),(0,[(5,0x320320000000000)]),(0,[(4,0x320320000000)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(800,[]),(800,[]),(0,[])],
skip 6,
finish [(64633647047941,[(22,0x320038404c0816020a900d420aa084500a26015280a908548216408114048900c301a1419090a8241c11120617024c)]),(18286717178889,[(18,0x3800f9000c40361007010f5002a40150222804530009202c8416408b202486054241a09030249)]),(36703366095754,[(17,0x1c005c0836020a8111402294014820e4081202b8a024422220490c078415c121e060d024a)]),(64068465211665,[(18,0x32017808aa104d042e8087280b920348422410b20288a064423220590c01848142092088d0302)]),(103474355133202,[(15,0x6201f02014206a084d0116480b20859012c502e24070a068413c121208970306)]),(29461404001304,[(7,0x6200708134801a1025011260111023)]),(46743340556441,[(19,0x7002b020f8082a80252016880b40859800ca0064203204a90154481221070a0c8416411220615024a)]),(41438116892826,[(8,0xc4006100ea00b20818842c409614190829)]),(10594675592603,[(2,0x320134403)]),(11017297202339,[(4,0xc403d102641051021)]),(57487086761384,[(2,0x2880d0905)])] [(0,[(25,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 6,
skip 799,
skip 6,
skip 7,
skip 6,
skip 7,
skip 6,
skip 7,
skip 6]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified276 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 82, 140, 276] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 82, 140, 276]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 82, 140, 276]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 82, 140, 276] tree276 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup162cd0e7e39cN16.H2 := by
  intro m hm
  change m ∈ ([276] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified276

end E19InsideTwelveTwoGroup162cd0e7e39cN22

private theorem E19InsideTwelveTwoGroup162cd0e7e39cN16.checked : E19InsideTwelveTwoGroup162cd0e7e39cN0.H4 := E19InsideTwelveTwoGroup162cd0e7e39cN16.main E19InsideTwelveTwoGroup162cd0e7e39cN17.checked E19InsideTwelveTwoGroup162cd0e7e39cN22.checked

private theorem E19InsideTwelveTwoGroup162cd0e7e39cN0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := E19InsideTwelveTwoGroup162cd0e7e39cN0.main E19InsideTwelveTwoGroup162cd0e7e39cN1.checked E19InsideTwelveTwoGroup162cd0e7e39cN6.checked E19InsideTwelveTwoGroup162cd0e7e39cN11.checked E19InsideTwelveTwoGroup162cd0e7e39cN16.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := E19InsideTwelveTwoGroup162cd0e7e39cN0.checked
