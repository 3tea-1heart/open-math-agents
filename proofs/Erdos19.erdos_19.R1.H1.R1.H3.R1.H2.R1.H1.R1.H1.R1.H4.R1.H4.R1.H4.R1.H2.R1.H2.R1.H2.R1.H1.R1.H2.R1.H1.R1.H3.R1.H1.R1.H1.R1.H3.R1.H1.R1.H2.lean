import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N0

private def H1 : Prop := ∀ m ∈ [704], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 530] ++ [m])

private def H2 : Prop := ∀ m ∈ [1072], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 530] ++ [m])

private def H3 : Prop := ∀ m ∈ [1104, 2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 530] ++ [m])

private def H4 : Prop := ∀ m ∈ [1312, 1284, 2208, 2688, 2816, 3136, 3200, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 530] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([704, 1072, 1104, 1312, 1284, 2208, 2368, 2688, 2816, 3136, 3200, 3328] : List Nat).all (fun m => (([704] : List Nat).contains m || (([1072] : List Nat).contains m || (([1104, 2368] : List Nat).contains m || ([1312, 1284, 2208, 2688, 2816, 3136, 3200, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([704, 1072, 1104, 1312, 1284, 2208, 2368, 2688, 2816, 3136, 3200, 3328] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupcd1bd8b3e289N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N1

private def H1 : Prop := ∀ m ∈ [3328, 3136, 1092, 1282, 1168], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 704] ++ [m])

private def H2 : Prop := ∀ m ∈ [1296, 1284, 1072, 2816, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 704] ++ [m])

private def H3 : Prop := ∀ m ∈ [1312, 2336, 1104, 3200, 1090, 2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 704] ++ [m])

private def H4 : Prop := ∀ m ∈ [1344, 2368, 1288, 800, 1096, 776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 704] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 800, 1072, 1090, 1092, 1096, 1104, 1168, 1184, 1282, 1284, 1288, 1296, 1312, 1344, 2208, 2336, 2368, 2816, 3136, 3200, 3328] : List Nat).all (fun m => (([3328, 3136, 1092, 1282, 1168] : List Nat).contains m || (([1296, 1284, 1072, 2816, 1184] : List Nat).contains m || (([1312, 2336, 1104, 3200, 1090, 2208] : List Nat).contains m || ([1344, 2368, 1288, 800, 1096, 776] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupcd1bd8b3e289N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([704] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 530, 704] [776, 800, 1072, 1090, 1092, 1096, 1104, 1168, 1184, 1282, 1284, 1288, 1296, 1312, 1344, 2208, 2336, 2368, 2816, 3136, 3200, 3328] [181, 0, 0, 49, 120, 0, 0, 0, 0, 0, 264, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 1568, 0, 1568, 1568, 0, 0, 400, 496, 0, 408, 433, 504, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupcd1bd8b3e289N1

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90953100053890,[(26,0x34011840cc101e040301194809a104d0402808f4029980248112280d120388834411a204d0a0b8480420a20a15048a8223c10aa06110140)]),(21535975375363,[(24,0xc4006082f0115440aa08250116804b30099104c821a4083140c8906441062059102a8481c20a209050441821440c2e04970141)]),(22650730980743,[(19,0x6803310098405c2026082290094404a10450126804922088845424061045042481844092204890140)]),(93501769922057,[(11,0x6201f08038207c083d0222600122099022c2432104d0249)]),(64955681938186,[(7,0x5041a440720408883442120a0f024a)]),(12653879706252,[(12,0xd0035101a811514068885c441a210510428502c141a088d0146)]),(98660410855831,[(6,0x3100b40878881c141208490303)]),(38768794756506,[(9,0x18400c080520228811420c9040c440a14190509)]),(77087341486750,[(2,0x281051024)]),(28296095178144,[(6,0x302158085a2035020a24171082)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(39933000606337,[(20,0xd000e4033100f8203c083d201a810d4042a0134880e4103204c8840440a61217048a8225410b20499014b)]),(44292576753666,[(23,0x6802310178203c0465202e84134100a044d0122600920448a034480e220d10468813420ae1051050a82454111e08430300)]),(91904719553027,[(14,0x2820940259804c8826410d140c89064410612070828821440c2e04970141)]),(75463845384580,[(25,0x1a006c803e200b040d8109a801d04268119404ca0164c02e44112203904544822220f10478813c280a1043050382454120e08430248)]),(40242916958471,[(9,0x15009a1044812e2115090184124110206110140)]),(108946880281354,[(7,0x6020a841541069101c820e2109024a)]),(10760521357963,[(7,0x6403302058088a101c503212090305)]),(13420062772237,[(7,0x64026a01320428a04c281e0a15014a)]),(63272027989520,[(3,0x6022a80470a0c)]),(89748313616537,[(6,0x3010550048841c281a0a0f014a)]),(65158147302810,[(2,0x21419044a)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55734402825602,[(25,0x1c009d004610330407808ca405d202284134109a044d022280534028980248112281112038505c24021051050a8245410aa06110140)]),(91904685999491,[(20,0xe000620030209808aa012cc026441320869020c5032241910418816440aa120708288241410a206170141)]),(13889055134596,[(18,0x3400d8403c10360426a00f5003a406504268119402c9803c880e4115110785014208609150248)]),(13854671446279,[(17,0x1c004d005e103304115009a104488224097108a8815424061049042481844092204890140)]),(59458255395466,[(14,0x340078407c0836020a90054205a042c880e280910848821440920a0f024a)]),(5171582437645,[(10,0x310034801a10350422810d10898824c40a6140f050a)]),(50172738539663,[(7,0x60202a017420b9040c811e22030422)]),(54563941527705,[(4,0xc1015401220890507)]),(3420314219424,[(15,0x6402f10158802a8015201e840d402691004810a140f0904821140c0a04870144)]),(21279584388259,[(5,0x19001c403d02262203082a)]),(40343184639269,[(4,0xc800d041641070488)]),(32553211478313,[(2,0x280431084)]),(21219959874348,[(2,0x32013050a)]),(80970003485105,[(2,0x241150505)]),(98803659190975,[(2,0x380011103)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64633541508482,[(25,0x1c009d0046403308198203c0465102a84134082a0244c012408914068901c441a208d0a0b8480420a20a15048a8223c10aa06110140)]),(65515861836291,[(23,0x7000320158800c105e022a88054104a022cc026441320869020c50322419108a8820c240e105104828220c0c2e04970141)]),(77113136419716,[(20,0xd0036201b08078109a2005040e81194083a021cc01e441122039045c441e208b0a028410c122a08430248)]),(22650726786439,[(7,0x680331005420888454282208490308)]),(12179109649162,[(16,0xd001e101e900541069801c880e411120408a024441a2109050782444109e060d024a)]),(1826991999371,[(8,0xc8066040a9009420390444503224050440)]),(15402619978380,[(4,0xc1065201620850146)]),(5171580864781,[(2,0x31003050a)]),(55325772524046,[(3,0x6040e4081120a)]),(38768792649114,[(2,0x301094808)]),(28257573608864,[(2,0x302151082)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1168 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90918696271234,[(22,0x38013a008c406610330407808ca8035082681134048a014cc0124089140688234282e1051048a8223c10aa06070140)]),(100696484054403,[(22,0x380018800c0825403288054045a012cc026441320869020c50322419110c8846441062055082882414110608510141)]),(76011453715460,[(19,0x6801b200f8403c103604268801408ca022d00b2441122039045c4822220f102785014208608430145)]),(21329782319882,[(21,0x1c005d001e101f02138082a102d0222804b22039041c81022809110688424410a2049082b8283c1222060d024a)]),(12653884949132,[(11,0x6400b04195002a0254c00a409110828502c141a088d0247)]),(110793417896077,[(3,0x6202e24110503)]),(91852887875088,[(2,0x3100d024a)]),(37233559225489,[(3,0x6402e840f0302)]),(64897847233427,[(2,0x3200b0480)]),(49056245101078,[(3,0x5101e084b0241)]),(91545352867226,[(3,0x602128811030c)]),(47679238087071,[(2,0x30101120b)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1168 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1168] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1168]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1168]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1168] tree1168 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N1.H1 := by
  intro m hm
  change m ∈ ([3328, 3136, 1092, 1282, 1168] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified3136
  · exact verified1092
  · exact verified1282
  · exact verified1168

end E19InsideTwelveTwoGroupcd1bd8b3e289N2

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64652868849026,[(24,0xe004e802308198203c0465102a84134089a02450086600920448a034480e208d10268505c24021043050a8223c10aa06110140)]),(5644863837060,[(25,0x1a006c8036201b08078206c084d20328819408ca041d01168087402ca011cc01e4407208b89044280a121308218210c0922028b0143)]),(105710718326277,[(17,0x1a002c800e200a900d420aa0144c006440b20859022c4086141909068285c12120617014a)]),(12653882851980,[(14,0x3400d9002c10652016880d404690244420a20850a0582834111a048f0146)]),(101997323301005,[(9,0x1c008c405e100e840d40269103c422620930901)]),(72689596359825,[(7,0x6040a840f40439042c410e088d0302)]),(56101754211219,[(7,0x700122417108b8825c208e09010307)]),(106825647666200,[(7,0x620070417808b8811c12220893024c)]),(12380515689882,[(11,0x6200302018084a40448832410320418a02c4212204b024c)]),(42181679956383,[(8,0xe005e0426440310808245c112e08510244)]),(91637591162019,[(2,0x3800f2085)]),(10609874407857,[(2,0x280850484)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83569959036161,[(22,0x3400f9004c101e041e900d4406a0405009a4407208190264502a221710808485c20960a15048a8226410b20499014b)]),(46972634942850,[(27,0x700274011840cc101e023290134808a2055082681114029a0144c012408914068901c441a204d0a0b8480420a20a15048a8223c10aa06110140)]),(65516406932867,[(19,0x7000310018104c0455100a804b30099104c821a4083140c8906440aa105104828220c10a206170141)]),(32033144476548,[(7,0x6100f021330079045c280a08430248)]),(22650730980743,[(9,0x1c004d0066200a84111086881540c2204910244)]),(62890577625352,[(6,0x301154086884142802060f0249)]),(20985952148234,[(15,0x6800f080f8082a0834c00e440720408a02442122049082b8243c111e084f024a)]),(100614813074060,[(4,0xc80160832820d0a05)]),(39836538475671,[(5,0x19005c402d080a810f0504)]),(42179532464543,[(6,0x3100f8109a1055042624171109)]),(91648328565923,[(2,0x320030304)]),(75160876096295,[(3,0x5082e82012089)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1072 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46938636959106,[(23,0x700274011840cc101e0232a00d440aa044d012280533004910248112280d120388234282e1201050a82454111e08550140)]),(109496888820227,[(21,0x1c000c4006082f01154402a022d0096601322099020c50322083102c88154240e105104828220c10a204970141)]),(49623182906244,[(20,0xd0036100f040d8109a801d20328801408ca026500b2600f22039045c4822220f0a028484c2086088b0248)]),(79322439255557,[(18,0x340059001c4016020a900d404aa01448816410b20458885c4086141909068285c12120481014a)]),(5058544935175,[(14,0x38009a00bc1045021a809322089025c422a2055090184124141608490244)]),(19117572295562,[(10,0x3800b81069041c5012220d108488214409214030487)]),(63984829238670,[(10,0x320198805c203e040e880320408905440b2104b0442)]),(9670165308944,[(7,0x620270805480aa045c5016210b0148)]),(107456478684311,[(5,0x18102a0144422e08990424)]),(71779024899096,[(4,0xc805d200681090426)]),(65157073636762,[(2,0x310015005)]),(91510889612451,[(2,0x222030425)]),(12101819908902,[(6,0x29001440490424422a208f0428)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1072 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1072] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1072]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1072]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1072] tree1072 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91984430120322,[(26,0x380138808c2066080f01198088a205504268091208290224501a2407110688414411a204d0a0b8480420a20a15048a8225410aa06110140)]),(88655845823364,[(19,0x6100f040d8109a803d400e90194400a04650132805922039045c4822220f0a028484c208a09150248)]),(53215480030469,[(15,0x6200b01054806a10550422805122059042c81162217102184834142e0849030b)]),(46290365096199,[(17,0x1c004c2066021aa0134809a104502268093402991044812e2049048581844092204890140)]),(47363495893770,[(9,0x14802a0834880e2809108488214141e084f024a)]),(31559861504269,[(9,0x18801a4035081a810d10898824c20860a150428)]),(106112179394704,[(6,0x31013420ca040d012e280b024a)]),(30937424958615,[(8,0xa1015021e804f22018a014422e2099044c)]),(82601483841689,[(10,0x3020f5004a402c812e2811108488224141e0895042a)]),(91545352889754,[(4,0xc40060402a00b1025)]),(59773865992607,[(2,0x30213420a)]),(100385471832748,[(2,0x21057030c)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(94839861994753,[(19,0x6801f20098807c101e041e880d4086a0215009a440720818a05442021217082582854122a0499014b)]),(91021820575106,[(24,0xe004e80231019840cc101e023281134048980248812408914068901c441a208d10268480420a20a15048a8223c10aa06110140)]),(39128144642563,[(15,0x7000301154402a022d009660132041890644106205508288220c10a20617024b)]),(40827090015108,[(17,0x1a006c201e081b02135007a801d1002805930079101c822e240f11078484c208608430248)]),(5058544738567,[(10,0x38009a00bc206540264097108a8242c109206110140)]),(55070743411466,[(11,0x7001710138082a8024820e2109104288124141a088f030a)]),(83022554153612,[(4,0xc80148122088d030b)]),(5171582437645,[(10,0x310038403a0844c00a440510898824c40a610430245)]),(107965831219726,[(11,0x64033020741049043c81022819120a8823c40b20885042b)]),(3906990024208,[(4,0xd0026022a8217410a)]),(30087052042655,[(3,0x608328213048b)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N1.H2 := by
  intro m hm
  change m ∈ ([1296, 1284, 1072, 2816, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified1284
  · exact verified1072
  · exact verified2816
  · exact verified1184

end E19InsideTwelveTwoGroupcd1bd8b3e289N3

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38176541920642,[(23,0x700274011840cc101e02329013440aa023d00a64089140688834411a20430a0b8480420a20a15048a8223c10aa06110140)]),(3943772553731,[(21,0x18800c105e022a88054104a022d0096601322099020c50322083102a8481c20a209050441821440c2e04970141)]),(56170257128202,[(19,0x7001740078407a4015101e811130039101c822228091084882144092105705078223c109e06150240)]),(56634541945484,[(15,0x6400b04194805a0455012a6005220c90244442e21050a0584134111a084d0247)]),(20141836635534,[(23,0x64033100b8407c081d100682094087a020c8802410f20408a0644412210d104788164282a120b0825822140c1e04950144)]),(909103048208,[(2,0x34009410b)]),(47531886748823,[(4,0xc0814c00209170424)]),(65157074337178,[(4,0xc4006040290170509)]),(77076193977758,[(2,0x320070487)]),(107422547122473,[(3,0x6042e80431084)]),(67730347917621,[(4,0xc803608268049208a)]),(76246886798403,[(2,0x320190506)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(110301744784769,[(20,0xd003e201f08158107a4035101a810d4042a0134880e4103204c8840440a61217082582454112a0859030b)]),(91021820575106,[(24,0xe004e80230819808ca2055082681134048980248112280d11068823440861417090084144142a09150447821540c22048f0140)]),(12739847226755,[(20,0xe0006200308058104c04554016900b40259804c8826410d20418a064240e105104828220c10a206170141)]),(102399741170564,[(12,0xd00360426a007480ca106500b24407208b8883c422a14050248)]),(31446879052039,[(16,0xe0026802f080b410198024882e409714058845440aa141108248242c109204890140)]),(29771175631626,[(6,0x301054802a0835009620850507)]),(91818985337484,[(2,0x2900b1042)]),(110728992590093,[(9,0x18801c0855081a8211220290444442a20930248)]),(82749259797914,[(5,0x18800a802c883241030509)]),(57953202577823,[(2,0x28213208b)]),(64992831093536,[(2,0x2820d0443)]),(57544548352290,[(2,0x221050504)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55837406543234,[(23,0x700274011840cc101e023290174209a044d0122600920448a044480e208d10268505c2402105104828223c10aa06110140)]),(109496872043907,[(22,0x380018800c205604130115408aa022d0096601322099043481062419104188154240e105104828220c10a206170141)]),(49624391129988,[(19,0x6801b080d8403c1036041aa00f5003a406502328099402c9803c880e4117110784814208608430245)]),(52934151810565,[(15,0x6801720038802c0415082a810740289102c820e408b110b8506412120617014a)]),(57835103002887,[(19,0x700134017840cc104540268411404991044812e2115102a8480c2092090b042481844092204890140)]),(91354694236938,[(14,0x3800ba003c084e020a900522039041c5012220d10848415c111e060d024a)]),(14036394651789,[(4,0xc405d009a21130a07)]),(107252493100560,[(5,0x18809a0245008e280b024a)]),(81726207550609,[(10,0x32019900bc0815081e80870a098485c2086088d0426)]),(44658223759894,[(3,0x6402e90110241)]),(77366052037023,[(4,0xc403e0202a00b0442)]),(31005773348256,[(2,0x2a0050a07)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3060890353026,[(23,0x6802308198203c0415102a84134089a0244c012408914068901c441a208d10268505c20a20a15048a8223c10aa06110140)]),(100700812575235,[(21,0x18086a20150412808b40259804c8826410d20418a06448322083102a8481c20a209050441821440c2e04970141)]),(40242917024007,[(17,0x1a00bc80560822a0134208a024d009e4411204b884542406104f0485821240c2204890140)]),(73762474638090,[(9,0x1a003c203d041a44072083888344212088f024a)]),(39739668368397,[(9,0x19009c201e082e820d4086a0134881e140f050a)]),(47889644561296,[(4,0xc201502061215024a)]),(39824011971220,[(13,0x19008c2006080701195001a011c8212410311088842428260a0b0441)]),(6171273478678,[(16,0xc805e042e880f4207a043d011e804d220190234501a241310298500c2096084b0241)]),(91545350258074,[(7,0x60402a00b420c9800c82060a13024c)]),(90412312353052,[(2,0x288171082)]),(82863610175903,[(5,0x1810ca802c42020917044b)]),(103362157947942,[(2,0x302191047)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1090 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(48175763701122,[(23,0x700274011840cc101e023290174109a04150122600920448a034480e220d104688134282e1201082882454112a06110140)]),(3978098737667,[(25,0x1c00ac4006102b0417808aa401d0412811540459804c8826410d20418a06448322083102a8485420a20a0504828220c0c2e04970141)]),(76011470492548,[(19,0x6801b08078206c084d401ea007480ca04550132600f22039045c4822220f0a028484c20860a130248)]),(75427289047303,[(15,0x700134017840cc10454026809322089025c422a120308248242c0c2204890140)]),(58317397832713,[(16,0xc8006201f08038107c043d200a8413410aa0444c002441320458486412060493014c)]),(12868163832077,[(10,0x340118801a4035081a821114098844c41262053050a)]),(13014468254224,[(4,0xa1064820610470448)]),(74106265207699,[(9,0x19005c8026202aa00920818845c281e10490307)]),(101409147688087,[(2,0x22117044c)]),(37212271288473,[(4,0xc083c420e2089044a)]),(47565424382106,[(5,0x19009c400501222205044a)]),(31345810082971,[(3,0x6020ea013044b)]),(81076375853725,[(2,0x320070502)]),(85646749082015,[(2,0x302131025)]),(83673253478692,[(2,0x302091400)]),(82505542808493,[(2,0x2840f1109)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1090 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1090] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1090]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1090]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1090] tree1090 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(105737079693696,[(17,0x1c009c202d401e900d4049a015cc022441120829025c440e210f090384134120a06070244)]),(4817347466625,[(20,0xd003e401308158107a4035101a810d4042a0134880e4103140a88404242e104b048c8225410aa0617024c)]),(64633541508482,[(23,0x700274011840cc0415102a84134089a0244c012408914068901c441a208d10268480420a20a15048a8223c10aa06110140)]),(39128127800707,[(9,0x18086a012c8826410d204189064410620550141)]),(84808763087748,[(5,0x1a006a801d2032240f0421)]),(93019474960647,[(6,0x2a01342088845440aa04890140)]),(89290954866952,[(8,0xc082d400a900d204a8903c420a0a0b0247)]),(64966280952586,[(18,0x340079004c0446020a90054205a0834c012440720839020450122085082b82444111e084f024a)]),(92584900135949,[(7,0x6100e900d41089101440a60a15014a)]),(55184977861134,[(2,0x28203120a)]),(39091362113040,[(2,0x3200b0147)]),(100071456738323,[(4,0xa406504322117104b)]),(39838675255316,[(5,0x19008c0465400641030505)]),(29972698578330,[(4,0xc0805009e204b0509)]),(84672124045467,[(3,0x6042a60051049)]),(77074045489822,[(2,0x2a0090446)]),(6997307859359,[(2,0x30213420a)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 2208] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 2208]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 2208]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 2208] tree2208 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N1.H3 := by
  intro m hm
  change m ∈ ([1312, 2336, 1104, 3200, 1090, 2208] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1312
  · exact verified2336
  · exact verified1104
  · exact verified3200
  · exact verified1090
  · exact verified2208

end E19InsideTwelveTwoGroupcd1bd8b3e289N4

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64633540984194,[(25,0x1c009d004610330407808ca404d0826811340489802481122407110688234409a1417090082854122a0911044a8215410a206110140)]),(66066162746755,[(22,0x380018800c205604130115408aa022d009660132209904348106241911048820c40aa1207050482414110606170141)]),(76013616403332,[(23,0x6801b200d8806c201e081b0213480ca081d020e808740239803c88224407208b8883c280a121308218284c108604910143)]),(31446823936263,[(19,0x700134017840cc1045200a8411404991044812e2115102a8480c2092090b042481844092204890140)]),(13967673886989,[(12,0xe005e200708074206a08444822210910498814c20860a150484)]),(101409189631127,[(10,0x3200b9002c045d080a408508228242411320885024c)]),(107340499595417,[(4,0xc083c420e140d044a)]),(21176611323290,[(4,0xc804d009e2109030c)]),(19405959041457,[(2,0x302034203)]),(27014316700852,[(2,0x2840d2087)]),(55358571787580,[(4,0xc0445042a40871208)]),(58494306769856,[(2,0x282090443)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(52955655813632,[(19,0x700274015880ac1056022aa00f4809a024d00ae6011220890414812e220710828485c120a08830304)]),(22340814561921,[(23,0x6801f100f8203c083d201a880d4086a0215009a601922039040c8132241910808826440a61217048a8225410b20499014b)]),(39128126292611,[(20,0xe0006082f01155005a2014c026441320869020c48322083102c8815420a209050441821440c2e04970141)]),(40829229109636,[(26,0x3400d8206c084e022aa007480ca200508228119404ca0164c02e4411208b89044441e211510478813c280a120708218281c120e08430248)]),(101815568179463,[(4,0xa1044812e08810140)]),(12179123804938,[(14,0x3800ba003c0415041a60072203902044212208510248283c1222084f024a)]),(100614809928332,[(6,0x2a01520488502c141a088d0146)]),(22216159988749,[(7,0x7001b1003820ba0844281e1043050a)]),(39076329741840,[(2,0x31013420c)]),(48125525693213,[(3,0x5041e41131202)]),(58124598583711,[(2,0x28213044b)]),(47537144451872,[(2,0x2810d0302)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29378301414786,[(23,0x700274011840cc101e02329013440aa104d011e8053300490224501a2201104688134282e1043050a82454111e08550308)]),(12739848799619,[(21,0x1c000c4006041301154402a022d0096601322099043481062819120c88144240e105104828220c10a206170141)]),(32032722424708,[(24,0xc8036201b08078208c084d203288014208a026500b2600f22089101c822e24111107850142426120708228210c0c2604910143)]),(44206098949637,[(16,0xd0016400710058082a08448816410720458a00c48321419050b8245410920617014a)]),(22650730979591,[(8,0xe0026802f0119102a8480c121604910244)]),(71701721907464,[(2,0x20a0b0247)]),(56168174664458,[(5,0x122039041c50122085024a)]),(12653882851980,[(7,0x6400b0419410698014410a088d0247)]),(22763766909197,[(8,0xc400e100e821110458814c242a1043014a)]),(2413120752142,[(2,0x302071047)]),(56082617936678,[(2,0x282190448)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82279410449794,[(25,0x1c009d0066802308198203c0465202688154109a044d01228053208290224501a220d108288234409a1417090084144111e06110140)]),(23200544232324,[(18,0x3400d8403c10360426a00f5003a406510028419408ca026500b2411711078484c208608430248)]),(81474737283335,[(17,0x1c004d005e082290134208a024d00a64097110188124280a120304858180c092204890140)]),(108946880281354,[(14,0x3800b8082a802d041a4081140488424410a105704888223c109e060d024a)]),(12654152331916,[(11,0x6400aa00d4805a0455012a40910a0584134111a084d0246)]),(13967675361549,[(17,0x1c00bd004640231003820ba4035081a821140868a01c4226209310288503c20860a15014a)]),(62475311668752,[(6,0x31013808aa1065012e0a0f024a)]),(93133581968529,[(11,0x6403320178102a103d042e410b204382234109206050142)]),(99633713103382,[(6,0x30217140688404412614030480)]),(73925752624279,[(6,0x3100b204282824121208990424)]),(91545352820122,[(10,0x320138800c08054016804f20818881440960a13030c)]),(102139423498655,[(5,0x1900ca802c241e0917014b)]),(30931055083812,[(2,0x310094400)]),(71625738815944,[(2,0x320034406)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(48003965009282,[(25,0x1c009d004610330407808ca405d080e82134048980248212408914068901c441a208d10268505c24021051050a8225410aa06110140)]),(91904660832771,[(20,0xe0006200304174104a022d0096601322099043450322419104188154240e10510441821440c2e04970141)]),(66665210614660,[(18,0x3400d8403c10460426a007480ca026500b2600f2203904544822220f0a028410c108606130248)]),(17817819883013,[(16,0xc800e200a900d420aa084500a2440b20839022c442e1419050a8225410920617014a)]),(93019474993415,[(6,0x30819500991044812e12030140)]),(89293907951880,[(12,0xe0036081ea005480690254420a140108248282c1086060f0247)]),(52869639781130,[(10,0x340078407c0415082a8057220388424241a088f024a)]),(13967537070221,[(4,0xc405d04222113014a)]),(53028245607575,[(2,0x280991080)]),(36971755745433,[(5,0x181079025c420e2089044a)]),(41902558204574,[(2,0x302171024)]),(24074097828255,[(9,0x1900cc403e042701015005a10545016120f0244)]),(30903633657248,[(2,0x2a0050449)]),(53334404049958,[(2,0x320094049)]),(39655913489322,[(2,0x320110826)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92365976036609,[(19,0x6801f20098807c101e041e90194406a0405009a4407204c8814c242e104b050a8226410b20499014b)]),(3060890353026,[(24,0xe004e802308198203c0465102a84134089a02448112280d120388834411a204d0a0b8480420a20a15048a8223c10aa06110140)]),(74606690533891,[(21,0x1c000c4006082f01155005a08250096441320418a064482e2083102a8481c20a20a0504828220c108a04970141)]),(23237048834948,[(18,0x3400d9006c4036100f02135007a801d20328099402c9101c81162411110785014208a08430248)]),(80970076422407,[(11,0x6802f2019840cc0465202684114049a014c882209090308)]),(59458119619338,[(8,0xd001e101ea00b4802a0834501210570306)]),(31013326621709,[(6,0x310034806a10350422208b0a07)]),(46393582717454,[(6,0x3100b8103a100c502e208f0307)]),(91270530033050,[(2,0x320134108)]),(77366052037023,[(2,0x302130483)]),(82817875805347,[(2,0x29015044b)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 704, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 704, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 704, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N1.H4 := by
  intro m hm
  change m ∈ ([1344, 2368, 1288, 800, 1096, 776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1344
  · exact verified2368
  · exact verified1288
  · exact verified800
  · exact verified1096
  · exact verified776

end E19InsideTwelveTwoGroupcd1bd8b3e289N5

private theorem E19InsideTwelveTwoGroupcd1bd8b3e289N1.checked : E19InsideTwelveTwoGroupcd1bd8b3e289N0.H1 := E19InsideTwelveTwoGroupcd1bd8b3e289N1.main E19InsideTwelveTwoGroupcd1bd8b3e289N2.checked E19InsideTwelveTwoGroupcd1bd8b3e289N3.checked E19InsideTwelveTwoGroupcd1bd8b3e289N4.checked E19InsideTwelveTwoGroupcd1bd8b3e289N5.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N6

private def H1 : Prop := ∀ m ∈ [2368, 1092, 1284, 1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1072] ++ [m])

private def H2 : Prop := ∀ m ∈ [1344, 1216, 2336, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1072] ++ [m])

private def H3 : Prop := ∀ m ∈ [2240, 3136, 2688, 1090, 2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1072] ++ [m])

private def H4 : Prop := ∀ m ∈ [2816, 3328, 3200, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1072] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1090, 1092, 1096, 1216, 1282, 1284, 1288, 1344, 2208, 2240, 2336, 2368, 2688, 2816, 3136, 3200, 3328] : List Nat).all (fun m => (([2368, 1092, 1284, 1096] : List Nat).contains m || (([1344, 1216, 2336, 1288] : List Nat).contains m || (([2240, 3136, 2688, 1090, 2208] : List Nat).contains m || ([2816, 3328, 3200, 1282] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupcd1bd8b3e289N0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([1072] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 530, 1072] [1090, 1092, 1096, 1216, 1282, 1284, 1288, 1344, 2208, 2240, 2336, 2368, 2688, 2816, 3136, 3200, 3328] [0, 0, 0, 264, 0, 0, 0, 0, 0, 384, 384, 465, 0, 0, 1568, 469, 0, 0, 400, 496, 531, 0, 0, 408, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupcd1bd8b3e289N6

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38080449909124,[(27,0x6801b040d8109c0455400e8801408ca026500b2601722039045c4822220f108a8823c409e18070a028484c240e1043050382454120e088b0248)]),(57881962513925,[(22,0x340058802c04154022900d4408a025500a2600b28069102c82164081110b8810c2832120d050b8242410a60481014a)]),(97874277020300,[(19,0x6201304198104a8055401a900b408aa0254a0164811220c88414410a180d0a0584134111a084d0246)]),(23893595005335,[(12,0xe003d021e600122018881c422e1207082984114109204850142)]),(64749054528922,[(10,0x310018209c08052022501720418904c42161053014a)]),(111161686706973,[(13,0x1c002c04550232804f240b90464810a2407110288114240a08410145)]),(49599265510176,[(3,0x4810a180f0144)]),(42082665529634,[(8,0xe0004a02620570c078501c141609050446)]),(27048676630825,[(2,0x3800d204b)]),(112406587083824,[(2,0x3800d1049)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(11692187655044,[(18,0x3400d8403c10360426a00f5003a046500b2600f22039045c4822220f09028410c142609150248)]),(57881954125317,[(20,0xd002e400710058402c0415020e80513005940348816410720408885c4086141909068285c12120481014a)]),(86058346064646,[(21,0x1a000c802e0427011340229202c881a4119140a8840c410618110a068485c208a0a15048c82114091e048b014b)]),(89866555165322,[(17,0x1c009c203e041a810b300494014820e40871404888344212208510248500c20ae04810146)]),(47423959470223,[(12,0xc0405402e81032807920449006408f120a8880c411a14030422)]),(5306444784784,[(17,0x1a004c20160832a00b480a98024a01248092204902245016240b10858812c141e04990148)]),(71469364557972,[(8,0xe0066202aa003220b8a004421212030505)]),(56736591685909,[(4,0xe0024900a240d0482)]),(76670152778903,[(10,0x3100b8202c0816020a9013408798004810618130424)]),(4726703885336,[(6,0x320178801c105d200620870488)]),(54563938898073,[(3,0x7000aa0090c0a)]),(1906979283228,[(2,0x2220b0c07)]),(91930823955360,[(4,0xc4014482e20510c07)]),(35829223326370,[(2,0x38019042b)]),(107030754180259,[(2,0x290151101)]),(73736479157162,[(2,0x320112406)]),(19287935955373,[(2,0x2900d2080)]),(36305831475533,[(2,0x310192402)])] [(0,[(25,0x0)]),(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29284356887556,[(21,0x1a006c803e100f040d8109a200502328043300b9101c822e241111078813c280a121309038410c122a088b0149)]),(49085869491717,[(22,0x340059001c4016020a900d4028940348816410b20408a024483222171021860342832120d050b8242411120481014a)]),(33281787931398,[(20,0xd0006401702138089a0114c002480b220690464502a21030c0885034242e1045050a82114091e048b014b)]),(27290554085513,[(14,0x320018807c203e081f020f4802a0444c002480b20458a00c302a104d0249)]),(19497676770058,[(17,0x1c005c203e042701054407a0444c012500520839021c5012220d108488124280610570240)]),(100073303413388,[(9,0x18804c106520168115280592044480a20470426)]),(39245817359758,[(8,0xc402e101e8817408191004421a0a170442)]),(73812239061135,[(4,0x92044811e22030422)]),(58083002983568,[(4,0xc1065202a210b0507)]),(47951236147477,[(8,0xe0024900a4413120682814120a088d0146)]),(50155760914966,[(2,0x3800f0904)]),(41485780001943,[(2,0x3800b0424)]),(54014182568089,[(2,0x3800b0c0a)])] [(0,[(25,0x0)]),(0,[(25,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49653056421250,[(24,0xe004e802308198203c0465401a90174048a014cc012481520849022450222407110688234409a18150a0b84844111e08550140)]),(64466195616644,[(19,0x7001b400d8403c10460426a007404ca0164c01e4407208b89044441e140509098410c1426088b0248)]),(22697590425093,[(23,0x6800b20038802a800d201a809540289802ca01a440b208590204442e21031021860342832120d050a8225410aa0481014a)]),(88088852537607,[(3,0x4901610490244)]),(88744152105224,[(6,0x3800d820794004902e24051082)]),(10123675549837,[(8,0xc405e100e501124029103c482221131049)]),(48035470024078,[(13,0x1900cc401e0412808322008a064411e205909058412c142e04950144)]),(26741150211600,[(6,0x3400980868a02c20a60a0f024a)]),(97962978984470,[(7,0x6402f0217480894044902a408d1406)]),(59075551175831,[(7,0x6040b0105220188404302610450424)]),(10033720570009,[(4,0xc0414a0064097082c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N6.H1 := by
  intro m hm
  change m ∈ ([2368, 1092, 1284, 1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified2368
  · exact verified1092
  · exact verified1284
  · exact verified1096

end E19InsideTwelveTwoGroupcd1bd8b3e289N7

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64668396436866,[(22,0x38013a008c2066080f0119480ba0244c012440920448901c441a2111104688134302a1417090884144122a08950140)]),(38080465113988,[(24,0xd0036401b100d8403c1036042681194083a021d00b2804730079101c822e241111078501424261043050982454111604910143)]),(83441149872906,[(20,0xe002e800f080f8109c041502228045300494014901e44072083888344212208510248500c20ae084f0240)]),(67096836934547,[(12,0xc802e202b040b40249400c482e211710468811c240a09010144)]),(23893620167831,[(16,0xc802e20170405808ba404d021e8099402890214422e1813090382824109204850143)]),(19379566809241,[(9,0x1c005c083e020e900b28019025c411218150507)]),(20779324214682,[(6,0x2901140489405c8226204b0509)]),(49599223633312,[(6,0x2500f20858905c301e08870422)]),(106219953660201,[(7,0x6400304074802a025c901e1213014c)]),(99903154041535,[(3,0x6200a48131201)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108614367329666,[(23,0x7002740118203c0465401a8113404898024902a440920448a044480e220d104688134282e1201050a82454111e08550140)]),(82058767537156,[(21,0x1a006c803e100f040d8109a801d02328099402c9805ca02e4407208b89044441e208f102785014208609150445)]),(22697590425093,[(15,0x6800b20038082a0144c016500d208590204442e204309068285c12120481014a)]),(36709758339978,[(15,0x7001740078106c04150222500524079101c820e21090a018415c141e08450240)]),(103683099537549,[(14,0x340058403c08450116804d28029103c810a281309018416410a2048b0148)]),(109614561537422,[(16,0xc806620168103404191004821e4081120a88824411e2059050b8221410a604950144)]),(8846202480144,[(5,0x18809a011cc01248091405)]),(53877170125332,[(13,0x1880ac20060806a0034047a013c82064085140088424240608830145)]),(82855422665119,[(4,0xc403d401609170244)]),(45252313658422,[(2,0x320032404)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91056675472770,[(21,0x1c009d0046103301195006a2055012260092204902245022220d10468810c302a14170a0884144122a08950140)]),(99650953581572,[(20,0xd0036100f0213808aa801d10028119404ca0164880e4117110788454411e204f0a028484c208609150445)]),(49085890987525,[(23,0x6800b10058404c0415402a90154083a025500a2410720408885c442a2095102186034282a120d082a8285c12120481014a)]),(26509948264711,[(19,0x7001340178405a804d021a8093402998054c012501724059105c812e280b08248282c121608490244)]),(27744018238218,[(14,0x3800b8109c0414c012500728029041c441a2109104288124280608450240)]),(89078452429452,[(15,0x62012900b30089402c90224411110b88414410a180d0a0584834141a088d0146)]),(92690126844045,[(12,0xe005e202f0111480692014810a281110888824c40a212030428)]),(21035680404111,[(7,0x60427010144089403c9006408f0422)]),(36092804046992,[(2,0x241031405)]),(1375330388500,[(2,0x208410145)]),(36411886551190,[(3,0x6042e90111406)]),(27625906647193,[(2,0x3020f0c0a)]),(75988081546016,[(3,0x6200a880d0240)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73264409383812,[(22,0x3200d8806c201e082302134400a0265010e805940239803c880e411711078810c280a1213082182454111604910143)]),(49085198566917,[(20,0xd0016400710058082a4035012a805128069102c81022803120c8885c2832120d08268285c12120481014a)]),(17720242643207,[(19,0x700134017900cc104602328093402998054c012480b2208860242406104905058242c109204910244)]),(71151966060808,[(16,0xe0036081f01154806a2054c02e5001240b9025c812a240511028812428020a0b0421)]),(57052870806282,[(16,0xe002e800f080f8109a015ca00a480f22039041c50122415104288124280610570427)]),(12112373191308,[(15,0x6801b1009820cc082520168801280592044480a22171042860041202088d0426)]),(45290870390925,[(11,0x7002f8011a002c201d201a480510498480c11220851014a)]),(39240317573646,[(3,0x4821e208f050b)]),(902660509200,[(4,0xc0455202a88052081)]),(23745948303894,[(6,0x308078206c045c811a28071049)]),(97994648211609,[(5,0x1c005c083c812e1815014b)]),(42183827427743,[(2,0x2204b0c03)]),(23210986507680,[(2,0x3010b0443)]),(6878541789991,[(2,0x241130c07)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N6.H2 := by
  intro m hm
  change m ∈ ([1344, 1216, 2336, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1344
  · exact verified1216
  · exact verified2336
  · exact verified1288

end E19InsideTwelveTwoGroupcd1bd8b3e289N8

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(27509886345857,[(19,0x64013040f8107c04052016880d4080a0134a006481922039040c502a205309058285410aa0487014b)]),(47041716174210,[(24,0xe004e802304078082a8035102a8113404898024902a440920448a044480e220d104688134282e1201050a82454111e08430140)]),(46876542931332,[(21,0x1a006c803e081b02135003a406510028119404ca0164c02e4407208b89044441e208f0a028410c140e09070248)]),(101862427624965,[(10,0x320034806a025500a2500d208590204442e09090440)]),(110876729607,[(7,0x70012a013280b9202c812e10490248)]),(102810262801035,[(6,0x3800781029400c822224050440)]),(12857538547086,[(9,0x1a007c081e021e808320408a064209608850144)]),(35234481481232,[(2,0x380170829)]),(71469364559252,[(15,0x7003304034400a023d009e5017240b9105c810a21090a098480c141608830145)]),(1227917410838,[(9,0x1a00ac085d2022501110898824c2096084b0241)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49653056649218,[(24,0xd0046202f0407808ca8035202e81134048a014cc012481522049022450222407110688234409a181509088415c122a088f0421)]),(82060915020164,[(24,0xd0036401f10058206a801d200a8119404ca0164c02e4407208b89044441e208f10278601c280a120708218281c120e088b0248)]),(84819989005829,[(14,0x320038082a041d0102805128069102c81022217102185064142e09090240)]),(107091387267850,[(20,0xd001e20070213408898024a00a480f22039041c50122109104288124301e1203082b8223c109e08450240)]),(13971966069773,[(11,0x6402704174806a022ca022480520428844c4126140f0508)]),(48041910734094,[(16,0xd003e403302078087a020c901e4401208790204482a20590a0a8412c121e08570144)]),(61931964704272,[(11,0x62026a00b480aa045d01228047300494024501614130148)]),(97857643625108,[(4,0xa800d009e21090505)]),(71596258640406,[(2,0x302174025)]),(76670153139351,[(6,0x304158102a404c422e18130142)]),(27625906647193,[(4,0xc083d401250031206)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(59469092980099,[(18,0x38001900cc0826022a88054086a022d0096601322098a06441062059102a86014240e09050141)]),(11690023359492,[(21,0x19007c201e081b02135003a200502328099402c9805c880e411512088883c411e204f0a028484c208a09150445)]),(13901497926917,[(19,0x6083302178082a8055201a805130059102c82164081120a888544086180d0a0a84834142e09090240)]),(55821780496902,[(19,0x6401702138089a80252012811940229202c8232281510818820c30221217082282854108a048f014b)]),(88084691853575,[(11,0x70013041140869202c8822410d204b84124141608490248)]),(12857538293134,[(15,0x64033080f440ba020c902e440120408a064482a2209102c85054142e04950144)]),(352871144976,[(3,0x6100aa00b480a)]),(102281175468947,[(10,0x380098405c102c8812408d120b8845c281e10470144)]),(70625403488276,[(8,0xe00660807010940428a004442221090441)]),(74305113533333,[(2,0x2880d1083)]),(76670153139351,[(3,0x5013260010424)]),(107453643661596,[(4,0xe003444161413042b)]),(28257575703712,[(2,0x224170422)]),(27729973745953,[(2,0x29015044c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1090 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(6726911361539,[(21,0x1c00ac4006102b0417808aa401d022a808b30099404c8826281910418816440aa1215050282414112a04970141)]),(90854877336452,[(20,0xd0036100f040d8109a803d400e8119404c9803c902e4407208b89044441e140509098410c1426088b0248)]),(22697590425093,[(20,0xd0016400710058082a4035012a600b28069102c82164081110b8810c301a141909068285c120e0481014a)]),(53678833153033,[(13,0x19000c403e1007040f8107c043d200a811124059022c302a0903014b)]),(48041912438158,[(16,0xe001e4033100b810394004821e4081140c89054411e20590a0a8482c209e08850144)]),(46538130840080,[(17,0x18809c201608330115480aa0244a012480912058842c2826121308298283c112204950148)]),(18022128573585,[(5,0x1a00ac0814503221190c01)]),(76305288299411,[(15,0x70013101550049400c90024409208190234482e2117104b88124209209090146)]),(58893666761236,[(4,0xe00660232a0031108)]),(1227917410838,[(2,0x340151049)]),(36662515179673,[(4,0xe002c481220890c0a)]),(84772194994845,[(4,0xa801c302e1041048b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1090 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1090] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1090]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 1090]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 1090] tree1090 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1396406019457,[(18,0x32009840ac083d2016880d4086a0134a006481522039040c502a210109058412c142a08550243)]),(47454167483778,[(21,0x1c009d004610330105440aa0244c012481522049022450222407104688134302a1051050a82454112a08550140)]),(38078302426116,[(21,0x1a006c803e100f02135003a200502328099402c9805c882e4407208b8903c441e208f10278484c208609150445)]),(101930878666245,[(15,0x6800b20038082a403500a2600b24049042c81022217102186034122a0481014a)]),(111276263320838,[(10,0x340018109a0224a022281510818820c30220915014b)]),(88741199315208,[(15,0x7001b020b5002a4035020e5001240b90254480a2205108288124141608430247)]),(66787279964938,[(5,0x1c005c0444a00a41070447)]),(27501243613836,[(7,0x5401a900b408a88414410a18010447)]),(56834245302798,[(3,0x7000640810904)]),(39941061125648,[(4,0xc2016022aa00b0909)]),(71743806257684,[(3,0x5400681090145)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2208] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2208]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 2208]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 2208] tree2208 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N6.H3 := by
  intro m hm
  change m ∈ ([2240, 3136, 2688, 1090, 2208] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified2240
  · exact verified3136
  · exact verified2688
  · exact verified1090
  · exact verified2208

end E19InsideTwelveTwoGroupcd1bd8b3e289N9

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N10

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(57888404440325,[(20,0xc401608330105500aa403500a2501522059042c81022415110b888544086180d0a0a84834142e09090240)]),(44102077163783,[(20,0xe00260823010d5009a043501268053280b920248822410d20849025c48221203050482434121208490244)]),(1868950606476,[(19,0x6083302095002a402d022a80952805920448222409112028885c410a18010a0582804111e08410247)]),(48041910381966,[(20,0xc203e040e88174081a020c8802410f20408a064482a2209104788164282a120908258285c110a04950144)]),(108996610626191,[(6,0x301014408a015ca01e208d0448)]),(908490612880,[(22,0x310138402c1066022aa00b480aa045d0122500924049102482064089140a8840c4096141309098414c141e04950148)]),(111077268491155,[(12,0xe0026202b080b8102a01244222209710238411c1202028d0144)]),(21562957075349,[(10,0x380098804a2034442e2107050682234108a04910146)]),(23767477129750,[(4,0xe003d0096280d0a08)]),(41485781049751,[(2,0x301171402)]),(54014185713817,[(7,0x70016900b24088a044420e1815014b)]),(53179153844298,[(2,0x3040b440b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49085869491717,[(20,0xd0016200b01054806a020500a2500d22059042c81022419110b8810c301a141909068285c12120481014a)]),(88863205242377,[(18,0x3100f8401c103e041f010f4802a04450092600124059022c302a121908268240c10860493014b)]),(57063608224650,[(20,0xd001e042701054088a0114c012500524079101c820e28091084882144092180f0a018415c121e04810146)]),(10458883101324,[(18,0x3400d8804c2006083302094805a0455012a804d28059204482222405110688214409a140b0447)]),(39245817359630,[(21,0x18805c203e040e88174081a020c8802410f20408a064482a210d104788164282a120908258285c110a08570144)]),(29831773426319,[(8,0xc10560202881128078880c411a08910422)]),(8839760075664,[(6,0x30419480aa0244c012280b0507)]),(40708557409171,[(2,0x28801300b)]),(1100620380820,[(4,0xc100cc02221090441)]),(98110655046039,[(4,0xd0014440e10450424)]),(80402464780441,[(2,0x2900b1083)]),(72403682792094,[(2,0x340134405)]),(20058789390895,[(2,0x288070247)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38078302426116,[(23,0x6801b200f8403c10360426a0074400a046501328059300b9405c880e411712088883c411e204f0a028484c208609150445)]),(41590513477129,[(16,0xc80061007040f8107c0445100681054022980049016408b0c0a84834209a0a030249)]),(41940835217549,[(27,0x6800b20138403c0846022288114045a0134a02248052202902144826241111098844c412620530a078480c20b20a1104888224410a2048b0148)]),(39241522388238,[(13,0x18407a8065102e44012087902045032141509058412c142e08570144)]),(106455105690512,[(8,0xd0026022a809130049040c501604950148)]),(36284984081044,[(9,0x18201c04654006804f280b8a00442120a0b0441)]),(1223471153686,[(3,0x6042e810f1406)]),(111854525228183,[(9,0x1820ac1016040b0105408798004a00608490142)]),(66281500314648,[(2,0x209110142)]),(36421999669401,[(6,0x2440312068841c41121815014b)]),(37084907872540,[(4,0xa0234820e220b0c07)]),(74059464085919,[(5,0x1a00ca802c409618070242)]),(31736539420743,[(2,0x2a0012403)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89357337289089,[(18,0x32009840ac103e041e900b4406a0434c0065003240a9101c8206210109058412c142a0499014b)]),(29282209403908,[(19,0x6801b200f8403c103604268801408aa0264c02e4407208b89044441e208b0a028484c208609150445)]),(17713795999111,[(19,0x7003380098802c1045021a8093300a98024a02e480b2208890443012120308248282c121608490244)]),(13072405695242,[(18,0x3800ba003c084e020a8111300494014901e440720838a024441a210910408500c20ae084f0240)]),(12112373191308,[(13,0x1a006c80162013020948059402c480a2217104286004121a088d0426)]),(56975040064014,[(17,0x1c003c80662017080f8103a200c821a4081120a88824411e141509048412c142e0885042b)]),(55334223927824,[(11,0x620270419808aa0244a012281510858504c24260a0f0148)]),(91286805777299,[(4,0xc102c811a09010144)]),(71596258640406,[(3,0x50202408d1409)]),(54130146944151,[(10,0x3800ba002c045e020a900f20428a014422e08490143)]),(860491362456,[(4,0xd005c480e0a150142)]),(106790743847065,[(7,0x6020a8811204b89034420e1815014b)]),(40803172554144,[(5,0x180858845c301e08870240)]),(49004575470772,[(2,0x2410b0c04)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1072, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1072, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1072, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N6.H4 := by
  intro m hm
  change m ∈ ([2816, 3328, 3200, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified2816
  · exact verified3328
  · exact verified3200
  · exact verified1282

end E19InsideTwelveTwoGroupcd1bd8b3e289N10

private theorem E19InsideTwelveTwoGroupcd1bd8b3e289N6.checked : E19InsideTwelveTwoGroupcd1bd8b3e289N0.H2 := E19InsideTwelveTwoGroupcd1bd8b3e289N6.main E19InsideTwelveTwoGroupcd1bd8b3e289N7.checked E19InsideTwelveTwoGroupcd1bd8b3e289N8.checked E19InsideTwelveTwoGroupcd1bd8b3e289N9.checked E19InsideTwelveTwoGroupcd1bd8b3e289N10.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N11

private def H1 : Prop := ∀ m ∈ [1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 530] ++ [m])

private def H2 : Prop := ∀ m ∈ [2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 530] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1104, 2368] : List Nat).all (fun m => (([1104] : List Nat).contains m || ([2368] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19InsideTwelveTwoGroupcd1bd8b3e289N0.H3 := by
  intro h1 h2
  intro m hm
  change m ∈ ([1104, 2368] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19InsideTwelveTwoGroupcd1bd8b3e289N11

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N12

private def H1 : Prop := ∀ m ∈ [2336, 1312, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1104] ++ [m])

private def H2 : Prop := ∀ m ∈ [2368, 1284, 2688], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1104] ++ [m])

private def H3 : Prop := ∀ m ∈ [2816, 2208, 3200], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1104] ++ [m])

private def H4 : Prop := ∀ m ∈ [3328, 2240, 1184, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1104] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1184, 1282, 1284, 1288, 1312, 2208, 2240, 2336, 2368, 2688, 2816, 3200, 3328] : List Nat).all (fun m => (([2336, 1312, 1288] : List Nat).contains m || (([2368, 1284, 2688] : List Nat).contains m || (([2816, 2208, 3200] : List Nat).contains m || ([3328, 2240, 1184, 1282] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupcd1bd8b3e289N11.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([1104] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 530, 1104] [1184, 1282, 1284, 1288, 1312, 2208, 2240, 2336, 2368, 2688, 2816, 3200, 3328] [264, 0, 0, 0, 0, 0, 384, 384, 465, 0, 0, 1568, 469, 0, 0, 400, 496, 531, 0, 0, 408, 504, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupcd1bd8b3e289N12

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N13

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82260046105986,[(20,0xd0046102b01195006a404d012280533004902245022220d10468810c302e1417082882414112a06010140)]),(99651356496900,[(21,0x1a006c2036100f020d808aa8065400e8411404c9101c822e220f108a8823c409e140509098410c122a08430245)]),(47436590001669,[(20,0xd0056200b08058082a1055020e805128069202c820e4081110a8825440861419090a8415412120617014a)]),(29808483148039,[(21,0x1c004d005d402681134049a014cc02a6009280b9202c882e4097140586014240a10490485821240c0604890140)]),(32324516912010,[(16,0xe002e041a840b4085a0114c01250052407902045012220d10428603c10ae04950146)]),(90719205429900,[(8,0xe0025022a500b220890444301a140b0446)]),(71146570891405,[(18,0x38017880bc0855201a840d4048a0144c0265011240291014810a211310298222c10a206150145)]),(42151525851280,[(5,0x18809a40548206280b0248)]),(81536199331993,[(4,0xe0014420e1815082c)]),(79593591606682,[(2,0x310015005)]),(57577527091615,[(2,0x2120f0442)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47436590001669,[(26,0x3400b9001c4016100b0105480aa041d012a805128069202c820e4081110b88854412a20430a0c85054242a105504848185c0c2a0495014a)]),(58541079075594,[(19,0x7001740078407c084e020a811140229801ca00a4407140488424410a2049082b8243c111e08570240)]),(55535030473356,[(20,0xe0026801b2005820ca0455012a500b240891064812222171042860042816120d082682434111a084d0146)]),(71077876379789,[(17,0x1880bc105e0422900d4045a0134c02648052202902144226209310298503c112208510145)]),(20691592547726,[(9,0x181039043c421a12090825822140c1e04950144)]),(6956383315472,[(10,0x3800d8809a40550122600920448a02c2832060f0148)]),(23698762371606,[(6,0x3041730098a034241208470304)]),(73371617207447,[(8,0xc0816020a900f30008845c302606050242)]),(107924478398617,[(2,0x220410c0a)]),(108412587417897,[(4,0xc101d0086410b0c02)]),(62439459848501,[(2,0x241191402)]),(31508419793974,[(3,0x70016410d0422)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73262261113732,[(21,0x19006c4036101b08078208c08350132805940239803c880e411711078881c408e1405090984114122a08430245)]),(109008574066181,[(20,0xd002e400710058402c0415082a80513005940349016440b208390204500622170a068413412120619014a)]),(27615847293191,[(20,0xe0026802f20198208c04650822809340299805490164411140a860242406090b042481844092204890140)]),(76649524396296,[(18,0x3800d840ac103e022a900d402a9805ca00240951207888544092140104838210c0c1e048f0149)]),(59251952800522,[(16,0xe002e800f080f8109a1054a00a44072083902045012241510428812420ae084f0306)]),(11554371375756,[(15,0x700132005820ca0234a0164811208890244480a2217104286004281609010446)]),(13405032884365,[(13,0x1a002c405e0222900d420698014881e241110458814c300612030445)]),(2962876664334,[(6,0x30207204084824209608850307)]),(13555356228753,[(4,0xc081500ae18030446)]),(97413286072854,[(2,0x2804b1042)]),(3696303281176,[(2,0x290031409)]),(99128385376409,[(2,0x3020f4805)]),(18020936256922,[(3,0x6402690112089)]),(39984804182431,[(3,0x6042648031025)]),(107422544503081,[(2,0x290052407)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N12.H1 := by
  intro m hm
  change m ∈ ([2336, 1312, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified2336
  · exact verified1312
  · exact verified1288

end E19InsideTwelveTwoGroupcd1bd8b3e289N13

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N14

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38079510649860,[(25,0x1a006c401e081b020d808aa801d08228119404ca0164c02e4407208b89044441e211510478813c300e1205082182454110e08430245)]),(47436593671685,[(18,0x340158802c0415402284154083a0144a01a440b208390204442e20430a0c8242410a60617014a)]),(14182709271434,[(23,0x7001740078106c0415082a811140229801ca00e500524079101c8102220d1084882144092180f04878215c0c1a04950146)]),(99515298452108,[(16,0xe00260832a005404a9402c90224111204889014422620850c068502c241a088d0146)]),(13422210255885,[(19,0x7001b4005880bc105d20066013240291014810a2411110a88424412620530a078410c1212088b0145)]),(42140788957328,[(3,0x5202a4103024c)]),(58962385976724,[(3,0x5011e08830309)]),(27626440894617,[(7,0x6041f010548058506420b208410306)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73264837366660,[(21,0x1a006c8036201b08078208c08350232810740219803c880e411711078501424261043048a8210c091602930143)]),(47436593671685,[(23,0x6801720038802c2016020a8419420aa041d00a2500d24059102c820e4081140489064442e20430a0c8242411120617014a)]),(31632520489734,[(21,0x1a000c802e042f01134204a0465008a600124059103482322815108186044281a12170822821140c1a048f014b)]),(29496019787913,[(15,0x64003080f8207c083e0222900530009022c5006180d09068412412060493014c)]),(99515301597836,[(12,0xe00260832500b240890444812224051023860042816088d0146)]),(13353920563597,[(14,0x380178801c205e082e6005280290214481e221510898600c208609070445)]),(72162971619471,[(9,0x148059403c9006410f20478903444060845030a)]),(33344662381712,[(7,0x7001b40094809940248812280b024a)]),(20152492055697,[(4,0xc0814a00612050446)]),(47573237016853,[(4,0xa403c420e20570448)]),(50087041438102,[(2,0x3800f0904)]),(39836538770583,[(3,0x6041624150903)]),(14170443025818,[(3,0x60402204b0249)]),(92744238539422,[(2,0x22049090a)]),(13596529041823,[(2,0x380170309)]),(63480021104032,[(2,0x380150422)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(59469092980099,[(21,0x1c000c8066102b0209808aa04550116804b30099204c8826241910418816440aa1805090382414112a06170141)]),(11691231583236,[(22,0x3200f8406c201e081b020d5003a104502328099402c9805c880e411512088883c411e204f09028411c122a08430245)]),(12252222106885,[(18,0x30805820cc085e020a84154083a0144c016480b208390204442a20430a0c8485412120617024c)]),(98634014501382,[(23,0x70027200b8409c1036042701135004a40250812811940229202c8232281510818820c3022140d090884114108a048f014b)]),(91383226736903,[(9,0x1c004a804c88224097140a86014209208490308)]),(71146570891405,[(15,0x7002f01094806a1035021a8091300991014810a2411110a8844c40a6140f0445)]),(50593251042832,[(2,0x280911405)]),(72809360804372,[(3,0x6082641090441)]),(73755357653909,[(4,0xa403c209609050448)]),(37555732648089,[(3,0x5201621150306)]),(22390470648223,[(2,0x2a00b0442)]),(28256996900000,[(4,0xc805c810a22170c07)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N12.H2 := by
  intro m hm
  change m ∈ ([2368, 1284, 2688] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified2368
  · exact verified1284
  · exact verified2688

end E19InsideTwelveTwoGroupcd1bd8b3e289N14

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N15

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83928496000513,[(22,0x308158203c083d4012900b4086a0215009a5003240c9101c82062809120c888644202120b08258214c0c320487014b)]),(56239128620293,[(18,0x310058402c1066020a84154083a0144a02a480b22059041c81022217110a8810c242a0909030b)]),(47400612042119,[(25,0x1c004c40160823010d5009a10450226809340299405c90124411208690424502a24110c028480c208a090b0484821240c2204890140)]),(49916837174154,[(19,0x7002704158106a0444a00e480f2203902045012220d1084882144092180f04878215c0c1a04950146)]),(27166105780365,[(21,0x1c008c405e1022900d4206a043501228051280892014880a40851208888544226209310298503c111608510145)]),(112165935751312,[(6,0x30115208190224501614190829)]),(21184957944725,[(5,0x18083a403c821a104d0448)]),(23698757653014,[(3,0x4820220930904)]),(39766669824407,[(8,0xc045d20262099090384114121208990303)]),(81536199331993,[(3,0x6041e14190483)]),(88399331233178,[(2,0x30213044a)]),(4800448864671,[(5,0x1820cc084d401684150442)]),(63583100451616,[(4,0xa8035400a40850a07)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111234067571072,[(19,0x7002740158405c0455401e90134041a015cc022441120889025c440e210f0c068485c0c0e04890141)]),(4763660379521,[(19,0x6401308158107a80252016810d4042a0134a006481922039040c5012210109058412c10a606170243)]),(46875603672068,[(20,0xd0036401f08078106a801d08228119404ca0164c02e4407208b8903c441e208f102784814208609150421)]),(100213151804933,[(14,0x320038082a40450822810740289403490164081110b8810c12120619014a)]),(98631879535878,[(17,0x1c009d000640170213808ca1024a022480b140a8840c41061811082282454108a048f014b)]),(55734733675022,[(18,0x38003900ca043c8802410f20408a064482a22091047881642412104b04428215c0c2a060f024a)]),(72843317885460,[(6,0x301194207a013ca02e21090441)]),(37556405309593,[(7,0x6041e900b40839025c411220490c08)]),(9223770770842,[(6,0x340018102a802d20226003044a)]),(83965343998367,[(4,0xc0404a006240b0c03)]),(45887835059616,[(2,0x224170144)]),(46195103011237,[(2,0x290111201)]),(99517412184508,[(2,0x248071208)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2208] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2208]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 2208]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 2208] tree2208 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82058770322436,[(20,0xd0036401b08078106a801d08228119404ca0164880e411712088883c411e204f0a028410c122a08430245)]),(38841868619273,[(15,0x6400308038207c083e02228111404b980049016408b0c0a84864209a08430249)]),(76305095277322,[(21,0x1a003c203e04270105402294014901e44072083902045012220d1084882144092180f082b8223c109e060d024a)]),(35893521264781,[(22,0x340059009c201e0222840d4088a0245009a5011240291014810a241110898824c40a6140f082c82444111608510145)]),(50947585844112,[(12,0xd002608330115408ba0245008e60092804910245016120f0148)]),(6102550319638,[(14,0x308078206a804d081e6013280a9201c811a280d12098821440a614030904)]),(63944013287577,[(11,0x6401304054083a0254c0125003108386054120e060d014b)]),(111066035293594,[(4,0xc042540164419030c)]),(83965269287327,[(9,0x1820cc040540168415120b88404300e120f0442)]),(99334147620003,[(2,0x212150482)]),(94290949374244,[(2,0x304031106)]),(57607348991400,[(7,0x6082aa01730019043c2416088d0141)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N12.H3 := by
  intro m hm
  change m ∈ ([2816, 2208, 3200] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified2816
  · exact verified2208
  · exact verified3200

end E19InsideTwelveTwoGroupcd1bd8b3e289N15

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N16

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91021778991106,[(24,0xd0046202f08198203c0465202e84134089a023cc012481520448a044480e220d104688134302a1057082882414111e08550300)]),(73264837366660,[(24,0xd0036200b08078106c0455200a81194083a0265010e805940239803c880e4117110788454280a12130821824541086048b0143)]),(47436576894469,[(18,0x308058082a1065082a81074028940349016440b20839022c4832221710218506412120617014a)]),(91062228487689,[(7,0x6081f020f40249022c301a120d0249)]),(11554368230028,[(14,0x34011820ca0234a016481120888a034480a20850c068502c241a088d0146)]),(13422212746253,[(10,0x30417420694014881e408510898824c3006088b0145)]),(89755157140111,[(7,0x5082e8057280788234242608910422)]),(15454009664400,[(8,0xa011ca012480922048a02c241e04950148)]),(111728412070038,[(5,0x18104a103c501a24031042)]),(28759641198745,[(4,0xc083ca00621150306)]),(83948150760094,[(4,0xc081c409212150446)]),(4834884100511,[(4,0xc084c9006204b0244)]),(41514391240996,[(2,0x248011086)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5680951310848,[(17,0x1c009d0056082b01155007a404d010680573008910448222409711038845c242e06090141)]),(20653034454402,[(25,0x1c009d0046080f01195006a405d08268113404898024902a408914088901c441a208d10268505c24021051048a8223c108606110140)]),(29283417627652,[(21,0x1a006c803e041aa007480ca104502328099402c9805c880e411712088883c411e204f09028410c122a08430245)]),(100213151804933,[(18,0x320038082a1055020e805128069202c8816410720408885c4086141904848220410a60617014a)]),(3409411612935,[(14,0x38009a00bc10454026809340299405c90164411140a841240c2204910244)]),(97621805474443,[(7,0x6040a4801108c84854209a08810420)]),(57400532240653,[(2,0x250051208)]),(76554572021140,[(7,0x5009e5017208190214500221090a09)]),(2380623155353,[(5,0x181079400c812e20970a0c)]),(61996033936794,[(4,0xc08160212280b024a)]),(81066446739740,[(3,0x5081a21050249)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64534649443204,[(20,0xc8036201b08078208c084d400e8119404ca0164c01e4407208b89044441e1213082182454108606130245)]),(85101154745098,[(24,0xe002e800f080f8109c041540128111402298024a00a480f22039041c5012220d1084882144092180f082b8223c109e060d0240)]),(81923042677388,[(20,0xe0026801b20058404c1065400a8115404a9402c90224419208890244480a20850c0084834111a06170146)]),(777826517133,[(18,0x34005880bc105d0116805940289804ca022480520428885442262093102984164112208510145)]),(38146842954254,[(2,0x302072040)]),(6647179224592,[(10,0x340098809c045501228047280490224501612150148)]),(99231596821012,[(7,0x608070119140088424241612030441)]),(23694736364054,[(2,0x220530904)]),(74045996944408,[(6,0x3011720428901c408e09110142)]),(11167455154329,[(4,0xe0016020e20890483)]),(31178451100063,[(3,0x680325003048b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(101520276867457,[(18,0x32009840ac103e041e900b4203a0435010a480322038a0544202120b08258214c0c320499014b)]),(68289479410947,[(21,0x1c000c4006082f02094803a04550116601328099204c8826410d140a88454410612150482821140c2e04970141)]),(49625337336708,[(20,0xd0036401b100d8403c1036041a84114083a021cc01e4407208b89044441e140509098410c108604910143)]),(21012330878343,[(18,0x38019c004c104508228113404998024a02e480b220889044300a10490485824240c2204890140)]),(14721730288394,[(19,0x7001740078407c084e020a811130039401ca00a440720408a024441a210910428415c109e060d024a)]),(11554371375756,[(15,0x70013400d9002c1065022a500b24089044481222405110b882143002140b0446)]),(777829040269,[(12,0xd0016202e900d420698014881e4085120888854422620930445)]),(57524795877902,[(7,0x6040e40810c0584824209608850307)]),(55334894950928,[(6,0x30115420ca0244501614190148)]),(94034871815059,[(4,0xc802c422e14150480)]),(101338415010967,[(8,0xd0016022e901320428604c240e0909044c)]),(28759641198745,[(4,0xc041c441e20890483)]),(62318933189787,[(2,0x301071209)]),(71028391924381,[(2,0x30119240b)]),(22392618131871,[(2,0x221010c03)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1104, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 530, 1104, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 530, 1104, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N12.H4 := by
  intro m hm
  change m ∈ ([3328, 2240, 1184, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified2240
  · exact verified1184
  · exact verified1282

end E19InsideTwelveTwoGroupcd1bd8b3e289N16

private theorem E19InsideTwelveTwoGroupcd1bd8b3e289N12.checked : E19InsideTwelveTwoGroupcd1bd8b3e289N11.H1 := E19InsideTwelveTwoGroupcd1bd8b3e289N12.main E19InsideTwelveTwoGroupcd1bd8b3e289N13.checked E19InsideTwelveTwoGroupcd1bd8b3e289N14.checked E19InsideTwelveTwoGroupcd1bd8b3e289N15.checked E19InsideTwelveTwoGroupcd1bd8b3e289N16.checked

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N17

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 399,
skip 495,
skip 2177,
skip 407,
skip 432,
skip 503,
finish [(99308565696009,[(44,0xc103c302b020f0c0aa0864302b040f0906a0444241a480b090688454241b040f0826c083c209b010f0826a0864209a811108269202c209a21150826c103c112f020f044bc043c112e8219044ba0444112e6001044b88454112e120d044b84134112f040f0421c083c1087010f0421a0864108681110421980041086408b0421884541086120d0421c083c0927010f0249a8054092682190249a04440926600102499202c092621150249860540926120d024984134092608430249)]),(71174761028362,[(18,0xa0114880e804511069101c441a820510249101c409340070306c04140c1a804503069801c0c1a50050306902040c1a21090306881240c1b4007024aa0114092a5005024a88834092a2049024a)]),(14852903125644,[(32,0x92044480a24050c06a044c281648110a0589014241a24050823c1064141a8113050689014141a210505068502c141a10470506c10641226500b0489890141226140b0489848341226104704899402c111a240504468502c111b40110146c1064051aa0150146a044c051a500b014692044051a2405014688414051a140b01468411c051a09130146)]),(107980210244621,[(12,0x92014442b041710299201440a682110a0788854281e20530a07910142086221508219804c12224405048888854122220530488)]),(23234703659663,[(30,0xa1054900680572401a2044481a82171206a015c481a84151101a2044280680570a019043c280688110909a10542426805709099043c242684150448a015c1122410f04488880c1123400f0422a1054108a500f04229043c108a240d04228880c108a14030422a805c0c2a8811030a9200c0c2a410f030a822440c2a0845030a)]),(94985618970010,[(15,0x304134027c0804409684191025c08042832841908299040c20a701090509a10641426804f05099800c1426410305098812c1426204b044a9040c092a0a13024a)]),(29265148099360,[(23,0x2880d2200a203440ae840d0c0791004301e20570c0791004241220570904a2034209e4401050491004112644010422a04340c0a180f03028413c0c0a880d0240c04140512880d0144a1034051260170144910040512205701448603c051208450144)]),(36585090614178,[(1,0x222090c07)]),(35209381810597,[(5,0x302110483a1014120e820d0483a0134120e09070242)]),(108320700312358,[(1,0x280570144)]),(57457152242599,[(2,0xa011c301e090b030b)]),(100681595761844,[(2,0x9043c3012410f0140)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x88a00000000000000000000088a000000000000000000)]),(0,[(20,0x88a00000000088a00000000000000000000000088a000000)]),(0,[(20,0x88a00000000088a000000000000000000000000000000000000000000000)]),(0,[(19,0x88a00000088a00000088a00000000000088a00000088a000000000000)]),(0,[(19,0x88a00000088a00000088a00000088a00000088a00000088a000000000)]),(0,[(19,0x88a00000000088a00000000000088a88a00000000088a00000000088a)]),(0,[(18,0x88a00088a88a00000000088a00088a00000000088a00000088a000)]),(0,[(17,0x88a00088a88a00000000088a00088a00000088a00088a88a000)]),(0,[(19,0x88a00000088a88a00000088a88a00088a00000088a00000088a88a000)]),(0,[(14,0x88a00000088a00000000088a88a88a00000088a88a)]),(2186,[]),(2186,[]),(0,[(13,0x88a88a88a88a00088a88a00088a00000088a88a)]),(0,[(12,0x88a88a88a00000088a88a00088a00088a88a)]),(2186,[]),(2186,[]),(0,[(8,0x88a88a88a00088a88a88a000)]),(0,[(9,0x88a88a88a88a00088a88a88a000)]),(2186,[]),(2186,[]),(0,[(4,0x88a00088a88a)]),(2186,[]),(2186,[]),(2186,[]),(0,[(3,0x88a88a88a)]),(2186,[]),(2186,[]),(2186,[]),(2186,[]),(2186,[]),(2186,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 530, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 530, 2368] tree2368 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N11.H2 := by
  intro m hm
  change m ∈ ([2368] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2368

end E19InsideTwelveTwoGroupcd1bd8b3e289N17

private theorem E19InsideTwelveTwoGroupcd1bd8b3e289N11.checked : E19InsideTwelveTwoGroupcd1bd8b3e289N0.H3 := E19InsideTwelveTwoGroupcd1bd8b3e289N11.main E19InsideTwelveTwoGroupcd1bd8b3e289N12.checked E19InsideTwelveTwoGroupcd1bd8b3e289N17.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N18

private def H1 : Prop := ∀ m ∈ [1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 530] ++ [m])

private def H2 : Prop := ∀ m ∈ [1284], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 530] ++ [m])

private def H3 : Prop := ∀ m ∈ [2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 530] ++ [m])

private def H4 : Prop := ∀ m ∈ [2688, 2816, 3136, 3200, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 530] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1312, 1284, 2208, 2688, 2816, 3136, 3200, 3328] : List Nat).all (fun m => (([1312] : List Nat).contains m || (([1284] : List Nat).contains m || (([2208] : List Nat).contains m || ([2688, 2816, 3136, 3200, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupcd1bd8b3e289N0.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([1312, 1284, 2208, 2688, 2816, 3136, 3200, 3328] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupcd1bd8b3e289N18

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N19

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup2356cfd3931dN0

private def H1 : Prop := ∀ m ∈ [2240, 3200], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1312] ++ [m])

private def H2 : Prop := ∀ m ∈ [2368, 2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1312] ++ [m])

private def H3 : Prop := ∀ m ∈ [3136], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1312] ++ [m])

private def H4 : Prop := ∀ m ∈ [2688, 2816], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 530, 1312] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([2208, 2240, 2368, 2688, 2816, 3136, 3200] : List Nat).all (fun m => (([2240, 3200] : List Nat).contains m || (([2368, 2208] : List Nat).contains m || (([3136] : List Nat).contains m || ([2688, 2816] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupcd1bd8b3e289N18.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([1312] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 530, 1312] [2208, 2240, 2368, 2688, 2816, 3136, 3200] [384, 384, 384, 465, 0, 0, 388, 469, 0, 400, 496, 531, 0, 0, 408, 433, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup2356cfd3931dN0

namespace E19StarGroup2356cfd3931dN1

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2932742502912,[(48,0xa4034408281051020a024c4082500d1020910444082411110209025c40838013090ba0414242e8093090b98044242e4411090b90444242e2041090be004c209b04170826a0414209a8093082698044209a4411082690444209a409708268881c209a21170826e004c0c12900d0304a04140c1280930304a015c0c1260110304940340c12411103049025c0c1221170304881040c12104d0304e004c050f04170143a4034050e81050143a015c050e6011014394034050e4411014390444050e2117014388104050e104d0143),(44,0xc105d201b04174082c105d012780133008c105cc022900d3008a0414c02280933008a015cc02380132806c105ca01a81052806a024ca01a80572806e004c8822900d2208a0414882280932208a015c882380132088c105c8222900d2088a024c822280572088e004c812e900d204ba0414812f80131103c105c440e900d1103a0414440e80931103a015c440e500d110391044440e411111039025c440f8013108ba4034422e8093108b94034422e4411108be004c408304171020)]),(30808421229185,[(48,0x8a054242f2009050ac103c142b0101050aa4034142a8101050aa0214142a804d050a9400c142a4407050a9040c142a2053050ac802410ab040f042ac083c10ab0101042aa403410aa8217042aa040410aa8085042a9400c10aa4407042a9040c10aa2217042a8485c10ab20090243c083c090f01010243a4034090e880d0243a085c090e81010243a0134090e5003024392064090e410302438a054090e221702438814c090e1217024382854090e08550243c8024052f0101014ba2034052e4819014b8a054052e0855014b),(48,0xc8024a007020f2801c0404a006880d2801a085ca0072009240cc103c9033020f240cc04049032900d240ca085c90328101240ca02149032804d240cc8024880f020f2203c0404880e880d2203a085c880f20092081c083c8206880d2081a085c8207040f140ac083c502b0101140aa4034502a8217140aa0404502a8085140aa0134502a5003140a9101c502a4103140ac0404442e880d110b92064442f020f1029c040440a6880d1029a085c40a648191029c8024242f040f090bc0404242e880d090ba0134242e4819090b),(19,0x320094806c083d201b01014806c8025101b040f4406c083d101b01014406c8025042f040f410bc0405042f20094080c083d020320094042c083d010b01014042c8025009b040f4026c083d009b01014026)]),(46510956363138,[(48,0xc101c411b01051046a404c411a81131046d0044409b80130a0bd0044282f01050a0ba044c282e808f0a0b90224282e28110a0b88834282e208d0a0b88134282f40110900902242402208d0900c041420a2208d0828e004c142b4011050a90224142a208d050a8505c142a1051050ae004c111f40110447c101c111f01050447a404c111e8113044788834111e204d04478505c111e1201044784144111f80130421d004410864089042188234108614170421c04140c22208d03088223c0c2208430308d0044050214170140),(10,0xd0045202740114089d0045011f04072044c041481138013140890224502340111106e004c411b40111046)]),(100370567731851,[(32,0xd000d100f4003410ad000d008a88073002a0854c00b40031400d000c42330205108ca201c42328215108ca0114423221190904d000c209b20190826c0814209a88070826a0854209a28010826c8064110302050440a0854110280450440980141102440b04409040c11022119044098014108221190420d000c0c1720190305a201c0c1628010305)]),(108861344428684,[(15,0x320052048c085c81224811108290244420b021710429402c410a4811104291064410b20050a05c085c281648110a058841428164811082388414142e500b0446)]),(10246231985550,[(23,0x2880f2040a0824810282091047a203c282a82090a0a9043c282b20190487c081c121e82090487a020c121e4401048790204121e2209048788164121e1415048784824121e104b0487e003c092b400f024a88434092a104b024a8243c092a090f0144)]),(35234481481232,[(4,0xc0454c01260090a0c98024141e6009024a)]),(1227518906902,[(3,0x302173009a01344126804d0a01)]),(99758689232023,[(1,0x30405108b)]),(65844265958810,[(1,0x280512041)]),(84913680472348,[(5,0x380012408e0004120e600b0483920440c2609070309)]),(17601894945189,[(4,0xa204441324107104ca0134122a2099048a)]),(46303283294263,[(3,0x304050480a405c1202500d0480)]),(98803642606271,[(1,0x340010485)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1312, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 530, 1312, 2240] tree2240 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73934241864458,[(48,0x8842420ae2085082bd001c121e82050487a0114121e6007048794014121e4407048788214121e204904878415c121f40070447c0414111e82050447a0114111e6007044794014111e4407044788424111e204904478415c111f4007030ac203c0c2b0105030aa203c0c2a8045030a9801c0c2a5005030a8a0240c2a2109030a882140c2a2049030a8415c0c2a090f030a8223c0c2b40070240c203c090301050240a203c090282050240a011409026007024094014090228090240884240902204902408415c0902090f0240),(48,0xc203cc00f01053003a203cc00e82053003a0114c00f080f2802c0414a00e880f2802a0814a00e80452803c203c880f01052203a203c880e82052203a0114880f40071404c0414501282051404a01145012500514049101c501340071084c203c4212880f1084a081442128045108494014421244071084d001c410b080f1042a203c410a500710429101c410b40071024c203c409301051024a203c40928205102494014409244071024d001c20af080f082bc041420ae880f082ba081420ae6007082b9101c20ae2809082b),(6,0xd001d101f01054407d001d040b080f4102d001d008b080f4022)]),(12104321184396,[(48,0x92044420a40911082c1064410a8113104292044410b400d0c00c8014300304190c00a044c300280950c0091064300240910c008885c300221050c00882143003400d0a05c8014281681130a05a0254281648110a0590244281622170a0588414281620850a05c8014208f04190823a044c208e8095082392044208e409108238885c208f20050446c1064111a811304468885c111a140b0446d0044109b20050426c1064109a81130426a0254109a500b042691064109a409104268885c109a2105042688214109a140b0426),(30,0xd0035022720054089c10650227400d404ac8015012b0419404ac8014a01704192805a044ca01680952805c8014902304192408a044c902280952408c801488328113220ca0254883320052048c1064812281132048d0034442f0419110ba044c442e8095110b9402c442e4811110b91064442e4091110bc1064420a80951082)]),(36492785261838,[(40,0xc80650407080f4086c203c810282032040a043450324081140cc203c441282031047a043440b24081102cc203c282a82030a0a8a064282a20590a0ac80642417080f0905a043424164401090590204241628190905884342416208f0905881642416120b0442a080c10ae120b042bc80640c1e810d0307902040c1e08570307c80640513080f0144a04340512440101448a0640512210d0144881640512141501448412c051208570144)]),(48198135751568,[(39,0x30419410bc0455042f0805404bc0455012f04193004a045cc01280973004c0454901282172404c045481130419140aa025c502b04191025a025c409648091025d0024241f04190907c0454241e8097090798024241e48090907d0024141f200d0507c1064141f01150507a045c141e8097050798024141e5009050791024141e408905078842c141e204b05078414c141f200d024aa045c092a4809024a8483c092a0a0f024a)]),(38712822588307,[(10,0x9805c282a14150500c802c120280990480850541202120504809805c1082809903029805c051209010144)]),(1227493478934,[(17,0x302174087c085d011f20174026c105d009b02174026c085cc02702172201c085c811b02171406a0134441302171049a0134412702170a01a01342806804d0904c085c090622090241)]),(108554782254231,[(11,0x302052801c0814422f02051028c0814113302050424c0414109208490242d002c050b04150142c045c050a50030142)]),(41919557808281,[(13,0x30105402aa0154812f01051044c083c302b01050c0aa083c302a20410c0ac0414281b020f082ca0154141e20890507a0154052e1815014b)]),(92247577410970,[(13,0x320132081c2004820704192081c0804820682112081a02448206805120819040c4116410310259040c282e410308279040c14264103014a)]),(40933215361308,[(17,0x3200b4402c0855100b02152408a2014822288051105904444416600b0c0790444301e88050a09a205c240a411109029044410ae48110309904440c26180f0309904440926180f0249)]),(85614536728991,[(2,0xc1065100e80550c03)]),(105562825167269,[(6,0xc045c44070405048ac0844122a4091048a8880c122a4107044c)]),(14176639530408,[(3,0x2880d20429043c502e880d0141)]),(14513814575401,[(2,0xa015c901e480f014c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1312, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 530, 1312, 3200] tree3200 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup2356cfd3931dN0.H1 := by
  intro m hm
  change m ∈ ([2240, 3200] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2240
  · exact verified3200

end E19StarGroup2356cfd3931dN1

namespace E19StarGroup2356cfd3931dN2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(22287127995009,[(48,0xa4034142a810d050aa0214142a804d050a9400c142a4407050a9040c142a2101050a88264142a2053050ac101c10ab020f042aa403410aa8217042aa043410aa8085042a9400c10aa4407042a9040c10aa2101042a8826410ab020f0243a4034090e880d0243a085c090e810d0243a0134090e5003024392054090e4103024388404090e205302438602c090e0a15024382154090f0407014ba4034052e880d014ba0434052e804d014b9400c052e4815014b9101c052e4103014b88404052e2053014b8602c052e0855014b),(48,0xa2034820682172081a02148206804d2081c101c4203020f1080a40344202880d1080a085c420280851080a013442025003108092054420244071080c101c4133020f104ca40344132880d104ca085c4132810d104ca013441325003104c9205441324407104c9040c413304071029c083c40a6900d1029a203440a682171029a043440a6808510299400c40a6481510299101c40a641031029c101c3017020f0c05a085c3016810d0c05a02143016804d0c059101c301641030c0588404301620990c058814c30170407050a),(35,0x304074806c083d201b04074406c083d101b0407410bc101d021b020f4086c101d010b020f4042c101d009b020f4026c101ca007020f2801a2034a00682172801a0434a00680852801a0134a0070407240ac083c902a900d240aa085c902a810d240aa0214902a804d240ac083c880e900d2203a2034880e82172203a0434880e80852203a0134880f04072081c083c8206900d2081)]),(90307252359556,[(48,0xa0264240e805909039805c240e440709099045c240e210709098823c240e204f0903d00342087040d0821c084c208688010821a081c208681070821a02642086601708219101c2086411708218881c2086210708218823c2087400d05039805c140e140505038410c140f400d0483c1034120f02130483a0264120e805904839805c120e220f04838823c120e204f048385014120e121304838410c120f400d04219805c10862207042185014108612070421d00340922601702488881c0922120702488410c092209070248),(46,0xd0035200f400d4400d0035040f400d4083d00350133400d402cc1034c02f0213300ba401cc02e8801300ba081cc02e8107300ba0264c02e8059300bd0034440f040d1103a401c441e88011103a0464440e80991103a0164440e440711079045c440f400d1083d0034411f400d1027d0034300e60170c038883c300f400d0a02c084c280a88010a02a081c280a81070a02a0264280a80590a029805c280a41170a028881c280a21070a028823c280a204f0a02d0034240f040d0903a2004240e81190903)]),(12361590709002,[(45,0x301054407e002cc00f01053003e002ca00b01052803e002c880f01052203e002c4213800b1042e002c409301051024e002c20af0105082be002c121e8205048794014121e44070487e002c111f40070447c0414111e82050447a0444111e804504479801c111e500504479101c111e2109044788124111e10570447e002c0c2b4007030ac04140c2a880f030aa04440c2a8045030a9801c0c2a5005030a884240c2a2085030a881240c2a1057030a8243c0c2a088f030ae002c090301050240)]),(100065247212172,[(15,0x304192048a402c81228115204890244420a40910c0692044281640910a0592044209a40910826a402c122640910489c1064111a900b04468502c111a40910426)]),(36092804046992,[(25,0x31013440bc404d042f0115410bc404d022f1013404bc0455012f10132204e0034820710132081e0034811310132044c0454811288172044a085c8113800d1107c404c441f0115110794024441e40891107c404c421710131025902244097800d0a0cc045428331013024a)]),(20593852031383,[(18,0xc404cc003800f0903c045c240f1013044c8881c11321207044ce003c109310130424c045c109310130302a02640c0a08490302e003c050b400b0142c404c050b0117014298004050a10530142)]),(5085918212249,[(9,0x301054805c083c812f01051044e002c302b01050c0ae002c141f010505079025c141e140d014a)]),(110062041010973,[(4,0xe0014902e804f20429205c441609170145)]),(41532906045730,[(3,0x241050446904140c0e180f0303)]),(33205512247593,[(5,0x2480f09099025c24270213044c9203c0c2640970309)]),(107561864170544,[(2,0xc4054901f10151049)]),(109512234303797,[(2,0xc040d009301032402)]),(107873787490359,[(2,0xc403412029017030c)]),(98803642606271,[(2,0xc401500b310050505)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1312, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 530, 1312, 2368] tree2368 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108485858763136,[(48,0x910444082411110209025c40838013090bc202c242e8105090ba024c242e6011090b91044242e4111090b8843c242e2041090be004c209b080b0826a0414209a8093082698044209a4411082690444209a409708268881c209a210f0826e004c0c0f080b0303a40340c0e81050303a024c0c0e80570303980440c0e500d0303904440c0e409703038843c0c0e20410303841340c0f80130244c202c0912900d0244a0414091280570244980440912500d0244904440912220702448843c0912204102448485c0912104d0244),(48,0xa4034c02281053008a024cc02280573008e004ca01b080b2806a0414a01a80932806a015ca01b80132208c202c8822900d2208a0414882280932208a015c882380132088c202c8222900d2088a024c822280572088e004c812f080b204ba4034812e8105204be004c440f080b1103a4034440e81051103a024c440e8057110394034440e4411110390444440e40971103e004c421f080b1087a4034421e80931087a015c421e500d108791044421e40971087e004c4083080b1020a4034408281051020a024c4082500d1020),(6,0xc202d201b080b4082c202d0127080b402be004cc023080b3008)]),(4694940902785,[(48,0xa085c420248151080c8024242e880d090ba0134242e4815090b8a054242f20090825c083c2096880d0825a085c2096481508258a05420972009050aa4034142a810d050aa0214142a804d050a9400c142a4407050a9040c142a2101050a8412c142b2009042ac083c10aa900d042aa085c10aa810d042aa021410aa5003042a9101c10aa4103042a8885c10aa2101042a8485c10ab2009030ba20340c2e4815030b8a0540c2e0855030bc8024090f020f0243a2034090e8217024392054090e2815024382854090e08550243),(44,0xc8025201b020f4806c8025101b020f4406c8025042f0815410bc8025021b020f4086c8025010b020f4042c8025009b020f4026c8024a007020f2801a2034a00682172801c8024902b020f240aa4034902a8217240aa0434902a8085240aa0134902b20092203c083c880e880d2203a085c880f20092081c083c8206880d2081a085c8207020f140aa4034502a8217140aa0434502a8085140aa0134502a5003140a9101c502a4103140aa2034442e4815110bc083c4202880d1080)]),(89731732545799,[(48,0xd005c422b4017102aa204c40aa8203102a9202c40ab40170c04a080c301280810c0498054301244170c049025c301221150c0488154301340170824e0024121740170485a4014121682030485a02041216600904859405c1216441704859025c1216205504858412412174017042498054109240970424d005c0c06180903018242c0c0740170240860240902090b0240e0024050340170140a4014050288130140980240502501701409202c05024417014088454050220550140860240502104901408242c050208490140),(9,0x340174802d005d102740174101d005d010288133004a080cc01380092405a204c812e8203204b)]),(94238757454088,[(9,0x340174083c082c812b4017110ac082c4093800d0505d005c141640950505881241417800d0421)]),(29953642535690,[(31,0x301054407c0445040b01114022c0414c00f01112802e002c501301051404e002c410b080f1042c0444410a880f1042a042c410a804b1042c041420ae2085082bc8024121e8045048788214121f800b0447c8024111f01050447a0814111e810b0447a0114111e6007044794014111e10570447c04140c2a2085030a8223c0c2b01050240)]),(29696507228812,[(20,0xc80148123400d1042a402c410a500b104292044410a44191042e0054300320050c00a0454300222170c00882143003400d090b90244242e2085090ba402c111a441904468885c111a210504468485c111a20850426)]),(55184977861134,[(5,0x24081140ca080c410a410f10429043c110a20590442)]),(35552543548944,[(10,0xc0454901301152044c045440970115050798024141e20910507c802c051f08050147c0454051e28150147)]),(71194050443796,[(8,0xc0465010b0119220ba013c810b01190901c0464108281090142a013c050a41030142)]),(27615772545558,[(5,0x340154026c085cc02740151406c0404441302171049)]),(3001665987735,[(4,0xc0814301301050c04d002c11330205044c)]),(50716187701401,[(1,0x2804b0c08)]),(13082740211098,[(1,0x301094808)]),(111301959538972,[(1,0x241110c07)]),(43990174011813,[(2,0xc0844122a2203048a)]),(3635021615923,[(1,0x212170489)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(24,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1312, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 530, 1312, 2208] tree2208 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup2356cfd3931dN0.H2 := by
  intro m hm
  change m ∈ ([2368, 2208] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2368
  · exact verified2208

end E19StarGroup2356cfd3931dN2

namespace E19StarGroup2356cfd3931dN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(39879314039425,[(48,0x9400c142a4407050a9040c142a2101050a8814c142b4003042ac806410ab0407042ac083c10aa900d042aa085c10aa810d042aa021410aa5003042a9101c10aa4103042a8840410ab40030243c8064090f020f0243a4034090e82170243a0434090e804d02439400c090e481502439040c090e2815024388404090e205302438602c090e0a15024382154090f4003014bc8064052f0407014ba4034052e810d014ba0134052e5003014b92054052e4407014b9040c052e2815014b88404052e2053014b8602c052e0855014b),(48,0xa4034502a8217140aa0434502a8085140aa0134502a5003140a9101c502a4103140ad000c420304071080c083c4202900d1080a085c420280851080a013442025003108092054420244071080d000c40a704071029c083c40a6900d1029a085c40a6810d1029a021440a6500310299205440a6440710299040c40a740030c05c8064301704070c05c083c301682170c05a0434301680850c05a0134301644070c059040c301621010c058814c30174003050ac8064142b0407050aa4034142a810d050aa0214142a804d050a),(48,0xc083d201b4003410bc8065042f0407410bd000d021b20194086c101d021b020f4086d000d010b20194042c101d010b020f4042d000d009b20194026c101d009b020f4026c8064a00704072801c083ca00682172801a0434a00680852801a0134a0072019240ac101c902b020f240aa4034902a8217240aa0434902a8085240aa0134902b20192203c083c880e900d2203a085c880e810d2203a0214880e804d2203c8064820704072081c083c8206900d2081a085c820680852081a013482074003140ac101c502b020f140a),(3,0x340034806c8065201b04074806)]),(46354731153410,[(48,0xc405c142b0119050a90224142a208d050a8505c142a1051050ad0044122b1017048ac101c122a9017048aa0804122a808f048a90224122a220d048a88234122a2043048a8505c122a1051048ad0044111f10170447c101c111f01190447a405c111e8201044788834111e204304478505c111e10510447c405c10ab0119042a9022410aa220d042a8823410aa1417042ad00440c0310170300c04640c0290170300a023c0c02408903008a0440c02208d03008810c0c0218150300841440c02091503008223c0c0208550300),(48,0xc405d011f01194047c405c811304072044c0464811290172044a0804811310171408c0464502240891408d0044441b10171106c101c441b01191106a405c441a808f110690224441b40111046c405c411b04071046c0464411a90171046a0804411b10171021c0464408640891021c0464302a40890c0a88834302a208d0c0ad0044282f01190a0ba0804282e808f0a0b90224282e28110a0b88834282e208d0a0b8810c282f4011082bc101c20a301190828a080420a2808f08289022420a22811082b8883420a2208d0828),(3,0x30119480bc405d040301194100)]),(109118613953290,[(39,0x310034088c400d008b10033003c0414c00e82053003a0444c00e80453003c0414a00f10032203c0414880f10031084a0444410a500710429101c410a60070c01a044420ae6007082b9101c20ae2109082ba0114121e6007048794014121e44070487a0444111e804504479801c111e500504479101c111e21090447a04440c2a8045030a9801c0c2a5005030a884240c2b10030240c04140902600702408415c0902090f0240)]),(73676972339852,[(16,0xc8014812302172048a045481228115110b9402c442e4419110b90244420b02171042c8014281702170a05a0454281621050a05c8014209b02170826c8014111b02170446)]),(45293173607694,[(19,0x320190904c043c2412810d0904a020c241244010904902042412210d09048823c241220590904c8064121f0207048784824121e120904428482410af20190307c043c0512141501448412c0512090f0144)]),(61931964704272,[(14,0xc0455008e90153004a025cc01310132404c0454901280472044a011c441e48091107a011c283260090a0c92024283248090829920240c1e220f024a)]),(71596262822422,[(10,0xc1034c02702173009a0134412740150904c10342412804d09049804c2412280d09049804c141212090241)]),(22101108560669,[(3,0x2411311059044c280a41130820)]),(33095990685993,[(1,0x2480f0909)]),(74003765826355,[(1,0x310090148)]),(27014317749428,[(5,0x3101920879043c2402410f04449805c108660170140)]),(56941364904245,[(3,0x24805104c90454413241150303)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1312, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 530, 1312, 3136] tree3136 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup2356cfd3931dN0.H3 := by
  intro m hm
  change m ∈ ([3136] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified3136

end E19StarGroup2356cfd3931dN3

namespace E19StarGroup2356cfd3931dN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(52872023213443,[(48,0xa012c300a60130c029104c300a20830c0288154300b20190903c0454240e88050903a0434240e808b0903a012c240e601309039104c240e281909038820c240e20550903c8064120b02090482a022c120a804b04829804c120a441304828820c120a205504828481c120b2019030bc04540c2e8805030ba04340c2e808b030ba012c0c2e6013030b8a0640c2e2083030b881540c2e1805030b824140c2f20190141c0454050688050141a04340506804b01419804c0506441301418a06405062055014186014050609050141),(47,0x320194402c0825100b01154402c8065021b02094086c8065011702094045c0455011720194025c0825009701154025c0824c02701153009a2014c026810d3009a022cc026804b3009c8064882702092209c0454882688052209a04348826808b2209a012c88270209140cc04545032810d140ca022c5032804b140c9104c503302091041c0454410688051041a04344106804b10419104c41070209102ac045440b28805102aa043440aa808b102a9104c40ab20190c02c0824300b01150c02a0434300a808b0c02)]),(11702495667461,[(48,0x88854301b02170a0ac0414282a82110a0aa041c282a80510a0a98054283241070a0a90204282a22170a0a8810c282b041909069041c241a40810906c1064142f0105050ba4054142e8107050ba0144142e6015050b91054142e4107050b90204142e2043050b85054142f04190484a4054121282110484902041212221504848505412129015030b9041c0c2a4081030ac085c09330105024ca405409328211024ca041c09328051024c9805409324107024c8885409322043024c860340932120d024c8285c09320909024c),(39,0x30419480ac085d202b0105480ac1065042301054108c1065020f04194028c1064c02a8211300aa0844882b04192083c085c820e90152083a0844820e80512083c1064810302172040c0414810290152040a0844810281072040a014481030419110ac0414442a9015110ba041c442a8051110a91054442e4107110a90204442b04191021a40544086821110219041c408640811021c1064301a82110c069041c301a40810c06)]),(64966348061450,[(48,0x9101c4213800b1042c1054410a41071042e002c4093800b082bc105420af0105082ba203c20ae8111082b9802420ae4407082b9041c20ae2809082b8842420ae2085082be002c111f04150447c0414111e90050447a0444111e600904479101c111e4107044788424111e204904478415c111f800b0427c1054109f01050427a4014109e8111042798024109e440704279041c109e2109042788214109f800b030a884240c2a1057030a8223c0c2a084f030ae002c0902880f02408a0240902210902408415c0902084f0240),(15,0x304154407e002cc01290053004e002c880e90052203e002c820e880f2083e002c501304151404a4014501241071404e002c421304151084a40144212880f1084)]),(56084786295436,[(34,0xc801520170419404ac8014902304192408a402c902281152408a0254902320052047a0254442e4811110ba0254420a481110829023c420a900b104292044410a21050c00c8014281680950a0592044281621050a0588214281720050823a0254208e481108239023c208e22170823c8014111a221704468502c111b20050426a0254109a408f04268885c109a140b0426)]),(10246232083854,[(39,0x320194104c203d0413080f4041c081c902e8209240bc203c880320192087a020c821f080f2040a200c8103080f1104a200c4413080f1086c081c421a82091086a0824411f080f102c9205c40b3080f0a0aa200c282b080f09049205c2412210d0904c203c209702070825a0824209702070442a0824110a120904429205c0c1f2019024ac203c092a4817024ac203c0512481701449043c0512210d0144850540512104b0144)]),(43996181407248,[(11,0x30805480ac2015022f08053004e0034901301152404e0034811282171405902245017800d1107e00342832280b0a0c)]),(100287637980051,[(11,0x3080b4024a012490028049108bc202c412f800909028411c121302050420a0864108212050420c202c0c0a08410144)]),(71175159302164,[(7,0x380190c00e006414168085050588424141780190480e0064050b04130142)]),(73197011815317,[(2,0xc2014821a900f014c)]),(50715646636185,[(3,0x32009050788224141e10590507)]),(28314089298209,[(1,0x28049044c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1312, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 530, 1312, 2688] tree2688 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55889097696773,[(48,0xa0844122a8051048a90204122a2217048a8810c122a1419048a84834122b80150424c4014109304150424c04141092900d0424a08441092809504249042c1092408104248885c109221070424850641092120d0424e00540c2f1005030bc04140c2e900d030ba02540c2e8051030b920240c2e410b030b902040c2e2107030b8810c0c2e180d030b824540c2e0849030bc4014092b0105024aa4034092a8211024aa0144092a4809024a9042c092a2217024a8841c092a2043024a86034092a120d024a8285c092a0849024a),(48,0x9042c408640811021e0054301b04150c06c0414301a82110c06a0254301a80510c069042c301a40810c068885c301a21070c068810c301b80150a0cc0414283282110a0ca0254283280510a0c920242832410b0a0c90204283222170a0c8841c283220430a0ce0054241b04150906c0414241a80950906a0144241a480909069042c241a408109068841c241a20430906e0054142f1005050bc1054142f0105050ba4034142e8095050ba0144142e410b050b90204142e2107050b8810c142e1419050bc4014122a900d048a),(48,0xc4014901304152404c04149012900d2404a0844901280952404a0144901380152085c4014821704152085a4034821682112085a0254821680512085e0054810310052040c1054810301052040a4034810282112040a014481038015110bc4014442f0415110bc0414442e900d110ba0254442e8051110b92024442e410b110b90204442f80151083c4014420f04151083a4034420e82111083a0254420e8051108392024420e40811083e0054408710051021c1054408701051021a4034408682111021a0254408648091021),(11,0x304154806c0415201b10054108c1055042301054108c4015012b0105404ac401500a304154028c041500a380152404)]),(47545962797834,[(48,0xa0444410a500710429101c410b080f1024a203c40928111102494014409244071024c203c20af0415082bc041420ae880f082ba081420ae8111082b9101c20ae2809082b8842420ae2085082bc1054121e500504879101c121e208504878415c121f04150447c0414111e82050447a0444111e8045044794014111e4407044788424111e204904478415c111f080f030aa203c0c2a8111030a940140c2a2809030a882140c2a1057030a8223c0c2b080f0240a203c090281110240940140902280902408415c0902090f0240),(33,0x304154407c0415101f080f4102c203d022304154088c203d008b080f2802c1054a00b01052803a203ca00a82052803a0444a00a80452803c203c880f01052203a203c880e82052203a0444880e80452203c1054501301051404a0814501281111404a01145012500514049101c5013080f1084a203c4212500510849101c4213080f1042c1054410a880f1042)]),(45430604172686,[(48,0xc203d010702074041c081c880280832200c081c821e88032087c203c810302072040a200c8102810f2040c203c441288031104a043c441244011104c081c421b02071047a0824411f0207102cc203c282b02070a0aa200c282a810f0a0a8823c282b080f0904a200c2412810f0904910042412208f0904c081c2096808308259043c209640810825888242097020704429043c110a2209044285054110a12090442c081c092b080f0144a200c0512810f0144910040512410f014488434051220590144850540512104b0144),(2,0xc081d100702074087)]),(919227506832,[(37,0x30805480ac404d022f0419404be0034a01280972804a045c9013800d2204c404c881290152204c20148207800d140ac404c502a8097140a9040c502a4089140ae0034412310131048c045441229015104892024412241031048e003420a648090829a045c141e5009050791024141e209105078414c141f800d024ae0034051f10130147c1064051f01150147a4054051e5009014792024051e28150147)]),(109083731002259,[(9,0x302054804c0815009302052400a0124412f02050484c08141082440904208825c108208410144)]),(29225178573717,[(4,0xa403c500a500f110be0024120a0905014c)]),(23767478702230,[(5,0x30209280ac0824501a280d0a018a04c241a804d0144)]),(42035535683991,[(4,0xe002c11331013044ca403c1132810f0424)]),(57862476411033,[(4,0xc083c302a44030c0a88224302a1815014b)]),(76460142906779,[(2,0xc4065100e8081048b)]),(67431432928416,[(1,0x281050c07)]),(59153316029100,[(1,0x2500b042a)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 530, 1312, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 530, 1312, 2816] tree2816 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup2356cfd3931dN0.H4 := by
  intro m hm
  change m ∈ ([2688, 2816] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2688
  · exact verified2816

end E19StarGroup2356cfd3931dN4

private theorem E19StarGroup2356cfd3931dN0.checked : E19InsideTwelveTwoGroupcd1bd8b3e289N18.H1 := E19StarGroup2356cfd3931dN0.main E19StarGroup2356cfd3931dN1.checked E19StarGroup2356cfd3931dN2.checked E19StarGroup2356cfd3931dN3.checked E19StarGroup2356cfd3931dN4.checked

private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N18.H1 := E19StarGroup2356cfd3931dN0.checked

end E19InsideTwelveTwoGroupcd1bd8b3e289N19

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N20

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 1567,
finish [(111234067571072,[(18,0x38013a00ac202e022a90134405a015cc022441120889025c50162207108786034242e06070244)]),(63369217479684,[(18,0x3400d8403c084d10028411408ca010cc02e4407208b89044441e204f09038410c122a08430149)]),(89904506055430,[(22,0x340019005c084e023284094104a0114c0024815240591034502a21030c088485c208a0915044a821140c1a048f014b)]),(98527903785223,[(19,0x7001320154802a202d0822811340299202c812e24110c048480c2092090b0445821240c2204890140)]),(28390063616137,[(13,0x19000c083e021e90054088980048816408b14018904c209a0a030249)]),(56834245302798,[(14,0x38003900cc203d0406410f2040890544412205908258221410ae060f024a)]),(80967654051983,[(2,0x248111101)]),(37658945670036,[(19,0x7000720038400c04650806820f4087a010ca02e410314008900c4222204305058220c108204930142)]),(2450861724823,[(2,0x340050504)]),(100193670934681,[(2,0x3020f2801)]),(13069855309210,[(2,0x290111025)]),(2597113864607,[(2,0x2204b0c03)]),(55929233278115,[(3,0x4a00222030303)]),(46745638969765,[(2,0x288112804)]),(31077460744999,[(2,0x250190485)]),(4727335788716,[(2,0x2480b1022)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(5680951310848,[(17,0x1c009d0056082b01154809a202d00ae6011220890444812e280b11038845c242e06090143)]),(31358185431681,[(19,0x64013040f8107c0405201a880d4080a0134a006481522039040c502a2217090b8285410aa0487014b)]),(11735147232642,[(20,0xe004e802304078082a084d00a2600920448a044480e220d10268505c24020a15048a8223c10aa06110140)]),(28184845390852,[(20,0xd0036401f040d8109a406510028411408c9805c880e411712088883c409e140509098410c122a08430149)]),(1945723316998,[(17,0x19001c084e022684094104a0114c002480b22068a00c4206140d090b84114108a060d0247)]),(1210388358535,[(14,0x38009900aa104502265017240591044421a104504858222c0c2204910244)]),(109619827048712,[(12,0xd005d201a810d28009205c812a2105102484124141608830249)]),(97072052275851,[(5,0x141039400c900241111202)]),(108861148873356,[(3,0x6400b02172048)]),(66115657666703,[(2,0x284172047)]),(38533016364176,[(2,0x284190507)]),(3445237624985,[(2,0x3020f044a)]),(30494696912288,[(2,0x2410b0449)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1567,
skip 1567,
finish [(2942909653376,[(16,0xe004e802b100d4809a015cc022441120889025c440e210f0c068485c121606070244)]),(82104021667202,[(18,0x34011840ac04652026805340289802481122815140888834409a18150a0b82854112a06010140)]),(98553589568516,[(20,0xd0036100f0213808aa20050822811940219101c822e220f108a8813c280a121309038410c122a08430149)]),(89906653244166,[(20,0xd0006042701134204a0825008a6001240591034420620450c0885034242e1045050b821540c1a048f014b)]),(29258727334151,[(19,0x70013080b4802a080d0226805330049405c90164417204b88434301210490485821240c0604890140)]),(54778344779913,[(14,0x380158807c083d200a811124059022c50062219090c8413414060493014c)]),(27915741371146,[(11,0x7001701054205a0834a00e500520408a024441a0a0f0427)]),(91269229687436,[(2,0x2500b1023)]),(83707844180111,[(9,0x18805a105d042e81032807881142426104b0444)]),(12464946848912,[(2,0x24409140a)]),(106129499720595,[(6,0x3800922018845c408e14150440)]),(72821887603095,[(2,0x3100b0424)]),(82601484890265,[(2,0x3020f2801)]),(83438602632602,[(3,0x5042241030509)]),(14887495420571,[(2,0x288073002)]),(55374208868767,[(2,0x30213044b)]),(74475179332384,[(5,0x18802a2034810a06050240)]),(44103968503208,[(3,0x4821e28170446)]),(41937340699057,[(2,0x28815280b)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(55719467268608,[(16,0xe004e802b04154809a015cc022441120889025c440e2105090b8242c110606090143)]),(22836883808897,[(19,0x6080f020f4806a2035042e810d40269400c902a4407208189064420220590c058285410aa0487014b)]),(39729717481860,[(26,0x3400d8206c084e022a90074400a081d0232810740219805c880e411711078881c420e204f0c0385014240e1043050382454120e08430149)]),(37186158735497,[(17,0x1c00ac403e041f010f4088980049016408b108a860542432104d05018240c112e0493014c)]),(10323689544458,[(13,0x1c005d001e020a820d40889401ca00a4081110688124109e060d024a)]),(100065054278284,[(8,0xd0034a01648112048890142816120d0489)]),(20045329469847,[(19,0x7001f100b808ba203d080a6001220190214482a2207108b8481c20a6104505048242410920607014c)]),(66945930313114,[(6,0x310014108a013c820640831025)]),(62181523606171,[(6,0x38011a002a102c810e18030a03)]),(40534559990175,[(3,0x6042684091025)]),(48086900265760,[(5,0x14206a0834482e20510443)]),(1950491115810,[(7,0x50802501320828603c280e088d0303)]),(72309152029479,[(4,0xa105c901e2201030b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 399,
skip 495,
skip 530,
skip 1695,
skip 1803,
skip 407,
skip 432,
skip 503,
finish [(107396514298368,[(17,0x1a008c8056082a9013402b9804488224111204b8a02c422e180d090b8281c1216088b0304)]),(40429069853313,[(19,0x68007200f8203c083d201a82174086a0134a006481522039040c502a21010c058285410aa0487014b)]),(83710182592900,[(27,0x6801b200f8802c1035200a8207408ca041d0086601722039045c500e220f11038841c409e18070a028484c240e1043050382454120e08430149)]),(72314467494662,[(19,0x6800320038109c044d081282094022980049016440d14018840c281a12170822821140c1a048f014b)]),(76425557426828,[(15,0x6801b02174805a0835022a500b204889014420a20470c008502c141a088d0146)]),(92503936733327,[(16,0xc0405201684174081a015ca01e480f24019043c811e240d11018602c20960845030a)]),(8822720662419,[(9,0x1880aa103ca0064083120b8811c240a09010307)]),(99629708650517,[(8,0xc4026020e840141068885c209a0a050442)]),(92744649482910,[(6,0x3020780879204c4092090f024c)]),(30358172810656,[(2,0x310050240)]),(62754784477610,[(2,0x2220d0240)]),(45267242060848,[(2,0x310152407)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1703]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 530, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 530, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 530, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 530, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N18.H2 := by
  intro m hm
  change m ∈ ([1284] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1284

end E19InsideTwelveTwoGroupcd1bd8b3e289N20

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N21

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 387,
skip 468,
skip 479,
skip 399,
skip 530,
finish [(59557566161280,[(37,0x280932204a015c881380132088a4034822280932088a015c822280931103a015c440e4409110390444440e40971103e004c242e8093090b91024242e4111090b8843c242f80130826a024c209a4409082690444209a409708268881c209a210f0826e004c0c0f080b0303a40340c0e80930303a015c0c0e411103039025c0c0e210f0303841340c0e80570244904440912220702448485c0912104d0244)]),(79461730018689,[(48,0xa203440b2810d102ca021440b25003102c9205440b24407102c9040c40b2880d090ba0434242e804d090b92054242e2059090bc083c2096880d0825a0434209648150825a4064142a810d050aa0214142a804d050a9400c142a4407050a9040c142a2101050a88164142a104b050ac083c10aa9019042aa043410aa8085042a9400c10aa4407042a9040c10aa2101042a8485c10aa880d030ba04340c2e5003030b920540c2e2815030b881640c2e0855030ba2034090e810d024392054090e2059024382854090e08550243),(7,0x2810d240aa0214902a804d240aa2034880e810d2203a20348207020f102c)]),(82088989805954,[(38,0xa8034820a84132082a104c811280532044a104c441a90131026a104c409a40891026c041420a2a00d0828a104c20a30105050aa8034142a8413050a90224142a8413044aa014c112a4105044a88834112a204d044a84144112b01050300a80340c0218150300822540c0308150140c04140502a00d0140a404c050284130140a014c050250110140904140502281101408901c0502204d014086054050210510140)]),(59187632580101,[(24,0xa1044901282112404a0844881682112085a084481024809110ba084440868411090690204241a900d048aa1044122a8211048aa0144122a440b048a90204122a2217048a8810c122a120d048ac0414109284110424a08441092408104248885c10920915030c)]),(5728070631688,[(13,0x288152049a0434812688151105a04344417800d1024a80142417800d0505e0034120f020b0483a8014120f800d0421a8014108609070247)]),(46068412259210,[(6,0x94014121e8205024aa042c051a480f014691054051a090f0146)]),(47488396466702,[(5,0x282030825a080c110a810f044291004110a12090442)]),(110644938543759,[(1,0x280830488)]),(4750953306256,[(1,0x221030147)]),(39857969056660,[(2,0xe0064050a08410142)]),(108389968751509,[(1,0x2104d0482)]),(91370103386409,[(1,0x2880d014c)])] [(0,[(21,0x0)]),(0,[(23,0x860860860860860860000000000000860000000860000860000860000000000000000)]),(0,[(22,0x860000000000000000000)]),(0,[(18,0x860000000860000)]),(0,[(18,0x860860860860860000000000000860000000860000860000000000)]),(0,[(17,0x860000860000000000)]),(0,[(17,0x860000860000000)]),(0,[(19,0x860000000000000000000000000000000000000860860000000860)]),(0,[(18,0x860860000000000000000000000000000000860860000860000)]),(2144,[]),(0,[(15,0x860000860000000000000000000000000000000000)]),(2144,[]),(2144,[]),(0,[(14,0x860860860860000000000000000860000000000000)]),(2144,[]),(2144,[]),(0,[(11,0x860860860860860860000000000000000)]),(0,[(10,0x860860000000000000000000000)]),(0,[(11,0x860860860860860860000000000000000)]),(0,[(10,0x860860860860860000000000000000)]),(2144,[]),(0,[(3,0x860860860)]),(0,[(3,0x860860860)]),(0,[(2,0x860860)]),(0,[(2,0x860860)]),(0,[(3,0x860860860)]),(0,[(2,0x860860)]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[])],
skip 407,
skip 432,
skip 1351,
finish [(50761498304896,[(44,0xd004500ae80573008a015ca01a80572208a4034822280572088a4034812e8057110394034440e4411110390444440e40971103d0044242e8093090b98044242e4411090b90444242e210f090bd0044209a8093082698044209a4411082690444209a409708268881c209a210f0826d00440c0f08170303a40340c0e80930303a015c0c0e60110303940340c0e411103039025c0c0e210f0303841340c0e80570244980440912500d0244904440912220702448485c0912104d0244)]),(66866874928514,[(41,0x288152044a014c811340111026c0804409a88151026a0244409a40891026c080420a301050828a205420a34011048ac0804122a8091048aa014c122a6009048a90224122a220d048a88134122a1051048aa014c112a6009044a88834112a204d044a84144112b01050300a20540c0228110300881340c0209150300822540c0340110140c2054050301050140a2054050280530140980240502281101408901c0502204d014084144050209150140)]),(40912443769096,[(25,0x2810d2800a0434812b40170505a40341416810d05059805c14165001050590254141621050505a4034120e50010483d005c1087020b0421a40341086810d04219805c10865001042190254108622150421884141086810d03078210c0c1e0a0b02478241c091e08430247)]),(89962714762761,[(17,0x282193000a0864901681112405a0864881681112205a08648116811109069202c241a408b0906a0864209a811108269202c209b010f0421a08641086440b0421848341086480b0249)]),(73876675533326,[(17,0x284152087a080c821e84152040a105440b28203102ca043440b24401102c9043c40b2841509048816424128415082591004110a410f044284824110a8415042b9043c10ae2059024a)]),(31480101343887,[(9,0x282172807a015c90068811208792044440684150488a085c1222500f0448a020c108a4803030a)]),(59603410848659,[(15,0x250031023a0124240b01110500a103c140280990500a01241402440905008811c14021047050084814121218010307a103c0512811901449400c051218010144)]),(13469689985556,[(5,0x2410305059105c050a4103014288424050a08410142)]),(97008860139927,[(1,0x2900f014c)]),(36172484394394,[(1,0x290111025)]),(76799578677918,[(1,0x244190487)]),(29258702502688,[(2,0xa20348802880d0904)]),(110068781236521,[(2,0x9203c4092480f014c)])] [(0,[(21,0x0)]),(0,[(23,0x868868868868868868868868000000000000000868000868000868000000000000000)]),(0,[(22,0x868000000000000000000)]),(0,[(18,0x868000000868000)]),(0,[(18,0x868868868868868868868000000000000000868000868000000000)]),(0,[(17,0x868000868000000000)]),(0,[(17,0x868000868000000)]),(0,[(19,0x868000000000000000000000000000000000000868868000000868)]),(0,[(18,0x868868000000000000000000000000000000868868000868000)]),(2152,[]),(0,[(15,0x868000868000000000000000000000000000000000)]),(2152,[]),(2152,[]),(0,[(14,0x868868868868868868868868000000000000000000)]),(2152,[]),(2152,[]),(0,[(9,0x868868868000000000000000000)]),(0,[(8,0x868868000000000000868000)]),(0,[(9,0x868868868868000000000868000)]),(0,[(8,0x868868868868000000868000)]),(0,[(9,0x868868868868868000000868000)]),(0,[(10,0x868868868868868868000868868000)]),(0,[(4,0x868868868)]),(2152,[]),(2152,[]),(2152,[]),(2152,[]),(2152,[]),(2152,[]),(2152,[]),(2152,[]),(2152,[]),(2152,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 530, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 530, 2208] tree2208 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N18.H3 := by
  intro m hm
  change m ∈ ([2208] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2208

end E19InsideTwelveTwoGroupcd1bd8b3e289N21

namespace E19InsideTwelveTwoGroupcd1bd8b3e289N22

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 407,
skip 432,
skip 503,
skip 1426,
skip 560]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 530, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 530, 2688] tree2688 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 407,
skip 432,
skip 503,
skip 1430,
skip 564]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 530, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 530, 2816] tree2816 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 530, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 530, 3136] tree3136 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 530, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 530, 3200] tree3200 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 530, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 530, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupcd1bd8b3e289N18.H4 := by
  intro m hm
  change m ∈ ([2688, 2816, 3136, 3200, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified2688
  · exact verified2816
  · exact verified3136
  · exact verified3200
  · exact verified3328

end E19InsideTwelveTwoGroupcd1bd8b3e289N22

private theorem E19InsideTwelveTwoGroupcd1bd8b3e289N18.checked : E19InsideTwelveTwoGroupcd1bd8b3e289N0.H4 := E19InsideTwelveTwoGroupcd1bd8b3e289N18.main E19InsideTwelveTwoGroupcd1bd8b3e289N19.checked E19InsideTwelveTwoGroupcd1bd8b3e289N20.checked E19InsideTwelveTwoGroupcd1bd8b3e289N21.checked E19InsideTwelveTwoGroupcd1bd8b3e289N22.checked

private theorem E19InsideTwelveTwoGroupcd1bd8b3e289N0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := E19InsideTwelveTwoGroupcd1bd8b3e289N0.main E19InsideTwelveTwoGroupcd1bd8b3e289N1.checked E19InsideTwelveTwoGroupcd1bd8b3e289N6.checked E19InsideTwelveTwoGroupcd1bd8b3e289N11.checked E19InsideTwelveTwoGroupcd1bd8b3e289N18.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := E19InsideTwelveTwoGroupcd1bd8b3e289N0.checked
