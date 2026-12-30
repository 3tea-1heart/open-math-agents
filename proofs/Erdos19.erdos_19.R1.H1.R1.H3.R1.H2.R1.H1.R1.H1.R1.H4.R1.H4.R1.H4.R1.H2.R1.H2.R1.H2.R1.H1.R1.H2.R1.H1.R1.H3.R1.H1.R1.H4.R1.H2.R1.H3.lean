import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupa3a4607fde47N0

private def H1 : Prop := ∀ m ∈ [328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 146] ++ [m])

private def H2 : Prop := ∀ m ∈ [584], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 146] ++ [m])

private def H3 : Prop := ∀ m ∈ [578], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 146] ++ [m])

private def H4 : Prop := ∀ m ∈ [832], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 146] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([328, 584, 578, 832] : List Nat).all (fun m => (([328] : List Nat).contains m || (([584] : List Nat).contains m || (([578] : List Nat).contains m || ([832] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([328, 584, 578, 832] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupa3a4607fde47N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupa3a4607fde47N1

private def H1 : Prop := ∀ m ∈ [580, 772], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

private def H2 : Prop := ∀ m ∈ [560, 648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

private def H3 : Prop := ∀ m ∈ [592, 672, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

private def H4 : Prop := ∀ m ∈ [578, 704, 784, 800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([560, 578, 580, 592, 648, 672, 704, 770, 772, 784, 800] : List Nat).all (fun m => (([580, 772] : List Nat).contains m || (([560, 648] : List Nat).contains m || (([592, 672, 770] : List Nat).contains m || ([578, 704, 784, 800] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupa3a4607fde47N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([328] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 146, 328] [560, 578, 580, 592, 648, 672, 704, 770, 772, 784, 800] [16, 65, 112, 0, 0, 0, 0, 161, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 8, 8, 8, 8, 8, 8] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupa3a4607fde47N1

namespace E19InsideTwelveTwoGroupa3a4607fde47N2

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupe7abab163fccN0

private def H1 : Prop := ∀ m ∈ [580], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

private def H2 : Prop := ∀ m ∈ [772], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([580, 772] : List Nat).all (fun m => (([580] : List Nat).contains m || ([772] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19InsideTwelveTwoGroupa3a4607fde47N1.H1 := by
  intro h1 h2
  intro m hm
  change m ∈ ([580, 772] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19StarGroupe7abab163fccN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupe7abab163fccN1

private def H1 : Prop := ∀ m ∈ [3328, 800, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1184, 1284, 1282, 648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [1296, 672, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [1312, 784, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([648, 672, 784, 800, 1104, 1160, 1184, 1216, 1282, 1284, 1296, 1312, 3328] : List Nat).all (fun m => (([3328, 800, 1216] : List Nat).contains m || (([1184, 1284, 1282, 648] : List Nat).contains m || (([1296, 672, 1104] : List Nat).contains m || ([1312, 784, 1160] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupe7abab163fccN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([580] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 328, 580] [648, 672, 784, 800, 1104, 1160, 1184, 1216, 1282, 1284, 1296, 1312, 3328] [0, 0, 374, 0, 0, 8, 8, 8, 8, 8, 0, 169, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 545, 1878, 392, 392, 392, 1746, 553, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupe7abab163fccN1

namespace E19StarGroupe7abab163fccN2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74921678642052,[(20,0xd0036200b08078206c084e022a90054043a0165008e600f22039045c441e2087102386004210a08410309)]),(57437271401989,[(20,0xd0016200b0105420ca105504228107402891064820e2419110b882544086180d0a068441c142e061700c0)]),(6227722650246,[(18,0x310118206c084e022690114205a04250112501128059082c823222030c08821140c2e048f00cc)]),(48965680863500,[(19,0x6802310098400c1066021290154406a0834c00a4211202389014442e220d0a058442c21160a0d0420)]),(74025298078222,[(21,0x18805c201e082b02078083a10550406810d40429800488024209120c8823c40b21415088784214141204950142)]),(32045590231695,[(17,0x1a000c200604028811420aa085d012e805728079084c82064043120a88234108604890144)]),(37092194583443,[(13,0x18400a200502326017280a91024808620470c04828140c1e028500c8)]),(91659932014742,[(2,0x2900f0142)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(54030957714308,[(19,0x6201b08078208c084d401ea0074208a0164a00e411720238883c300214070843821040c2604910243)]),(83825575634437,[(18,0x340059001c4016020aa0114806a105504228051110b882544086180d0a068441c142e061700c0)]),(72206337459464,[(19,0x7001b20058808c103d401a880d4207a0134a0024217208a88854408a14150880842041086048f00c9)]),(55959869791114,[(15,0x7001740079009c204e041b010541029400c80ae208510248440c2102049500c0)]),(30044832438798,[(15,0x6403310078403a0214a016420911048823c40b214150885828240c1e04850142)]),(65194025965840,[(16,0xd00262027040d8086a40550206809728049082482124055110a8601428320a0f024a)]),(37077212250644,[(10,0x30801820cc04651002820f40849040c80ae20470309)]),(3733898697622,[(17,0x1a00ac805e100f040d8104a403d101e840f4080a0134822a404b104284244108e04830142)]),(92998395900057,[(8,0xe002e020ea0090c0c8605421320a0f014a)]),(89070120440221,[(3,0x6022a820f042b)]),(89611440805278,[(3,0x6040e808d0425)]),(76197023427366,[(2,0x380010306)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74258108824580,[(21,0x1a006c803e100f040d8109a803d400e8213402c9805ca02e441122039045c4822204f08428284c1082061100c3)]),(22252924478981,[(17,0x1a002c800e020aa011420aa084500a24419110b882544086140d088384204142e061700c0)]),(17849274467592,[(22,0x3800d9002c4046081f02118088a8035022a8093402698014842e4115110a881142802110708498282c1086048f00c3)]),(40169592559884,[(15,0x6801b100b820cc0425401a8215408990844808e2405110b8502c2216108b0506)]),(21248739944974,[(20,0xc8066201708078103c041d403282033000910048412241911048823c40b2141508878214c0c1e04950142)]),(59617796211220,[(8,0xe0066100301194084a023ca02a24110309)]),(82898735602582,[(14,0x34015880bc201e081b02094207a0405009a4403208a88214108e04830142)]),(63035357147289,[(8,0xe002d08165003220a9040c44122097014a)]),(48379857560090,[(2,0x340034049)]),(27497737752989,[(5,0x1840aa1034c00e420b00c8)]),(20590879353247,[(9,0x1c00bc806610330213420aa02548806404300c2)]),(26682929659296,[(4,0x9010c410e06050144)]),(48709780996261,[(2,0x250010242)]),(21011811144615,[(2,0x24053024b)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupe7abab163fccN1.H1 := by
  intro m hm
  change m ∈ ([3328, 800, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified800
  · exact verified1216

end E19StarGroupe7abab163fccN2

namespace E19StarGroupe7abab163fccN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(66022777363332,[(18,0x3400d8403c10360426a007402c9803ca02e4407208b89044441e1801088284214108206130245)]),(48637582287493,[(22,0x340059001c4016083301055008a2025042a809530059106482162217102186024220e0a17050a8185c0932029500c0)]),(79421883647240,[(21,0x1c006c80162023040f8108c0445401a880d4083a0134a02a440f210b90454442a204508838282c1086048f00c3)]),(84150058195212,[(15,0x6201304198084a8035042a4211202389014442e180108858422c141a0841030b)]),(109209267513870,[(16,0xc8066201708078103c041d04068085220090824411e205908428282410ae06090142)]),(42025610166804,[(11,0x7003308015001a2005041e8085300894054482218150305)]),(76656871131925,[(11,0x7001308054080904348096240d104886034211e029900c8)]),(82863300555670,[(9,0x1a00ac1035101e8101402688214222210910142)]),(19320469506327,[(7,0x5021e809930009400c80860607014c)]),(13833558700185,[(2,0x25019104a)]),(10445798462878,[(2,0x302072029)]),(30039848827295,[(2,0x320192021)]),(47400090211239,[(2,0x24053024b)]),(111947660933549,[(2,0x288072025)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(30941213531012,[(18,0x3400d9006c4036100f040d8109a10450086600f22039045c4822220f0c0084214108206130149)]),(101417761678853,[(17,0x1a002c800e200b01054806a105504228051220c890644086180d0a068441c142e061700c0)]),(29353973236486,[(20,0xd0006401702138089a2025081282094084a0124c0025011210b90464440618110a0682114091e029700cc)]),(45667151223052,[(21,0x18804c10660212880d410aa0834c00a4211208990144480a220d1023860042816110b0846828341082029700c9)]),(31886379006095,[(7,0x510068103280789054409a108b030a)]),(1893511250452,[(16,0xe000e202b0801820ca083d02126011280a90424482220510c0a84424141606130249)]),(68055929637141,[(10,0x380098404a201488264219202584234109a029900c8)]),(30053457992598,[(12,0xc201e081b02094807a04048806204b0a0184444108e04830142)]),(54307983601817,[(7,0x700169019208188824281a10970507)]),(64871456925082,[(3,0x5202260032102)]),(82163530508703,[(5,0x1900cc084d081281152021)]),(45953220477093,[(3,0x4809206050242)]),(15601833902891,[(2,0x2900d2027)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(45407250687360,[(21,0x1c009c1055202e8817420ba085d022e6011280b9105c842e4111120b8881c301a141708828282c0c2e04890143)]),(6996661658113,[(16,0xc8066102b04078107a4065101a82174042980244812220910428442c210a029700c0)]),(37626466669955,[(18,0x320158800c0806020290074402a022cc026501322099043480a2221510418601c108a061700c6)]),(30941213531012,[(17,0x1a006c8036201b08078206c084d0822811522039045c4822220f104586004210a08410309)]),(66336468805125,[(14,0x340059001c4016020a900d420aa084488322419104085034220e0a1700c0)]),(108578940792198,[(15,0x68003200b8109c044d2012840b4104a042501125011210b8285c108a048f00cc)]),(100793373973768,[(12,0xe003604230111440694004481e20930a0a844042102084300c3)]),(93565329189259,[(9,0x1c007c203d080e820720228902c222210970245)]),(40686689268749,[(6,0x30807820b9404480b2140f0503)]),(56186155084302,[(10,0x3100b84079100484122419104784214141204950142)]),(251684598929,[(4,0xd00548092084d0142)]),(37092194583443,[(4,0xc0425023240430142)]),(103024509852566,[(5,0x1a00aa203d020242150a01)]),(9431809264795,[(2,0x280810a03)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree648 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47420201865731,[(19,0x6200304178100c0405401688054104a022d00964413210490144410620510c02821140c2e049700ca)]),(74361185418244,[(20,0xd0036401b100d8403c10360426a00f5003a104500b26017220389044409e18010842821040c22018b00c3)]),(22258027373189,[(21,0x1a00ac800e0832a0114806a10550422805130019102c842e2217102186034281a0a17050a821540932029500c0)]),(22577407039756,[(11,0x6201301094805a08548422404712028885c2816108b0506)]),(70720355709197,[(16,0xc400e100e900d4206a08450212600522029081480b2241110498814c281e0851014a)]),(100207556598286,[(5,0x19003c201d010a6001024a)]),(23657656725777,[(7,0x6802b20174407a021c440a14170843)]),(10702421377172,[(14,0x38019a00cc04251002808f300889044410a20510c0a842141406060300c4)]),(58516140378901,[(13,0x1c004c2016020e840140809104c8432404b110b8423c14320845014c)]),(68398923914134,[(10,0x34015900bc1036041290114407a0404280604830142)]),(49017926594713,[(2,0x3800b0a06)]),(44599806528539,[(2,0x320132022)]),(27497737752989,[(4,0xe0015023218170246)]),(76116787233955,[(3,0x5202a81130303)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified648 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 648] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 648]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 648]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 648] tree648 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupe7abab163fccN1.H2 := by
  intro m hm
  change m ∈ ([1184, 1284, 1282, 648] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1184
  · exact verified1284
  · exact verified1282
  · exact verified648

end E19StarGroupe7abab163fccN3

namespace E19StarGroupe7abab163fccN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74904498772868,[(22,0x3400d9006c4036100f040d8109a401d01168087402ca011cc01e4407208b8821c408e18050a0884214108606130145)]),(110196674831877,[(19,0x6800b20038082a4035082a8051220c882544086180d0a068441c212a0a17050a821540c2e029500c0)]),(57761779128588,[(16,0xd0036201304198084a402cc00a4211202389014411e18010a058442c211608410147)]),(100413577144846,[(20,0xc8066201708078103c041d021a80853000910048412241910478814c282a110f0842828240c1e04950142)]),(70479234347281,[(20,0xd0056403320178209a203d08268117404ba0124a02e410b20248600c22160a17042681814090e029700c5)]),(63308675482515,[(20,0xe0026202b10098405c2026021290094404a106502128049300b9405484064043120b882344092028500c8)]),(10884958402708,[(12,0xe006602128801404794054820620510c018500c22120a0b0309)]),(41473710148373,[(4,0xa2035080244130847)]),(22595389948057,[(8,0xe002e041e840b2801910548082109700c3)]),(13194411989530,[(2,0x24103120c)]),(71478202864029,[(5,0x1c002c082d101e08570246)]),(63034200187553,[(2,0x290150240)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(30941213531012,[(19,0x6801b200d8806c201e081b02135007a801d08228059300790454481e220f0c0084454210a08410309)]),(13452536653317,[(19,0x6800b20038802c04154022900d420888854412a20430c0a8441c212a0a17050a821540c2e029500c0)]),(22577407039756,[(16,0xd0036201304198084a80352016821521089011c442e180108858422c141a0841030b)]),(30044434504206,[(17,0x19003c402e100e82034042980048412241911048823c40b2110b05048215c0c1e04950142)]),(21213560854800,[(17,0x1a004c404e081b010d480ba4055082e8103404b9802484124109202388854141e049500c1)]),(54682887307412,[(17,0x1c00cd0066202b0801820cc04251002808f30089040c482220510c01844241406060300c4)]),(94249057143573,[(17,0x1c004c2015201e820d408090864821a404b12068885c412220570c068423c1096029900c8)]),(65271114511254,[(12,0xc1036041290114407a0405009a404b104284244140e04830142)]),(22629379092633,[(5,0x18107c041d0096421500c3)]),(39582687912474,[(2,0x282112081)]),(1109190152605,[(7,0x7000b020b44079082c440e20450246)]),(72019254760862,[(4,0xc081d011a18170246)]),(90959623530911,[(4,0xc8065102a81152021)]),(83374764566817,[(2,0x2a0050240)]),(22137639812268,[(2,0x28101030c)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(77285286751489,[(16,0xc8026080f020f4805a0405010a804d28019100c820624091044860542116029700c0)]),(65021779024772,[(20,0xc8036100f040d8109a801d0822808b402c9803c88224407208b89044300214110842821040c2204910145)]),(48641195156997,[(20,0xd002e400710058402c04154022900d420aa041d00a2441920838885c412a20430c0685034220e061700c0)]),(22577406974220,[(18,0x38009a006c4026101304198084a80352016600521089011c480a22170c008442c211608410247)]),(21248739944974,[(9,0x1900cc081c8412208f102c85054221e1085024a)]),(67775474271123,[(12,0xe002640171009420ca04450092420320218811c282a028500c8)]),(37077883339284,[(11,0x6202b0801820cc04654006808f280a9085c40a211090309)]),(59065896192789,[(8,0xe0026020e8101220990434108a029100c8)]),(40206402760857,[(7,0x7000b4005280188854412a1119014a)]),(4827828750874,[(7,0x68002809330019405c440a049500ca)]),(27497737752989,[(3,0x5023260070246)]),(73367437486495,[(3,0x6042680852021)]),(70629036068256,[(3,0x7002a40430302)]),(100176648344487,[(2,0x24053104a)]),(63222407441322,[(2,0x2208d0424)]),(29977430688046,[(2,0x250130421)]),(106214712167858,[(2,0x284051048)]),(55668357565235,[(2,0x2840b2806)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupe7abab163fccN1.H3 := by
  intro m hm
  change m ∈ ([1296, 672, 1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified672
  · exact verified1104

end E19StarGroupe7abab163fccN4

namespace E19StarGroupe7abab163fccN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(39634229959556,[(18,0x3400d8403c1036042690074043a0165008e600f22039045c441e2087102386004210a08410309)]),(92621668656645,[(16,0xd0016400710058082a403504228051220c8885c4086180d0a068441c142e061700c0)]),(48965686106380,[(17,0x18804c10660212880d4106a011cc00a441121089011c442e220d0c008442c21160a0d0420)]),(38840925461006,[(17,0x19003c401e100e82034086a0214c002440121048823c40b214150885828240c1e04850142)]),(19396929848211,[(16,0xe00264017080b4804a046500926003280a9100c840640431046828140c1e028500c8)]),(37077883339284,[(19,0x700072003880ac1066023288014107a020d009e501520849040c410620470c0a84424141606130242)]),(76658084334357,[(12,0xe0026020e810120869012c442e180d0a068423c108a029900c8)]),(21257364970390,[(14,0x34015900bc10360412900f4407a040444121403088884244108e04830142)]),(110721175736473,[(4,0xc083ca006220900c3)]),(65970970677786,[(2,0x241030a09)]),(71478202831261,[(2,0x2881700c8)]),(54426263410078,[(4,0xc081ca02640530425)]),(1972755366053,[(3,0x5013240490242)]),(94046237374893,[(2,0x3040f00c0)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(36318515207044,[(16,0xd0036100f040d8109a803d400e8411402c91044880e4117120885044210e06110248)]),(22252924478981,[(20,0xd002e400710058082a8045201a84154108a0144a01a44192029882544086180d0a068441c142e061700c0)]),(54614151415048,[(17,0x1c006c80162023040f4406a103ca002440f208a8903c408a14150880842041086048f00c9)]),(92944000588044,[(15,0x68013100b820cc0425401a900b202389014411e140b08858422c141a08470147)]),(47637019019790,[(18,0x320198805c201e040f01074101a02148802241910478814c282a110b0842828240c1e04950142)]),(79275327369489,[(10,0x340158209a203d042e410b20248600c109a06050243)]),(19681119582356,[(17,0x1880ac2006083301094400a0425011e501520849040c40a218030a01842141406060300c4)]),(23881524103957,[(16,0xe0026401308058104a403d08028101220190434809624030c0682864108a029900c8)]),(100319097789334,[(10,0x38017a00aa403d081e8101402690404410a04830142)]),(107277104751767,[(4,0xd0015013240430424)]),(97910491590809,[(3,0x6041e5003014a)]),(92788800969242,[(2,0x38001030c)]),(108551809575327,[(2,0x30213440a)]),(4545453767852,[(2,0x288051047)]),(15198364394671,[(2,0x28807014a)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(109137294048642,[(20,0xe004e802308198203a8035102a80934048a014c8402410920218901c4402204d0a03828540c0e04870140)]),(100093678686723,[(21,0x18800c105e040301014402a08250106804b30099404c88264209202888824413220510504821140c2e049700ca)]),(101310494481284,[(20,0xe0036801b200d8806c201e082302135007a801d0822805930079101c4822220f0c0084214108206130245)]),(48644964426373,[(15,0x6800b20038802c041540068809420aa0844c016440b0c048285c142a029500c0)]),(83235814524168,[(15,0x7001b20058808a2055081e5001210b90454481e20450a0a842041416084300c3)]),(4985220471052,[(10,0x301095006a0854c00a501120889011c480a140b0845)]),(28281772491284,[(9,0x1c00cd00661002820f40479040c410a20510c0a)]),(41473710148373,[(9,0x18402a100488264219202586034108a029900c8)]),(12529989327766,[(3,0x6041241150a08)]),(80483661795481,[(3,0x5081620950a0c)]),(92359249191450,[(2,0x250170142)]),(106402264824092,[(2,0x308012808)]),(10446605163934,[(2,0x320074046)]),(55775788312991,[(2,0x320192021)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 580, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 580, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 580, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupe7abab163fccN1.H4 := by
  intro m hm
  change m ∈ ([1312, 784, 1160] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1312
  · exact verified784
  · exact verified1160

end E19StarGroupe7abab163fccN5

private theorem E19StarGroupe7abab163fccN1.checked : E19StarGroupe7abab163fccN0.H1 := E19StarGroupe7abab163fccN1.main E19StarGroupe7abab163fccN2.checked E19StarGroupe7abab163fccN3.checked E19StarGroupe7abab163fccN4.checked E19StarGroupe7abab163fccN5.checked

namespace E19StarGroupe7abab163fccN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(73804987145092,[(20,0xc4036100f040d8109a401d01168087402ca011ca00a4407208b8811c2822108704408210c0c2604910145)]),(83928653276677,[(19,0x6800b20038102c0415201a8811420aa0144a0164053120c8810c301a140d08838285c1112061700c0)]),(100963324570126,[(18,0x320198805c201e040f01074807a043d010a500b22008906440a61415088784214110a04950142)]),(72575228719377,[(18,0x34015900bc104d101e8417408ba021d00924811208590144482618030885821340c0a048700c3)]),(63377394205587,[(18,0x380099005c402610169009420ca046500924409210190444808624170a0a82204051a028900c8)]),(35449750258453,[(13,0x18083a2035080244032109904344096180d084782864141a0845014c)]),(50394331126678,[(16,0xe005e802b10178104a403d021e480722019083428061111084882834108e04830142)]),(20396268662937,[(6,0x3800b80829400c902220550c0a)]),(36284156153242,[(2,0x280910509)]),(89066093756829,[(2,0x380050306)]),(75669539957151,[(4,0xc1064808610850503)]),(76300102740774,[(2,0x310034404)]),(106207053029673,[(2,0x304072108)]),(54497181369258,[(2,0x28083210b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(18576457603978,[(24,0xe002e800f20138409c0836020a880f4105a04450102500728029101c441a2049088184204140a0885042281834092a028500c0)]),(39390672886286,[(17,0x19003c401e100e900f4101a043d010a804f28059100440b214150885822140c1e04850142)]),(19500009358227,[(18,0x380099005c4056101301094404a04250092420320889010c282a088104248183c051a028900c8)]),(10689604338196,[(16,0xc4056083301194400a083d0212808540279082c8206220b102884424141608810242)]),(44245843280661,[(17,0x1c004c041d2002809140209100c8426410d110c86034281a108f050c821140922029900c8)]),(24006052060054,[(20,0xe005e802b10178206c0825201e810f40269201c821a220910258500c222210910423818240906028500c6)]),(108390082294169,[(7,0x68007040581079400c4082181500ca)]),(62672433669530,[(5,0x19009a0845021241030c0b)]),(71478202831261,[(4,0xc80560232820f240b)]),(89320733740448,[(5,0x1810aa0825010e40430240)]),(83996684135206,[(4,0xa40148092220f0849)]),(44101555327911,[(3,0x480a6110b050a)]),(101740270262569,[(6,0x30407404c9203c80ae18170309)]),(54497181434666,[(2,0x240570c0c)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 391,
skip 391,
skip 391,
skip 391,
skip 391,
skip 1795]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 328, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 328, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 328, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 328, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupe7abab163fccN0.H2 := by
  intro m hm
  change m ∈ ([772] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified772

end E19StarGroupe7abab163fccN6

private theorem E19StarGroupe7abab163fccN0.checked : E19InsideTwelveTwoGroupa3a4607fde47N1.H1 := E19StarGroupe7abab163fccN0.main E19StarGroupe7abab163fccN1.checked E19StarGroupe7abab163fccN6.checked

private theorem checked : E19InsideTwelveTwoGroupa3a4607fde47N1.H1 := E19StarGroupe7abab163fccN0.checked

end E19InsideTwelveTwoGroupa3a4607fde47N2

namespace E19InsideTwelveTwoGroupa3a4607fde47N3

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup1c9bd2c86f22N0

private def H1 : Prop := ∀ m ∈ [560], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

private def H2 : Prop := ∀ m ∈ [648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([560, 648] : List Nat).all (fun m => (([560] : List Nat).contains m || ([648] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19InsideTwelveTwoGroupa3a4607fde47N1.H2 := by
  intro h1 h2
  intro m hm
  change m ∈ ([560, 648] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19StarGroup1c9bd2c86f22N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup1c9bd2c86f22N1

private def H1 : Prop := ∀ m ∈ [1092, 1104, 1282, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [1284, 1160, 1296, 1090], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [580, 1216, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [772, 704, 1184, 648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([580, 648, 704, 770, 772, 1090, 1092, 1104, 1160, 1184, 1216, 1282, 1284, 1296, 1312] : List Nat).all (fun m => (([1092, 1104, 1282, 770] : List Nat).contains m || (([1284, 1160, 1296, 1090] : List Nat).contains m || (([580, 1216, 1312] : List Nat).contains m || ([772, 704, 1184, 648] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup1c9bd2c86f22N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([560] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 328, 560] [580, 648, 704, 770, 772, 1090, 1092, 1104, 1160, 1184, 1216, 1282, 1284, 1296, 1312] [112, 0, 161, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 169, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup1c9bd2c86f22N1

namespace E19StarGroup1c9bd2c86f22N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(100318241654277,[(21,0x1a005c800e200b08058082a8045201a84154108a041d00a2410720408885c412a20430c068441c1412048100c3)]),(79931592000262,[(17,0x1a000c802e042701134204a08250212804528089202c3022140d04228123c052e019900c5)]),(35769130621196,[(18,0x3400d8804c10660412a00d4805a085490024091202389014442e140b08858422c108e048f014b)]),(46180299290767,[(11,0x60232a01740819403c900640451101882242806084500c4)]),(73925548671891,[(18,0x320098804c20260817020b4207a08650232601720218905c412e20470c0485054140a028500c6)]),(62009827801365,[(15,0x7001301074080a0104900a410d120b89034301a140f084682814109a029900c8)]),(103239141306774,[(10,0x3800f8206c0824822a408d202588214222210910241)]),(58363779592345,[(11,0x7001704054205a012ca006480312048882440aa10990507)]),(1723632732573,[(2,0x24119042b)]),(81433385998628,[(3,0x61012500f084c)]),(12645091314470,[(2,0x320090849)]),(8913156245801,[(4,0xa4014c022110b024c)]),(84260046846764,[(2,0x320132405)]),(106288131952822,[(3,0x500ae6019084a)]),(107311197733304,[(4,0xe0056023260090425)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(17910727763201,[(14,0x320098203a80252032810140269400c902a410312048605421160485014b)]),(49082896498050,[(18,0x38013a008c2065401a90134089a024500a650092044901244402208d10268605c282e088f0140)]),(47423211998212,[(18,0x3200f8406c084d400e8411402c9805c820e408712088883c411e20430c00850441082048700c3)]),(47644762736133,[(12,0xd002e200aa0114806a105500a24081110b8810c220e048100c3)]),(83378923178890,[(17,0x1c005d001e4026900b420aa0444c012500520839015c441a204908408220410ae049500c0)]),(35906569574668,[(7,0x620124801202389014440a140b0447)]),(40315122988045,[(7,0x62006840d24028824c40a60859014a)]),(54503370707730,[(8,0xa022cc016481120288442c112e08570141)]),(67775423939475,[(2,0x3040900c8)]),(53213466497813,[(2,0x2480500c8)]),(101364899781526,[(3,0x4482620850888)]),(29211286450329,[(2,0x26015088c)]),(2628847439258,[(5,0x140489800c8226240b0884)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(382412072193,[(19,0x6401304078107a4065101a821740429402c900624091042860542816110b0845828540932029700cc)]),(40925026715011,[(16,0xe0006200288054205a082d0116601328099043480a220830c0382814108a028900ca)]),(65236957169157,[(15,0x6800b10054806a2045082a8211204089064442e20810c068441c1412048100c3)]),(112427223100806,[(13,0x1a000a40250212808930009404490162403110b8422c142e08450247)]),(12666581617546,[(14,0x3800b8409a402d0222600920839020480ae241511068821428061081024a)]),(106857605515,[(8,0xc203d080e60030a0484444212e084d00c2)]),(9552650279180,[(6,0x2840d240090244808e110b0423)]),(56735877343758,[(13,0x1900cc402e101e900f4101a043cc002410d120c88824221a08850142)]),(73678453990545,[(6,0x340154209a043c300608970142)]),(13829859839131,[(5,0x1c0089400c808a14070440)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2904691588482,[(19,0x700274011900cc2066080ea00d4809a084d01225009208290224441a208d0a0b82854111e08550140)]),(89750760195459,[(19,0x7000310018104a20150816820b4045a012ca026410d120b8820c300e1415088382814108a028900ca)]),(3664306013701,[(18,0x340059001c40154022900d4408a10550422805124049022c442e180d0883828241092048100c3)]),(79998164807046,[(13,0x1a000a802502128089402294044902a480b110b8422c142e08450247)]),(44087322716555,[(12,0xc8066101e90094203a081c82064097120285024212e048b00c2)]),(10794210732558,[(4,0xc402c4832110d0442)]),(12105847300369,[(12,0xc104d101e840f4087a01249022409112098600c210e089700c5)]),(18029362778901,[(4,0xe00250202108f014c)]),(6447889914774,[(7,0x7002e8101240388214280604830142)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup1c9bd2c86f22N1.H1 := by
  intro m hm
  change m ∈ ([1092, 1104, 1282, 770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1092
  · exact verified1104
  · exact verified1282
  · exact verified770

end E19StarGroup1c9bd2c86f22N2

namespace E19StarGroup1c9bd2c86f22N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(100421329257989,[(18,0x340059001c4016020a900d4408a1055042280512040890644086180d0883828241112048100c3)]),(27155033867014,[(18,0x340019005c084e022688094204a082502128045300094044901618110a0682114091e029700c5)]),(44737022368012,[(19,0x6801b1009820cc0825081a82154106a013490024091202389014442e20470a058442c211a0847014b)]),(63579392354830,[(16,0xc8066201708078083a080d00a66001280789064441220590a0a84214110a04950142)]),(53477355248784,[(17,0x18402c1066021a9013420ca040ca0124089202a88854408e18050a098444c141e084500c1)]),(62009823836437,[(21,0x1c004d0026201b04094402a0405008248052086890344096180f0c068503c2122108d050282234109a029900c8)]),(31152969620374,[(9,0x1900bc0825201e840f24039012c212204830142)]),(58363779625113,[(9,0x1c005c4016041e901942059400c820640971104)]),(63771945287066,[(9,0x19009a40450422600320818902c222e0a130249)]),(1933013174685,[(10,0x38005820aa203cc026411920208882c220608570246)]),(54238140705057,[(4,0xc085c82124047044c)]),(30671043887910,[(2,0x308032084)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46883965517186,[(21,0x1c009d0046203308198203a8035102a84074109a024500a6500920449010c4402208d10268505c142a088f0140)]),(102395814708611,[(18,0x380018800c0825100a840b4105a020d0096601328039043480a22083102882814108a028900c1)]),(98561765839748,[(18,0x3200d8806c201e0822a00f5003a200508228059300789044441e18010a028421c1082049100c3)]),(39397897209349,[(11,0x6800aa0034108940348216404b110b850641412048100c3)]),(106179278516493,[(7,0x6100e60132802890441122029500c5)]),(29705021049105,[(14,0x320194209a085d00924811208590244809222050c018225c109a048700c5)]),(29930051175315,[(8,0xc802d04324103120b8825c408e18090144)]),(110194659314196,[(6,0x2820f20819015c40a210850500)]),(35621548823317,[(7,0x6801248051206860342806108f014c)]),(13423342525334,[(5,0x150099201c811a404b1209)]),(84332359798937,[(10,0x3800b404b9200c48122095102a8605421320a0f024a)]),(89359775867164,[(2,0x220430244)]),(98667522100640,[(2,0x224170443)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64476059291010,[(19,0x700274011840cc101d202688154209a024500a65009204490124411a204d0a0b82854111e028100c7)]),(72155779468292,[(15,0x6401b100d8109a2005020e808740239805c822e208f1021850441086028b00c3)]),(109217420707333,[(15,0x6800b20034806a2045082a805130059402c810220430c068441c1412048100c3)]),(98763764443662,[(14,0x320198805c201d201e808530009403c4832205308428221410ae04950142)]),(73675232765073,[(18,0x2900f4209a043d010e804f280b920448216409120288821c3006110b044b82124090e028500c3)]),(82721641694099,[(5,0x1408c9010c482e180900c6)]),(46593042780949,[(12,0xe0025101a8401408092014821a241712068815c221e108f0506)]),(101521663466390,[(7,0x6802a804d240390234482614030848)]),(10995387153818,[(2,0x241030509)]),(72023395092893,[(4,0xe0014808210830246)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1090 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5637575410179,[(14,0x31001820ba40550816820930099404c821a4051104188144300e0a0500ca)]),(30046134240773,[(18,0x3400b9001c4016100aa0114806a10550422410720408885c4086180d0883842541412029500c3)]),(91919469317002,[(15,0x7001740078106a08150222600928029020480ae220d1042881242806108100c0)]),(27295516994062,[(9,0x1480598004821a4041120c8602c282a10850142)]),(82619502003091,[(7,0x5402e840f40888903c2812028900c6)]),(79601745629973,[(5,0x1c00492014211e029900c8)]),(41632798874518,[(9,0x142079201c8096241310428500c222210910506)]),(31975500558489,[(7,0x54012500324018903444122055014b)]),(2294647489691,[(2,0x260130881)])] [(0,[(21,0x0)]),(0,[(21,0x1fc180000000000000000000000000000000000000000000)]),(124,[]),(124,[]),(0,[(22,0x7c07c18018007c18007c00007c07c07c00000007c07c07c000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x18018018018018018000000000007c000000000000000000000000)]),(0,[(18,0x18018018018018018000000000007c000000000000000000000000)]),(0,[(19,0x18018018018018018000007c00007c07c000000000000000000000000)]),(0,[(16,0x18018018018018018018000007c07c07c07c000000000000)]),(0,[(15,0x1fc00018018018018018000007c07c07c00000000007c)]),(0,[(15,0x18018018018018018000007c07c07c00000000007c07c)]),(0,[(15,0x18018018018018018000007c07c07c00007c00007c07c)]),(124,[]),(124,[]),(124,[]),(124,[]),(0,[(11,0x18018018018018018000007c07c07c07c)]),(0,[(11,0x7c18007c07c18018000007c07c07c07c)]),(124,[]),(124,[]),(124,[]),(124,[]),(0,[(6,0x7c18007c07c180180)]),(124,[]),(384,[]),(384,[]),(124,[]),(124,[]),(384,[]),(384,[]),(124,[]),(124,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1090 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1090] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1090]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 1090]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 1090] tree1090 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup1c9bd2c86f22N1.H2 := by
  intro m hm
  change m ∈ ([1284, 1160, 1296, 1090] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1284
  · exact verified1160
  · exact verified1296
  · exact verified1090

end E19StarGroup1c9bd2c86f22N3

namespace E19StarGroup1c9bd2c86f22N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree580 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82068287274370,[(23,0x700274019a008c2066080f01195009a404d102a84134109a044d0122805328049010c4402208d10268505c142a04870140)]),(72172902189956,[(18,0x3400d8403c10360426a00f5003a104500b2600f208b89044441e20430c008441c210a084100c3)]),(73929970976261,[(16,0xc800e200b01055008a4035082a821140288885c412a20430c068441c1412048100c3)]),(66148288707848,[(14,0x3800d9002c0445101a820d280090454480a140f0880842041086049300c3)]),(79749595732236,[(12,0xc40260412900b410a98014808e24050a058442c211608470247)]),(54783307721230,[(11,0x64033100b8083a0214c0022419104784214141208570142)]),(58047166830864,[(8,0xc404d202a8097208490154300a0a0f00c1)]),(29945083626387,[(13,0x19004c40261013020b408c9805ca02a4043120b8825c3012028500c6)]),(31029898299924,[(8,0xc40561002880140479805c820611090142)]),(99747557937941,[(5,0x1c004a0404301a108f0422)]),(59224984918934,[(4,0xc0825101e41151042)]),(48078670041503,[(2,0x30213404a)]),(57179614787649,[(2,0x380093001)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified580 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 580] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 580]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 580]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 580] tree580 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21256492058117,[(15,0x6800b20035008a10550422805120408885c408611070840828241102048100c3)]),(56990627335050,[(21,0x1c005d001e1027020d420aa082d040a8111402294014820e4081202b88834410a20490a01842041102049500c0)]),(18499424266766,[(17,0x1a003c8066201708078203a8064c002410d120c88824411e20590a0a8225c10ae04950142)]),(20910538645777,[(19,0x6202b04134207a085d021e8087402498064a02e48112085902448092220508858421c109a049300c5)]),(73919106220947,[(9,0x1c005a103d0432811920218905c211a028900c6)]),(57418102229524,[(12,0xa800d0212808f40279805c8206405710288504c22120a010142)]),(26825195819797,[(5,0x1402092014481a1403014c)]),(85613263985558,[(7,0x5009a480720468904c410a11110504)]),(67433403625625,[(6,0x2a00928019200c48122097014b)]),(90583335097754,[(2,0x250170502)]),(106728623612188,[(2,0x248111021)]),(21793470189983,[(2,0x28095120b)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92746195985665,[(17,0x19004c101d2032880d410ba0215009a5003240a9040c40a61815084582854110a04850142)]),(28731514194948,[(16,0xd0036401f040d8109a200500b2601720839021c441e208f1021860042822084100c3)]),(30602366060037,[(14,0x340058802a204504228095402890204442e20430a068441c1412048100c3)]),(57059313257354,[(18,0x3800ba003c204d2016880f4105a08150222600928029015c410a20490a01842041102048100c0)]),(44737022368012,[(8,0xa0834c022480120238885c2216108b0423)]),(44812786839821,[(13,0x1c00bc400e100e900d300294014900a22131049821640922029500c5)]),(36950594595342,[(7,0x6200e8085300085054110a08570142)]),(59528549860243,[(4,0xa0464811a40430144)]),(44417641845525,[(8,0xd0025020248050c0685034221e0845014c)]),(24006253091734,[(7,0x7002e900f408090234809622090506)]),(49002913211543,[(4,0xa026480861113044c)]),(110720231559321,[(4,0x98054412a11190507)]),(63771945287066,[(2,0x2404f0c0b)]),(72026879672733,[(2,0x2220b0448)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup1c9bd2c86f22N1.H3 := by
  intro m hm
  change m ∈ ([580, 1216, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified580
  · exact verified1216
  · exact verified1312

end E19StarGroup1c9bd2c86f22N4

namespace E19StarGroup1c9bd2c86f22N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74033050191365,[(18,0x340059001c4016020a900d4408a10550422805120298885c4086180d0883828241112048100c3)]),(35838118568204,[(16,0xd0036201304095006a402d042a480120899011c480a22170a058442c21160a0d00c9)]),(29945083560851,[(19,0x640172009880ac4026101708098205c082d081e8219408c90444808624170c04850541102028900c6)]),(6460868367125,[(19,0x7001340098402c1026020e900f4200a08350202480520868900c40ae180d08878423c108a029900c8)]),(50428891896726,[(18,0x38017880bc201e0412900f4080a0134900e410112098500c22221091050682234108e04830142)]),(49567686602905,[(17,0x1c005d0016080b020f8083a80250816804b280189034441220550c0a85034141e029700c3)]),(19791481759130,[(15,0x6800720138084a08450122501720819013c4816220b10258605c282611090509)]),(19247105393053,[(11,0x7000b20158105a203d0232481720899010444161083042b)]),(83297401868703,[(8,0xc403e083302135005a2055012a24170242)]),(106912919784864,[(4,0xa8015010e08870422)]),(45441481972001,[(5,0x1500294054113208590240)]),(81433385998628,[(2,0x281132807)]),(74651508998950,[(5,0x18401a800510128093014c)]),(50697954005799,[(3,0x6100a50151106)]),(3333979380009,[(3,0x5101a50110a02)]),(29687302765354,[(2,0x28083240c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree704 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2903450074498,[(22,0x38013a008c2066080ea0134809a2055082682134089a024500a64089202188804411a204d0a0b8423c142a088f0140)]),(89765155343236,[(19,0x6801b08078206c084d401ea007480ca200500b2600f208b89044441e204308838421c1082049100c3)]),(3664306013701,[(10,0x320038802a10550422600320458441c1412048100c3)]),(66148288824200,[(9,0x1c006a103d041a40951202850041086049300c3)]),(88627654470158,[(12,0xc8066200e8085300090434482a208f084282824110a08570142)]),(86015881610131,[(12,0xc20250232601720218905c412e140f088882234091a028900c6)]),(88209128330005,[(4,0xa0404821a140f0422)]),(50428891896726,[(2,0x2840f208a)]),(72991149053338,[(4,0xa0845012241030884)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified704 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 704] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 704]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 704]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 704] tree704 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55817497361794,[(22,0x38013a008c4066103304075009a2055042681134048a014cc012500920849022480862201104688134142a088f0140)]),(2351959151620,[(17,0x1a006c803e100ea007402c9805ca00e411720438903c411e204308438222c1082048b0143)]),(91620941268485,[(14,0x340059001c40154022880920408885c408618090883828240902029500c3)]),(79411062365064,[(17,0x1c006c10460422a0054406a0835020e804d240b9015c480a22151024844041416084300c3)]),(72375493765646,[(8,0xa806504068085120c88824210a0857024a)]),(47433921954707,[(9,0x18405a08150232601720218903c412e180100c6)]),(71882075523861,[(6,0x3800940809014c4122110f0847)]),(81045564707734,[(10,0x380174080a0214902a404b104284444212204830142)]),(13817465945239,[(2,0x260010889)]),(14383314514073,[(5,0x140259040c302210990507)]),(63771943714202,[(4,0xa0244a02e181700ca)]),(8913156245801,[(2,0x2110b044c)]),(22687395888300,[(2,0x288150847)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree648 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49621385183747,[(16,0xe0006200304175005a2055081682094045a012cc0264051104c88144092e028300ca)]),(21256492058117,[(17,0x1a005c800d4022900d4408a105504228051300190204442e20430c06850641412048100c3)]),(4162546371466,[(15,0x7001740074805a082d02226009202b89054441a208510248603c28060881024a)]),(98523258333710,[(15,0x6403310078407a080d010a6001120c88824411e205908428221410ae04950142)]),(100073041290385,[(18,0x340158102a803d201e8413410ba043d010e804f24089024430061087044b82124090e028500c3)]),(65011478266771,[(5,0x184058903c282a028900c6)]),(53213063779093,[(6,0x3800940209201480a6240d0847)]),(110180365769622,[(5,0x1240390234482614030423)]),(45719123275929,[(8,0xe002c90064095120688824412a10970507)]),(54975853847962,[(6,0x2809124039013c409614130509)]),(98411942592925,[(2,0x2880f0841)]),(9973761546532,[(4,0xa2005022624030500)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified648 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 648] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 560, 648]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 560, 648]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 560, 648] tree648 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup1c9bd2c86f22N1.H4 := by
  intro m hm
  change m ∈ ([772, 704, 1184, 648] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified772
  · exact verified704
  · exact verified1184
  · exact verified648

end E19StarGroup1c9bd2c86f22N5

private theorem E19StarGroup1c9bd2c86f22N1.checked : E19StarGroup1c9bd2c86f22N0.H1 := E19StarGroup1c9bd2c86f22N1.main E19StarGroup1c9bd2c86f22N2.checked E19StarGroup1c9bd2c86f22N3.checked E19StarGroup1c9bd2c86f22N4.checked E19StarGroup1c9bd2c86f22N5.checked

namespace E19StarGroup1c9bd2c86f22N6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree648 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 160,
finish [(99647004185091,[(19,0x6200304178100c0405401688054104a022d0096480522099082480a220510c028421c108a061700ca)]),(71834026944005,[(17,0x1a005c800d201a8811420aa084500a2421720298885c4086180d0a068285c1112061700c0)]),(9110349749130,[(17,0x1c005d001e041b01055002a082d02228085220389054441a20490c07850541102060d024a)]),(81469998612748,[(14,0x3400d9004c402e0832900b24089085c808e2405110b8502c21160a0d0420)]),(36301545550097,[(17,0x1900cc805e0826880f4207a043d010e804924089105c80ae241308438225c109a049300c5)]),(3563913052949,[(17,0x1c004c4026100b01074800a1005041a804122019084c48062219084782864108a029900c8)]),(103583204023190,[(15,0x7002f4015880bc201e081b02094807a103d021e480721048812c280604830142)]),(29226721489049,[(4,0xa802501160a0f014a)]),(20890993386906,[(4,0xc804c80a61807014a)]),(19251400544669,[(2,0x2880f0148)]),(81098378619295,[(4,0xe005d022a4043050b)]),(45442012555553,[(4,0xc4024143208990240)]),(72417452305190,[(4,0xc200d012640490306)]),(47956556911399,[(2,0x308055004)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(55668699136515,[(17,0x1c000c4006082ea00b440aa08250116804b220990144482e209910288185c092e028300ca)]),(44294724459402,[(13,0x1c005d001d2016811124079101c410a20490c078283c1102060d024a)]),(31169016574989,[(17,0x1c00bd0016100f02174806a10350422440f204289044412620530c038503c10b2029500c5)]),(49595528301070,[(14,0x320198803c203d04068085240b91004482a20530842822140c1e04950142)]),(80281966719249,[(18,0x320175007a403d0826810f4043a013c90224091202b8600c282e08970424818140926028700c5)]),(21154891146005,[(7,0x70012405312018423c1432084500c8)]),(103583270837142,[(7,0x6802aa00f4207a0405009a24130848)]),(99561101668505,[(5,0x15004a102d0096140d0507)]),(91646339671450,[(3,0x5012240830509)]),(103629804718364,[(3,0x5100a108900c3)]),(54431477481885,[(2,0x2880f2042)]),(28841150188960,[(3,0x48086140f0443)]),(49485459278165,[(2,0x2880b0a0b)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(75944302798081,[(14,0x3400f9004c403e080e90194406a0405009a4819102984214142a0499014b)]),(73260885180931,[(20,0xe0006802b20018800c1005401688154104a022d0096420920298826440aa1415030b81854092e028300ca)]),(63037933921797,[(17,0x1a005a8045201a8811420aa084500a2421720409014c442e20430c0685034142e061700c0)]),(11273053116684,[(10,0x2a00d4805a08548422408f20238885c2816108b0420)]),(10726104708109,[(12,0xc201d201a840d408490214442a20930a078281c108e029500c5)]),(32793745725966,[(11,0x6403310078403a080d010a22090a0a8221410ae060f0242)]),(53893731594513,[(16,0xd0055081e82174087a021d009248112024888143006141708438225c0c0a049300c5)]),(59638334980885,[(4,0xe0024301a108f014c)]),(103582264499094,[(9,0x1c00bc0825201e810f240390824811a048300c2)]),(90799368450201,[(4,0xa8024900620970c0a)]),(89619876254109,[(4,0xe0015401e20450448)]),(63506192574879,[(2,0x28095050b)]),(98218570688801,[(2,0x29015044c)]),(6632516032809,[(2,0x24211044c)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(38076513092099,[(18,0x380018800c105d401688154086a022d0096601322099082480a2209910288185c092e028300ca)]),(45485075243653,[(21,0x1a00ac800d402a88094108a025500a26003210b90204442a2095102186024212a0a15044a8185c0932029500c0)]),(2513282603914,[(14,0x3800ba003c404e041aa0094105a0444880e4081110688214301e088100c0)]),(42139062409742,[(17,0x18403a80650406808530009205c8802241911048823c40b2108504428215c0c1e04950142)]),(27505955844369,[(12,0xa203d042e80492408902448092241911028600c112e084d00c3)]),(21615272362899,[(6,0x30809408ca0424481e084900c8)]),(73931714560789,[(8,0xe0024882642132029890344122108f050c)]),(24417385583510,[(6,0x340155009a0404900e10910503)]),(64871455352218,[(4,0xd000d01220a13014a)]),(54238147520801,[(2,0x2420d042c)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(90853071225347,[(20,0xe0006200304175005a105d0412808b40259804c8826420920288826440a2141704288185c092e028300ca)]),(17957957182981,[(16,0xd00164006a011420aa084500a26003210b9022c442e20430a068285c1102061700c3)]),(88275170696074,[(14,0x3800ba003a082d02226007220390834482a20851024828341102060d024a)]),(24547279018510,[(17,0x19003c401e100ea01941019205c8802241911048823c40b21415044b8214c0c1e04950142)]),(80282019049745,[(18,0x320174207a0815021e8087402492044882e4091202488814282e108705028225c109a060500c5)]),(74357469709203,[(11,0x70013080b408ca0124c02e408d12078811c211a028900c8)]),(53583366472212,[(4,0xa800d011e24110842)]),(85991055954838,[(2,0x340150842)]),(64541711990937,[(6,0x3020f2107901044812109700c3)]),(10844826315558,[(2,0x340030144)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 168,
finish [(82056978203139,[(16,0xe000620030417810aa20550412804b22099082480a2205108438185c092e028300ca)]),(98223114986117,[(21,0x1a00ac800e0832900d4408a1065082a821140289800c8816421720408810c301a140d050b822240c32049900c0)]),(17906445392778,[(17,0x1c005d001e041b01054805a203d0416811130039101c810e220d10248603c1102060d024a)]),(65778956671502,[(17,0x19003c401e100e8203402998004902e4401120c8882440b214150842822140c1e04950142)]),(26753926641807,[(18,0x380019000c200604030119480ba105d042e8103402b9200c8426408f11018500c211608450144)]),(76433541280913,[(11,0x6802b02054087920443006108704248184c090e028500c3)]),(806448679444,[(21,0x1c00ce000e400710158400c100e040701194201a0424c02e441720238904c48062211110186004141608830423)]),(65308362899733,[(6,0x3080d4800a20148426240d00c8)]),(103720669942678,[(8,0xd0056202e810120468904c280610850503)]),(100199540540568,[(4,0xc105c9002221500c2)]),(81167098096031,[(2,0x290152021)]),(64197322542496,[(2,0x240430a00)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(107018399032837,[(16,0xd002e400702054806a2045082a805130019085c810220430c0685034142e061700c0)]),(70683003526026,[(12,0xe002e800e900b44079801c880e208510248603c1102060d024a)]),(100963324570126,[(18,0x320198805c201d010a804f30009205c8802241910478814c302e14150842822140c1e04950142)]),(27505469305105,[(17,0x1a00ac104d101e840f4087980449022409120248600c282e1087044b821340c0a049300c5)]),(65561385075603,[(16,0xe0026801710098405a405520128419408ca01248812241710468811c051a028900c8)]),(101043543493140,[(9,0x1c00ca0425011e4417202388214210a0a0b0423)]),(47543170212629,[(9,0x14800a20348426405312068423c14320845014c)]),(84256571606168,[(7,0x520064801210a90204480e2085024c)]),(72023395086749,[(4,0xe0055101e40851203)]),(4619280885150,[(4,0xa0234842e0a0b0246)]),(72821615300000,[(2,0x304150144)]),(62828040169761,[(2,0x24209044c)]),(70996656986404,[(2,0x28109210a)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(2892141003267,[(17,0x18800c105d102a82094086a022d0096601322099082480a2209910288185c092e028300ca)]),(45485076292229,[(19,0x6802b20034806a20450422809540289800c842e4081102186034281a0a15044a8185c0932029500c0)]),(53090783861642,[(8,0xe002e800e900b40889101c410a180f024a)]),(39390672886286,[(14,0x310078403a080d010a804f240b91004411e20590a0a822140c1e04850142)]),(21595280737171,[(8,0xe00268017080b408c85054051a028900c6)]),(21547188634132,[(14,0x380199001a2005041e81094047a013cc0224047102884214141608810309)]),(47544378163989,[(11,0x52002820d4048a0104842622190847821140922029900c8)]),(24554960327574,[(11,0x6802a900f40809201c8806408d11048500c210a0a070423)]),(82607354496152,[(9,0x1c008980449002408110428284c109a061900c2)]),(110720634671257,[(4,0xc083c4412181500c3)]),(64871456925082,[(5,0x148089014c440a18070a0b)]),(72027958645149,[(3,0x5102e22070448)]),(27849826511137,[(2,0x34017044c)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified648 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 328, 648] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 328, 648]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 328, 648]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 328, 648] tree648 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup1c9bd2c86f22N0.H2 := by
  intro m hm
  change m ∈ ([648] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified648

end E19StarGroup1c9bd2c86f22N6

private theorem E19StarGroup1c9bd2c86f22N0.checked : E19InsideTwelveTwoGroupa3a4607fde47N1.H2 := E19StarGroup1c9bd2c86f22N0.main E19StarGroup1c9bd2c86f22N1.checked E19StarGroup1c9bd2c86f22N6.checked

private theorem checked : E19InsideTwelveTwoGroupa3a4607fde47N1.H2 := E19StarGroup1c9bd2c86f22N0.checked

end E19InsideTwelveTwoGroupa3a4607fde47N3

namespace E19InsideTwelveTwoGroupa3a4607fde47N4

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup706cce05c14fN0

private def H1 : Prop := ∀ m ∈ [592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

private def H2 : Prop := ∀ m ∈ [672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

private def H3 : Prop := ∀ m ∈ [770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([592, 672, 770] : List Nat).all (fun m => (([592] : List Nat).contains m || (([672] : List Nat).contains m || ([770] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19InsideTwelveTwoGroupa3a4607fde47N1.H3 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([592, 672, 770] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19StarGroup706cce05c14fN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup706cce05c14fN1

private def H1 : Prop := ∀ m ∈ [1284, 1216, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 592] ++ [m])

private def H2 : Prop := ∀ m ∈ [772, 1160, 648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 592] ++ [m])

private def H3 : Prop := ∀ m ∈ [1184, 672, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 592] ++ [m])

private def H4 : Prop := ∀ m ∈ [1312, 800, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 592] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([648, 672, 770, 772, 800, 1160, 1184, 1216, 1282, 1284, 1296, 1312] : List Nat).all (fun m => (([1284, 1216, 770] : List Nat).contains m || (([772, 1160, 648] : List Nat).contains m || (([1184, 672, 1282] : List Nat).contains m || ([1312, 800, 1296] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup706cce05c14fN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([592] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 328, 592] [648, 672, 770, 772, 800, 1160, 1184, 1216, 1282, 1284, 1296, 1312] [161, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 169, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup706cce05c14fN1

namespace E19StarGroup706cce05c14fN2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83951042481409,[(18,0x320098203c083d2032880d410ba0134a00644072081902644812181508858422c110a0853014b)]),(30387229858692,[(19,0x6801b200d8406c201e081b02134400a010cc02e4407208b89044442618010a08821040c2204910149)]),(100421329266181,[(18,0x340059001c4016020a900d4408a105504228051220c90204483220430a068441c1112061700c0)]),(31003324566278,[(19,0x68003200b810ba1025041281093000910348216408b1101850342222088b042281834091e029700c5)]),(67187705424398,[(19,0x640331007840bc203e040e820330009403c821e404f120c8882440b2110f0842822140c1e04950142)]),(27488600864911,[(10,0x30119420ba040ca01e241511018422c0c2a028900c4)]),(2442831219220,[(22,0x38019c001c405610030403808ca100d02126017280a9105c8206408520238900c4422181508848220c108e04930142)]),(64757394948373,[(6,0x3800944029014c4096180d0846)]),(97672861079958,[(10,0x3800fa00ac205e081a900f40808812c280610910241)]),(55957251043481,[(6,0x3800b8402a40644412181500c3)]),(65970968509850,[(5,0x148089800c809e061900ca)]),(12441180219807,[(4,0xe005e0832060900c2)]),(63516570226080,[(2,0x240430a00)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72615345167364,[(15,0x6801b200d5003a084d00b2441122039045c4822220f10478813c210e08410308)]),(21256492066309,[(16,0xd00164006a011420aa084500a2441920408885c4086140d0883842041102061700c0)]),(18499961137678,[(18,0x320198805c201d40328403300091004821a241911048823c40b2141508878225c0c1e04950142)]),(23110048395537,[(19,0x7002b10158209a104d042e8087300c9405c8216408720288881422161087044b821240c0a049300c3)]),(55219750060564,[(17,0x1c00cc100d4006820f4084a023d009e6011280a90214482220510a0982204108e06130142)]),(85422006344598,[(14,0x38017a00aa0405009a5015220190154482620850a0884444212204830142)]),(64684624588953,[(6,0x308058107a041c481a220900c3)]),(108377891166492,[(2,0x2808d2202)]),(21243714382239,[(2,0x2a00b2021)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(22,0x180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10603102766467,[(21,0x1c000c8056200302094402a022d00964417220a90434482e2215104c8501c220e10830441821140c2e028300ca)]),(39320761834372,[(17,0x1a006c8036100ea00f5003a200500b2500522039045c411618010a088421c108206110248)]),(3664306021893,[(16,0xd00164006a0114806a2045082a8211402891064811622170a068441c1092061700c0)]),(82746943876486,[(15,0x68002a0094205a04250112501128059022c4406180b08458222c108a06170247)]),(59395843627914,[(10,0x3800b4105a0814a00a4081120a8821422061081024a)]),(50699290544523,[(15,0x6101e90094203a081ca0064111204b89064480a20970c028425c112e048b00c2)]),(10253623667214,[(2,0x3100b024a)]),(14305365438737,[(3,0x60826180300c3)]),(49722200309780,[(3,0x60806a0030142)]),(22231988212501,[(8,0xc2015201e840140809100c4806180d014c)]),(950331775894,[(5,0x1a00aa0404410a14030142)]),(89870489554336,[(2,0x2500f0144)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup706cce05c14fN1.H1 := by
  intro m hm
  change m ∈ ([1284, 1216, 770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1284
  · exact verified1216
  · exact verified770

end E19StarGroup706cce05c14fN2

namespace E19StarGroup706cce05c14fN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(56775441816452,[(22,0x3080d8403c10360426a00f5003a104500b2500522089101c822e2411110986004282210870440821040c2204910149)]),(74033050199557,[(18,0x340059001c4016020a900d4408a105504228051220c9014c442e20430a068441c1112061700c0)]),(65059512157448,[(17,0x1c006c80162023040f8108c0445401a881528009041c442a20450a008220c1086029300c3)]),(94740974252301,[(14,0x380178801c201e0222900d4108a0234a00a440512088814c281e085100c8)]),(6289069609749,[(18,0x380098402c041d201e820d40809100c821a404b12018886440ae180d084782244108a029100c8)]),(99580531811479,[(13,0x1a002c102e022e820f40879010c482a14150889821240c2a04950143)]),(20561222258841,[(8,0xe002e041ea00940459040c44121815088c)]),(18013420311962,[(13,0x1c000d000e4026a00b4808a20450422809120818812c302e0619024a)]),(24194907718045,[(7,0x6802b20158105a203d023224070841)]),(82197890251167,[(7,0x6201f04198109a802d022a80952021)]),(49289772669217,[(4,0xc4026042e90150240)]),(90792731547940,[(2,0x308070884)]),(45675912061225,[(4,0xc101d201a810b2808)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1687396585987,[(21,0x18803c105e04028805420ba08250116804b30099404c882a410d202888824413220510a03821140c2e049700ca)]),(74367678192516,[(17,0x19006c201d401ea0074400a0164c02e501722089101c822e24110c008421c108206110248)]),(65641481274248,[(16,0xe0036400b1011440aa024ca0024097204a8903c442a20450a008424c1086029300c3)]),(10635249942796,[(9,0x1a006a8035042a409112028885c3002140b0845)]),(31903993934097,[(13,0x1c00ac8066202a8413300c9042c810e22050c018225c0c0a049300c5)]),(107996307016212,[(15,0x6100304035001a083d011e804f30089405482064085104288144302a08810142)]),(38197321372437,[(11,0x6100a840322099014c481a180d0a018423c1122029100c8)]),(9575026662294,[(5,0x1a00aa804c0906028500c2)]),(82132929237145,[(2,0x3800b104a)]),(92359249159578,[(4,0xd000d4016404f044a)]),(22901487311137,[(2,0x340171048)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree648 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44673582858755,[(16,0xe0006200304175005a20550412808b40259804c88264051104c881440c2e049700ca)]),(76016954022916,[(20,0xd0036401b08078109a801d10028411402c9805c880e408b12088883c411e204f0c008421c1082061100c5)]),(21089796268677,[(19,0x6802b2003820ca8045201a88114108a0144c006440b20408885c4086140d044a821540932029500c0)]),(19414163636492,[(8,0xa803520168215202889014442e140b0845)]),(72919378964749,[(14,0x310038403a4035081a81093002910144822209310298503c111608510145)]),(102406579853838,[(8,0xc201d010a440108428221410ae060f024a)]),(23107900911889,[(8,0xa104d042e8087202b88814300614170249)]),(55789507416853,[(5,0x1c0049014c211e08910148)]),(67829815581590,[(8,0xe005e802a8101204690154212204830142)]),(81995893461145,[(2,0x21815014b)]),(53197792400794,[(4,0xd000d20220895030c)]),(32991000740253,[(3,0x5023222070c01)]),(30039807404447,[(2,0x28095120b)]),(101404347008163,[(2,0x281130303)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified648 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 648] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 648]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 648]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 648] tree648 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup706cce05c14fN1.H2 := by
  intro m hm
  change m ∈ ([772, 1160, 648] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified772
  · exact verified1160
  · exact verified648

end E19StarGroup706cce05c14fN3

namespace E19StarGroup706cce05c14fN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2240432739204,[(18,0x3400d8406c201e081b020d5007a801d00b2600f280b9101c822e240f1107821040c22049100c3)]),(47469351182981,[(19,0x6800b20038802c106540228809410aa025488324081110b8810c30121107044a8185c0932029500c0)]),(111167776270862,[(16,0xc8066101e82034042980048802410d11048823c40b2110f08428221410ae06090142)]),(37405855428881,[(19,0x7002b40154407a085d010e6019280b9021c80a2241911028600c22161087044b821340c0a049300c3)]),(37627563786772,[(12,0xe00651002820f40279405482064085120888144302a08810142)]),(73358336443157,[(12,0xe002502024413202989034442e2091102b86034211e0891014c)]),(85420928422806,[(10,0x340154407a0405009a5015204688214222210910241)]),(11618442394775,[(6,0x2a00f408b9800480860851030a)]),(11634535444633,[(2,0x2a009084c)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(66289197442305,[(16,0xc8026080e90194406a0215009a4103204c901644812181508458221410b20499014b)]),(82063992438146,[(21,0x1c009d0045402688154109a044d0122805320449010c481a22011046881443022111108478223c10a206070140)]),(67221003604868,[(16,0xd0036101b08075003a200500b26017208b8883c300211150843821040c2204910143)]),(12456104306181,[(13,0x1a002c800e200aa0114806a10548102221710218441c0c2e029500c0)]),(19413492543756,[(3,0x5201640510426)]),(32002939070990,[(11,0x620168203404298004821a208f102c8605c221e0885024a)]),(90950522487573,[(9,0x14807a1004821a4053104886034211e0891014c)]),(67828742378390,[(4,0xe005d0202404b0241)]),(82132929237145,[(10,0x3800b8402c083d0816804b300a90154482a181100c3)]),(39582687870362,[(2,0x29011024a)]),(4407725035933,[(2,0x281193003)]),(91606090819999,[(3,0x60832085100c2)]),(31697584003361,[(4,0xa40550416600500c7)]),(91387266208551,[(2,0x284170427)]),(4780450423603,[(2,0x2881900c0)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4786230447361,[(18,0x320098203a4065101a821740429800ca0064101204c9010c4812181508858422c110a0853014b)]),(35994402063747,[(18,0x380018800c08252016880540459804c882a410d202889064442a20990c03821140c2e028900ca)]),(30387229858692,[(16,0xd0036401b08074400a0454c02e4407208b89044411618010a088421c108206110248)]),(65236957177349,[(13,0x1a002c800d201a841541089106481022217104085034220e061700c0)]),(94679736265099,[(16,0xe003e8007080f4804a101d040e810520819021480861805084b8225c1082048b00c2)]),(2382049947917,[(12,0xc400e100e840d408498014a00a4405110a8824c1122029500c8)]),(58385178339854,[(8,0xc402c88022209088684214110a060f024a)]),(75878016594193,[(5,0x182099405c0c0a049300c3)]),(41490240865171,[(3,0x4808614150144)]),(97672995281814,[(4,0xd00550202408d0142)]),(46803067708567,[(3,0x501321415044c)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup706cce05c14fN1.H3 := by
  intro m hm
  change m ∈ ([1184, 672, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1184
  · exact verified672
  · exact verified1282

end E19StarGroup706cce05c14fN4

namespace E19StarGroup706cce05c14fN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(75154949459201,[(18,0x320098203a4065101a82174042a0134a006440720819026440a6181508858422c110a0853014b)]),(37671494392708,[(20,0xd0036401b08074803a2005010e805940239803c880e411711078821c408e18010a088421c108206110248)]),(33351145137669,[(15,0x6800b20038802a20450422805120408885c4086180d0a068441c0c2e049500c0)]),(46465566487565,[(21,0x1c00bd0016200708074806a084502126013280891014810a4045110a8824c40a618070a078222c10b2029500c5)]),(40799422163470,[(9,0x14087a0214c002500f20278443c110a060f0242)]),(23898055869331,[(5,0x14404a0424a02a40430307)]),(46971002032917,[(3,0x7001281010847)]),(23849354664854,[(5,0x1c00b90154222210910241)]),(108522152480921,[(4,0xc083c412a111900c3)]),(31706174232865,[(2,0x3041700c7)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10052423269762,[(21,0x1c009d0046080ea013440aa104d02268091280490224809222011046881343022141708888223c10a206070140)]),(21591271052164,[(19,0x6801b200d8406c201d401ea0074400a106500b25007208b9021c300214110843821040c2204910143)]),(68535516177925,[(18,0x340059001c401540228811420aa084500a2500b20839020480a62217102186034281a061700c0)]),(59258404674442,[(14,0x3800b9009c204e041a820b4102a0114410a20490881842041102049500c0)]),(27296053729806,[(9,0x18803a0214821a220910478442c110a04850142)]),(6257169439638,[(14,0x2900f4080a0134822a408d202588824410a111108488211c0c1204830142)]),(81988345767063,[(2,0x2820f0424)]),(90799372644505,[(2,0x3040500c3)]),(92359249155482,[(5,0x14808a024440961817044a)]),(20561649752348,[(3,0x5011a084300c3)]),(102066330802465,[(2,0x2901500c7)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(48766670392577,[(19,0x640130407480ca2035010a804d28019101c8206409912038814c302a110b08458221410a60607014b)]),(3998950792068,[(18,0x3400d9006c201d200e8087402ca011cc02e411710438811c300214110843821040c2204910145)]),(47644769560069,[(16,0xd0016400702054806a2045082a805128059106481022419102185034220e061700c0)]),(10068314790156,[(9,0x18804a402d101a404712028823c2816108b0147)]),(99139045405709,[(15,0x51022840d40849804ca0224405204290114481e209310298601c281e0859014a)]),(102372077513230,[(10,0x310074087a0214c002500f20278443c210a0885024a)]),(75873721626897,[(15,0x60826880f4209a045cc032410b20288821c3006110b044b821240c0a049300c3)]),(66675929088915,[(6,0x380098804c202c411a028d00c8)]),(100815168609174,[(2,0x2840f0848)]),(20396366692505,[(3,0x700164097084b)]),(13194410376602,[(2,0x34003044a)]),(76971197419933,[(3,0x7000a08910246)]),(31046615895456,[(2,0x2140f0443)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 592, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 328, 592, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 328, 592, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup706cce05c14fN1.H4 := by
  intro m hm
  change m ∈ ([1312, 800, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1312
  · exact verified800
  · exact verified1296

end E19StarGroup706cce05c14fN5

private theorem E19StarGroup706cce05c14fN1.checked : E19StarGroup706cce05c14fN0.H1 := E19StarGroup706cce05c14fN1.main E19StarGroup706cce05c14fN2.checked E19StarGroup706cce05c14fN3.checked E19StarGroup706cce05c14fN4.checked E19StarGroup706cce05c14fN5.checked

namespace E19StarGroup706cce05c14fN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(90300498936323,[(18,0x380018800c105d102a82094045a012c821a2417104186014220e0a0504228185c0c2a049700ca)]),(21043654333444,[(17,0x19006a801d10028411402c9084c840e411520438903c41161801088a8421c108206110143)]),(911232148997,[(17,0x1a002c800e200aa0114806a20450822480920458885c220e1095050b821240c2e029500c0)]),(79998164807046,[(14,0x340019005a80250212808940229202c842e220308458285c108a06170247)]),(58828857842570,[(8,0xe002e800e820b408890204482a20850840)]),(45736455809419,[(14,0x34003900cc403d2012820724009040c480a2215104b86014222208970245)]),(10794349140494,[(6,0x308074087a013c110a060f024a)]),(14854626357521,[(6,0x2840f4087908443006089700c5)]),(47523176824852,[(4,0xe00661032088300c4)]),(70633179677461,[(6,0x380098402c1025201e4213014c)]),(111828468030358,[(2,0x2810f0142)]),(92579263217817,[(2,0x3020f00c3)]),(94811849428384,[(2,0x2a0050443)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(41062591202691,[(19,0x7000340018800c0825102a82094045a012c821a4051120c88144300a1107084382814108a061700ca)]),(54580713528196,[(18,0x3100d8403c10360426a00f5003a104500b2411512078883c300211150440821040c2604910149)]),(71279976326661,[(16,0xd0016400701054806a204508224053110b8810c220e1095050b822240c2e029500c0)]),(31144348785166,[(18,0x320198803c201e080e820340429205c821a241911048813c2216108504428183c092a028500c7)]),(27638831995152,[(17,0x1a004c404e0833010d480ba4055082e8103404b9082480aa2419110a8444c141e049500c1)]),(105817551766293,[(15,0x7001340098402c041d4002900f4106a01048426410d202986034211e0a1900c8)]),(50427615556502,[(13,0x1c00bc201e0412900f4207a043d009a48070c0684234111a04830142)]),(45169367462041,[(5,0x1c005c041d401248031104)]),(19791478613402,[(3,0x64026804f0c03)]),(17602129432989,[(7,0x6402b01194407a0464108a060b0246)]),(84946669316511,[(4,0xc1065102a81151025)]),(109111984950688,[(2,0x240430240)]),(50939171711265,[(2,0x29015042c)]),(22888728042788,[(5,0x1440090854841208890420)]),(3883735193897,[(2,0x242111024)]),(30237058579242,[(2,0x3200f2106)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(58654776722819,[(20,0xe0006200302095005a402d102a82094045a012c80a22419104188144300a11070502821140c2e028900ca)]),(38532760638468,[(15,0x6401aa0074400a104500b2411520438903c411e1115084382804108206110143)]),(62483883300357,[(12,0xd00164006a0114806a20450822408120298810c212a029500c0)]),(45746834426382,[(18,0x320198805c203d04068085240b904344832208f10298605c2216108504428215c0c1e04950142)]),(58831199166737,[(17,0x1a00ac104d101e840f410ba043d00924811204890124482620870c018225c0c0a048700c3)]),(17856624689941,[(8,0xe0026100b0409480790434211e029900c8)]),(32835431089046,[(10,0x380175007a403d021e4815204684244141a04830142)]),(105563059655069,[(3,0x5023220450422)]),(94811831045536,[(3,0x7002aa0050443)]),(107563886319905,[(2,0x29015044c)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(92636557968771,[(25,0x1c000d0056200304158104a802d082e82094045a012cc026420920869014c48322083102c88154220e0a0504228185c0c2a028900ca)]),(18503418193413,[(14,0x340059001a804508224081110b8810c220e1081050b822040c2e029500c0)]),(41580269706122,[(17,0x1c005d001e402710134105a0444c00e420d204088214409211030840828341102060d024a)]),(19599074040334,[(15,0x6100ea01941019205c821a241911048823c40b2110b044b8214c0c1e04950142)]),(23659317702929,[(16,0xc104d081e810f4043a0124901a410b2048901244832220508438225c109a049300c5)]),(47537269605267,[(4,0xc20250222028900c6)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(4235535115521,[(17,0x19004c101d2032880d410ba0214c006481520819010c48121815084582854110a0499014b)]),(40925018064259,[(19,0x7000310018104a401d102a808b300990824821a4051120c88854410618050502821140c2e028900ca)]),(73826621363076,[(14,0x308074400a0454c01e240f11078881c410e18010843821040c2204910143)]),(106468913390213,[(18,0x340059001c40160832900d4408a10450422600b208590204442e208108838285c0c2e049900c0)]),(107479420775814,[(12,0xd00050816820940849202c842e221708458285c108a06170247)]),(14848428153738,[(7,0x70016811120408905422061081024a)]),(1779610397067,[(11,0x7001f400388079200484064043110a84444112e084d00c2)]),(28395158673934,[(9,0x18403a043d010a481710478442c110a060f0142)]),(76427233047697,[(9,0x1a00aa104c901a40910c018421c112e08490142)]),(37641950167955,[(5,0x18404a103d0232404300c8)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(40925152249219,[(19,0x7000310018104a20550096601321049043481264051120c88144300a1107084382814108a061700ca)]),(73822326395780,[(17,0x19006c201e0822880140219803c822a240f11078881c300211150843821040c2602930143)]),(97668255393285,[(17,0x1a002c800e200b01054806a204508224081120c8810c220e1095050b822240c2e029500c0)]),(27155033867014,[(20,0xd0006401710138209c084e022688094204a08250212804530009202c842e22030c0882114091e029700c5)]),(63579530762766,[(17,0x19003c201d0406805330009205c821e404f120c8882440b2110b0842822140c1e04950142)]),(32436403189903,[(12,0xa400d042e810324019084c8112241511018422c108a061500c4)]),(58974910766224,[(13,0x18402c1066021a9013420ca040c84124089202388854141e049500c1)]),(2455446931988,[(11,0x700338003820cc100d08068109208b8884440a208830249)]),(62009828016405,[(4,0xe00248426088d014c)]),(103169840405398,[(3,0x60412900f0443)]),(110721574195353,[(2,0x3800b2401)]),(63771943724442,[(3,0x5202248072081)]),(24299071755832,[(2,0x290153004)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(73805146526596,[(17,0x19006c201e082288014045a0164c01e411512078821c222a108704218184c0922028b0143)]),(106464348411397,[(15,0x6800b20038802a40351022841140299020440861107084a828240c2e029500c0)]),(75010809889672,[(17,0x1c006c4056042a880d4207a0134c02e4217208b9025480ae204508838282c0c1e049300c3)]),(103161945172494,[(20,0xd001e4033100b4807a043d010a804f30009043c809e241910478814c221e108504428215c0c1e04950142)]),(72591886496017,[(19,0x60826900f4209a043d010e804924069042c81224051120c8600c221608970424818140926028700c5)]),(63927150019475,[(14,0x380098405a405508328119300b9080c8086241710468811c3002028d00c8)]),(35448807588629,[(6,0x24213120688244211e0a190506)]),(103169855599510,[(5,0x140809201c410a10910503)]),(84257248134296,[(2,0x242150426)]),(22588845281433,[(2,0x3800b084b)]),(37383667781018,[(4,0xa0244900e204b0509)]),(41037071169951,[(2,0x280952109)]),(77219661811104,[(2,0x380150443)]),(109505589289257,[(2,0x24211044c)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(35987591681410,[(22,0x38013a008c101d202688154089a024500a64809210090424811240491100882344086181108888423c10a206070140)]),(5740779636099,[(21,0x18800c0825201688154104a04350116804b300990824821a4051104188144300a11070502821140c2e028900ca)]),(39084633527172,[(12,0xd0036100e8801402c9805c822a22070c0084454210e08410248)]),(59241176505226,[(14,0x3800ba003c204e0826900b4407a082d0222420d2040881242102049500c0)]),(37191246977550,[(17,0x19003c402e100e900f4101a043d009e6001240b9043c809e20590885822140c1e04850142)]),(44244900610837,[(5,0x1110c8423c1432049100c8)]),(19608097528726,[(2,0x320170848)]),(110720231559321,[(4,0x9200c812a0a0f00c3)]),(63771943724442,[(2,0x3201300ca)]),(70378687533469,[(3,0x7000a22070448)]),(30048886991137,[(2,0x34017044c)]),(35294659969570,[(2,0x242090446)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 328, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 328, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 328, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 328, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup706cce05c14fN0.H2 := by
  intro m hm
  change m ∈ ([672] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified672

end E19StarGroup706cce05c14fN6

namespace E19StarGroup706cce05c14fN7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 160,
skip 160,
finish [(6187892965891,[(18,0x320158800c105d100a82094045a012ca0264413210488854410611070502821140c2e049700ca)]),(4615582074246,[(21,0x1a000c804e042688094104a042d01128045240a9202c842e4101110186044281a0a17042a8185c091e048b00c5)]),(62007166901130,[(18,0x3800ba003c804e102688054102a0445008a5005220388834410a10810502821140c0a049500c0)]),(20471291259275,[(19,0x6800720194804a081d009a420320819025c810a2215104b8601422221097050a8225c1082048b00c2)]),(46388168858252,[(8,0x92044882240911042860042216108d0306)]),(44268691251469,[(12,0xe005e200708078208a0424a00a480522028824c281e0859014a)]),(36092138002958,[(14,0x320078803a403d021e804f280591004821e40850a0a8442c110a060f0142)]),(44541440307473,[(2,0x2880f2048)]),(11651610064916,[(2,0x380190441)]),(48643891888917,[(2,0x2180d014c)]),(19607602895766,[(6,0x38017a00aa403c811a06090142)]),(55953056867479,[(2,0x288050143)]),(9158130411809,[(2,0x29015240c)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 328, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 328, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 328, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 328, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup706cce05c14fN0.H3 := by
  intro m hm
  change m ∈ ([770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified770

end E19StarGroup706cce05c14fN7

private theorem E19StarGroup706cce05c14fN0.checked : E19InsideTwelveTwoGroupa3a4607fde47N1.H3 := E19StarGroup706cce05c14fN0.main E19StarGroup706cce05c14fN1.checked E19StarGroup706cce05c14fN6.checked E19StarGroup706cce05c14fN7.checked

private theorem checked : E19InsideTwelveTwoGroupa3a4607fde47N1.H3 := E19StarGroup706cce05c14fN0.checked

end E19InsideTwelveTwoGroupa3a4607fde47N4

namespace E19InsideTwelveTwoGroupa3a4607fde47N5

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupa9b9328dac1cN0

private def H1 : Prop := ∀ m ∈ [578], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

private def H2 : Prop := ∀ m ∈ [704], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

private def H3 : Prop := ∀ m ∈ [784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

private def H4 : Prop := ∀ m ∈ [800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 328] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([578, 704, 784, 800] : List Nat).all (fun m => (([578] : List Nat).contains m || (([704] : List Nat).contains m || (([784] : List Nat).contains m || ([800] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupa3a4607fde47N1.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([578, 704, 784, 800] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupa9b9328dac1cN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupa9b9328dac1cN1

private def H1 : Prop := ∀ m ∈ [1284, 1104, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 578] ++ [m])

private def H2 : Prop := ∀ m ∈ [1184, 672, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 578] ++ [m])

private def H3 : Prop := ∀ m ∈ [1296, 784, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 578] ++ [m])

private def H4 : Prop := ∀ m ∈ [1312, 800, 648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 328, 578] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([648, 672, 784, 800, 1104, 1160, 1184, 1216, 1282, 1284, 1296, 1312] : List Nat).all (fun m => (([1284, 1104, 1282] : List Nat).contains m || (([1184, 672, 1160] : List Nat).contains m || (([1296, 784, 1216] : List Nat).contains m || ([1312, 800, 648] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupa9b9328dac1cN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([578] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 328, 578] [648, 672, 784, 800, 1104, 1160, 1184, 1216, 1282, 1284, 1296, 1312] [161, 0, 0, 342, 0, 0, 8, 8, 8, 8, 112, 0, 169, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupa9b9328dac1cN1

namespace E19StarGroupa9b9328dac1cN2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(79853005673859,[(48,0x88144220f80010843c2004210f02090843c0404210e88050843a012c210e4413084390434210e2419084388144210f8001030bc401c0c2f0801030bc04040c2e900b030ba20140c2e804b030b9404c0c2e410d030b881440c2e1107030b8421c0c2f80010141c401c050708010141c04040506900b0141a20140506804b01419404c0506441301419043405062419014188144050611070141e0004032b100700cac2004032b020900caa402c032a880500caa012c032a501300ca9104c032a241900ca88144032a061700ca),(48,0xe0004a02708012809c0824a02701012809a2014a026804b2809e0004882710072209c2004882702092209c04048826900b2209a20148826804b2209e0004821b10072086c2004821b02092086a402c821a88052086a012c821b8001120cc401c48330801120cc082448330101120ca402c48328805120ca012c48325013120c90434483380011028c401c40a308011028c082440a301011028a402c40a2880510289404c40a2441310289043440a380010883c2004220f02090883a2014220e804b08839104c220e24190883),(10,0xc2005201702094805c0405201710074402c0825100b01014402c401d009708014025c0825009701014025)]),(30930534843524,[(48,0xc1034441e88011107a1044441e804311079101c441e41171107d0034409f040d1027a1044409e42131027d00343003200d0c00c1034300284110c00a010c300260170c009101c300242130c009045c300224110c008883c3002204f0c00d00342823200d0a08c201c282288010a08a010c282260170a089084c282241170a088883c2822204f0a08d00340c27200d03099805c0c2618010309d00340923200d0248c4034092308070248a20040922804302489805c0922421302489045c0922220f02488813c092218010248),(32,0xd00351003200d4400c10351003400d4208c80350823100d4208c201d0823400d4021c80350087040d4021c4034c02f0807300bc1034c02e8801300ba1044c02e8043300bc8034880f200d2109c4034842708072109c1034842688012109a1044842680432109c8034822f040d208ba1044822f400d12089084c4823400d1107c4034441f08071107)]),(31003324433158,[(48,0xa0424811680452045c044c4406810911019022c440702130a06c044c281a82090a06a0424281a408b0a06d0004142f200b050bc044c142e8409050ba0424142e8045050b98004142e410b050b9022c142e140d050bd0004111702130445c044c111684090445a0824111681090445a01141116600104459085c1116220304458503411168109030b9022c0c2e088b030bd0004052f200b014ba1024052e8109014b98004052e140d014bd00040316840900c5a08240316600100c59085c0316220300c58503403160a1700c5),(20,0xc084d081301134204d00050413200b4104c044d041340014084c802d021302134084c084cc00301133000a0824c00281093000c044c842e8109210ba0824821702132045c044c811688092045a1024811682092045)]),(102463605807372,[(18,0xc4025041b04194106a0834883310092048c10648122820d120290244480a820d102390244408f01090c00a0834300240910c00d0034211704190845a10342116820d084598014211642110845)]),(63030173379086,[(32,0xc201d040720192807a100ca01e820328079403c441320190887a100c221e8203088798004221e4209088788824221f2019084288824210b100b05049403c141224190504881641412110f05048421414132019044bc402c112e500f044b9043c112e2419044b88164112e110f044bc081c092b0107024aa080c092a500f024a8443c092a0a09024a)]),(31336891562127,[(3,0x281032807a040c482a81030845)]),(56947688758416,[(20,0xd0025202704194809c2015020704194081a404cc01304192804a404c841308052044a404c81129013110aa040c408e81030c02c1064142a9013050ac1064112290130448a404c092a8103024ac10640306180500c1)]),(31702725434262,[(10,0xc805d201f10174080a0404880720172046d00542223040d0888902342222440305069100c110b040d0142)]),(5642930111640,[(7,0x380173008e005c442b80170c01e005c283380170509e005c09321803014a)]),(112370476712089,[(3,0x3020f0c0ae002c112f200500c3)]),(83023074955677,[(1,0x380052105)]),(85565144607135,[(1,0x380172041)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 1284] tree1284 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(88668426044803,[(48,0x904344132900b1028a022c40a2441310289043440a2a00b0883a022c220e804b08839804c220e4413088389064220e2219088388264220e20510883a802c0c2e900b030ba022c0c2e804b030b9804c0c2e410d030b882640c2e2051030b8441c0c2f80010141c4004050708010141a802c0506900b0141a012c0506601301419104c0506410d0141890640506205101418441c0507800100cac4004032b080100cac0824032aa00b00caa402c032a804b00ca9804c032a441300ca89064032a221900ca88144032a061700ca),(24,0xa402cc026808b3009a012cc026a00b2209a402c8826808b2209a012c8826a00b2086a402c821a808b2086a012c821a900b120ca022c4832804b120c904344832900b110ca022c4432804b110c9104c4432410d110ce00044132900b104ca012c41324413104c)]),(66671113575300,[(33,0x2a0070c00a022c300280590c009803c300244070c009045c300224110c00a801c2822808b0a08a01642822600f0a089045c2823400d0843c8034210e805908439803c210e4117084389044210e180103088421c0c23400d0248c8034092308070248a801c0922805902489803c092241170248860040923400d0145c80340517040d014586004051614110145)]),(45995495302661,[(30,0xa041c8832a0112040a4034810284152040a041c810280512040a1054442e8107110b90204442e84151021a041c408640811021a1054301a81070c0690204301a22170c068810c301a81070a0690204281a22170a068810c281a8415088390204220e8107030b902040c2f400b00c0c800c0302841500c0860340302140d00c0)]),(64614984090504,[(20,0xa8034a00281152800a0134a002a00d210ba0454842e804d210be0034812a8115120794004481e4217120790254481e5001110a94004408a421710229085c280242170883a045405265001014994004030e421700c3)]),(81729387309962,[(34,0xa102ca00a900b2103a102c840e840b2088d001c410a840b1042a0444410a42071042e002c2102840b0840a0444210242070840888342103800b0440d001c110320130440a402c1102840b0440a044411028045044094014110242070440904441102220d04408440c110250050306822040c1b800b024aa402c092a8111024a94014092a4207024a88834092a1103024a)]),(23264543086860,[(4,0xa1064c00a42110c00a8034211644190845)]),(71826274789902,[(12,0xa02148412208f0c058823c282a20590842c402c112e6001044b89064112e2059044b85054112f100b024a88164092a84030142)]),(66675962643347,[(1,0x28111300b)]),(39826562105876,[(2,0xa023ca02aa0030440)]),(41855670202521,[(3,0x25003104a91054112f040500c3)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(22,0x180180180000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 1104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 1104] tree1104 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4784753730817,[(48,0x9085c302a40990c0a89024302a20850c0aa2034221682170885a02142216441908859085c22164099088589024221620850885c8024210a880d0842a085c210a441908429085c210a24090842a4064142a8085050a91064142a4099050a89024142a2085050a8442c142a1085050ac8024110a90190442a085c110a441904429085c110a240904428442c110b2009024ca203409328217024c9085c09321815024c8442c09320a15024cc8024052f0407014ba4064052e880d014b91064052e2409014b86054052e110b014b),(22,0xa203488328217220ca021488329019210ba2034842e8085210ba203481328217204ca40644812880d1204a085c4812808512049085c481240991204a4064410a880d1042a085c410a441910429085c410a82170c0aa0214302a44190c0a)]),(62281757885827,[(43,0x290073009a2014c026808b3009a2014a026808b2809a401c882690072086a2014821a808b2086e000441325013104c90434413260130c0390434300e601305029404c140a410d0502a401c0c2e8805030ba022c0c2e6013030b9404c0c2e410d030b882640c2e1807030be0004050710010141c20040506601301419404c0506410d0141e0004032b100100cac2004032b020900caa401c032a880500ca9804c032a501300ca9104c032a180700ca82814032a061700ca)]),(2957724855686,[(28,0xa102ca02282092808a102c842e840b2080a082482028809110ba102c442e8089110b94044442e4401110b90404442e840b0c088885c302288090a06a0824281a80890a069085c281a41010a068885c281a840b08888885c22234001084590404211622170845a102c142e140d050b844440c2e108b030b)]),(99764728071048,[(14,0xe0034812a9001204aa103c812a9001110a9025c442a840f104990254280220930a00902540c1f200500c3a103c030e421700c388854030e140100c3)]),(11017045748618,[(21,0x281112802a0444840e81112040a0444482a5005120a90444482a81111106d001c410a81111042e002c2102840b0840a0444210281110306e002c092b4007024ac204c092a900b024aa0444092a5005024a90444092a220d024a)]),(111259698829580,[(3,0x2840d3002a0834c00a60050845)]),(27287423556110,[(16,0xa0434c002810d0a0a98004282a60010885a0434141310070442a100c110a810d044298004110a500f044290434110a2209044285054110a08850307c401c092a6001024a)]),(70930214269201,[(4,0xd0054112f401500c3c104c030e821700c3)]),(40390729237395,[(6,0xa0464881281190c04a103c051281190144850540512241700c8)]),(93311481158550,[(1,0x340150142)]),(107972396667033,[(1,0x3800b044b)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 1282] tree1282 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa9b9328dac1cN1.H1 := by
  intro m hm
  change m ∈ ([1284, 1104, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1284
  · exact verified1104
  · exact verified1282

end E19StarGroupa9b9328dac1cN2

namespace E19StarGroupa9b9328dac1cN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55806746312066,[(48,0xa0244409a5009102690804409a4109102690224409a8113050aa0244142a8053050a98024142a5009050a90424142a4089050a8901c142a208d050a88134142b80130447d0044111f10190447a044c111e8053044798024111e5009044790804111e410904478901c111e2201044788134111e81130308a014c0c2260090308940240c2241090308902240c22208d0308881340c22088f0308e004c050340110140c4064050308190140c101c050281130140a014c050260090140940240502410901408901c0502204d0140),(35,0x281133004a0244c01280533004a044ca01280912804a014ca01281132100a0244840280532100a0244821280532084e004c811281132044a014c811281131203a0244480e8053120394024480e4201120390424480e40891203a044c440280911100a014c44025009110090424440240891100e004c411b40111046a044c411a8053104694024411a4201104690424411a81131026)]),(35872557339139,[(48,0xa201448328805104c9104c4132880510289104c40a2a00b0883a2014220e808b0883a012c220e601308839104c220e4209088389064220e2099088388144220ea00b030ba20140c2e808b030b8441c0c2f8001024bc401c092f0801024ba802c092e8805024ba012c092e6013024b9404c092e4209024b88144092e1107024ba802c0506880501419104c050611070141e0004032b100700cac2004032b041700caa802c032a880500caa012c032a601300ca9404c032a441300ca90824032a241900ca88144032a061700ca),(9,0x288053009a802ca02688052809a802c882688052209a022c8826804b2209a802c841288052104)]),(82172675982216,[(11,0x281072207a8034822e880d208ba8034812a880d204aa2034442a440f110a90254220e22150883c8014030e221500c3)]),(4508277625738,[(17,0x2820b2802a0814880e82052040a0814482a820b1042a0814409282050881a08141102440704408440c11034007024aa0814092a8111024a88834092b400700c0c08340302820500c0)]),(107010244225550,[(18,0xa080cc00282032086c8064210a88030842a080c210a6001084290824210a410d084288824210a205908428443c141210850504c8064112e10850304c8064092a410d024a82824092b20190142)]),(39826587041812,[(11,0x2a0030c0aa083c302a80850c0aa013c302a60170c0a9040c302a24110c0aa800c110a1815030986054090a181500c4)]),(103032450210710,[(6,0xd0054212281010848a01342122440308488904c212244030503)]),(84806962005144,[(3,0x240810c018821430060a1300c2)]),(15612475756697,[(6,0x91054302222090c08881243023800b084ba8024212ea0090507)]),(61615961890970,[(1,0x21817014a)]),(88108471958700,[(2,0xa0404302e420d0c0b)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 1184] tree1184 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55669307096450,[(48,0xa104c211e81130847a014c211e420108478901c211e2201084788134211ea00d050aa404c142a8413050aa044c142a8091050aa014c142a4089050a8901c142a208d050a88134142a108f050ae004c111f40110447a8034111e90130447a104c111e81130447a014c111e420104478901c111e2201044788134111ea00d0308a404c0c2281130308a014c0c2240890308882340c22204d03088423c0c22088f0308e004c050340110140c101c0502a00d0140a404c050284130140a044c0502805301408901c0502204d0140),(40,0xa8034840290132100a104c840281132100a0244840280532100e004c8112a00d2044a404c811284132044a044c811280532044a404c480e81131203a0244480e8053120390804480e40891203a404c440284131100a044c440280911100a014c440240891100e004c411b40111046a404c411a84131046a044c411a8053104690804411a90131026a104c409a81131026a0244409a4201102690224409b80130847d0044211ea00d0847)]),(35876818747907,[(48,0x9043440a2a00b0883a2054220e82090883a022c220e804b08839804c220e4215088389064220e2099088388144220e8815030ba022c0c2a6013030a904340c2a1107030ae0004092f4015024bc4004092f0801024ba802c092e900b024ba2054092e8209024ba012c092e6013024b90854092e410d024b88144092e1107024bc4004050708010141a205405066013014190434050611070141e0004032b100100cac2004032b041700caa802c032a900b00caa0824032a804b00ca9804c032a241900ca88144032a061700ca),(19,0x2900b3009a2054c02682093009a022cc026804b3009a802c821a900b2086a2054821a82092086a022c821a804b2086a205448328209120c9043448328815104ca08244132410d104ca205440a282091028)]),(62483883304453,[(15,0x288112040a2044442e8411088390204220e22170883c800c212a8811084a8441c142f2003014ad00140303200300c0a20440302841100c08885c03020a1700c0)]),(11803931968392,[(6,0xa2034842e840f208b9045c442b20050249888540926421700c3)]),(99064146908042,[(8,0xa082c8102820b0840904442102820b044090444110211030440a0444092b020d00c0)]),(27845411215886,[(8,0xa100cc00260010842980041412410d0504c801c112f100b044b98004112e0a09024a)]),(5103261156243,[(13,0x28119300ba103c302a81190c0aa0164302a60170c0a9080c302a408d0c0a8903c302a20970c0a8811c302a18150307860540512181500c8)]),(57418781474836,[(4,0xa800c302a820f0c0aa023c302a41030c0a)]),(66920381952918,[(1,0x2180d0241)]),(85982327668889,[(1,0x222090c08)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 672] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 672] tree672 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3886419644931,[(48,0x88144282e84170504a022c1412804b05049804c1412501305049104c1412410d0504882641412205105048505c14128805030ba022c0c2e804b030b9804c0c2e5013030b904340c2e2099030b881440c2f1007024bc2004092e8805024ba0824092e804b024b9804c092e5013024b90824092e410d024b88824092e2051024b82824092f100700cac2004032b041700cac0804032a880500caa105c032a820900caa012c032a601300ca9404c032a441300ca90824032a220900ca88144032a141700ca82824032a061700ca),(48,0xa0824a026808b2809a012ca02688052209a08248826808b2209a012c882688052104a105c8412808b2104a012c841288052086a105c821a82092086a022c821a804b2086a2014441284171104a022c4412804b11049404c4412441311049043444128805104ca105c41328209104ca012c41325013104c9104c41324209104c90434413288051028a105c40a282091028a022c40a2501310289104c40a2420910289043440a288050a0ba0824282e808b0a0ba012c282e60130a0b90824282e410d0a0b88824282e20990a0b),(7,0x288053009a105cc02682093009a022cc026804b3009a2014a02684172809)]),(74911528424324,[(27,0x2a007280ba803c880ea0072109a801c822e88011208a01644822501712089084c482241171208a801c300280590c009803c300244070c009084c300241170c00890443002220f0c00a801c280aa0070308860040c23200d0248a801c092218010248c8034030ea00f00c389044030e180100c3)]),(64119585676686,[(20,0xa080c483320070442c401c110aa0190442a080c110a6001044290434110a2419044288164110a14150442822140c1f20070144c401c051308070144a80640512600101449043405122419014488164051214150144)]),(26956191609105,[(15,0x380152043a203c810e84132043a085c810e408711029021c40b38015044bd0054112e8413044b88814112e40870302e0054092740150249e00540317401500c5)]),(4642215182356,[(7,0x2808f1208a083c302a808f0c0aa800c141624110505a013c110650150441)]),(13973098339222,[(19,0x2a0132046902344826408d0a08d0054212320170848a804c2122880f0848a103c2122804d08489100c2122411508488904c212244030442d0054050b040d0142a203c050a840f0142a0134050a44030142)]),(5651520035992,[(12,0xa0124810340171042a1044300640810c0188214300620470c01a08542122600108488811c2122408105088424414261091030a)]),(85981219934361,[(3,0x3800b104ae002c212e2209084b)]),(92359249191066,[(2,0x9405c052a1817014a)]),(39038314693021,[(2,0x9082c2106420b0448)]),(10807790475561,[(1,0x38001014c)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 1160] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 1160] tree1160 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa9b9328dac1cN1.H2 := by
  intro m hm
  change m ∈ ([1184, 672, 1160] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1184
  · exact verified672
  · exact verified1160

end E19StarGroupa9b9328dac1cN3

namespace E19StarGroupa9b9328dac1cN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(98214545467918,[(48,0xc402c112e900f044ba100c112e810f044ba013c112e6001044b9403c112e4209044b9043c112e2419044b8814c112e1415044b8443c112e88030307a02140c1e600103078814c0c1e108503078225c0c1f2019024ac402c092b0807024aa403c092a8803024aa043c092a804f024a98004092a500f024a90824092a410f024a8814c092a110f024a82824092b20190142c402c050b08070142a403c050a88030142a100c050a810f0142a013c050a600101429403c050a410f014289064050a2053014285054050a110f0142),(48,0xa200c40a684031029a043c40a6808510299403c40a6420910299043c40a688030a0aa043c282a80850a0aa013c282a60010a0a90824282a410f0a0a8823c282a20530a0aa200c221e84030887a0214221e6001088790824221e241908878814c221f20190842a200c210a84030842a043c210a804f084298004210a420908429043c210a241908428814c210a900f0504a100c1412810f0504a02141412804f0504980041412500f05049043c1412241905048823c141220530504850541412110f05048421414132019044b),(30,0xa403cc00288033000a100cc002810f3000a0214c002804f3000a200ca01e84032807a0214a01e900f2104a200c841284032104a043c841280852104a013c841288032087a100c821e80852087a403c48328803120ca043c48328085120ca013c4832500f120c908244832410f120ca200c411e8403104790824411e900f1029)]),(70925919301905,[(32,0xa015c8216880f2043a104c810e81172043a015c810f40151043a045c410e805710439405c410e410b10439021c40b2805708859021c221620870885d0054112e81170302a015c0c0a501703029042c0c0a408703028821c0c0a110b0302d00540927401500c3c805c030f041300c3a203c030e841300c3a015c030e501700c388164030e060500c3)]),(66675929088915,[(32,0xa0464a02a8049280aa4054881288192204a0464881280592204e0024411a9009104691024411a44091023a1064302a81190c0aa0124302a60170c0a91024302a42030c0a8905c302a208d0c0a8811c302b8009014691024051a18150144e00240323100900c8c202c0322900900c89805c0322440900c89080c0322241700c8860540322141500c8)]),(101422868611092,[(7,0x2808f0c0a9040c302b80030842e0064110618150301c080c03120a0b00c4)]),(84807767307416,[(6,0x90204480e40810c01902042833401708489020414221803024c)]),(19846610878617,[(3,0x24415084b91054141e4415044b)]),(13194410416282,[(3,0x28091220ca404482069011030c)]),(74226981933469,[(2,0xe0054810b80050246)]),(3957866407326,[(2,0x9104c222b40070141)]),(74305526500768,[(1,0x304150144)]),(65292261819555,[(1,0x290152048)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 1296] tree1296 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(53464726607235,[(48,0x9104c4132900b1028a201440a2808b10289401c40a244131028a802c220e88050883a022c220e804b08839104c220e2417088388264220e20510883a802c0c2e900b030ba20140c2e808b030ba012c0c2e5007030b882640c2e2051030b8441c0c2f80010141c401c050708010141a802c0506900b0141a20140506804b01419401c0506441301418905c0506205101418441c0507800100cac401c032b080100cac0824032aa00b00caa402c032a880500caa012c032a500700ca9104c032a241700ca88144032a061700ca),(19,0x2a00b2803a2014a00e808b2803a012ca00ea00b2209a402c882688052209a022c8826804b2209a402c482e8805120ba022c482e804b120b9401c482f8001104ca402c41328805104ca012c41325007104c)]),(20066423446404,[(23,0x2a007208ba2004822e8059208ba801c282288010a08a0164282241170a08d0034210f200d0843a803c210e88010843a0164210e411708439045c0c2210870308d00340923200d0248c4034092308070248a801c092288010248a0164092241170248)]),(21256492066309,[(32,0xa08448832a0112040a4034810288112040a1054810282112040a0144810284151021a0844408640811021a0844281a40810a068810c281a84150883a0844220e40810883a8044142e900d050ba1054142e8051050b91064142e4081050b8810c142e140d050b8441c142e4081030bd002c0303200300c0a10540302821100c08503403020a1700c0)]),(72678013227914,[(42,0xa082ca00a81112802a0444880f800b2040a044481028205120aa0444482a4081120ad001c410a820b1042a0444410a81110a0a88214282b800b0840a08142102811108409101c210224150840a0444141e5005050789054141e2085050784204141f800b0440d001c110320130440a0814110281110440a01141102500504409101c11022415044085054110211030440a04440c1a08810306e002c092a8205024aa0444092a5005024a8440c092a0a0f024a)]),(45437995731470,[(21,0x284032086a080c821a808520869043448328403104790434411e410d1029a0214282a840308428814c210a80850504904341413100b044ba100c112e410d044b8814c112e2053024ac8064050a8403014290434050a14150142)]),(79722012324113,[(2,0xa104ca02f041300c3)]),(20585147287572,[(8,0xa800c302a820f0c0aa023c302a804f0c0a9040c302a20510c0aa800c110a181500c4)]),(18383965965077,[(8,0xa403c821a84010c06a0404301a44130c0690244301a24030c06a04040532180d014c)]),(101968365230998,[(4,0xa403c110a900f0241d0054050b040d0142)]),(48523883582616,[(3,0x220850c018600c0c2a1803024c)]),(1209087337886,[(1,0x281171024)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 784] tree784 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108447039241602,[(48,0x94024440240891100e004c411b4011104694024411a42011046a0244409a5009102690804409a40891026a804c282e80910a0b90804282e40890a0b88804282e208d0a0b88134282ea013050aa0244142a5009050a90224142a2407050a88234142a204d050a8505c142b80130447d0044111ea013044794024111e420104478901c111e2201044788134111e14170447a804c0c2250090308902240c22208d0308881340c22088f0308e004c050340110140c101c0502a01301409402405022407014088134050214170140),(11,0x2a0132804a0244a012a0132100a0244840380132044a804c81128091120394024480e4201120390224480e80911100)]),(88649098696067,[(48,0xa012c4832410d120ca105c4132804b104c9104c4132410d104ca105c40a2441310289043440a2804b0a0b9804c282e410d0a0ba802c220e84170883a022c220e804b08839804c220e4413088389064220e2099088388144220e808b030ba012c0c2e6013030b904340c2e1107030bc401c050708010141a105c0506804b01419804c05064413014190434050611070141e0004032b100700cac2004032b020900caa802c032a841700caa012c032a601300ca9404c032a441300ca89064032a205100ca8505c032a061700ca),(12,0xa105cc026808b3009a012cc02684172809a012ca026a00b2209a022c8826804b2209a802c821a84172086a022c821a804b2086)]),(101859780631428,[(27,0x282133007a084c880e8213208ba084c4822805911079101c441e41171107d0034210f200d0843a803c210e82130843a0164210e600f08439045c210e241108438883c210e10870309d00340923200d0248c4034092308070248a801c092282130248a01640922600f02489045c0922220f0248)]),(64614983926664,[(27,0x281152800a0454881e8115210ba0134842e8115204ba0134812a81151207a0454408a81150a009085c220e4095088388854220f800d0849a04542126440f08499085c212620450849a04540c1f800d0249a04540926500102499085c0926204502498441c0927200500c39085c030e221500c3)]),(77193804254217,[(2,0xc80040533040f00cb)]),(39947945454474,[(27,0x281113004a102c840e840b2040a08148102840b1106a0444441a81111042a0814409282050881a102c2102840b0506a0444141a8045050698024141a1103050684204141b20130440a102c110282050440a04441102804504409802411021103044082834092b400700c0a081403020a0d00c0)]),(107010646878734,[(5,0x282031047a080c282a410d0504c402c112e410d044b)]),(57418773315604,[(1,0x2820f280a)]),(68532915286169,[(2,0x91054112e8107014a)]),(48379857559706,[(1,0x244190509)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(22,0x180180180000000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 1216] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 1216] tree1216 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa9b9328dac1cN1.H3 := by
  intro m hm
  change m ∈ ([1296, 784, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified784
  · exact verified1216

end E19StarGroupa9b9328dac1cN4

namespace E19StarGroupa9b9328dac1cN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65560578724355,[(48,0xc401c1106900b0441a08241106804b04419804c1106501304419104c11064209044188144110611070441a402c0c2e8805030ba022c0c2e804b030b9804c0c2e5013030b9020c0c2e2083030b881440c2e1107030b8220c0c2f8001024bc401c092f0801024ba402c092e8805024ba0824092e804b024b9804c092e5013024b90824092e2051024b8441c092f800100cac401c032b080100cac105c032b020100caa402c032a880500caa0824032a804b00ca9804c032a501300ca9104c032a420900ca88144032a061700ca),(48,0xa0824c026808b3009a012cc02688052809a0824a026808b2809a012ca026900b2209a2014882682092209a022c8826804b2209a402c841288052104a022c8412804b2104e00048106900b2041a2014810682092041a012c810780011041a402c410688051041a08244106804b10419404c410644131041908244106900b1028a201440a282091028a022c40a2501310289104c40a2420910289020c40a288050883a0824220e808b0883a012c220e601308839104c220e420908839020c220e2083088388144220f80010441),(2,0xa402cc02688053009)]),(64205920676746,[(48,0xa2014822282052088a0204822280452088a04448102900b1106a2014441a81111106a0204441a8045110694014441a4111110690204441b40071042a0444410a41111042888342207800b0840d001c210320130840a2014210282050840a04442102804508409081c210241110840888342102900b0502a0444140a80810502a012c140a4111050290204140a1103050284204140a81110302904440c0a10810302d001c092b2013024aa0444092a4111024a88834092a0a05024ad001c0303201300c08883403020a0500c0),(3,0x281112802a0444840e900b2088)]),(49686703741580,[(12,0x91044442e820d0c00a011c300260050c0091044300242110c0090244300222170c008821430026005084691044211a18010306)]),(36641893784078,[(35,0x2810f3000a043c40b2410f102ca200c282a82030a0aa043c282a80850a0aa013c282a60010a0a90824282a410f0a0a8823c282a20590a0a980041412500f05048823c1412205905048505414132007044ba043c112e410f044b85054112f20070142c401c050b08070142a403c050a88030142a043c050a804f014298004050a500f01429043c050a2059014285054050a110b0142)]),(22695464731539,[(3,0x281192201e0024051a44030144)]),(13438316298260,[(5,0x280850c0a9040c302a20470c0a86054090a181500c4)]),(22906632412054,[(7,0x2408d0a0188824280644030506d0054110a22090442d0054050b040d0142)]),(84807765214360,[(1,0x2141900c2)]),(6817360445593,[(1,0x22049084c)]),(107564679502121,[(1,0x21817014c)]),(87998923422125,[(1,0x281010c08)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 1312] tree1312 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2893919698306,[(48,0x88134282ea0130888a2054222240890888888342222208d0888881342222a013050aa404c142a8091050a94024142a4105050a90224142a208d050a88134142a1417050a84444142b80130447d0044111ea0130447a404c111e5009044790414111e220d044788134111e1417044784444111ea0130308a404c0c2288150308940240c2241050308902240c22208d0308881340c22088f0308e004c050340110140c101c0502a0130140a404c05028815014094024050241050140881340502181101408505c050211110140),(42,0xa804ca01288152804a0244a012a0132082a404c820a88152082a0244820b80132044a804c811290132044a2054811290131106a2054441a8091110694024441a4105110690224441b80131046d0044411a90131046a2054411a5009104690414411a90131026a2054409a8091102694024409a4105102690224409aa0130c0890414302240890c08888343022208d0c08881343022a0130a0ba2054282e80910a0b90414282e40890a0b88834282e208d0a0b)]),(74356654970243,[(35,0x2804b2809a802c842a900b210aa2014842a808b210aa012c842a804b2086a012c8106804b10419085441064215102ca012c282a808b0883a012c220e42150883c401c1106804b0441908541106808b030aa012c0c2a1107030ac401c051308010144a012c0513800100cac401c032b080100cac0804032aa00b00caa402c032a880500caa012c032a501300ca88164032a061700ca)]),(107392857277320,[(23,0x2840f2800a103c8416840f204aa103c442a804d110aa103c408a420b0a00e0034092740110249c80140926a00d0249a20340926804d0249940040926420b024988854092620450249d0044030f200500c3a103c030e420b00c388854030e140100c3)]),(46290676296586,[(27,0x281112802a0814822282052040a0444810281111106a0444410a82050881e002c210340070840c804c210282050840a0444210280450840904442102220d0840c804c110282050440a0444110281110306842040c1b0813024aa402c092a8205024aa0444092a4111024a8440c092a820500c0)]),(27845809150478,[(13,0x282032805a100c821a84031047a080c411e8203102ca080c282a84030885a100c14128403044bc401c090a0a090242c8064050a84030142)]),(29380564107284,[(6,0xa083c302a808f0c0aa013c302a18150309c100c0312181500c4)]),(80906014171415,[(6,0xa043c840a810f1028a1014212642050849881442126810f0143)]),(83708253586584,[(7,0x284090c0190854300688130848a01241426109105098600c09320a1300c2)]),(94777312956569,[(1,0x2a009084b)]),(2303470551337,[(3,0x2810b0c0ba042c280a810b0507)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 800] tree800 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree648 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44672911770115,[(48,0x9104c41324209104ca205440a282091028a022c40a2441310289082440a2a00b030ba20540c2e808b030ba012c0c2e6013030b882640c2e2051030be0004092f1001024bc2004092ea00b024ba2054092e8209024ba012c092e6013024b90824092e2051024be0004050710010141c2004050704170141a802c050688150141a012c0506601301419104c050624190141881440507800100cac4004032b080100cac105c032aa00b00caa0824032a804b00ca9804c032a441300ca90824032a241900ca88144032a061700ca),(22,0xa2054c02682093009a022cc026804b3009a802c882688152209a08248826808b2209a012c8826a00b2104a20548412808b2104a012c84128815120ca08244832808b120ca012c48324209120ce000441328815104ca08244132804b104c)]),(18507713160709,[(42,0xa40348832900d210ba1054842ea0112040a4034810288112040a1054810282112040a01448102900d1201902044806900d110ba2044442e8415110ba0144442e4419110b90204442ea0110a0ca2044283282110a0ca0144283242170a0c90204283222170a0ca8044142e900d050ba1054142e8051050b91064142e4081050b8900c142e1419050ba40340c2e4081030bd002c0303200300c0a40340302881100c0a10540302221700c08506403020a1700c0)]),(49213090792455,[(20,0xa1044c01281133004a044c882e8113210be0024810281132040a044c282280930a0898024282380090840d005c210320190840a1044210281130840980242102441708409085c210340170244c8064091281130244)]),(105693059986441,[(18,0xa044448029005104ba0444412e81110c0a9104c302a420b0c0a9022c302a24010c0a8825c302a8111050c8825c14329005024a82864092b2001014ca401405328111014c860540532181500cb)]),(2513010502538,[(22,0xa0444441b40071042a102c410a840b0c07a012c301e220d0c0788214282b800b0440d001c1102900b0440a102c110281110440a012c110242070440890541102220d0440850541102811103068603c0c1a0881030688834092a180f024a)]),(74575088851213,[(12,0xa103440a681091029a0844300e60050c038814c300e20530a07c400c11226005044891014112220530448a1034052a140f014a)]),(68312953264654,[(2,0xc801c110a82030442)]),(18160098586897,[(7,0x2808711029021c40b2880f0843a085c210e2205084388164210e10870302)]),(4653766295572,[(6,0xa800c302a808f0c0aa023c141660170505a800c110b020300c4)]),(66749656472470,[(3,0x2804d08488904c212340150142)]),(58419488244888,[(1,0x210910509)]),(85844184158361,[(4,0xa402cc012900b1024a8024212e20490507)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified648 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 328, 578, 648] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 146, 328, 578, 648] tree648 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa9b9328dac1cN1.H4 := by
  intro m hm
  change m ∈ ([1312, 800, 648] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1312
  · exact verified800
  · exact verified648

end E19StarGroupa9b9328dac1cN5

private theorem E19StarGroupa9b9328dac1cN1.checked : E19StarGroupa9b9328dac1cN0.H1 := E19StarGroupa9b9328dac1cN1.main E19StarGroupa9b9328dac1cN2.checked E19StarGroupa9b9328dac1cN3.checked E19StarGroupa9b9328dac1cN4.checked E19StarGroupa9b9328dac1cN5.checked

namespace E19StarGroupa9b9328dac1cN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree704 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(97449472000515,[(48,0xa082410a2808b04289104c10a2420904289043410a2241904288885410a2208304288441c10a28815030ba022c0c2e804b030b904340c2e2083030b8441c0c2e0851030be0004092f2015024bc4004092e8815024ba0824092e804b024b90824092e410d024b88854092e1107024b82144092f80010141c8054050710010141c105c050688150141a012c050644130141904340506241901418441c050608510141e0004032b100100cac105c032a820900caa012c032a441300ca90824032a241900ca82144032a061700ca),(37,0x288152209a08248826808b2209a012c882688152104a022c8412804b2104a2054821a82092086a022c821a804b2086a205448328209120ca022c4832804b120c908244832410d120ca022c442a804b110a9104c442a410d110ae0004410688151041a08244106804b10419104c41064209104190434410688150883a0824220e808b0883a012c220e4413088390824220e2419088388854220e20830883)]),(58429071334276,[(26,0xa803c880e90192203a801c842690192109a801c822e9019208ba4064482290191107a2004441e90191045a803c210e88010843a0164210e421308439045c210e241108438883c210ea0070420a4064108210870420a801c0c26901903098421c0c2708070248a801c092290190248)]),(915527116293,[(48,0xa2044811684152045a08448116805120459022c48068415110b9022c442ea0110883a1054220e408b0883d0014210320030840a1054210282110840910642102a011050ba4034142e8415050ba0144142e4419050b9022c142e2403050b8441c142e1081050bd0014110320030440c40141102a0110440a4034110284150440a0844110280510440910641102240304408885c110211070440a10541092408b04249022c0c2e0881030bd00140303200300c0a80440302900d00c0a20440302841500c08885c03020a1700c0),(2,0xa80448116900d2045)]),(76633593628038,[(14,0xa102c820288090a06a0824281a80890a06a0114281a41010a069022c281a22030a06904041116140d044585034108b40010247c084c0316140d00c5)]),(53898285620106,[(3,0x3800b2040d001c410b800b0840)]),(50684392483211,[(5,0x28407104b9040c142a2097050a828540917080f00c2)]),(45495349385484,[(3,0x2a00d0a05908442816140b0506)]),(10253627857422,[(5,0x2208f0a0aa021414124209044bc201c050a14150142)]),(13755609624849,[(1,0x284132108)]),(94806198092565,[(2,0xa400405328401014c)]),(4248891825046,[(11,0x281012201a0404811a81011209a0404410a81010a01a0404212281010506a0404108e81010241d0054050a81010142)]),(52862027145495,[(4,0xa043c840a810f044ca043c0c2aa00f0143)]),(92368655421853,[(1,0x281191103)]),(91554654031264,[(1,0x380150449)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(58429004225412,[(48,0xa01641102440704409045c1102241104408883c1103100d0420c1034108302130420a801c108290190420a10441082440704209045c1082241104208883c108210870420c40340c2708070309a801c0c2690190309a20640c26805903099045c0c2610870309822040c2608410309c4034092308070248c084c0922a0070248a4064092288190248a01640922411702488883c092208410248c4034052708070149c10340526a0070149a4064052688190149a10440526805901499101c05264117014989044052608410149),(48,0xc4034880f08072208c084c880ea00f2203a4064880e88192203a0164880f100d208bc201c822f040d208bc084c822ea007208ba4064822e8819208ba1044822e8059208bc4034482308071208c084c482290191208a20644822805912089045c4823100d1107c201c441f040d1107a4064441e88191107a1044441e805911079101c441e41171107c1034210f02130843a803c210e88190843a1044210e8059084391044210e4117084389044210e220f0843c40341103040d0440c084c1102a0070440a4064110284110440),(17,0x3100d5003c201d401f040d5003c084d400f0807480cc103520330213480cc40351033040d440cc084d1033100d4208c201d082302134208c403500b30807402cc103500b30213402c)]),(70734515316229,[(48,0xa1054220e82110883a0144220e441908839014c220e221708838810c220f4005050bc800c142f1005050bc0414142e900d050ba1054142e8051050b91064142e4053050b8810c142e140d050b8441c142f40050444c800c111301050444a08441112405304448810c1112140d04448441c11134005030bc800c0c2f0105030b9014c0c2e2043030b8441c0c2f400500c0c800c0303100500c0a40340302881100c0a10540302821100c0a01440302441900c09014c0302221700c08810c0302140d00c08285c0302061700c0),(48,0xc800d201b01054806d0015102320034408c041510234005420ac800d082b0105420ad0015042320034108c4015042301054108d001500a320034028c041500a32003220cc041488328211220cc800c80a710052029c041480a6900d2029a204480a684152029a084480a74005110bc0414442e4053110bd0014408710051021c04144086900d1021a2044408684151021a0844408644191021d0014281b20030a06c0414281a88110a06a0844281a80510a069014c281a22170a068810c281b40050883c800c220e88110883),(1,0x340054806)]),(63410243503368,[(41,0x301115006e0034842f2005210bc4044842f040f210bc0444842ea00d210ba2034842e840f210ba0134842f800d208ac8014822b800d110ae0034408b040f1022c0844408a4217102290454408b800d0a00c08442802a00d0a009085c280241150a00e0034110642170441e0034108720050421c0444108642170421850041087800d0249c80140927011102499085c092620450249e0034030f040f00c3c0844030ea00d00c39085c030e084300c3)]),(1978312929553,[(40,0xd0055401f0413410bd0055021f20174087c104d021f40154043c805d010f04134043a043c882e8087220ba403c8422810f2108a021c842282172085a021c821704132024a803c8092810f2024a021c8092810f1102a021c440a810f0a0ba021c282f04130885a803c221680870885908442216810f044bd0054109282170424a043c1092808704248442c1092810f0302a021c0c0b40150249a085c0926810f0249901240926110b0249)]),(5745756242709,[(28,0xc2015041b80092201c2014842780092025c2014809780091201c041c4806820d12019084c4806404b1201c201440af80090847c2014211f01070847a0834211e421308479012c211e20570847e00241432410d050c8900c1432108f050ce002405330107014c9012c05322057014cc20140322240300c8)]),(100834426526614,[(13,0x310174087c201d021f02094087c201c280780170888c201c222302090888d0054211a810f0846d0054050a810f01428500c050a11110142)]),(45443171627161,[(4,0x8903422332005084aa8024141f2005014a)]),(21990505014682,[(5,0x301094048d000c48328091120ca0244409680910509)]),(89070388908445,[(4,0xa0464480a81191022a046414160a0b0242)]),(82197890247071,[(5,0x3100f404ac2065012b0213404ac084c80870419050b)]),(20689738341668,[(1,0x38005030a)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(23227519376260,[(47,0x2a00f2203a4064880e88012203a0164880ea007208ba4064822e8801208ba0164822e90191208a20044822805912089045c4822a0070a08a2004282280590a089045c2823400d0843c8034210ea00f0843a2004210e805908439045c210e24110843a801c1086901904219101c108641170421890441086141104218421c1086a0070308a40640c2288010308a01640c22411703088421c0c2208430308d00340923200d0248c4034092308070248a801c092290190248a20040922805902489045c092208430248)]),(17957957182981,[(48,0xa4034408688111021a1054408682111021910644086408b1021a0844281a408b0a069014c281a20430a06a8044220e88110883a1054220e82110883a0144220e441908839022c220e405308838810c220ea011050ba4034142e8415050ba0144142e4419050b9022c142e4053050b8810c142e140d050b8441c142e408b030b9014c0c2e2043030b8441c0c2f400b00c0c800c0303100500c0a80440302900d00c0a20440302841500c0a08440302805100c0910640302405300c08810c0302140d00c08285c0302061700c0),(12,0xa08448832a0112045a4034811688112045a1054811682112045a01448116a0112029a403480a688112029a105480a682112029)]),(49595528301070,[(48,0xa080c821a80852086a080c482a8085120aa080c411e4401104790434411e808510299043440a680850885890542216208f0885a080c210a440108428814c210a80850504904341412241505048823c141210850504c8064110b10070442a080c110a4401044290434110a241504428814c110a110b0442a080c10a6808504298823c10a6110b0429a02140c1e208f030a822140c1e8203024a8814c092a110b024a82824092b20190142c401c050b080f014291004050a410d014289054050a205301428442c050a08530142),(1,0x280852200)]),(28607648477457,[(13,0x28087202890244482640511209a021c282e40510843d0054112e8049044b90144112e40910426901440927041300c38904c030e084d00c3)]),(23337942287125,[(12,0xa1004821b80090847a1004211e84010422e002405329001014ca100405328041014c9012c0533800900c8c20140323020900c8)]),(32699065877398,[(11,0x380172046e005c410b40151042a403c410a840f1042a0134410a20850a01e005c090740150142c1034050a14030142)]),(109956813635997,[(7,0x281192042a0464480e81190841a046414168119042ba04640c1a81190246)]),(111334948383135,[(3,0x281152201a0454808681151025)]),(89864045530528,[(5,0x240431043e00541126a00504498503c1126a0050143)]),(107008224827681,[(4,0xa042c412290150448a042c1122810b0148)]),(100476633842851,[(1,0x281130a05)]),(73241029382951,[(1,0x284170447)]),(18465182211252,[(1,0x2880d1048)]),(46239619850943,[(1,0x288190146)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(8948616680834,[(48,0x9041410a2408904288880410a2208d04288505c10a2a0130303a404c0c0e88150303a044c0c0e80910303a014c0c0e41050303902240c0e40490303882340c0e204d0303844440c0e088f0303821440c0f80130140d0044050304070140a804c050290130140a2054050284130140a044c050280530140904140502404901408813405021417014084444050208510140e004c031f401100c7c101c031ea01300c7a404c031e881500c7a104c031e805300c790124031e220100c788134031e141700c782144031e060700c7),(48,0xa044c411a8053104690414411a40491046a404c409a88151026a104c409a81131026a0244409a4105102690224409aa0130a0ba2054282e81130a0ba0244282e80530a0b90414282e40890a0b90124282e22010a0b88234282e204d0a0ba804c222288150888a104c22228053088890224222240490888888042222208d088888134222380130447d0044111ea0130447a404c111e84130447a044c111e8053044790414111e4049044788804111e204d04478505c111e11110447a804c10a290130428a104c10a281130428),(33,0x2a0132082a404c820a88152082a104c820a80912082a014c820b80132044a804c811290132044a2054811284132044a044c811280532044a804c809290132024a2054809284132024a044c809280912024a404c440288151100a104c440281131100a02444402805311009041444024089110090124440380131046d0044411a90131046a2054411a84131046)]),(23244833461124,[(30,0xa803c840e90192103a2004840e84192103a0164840f400d0843c8034210ea00f0843a2004210e84190843a0164210e411708438883c210e420704208421c108210870309d00340923200d0248c4034092308070248a801c092290190248a20040922805902489081c0922411702488883c092208410248c8034050f100d0143)]),(61938422294021,[(18,0xa0844811682112029a0844408682110a06a0844220ea011050ba4034142e8415050ba0144142e408b050b9014c142e2043050b85034142e1107050bc800c0303100500c0a084403020a1700c0)]),(53193910852490,[(10,0xa082c410a20850506e002c092a820b024a9015c092a2049024a8440c092a0a0d024ac204c0303020d00c0)]),(54995927544081,[(14,0xa021c84228217208590844282e808708859084422168217084390844210e40510843c8054112e4211044ba085c109a808704268442c109a421100c3)]),(82539082957976,[(3,0x24215102888144210a10850509)]),(92368655323549,[(7,0x281192105e0014210681190841a0464141641130505a0464091b08150148)]),(67354483272095,[(1,0x28095050b)]),(94811849428384,[(1,0x310050443)]),(73998000171814,[(1,0x282190448)]),(6632516032809,[(1,0x24211104b)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(35979363353987,[(48,0xa401c442a808b110a9104c442a410d110a90144442b80011041a401c4106881510419104c41064209104190434410640511041a401c1412808b05049804c1412441305049043414124051050489064141220830504a401c0c2e8815030ba022c0c2e6013030b904340c2e4051030b8820c0c2f80010141c8054050710010141a401c0506881501419804c05064413014190434050640510141890640507800100cac4004032b020900caa401c032a601300ca9104c032a420900ca90144032a241900ca82824032a061700ca),(21,0x290073009a2054c026808b3009a401c882688152209a022c882690072104a20548412808b2104a401c821a88152086a022c821a90072028a205480a2808b2028a401c48328815120ca022c48324209120c9043448324051120c)]),(32040792267652,[(38,0xa0454c01e81152203a0454482288011107a0454441f400d1045a04544117400d0843c8034210e88010843a0454210e600f08439045c210e241108438883c210e90190420a04541082600f04209101c108241170420890441082220f04208822c108210870420a04540c2610870309821040c27400d0248c80340923100d0248c201c092290190248a20040922811502489803c0922411702488883c092208410248)]),(62488175650309,[(42,0xa1054c01682113005a08448832900d2040a2044810284152040a08448102821112019020448068415110b90204442e88110883a1054220e821108839802c220e4419088390204220e240308838885c220e8415050b90204142e1107050bd0014110320030440c40141102900d0440a10541102821104409802c1102441904408900c1102221704408441c11024081030b8441c0c2e0881030bd00140303200300c0a20440302841500c0a08440302221700c0)]),(2957724626310,[(22,0xa102c842e840b2080a0824820288090a06a0824281a80890a069085c281a41010a068885c281a808908889085c2222140d050ba102c108a82090422a0224108a4217042285034108a11110422a0824091e4217024784444091e0a170247)]),(12099666385802,[(7,0x3800b2040a082c410a20850881e002c2102820b08409101c2103800b024a)]),(89167282678155,[(5,0x28407084ba0414142a1097050ac203c030a084100c2)]),(72587525468433,[(17,0x2810f2108a043c81228413202ba043c80ae810f0a0b90244282e421108439015c210e810f044390844110e410b04439015c110e1417044390244109a40570249c104c0316141700c5)]),(40390729237395,[(10,0xa103c411a60170a079010c281e208d0a079010c2213080b0144a103c0512811901448503c051211090146)]),(111298872509205,[(2,0xa083480960845014c)]),(92211969530774,[(2,0xd0054050b040d0142)]),(89244238111009,[(1,0x3800b044c)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(32040792267652,[(48,0x9101c441e41171107d00341083200d0420c40341083040d0420c084c1082901904209803c1082440704209045c1082241104208883c1083400d0309c80340c27100d0309c201c0c2690190309a20040c26804303099803c0c2641170309821040c27400d0248c80340923100d0248c201c092302130248a4064092288010248a010c0922600f02489045c0922220f0248821040923400d0149c80340527100d0149c201c0527040d0149a4064052688010149a010c0526600f01499101c05264117014989044052608410149),(48,0xc084d2033400d4400c80351003100d4400c1035100302134400d00350087200d4021c4035008708074021c1035008702134021c4034c01f08073007c1034c01f02133007a4064c01e88013007a010cc01f200d2203c4034880f02132203a4064880e88012203a010c880f200d208bc4034822f0807208bc1034822f0213208ba4064822e8801208ba010c822f400d1208c4034482308071208c084c482290191208a20044822804312089045c4823400d1107c4034441f08071107c1034441e90191107a2004441e80431107),(4,0xd00352033200d480cc201d2033040d480c)]),(97122794382853,[(48,0xd0014142f2003050bc4014142f0105050ba4034142e8415050ba0144142e6003050b91064142e408b050b89064142e2043050b85034142e1107050bd0014111320030444c4014111301050444a4034111284150444a08441112805104449800c1112441904448906411122043044485034111211070444c04140c2e408b030b8810c0c2e1107030b822240c2f400500c0c800c0303100500c0a40340302881100c0a10540302821100c0a01440302600300c0910640302241900c08810c0302140d00c08285c0302061700c0),(48,0xc4015042301054108c041500a301053001a1054c00682113001c041488328211220cc800c811710052045c04148116900d2045a2044811684152045a0844811680512045c041448328211120c9022c483340051021c4014408701051021a4034408688111021a1054408682111021910644086408b1021d0014281b20030a06c0414281a88110a06a0844281a80510a069800c281a408b0a068810c281b40050883c800c220e88110883a1054220e82110883a0144220e6003088391064220e408b088389064220e20430883),(8,0xc0415201b01054408d0015082b2003420ac4015082b0105420ad0015042320034108)]),(29351907306246,[(37,0x302134205d00050213200b4084c084d0213200b210bc044c842e840b210ba0424842e8045210bc044c4406840b1101a0424440702130a06a0424281a42170a068880c281b021308889085c222222030888a0424142f01130422a102c108a810904229085c108a140d042284444108a8109030bc044c091e810902479085c091e111102478285c091f0113014ba102c052e8109014b85034052e1111014b)]),(26753926627471,[(40,0xe0004841e90172107a200c841f80012081a105c820682172081e0004811e81032047e00044406408f1101e0004409a810310269083c409a41031026e00042806410f0a01e0004223380010845c8004211701190845a200c211684170845a085c211681030845a015c2116420f08459040c21162203084588134211780010444a040c1112420f04449040c111222030444e0004108a821704229023c108a108b0422e00040512204d0144)]),(4160818133524,[(35,0x308014201c4055021308014084c100d02138003300ba0424c02f8003220bc2004882e8109220be000c808f20032023c4054808f08012023c100c808f01192023a100c808e81092023e00644806810912019011c480640471108c2004282640470a09c20042213040308849011c221380030505c100c1416410305059011c141640470441e000c0c2640470309e000c092640470249)]),(67488993954069,[(18,0xc20350403100d210cc2034843288052025a0804809642191206c20344097080d08489104c211a404b08468905c211a404b014ce00240323080d00c8908640322404b00c88885c0322084d00c8)]),(30465774328726,[(6,0xc201c811b02092046d00542123040d0848c0824212260150848)]),(65970968552858,[(2,0xa08440926204b0249)]),(83572562399645,[(2,0xc082c408a10830505)]),(65165837700512,[(5,0x304154106c1054810b02152021c1054110f02150443)]),(30120614374182,[(1,0x210930306)]),(74894591791911,[(1,0x3020100c1)]),(50682255851817,[(3,0x2900d2028c101c4093040700cb)]),(47019860918574,[(1,0x304092106)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(5652513201028,[(48,0xa2064210e805908439803c210e4117084389044210e90070420a021c1082600f04209101c108241170420890441082208704208421c108290070309a20640c2680870309a011c0c26600f03099045c0c26208703098811c0c2610870309821040c27400d0248c80340923100d0248c201c092290070248a20640922804702489803c0922411702488811c092208410248d00340517200d0145c4034051708070145c1034051690070145a20640516804701459803c0516440701459045c0516241101458811c051608410145),(28,0xa401cc01e88193007a021cc01e80473007a4064880e88192203a022c880e80592203a401c822e8819208ba021c822e8047208ba401c482288191208a021c4822804712089045c4823400d1043a4064410e88191043a0164410e41171043a4064408e88191023a022c408e41171023d0034210f200d0843)]),(105918885832197,[(44,0xa1054c006900d2045a2044811684152045a0144811684151021910644086408b1021a2044281a80510a069800c281a408b0a068810c281a88110883a1054220e805108839800c220e441908839022c220e20430883a4034142e8415050ba0144142e6003050b91064142e408b050b8810c142e140d050b8441c142e408b030b8441c0c2f400500c0c800c0303020500c0a40340302881100c0a10540302805100c09800c0302441900c08810c0302140d00c08285c0302061700c0)]),(71712408994696,[(14,0xa2034842e840f210ba0134842f800d204a9085c408a42170a009085c220f800d02499085c0926110702498282c0927800d00c3c4044030e421700c3)]),(72587591528721,[(40,0xa104c8216810f2043a403c80a284132028a043c80a280872028a043c282e80870a0b9042c282e40510a0ba021c221640510885d0054110f20170443a403c110e84130443a043c110e804904439042c110e405104438505c110e110b0443a104c109a810f04269021c109a141704268442c109a810f0302901440c0a08870302a043c092640510249a104c050e810f014390144050e141701438442c050f041300c5901440316084d00c5)]),(65576417461139,[(32,0xa0464c02e81192204a4024840681192101a0464482e4203120b9010c482f80091046a1064411a8119104691024411a420310469010c411a8119102388234282b80090846a1064211a8119084691024211a420308469010c211a20470846e0024111b100904469805c111a440904469080c111a241704468811c111b80090146c202c0322241700c8)]),(40930128331541,[(6,0xa20348096410d050c9012c141a241705068423c141a42130422)]),(39582691036570,[(3,0x24083120c89064221280910509)]),(74776469377437,[(1,0x281190505)]),(63034200172833,[(2,0x88244221e20910504)]),(73201981554990,[(1,0x280812102)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(40733808696196,[(48,0xa401c441e88011107a021c441e804711079101c441e41171107d0034410e90191043a2004410e805910439045c410e90191023a2004408e41171023d0034210e88010843a0164210e600f08439045c210e220f0843a401c1082808704209803c1082440704209045c1082220f04208821c108210870420a401c0c2688010309a021c0c26804703099803c0c26411703098821c0c26204703098421c0c2608410309d0034092308070248a401c092288010248a011c0922600f02489045c0922220f02488811c092208410248),(11,0x290073007a2004c01e80873007a011cc01e90192203a2004880e80592203a401c822e8801208ba021c822e8047208b)]),(63106695830410,[(48,0x90204409282050881a02042206804508819801c2206440708819083422064081088188214220620490881e002c210320130840a081421024407084090834210220490840a402c141a80810506a0114141a600705069101c141a4081050688214141a204905068440c141a10810506902040c0a11030302e002c092b2013024aa0814092a420d024a8440c092a0a0d024ae002c0303400700c0c804c0303081300c0c08340302900b00c0a08140302804500c09801c0302440700c0908340302204900c0828340302060500c0),(18,0xa0814c00e82052203a0204880e900b2106a0204841a80452106e002c8102900b2040a0814810280452040e002c410a820b10429101c410a420d1042a08144092808110249101c4092420d1024)]),(22798544241555,[(48,0xa0424411a40431046a0424408e88090a07a0424281e80490a079800c281e42030a079010c281e208d0a078811c281e810908469010c211b80090446c802c111b10150446a0424111a804904469800c111a440304469080c111a404304468811c111a140f0446a04641092420304248503c1092810903079010c0c1e088d0307e0024051b200b0144c40540513080b0144a2024051a81190144a0124051a600301449100c0512404301448811c0512140f014482124051b101500c8a20240322404300c88503c0322084900c8),(6,0xa0424c00681092201a2024840681092101a2024808681092021)]),(76114502517525,[(11,0x290012025a08348096404b110b8885c281a410d050c9012c1432140d050ca0834108a9001014c904340532221700c8)]),(21807120784278,[(13,0x281012046a04044412408d110490234280622090888a0404141a408d042384444108f10170241a0404090740150142c1034050a11110142)]),(65970968552858,[(4,0xa0844820682110a09a0244282641030a09)]),(74776737714589,[(2,0xa205c810a88170881)]),(56734399899038,[(4,0x90144222a411304468885c111a11150446)]),(27849830181153,[(3,0x34017044ca402c1133041700c7)]),(103458275549481,[(2,0xa026480ae4057024c)]),(72654120584106,[(1,0x282030445)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified704 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 328, 704] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 146, 328, 704] tree704 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa9b9328dac1cN0.H2 := by
  intro m hm
  change m ∈ ([704] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified704

end E19StarGroupa9b9328dac1cN6

namespace E19StarGroupa9b9328dac1cN7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(2233980326916,[(48,0xa021c822e8047208bd0034411e82071047a041c411e8047104794014411e440710479045c411e82071027a041c409e8087102794014409e440710279045c409e82070a02a041c280a80870a02a011c280a41170a028823c280a204f0a02a041c0c2280870308a011c0c22500503089045c0c22208f03088813c0c23400d0143c8034050f100d0143c1034050e8059014394014050e411701438813c050e14050143d0034030f200d00c3c4034030f040d00c3c084c030e805900c394014030e204f00c385014030e061100c3),(6,0xa081ca00a81072802a021ca00a80472802a0164880e8207208b)]),(27853586998789,[(48,0x90204408682110c06a0254301a80510c069041c301a40810c069014c301a20430c06a2044281a40810a069014c281a88110883a0844220e80950883a0144220e408108839014c220e20430883a0254142e8051050b9041c142e4081050b9014c142e2043050b85034142e1107050ba20440c2e4081030b9014c0c2e180d030b8441c0c2f400b024ac800c092b1005024aa2044092a8211024aa0144092a4107024a9014c092a2043024a86034092a1107024a8285c092a881100c0a08440302405300c08603403020a1700c0),(8,0xa2044820e88112040a0844810280512040a204480a682112029a025480a688111021)]),(57059314310026,[(34,0xa203ca00a880f2203a0814880e81112203e002c410a880f10429101c220620850881e002c210340070840c804c2102880f0840a0814210281110840a0114210244070840881242103800b0440d001c110320130440a0814110281110440a01141102500504409101c1102204904408440c1103800b0240c204c090281110240940140903800b00c0c204c0302440700c0)]),(99238099693837,[(18,0xa4034900a82112402a0424900a808b2402a4034880a808b2202a4034412648051049a403440a64805102992014281e900d02489201409230807014aa4034052a8109014a92014052a4405014a)]),(38050643102222,[(9,0x310070442a403c110a410f04429013c110a14150442a403c0c2a088503079013c050a110b0142)]),(31343509123345,[(11,0x280492408920442216821704269405c109a409104268442c109a48110302821340c0a084d024992044030e084d00c3)]),(22798544241555,[(10,0xa0424808640431046a0464109244030424904441092208d042485054109380090146a2024051a08490146)]),(45345354908437,[(11,0x2900120869100c301a410d0847a400414324403050c8423c143290010422a0244108a108f0422860340532900100c8)]),(24006118874006,[(6,0xe005c811a900f2046a0404811a48070848a0404141a10910304)]),(82058642199704,[(4,0xa400c808220850c0990104212220850508)]),(111654386938009,[(1,0x250030507)]),(67070480170394,[(1,0x281090c0b)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 328, 784] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 146, 328, 784] tree784 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa9b9328dac1cN0.H3 := by
  intro m hm
  change m ∈ ([784] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified784

end E19StarGroupa9b9328dac1cN7

namespace E19StarGroupa9b9328dac1cN8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 328, 800] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 146, 328, 800] tree800 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa9b9328dac1cN0.H4 := by
  intro m hm
  change m ∈ ([800] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified800

end E19StarGroupa9b9328dac1cN8

private theorem E19StarGroupa9b9328dac1cN0.checked : E19InsideTwelveTwoGroupa3a4607fde47N1.H4 := E19StarGroupa9b9328dac1cN0.main E19StarGroupa9b9328dac1cN1.checked E19StarGroupa9b9328dac1cN6.checked E19StarGroupa9b9328dac1cN7.checked E19StarGroupa9b9328dac1cN8.checked

private theorem checked : E19InsideTwelveTwoGroupa3a4607fde47N1.H4 := E19StarGroupa9b9328dac1cN0.checked

end E19InsideTwelveTwoGroupa3a4607fde47N5

private theorem E19InsideTwelveTwoGroupa3a4607fde47N1.checked : E19InsideTwelveTwoGroupa3a4607fde47N0.H1 := E19InsideTwelveTwoGroupa3a4607fde47N1.main E19InsideTwelveTwoGroupa3a4607fde47N2.checked E19InsideTwelveTwoGroupa3a4607fde47N3.checked E19InsideTwelveTwoGroupa3a4607fde47N4.checked E19InsideTwelveTwoGroupa3a4607fde47N5.checked

namespace E19InsideTwelveTwoGroupa3a4607fde47N6

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupa697fc41e251N0

private def H1 : Prop := ∀ m ∈ [672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 584] ++ [m])

private def H2 : Prop := ∀ m ∈ [800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 584] ++ [m])

private def H3 : Prop := ∀ m ∈ [784, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 584] ++ [m])

private def H4 : Prop := ∀ m ∈ [1104, 1184, 1288, 1296, 1312, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 584] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 784, 800, 1104, 1184, 1216, 1288, 1296, 1312, 1344] : List Nat).all (fun m => (([672] : List Nat).contains m || (([800] : List Nat).contains m || (([784, 1216] : List Nat).contains m || ([1104, 1184, 1288, 1296, 1312, 1344] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupa3a4607fde47N0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([584] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 146, 584] [672, 784, 800, 1104, 1184, 1216, 1288, 1296, 1312, 1344] [33, 0, 33, 33, 0, 0, 8, 8, 8, 8, 8, 8, 0, 41, 41, 0, 0, 41, 41, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupa697fc41e251N0

namespace E19StarGroupa697fc41e251N1

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 32,
skip 32,
finish [(58654777247107,[(22,0x380018800c0825102a82094085a022d0096408320288a064482e2083102c88154300a110705028220c108a061700ca)]),(19499487239044,[(14,0x3400d9006c4036100f040d5003a200500b211150500821040c26049100c5)]),(21836312651269,[(14,0x3400b9001a40350822408120298a054422a180d050a8225410aa061700c0)]),(75321565584266,[(9,0x1c005a082d0222405714048842440920a0f024a)]),(12713340377356,[(2,0x2a00d0447)]),(45987352582670,[(5,0x1108c8605c110a0857024a)]),(101415185428633,[(2,0x2a0090c0a)]),(36920398453025,[(2,0x290150240)])] [(0,[(21,0x0)]),(33,[]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000021000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000021021)]),(0,[(18,0x1a1180180180000000000000000000000000000021021)]),(0,[(20,0x180180180180180180000000000000000000000000000000021021021021)]),(33,[]),(33,[]),(0,[(18,0x180180180180180180000000000000000000000000000021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(14,0x180180021180021180021000021000000000000000)]),(0,[(14,0x180021021180180021180021021000000021000000)]),(0,[(14,0x21021180180021180021021000000021000000)]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(33,[]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(47535768884610,[(19,0x7002740118203a80352026809130049080481124049140688834411a204d0c0b8445c222206010140)]),(63514290199428,[(17,0x1a006c201e081b020d5003a104500b2600f12078843c300211150445821040916028b00c5)]),(47916161999493,[(16,0xe0016400710054806a104500a6421720408885c40860895042a818640932029500c0)]),(94013799082890,[(17,0x1c005d001d2016840b4088a012cc01242071404888344212208510248420410ae060d024a)]),(47901205272844,[(7,0x5400a421120489011c480a108b0447)]),(70757851214861,[(10,0x2900d4206a0424810a404512088844c3006088b014a)]),(19667792992782,[(2,0x320190842)]),(20384955781906,[(4,0xa022c480e2107042b)]),(98650472067990,[(2,0x2404b0241)]),(40387189837977,[(2,0x2405500c3)]),(47898586978601,[(2,0x2280900cc)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
skip 40,
finish [(65060640428932,[(17,0x19006c201e0822a0074109a0164c01e420720438903c441e210f088a8421c1082048b0143)]),(21459163456133,[(17,0x1a002c800e0832841130019085c442e2043088384204142a0895042a818640932029500c3)]),(92913735375754,[(16,0xe002e800e820b40889801c841a4057140488424410a2049088184204141a060d024a)]),(39105112250636,[(12,0xc402d401a82154089908448122404712028885c2116088f0420)]),(105836006388749,[(13,0x18801c201d081a81092042901145026241110898824c40a60a15014a)]),(19667792992782,[(8,0xc402d4032208f05048214c0c1e04950142)]),(20393536803602,[(12,0xa022d00a64091202c8901c420e2083088482804112e08570300)]),(82652923790227,[(9,0x1c005c40261012404314048905c111a028900c6)]),(107961545570836,[(5,0x14047a013cc02228011108)]),(82162092618646,[(2,0x380172046)]),(67502150385817,[(4,0xc083d4012804100c3)]),(46558654059930,[(2,0x280911025)]),(6324785724832,[(2,0x280872104)]),(21040193003809,[(2,0x2820d00c7)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
skip 40,
finish [(101026913369345,[(15,0x7001f20098203a4065101a804d140a89024302a1085050a818640932029700c2)]),(67107272885635,[(21,0x1c000c4006041288154104a020d0096601321049014450322419104188144300a11070502821140c2e028900ca)]),(30518746452868,[(17,0x18806c201d10028411402c9805c810e280f12088883c300211150420818440922048700c5)]),(48224040854149,[(16,0xd0016400710054806a104481022419110b8441c142a0895042a8185c0932029500c0)]),(12716833184012,[(12,0xd00352016820d402690844812240471106881342116088f0420)]),(17875044544781,[(10,0x340178403a4035081a601321028824c40a61091014a)]),(2075598559758,[(7,0x50406808521049013c44122059024a)]),(28777137669011,[(2,0x2840f2021)]),(11101233396244,[(3,0x7003260110440)]),(94270649807766,[(2,0x380172046)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(74492343915396,[(20,0xd0036100f040d8109a200501168059300b9022c5002210f104384454210e08430309812440516028700c5)]),(109797241300485,[(20,0xd00164006900d4208a014cc0064081140a88454412a20430c068441c212a0a15044a821540c2e029500c0)]),(66214716867464,[(14,0x3800d9002c4055102a804d210b902548092280510228441c1416049300c3)]),(76421613038474,[(8,0xe002d2016840b210388424410a1081024a)]),(56697298295052,[(12,0xc40252016421120489011c480a208f0c008422c111e08410147)]),(97152634073357,[(12,0xa0424c00a420512088844c412620530c038422c140e0891014a)]),(54862902499854,[(7,0x5102e808521048906440a6110b0504)]),(71595990862097,[(9,0x14209a021d00924049120c884643006048700c5)]),(64365420892946,[(6,0x28109204890144502e084b0300)]),(81553696555923,[(2,0x380090146)]),(72301757346205,[(2,0x281190246)]),(77254021561760,[(2,0x380150443)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(36160598136194,[(20,0xe004e802304074809a20550122600d2100902248092281110468810c222e111108478223c0c02028100c7)]),(48225337254533,[(23,0x6800b20038802a4035102a82154083a0254c0064081140a8885c442a2095102186034212a0a15044a8185c0932029500c0)]),(58966832327562,[(14,0x3800b8106a04450102804b210390204501e20850881842040c2a049500c0)]),(14915185383692,[(14,0x2900b410aa0835008e601121089023c808e280d11068600421160a0d0420)]),(37259966454286,[(18,0x3080f4807a080d021e8085402790824809e210d10478605c22160a0904428215c0c1e04850142)]),(2801317597970,[(2,0x240911083)]),(38589217028628,[(4,0xa2004442221030884)]),(44210540872469,[(2,0x221070847)]),(19506228376470,[(2,0x281012025)]),(1865392368031,[(2,0x2085100c2)]),(5728506092327,[(2,0x3080500c5)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(74406444700548,[(16,0xd0036100f040d4109a0164c02e220f11038843c410e1801088a8421c1082048b0143)]),(109493107073669,[(23,0x7000b40159001c40160832900d4208a084500a26003210b90204442e2115104a8810c301a1107050b822540c32049900c0)]),(58895650494732,[(12,0xe00252016821521089023c808e2405110b8844c3002108b0420)]),(35467264831757,[(10,0x310038403a400d081a241110298422c142a0859014a)]),(37573231444883,[(13,0x19005a103d0222601721019010c481e208d0c008211c0c1e028900c8)]),(67276662557461,[(11,0x70012810140259012c481a221710258443c211e0a19014c)]),(89873706398614,[(4,0xa0404811a404b0241)]),(5161088599192,[(2,0x21091030a)]),(110755963273369,[(4,0xc8016041e109900c3)]),(20169435735450,[(10,0x3080140489014c4832210910258601c22260a1300ca)]),(108414650814877,[(6,0x28091202089014440e08910422)]),(47017411427744,[(7,0x5020a8087300b9080c420a08870302)]),(5034559168801,[(2,0x34017044c)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 584, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 584, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa697fc41e251N0.H1 := by
  intro m hm
  change m ∈ ([672] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified672

end E19StarGroupa697fc41e251N1

namespace E19StarGroupa697fc41e251N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(68462092524420,[(21,0x1a006c2036100f040d8106a801d0822805928029021c808e210f0c008501c210e088b04208122c090e028b00c5)]),(49328388875781,[(19,0x6801720038802a4035082a810740289402c81022815110b88454412a20430c0685034112a061700c0)]),(20912936950666,[(9,0x1c005a105480ae280910428812422061081024a)]),(44601996187916,[(11,0x70012a005480a90844812240471102860042816108b0420)]),(20384955650834,[(15,0x5081a81094045a014ca01e42112048901444402210708858225c10ae084b0300)]),(90349806388115,[(12,0xe0026401710154804a04648406209708848211c051a028900c8)]),(56488917912341,[(6,0x3800940808a014211e08910148)]),(97000265397142,[(6,0x2900f408090854501a22090241)]),(57903150548120,[(8,0xc805e40231003210a8814421220615024c)]),(18843645954332,[(4,0xa0234502e180f0882)]),(76263991229856,[(4,0xa021c40a214010144)]),(93741991201955,[(3,0x5401611150303)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
skip 40,
finish [(106529333853570,[(19,0x7002740118203a804d102a809128049080481124049140688414411a1117088882854111e06010140)]),(1357682742148,[(17,0x1a006c201e081b02135007a801d00b2500721039021c441e108704208184c0922028700c5)]),(49324777054853,[(17,0x19001c401510128215404a90204442e2107102186024220e0a15044a8185c0932029500c0)]),(3320717056906,[(13,0x1c005a082d040a811140229401480ae280910848821440921103024a)]),(79786368276748,[(10,0x2a00d410aa011c84224047110b8600421160a0d0420)]),(108178474834446,[(8,0xc203d0406808510478442c110a08570142)]),(108029996612116,[(9,0x14084a013c8416220b102386054110208470309)]),(74079890230037,[(7,0x70012810114028841c40ae108f014c)]),(93190601860248,[(3,0x6402e88130848)]),(9221626265753,[(6,0x3800b402090154412e181500c3)]),(106813786867996,[(2,0x2281700c3)]),(26672628607391,[(2,0x281010509)]),(49772666502560,[(2,0x221170422)]),(75731020629155,[(2,0x281132048)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(22562162124293,[(19,0x6800b2003420aa084500a2421720458a054442e2107104a8810c281a110708408285c112a061700c3)]),(56097275190154,[(17,0x1c005d001d082a820b4102a0445008a500728029015c5012210910428812422061081024a)]),(106174583380236,[(12,0xa8035042a8113210890244808e22170a058444c21160a0d0420)]),(107519633568781,[(14,0x340058801c201d081a81092801901145022221510888814c281e0a15014a)]),(37573249041299,[(11,0x7001710154207a0464a02a408d2021822340c1e028900c8)]),(107962082540052,[(15,0x54006808f280a9082c80ae2801110588444408e141308848282c110208470309)]),(30100641467157,[(5,0x18204a1004221a0845014c)]),(81627335799702,[(7,0x6100e804d10428281c108e04830142)]),(93087522636952,[(4,0xc804620064215024c)]),(48757680461210,[(2,0x22205024a)]),(18854467193116,[(3,0x6102f021500c3)]),(5775029910944,[(3,0x5400a04810144)]),(23788939043105,[(2,0x2085900c7)]),(41096404124835,[(2,0x2a00b00c2)]),(79957713912746,[(2,0x3040d00c5)]),(9733529536941,[(2,0x32009014b)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
skip 40,
finish [(27735607645060,[(17,0x19006c4036100f04118109a20050822805920438883c300214110420818440922048700c5)]),(48228424426117,[(18,0x340059001c4015201a84154108a0144a016408120298a00c442e20951029822540c2e049900c0)]),(44601996187916,[(14,0x34009480aa2005041a421120489011c501a220d0c008502c21160a0d0420)]),(18527476920589,[(17,0x1c00bc804620070807820ba4035081a500521028a01c412220530a07828541122029500c5)]),(29876364084115,[(11,0x5011a501521019010c501220970c0a86024282a060f0144)]),(11101233494548,[(13,0x14400a023d009e420b202b8a004441620470c0a84424141608810309)]),(97021714537366,[(12,0xd0055081e804d210490234410a1111088684244108e04830142)]),(110802115239064,[(8,0xc805d1026208510238424414260615024c)]),(97017241141401,[(4,0xe002c812a1097024a)]),(67448437233050,[(4,0xa201d042250130889)]),(40691602526621,[(2,0x280910422)]),(23384395812256,[(2,0x288130144)]),(76503217613089,[(2,0x25015042c)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(71709205107588,[(19,0x6801b08078206c084d100284194045a016481162801104385044210e08430309812440516028700c5)]),(110883869599237,[(20,0xd00164006900d420aa0144810228151083882544086180d0a068441c212a0a15044a821540c2e029500c0)]),(73689503177610,[(13,0x1c005a203d008a500728029015c5012210910428812422061081024a)]),(53398089210124,[(10,0x3100b480590844808e208f0c008502c211608410147)]),(71301215106061,[(14,0x380174206a0424a022421520428844c412620530a078422c140e0859014a)]),(64365420761874,[(14,0x3100f4206a04250116805328079084480a2281710838442c142e08970300)]),(82652973597587,[(10,0x38009880aa20250232808d21019010c408e181500c6)]),(107858181241364,[(2,0x2808f0884)]),(110782787892376,[(6,0x3201188019085430060a13024c)]),(76141626604960,[(4,0xe0055020a08870240)]),(67707124588833,[(4,0xa4054a02a048100c7)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(71726384976772,[(19,0x6801b08078206c084d08328213402c9022c441e2207104386004210e0a1304208184c0922028700c5)]),(110901040031237,[(19,0x6801720038802a4035082a82114083a0144a0164081110b88454412a20430c0685034112a061700c0)]),(53398089210124,[(12,0xe002520168215210890244808e22171089860042816108b0420)]),(37219125309709,[(16,0xe005e402310038403a4035081a500521028844c412220530a018422c142a0891014a)]),(19427803306510,[(18,0x320198803a402d0406810f40279403c8412404f110488434221e108505048225c10ae04850142)]),(65060736926611,[(12,0xa10650222808d280a9080c80862111104b86024108e060f00c6)]),(65285010934549,[(5,0x14200a012c8096204b0886)]),(88223499727766,[(5,0x1c00b90234410a11110241)]),(5126592742552,[(2,0x22051024c)]),(26649839075481,[(2,0x3800b00c3)]),(23467972122010,[(6,0x2809110258504c22260a13030c)]),(21733367747495,[(2,0x280831100)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 584, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 584, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa697fc41e251N0.H2 := by
  intro m hm
  change m ∈ ([800] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified800

end E19StarGroupa697fc41e251N2

namespace E19StarGroupa697fc41e251N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(71721969458052,[(19,0x6801b200d8403c10460426a00f5003a016488224407120885044210e088b04208184c0916028b00c5)]),(49019964400261,[(18,0x380054806a105500a2500b220590204502a2115104a8810c301a140d0883822540c32049900c0)]),(73139721161610,[(12,0xe002e800e900b420a940145012210910428812422061081042b)]),(23228091373836,[(14,0x380098805a803520164091202389014420a208f08458223c108e048f0147)]),(10834492666893,[(13,0x14206a0444a02244052042901144822209310298601c281e088b014a)]),(93098585719699,[(11,0x6202a811940849405480862817120b821240c1e028900c8)]),(54289894656789,[(6,0x2810120258900c221a108f0148)]),(100746449662870,[(2,0x281010241)]),(45914006542751,[(7,0x5010a440320218905c4202204b0c03)]),(1943917510048,[(7,0x5400a8087140b8603c281e08450302)]),(63858838608161,[(2,0x2a005088a)]),(103540194482468,[(4,0xa80250122500f0884)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 32,
skip 32,
finish [(62913019812740,[(16,0xd0036100f040d8109a801d10028059280b9101c8116280112088210c0c22049100c5)]),(45476486357637,[(17,0x19001c401510128215404a940348832408120298810c30121107050a822540c2e049900c0)]),(4420228684682,[(10,0x3800b4088a0114880e2809108488214141e060d024a)]),(84732694173964,[(7,0x68012a00d402389014411e088f0423)]),(108659515365902,[(7,0x504068085140c8846414120885042b)]),(49038142629009,[(9,0x14087a012481224049120c8600c141a08970426)]),(18970365311508,[(7,0x70032a003220b9015c500218150440)]),(15398013615255,[(2,0x2a00f0504)]),(82195621897368,[(2,0x380112040)]),(15275381620889,[(2,0x3800b00c3)])] [(0,[(21,0x0)]),(33,[]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000021000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000021021)]),(0,[(18,0x1a1180180180000000000000000000000000000021021)]),(0,[(20,0x180180180180180180000000000000000000000000000000021021021021)]),(33,[]),(33,[]),(0,[(18,0x180180180180180180000000000000000000000000000021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(14,0x180180021180021180021000000000021000000000)]),(0,[(12,0x180021021180180021180021000021000000)]),(0,[(12,0x21021180180021180021000021000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(33,[]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
finish [(71640385100804,[(18,0x3400d9007c201d400e8213402c9405c88224407140089044421e208f10278421c108606110245)]),(18713871427077,[(20,0xd002e400684154108a0144a01a441920459014c502a2115104a8810c281a110708408285c112a061700c3)]),(57196786817930,[(14,0x3800b420aa0444a00a4407140488424410a2049088184204141e060d024a)]),(111914400691213,[(14,0x38017a002c400e100f0417420694044881e408512088814c281e0a07014a)]),(23276101868046,[(11,0x640331007500c8a064282a110f05048225c10a604950142)]),(84188775703697,[(14,0x38015880ac0815010e501720439014422160a0d044b821240c0a028500c3)]),(84302492697491,[(15,0x61012840f408ca04250092408d20218905c42221415044682124051a028900c8)]),(28244927746837,[(2,0x224030887)]),(68051881036185,[(4,0xa802481064043084a)]),(50372588168602,[(4,0xa0244809e204b024a)]),(19525727463839,[(8,0xc10654016809522018a02c482e210100c2)]),(12404573166374,[(2,0x280930a04)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 32,
skip 32,
skip 32,
skip 32,
finish [(71606025231364,[(21,0x1a006c803e100f040d8109a401d04268087402ca011c8822440720458843c410e20470a088284c1086061100c5)]),(24572206818821,[(18,0x340059001a4035083284154108a0144a01a4081202986034281a1107050a8225410aa061700c0)]),(74239233825674,[(11,0x7001740079009c204d040a804528028842440921103024a)]),(58343744051468,[(4,0xe0024812224050423)]),(11377831392269,[(6,0x2810920428903c281e0a07042c)]),(47645743163918,[(9,0x18805a04348802241505048221410ae060f024a)]),(75392685302033,[(4,0xa021c80a218030249)]),(66710289875859,[(8,0xe0026202a810922049010c482e181500c8)]),(91969683993494,[(2,0x2900f0241)]),(45924424564128,[(2,0x221050443)]),(6684229247265,[(2,0x3800b044c)])] [(0,[(21,0x0)]),(33,[]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000021000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000021021)]),(0,[(20,0x1a1180180180000000000000000000000000000000021000021)]),(0,[(22,0x180180180180180180000000000000000000000000000000000021021000021021)]),(33,[]),(33,[]),(0,[(15,0x180180021180021180021000000000000000021021021)]),(0,[(18,0x180180180180180180000000000000000000000000000021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(12,0x180021021180180021180021000021000000)]),(0,[(12,0x21021180180021180021000021000000)]),(0,[(11,0x180180180180180180000000000000000)]),(33,[]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 32,
skip 383,
skip 383,
skip 32,
skip 32,
skip 383,
skip 383,
skip 32,
skip 383,
skip 32,
skip 383,
skip 383,
skip 32,
skip 32]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 584, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 584, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
skip 40,
finish [(31034142528388,[(19,0x6401b100d8403c104604268213402c9805ca02e4407204589044441e14050509821040c22049100c5)]),(90182169729930,[(19,0x7001740074105a081500ae804530039401ca00a440721068a03c410a2049088184204141a060d024a)]),(11066894686476,[(12,0xa08348422409120238a034480a220d0a058442c21160a0d0420)]),(24503252497421,[(17,0x1c00bd001620070807820ba1034a022421520428903c442a209310298503c140e029500c5)]),(1526245399054,[(19,0x6403310074101a013ca01e440121049013c502e241911048823c40b2110b044b8214c0c1e04950142)]),(28777137669011,[(12,0xe002e4012840f300b9010c411a14150846822340c1e028900c8)]),(12441875659284,[(13,0x1a001a023cc022440314008884440a2141308848282c110208470309)]),(93069136894870,[(4,0xa103c500e110d0423)]),(20720132380058,[(2,0x280912809)]),(19403398887708,[(3,0x5011a40431209)]),(106868719266207,[(4,0xa02548426280b00c2)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
finish [(45103030248069,[(22,0x340059001c106504228107404aa0144a0164217140a8885c422a209510218503421020a17044a818640932049500c3)]),(63793890663306,[(15,0x7001682054040a0114c00e4407210688424410a2049088184204141a060d0240)]),(29793124235796,[(17,0x1c00cc405610028109404298044882e40571400888444206141308848282c110206130242)]),(22804704539542,[(20,0xe005e802b20178403c10350202804d220190854811a40551406888242806111108488281c108e04830142)]),(84841722307736,[(7,0x5042280493000902048082084d030a)]),(981730459801,[(10,0x3800b8802c083c8806404110838825c10aa029500c3)]),(64700597491098,[(2,0x240831025)]),(27637229740321,[(3,0x4c00a029100c7)]),(46525242786979,[(6,0x28091280590244420608570425)]),(88580525594921,[(2,0x22049014c)]),(14881316290989,[(2,0x25011014b)]),(101748481463730,[(2,0x3081100c3)]),(22590627517246,[(2,0x240931406)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 584, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 584, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa697fc41e251N0.H3 := by
  intro m hm
  change m ∈ ([784, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified784
  · exact verified1216

end E19StarGroupa697fc41e251N3

namespace E19StarGroupa697fc41e251N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
skip 40,
finish [(38325211315586,[(17,0x1c009d0046203308198203a80350122600921009022480922811104684444111e06010140)]),(4645590340484,[(22,0x3400d9006c4036100f04118106a803d400e8059300b9405c8822440712078883c1116084103098122c0516018b00c3)]),(49874524480133,[(13,0x14083a014cc0164419210590204442e20430c048441c0c2e049900c0)]),(80423985630090,[(18,0x3800ba003a80250222808128029101c840e40811106882144092110308408215c0c1a049500c0)]),(20413414578444,[(9,0x15006a044d008e40471102860042116088f0247)]),(107078967400974,[(7,0x64032600110478816430161085044b)]),(46270707260561,[(15,0x5010e8057280b90844810e4049120c8846430061087044b821340c0a028500c3)]),(23485730620307,[(8,0xa044502128049280a8905c412e20470144)]),(74079890754325,[(8,0xa0404a01a4413140b8905c420e110d0847)]),(85456332534678,[(4,0xa02150096280d0241)]),(41526295739808,[(2,0x221170240)]),(90779540461865,[(2,0x2280900cc)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
skip 40,
finish [(57428318821252,[(24,0xd0036100f04118109a401d010e805940239805c8822440712088883c410e20470c0085044210e088b04208184c0916028b00c5)]),(50966385829381,[(18,0x320038802a4035082a8051220c9020450062419110b86034281a1107044a821540c2e029500c0)]),(94030442089354,[(14,0x3800b4805a0114c012500521038a024441a208510248440c2102060d024a)]),(12166406248716,[(14,0x380098804a402c84224091202389014440a180108858422c111e08410247)]),(18524658021389,[(14,0x3801742069804ca022421520428903c412620530a078222c10b2028b00c5)]),(1526245399054,[(5,0x1900c9013c502e1085024a)]),(20934669779730,[(6,0x2808b40299402c80a2140b0300)]),(32075672552339,[(5,0x142079010c411a028900c8)]),(99062893525524,[(6,0x2808f280a9085c500220510884)]),(94149321169814,[(2,0x2840f0848)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(90801482277509,[(21,0x1c002d005640071005820ca4035020e805130059402c8816421720408885c4086180d0a06822540c32049900c0)]),(62831799585674,[(19,0x7001740078106a402d0222808128029101c840e40811106882144092110308408215c0c1a049500c0)]),(71307657131021,[(22,0x38017a002c400e100f04174806a042501166013280891014840a40852022888544226209310298601c281e0859014a)]),(1143460221714,[(6,0x2805320288841c221608970306)]),(57382271109909,[(13,0x18402a403d0202804b2209908648096280510838443c211e0491014c)]),(23332985516950,[(7,0x6402e408d14098a034282210910142)]),(82642699050136,[(2,0x260010848)]),(2445148323993,[(4,0xa012c8082209700c3)]),(106802965563676,[(4,0xc205cc016110500c3)]),(57278398506398,[(2,0x250131405)]),(76774193174820,[(2,0x340070444)]),(80973700881190,[(3,0x4501e060d00c9)]),(108371726506281,[(2,0x280971404)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 584, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 584, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
skip 40,
finish [(102693226462465,[(16,0xe003e401304074406a0265009a500322038a0544412110b0842828540932029700c2)]),(26635827581828,[(14,0x3100d8403c084d00b26017280b9101c8116240f1107821040c22049100c5)]),(13816344811788,[(18,0x3400d8804a2005042a820d40239084481224047120288834409a180108858422c111e08410247)]),(17977318453517,[(18,0x380178801c201d0422808b402c9804ca00a440521028903c41262053050a8224410a2029500c8)]),(7023400884750,[(14,0x320194101a02148412404f140b8823c40b2110b084282824110a06090142)]),(27677627089811,[(9,0x144049805c881240431046860040c1e028900c8)]),(11273644456468,[(4,0xa0214c02e1815088a)]),(93171138179990,[(7,0x7002f401520468a04c410a0a070142)]),(107418475080095,[(2,0x2821300c2)]),(88726945662115,[(2,0x260030848)]),(66740235061692,[(2,0x3401900c4)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
finish [(35431940002692,[(22,0x3400d8403c1036042682134083a021d00b26017280b9101c8116240f11078841c410e0a130420818440922018b00c3)]),(90801409401477,[(18,0x380059001c401504228051300591064842e4081120c8885c4086180908838285c0c32049500c0)]),(57796138866956,[(13,0x1c004d0035042a804721089011c480a221710898600421160841030b)]),(42207772973582,[(23,0x6400f10078403a080d021e8085402798004a01e440121049013c421a208f102c8602c2216108504428215c0c1204950142)]),(62861999178643,[(8,0xe002f0012810920218905c411a028900c8)]),(66177150929685,[(3,0x48096108f050c)]),(101953301394326,[(3,0x6802b040d0142)]),(46474098064800,[(3,0x7002a24170443)]),(3385736323361,[(2,0x22209044c)]),(39884411348140,[(2,0x340090442)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 584, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 584, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 584, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 584, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 40,
skip 383,
skip 383,
skip 40,
skip 40,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 40,
skip 40,
skip 40,
skip 40]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 584, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 584, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 584, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 584, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 584, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 584, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 584, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa697fc41e251N0.H4 := by
  intro m hm
  change m ∈ ([1104, 1184, 1288, 1296, 1312, 1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1104
  · exact verified1184
  · exact verified1288
  · exact verified1296
  · exact verified1312
  · exact verified1344

end E19StarGroupa697fc41e251N4

private theorem E19StarGroupa697fc41e251N0.checked : E19InsideTwelveTwoGroupa3a4607fde47N0.H2 := E19StarGroupa697fc41e251N0.main E19StarGroupa697fc41e251N1.checked E19StarGroupa697fc41e251N2.checked E19StarGroupa697fc41e251N3.checked E19StarGroupa697fc41e251N4.checked

private theorem checked : E19InsideTwelveTwoGroupa3a4607fde47N0.H2 := E19StarGroupa697fc41e251N0.checked

end E19InsideTwelveTwoGroupa3a4607fde47N6

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupa3a4607fde47N7

private def H1 : Prop := ∀ m ∈ [776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 578] ++ [m])

private def H2 : Prop := ∀ m ∈ [784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 578] ++ [m])

private def H3 : Prop := ∀ m ∈ [1282, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 578] ++ [m])

private def H4 : Prop := ∀ m ∈ [1284, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 578] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 784, 1282, 1284, 1288, 1296] : List Nat).all (fun m => (([776] : List Nat).contains m || (([784] : List Nat).contains m || (([1282, 1288] : List Nat).contains m || ([1284, 1296] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupa3a4607fde47N0.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([578] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 146, 578] [776, 784, 1282, 1284, 1288, 1296] [33, 33, 112, 214, 0, 0, 214, 8, 8, 8, 8, 112, 112, 112, 41, 41, 112, 112, 0, 0, 0, 0, 112, 112, 384, 112, 384, 384, 384, 384, 384, 384, 384, 384, 112, 112, 112, 384, 384, 112, 112, 112, 112, 112, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupa3a4607fde47N7

namespace E19InsideTwelveTwoGroupa3a4607fde47N8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 111,
skip 111,
skip 111,
skip 40,
skip 40,
finish [(35370349313410,[(16,0xe004e80231019840ca80350122501720448a044411a1117088882854122a06010140)]),(37992123695619,[(18,0x380018800c2006082e88054045a012ca026441321048a064482e209910288441c140a028300ca)]),(49359271010949,[(15,0x6800b20034404a0855012a8055210b8885c408618090883818640c2a029500c0)]),(81554200691592,[(6,0x2810728008903c442a20450307)]),(72029106244617,[(9,0x1c007c800510064413210c89004412e1815084b)]),(3035641224074,[(5,0x14106a0815022228091042)]),(81710307062028,[(9,0x1a006a8035042a280512028885c3002108b030b)]),(1894846641165,[(3,0x502121807014a)]),(74801444735765,[(3,0x5020220570847)]),(85543267939222,[(3,0x5009a10910503)]),(84463364629656,[(3,0x60422a01100c2)])] [(0,[(21,0x0)]),(0,[(19,0x1f0180000000000000000000000000000000000000)]),(112,[]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000070)]),(112,[]),(112,[]),(0,[(18,0x70070180180070180000070070070000070070000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000070000000000000000)]),(0,[(18,0x180180180180180180000000000000000070000070000000000000)]),(0,[(15,0x180180180180180180180000000000000000070070070)]),(0,[(14,0x1f0180180180180180000000000070000070070)]),(0,[(13,0x180180180180180180000000070070000070070)]),(0,[(14,0x180180180180180180070000000070070000070070)]),(0,[(14,0x180180180180180180000070070070000070070070)]),(112,[]),(112,[]),(112,[]),(0,[(12,0x70180070070180180000070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(6,0x70180070070180180)]),(384,[]),(384,[]),(112,[]),(112,[]),(384,[]),(384,[]),(112,[]),(112,[])],
finish [(105732617813378,[(20,0xe004e802304075009a0244a02e408914068901c441a208d10268505c222e1111050a82454111e06110140)]),(2807793549827,[(20,0xe0056200f0815820ba08250116804b28099104c84122819120b8826440a21107050282414092e028300ca)]),(101584911113092,[(17,0x1a006c8036100f02135007a801d0822500522039022c441e10870509824540c26049100c5)]),(31736203879941,[(14,0x320038802a105504228051220c90204442e20430a06842041102061700c0)]),(72163250177031,[(11,0x70012a01340899105c842e4081140a89044441210810244)]),(72039843728393,[(4,0xe003e4002029900cb)]),(55811390395274,[(10,0x2840b408894014840e2809104288124282a11030306)]),(108385040079374,[(6,0x28403404290824112e060f0142)]),(47056535258003,[(3,0x50232088d0144)]),(93088459547800,[(2,0x281090509)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 168,
finish [(81948949714307,[(18,0x380018803c2006041301014805a20150096501322098a064482e205108838421c0c2e028300ca)]),(102104956446213,[(20,0xd0016400710058082a4035082a821140289106481022809120c8810c301a140d08838241c1112061700c0)]),(31621799723782,[(15,0x68003200b8109a1025008a421720458a0544406140d050b8242c1116029700c5)]),(45647252926601,[(15,0x7001f20018087a4015022a441321059025c500624010c0a8280c12060495014c)]),(20489596130186,[(17,0x1c005d001e041b01054407a102d02225005210390204441a14150881842041222060d024a)]),(50374298022156,[(14,0x3100b820ca4055101a821540269402c8422409114028811c3002108d014b)]),(29933198449677,[(14,0x310038403a4035081a820d408494044842a4085110a8814c300e140f050a)]),(64739538377230,[(12,0xc8066200f080f4401a080d021a805328078443c14120885024a)]),(57978480909456,[(7,0x6083281031023860141122049500c1)]),(106691996564242,[(4,0xc0854881a22010c05)]),(35909216385044,[(5,0x1c00cc100c441611090441)]),(98740095791510,[(4,0xc103421220a070480)]),(39392950460695,[(2,0x3200b0849)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(110936212939397,[(20,0xd0016400704198102a4035082a805128059102c842e4081104a8810c301a140d08838285c120e049900c0)]),(50032565521417,[(15,0x7001f20018401a1015020a8049220990864811624010c0a8443412220495014c)]),(73266154261386,[(17,0x1c005d001d101e840b402294014840e4081140789054410a14150881842041222060d024a)]),(55597112464012,[(9,0x1a004c80160832900b440a890142816108d0147)]),(99923910466062,[(18,0x320198803a403d100684034086a013ca01e4209120a8823c40a61415088782824110a060f024a)]),(72059116958865,[(15,0x6802a900f4087a021ca02e441321028a0344826205908858225c0c26028500c5)]),(62711858387730,[(4,0xc403d0116090900c1)]),(82240890569619,[(9,0x1c004c4056101688192204860540c1e028900c8)]),(97482236508180,[(4,0xe0065011e18150441)]),(39618286373653,[(5,0x140809104c4096108f0506)]),(14568799953050,[(3,0x5012214130509)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(64564146311683,[(22,0x380018803c2006082f02014805a20150412808b40259404c8826420920418a0644106205108838220c0c2e049700ca)]),(49054400160389,[(21,0x1a002c800d201a82114083a025500a2500b210b90204442e2095102186034281a0a17048a818640932049500c0)]),(55675129502602,[(13,0x1c005d001d101e82054088a0114880e420d14078821421020911030a)]),(59170315546892,[(2,0x244110c00)]),(45878265786637,[(13,0x19008c400e100e900d4084a0134a00a4405110a8814421160a15014a)]),(38351259310606,[(8,0xc80651006810d140b85054221e0a090442)]),(1138938755858,[(2,0x2808b048b)]),(20668240167827,[(5,0x1c004a20641212028d0144)]),(35909551798804,[(3,0x4441611090440)]),(73703146834709,[(5,0x1140286034281a110f014c)]),(23972902443926,[(6,0x340158206a203c441208850142)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(64356763669891,[(20,0xe0006200f08018104a402d042a808b40259404c8826241711048826440a218150883828240c2e028300ca)]),(110626163172869,[(20,0xd002e4006900d420aa0845020e8051220c9085c81022217104a8810c301a140d08838285c122a061700c0)]),(93068100971402,[(18,0x3800ba003c204d2016840b4102a0445008a5005210390204441a20850881842041222060d024a)]),(58964173893900,[(6,0x24419210890244480a108b0489)]),(10691744969741,[(7,0x6800a840d40848903c281e0909014a)]),(20380618777362,[(14,0x3100f4809a10350402808b40299103484222407110084424121208970300)]),(64648704525203,[(2,0x320090146)]),(66006565440277,[(2,0x2204b0847)]),(83373411378327,[(8,0xc802e08168117404c85054110a028700c2)]),(5127534371992,[(7,0x64023100310288600c21220a13024c)]),(33142385029273,[(4,0xe002ca0062055044b)]),(23364892975258,[(2,0x32001084b)]),(21460250463648,[(2,0x340150443)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 578, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 578, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupa3a4607fde47N7.H1 := by
  intro m hm
  change m ∈ ([776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified776

end E19InsideTwelveTwoGroupa3a4607fde47N8

namespace E19InsideTwelveTwoGroupa3a4607fde47N9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 111,
skip 111,
skip 111,
skip 40,
skip 40,
skip 111,
finish [(110680420138370,[(16,0xe004e80228091208290224501a2407108288234409a1417088882854122a06110140)]),(91294857269763,[(20,0xe0006200f0801820ba802d0412808b40259401c88262819120b8826440b220550a0b8441c0c2e028300ca)]),(98183288101764,[(11,0x6801b200d5007a801d04268059208b89044210e0a010309)]),(18920029857285,[(9,0x1a005c800d082a441910218441c21020a1700c0)]),(74788619127817,[(4,0xe003e40021097014c)]),(57609103678346,[(11,0x5082a82054088940145012210910428812421020a0f0306)]),(84154415965329,[(2,0x3020500c3)]),(49358638777235,[(5,0x14207a0464482e14150144)])] [(0,[(19,0x0)]),(0,[(21,0x1f0180000000000000000000000000000000000000000000)]),(112,[]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000070)]),(112,[]),(112,[]),(0,[(22,0x70070180180070180000070070070070000070070070000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000070000000000000)]),(0,[(17,0x180180180180180180000000000000000000070000000000000)]),(0,[(15,0x180180180180180180180000000000000000070070070)]),(0,[(14,0x1f0180180180180180000000000070000070070)]),(0,[(13,0x180180180180180180000000070070000070070)]),(0,[(13,0x180180180180180180000000070070000070070)]),(0,[(15,0x180180180180180180070000070070070000070070070)]),(112,[]),(112,[]),(112,[]),(0,[(12,0x70180070070180180000070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(6,0x70180070070180180)]),(384,[]),(384,[]),(112,[]),(112,[]),(384,[]),(384,[]),(112,[]),(112,[])],
skip 168,
finish [(80849438086531,[(21,0x1c000c401e100302098080a402d100a804b28099104c821a2819120b8843440b2205508838421c0c2e028300ca)]),(27762999073924,[(16,0xd0036401f08078206a20050822804322039045c50022411102785044122a06110248)]),(99184378680837,[(18,0x340059001c4015201a84154108a014488324081120c8810c281a1107050b8241c1112061700c0)]),(21600114645898,[(17,0x1c005d001e041b01054407a082d02225005220390444810221090881842041222060d024a)]),(98750259507852,[(13,0x1a004c8016083301094805a1035042a500b20488a0142816108d0147)]),(29932469689357,[(18,0x38017a002c805e100f0417810ba103d04225011204289044422620530c038422c142a0911014a)]),(27248351131791,[(8,0xa040c5022240d108c88134282a14030144)]),(72609535512081,[(11,0x60827020548079405c82162119088582834110e048700c3)]),(111639798881042,[(9,0x18105c042500a6440d0c058503c1116060100c1)]),(36482593994772,[(6,0x38019880a9040c302a08830249)]),(100939119047062,[(4,0xe003e022e14030503)]),(67345358076058,[(5,0x19009c405e100281090509)]),(86149260171679,[(3,0x6083281150c03)]),(67193597533600,[(2,0x281050449)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(12129963447683,[(18,0x380018803c2006041288054045a012ca00e4413140c8905c4132205108838420c0c2e028300ca)]),(71743453174660,[(17,0x19006c4036100e90074400a021d008e4407208b8a004410e20470a088421c122a06110248)]),(50805328945797,[(19,0x6800b2003820ca4035083284154108a0144a016440b20408a00c412a20530a068441c120e049900c0)]),(14365426418316,[(17,0x1a004c80160832900b4400a083500aa500b204889014410a18010a058442c211a0a0d0147)]),(19486705529869,[(10,0x38017420690214481e20530c03828541222029500c5)]),(2840511650318,[(16,0xc8066200e84034101a0214882a410d120a8814c2216108505048225c0c1e04950142)]),(31755789776017,[(8,0xd0055201e804920859021c300608970302)]),(31766434907027,[(2,0x244090c0a)]),(106851707140116,[(6,0x38003404794054302a08850441)]),(82272662852760,[(2,0x21803024c)]),(112032346165401,[(2,0x21419044b)]),(19501743803808,[(2,0x380150240)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(67862681195011,[(22,0x380018803c2006082f02014805a20150412808b40259401c88264083140c8843441062059102a8441c1106049700ca)]),(94683277071877,[(14,0x340059001a0845020e80512805902044086180d0a06828241212061700c0)]),(56784436403082,[(13,0x1c005d001d101e82054088a0114880e4111108488214210209110240)]),(98651543778317,[(17,0x1a002c400e100e900d4045a0134a022281110888824c40a618070845828541222048b014a)]),(31377866253457,[(10,0x34015900ac1055201e2819088582834110e06050142)]),(6086741072658,[(7,0x50116440d1405884243016140f044b)]),(106851304290324,[(10,0x2880140429040c50022109102386054210a06130301)]),(45139198575381,[(8,0xe002640129001208685034211e0491014c)]),(3871314883478,[(9,0x14407a043c8806280d10428500c140e06090142)]),(50702378083479,[(2,0x2810f044c)]),(66314565859482,[(3,0x4820614130509)]),(72087993165214,[(2,0x2410f0446)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(64906519483779,[(20,0xe0006200f08018104a402d042a808b40259401c88262417104c8816440aa18150883828240c2e028300ca)]),(71623218731908,[(18,0x3400d9006c4036100e90074043a0165008e441122039045c410e2047084382804122a06130248)]),(24417587992069,[(16,0xd00164006900d420ca1055042280512040882544086140d088382824120e061700c0)]),(74376672779146,[(13,0x1c005a1055040a804528029101c8222408110848440c2102060d024a)]),(58411926663820,[(9,0x1a006c80160832900b28058844c281609130147)]),(10690613556237,[(11,0x5081a8211204289044421220530c038422c142a0909014a)]),(22581767430417,[(10,0x34015900cc104d0826410b102c8442c112e060500c3)]),(66950808044435,[(12,0xa0444a02a440920888905c411a20470c0a850540c1e028900c8)]),(64357029548821,[(3,0x5020240910847)]),(32594073813145,[(8,0xe002e200a804128019105448122115044b)]),(23364892965018,[(4,0xa0425012214130509)]),(6984456526239,[(3,0x5042681150442)]),(21460785765792,[(4,0xa021c4216180f0240)]),(4575233448743,[(2,0x214190441)]),(19393128120617,[(2,0x2810b024c)]),(35589510931628,[(2,0x290050447)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 578, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 578, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupa3a4607fde47N7.H2 := by
  intro m hm
  change m ∈ ([784] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified784

end E19InsideTwelveTwoGroupa3a4607fde47N9

namespace E19InsideTwelveTwoGroupa3a4607fde47N10

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 111,
skip 383,
skip 40,
skip 383,
skip 383,
skip 40,
skip 40,
skip 40,
skip 341,
skip 111,
skip 111,
skip 111,
skip 168,
skip 168,
skip 40,
skip 40,
skip 40,
skip 40,
skip 40]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 578, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 578, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 578, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 578, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupa3a4607fde47N7.H3 := by
  intro m hm
  change m ∈ ([1282, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1282
  · exact verified1288

end E19InsideTwelveTwoGroupa3a4607fde47N10

namespace E19InsideTwelveTwoGroupa3a4607fde47N11

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 111,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 111,
skip 111,
skip 111,
skip 383,
skip 383,
skip 111,
skip 111,
skip 111,
skip 111,
skip 111]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 578, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 578, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 578, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 578, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 578, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupa3a4607fde47N7.H4 := by
  intro m hm
  change m ∈ ([1284, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1284
  · exact verified1296

end E19InsideTwelveTwoGroupa3a4607fde47N11

private theorem E19InsideTwelveTwoGroupa3a4607fde47N7.checked : E19InsideTwelveTwoGroupa3a4607fde47N0.H3 := E19InsideTwelveTwoGroupa3a4607fde47N7.main E19InsideTwelveTwoGroupa3a4607fde47N8.checked E19InsideTwelveTwoGroupa3a4607fde47N9.checked E19InsideTwelveTwoGroupa3a4607fde47N10.checked E19InsideTwelveTwoGroupa3a4607fde47N11.checked

namespace E19InsideTwelveTwoGroupa3a4607fde47N12

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree832 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 383,
skip 383,
skip 383,
skip 32,
skip 383,
skip 383,
skip 32,
skip 32,
skip 32,
skip 383,
skip 32,
skip 383,
skip 32,
skip 383,
skip 32,
skip 383,
skip 383,
skip 32,
skip 32]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified832 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 146, 832] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 2 [42, 146, 832] tree832 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupa3a4607fde47N0.H4 := by
  intro m hm
  change m ∈ ([832] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified832

end E19InsideTwelveTwoGroupa3a4607fde47N12

private theorem E19InsideTwelveTwoGroupa3a4607fde47N0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := E19InsideTwelveTwoGroupa3a4607fde47N0.main E19InsideTwelveTwoGroupa3a4607fde47N1.checked E19InsideTwelveTwoGroupa3a4607fde47N6.checked E19InsideTwelveTwoGroupa3a4607fde47N7.checked E19InsideTwelveTwoGroupa3a4607fde47N12.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := E19InsideTwelveTwoGroupa3a4607fde47N0.checked
