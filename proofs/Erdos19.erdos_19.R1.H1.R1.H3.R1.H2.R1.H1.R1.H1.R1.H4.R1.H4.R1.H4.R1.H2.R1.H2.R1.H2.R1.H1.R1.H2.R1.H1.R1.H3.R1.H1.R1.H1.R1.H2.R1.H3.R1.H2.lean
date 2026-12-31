import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup365851769fe1N0

private def H1 : Prop := ∀ m ∈ [800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([800, 1216, 1282, 770] : List Nat).all (fun m => (([800] : List Nat).contains m || (([1216] : List Nat).contains m || (([1282] : List Nat).contains m || ([770] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([800, 1216, 1282, 770] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup365851769fe1N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup365851769fe1N1

private def H1 : Prop := ∀ m ∈ [3088, 1282, 2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 800] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104, 1216, 3080], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 800] ++ [m])

private def H3 : Prop := ∀ m ∈ [1296, 1344, 1096, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 800] ++ [m])

private def H4 : Prop := ∀ m ∈ [3200, 3328, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 800] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1096, 1104, 1184, 1216, 1282, 1288, 1296, 1344, 2576, 3080, 3088, 3200, 3328] : List Nat).all (fun m => (([3088, 1282, 2576] : List Nat).contains m || (([1104, 1216, 3080] : List Nat).contains m || (([1296, 1344, 1096, 1288] : List Nat).contains m || ([3200, 3328, 1184] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup365851769fe1N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([800] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 580, 800] [1096, 1104, 1184, 1216, 1282, 1288, 1296, 1344, 2576, 3080, 3088, 3200, 3328] [8, 8, 8, 8, 8, 0, 0, 808, 808, 0, 0, 0, 808, 0, 0, 0, 384, 384, 384, 1568, 2144, 1842, 1568, 1568, 1846, 2002, 0, 1874, 0, 0, 1746, 1746, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup365851769fe1N1

namespace E19InsideTwelveTwoGroup365851769fe1N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44739203054978,[(23,0x680130407808ca8035102684134089a024d01228043210490414502221050c0a8505c20a20a15048a81804090e02810120)]),(24266836974596,[(22,0x3400d9007c201e081aa00f5003a10450232808b402c9401c822e404710478501c24261043048a8210c0c2604870145)]),(31596733834757,[(18,0x340059001c4016020a900d420aa024500a24107110b882544086180d0a0c8285c122a06170129)]),(9417624097932,[(16,0xc402e083301095002a402d022a501120238885c3002140b0906828341082028d0123)]),(571710223373,[(18,0x320138801c201d201a8811408494044840a40451403888544422211310888824c40a6140f012c)]),(38077043288850,[(2,0x242110425)]),(84166926512152,[(8,0xc400e082e900328008843c408e084d024c)]),(111214155533722,[(4,0x88814409610530142)]),(14590450285984,[(8,0xc205480862813108b88144241210510240)]),(81132780132644,[(2,0x288012807)]),(75025171171366,[(2,0x2220f0246)]),(75437645240617,[(2,0x2880d0909)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4831998140929,[(20,0xc8066102b04078107a4035101a82174086a0214a0162815110b884242816121708258285410aa0487014b)]),(68395895405954,[(20,0xe004e802308198203c0465102a809121009010c502221050c0a8505c20a20a15048a81804090e02810120)]),(33062929996804,[(18,0x3400d9007c201e081b02134208a045501325007208b8822c280e1205082182454108606130243)]),(111776534441350,[(16,0xd0006401702138089a102504125011208c90114502a2103104186044242e0a17048a)]),(103359614649608,[(15,0x7001b40119002a4005102a840f40869085c820e220b10498482c120e08430307)]),(65058696665866,[(7,0x700168111280394014822240570122)]),(571721134349,[(15,0x6402310038088a4035081a821140849081480b22807110a8844441220a15012a)]),(38724141997584,[(7,0x620268103404b904243026060f024a)]),(55346383651731,[(6,0x310158804a103c820609090142)]),(37006345521300,[(4,0xc40551002220b0c0a)]),(108968289019287,[(3,0x6202701050424)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44842332601730,[(26,0x380138808c101e02330111440aa104d042681134048a014ca022410520288a034420a208d0c0a8505c20a20a15048a81804090e02810120)]),(26611116770691,[(18,0x38001900cc4005100a808b40259404c822a4051140c8820c40aa121504828185c092a02830124)]),(41859023019012,[(22,0x380199007c201e081aa00f5003a104504328119404ca0164a00e411720218823c280e1205082182454108606130243)]),(31596784166405,[(17,0x19001c4016020a84154108a041d01228051280a9042c442e20430c0685064241a0a17048a)]),(19967408941574,[(13,0x19005c10360226900910818820c408a1217050b824540c1a048f014b)]),(68278589863176,[(10,0x3800d8208c041d201a8815208a8a014441608430247)]),(3496843229962,[(10,0x3080f8082a802ca006210910248603c109e04950122)]),(54521154569107,[(5,0x18804c202c281208470144)]),(80986743652500,[(6,0x310158400a800c80ae220b0142)]),(58575036240538,[(8,0xc20054016901120278881420a60a130127)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup365851769fe1N1.H1 := by
  intro m hm
  change m ∈ ([3088, 1282, 2576] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3088
  · exact verified1282
  · exact verified2576

end E19InsideTwelveTwoGroup365851769fe1N2

namespace E19InsideTwelveTwoGroup365851769fe1N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(105776004301315,[(19,0x700031001840ac105e082b01154045a012ca026420920288820c40aa121504828185c092e04950141)]),(50655250387972,[(23,0x6801b200f8406c201e081b020d5007a801d08228119404ca0164a00e4207208b8823c280a12070821824541086048b0143)]),(49188936656389,[(19,0x6801720038802c2016020a900d420aa041d0122805120838885c412a20430c0685064122a06170129)]),(37596099752466,[(12,0xc403e081b020b4809a10348422405111008503410960281012c)]),(90564553442195,[(19,0x70013200b8804c202d2012840f40249405482064047110b88444408e141509028411c0c1e02850122)]),(37006345521300,[(15,0x6202b04198084a800d021e808f280a9085c82064057140088424302a12030125)]),(77082528359831,[(14,0x3400b8105c0415080a280914028845c40a218130a098411410920607014c)]),(57896708103320,[(4,0x8a01c300604990128)]),(35494838020249,[(9,0x1c005c04152016804114088841c302a1059024a)]),(75883928597920,[(2,0x380150422)]),(49049366173993,[(2,0x22209024c)]),(65296728886699,[(2,0x2a0030303)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(75186123597057,[(19,0x6401304078107a10650202808540269400c8206280910808822440a6140b090b8412c142a0915014b)]),(44739303325058,[(25,0x1c009d0046203308198203c0465401a84134089a024d01228053210090414502221050a0b8480420a20a15048a81844090e02810120)]),(82541090083844,[(19,0x6401f100d8403c084d401ea0074208a04650132500721039045c411e140509038410c108606130143)]),(22800669648389,[(15,0x6800b20038082a10550422809140289042c442e2107102185064122a0617012a)]),(38155217607306,[(18,0x340078407c0836020a84154106a042ca00640571084882144092105704888213c0c2a04950122)]),(98426797732109,[(9,0x18801c105d0422420514098824440a60847012c)]),(2892755100434,[(9,0x18807c04250116405111008820c281a084b0140)]),(46549728592787,[(7,0x70013200b20238825c408e12050502)]),(55148212011156,[(11,0x7003340198400a800d02125015202b8a004441610470309)]),(93538217644570,[(3,0x640262205024c)]),(6226951919905,[(2,0x3800b042c)]),(63867515586989,[(2,0x3040f2025)]),(32657489232174,[(2,0x304091107)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(53535321241602,[(22,0x34019a008c405e080e88134209a080501268091402990804820a2811108286054282e1057082882854122a06010243)]),(35406781973891,[(21,0x1a009c4006082a88054045a012ca0264209208a901445032211910418816440aa121504828185c092a02830124)]),(71752532269316,[(22,0x3400d9007c20060426a00f5003a401508328099402c9401c822e4047104786014280e1205082182404108606130243)]),(49188248953861,[(19,0x6800b20038802c10654006900d420aa0844820e2803110b882542832104d050b8245409320257012a)]),(24215220487432,[(12,0xc200e081e900d440aa0124842e40571105881142802120b0505)]),(4716231133833,[(17,0x1900ac403e1007040f810ca4015100a821940429403484164049110c8605410860299012a)]),(18163896267789,[(8,0xc201d201a840d41089404442222053050a)]),(94919185218959,[(6,0x2a017420b9084c2806104b0144)]),(45802371434644,[(3,0x440a218150125)]),(105934711656982,[(3,0x6042e280d1089)]),(32183444157856,[(2,0x221170422)]),(31452046244137,[(2,0x302171024)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup365851769fe1N1.H2 := by
  intro m hm
  change m ∈ ([1104, 1216, 3080] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1104
  · exact verified1216
  · exact verified3080

end E19InsideTwelveTwoGroup365851769fe1N3

namespace E19InsideTwelveTwoGroup365851769fe1N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3376307409924,[(20,0xc803e201b08078109a10450232808b4043a0164840e411710478501424261043048a8210c0c26028b0143)]),(110761599866373,[(16,0xd0016400710054806a10550122805120858841c4086180d0a0c82824121206170129)]),(70940442243341,[(19,0x7002f10038403c105e042f01114806a103502125005210290164500e211310498814c281e0a15012c)]),(71709767673360,[(17,0x1a004c8036202708058206c045502068097280490154502a210b10258604c20a60a05024a)]),(81734083904403,[(11,0x70012900920819011c4222204709028411c1212060f0142)]),(107375022719124,[(15,0x6803310158084a2004a02a421720819015c50022109102886054240606130125)]),(77082494805399,[(6,0x3010528098a014422e0849014c)]),(6907001188505,[(10,0x3800b8102c04152016420320208a04441121815024a)]),(11285299552794,[(9,0x1a001a013ca02e410310458485c121204990142)]),(76163076306336,[(10,0x380158085a2035009a2813104284144108a04810144)]),(6631598668963,[(6,0x290150c0b8212c09160287012c)]),(37152315021604,[(2,0x302154400)]),(75574926970918,[(7,0x64013040d440090424281208510144)]),(90971107766952,[(2,0x340090421)]),(31457188520233,[(3,0x6080280430902)]),(97532603829675,[(2,0x3800d048c)]),(98673799041457,[(2,0x304150484)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(35407260123651,[(19,0x700031001840ac105e082b01154045a012ca026420920288820c40aa121504828185c092e04950141)]),(73744992867332,[(21,0x19007c4036100f0213420ca084d040e81194043a0164840e411710478501424261043050982454108606130143)]),(110761587811845,[(22,0x3400b9001c4016100b01054806a1055042281074048a0144820e2217104a8810c301a1419050b824540c2e0257012a)]),(36856200540429,[(17,0x1c00bc8046200708074806a103504225005210290164442a21130c018500c142a0847012c)]),(64073178383251,[(14,0x380094804a04450092501520819011c422220470c0a84814208e060f0142)]),(10617999474836,[(5,0x1a00cc0425011e21090901)]),(108417401791895,[(2,0x301050424)]),(33295260786841,[(14,0x340059002c083e020a900b280188454408218190c0a84164141e04950120)]),(40776691896858,[(2,0x222050829)]),(24246252394780,[(6,0x2810720828882c421608570249)]),(81201499609380,[(4,0xc0855040a40490248)]),(110624143055145,[(8,0xc101d200a810b208588424300a10430507)]),(38502925051180,[(2,0x340090147)]),(32657489232174,[(3,0x60812220f0421)]),(33138672969264,[(4,0xd004e080682050427)]),(26601999873204,[(2,0x304150127)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44739765091714,[(21,0x1c009d006680230407808ca8035202e8093404890804820a2811108286054282e1051050a81804090e02810120)]),(88183742759427,[(19,0x7000340158800c105e082a82094045a012ca026420920288a06441062055090a8185c092e04950141)]),(68245691470852,[(22,0x3800da006c803e100f02135003a104504268099402c9081c822e40471047850142426104305098210c0c2606070123)]),(57984358917637,[(19,0x6801720038802c2016020aa003420aa08450122805120838a00c442e2115104a86054281a104d012a)]),(24319649921288,[(18,0x3800da00ac2056081f01154806a103ca0024217208a90154441620490a0a84804141608430247)]),(2083337384973,[(12,0xc400d201a840d28088844c4222209310298600c142a0847012c)]),(48035740624400,[(5,0x18402a106480aa18130147)]),(73261507662610,[(6,0x3020b8084a404c80a2084b0140)]),(28338765497235,[(6,0x32009280a88444240a048d0142)]),(89782836545684,[(4,0xa800ca02a40571084)]),(58281862144670,[(6,0x3020728098a02c4092180b0246)]),(63540594088228,[(2,0x302091089)]),(40375926728742,[(2,0x320094800)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(61798834034050,[(19,0x700274019a008c2066080f0119440aa024500a6410520218a044302a1417082881844090e02810120)]),(66178469431811,[(22,0x340159000c401e08030201808aa20150412808340259404c8412411520298a06441062055090a824140c2e0497024a)]),(73744991818756,[(26,0x3800d9007c4036100f02138086a401d08328207404ca021d00b2500721039045c440e208f10438501424261207082282454108606130143)]),(49188277790213,[(17,0x1a002c800e200b01054806a1065082a809140288a00c442e141908268285c122a0257012a)]),(65067346907914,[(14,0x3800ba003c203e020a820d28019081c820e208510248603c109e04950122)]),(109093129463312,[(4,0xc2015202a204b0a0c)]),(55669321614098,[(7,0x5201e841320288880441060281012c)]),(28936050934675,[(7,0x70013080b20819011c440a208d0502)]),(1845528643732,[(10,0x34019820ca405510068403280a8882c40a218010901)]),(110714218390935,[(6,0x2900f210288144140e0499014c)]),(102564493664409,[(5,0x18202c083ca00618150507)]),(67371129787802,[(2,0x250170142)]),(109632530719135,[(4,0xc1064442e08510244)]),(4027631426471,[(2,0x320050c07)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup365851769fe1N1.H3 := by
  intro m hm
  change m ∈ ([1296, 1344, 1096, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified1344
  · exact verified1096
  · exact verified1288

end E19InsideTwelveTwoGroup365851769fe1N4

namespace E19InsideTwelveTwoGroup365851769fe1N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44739299948546,[(22,0x34011840cc101e020aa00d440aa0805022680934048a014c84024105140886054282e1057082882854122a06010243)]),(96979894501891,[(20,0xd0056082b010d4402a08250116804b280990824822a4053140c8820c40aa121504828185c092e04950141)]),(62848326020614,[(24,0xd00064027200b8206c084e022684094104a046501128045210b90464502a2103104186044281a1217082582454108a048f014b)]),(35756082312205,[(18,0x340059009c201d081a8059280890114500e2215108988444412620530a0784164142a0911012c)]),(108445787480850,[(8,0xc082e02128817404590144440218170425)]),(37556025966740,[(18,0x320118400c082e0232a0034400a043d011e501520819015c441620470c0a84854240606130125)]),(61891236987033,[(6,0x3040511048841c0c1a0495012a)]),(93748668290458,[(5,0x18400c10654016204b0142)]),(32165459113376,[(6,0x2a01744068845c10a608450302)]),(89928873154852,[(2,0x204910124)]),(67848303771950,[(2,0x250130421)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(88719668166018,[(23,0x6803340118203c0806023288134209a044d011e805320828a044420a208f0c0a8505c20a20a15048a81804090e02810120)]),(17815057302019,[(22,0x340158800c105e082b0115440aa08250116804b280990824822a4053140c8820c40aa121504828185c092e04950141)]),(71753337575684,[(24,0xd0036100f040d8109c0455200a8407404ca021ca00e4117202388454411e2087102386014280e1205082182454108606130243)]),(49188919879173,[(17,0x1a002c4016020a900d420aa0845020e809140289041c442e20430c0685064142e0915012a)]),(109049961585418,[(12,0xc203d101e820d28019015c5012210910248415c109e04950122)]),(33346534062735,[(14,0x30803820aa2045082a805728079084c808622030a018484c108604890144)]),(65112748761232,[(8,0xc404e100a8103280490154420614190907)]),(64465322369810,[(6,0x290132108901444402084b0140)]),(2062432649748,[(3,0x4a02a40570505)]),(29523645246613,[(5,0x148079084c500a21170826)]),(98624842801559,[(4,0xc404d021e42050424)]),(40982850196890,[(3,0x6100222050829)]),(100321041621407,[(2,0x242130c03)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(35407268512259,[(23,0x7000340158800c105e082b01154402a04350116804b280990824822a4051140c8820c40aa121504828185c092e04950141)]),(68247436301316,[(21,0x1a006c803e100f040d8109a801d02328099402c9405ca00e4207208b8823c24261207082182454108606130143)]),(85784919638280,[(17,0x1c006d0046081ea005440aa041d009a4217208390154442a210510248282c1086060f0247)]),(97650885275917,[(19,0x6402310038403c044504228109404594014840a28071089884444126209110298814420b2048b012c)]),(107794074241550,[(18,0x34007900cc402e080f02074104a0214a016410d140c8821440b21209082582824121a0857024a)]),(20215094231188,[(22,0x38019880ac2006083301095001a20050212808f280a9082c82064057110588214408e181509018411c120206130125)]),(13504051814553,[(10,0x340058107c0415041e21070c088483c141e04950120)]),(67371126117786,[(4,0xc20054016210b0142)]),(106847063255324,[(5,0x1810ac0405100a4043042b)]),(14301338391198,[(3,0x6400e180b0141)]),(26619310481823,[(3,0x6403282132021)]),(93021249607972,[(2,0x320074400)]),(93029839673641,[(2,0x280430c07)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 800, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 800, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 800, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup365851769fe1N1.H4 := by
  intro m hm
  change m ∈ ([3200, 3328, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3200
  · exact verified3328
  · exact verified1184

end E19InsideTwelveTwoGroup365851769fe1N5

private theorem E19InsideTwelveTwoGroup365851769fe1N1.checked : E19InsideTwelveTwoGroup365851769fe1N0.H1 := E19InsideTwelveTwoGroup365851769fe1N1.main E19InsideTwelveTwoGroup365851769fe1N2.checked E19InsideTwelveTwoGroup365851769fe1N3.checked E19InsideTwelveTwoGroup365851769fe1N4.checked E19InsideTwelveTwoGroup365851769fe1N5.checked

namespace E19InsideTwelveTwoGroup365851769fe1N6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 807,
skip 807,
finish [(29139256327298,[(19,0x700334011880bc2066080f01194209a023cc012440720218a034411a1057082882854122a06110243)]),(75736111813636,[(23,0x7001b400d9006c4036100f02134103a0165008e600f280b91044880e411711038823c408e1405082282454108606130123)]),(18562106579207,[(19,0x700134017900cc1046023284114049a014cc0125017220b9015c502a104f048481244091202810124)]),(71495563477256,[(19,0x7001b4015840ac103e022a809340269085c822a40551207888544092140108248282c120e08430247)]),(64002330794634,[(11,0x6101f020d8082a102d041a5003120a88124109e04950122)]),(9915439362317,[(21,0x1c00bc400e100f01114206a0844c00a5011220290814820a281312088885441162053090a8285412220851014a)]),(6639410514446,[(9,0x1900cc081d010a4209140b8505424120a09024a)]),(17736162591506,[(5,0x18105901444402140d0140)]),(3735574071828,[(5,0x1820ca010c80ae12150901)]),(85425450952087,[(2,0x2820f2021)]),(109214588249115,[(2,0x340050901)]),(106883751649695,[(2,0x304194109)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(99714792439170,[(25,0x1c009d0046203308198203c0465082681134047a014cc012440721008a044480e208f0a0b8480420a20a15048a81844090e02810120)]),(5369039592452,[(24,0xd0036401f08078206c084d082281194045a021d008e6017280b91044880e411712088821c408e1205082182454108606130145)]),(71159733411344,[(19,0x7001b40099006c404e100b0115420ca025ca0264209208490154500a141909078414c140a04950127)]),(82283841291155,[(20,0xe0026202a840f4088a0124a006440920238905c422e208d102385054240a10470502824240c1e02850122)]),(109265068018196,[(8,0xc20060833011940419085c80ae21091021)]),(90421368732182,[(8,0xe003e202f0217202a8a0342806084b0241)]),(14960087836055,[(7,0x6020a420514028845c10920607024c)]),(14580612424218,[(4,0xd000c4212204b024c)]),(36515007480223,[(2,0x302131080)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(77248566157825,[(20,0xc8066102b04078107a085d02028085402698024a00644032081901645012210110298412c142a0499014b)]),(37955348315266,[(19,0x700334011880bc2066080f01194089a023c880e4043140688234240210570828828540c0204870120)]),(63993673751178,[(18,0x340078106c0415041a810b30039400c880e41111084882144092105704888213c0c2a04810122)]),(20932093840782,[(19,0x64033100b8407c081d021e440120868a0644412210d104788164282a12090825828240c1e04950144)]),(790990792208,[(16,0xe00368013200d8809c0455042a8097402398024a0124055104885064242a060f0127)]),(38896323840532,[(12,0xe006700070419808ca020d0086501520819015c442220430145)]),(20052628738582,[(16,0xe003e802b2017880bc201e081a8101402690854501a22090a01848342096084b0241)]),(109711321608345,[(6,0x3800b820288824420e140d0483)]),(23170547212826,[(7,0x6800720138800a0245009e0909014a)]),(107396819069212,[(5,0x140469010c241e0905042b)]),(45120812584099,[(5,0x18087a0244840221051021)]),(94125328374057,[(2,0x24211104c)]),(32111326432683,[(2,0x208490143)]),(49592984601153,[(2,0x2420b0487)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 1567,
skip 1351,
skip 1567,
skip 1567,
finish [(90731906448514,[(21,0x1c00cd0046202f0819808ca804d08268113404898024880e4043140688234240210570828828540c0204870120)]),(102125198808068,[(18,0x3400d8403c084e022aa00742089803ca02e4407208b88454411e1405082182454108606130123)]),(28809100335754,[(15,0x6101f020d8082a102d041a810b30049400c410a2057082b82444109e060d024a)]),(111620266406157,[(19,0x620070807810ac0445081a8211408498014a00a440521028a04c4222209110288503c20b20a15014a)]),(35975362879632,[(16,0xc404e100b0115410ba0855012e804728049015450162103104885064242a060f0248)]),(35328348644114,[(19,0x68023100f840bc08560416840d4045a014cc022440b21089042c80a222010a068245c10ae084b0140)]),(57904780913813,[(11,0x70012820d21099044c821a280510838500c120a0845014c)]),(83323040178329,[(4,0xe002e800a50031020)]),(84742124622362,[(11,0x6800682054048a013ca02e410311028812c20a60a13024a)]),(28231982098716,[(7,0x602028105110a8483c240a0905042b)]),(54107059364255,[(5,0x150059084c4096120f0244)]),(67087835609888,[(4,0xa8014820a12090144)]),(61752557558049,[(2,0x3800b1104)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1845,
skip 1777,
skip 1778,
skip 1745,
skip 1873,
skip 1877,
skip 2009,
finish [(44189455595522,[(23,0x680131017840cc101e0232a00d4209a044d01268091402998024880e420114088901c20ae1051050a824540c0204870121)]),(103576964268547,[(22,0x340018800c2056022a81154045a012cc026501322099082480a62219104188154282e121508288241410a204970141)]),(22961166916612,[(18,0x3200f8403c1035400e8411408ca022d00b2501722039045c4822208f082182454108606130145)]),(107974205971082,[(15,0x6800f080f8082a102d0216500322038842440921057042781854092a02810122)]),(6067124777997,[(13,0x19009c105d081a50052102901145026241110298503c14220295012c)]),(27179270383120,[(6,0x30805808aa1065022e280b0907)]),(35328264758034,[(8,0xc403e0816840d2085901444402140d0305)]),(30100239207060,[(13,0x1880ac10654006808f210b9040c808e280110848504c242a12030505)]),(111337635645978,[(5,0x190099044c409604990122)]),(99150406461724,[(2,0x2240b0902)]),(57734193697438,[(5,0x110468812424060a0b012b)]),(98087658627487,[(4,0xc806500a221010907)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1367,
finish [(106384768656641,[(22,0x340038203c083d042e81014042a0134a03244032081901645012210110448814c2832104b050a8245410b20499014b)]),(22213070259587,[(22,0x340018800c205604130115420ba04550116804b30099404c88264051140c8820c40aa1417090a824140c2e02830124)]),(68391753816714,[(13,0x18082a102d041a600728019044442122049082b8213c0c2a04950122)]),(14863216227341,[(22,0x340058403c105d081a82114084a0164c00a5005220790814808a281312088885440a61215082c8285412220295012c)]),(61716543824658,[(11,0x6041701094045908448216240711008820c281a09170425)]),(38062857716627,[(7,0x6202b080120818905c422e12050502)]),(3711951751700,[(6,0x31015808ca082c442212030505)]),(108013558960278,[(4,0xc405c842a120d0425)]),(40968891491738,[(7,0x62003080141029081448262205024c)]),(28781737781532,[(3,0x4808612050249)]),(54107193516447,[(2,0x242131080)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 580, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 580, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup365851769fe1N0.H2 := by
  intro m hm
  change m ∈ ([1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1216

end E19InsideTwelveTwoGroup365851769fe1N6

namespace E19InsideTwelveTwoGroup365851769fe1N7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 807,
finish [(97053535920641,[(48,0xc083c80b30101202ca403480b2880d202ca085c80b2810d202ca021480b3020f140ac0404502a4419140a90164502b2019050ac0404142a900d050aa0434142a8085050a98024142a4419050a90164142a2409050ac806410ab020f042ac040410aa900d042aa085c10aa810d042aa021410aa6009042a9106410aa2409042a8885c10aa2109042ac8064090f08150243c083c090f01010243a4034090e880d0243a085c090e810d024398024090e405902438a054090e2217024388424090e104b024382854090e08550243),(10,0xc2054c013020f3004c0404c012880d3004c20548833020f220cc04048832900d220ca203488330815202c)]),(88138251087366,[(48,0x90404502b40010c08c802c302302130c08a1024302282090c08a0464302280890c0891004302242170c089040430234001048ac802c122b0213048aa1024122a8209048aa0224122a5011048a91004122a4217048a8885c122b40010422a1024108a501104229085c108a410104228820c108b4001024794044091e4217024790404091e181102478485c091e09150247d000404af200b012ba102404ae8119012ba022404ae5011012b9100404ae4101012b8a05404ae2103012b8820c04ae1811012b8245404ae048f012b),(13,0x3200b2808c084ca02284092808c802c8803200b210ba1024842f200b2080c084c820284092080a082482034001140a94044502a4217140a)]),(94033136156936,[(30,0xe0034c00b800d210ba4004842e8815210be0034822a9001208ae003480ab800d0505d005c141641150505e0034120e9001048398014120e405504838903c120f800d0421e00340c1740170305a40040c1688150305a04340c1660050305904540c16405503058a0140c16210503058824c0c16090703058210c0c17800d0247)]),(88304990401549,[(13,0x380172808c201ca02301092808e005c880b08072102c0424840a840d2022e005c04ab0807012ac042404aa900d012a9804c04aa240f012a)]),(100426361963411,[(12,0xc202c8207200b2023e0024300301110c009011c3002840f05029400c140b200b0307c202c0c1f011103079400c0c1e18010307)]),(2863134719383,[(1,0x280990303)]),(42091354136729,[(2,0xa2044a00688110120)]),(45909729721760,[(3,0x2880d20859805c301e24170c07)])] [(0,[(21,0x0)]),(808,[]),(0,[(24,0x0)]),(0,[(20,0x328000000)]),(0,[(20,0x328)]),(0,[(18,0x328328328)]),(0,[(17,0x328328328)]),(808,[]),(808,[]),(0,[(18,0x328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[(14,0x328000000000328328328328328000000000000000)]),(0,[(11,0x0)]),(0,[(9,0x328)]),(0,[(9,0x328328)]),(0,[(10,0x328328328)]),(0,[(10,0x328328328)]),(0,[(10,0x328000328328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[]),(0,[]),(0,[]),(808,[]),(0,[]),(808,[])],
skip 2145,
skip 807,
skip 807,
skip 807,
finish [(17888698720769,[(48,0xc083c301682170c05a0434301680850c0598024301644190c0590164301624090c05d0064142b100b050ac101c142a900d050aa0434142a8085050a98024142a4419050a90164142a2409050ad006410ab100b042ac101c10ab020f042aa403410aa8217042aa043410aa8085042a9802410aa4419042a8902410aa2217042a8842410aa2099042ad0064090f100b0243c083c090e900d0243a2034090e82170243a0434090e6009024390164090e2217024388424090e180b02438485c090e104b024382854090e08550243),(18,0xc402cc01304073004c083cc012880d3004c402c8833020f220ca40348832880d220cc402c80b30407202cc083c80b2900d202ca203480b28217202ca043480b28085202cd0064301704070c05)]),(59549740804230,[(48,0xc044c842e8409210bc084c82328409208ca0824823301130c08a1024302242170c0890464302340010a06c084c281b01130a0698004281a42170a0690464281b4001048ac084c122a8409048aa0824122a8089048a98004122a5011048a9085c122a2217048a85034122b01130422a1024108a501104229085c108a4119042285034108b0113024794044091e4217024790464091e09150247d000404af0113012ba102404ae8089012b9800404ae5011012b9046404ae2103012b8604404ae140d012b8245404ae048f012b),(4,0xc044cc00302132808c044ca02284092808)]),(52782080820488,[(39,0x38011300be0044881f8011210bc4004842f040f210ba4034842e8815210be0044822b1001208ac103c822a900d208aa2054822f8011202ba103c80ae40570a00e00441416840f050590454141614010505e0044120f10010483c103c120e900d04839103c120e405704838903c120f80110421e00440c1f10010307a40340c1e88150307a04340c1e60170307904540c1e405703078824c0c1e090703078210c0c1f80110247)]),(17614151463949,[(11,0x3800d2802a2034a00a5005050ae003404ab1003012aa403404aa880d012aa042404aa4405012a8904404aa2093012a)]),(36876774153614,[(3,0x3010f2200a02140c1e210d0307)]),(99197282048144,[(3,0x304192804e0034302704190127)]),(88924111293844,[(2,0xc0424808f01090505)]),(20558669980055,[(2,0xd002c0c0f01170303)]),(66830365434009,[(2,0x9400c0c1a18150306)])] [(0,[(21,0x0)]),(808,[]),(0,[(22,0x0)]),(0,[(18,0x328000000)]),(0,[(22,0x328)]),(0,[(20,0x328000328328)]),(0,[(19,0x328328000328)]),(808,[]),(808,[]),(0,[(15,0x328000000000328328328328000000000000328328328)]),(0,[(18,0x328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[(11,0x0)]),(0,[(9,0x328)]),(0,[(9,0x328328)]),(0,[(9,0x328328328)]),(0,[(9,0x328328328)]),(0,[(11,0x328000328328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[]),(0,[]),(0,[]),(808,[]),(0,[]),(808,[])],
skip 2001,
finish [(88257442886145,[(48,0x904040c324053030c8a0540c322109030c8412c0c320855030ce0034090f20190243a4034090e880d0243a085c090e6009024390404090e405302438a054090e2217024388424090e121702438412c090e0a19024382464090e08550243e0034052f2019014bc101c052e900d014ba2034052e6009014b91064052e4101014b9014c052e2815014b89024052e2109014b8412c052e0919014b82154052f800d012cc101c04b2900d012ca203404b28085012c9802404b24101012c8a05404b22409012c8842404b20487012c),(48,0xa085c209680850825980242096441908259040420962815082589024209622170825884242097800d050cc101c1432900d050ca021414326009050c9040414324053050c8902414322109050c8412c1433800d048cc101c1232900d048ca085c12328085048c9802412324053048c8902412322217048c8485c1232104b048ce003410ab2019042ac101c10aa900d042aa085c10aa8085042a9802410aa4419042a9040410aa2409042a8885c10aa2109042a8485c10ab800d030ca40340c32880d030ca02140c326009030c),(48,0xa021480a7800d140ac101c502a900d140aa085c502a8085140a91064502a4101140a9014c502b800d1204a40344812880d1204a085c48128085120490404481240531204e0034442f0407110ba4034442e880d110ba0214442e4419110b90404442e4053110be0034421304071084a40344212880d1084a085c42128085108491064421240531084e0034242f2019090bc101c242e880d090ba0214242e6009090b91064242e4101090b9014c242e2815090b89024242e2109090be0034209720190825c101c2096880d0825),(32,0xc8065201b04074806c8065101b04074406c8065042f0407410bc8065010b04074042e0034c01304073004a4034c012880d3004a085cc01280853004e00348832900d220ca203488328217220ca02148833800d2080c8064820304072080a40348202880d2080a085c820280852080e003480a720192029c101c80a6900d2029a203480a682172029)]),(37117379124740,[(48,0xa0454880f0807208ba1044822f08072021a1044808681152021c201c482281151208c201c4117040d1045a1044411682191045a04544116440710459045c411640431045c803c300b040d0c02a1044300a82190c02a0454300a600f0c029101c300a41170c029010c300a24110c028822c300b08070902a1044240a811509028822c240b08070821a10442086811508218822c2087200f048aa1044122a4407048a8822c122a84110421a04541086208b0421c803c0c2708070309a04540c26208b0309860140c2609150309),(10,0xc803d082308074208c201d0433200f408ac201d022b040d408ac201cc01e84113007a0454c01f200f2203)]),(59549743950342,[(48,0xc044d041301133000c802ca02301132808a1024a02282092808c044c442e8409110b94044442e8409108194044420701131041a4024410650111041c044c302222170c088840c3023200b0a06c044c281a82090a0698004281a41190a068885c281a21030a068820c281b0113090bc044c20965011048a85034122b0113042294044108a140d0422c044c091e5011024786044091f0113014ba1024052e5011014b86044052e140d014bc802c048b01130122a1024048a501101228820c048a1811012285034048a09150122),(2,0xc044d201301134204)]),(58829394772360,[(22,0xc0454881f01151402a103c500a810d1402c0454481e810d110ae0044412688151049e0044280288150a00a0434280240550a008a014280320050505c04541416840f0505a04341416440f05058824c141614010505c04540c1e810d0247)]),(82163751454985,[(14,0xc200d200b01114402e003ca01b08032806a2014a01a81052806940344827800f0c0ac200c282708030249c200c05328105014cc200c04aa8105012a)]),(17924593918347,[(2,0xc203d010a80850c00)]),(30057617785107,[(17,0x310154207c40550433040f2801c40548813080b2204c405482071015120bc4054422f080b108bc4054412f101505029400c140b10150484c40540c1e50030307c4054091b10150144)]),(23355009813014,[(1,0x250111406)]),(21007358797207,[(6,0xc404d021f1013404cc404c808710131402c404c109310130123)]),(112460100677785,[(1,0x2440d0120)]),(79758846594075,[(6,0xc4065100f01074040c4064c00b10191103c205c440e80810a03)]),(28335394632864,[(1,0x3010b2021)]),(82862193029800,[(1,0x280852805)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1745,
skip 651,
skip 651,
skip 807,
skip 807,
skip 807,
skip 807,
skip 651]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 1282] tree1282 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup365851769fe1N0.H3 := by
  intro m hm
  change m ∈ ([1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1282

end E19InsideTwelveTwoGroup365851769fe1N7

namespace E19InsideTwelveTwoGroup365851769fe1N8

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
skip 373,
skip 1109,
skip 259,
skip 373,
skip 373,
skip 373,
skip 259,
skip 373,
skip 373,
skip 373,
skip 373,
skip 383,
skip 383,
skip 383,
skip 799,
finish [(107832453374336,[(48,0xc045500a78013220bc202c882f0115220ba803c882e9013220ba024c882e8053220be004c8423080b2108c0454842280532108e004c8223080b2088a014c822380130c06d0054301b01150c06a803c301a80930c06a014c301a44170c0690844301a41110c06e004c0c0f40150303c202c0c0f01150303a803c0c0e90130303a024c0c0e80530303904440c0e210f0303860340c0f80130244d00540913080b0244c04540912a00f0244a404c091280530244908440912411102448881c0912210f024486034091212170244),(2,0xd005500a7080b4029)]),(41498949747459,[(48,0xc0455100b20154025c8054882688052209a2014821b8001140cd000450330115140ca012c50324413140c90434503320150c0389064300f80010482d0004120b20150482a022c120a804b04829404c120a4413048289064120b2015030ba20140c2e5013030b8a0640c2e2083030b824140c2f2015024ba2014092e5013024b8a064092e0905024be0004049340010124c8054049301150124a20140492808b01249404c04924413012490434049228190124890640492211501248820c04921807012482414049204970124),(2,0xd0005100b20154402)]),(93084845452806,[(48,0xc802d081302134204c044d081340014104c044d04134001408cc084d023302134024a1024842e8119210bc084c82328409208ca082482330213140aa1024502a8209140aa0464502a4217140ac084c302284090c08a0824302281190c08c084c122a8409048aa0824122a4217048a8885c122b40010422c802c108b02130422c044c108a84090422a0824108a81190422a0224108a501104229085c108a411904228885c108a210304228820c108b02130247a0824091e811902478412c091e08450247a102404ae8119012b),(1,0x340014204)]),(99511323755784,[(11,0x3020b440ac082c881e810d2207a2054842e900d0483e00341086900d04219103c1086240f0421a04340c1e08430307)]),(30114767248010,[(7,0x3080f4205c203d041b080f4085a802c1222a00b0427c203c048aa00b0122)]),(55577028205070,[(10,0xa080c880380030504c80641412a0030504a400c1412810f0504910041412410d05048905414120a09024a)]),(14583831290394,[(2,0xa013c142650170509)]),(50222212557084,[(3,0x30101050ba1034142e808d050b)]),(101267586980132,[(1,0x3400f0504)]),(84890400984491,[(1,0x290170123)])] [(0,[(21,0x0)]),(800,[]),(0,[(24,0x0)]),(0,[(20,0x320000000)]),(0,[(20,0x320)]),(0,[(18,0x320320320)]),(0,[(17,0x320320320)]),(800,[]),(800,[]),(0,[(18,0x320320320)]),(800,[]),(800,[]),(800,[]),(800,[]),(0,[(14,0x320000000000320000320000000000)]),(0,[(11,0x320000000320320000000000320000)]),(0,[(11,0x320000000320320000000000320000)]),(0,[(12,0x0)]),(800,[]),(0,[(5,0x0)]),(800,[]),(0,[(4,0x320000000)]),(0,[(4,0x320000000)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(800,[]),(0,[]),(0,[])],
skip 2145,
skip 799,
skip 799,
skip 799,
skip 373,
skip 1203,
finish [(91555952996865,[(48,0xa0214880f800d208cc101c8232880d208ce0034502b0407140a9101c502a4119140ae0034120320190480c101c1202900d0480a0214120244070480890241203800d042ac806410ab0407042aa403410aa8085042a9101c10aa4119042a8902410aa2101042ae0034090f20190243a4034090e880d024390464090e2815024388404090e121702438412c090e0901024382154090f800d012bc806404af0407012ba403404ae880d012ba021404ae4407012b9046404ae2815012b8902404ae2101012b8240404ae0487012b),(6,0xc8065101b04074406e0034880f20192203a4034880e880d2203)]),(32668497052931,[(27,0x310014402c8065009710014025c105d009710012209a012c8826804b140cc4004120a804b04829404c120b8001030bc80640c2f1001030ba20140c2e808b030ba012c0c2e5013030b8a0640c2e2115030b8820c0c2e0905030bc4004092e804b024b9404c092f100101249404c049220830124)]),(39658791802372,[(34,0xc803d082308074208c201d0433040d410cc201d0233040d408ca803c880e82192203a0464880f0807208ba1044822e8219208bc201c280a82190a02a0464280a41170a02a801c122a8411048aa0864122a1405048aa801c108684110421a08641086811904218822c108614050421c201c0922a0070248a0864092281190248a803c048e84110123a0464048e14050123)]),(57900476508678,[(19,0x301134204c044d0413200b0c08c044c3022a0090c08a1024302282090c08a0464302241190c08c044c281a2217048ac044c108a501104228885c108b011302478885c091e18110247c044c048a18110122)]),(64430030730504,[(21,0x30107440ac041d009b0107220ba0134822b01071402a103c500b800d0a0aa0134282a28050a0ae0034141720050505c041c1416900d0505a103c1416804d050594004141644170505904541416240f05058505414160a0b0247)]),(3496841649034,[(9,0x2820d1404e002c301f04150c079101c301f04150507a802c141f01050306a802c0c1a180f0306)]),(23971907871115,[(12,0xc203d008b080f2205a0414503280850c00a0114300224050c00c203c0c1690090305a04140c1641030305821040c17080f012a)]),(46222589435278,[(2,0xc401c1412810f0504)]),(28760176216212,[(1,0x310150420)]),(55090307700119,[(1,0x310134202)]),(100726421068073,[(2,0xa2034280a808d0507)])] [(0,[(23,0x0)]),(800,[]),(0,[(22,0x0)]),(0,[(20,0x320000000)]),(0,[(20,0x320)]),(0,[(18,0x320000320320)]),(0,[(19,0x320320000320)]),(800,[]),(800,[]),(0,[(15,0x320000000320000000000320000000000320320320)]),(0,[(16,0x320320320)]),(800,[]),(800,[]),(800,[]),(800,[]),(0,[(13,0x320000000320000000000320000320000000)]),(0,[(12,0x320320000000320320000000000320000)]),(0,[(12,0x0)]),(800,[]),(0,[(5,0x0)]),(800,[]),(0,[(4,0x320320000000)]),(0,[(5,0x320320000000000)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(800,[]),(800,[]),(0,[])],
skip 373,
skip 373,
skip 373,
finish [(18976376692228,[(22,0xc201c8427040d2109a04648427040d208bd0034122b200f048ac1034122a8411048a9101c122a4213048a89044122b400d0245c803c091708070245a801c0916811902459084c0916411702458484c09161043024582454091608430245)]),(64326951863560,[(22,0xc041c842f01070a00a0434280242170a009041c280228050a00c8014140701070501a40341406810d05019041c1406240f0501850041406900d048388854120e14010483c041c091e900d0247a200c091e2805024788854091e0a030247)]),(109049957915530,[(22,0xc0414301e50030487d001c0c1b01050306a802c0c1a500303068a0240c1a210903068603c0c1a090f03069400c092a2109024a8603c092b40070122a802c048a500301229101c048a2809012288424048a180f01228243c048a04950122)]),(15464879330444,[(18,0xc1064300241110c0089014300340090a05d0024141b100b0506c1064141a84190506c8014048f100b0123c1064048f01090123a1064048e81150123a0254048e4111012389014048e140b0123)]),(99546755901966,[(6,0xc203c282b100b0486c80640c1f100b0307904340c1f100b024a)]),(92729688306579,[(3,0x308010307c2004048a20970122)]),(56191832597911,[(1,0x2810f0303)]),(84167866036248,[(2,0xa400c0c2a90030128)]),(13005607384480,[(2,0xa20340c0a880d0124)]),(74338133612841,[(1,0x242130c0b)])] [(0,[(23,0x0)]),(800,[]),(0,[(22,0x176000000000000000000000000000000000000)]),(0,[(20,0x176176000000000000176000320000456)]),(1110,[]),(0,[(18,0x176000000176176000000000000000176000320176)]),(0,[(19,0x176000000000176176176456000000320176000176)]),(374,[]),(800,[]),(0,[(15,0x320000000176176000176176000000000320320176)]),(0,[(16,0x176176000000176176176176176176000000000320320176)]),(374,[]),(800,[]),(800,[]),(800,[]),(374,[]),(0,[(10,0x176176456000176176176176176176)]),(0,[(12,0x320320000000000176176176176000176176)]),(374,[]),(374,[]),(374,[]),(374,[]),(374,[]),(374,[]),(374,[]),(374,[]),(374,[]),(0,[]),(0,[]),(1110,[]),(374,[]),(374,[]),(374,[])],
skip 373,
skip 373,
skip 373,
skip 373]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 770] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 770] tree770 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup365851769fe1N0.H4 := by
  intro m hm
  change m ∈ ([770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified770

end E19InsideTwelveTwoGroup365851769fe1N8

private theorem E19InsideTwelveTwoGroup365851769fe1N0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := E19InsideTwelveTwoGroup365851769fe1N0.main E19InsideTwelveTwoGroup365851769fe1N1.checked E19InsideTwelveTwoGroup365851769fe1N6.checked E19InsideTwelveTwoGroup365851769fe1N7.checked E19InsideTwelveTwoGroup365851769fe1N8.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := E19InsideTwelveTwoGroup365851769fe1N0.checked
