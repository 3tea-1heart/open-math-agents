import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup323854f14fbaN0

private def H1 : Prop := ∀ m ∈ [776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [2336, 2208, 2368, 2816, 3080, 3088, 3200, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 1104, 1296, 2336, 2208, 2368, 2816, 3080, 3088, 3200, 3328] : List Nat).all (fun m => (([776] : List Nat).contains m || (([1104] : List Nat).contains m || (([1296] : List Nat).contains m || ([2336, 2208, 2368, 2816, 3080, 3088, 3200, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([776, 1104, 1296, 2336, 2208, 2368, 2816, 3080, 3088, 3200, 3328] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup323854f14fbaN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup323854f14fbaN1

private def H1 : Prop := ∀ m ∈ [3088, 1344, 1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 776] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104, 1216, 2336], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 776] ++ [m])

private def H3 : Prop := ∀ m ∈ [1296, 1312, 2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 776] ++ [m])

private def H4 : Prop := ∀ m ∈ [3328, 1184, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 776] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1096, 1104, 1184, 1216, 1282, 1296, 1312, 1344, 2336, 2576, 3088, 3328] : List Nat).all (fun m => (([3088, 1344, 1096] : List Nat).contains m || (([1104, 1216, 2336] : List Nat).contains m || (([1296, 1312, 2576] : List Nat).contains m || ([3328, 1184, 1282] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup323854f14fbaN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([776] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 580, 776] [1096, 1104, 1184, 1216, 1282, 1296, 1312, 1344, 2336, 2576, 3088, 3328] [8, 8, 8, 8, 8, 0, 0, 264, 808, 0, 0, 0, 808, 0, 0, 0, 384, 384, 384, 1568, 1664, 1666, 1568, 0, 2214, 0, 1746, 1696, 1608, 0, 1746, 1746, 1704, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup323854f14fbaN1

namespace E19InsideTwelveTwoGroup323854f14fbaN2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(22067811097604,[(19,0x6801b200d8806c201e081aa00f5003a10450232808b402c9101c411e1213082382454108606130145)]),(106290443012874,[(19,0x6800f080f8082a802ca00a440721038a024482a220d10428812420ae0911042781834092a02810122)]),(103068008554763,[(16,0xd000e4033010f4804a041d020a808721028a064480a204d0c00821040c16048b012a)]),(14365426422924,[(20,0xd0026400b100b820cc0425400a900b404a94044842e404712028885c3002140b0906828341082028d0123)]),(5521660032013,[(21,0x1a002c804e200708074806a2045081a8109280891014840a404514038822c40a6140f090a8284412220295012c)]),(98998384200206,[(8,0xc402e082a2817102c8482420960a09024a)]),(38626799641362,[(11,0x60216840d40299403c841640511203888044106140d0305)]),(59490350704023,[(4,0xa014480862805024c)]),(111351594551834,[(2,0x2804f0509)]),(4441866505243,[(11,0x6020e88114403a10450092440b12098881c410218170821)]),(14577565414816,[(4,0xc1055101a06050240)]),(85324668410148,[(2,0x288012807)]),(83907163216934,[(2,0x281151107)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(66193535370627,[(22,0x38001a000c4006102b0209808aa042d0116804b28099104c80a6241711048820c40aa12150504824140c2e02830124)]),(111895462848005,[(20,0xd002e400710058402c0415201a84154108a041d00a2440b20298810c301a1419050b824540c2e0257012a)]),(88846552865418,[(19,0x6800f20138407c0836020a840b408594014880e220d10428812420ae090f042781854092a028d0122)]),(14317772157965,[(18,0x310038403c105d201a840d4108a0424a00a420520228904441162053090a8285412120295012c)]),(46221817678350,[(11,0x6400f100b8103a0214482a208f0a0a8482420960a09024a)]),(75402740642961,[(8,0xc0815040a804920248600c2092084d0243)]),(64622934721427,[(7,0x700122417104686054282a10470142)]),(11958700230804,[(6,0x304198084a023c442218150901)]),(85878587827607,[(7,0x64017100b404c90814240e0849024c)]),(27797702647961,[(8,0xe002e041f010748059083c302a1419082c)]),(40972126085658,[(7,0x700029011410889064440a1419024c)]),(13562225363995,[(3,0x4482614070424)]),(45363849006496,[(6,0x38015820aa0134841210510422)]),(22598142198947,[(2,0x290150425)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(40982061005313,[(17,0x1c007c8066102b0407480ca0134a0064403210c8902440a6181508258285410aa0487014c)]),(92566748498435,[(17,0x18803c105e040282094041a012ca026441321049014c50322417104188154242a0617024b)]),(66046665593860,[(19,0x7001b400d9006c4036100f02135003a104504268099402c8823c280a121308228284c108606130123)]),(19921620187400,[(14,0x3800d9008c2056081e900d4207a0134a002440f210b8882c282a08430247)]),(1998733784077,[(14,0x340058403a400d081a821128089103c808a241110458814c3006140f012c)]),(46221826066958,[(6,0x28403140b88164282a12090825)]),(31577291775504,[(13,0x1a004c201540169015404b9402488324209202a8a02c302604950127)]),(9913215633681,[(5,0x1900bc104c80920a050124)]),(18388955841042,[(8,0xc403e041690134045901444402140d0140)]),(38284064555923,[(5,0x19004a4065081e060f0142)]),(55629927696532,[(8,0xe00668033041950018a004442218150145)]),(37215226532374,[(2,0x3800f202a)]),(5787753996826,[(2,0x222050829)]),(53882607674014,[(2,0x302070c05)]),(92368013036960,[(2,0x2180f0302)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup323854f14fbaN1.H1 := by
  intro m hm
  change m ∈ ([3088, 1344, 1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3088
  · exact verified1344
  · exact verified1096

end E19InsideTwelveTwoGroup323854f14fbaN2

namespace E19InsideTwelveTwoGroup323854f14fbaN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(110174000481667,[(21,0x1c000d0006200308158104c04550216808b40259404c8826421320298905c41062055090a824140c2e02830124)]),(48456090196996,[(19,0x6801b200d8806c201e041aa00f5003a104502328099402c9101c411e1205082382454108606130245)]),(54856750760199,[(22,0x38009a00bc8066082301195009a10450226809340299405c882e421720278a05448221805090182424091202830124)]),(88698256968458,[(17,0x1c005d001e101f010528029101c840e2809120a888344092105704888213c0c1a04950122)]),(72781903473166,[(17,0x1900cc402e101f02074805a040d01064401140b89054411e20590c05850542412060f024a)]),(110742152005136,[(8,0xd0026022a901540239082480aa14190127)]),(98217743239441,[(3,0x6082610490426)]),(35946832310802,[(12,0xc403e081a90134206a022d00a64051110085034122e084b0140)]),(91114309780371,[(7,0x70012a00942078811c282a10470142)]),(37967747107348,[(5,0x1820ca043c442220510c0a)]),(74997914444191,[(2,0x304191045)]),(65303171239339,[(2,0x301154806)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(76010740540673,[(19,0x6401304078107a802508328101404ca0134a0064403202c8814c2832121708258285410b20499014b)]),(83640462253060,[(20,0xd0036401b100d8403c10360426a00f5003a104502328099402c9405c880e208f09028411c122a08430309)]),(15514690978055,[(19,0x700134017840cc10454026841140499405c882e4217202b8904440aa104f048582424091202830124)]),(35956194351754,[(20,0xd001e101f020d8089c04154016840b4106a042ca00a4407120a882144092105704888213c0c2a04950122)]),(98427200418829,[(21,0x1a002c400e100e840d4108a0424a00a440f2102901145026241110458814c281e1059050a82444108e0295012c)]),(107794460346894,[(9,0x18805c081d010a2817120a850542412060f024a)]),(13985130849808,[(7,0x6022a809740238a02c483214190907)]),(19018547867921,[(12,0xe0056403320178209c0455042e40491406821340c0a04970124)]),(693732369170,[(14,0x3100f8084a10350116805328079102c84224051110085034122e084b0140)]),(47099484930963,[(4,0xe0024412e14150502)]),(55939156953236,[(9,0x1c00cc200608330109408488844240610470505)]),(57218424638491,[(4,0xd0016402642151103)]),(14095446278307,[(2,0x222030245)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(13416977237379,[(21,0x1c000d0006200308058104c0455100a810b4045a012ca026441320298a01441322055090a824140c2e02830124)]),(101231842989060,[(18,0x3400d8806c201e042701155007a801d0822809922038823c280a1213082282454108606130123)]),(2204813133064,[(19,0x7001b020b8088a4035102a840f4086a0134881e421714028882c408a141509058241c1086060f0247)]),(27125475777290,[(15,0x68027080f8082a802d0816820d2802908345012220d104282444109e04950122)]),(111074793042957,[(14,0x340058801c201d201a840d410891014840a404510458814c281e0295012c)]),(98998518090254,[(12,0xc402e021a840340429402c8802281910428505420960a09024a)]),(108652476316303,[(10,0x2a0174408a02250106421320218880c280608430144)]),(39823980798096,[(10,0x301155005a085d02068097202a8812c302610530248)]),(35878062515218,[(3,0x6201e40591100)]),(38346979297428,[(12,0xe003d4006840f40879100c808e22111023860541416028b0125)]),(109032069344405,[(4,0xe00248426104d014c)]),(84952578613786,[(5,0x1a001a013c440a10530509)]),(3101836443803,[(4,0xd001500a220930c01)]),(1106529440414,[(3,0x6040e180b0301)]),(57405728399775,[(2,0x242130c03)]),(76150216559392,[(2,0x2880d0828)]),(72928958666790,[(2,0x29001050c)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup323854f14fbaN1.H2 := by
  intro m hm
  change m ∈ ([1104, 1216, 2336] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1104
  · exact verified1216
  · exact verified2336

end E19InsideTwelveTwoGroup323854f14fbaN3

namespace E19InsideTwelveTwoGroup323854f14fbaN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47576985901569,[(19,0x6403308158203c083d201a880d4080a0134a0064403210c8a054480e205308258285410aa0487014b)]),(4475683773444,[(23,0x6801b200d8806c201e081b02134803a10450232808b4043a0165008e440710478821c408e1205082382454108606130145)]),(71116818815754,[(20,0xe002e800f080f8089c0415101e500728029101c841a2809120a882144092105704878213c0c1a04950122)]),(102278666499085,[(20,0xd0016200708074806a2045081a8109280890814808a280712078822c40a6140f090a8284412220295012c)]),(99170182539790,[(12,0xc80662017020740419402c503224150a0a84824141204950129)]),(82283840242579,[(9,0x1c004c8025009240470a0a84854140a060f0142)]),(97480089028756,[(14,0x38019a00cc8066083302198084a100d021e808f202388144302a12030125)]),(4441866505243,[(12,0xc804e020e9003220590814482620870c0b8502c142a02950143)]),(37064763292063,[(7,0x60202809540289084c808618070244)]),(71752170016160,[(4,0x8603c281e08450300)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4620884215171,[(19,0x6800310018104c0455100a810b4045a012ca026441320298a06441062055090a824140c2e02830124)]),(53524557273866,[(18,0x3800ba003c203e020a880f408894014880e420d1404882144092105704878213c0c2a04810122)]),(49502144442637,[(21,0x19008c400e100f04178088a403504228109280291014840a405914038824c41222053102884854142a0295012c)]),(37975480142350,[(17,0x1900cc402e101f02074087a021484122817104288164282a1209082582824121a060f024a)]),(4639281536528,[(15,0x7001b40099006c0455202a8103404b91064841240550c09850640c1e04950127)]),(20689713726355,[(10,0x380098405a4065009214150823828141212028d0144)]),(18315256676500,[(14,0x38019a00cc4056100301094400a043d011e501520238882c408e18150901)]),(67360480649754,[(14,0x340019009c04052022821140289104c840a22050a0b8414c14260909024c)]),(101198889749531,[(8,0xc804d10228807410a88204302e14070140)]),(111242953894172,[(7,0x6042a821540468603c240a0857014a)]),(71474735075998,[(2,0x240530246)]),(89344347671968,[(5,0x18807a0134301e140f0422)]),(5005953533091,[(5,0x19001c082d202a22030425)]),(83907163216934,[(5,0x18206a20250082220f0c08)]),(101825932695849,[(2,0x304074046)]),(55792845558193,[(3,0x6082a09090424)]),(83020686079156,[(2,0x30415082c)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(31009163281795,[(20,0xe000640331001808aa20150216808b40259404c88264053140c8905c41062055090a824140c2e02830124)]),(39659997142020,[(20,0xe0066401b100d8403c1035401ea0074208a086502328099402c9101c8086208f09028411c122a08430309)]),(57350720694790,[(17,0x19005c044d401290094204a0825023220830c0885034242e104b048a82114091e02970122)]),(63880543352072,[(17,0x1c006c8016020e900d440aa103d009a500114028903c441620450a0a84804141608430247)]),(82712954669321,[(11,0x7001f100f8401c103d200a880520258605409260299012a)]),(748064160522,[(14,0x3080f820aa802d041a500522038a024482a220d10248603c20ae09110306)]),(3116440596749,[(5,0x18403a4034880a40590a07)]),(46221826066958,[(7,0x5010a440120298823c282a104b0504)]),(44783627016722,[(4,0xc403d011640511100)]),(29550886275220,[(8,0xc40560826a0034087a023c442218150505)]),(109161566052505,[(2,0x2900b0306)]),(57218455571483,[(4,0xa2045100e14070821)]),(32169751415968,[(2,0x2804d0c07)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup323854f14fbaN1.H3 := by
  intro m hm
  change m ∈ ([1296, 1312, 2576] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified1312
  · exact verified2576

end E19InsideTwelveTwoGroup323854f14fbaN4

namespace E19InsideTwelveTwoGroup323854f14fbaN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(20563838468611,[(21,0x1a000c4006082f01154805a20550412808b40259104c84124053140c8905c41062051090a824140c2e04970141)]),(22067811097604,[(22,0x3400d8806c201e081b0213808aa401d08228119404ca021d00b2804722038823c410e204709028411c122a08430309)]),(62309982083850,[(18,0x340078089c0415041a500728029101c841a2809120a88834410a204904888213c0c1a04950122)]),(73333806767374,[(18,0x310078407c0825082a82034081a020c88024209140b890544412208f102c8505420960a090124)]),(29487639411343,[(17,0x1a001c200e082b01014408a10550106805728079010c440614150a018484c120608430144)]),(110742154139792,[(16,0xd0026100b020f808aa4055041e8103404b9402488324209202a8604c20a604950127)]),(65015078707986,[(3,0x5202640511100)]),(38303375131539,[(7,0x51002500320238411c140a02850122)]),(963592110612,[(12,0xc106602328109402189044441620510c0a8282c0c26028b0125)]),(86071819247769,[(5,0x1a002a402c411218150507)]),(4441862835227,[(2,0x284110c0b)]),(4629212209567,[(4,0xc084d102e0a170244)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(39805315023363,[(22,0x38001a000c4006082f01154402a042d0116804b28099104c84124053140c8905c41062055090a824140c2e04970141)]),(66046397158404,[(19,0x6801b200d8806c201e081b02135003a046501328059280b9101c411e1213082282454108606130123)]),(2080033145095,[(22,0x38009a00bc8066082301195009a204d04068093280b9105c842e40571208881542406104f050182424091202830124)]),(81386873127176,[(11,0x7001b040f8088a041d009a4217120788854141608430247)]),(737293193994,[(19,0x7001740078809c203d4016820d28029101c840e2809120a88834410a2049082b82444109e04950122)]),(107547555083277,[(2,0x308072022)]),(37608268798478,[(3,0x6200e208f0504)]),(5197627809296,[(12,0xd0026022a82154081a025c88324209202a89064302604950127)]),(20754785812628,[(9,0x1c00cc20060832a003104288144302a06130145)]),(19640220357142,[(7,0x6042e804d202a8a034482618070241)]),(67347595747866,[(2,0x280931102)]),(66014542826523,[(4,0xc804d102222070c0b)]),(93650784626972,[(4,0xc0855100a0857014a)]),(9902083920542,[(4,0xc081c80a622091024)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3595039170945,[(20,0xc8026102b040f8107a4035101a8407410b9101c80b2281512048885c4112121708258285410aa0499014b)]),(29214636678148,[(16,0xd0036401b100d8403c103604268411408aa0264880e2411104784814122a08430309)]),(98961568138504,[(22,0x3800d9002c103e02229001440aa103d021a440f210b8a014481e220b1049850042416104105058241c1086060f0247)]),(65058696665866,[(18,0x3800ba003c203e022701054106a0444a00e500522038a024482a20850821824440c1a04950122)]),(6310935241099,[(16,0xe003e800720198102c043d201288074203a081d020e42151202860040c16048b012a)]),(1672306308109,[(16,0xe005e800b10038403a103504228109280290814808a221510458285412220847012a)]),(40373409963536,[(16,0xd0026401b10138402c0455012e5009220c9082480aa280b0c098506420a604950127)]),(40880355509139,[(10,0x3100980859400c808e208d0c0a850541212060f0142)]),(35907504982164,[(8,0xc405608328801404794054441618150125)]),(1914537251350,[(4,0xc085c80aa14030241)]),(59490265769367,[(4,0xe002e8016810f014c)]),(74526947156121,[(2,0x3020f2801)]),(66201821421983,[(2,0x28095050b)]),(27772110081440,[(2,0x2820d0a07)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 776, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 776, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 776, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup323854f14fbaN1.H4 := by
  intro m hm
  change m ∈ ([3328, 1184, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified1184
  · exact verified1282

end E19InsideTwelveTwoGroup323854f14fbaN5

private theorem E19InsideTwelveTwoGroup323854f14fbaN1.checked : E19InsideTwelveTwoGroup323854f14fbaN0.H1 := E19InsideTwelveTwoGroup323854f14fbaN1.main E19InsideTwelveTwoGroup323854f14fbaN2.checked E19InsideTwelveTwoGroup323854f14fbaN3.checked E19InsideTwelveTwoGroup323854f14fbaN4.checked E19InsideTwelveTwoGroup323854f14fbaN5.checked

namespace E19InsideTwelveTwoGroup323854f14fbaN6

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup7c2d72ef8cf8N0

private def H1 : Prop := ∀ m ∈ [2336, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 1104] ++ [m])

private def H2 : Prop := ∀ m ∈ [3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 1104] ++ [m])

private def H3 : Prop := ∀ m ∈ [1312, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 1104] ++ [m])

private def H4 : Prop := ∀ m ∈ [2208, 2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 1104] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1184, 1288, 1312, 2208, 2336, 2368, 3328] : List Nat).all (fun m => (([2336, 1288] : List Nat).contains m || (([3328] : List Nat).contains m || (([1312, 1184] : List Nat).contains m || ([2208, 2368] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup323854f14fbaN0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([1104] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 580, 1104] [1184, 1288, 1312, 2208, 2336, 2368, 3328] [266, 0, 808, 808, 0, 0, 384, 384, 1568, 0, 2146, 1568, 1568, 0, 0, 400, 1779, 496, 1875, 1879, 408, 504, 2186, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup7c2d72ef8cf8N0

namespace E19StarGroup7c2d72ef8cf8N1

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90918699652482,[(48,0xe004c090f40110243c2064090f01190243a8034090e90170243a044c090e8053024398024090e420102438a044090e2043024386054090e1051024382414090f80130140d0044050308190140c04640502a00d0140a405c050284130140a044c050280530140980240502440701408a0440502204301408605405021417014084144050209050140e004c048340110120c2064048301190120a8034048290170120a104c048281130120a02440482600901209101c0482281101208605404821417012082414048204870120),(48,0xc2064282f01190a0ba8034282e81130a0ba0244282e80530a0b98024282e42010a0b8a044282e20430a0be004c20a308190828c046420a2a00d0828a104c20a281130828a024c20a2600908289101c20a242010828e004c120b40110482a8034120a90170482a104c120a80910482a014c120a600904829101c120a420104828810c120a1417048284144120b80130300d00440c0308190300c04640c02a00d0300a405c0c0281130300a02440c0280530300980240c02281103008810c0c0218150300841440c0209050300),(48,0xc0464880ea00d2203a405c880e81132203a0244880e80532203e004c840308192100c04648402a00d2100a405c840284132100a044c840280912100a014c840380131408c0464502290171408a104c502281131408a024c5022805314089101c502242011408e004c408740111021c2064408701191021a405c408684131021a044c4086809110219101c408642011021e004c302b40110c0ac0464302aa00d0c0aa104c302a81130c0aa0244302a80530c0a98024302a44070c0a90804302a20430c0ae004c282f40110a0b),(27,0x340115006c2065401b01195006d0045202f0819480bc0465202f40114209c2065082701194209d0045022708194089d0045012708194048c0465012340114029c206500a701194029e004cc01308193004c0464c01290173004a104cc01281133004a0244c01280533004e004c880f08192203)]),(15616000492931,[(48,0xa045480a2808b2028d0004500b10011402c0824500a5013140290144500b8001104cd000441331001104cc201441330209104cc045441328115104ca012c41325013104c9104c41324213104c9014441331001102ac082440aa5013102ae0004242b4001090ac2014242a808b090aa012c242a6013090a9104c242a4051090a8a014242a2099090ac4004120b020904829404c120a4051048288264120a12150482c40040c2e5013030b901440c2e2099030bc4004050650130141901440507100101249404c049220990124),(23,0x31001408ac0825022b10014045c0825011710014025c0825009710013009c0824c02780012809c2014a02702092809c0454a02681152809a022ca026804b2809c4004882702092209c4004842780012028c400480a308052028c082480a301152028)]),(99720017253380,[(48,0xc201c822f020d208ba801c822e8411208ba0264822f0807108ac0834422a8411108aa0264422a4407108aa1044411e41171047c0834300a41170c0288454300a208f0c02c0834280a41170a0288454280a208f0a02c04542426a0070909a1044242641170909884542427020d08219045c2086211508218823c2087020d0421c04541086a0070421a10441086809904219803c1086440704219045c1086211504218823c1086140504218484c1087020d02459045c0916211502458484c0916084302459045c048e21150123),(2,0xc0835400f020d4208)]),(30117737567623,[(11,0x310055009c40150822a013280ba1044a02ea0132027a1044809e404f0c028a02c208b100502449405c0912404f0244)]),(42022676832400,[(9,0x310131081a405442068047108194024420640551081a4054412240550a0c8840c0c1e21030148)]),(103165543470225,[(10,0xa012482174011108cd0044209340110426a043c109a501704269042c0c0a084d03029042c050a084d0142)]),(56255513472149,[(9,0x302194807e0024821a900f208690434500b800910839084c420f80090422a403c108a42130422)]),(74952241357207,[(14,0xa404c8087100b1103c0414440e90131103a1014440e810f1103a0264440e404311038881c3026810f09038881c208b100b04248881c10922207024c)]),(57405728399775,[(2,0x9100c442e204b0907)]),(66366239226656,[(4,0xc4054820b8015110b90414442e41051028)]),(55642413209897,[(2,0xa010c441222090a02)]),(39258487557547,[(3,0x3080311039405c440e2207048c)]),(81409949208646,[(1,0x340071100)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 1104, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 580, 1104, 2336] tree2336 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(68377492687363,[(48,0x9082440a30417090aa020c242a804b090a9804c242a4413090a90144242a2083090a88144242b80150482c401c120b04170482c0804120a80830482a012c120a601304829404c120a4413048290824120a405104828820c120a2051048284854120b8015030bc401c0c2f0815030bc04540c2e8083030ba012c0c2e6013030b9404c0c2e4051030b8820c0c2e2051030b824140c2f8015024bc401c092f0815024bc0804092f0115024ba012c092e6013024b9404c092e4209024b90144092e2051024b84854092e0905024b),(48,0xe0054a02708152809c105ca02702012809c0454a02680832809a012ca02780152209c401c882708152209c0804882701152209a020c8826804b2209e0054841310072104c2054841304172104c0454841280832104a012c841380152028c401c80a308152028c105c80a302012028c045480a280832028e0054410710071041c2054410704171041c0804410701151041a012c4106501310419104c41064209104190144410780151028c401c40a308151028c105c40a302011028c045440a2808310289404c40a244131028),(18,0xc401d010708154041c105d010702014041c0455010710074025c2055009704174025c0805009701154025e0054c02710073009c2054c02704173009c0804c02701153009a020cc026804b3009)]),(73333077515268,[(48,0xe0034822f200d208bc4034822f0807208bc0834822e9007208ba021c822e8047208ba401c411e411710439045c408f800d0902c8034240b080709029045c240b800d0822c8034208b08070822c0834208a808708229803c208a440708229045c208a20870822c8034122a9007048a84114122b800d0421c80341087100d0421c0834108690070421a021c1086600f04219101c1086411704218821c108612050421c80340c26900703099045c0c26104503098210c0c27200d0245a401c09164117024584114091608430245),(7,0x3200d4803c0835200f200d4043c8035008e90073007c8034880e90072208)]),(76443365966088,[(48,0xc103c442a900d110aa0134442b40151024a40344093800d0a00d0054280308150a00c0454280280950a00a0134280260050a0090454280240550a008a014280222150a00881242803401504838903c120e2215048385004120f40150421c103c1087011504218903c108622150421850041087401503078a0140c1f401502478a014091e22150247e0034052740150149c20540527040f0149c04540526900d0149a0134052660050149904540526405501498a0140526240f0149881240526140101498241c052608430149),(26,0xd0055201b08154806c103d201b01154806d0055009b040f208aa403480ab800d1402d0054500b040f1402c0454500a900d1402a0254500a804d140290454500a40551402e0034481f40151207c2054481f01151207a4034481e80951207a0134481e4115120790154481f800d110a)]),(13198901193741,[(43,0x340054206c400d081b08074206a1034c00a840d2808a4034840a840d2102a1034808b1003120794044481e42051207d00144116840d1045a103440a780170c01d0014300704170c01a1034300660050c0190814300640450c018903c3006208b0c018814c300642050a078822c281f1003014aa1034052a5011014a8600c052b8017012cd001404b31003012cc201c04b30417012ca403404b2840d012c9801404b25011012c8903c04b2208b012c8600c04b2140f012c)]),(2791119915534,[(30,0xc8065080702074201c8064a00320192104a100c821b100b140bc081c502e8403140b94004502e4401140b90824502f0207120ac402c4413080f1104a100c4412808511049400444124401110490434441320190a0ac081c282a840309048a05c241224150904a100c2096420908258a05c20962415082588824209684030486)]),(15204615342353,[(22,0xc0455081f20172024c0454440a40491102c805c300702150c01c0454300680490c019042c300622050c01c0454240b04130824c04542092840f04269405c109a180303028600c092720170124c04540492410b012482434049204930124)]),(21034705863442,[(3,0x2440b0140a022c04b2440b012c)]),(32290420917139,[(2,0xc8024050a10470142)]),(99369522088468,[(3,0x280830c0a9105c302a28010125)]),(83741823772055,[(1,0x242050424)]),(99266495418521,[(1,0x34005082c)]),(2312077252900,[(2,0xd003d0123400f1106)]),(22768252991032,[(1,0x340070907)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 1104, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 580, 1104, 1288] tree1288 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup7c2d72ef8cf8N0.H1 := by
  intro m hm
  change m ∈ ([2336, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2336
  · exact verified1288

end E19StarGroup7c2d72ef8cf8N1

namespace E19StarGroup7c2d72ef8cf8N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90918699776002,[(48,0x90804120a240704828823c120a10510482d00440c0310170300c20640c0301190300a405c0c0281130300a023c0c0280530300980240c02281103008823c0c0218150300841440c0209050300d0044090f10170243c2064090f01190243a405c090e81130243a014c090e6009024390804090e2811024386054090e1051024382414090f40110121c405c048708190121c101c048701190121a405c048684130121a044c0486808f0121980240486440701218a0440486240701218823c04861815012182414048604870121),(48,0xa023c480e8053120390804480f40111047c405c411f08191047c101c411f01191047a405c411e84131047a044c411e805310479101c411e42011047d0044302b04070c0ac0464302a84130c0aa044c302a808f0c0aa014c302a60090c0a9101c302a42010c0a8901c302a208f0c0ad004420af08190828c101c20a301190828a104c20a281130828a023c20a2600908289101c20a2420108288a04420ae240708288823c20a340110482c405c120b04070482a405c120a84130482a023c120a8053048298024120a44070482),(48,0xc101d011f01194047d004500a710174029c206500a704074029c046500a710173004c2064c01304073004c0464c01290173004a104cc01281133004a023cc01280533004c405c880f08192203c0464880e90172203a044c880e808f2203a014c880f10172100c2064840304072100c0464840290172100a104c840281132100a023c840280532100c405c502304071408c0464502290171408a104c502281131408a023c5022805314089101c502242011408d0044480f10171203c2064480f01191203a405c480e81131203),(15,0x34011480bc2065202f0407480bc0465202f40114209c405d082708194209c0465082740114089c405d022708194089c101d022740114047c405d011f08194047)]),(24412127068675,[(48,0xa012ca02710012029c205480a704172029c045480a681152029a022c80a6501310419014c41074001102ac400440ab0417102aa022c40aa5013102a9104c40aa4209102ad0004242b0417090aa022c242a804b090a9804c242a4413090a9014c242a2083090a9404c120a4053048288154120a121504829404c0c2e4053030b881540c2e5013024b9014c092e2055024b84854092f40010141c4004050708150141c105c050701150141a04540506804b01419804c0506501301419104c05064053014188154050609050141),(5,0x308152809c105ca02701152809a0454a026808b2809)]),(41237477098760,[(48,0xa4034822a840f208aa0134822a4115140290454481f1001110ac103c442a900d110aa103c442a810d110aa0134442a440f110aa4034408a840f1022a0434408a41151022a04342802804d0a009805c280241150a008a014280222150a008811428022215048385004120f10010421c103c1086900d0421a103c1086810d04219805c1086440f0421904541086240f042188854108614010421904540c1e0843030790454091e221502478210c091e900d0149a103c0526411501498a0140526240f014985004052608430149),(2,0xc4004822b040f208a)]),(13216096269325,[(28,0xa1034a00a900d2022a1034808a500512089011448234005110ac201c442a5005110a90114442b40051089c405c422708071089c105c4226900d1089a10344226500510899103c4226420510899011442270807102990114300622150c018844c300620530c018844c0516180301459401404b22113012c)]),(15634398291472,[(27,0x3020f480ac083d022f020f4048c083d008f020f3004c083ca013020f2204c083c80ab40091405c083c501650091405901545017020f0c09d0024283308050a0cc083c283301150a0ca0244283240550a0cc2014241f01150907a045c241e280b0907c083c20a7020f024a8414c052214190127)]),(99317252999953,[(9,0x302054207c081482170205108c9042c3006410b082488464209221190302884640926410b0122)]),(65015078707986,[(15,0x3020b1203c04244402808b11009042c4403020b10419042c410642110a068820c281b020b048bd0044109702150425c04241096808b042b90844109620830425)]),(40811636818835,[(6,0xc2004820621170a0aa103c240a410309028845c240a22170824)]),(101373621870999,[(2,0xa0264822e12070424)]),(28897751240857,[(2,0xa02544212804b1084)]),(4629212209567,[(3,0x30213102589024241e204b0907)]),(30808224381728,[(2,0xc042c40ae21170422)]),(83784779923758,[(1,0x250130421)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 1104, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 580, 1104, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup7c2d72ef8cf8N0.H2 := by
  intro m hm
  change m ∈ ([3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified3328

end E19StarGroup7c2d72ef8cf8N2

namespace E19StarGroup7c2d72ef8cf8N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(6819907470723,[(48,0xa012c120a601304829404c120a441304829084c120a405104828820c120a2055048284854120b8015030bd00040c2f1001030bc20540c2f0115030ba04340c2e808b030ba012c0c2e6013030b9404c0c2e4051030b8820c0c2e2055030b824140c2f80150141d0004050710010141c2054050701150141a04340506804b01419804c0506501301419104c05064051014188154050609050141e0054049340010124c4004049308150124c04540492810d0124a022c0492601301249404c0492441301248820c049209050124),(48,0xa012c882780152109c4004842708152109c04548426810d2109a022c8426804b2109e005480a310012028c205480a302092028c045480a2810d2028a022c80a380151041d0004410710011041c2054410702091041c04544106810d1041a012c4106501310419104c4106421310419014441074001102ac400440ab0209102aa043440aa808b102a9404c40aa4413102a9084c40ab4001090aa0434242a808b090aa012c242a6013090a9104c242a4051090a8820c242b80150482d0004120b10010482c0824120a808b0482),(36,0xd0005021b10014086c2055021b02094086d0005011710014045c2055011702094045c0455011740014025c4005009708154025c0825009701154025e0054c02710013009c2054c02702093009c0454c026810d3009a022cc026804b3009e0054a02708152809c0824a02701152809a0434a026808b2809a012ca02780152209c4004882708152209c0824882701152209a04348826808b2209)]),(73139460879373,[(48,0xe005c40a708071029a400c40a780170c01d0014300681090c019804c300644050c0190814300640450c0188854300621130c018824c300620530c01e005c281f40050a07c201c281e81090a079804c281e42050a0790114281e22150a078844c281e20930a078814c281e90030488888541222140f0488e005c091740050245c400c091708070245a400c0916810902459804c09165011024590814091640450245888540916211302458814c0916180302458244409169003012c8844c04b21803012c8503c04b2048b012c),(25,0x340054801c201d200690033009a400c880a90032102a400c808b8017110ad0014442b1003110ac201c442a9003110aa0424442a5011110a91014442a4045110ae005c422740051089c400c422708071089a400c4226501110899101442264205108990114422690031049)]),(20382338125198,[(43,0x320194086c8064880320192086c402c821b080f2086c081c821a410d1104c081c421a410d10479043440b320190a0ac081c282a410d0a0ac80642413080f0904904342412210d090488164241320190825c203c209702070825a043420964401082590434209622090825884342096208f0825c8064121a104b0486c80640c1e410d0307884340c1e104b0307c8064092b0207024a90434092a1209024a8412c092b20190144904340512210d0144850540512104b0144)]),(6838304744976,[(40,0xc8035202b200d4048c8035008f200d2804c803480ab800d1405d0024501710131405c0454501690151405a040c501680911405a011c50165009140591024501640551405c8034302701150c09a0244302680470c09c0454283280910a0ca011c2832280b0a0ce003420a740090829c045420a6809108299802420a6280b0829a40540c1e280b03078604c0c1e8047024a8a02c092a901501488a02c052218130148c8034049e280b0127)]),(77082494805399,[(43,0x304054809c082d202701054809c1015021f04053000c802c840b8005208bc1014822e9013208ba0214822f04052021c10145013020b140290814501241171402c1014422e8085108bc10143027020b0c099045c302780050903c1014240f010509038a014240f80050424c802c1093100b0424c10141093020b0424c0414109290130424a0414109280850424980041092420504249045c1092211704248481c109208490303c0414093208490242c1014048e41170123)]),(108062588440729,[(8,0xc1015009704052801a012c420f04051044c1014408301071020c101420b304050483)]),(48386198852254,[(1,0x280851104)]),(30808627035552,[(5,0x3010b110b8885c108a208504298503c108a08450144)]),(2233585712291,[(2,0x9402c10ae44090425)]),(72680821430564,[(4,0xc101c842b040711069085420b304070148)]),(108418971146537,[(3,0x30407404ba010c821680431104)]),(64912729670972,[(1,0x340070429)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 1104, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 580, 1104, 1312] tree1312 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64534571422724,[(48,0xa0164122a600f048a9405c122a4407048a89044122a208f048a8484c122a1043048ac803c1087040d0421c08341086a0070421a04641086809904219803c1086501704219101c108641170421890441086208f04218484c1087200f0245c201c0917020d0245a801c091681190245a01640916600f02459405c091641170245860140916121302458410c0916091502458210c0917200f0123c1034048e81190123a0264048e600f01239405c048e441101239045c048e241101238823c048e1805012382454048e048b0123),(48,0xc1034411f020d1047a0464411e805910479405c411e440710479045c411f200f0c02c1034300b020d0c02a801c300a81190c02a0264300a80590c029803c300a44070c029045c300a24110c028823c300b200f0909c201c2427040d0909a801c242681190909a02642426805909099803c2426440709099045c2426241109098823c2427200f0821c201c2087040d0821c08342086a0070821a04642086809908219803c2086440708219045c2086241108218823c2087200f048ac1034122b020d048aa801c122a8099048a),(48,0xc803d02330807408cc10350233020d408cc803d01330807404cc10350133020d404cc803d00b30807402cc103500b3020d402cc201cc01f040d3007c0834c01e81193007a0264c01e80593007c803ca02f0807280bc1034a02f020d280ba801ca02e8119280ba0264a02e8059280bc803c880f08072208c0834880ea0072208a0464880e80992203a0164880f200f208bc201c822f040d208bc0834822ea007208ba0264822e8059208bc201c4823020d1208a0464482280991208a01644822501712089045c482308071047),(2,0xc1035400f020d5003)]),(31359094292744,[(48,0x9085c481e40551207e0034442b040f110aa0434442a804d110ae0034420b40151082c103c420a804d10829085c420a40551082e0034409340151024c103c4092810d10249085c4093800d0483d0054120e4217048390154120e2215048388124120f800d0421d005410864217042188854108621050421e00340c1f40150307a80140c1e810d0307a01340c1e60050307901540c1e28050307884140c1e204903078241c0c1e08430307e0034091f401502479085c091e405502478a014091e2215024788414091e20490247),(22,0xd0055400b40154086d0055009b800d3002e0034842f040f210ba8014842e810d210ba0134842f800d202ac103c80aaa005202aa043480ab800d1402d0054500b040f1402a0434500a804d14029085c500a40551402e0034481f40151207)]),(101499175874829,[(48,0xc0445011710033002c0444c00b01112802c400c880b01112202c400c840b08072102c0444840a808b2102c400c482310031089c201c4226808b108994014422644051089c400c41270111104990814412710031029c201c40a701111029a022c40a6500510299101440a701110c0190814300621130c018814c30070111082c9081420b22113082cc400c051708070145c044405168109014598014051650050145910140516241101458844c0516205301458600c051610590145c400c04b30807012cc044404b22113012c),(2,0xc400d021310034045)]),(37975086205454,[(21,0x3100b500cc203d403320192104c402c821b100b1104c203c441280851104910044412410d1104c081c40b2410d102c888242097100b0486c402c10af20190307c402c0c1f08170307a02140c1e410d03078412c0c1f100b024a)]),(6861927589392,[(25,0x340094048c404d008f01154023c404c80ab0805202aa024480ab10131405c045450168091140594024501644091405d0024302640550c09d0024241f0115090790154241e280b0907d002420a6280b0829d0024052280470148901540522280b0148d0024049e280b0127)]),(41593982801041,[(11,0x38015280bc805c809302052024c0814423380150c019405c0c0a18030302e0054050b2017014282124050b80150122)]),(99369463498900,[(16,0xc0425400780192081c042480ae41031400c04244422501511089015c442222110c0ae0064240621090901e0064208f01090242c10640516a00301459040c0516a0030125)]),(73712460225688,[(2,0x8811c242a2087030a)]),(11305565196441,[(5,0x38005220ac041c481380051044d0014411301070306)]),(14595644787226,[(2,0xd000c440a09090142)]),(31017356272031,[(1,0x240431045)]),(39600044881312,[(1,0x3010b0422)]),(90832956703017,[(1,0x302171404)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 1104, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 580, 1104, 1184] tree1184 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup7c2d72ef8cf8N0.H3 := by
  intro m hm
  change m ∈ ([1312, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1312
  · exact verified1184

end E19StarGroup7c2d72ef8cf8N3

namespace E19StarGroup7c2d72ef8cf8N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111130988257664,[(48,0x8881c301a210f0c06e004c242f080b090bc0454242ea00f090ba020c242e6011090b90444242e210f090be004c0c0f40170303c202c0c0f01150303a803c0c0e90130303a020c0c0e80570303980440c0e411103038843c0c0e180d0303e004c091340170244c202c091301150244a803c091290130244a015c091260110244908440912411102448881c0912210f024486034091212170244e004c050740170141c202c050701150141a803c050690130141a015c0506601101419105c0506411101418843c0506180d0141),(48,0xa020cc02280573008e004c882f080b220bc0454882ea00f220ba404c882e8083220be004c8423080b2108c04548422a00f2108a404c842280832108a015c842380132088c202c8222a00f2088a404c822280832088a015c822380131103d005c440f080b1103c0454440e90131103a020c440e805711039105c440e41111103e004c421f40171087c202c421e90131087a020c421e805710879105c421e42111087e004c301b40170c06c0454301aa00f0c06a020c301a80570c0698044301a44170c0690844301a41110c06),(15,0x340175007c202d401f01155007d005d2027080b4809c0455202740174041c202d010701154041c202d00af0115402be004cc023080b3008c0454c02290133008)]),(46938771412354,[(48,0xc0414480e90171203a0244480e420112038901c302b80130828c206420a301050828a803420a2809308289802420a2440708289080420a224070828e004c120b40110482a8034120a90170482a0244120a600904829101c120a420104828901c120a105104828a0440c0210510300824140c022811024384144090e090502438a04405022407014084144050209050140e004c048340110120c2064048301050120a8034048290170120a02440482600901209101c0482281101208901c04821815012082414048204870120),(9,0x380131408c0414502290171408a024c50224407140890804502380131203d0044480f08191203)]),(42004279494019,[(48,0xc205480a3010d2028a045480a2808b2028e0004410740011041c20544107010d1041a04544106804b10419404c4106441310419084c410640511041e000440ab4001102ac043440aa808b102a9404c40aa4413102a9084c40aa81150c0390144300e20830c0388154300f4001090aa012c242a4413090a90144242a2083090aa012c120a5013048290144120a2083048288154120a12150482a04540c2e5013030b901440c2e2083030b881540c2e811501419404c050640510141881540506811501249404c049220830124),(13,0x34001408ad0005009681153009e0004a02708152809c0434a02681152809a022ca026804b2809a04548826804b2209a0454842780012028)]),(46944264428548,[(48,0xc803d0133020d404cc803d00b3020d402cc0834c01e84113007c803c880f020d2203c803c822f020d208ba1044822f020d1207a0464481e805912079045c481f020d1047a1044411e41171047c803c300b020d0c02a1044300b200f0902a1044240a811909028903c240b40170821c803c2087020d0821a10442086811908219045c2086208f0821c803c122b020d048aa1044122b40170421c803c1087020d0421a801c108684110421a04641086809904219803c1086440704219045c1086240f04218823c108612050421),(8,0xc0835400f40174208c803d082308074208c08350823200f408cc201d0233020d408c)]),(89786310503942,[(34,0xc044d0813200b2808c084ca02284092808c802c842e8409210bd0004502b0213140aa1024502a8119140aa0124502a5011140a90464502b02131081a10244206501110818a054242e281508258840c209780130422c044c108a501104229085c108a21030422c802c0c2e0845030bc802c091f02130247a0464091e5011024782114091f200b014ba1024052e0845014b)]),(55734775618062,[(5,0x3080f102c881642412220908258882410ae2059024a)]),(42022677358096,[(8,0xc802d202b200b202aa405c80aa8417202a90154501640550248c802c049e84170127)]),(108113345926289,[(4,0xc081480924049108c9042c048a21190122)]),(99275102126233,[(4,0xc0815201650031204901044812900b104b)]),(83794048623007,[(2,0xa0404409641011025)]),(48383253001632,[(4,0xa801480868401110b9010c442e84011028)]),(46469955486117,[(1,0x290110429)]),(83241099988395,[(2,0xa800ca01e90171024)]),(2768813919532,[(1,0x302091022)]),(748879221555,[(1,0x222170489)]),(102515815258167,[(1,0x281171101)]),(75469873651012,[(1,0x25013110a)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 1104, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 580, 1104, 2208] tree2208 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(42004281655939,[(48,0xd00040c2f1001030bc04540c2ea00b030ba402c0c2e8115030ba02540c2e4051030b8820c0c2e2055030b824140c2f8001024bd0004092f1001024bc0454092ea00b024ba402c092e8115024b9084c092e4051024b88154092e1215024b82414092f80010141d0004050710010141c105c050701150141a802c0506900b0141a04540506441301419014405062055014182414050780010124d0004049310010124c105c049301150124a802c0492900b0124a04540492809501249104c04922083012482414049204970124),(48,0xa0454842680952109e000480a310012028c105c80a301152028a802c80a2900b2028a045480a280952028e0004410740011041c4004410704171041c04544106900b1041a04544106441310419084c410640511041e000440ab4001102ac400440ab0417102aa402c40aa4413102a9084c40ab8001090ad0004242b0417090aa802c242a4413090a90144242a2083090ae0004120b40010482c4004120b04170482a802c120a900b0482a0254120a441304829084c120a405104828820c120a2055048284854120b8001030b),(26,0xd0005401710015005c105d401701155005d0005201704174805c045520174001408ac4005022b0417408ad0005012b1001404ac105d012b80012209c4004882701152209a802c8826900b2209a0454882680952209e0004842710012109c105c842701152109a802c8426900b2109)]),(38148171406340,[(48,0xa0264240a805909029803c240a4117090289044240a21150902c10342087020d0821c04542086a0070821a1044208681190821a02642086600f08219101c208641170821890442086211508218823c2087020d048aa1044122a8059048a9803c122a2411048a8410c122b10070421c10341087020d0421c04541086a0070421a1044108681190421a02641086600f04219101c108641170421890441086211504218823c108612050421c08340916805902459803c091641170245884540916180502458410c091608430245),(48,0xa1044c01e81193007a0264c01e80593007c0834880e80592203c401c822f040d208bc0834822ea007208ba1044822e8099208ba0164822f10071208c0834482301151208a0464482280991208a0164482241171208c401c422b040d108ac0834422a8411108aa0264422a8059108a9101c422b020d1047a1044411e805910479045c411f040d0c02c0834300b01150c02a801c300a84110c02a0464300a80990c02a0164300a600f0c029101c300a41170c0289044300a21150c028823c300b01150902a1044240a81190902),(15,0x3020d5003c401d0823020d4208c04550823020d408cc083501330115404cc401d00b3040d402cc083500b30115402cc401cc01f040d3007c0834c01f01153007)]),(55820369831429,[(40,0xd002d082b400b4028a4034c016900d2083d002c442f1005110bc0414442e900d110ba1054442e8107110ba0144442e440b110b9041c442f01051021a10544086810710219041c4087400b0a0cc04142832a0110a0ca041c283280510a0c9802c283241070a0c8885c283220430a0c8885c122a1419048ad002c10a6900d04298885c10a614190429a01440c2e600b030b9041c0c2e0853030ba105404a6600b01299041c04a614190129)]),(42022677356688,[(34,0xe005ca01304192804c0454a01281032804a0244a01280472804e005c442b0419110aa0244442a5009110ae005c42069015108194024420640551081e005c302640550c0988854302780170a0ca0244283240550a0c8840c2833801708298885420a65009024a88854093280470148940240522210301488604c0522141901488414c0522500901278840c049e18130127)]),(99145454179473,[(15,0x30205280ba803ca02e8413280bc0814809284132024d0054423340150c01d00542092501704269405c0c0a211903028600c0c0a10490302a104c050a084d0142)]),(41645111299476,[(5,0x380193008e006482064047110898044051641030145)]),(22175683223959,[(7,0x3020b4809a1014840e4205108b90814302642070822e003c109242050424)]),(27798239617177,[(8,0xe002c481340051204a402c4812500312049400c4113020f0a0c88224283224090120)]),(18336377416092,[(5,0x240431205c08544086808510218810c301e20430902)]),(57337008923039,[(1,0x24203120b)]),(48774053182240,[(2,0x9080c281e24170144)]),(29464317925673,[(1,0x280432108)]),(4074115468715,[(2,0x9405c40925017048c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 1104, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 580, 1104, 2368] tree2368 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup7c2d72ef8cf8N0.H4 := by
  intro m hm
  change m ∈ ([2208, 2368] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2208
  · exact verified2368

end E19StarGroup7c2d72ef8cf8N4

private theorem E19StarGroup7c2d72ef8cf8N0.checked : E19InsideTwelveTwoGroup323854f14fbaN0.H2 := E19StarGroup7c2d72ef8cf8N0.main E19StarGroup7c2d72ef8cf8N1.checked E19StarGroup7c2d72ef8cf8N2.checked E19StarGroup7c2d72ef8cf8N3.checked E19StarGroup7c2d72ef8cf8N4.checked

private theorem checked : E19InsideTwelveTwoGroup323854f14fbaN0.H2 := E19StarGroup7c2d72ef8cf8N0.checked

end E19InsideTwelveTwoGroup323854f14fbaN6

namespace E19InsideTwelveTwoGroup323854f14fbaN7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 1567,
finish [(48038283040130,[(48,0xa204c242e8091090b98024242e4407090be004c20a301050828a204c20a2809308289802420a2440708289080420a380130300d00440c0308190300c04140c0288130300a02440c02600903008a0440c0218150300841440c028813024390804090e1217024384144090f80130140d0044050308190140c0414050288130140980240502440701408a04405022407014086054050210510140e004c048340110120c2064048301050120a204c048280910120980240482440701208a04404822407012086054048204870120),(7,0x288132203a0244880f80132100a204c840280912100e004c242f4011090b)]),(93634601266694,[(48,0xa022482328049208ca1024242e8119090ba0124242e4119090b8840c242f40010825c084c209684090825a04642096411908258840c20974001048ac084c122a8409048aa0224122a8049048a98004122a5011048a9085c122a1217048a8412c122b40010422c084c108b01130422a1024108a81190422a0224108a6001042294044108a4217042290464108a210304228485c108a81190247a0124091e4119024782454091e08450247a1024051e81190147a0124051e5011014790464051e2103014782454051e08450147),(4,0xa1024842e8119210ba0124842e8409208c)]),(50052807885064,[(41,0x2900d210ae003480ae900d202ba200c80ae810d202be0034409340151024c08544092900d1024a200c4092810d1024908544093800d0501d00541406900d0501a04341406804d05019801414064057050188414140620490501e0034120e900d04839015c120e20490483e00341086900d0421a40340c1e810d0307a01340c1e40570307884140c1e204903078241c0c1e084303079015c091e204902478280c091e900d014a9015c052a2049014a)]),(94352304354317,[(16,0xa0424880a840d2022a103440a6501110299101440a701090508a1034142244050508910141222900d012ca103404b28109012c9404404b22113012c8824c04b20911012c)]),(102075050591123,[(12,0xe00248206901520819040c408e404709028811c240a500305029040c140a104705029400c0c1e41030307c802c048a41030122)]),(42205603612820,[(2,0xa20048206808f2023)]),(9636028965402,[(1,0x280931025)]),(2430147019167,[(3,0x280512201a0254140e44030428)])] [(0,[(21,0x0)]),(0,[(23,0x860000000000000000000000000000000000000000000000000000000000000)]),(0,[(24,0x860860860860860860860000000000860860000000000860860000860000000000000000)]),(0,[(22,0x860000000000000000000000000000000000000000860000000000000000)]),(0,[(18,0x860000000000000000000000000000000000860000860000)]),(0,[(18,0x860000000000000000000000000000000860860000000000)]),(0,[(19,0x860000000000000000000000000000000000860000860000000)]),(0,[(18,0x860860000000000000000000000000000000860860000860)]),(0,[(19,0x860860860000000000000000000000000000860860000860000)]),(2144,[]),(0,[(14,0x860000860000000000000000000000000000)]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(0,[(10,0x860860860860000000000000000)]),(0,[(9,0x860860860000000000000000)]),(0,[(10,0x860860860000000000000000000)]),(0,[(10,0x860860860860860860000000000000)]),(2144,[]),(2144,[]),(0,[(5,0x860860860860860)]),(0,[(5,0x860860860860860)]),(0,[(4,0x860860860860)]),(0,[(5,0x860860860860860)]),(0,[(4,0x860860860860)]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[])],
skip 2145,
skip 1195,
finish [(92018211280258,[(48,0x980240c02281103008810c0c0218150300841440c0380130243d0044090f08190243c0464090e88130243a044c090e8053024398024090e420102438a044090e2043024386054090e1217024384144090f80130140d0044050308190140c0464050288130140a104c050281130140a014c0502600901409101c0502281101408810c0502181501408505c050210510140e004c048340110120c2064048301190120a204c048284130120a044c048280910120980240482440701208a0440482181501208505c048204870120),(48,0xa014c302a60090c0a9101c302a42010c0a8810c302b80130a0bd0044282f08190a0bc0464282e88130a0ba044c282e80910a0ba014c282e60090a0b90804282e28110a0b8810c282f8013090bd0044242f0819090bc0464242e8813090ba104c242e8113090ba0244242e8053090b98024242e4407090b8a044242e2043090be004c20a308190828c046420a288130828a104c20a281130828a024c20a2600908289101c20a242010828e004c0c0340110300c20640c0301190300a204c0c0281130300a02440c0280530300),(48,0xc046500a780133004c2064c01301193004a204cc01284133004a044cc01280913004a014cc01380132203c2064880f01192203a204c880e81132203a0244880e80532203e004c840308192100c0464840288132100a104c840281132100a0244840280532100e004c502301191408a104c502281131408a024c5022805314089101c502242011408e004c408740111021c2064408701191021a204c408684131021a044c4086809110219101c408642011021e004c302b40110c0ac0464302a84130c0aa044c302a80910c0a),(12,0xd0045102701194409d0045082708194209c0465082740114089c2065022740114049c2065012301194048d004500a708194029)]),(92380918984973,[(48,0xc400c422708071089c085c4226900d1089a10344226500510899101442264205108990164422780171049c400c412708071049c085c412701111049a40344126840d1049a04244126500510499101441264205104990164412710031029c085c40a6900d10299401440a702170a0790164281e21130a078824c281f8017050ac400c142b0111050aa4034142a840d050aa0424142a6005050a94014142a4405050a90164142a2113050a8824c142a2053050a8503c142b1003012ca403404b25005012c8844c04b22093012c),(30,0xc201d201b02174806c0445201b10034206c085d081b10034084c085d021310033002c085cc00a900d3002e005ca00b08072802c085ca00b01112802a1034a00a81092802c400c880b02172202a4034880b10032102a4034840b8017202cc400c80b30807202cc085c80b30111202ca403480b2840d202ca042480b380171089)]),(22231467579536,[(43,0x34009480ac404d012e80972804e0034821310132084a4054821284192084a025c82128097202ad0024501710131405a405450165009140590424501640551405d002442068097108190424302640550c098840c302641090a0cd002420a6410908298a02c20a621030829d0024140a8097050290424140a10530502c404c0c1e90150307940240c1e41090307901540c1e21030307c404c092290150248940240922410902489015409222103024882814092241090127)]),(99100031441682,[(26,0xc08550117100f4029c082d00a702152085a014c821740111041a014c4106410b1041d00441097100f0425c0854109701090425a403c1096840d0425a022c10ae601104259102c10ae421104259042c10ae20830425850341097100f0140a403c0502410b0140901440502084b0140)]),(110871142040467,[(25,0x3080b2081a0124422e410310239040c240a404709028845c240a208d090288234208e80490502c4054121290150484a103c1212601704849100c12124047048488234121220470484850541212120504848411c1212208d0307824240c1e2117014282424050a09090122)]),(55720790041749,[(17,0x310094406c0865101a880d2809a2034822702191402a2034420f02190826e0024120b02190482a0234120a501304829084c120b800904229404c108a21070422821140c3250130146)]),(30903006438807,[(3,0x2810f04248481c10920849024c)]),(79474849878169,[(3,0x3020f0c0a88224302b020f024b)]),(80004776288794,[(4,0xa013ca02f40030484a013c12120909024c)]),(66267471756064,[(2,0xa20348086880d1042)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(59668668913157,[(48,0x9802c2832410b0a0c8810c283340050504c40141412900d0504a10541412805105049802c1412440b05049042c14122043050485064141340050484c40141212900d0484a10541212805104849802c1212440b04848810c121214190484d001410a710050429a403410a6841504299802c10a6440b04299042c10a614190429d00140c2f1005030ba40340c2e8051030b9802c0c2e410b030b8810c0c2e0909030b8214c0c2f40050129c401404a6900d0129a105404a6600b01299102c04a6410b01298506404a609090129),(24,0xd0015201b4005420ac4015082b40054028c401500a310053005a4034c01684153005a0144c01710052205a4034881680512205c40148216900d2085a1054821680512085d0014408710051021a40344086841510219102c4086410b1021d0014283280510a0c)]),(32626082815121,[(48,0x884642093010b0506a043c141a808705069405c141a2119050684124141b02050424c042c1092810f0424a021c109250170424884641093010b0302a043c0c0a808703029405c0c0a211903028600c0c0a10490302d0054090f02050243c042c090e810f024398044090e5017024388464090e1803024384124090e0a0d024382124090f40150142c042c050a84130142a043c050a601101429405c050a211901428600c050a1049014282124050b010b0122a043c048a808701229405c048a211901228600c048a04870122),(36,0xc08150827010b4209d0055021f02054087d0055010f02054043c042d010f02053008c042cc022810f3008a021cc0230205280bc042ca02e8413280ba043ca02e8087280bd005442330205108ca104c42328087108c9405c423340150c01c08143007010b0c01a104c3006810f0c01a021c300660110c0188464300740150824c08142093010b0824a104c2092810f0824a021c209260110824)]),(80677339996313,[(48,0xc04148406900b2101e002c481340051204c083c481301051204a402c4812500312049080c4813800b1083a402c420e441510839080c420f800b1044d00144113020f1044c04144112900b10449400c4112441510449080c4113800b0c0a9080c302a24090c0a88224302b800b0a0cc083c283301050a0c9080c283221070a0c882242833800b082c9105420b24203082c8902420b22089082ce002c141e2409050788224141f800b04209080c108224090420882241083800b0306882240c1b800b012089024048220890120),(8,0xc083d201701054805e002cc007800b2801e002c882b020f220ac0414882b800b2101)]),(36024313173402,[(48,0xc104c840a81092102a024c840a804f2102c104c820680932081c4004482681091209a013c482641031209c4004421704131085a013c421710011045c104c411681091045a013c411641031045c104c409681091025a024c4096501710259081440974003090bc104c242e8109090ba024c242e804f090b9040c242e2413090b8842c242e208b090b8812c242e41030829c4004092a9011024aa013c092a4205024a9040c092a204b024a8485c092b10010142c104c050a90110142a013c050a410301428904c050a204b0142),(8,0xc104d202310014084c104d021310014049c104d009f0413280ba013ca02f10012102)]),(79771589574940,[(25,0x302154402c041d100a88053005a041c880a808d2202a2014420e88051045a1034411644050c07a2014282681070a09a0234282701070902a2014241e840d09029802c240a44050907c0854122e808d048b8822c122e1205048b8481410ae8805030aa2014092609170249)]),(55137985675679,[(35,0x3100f440ac1025102b0409404ac084d00a301014028c1024c01688152201a2054842780172021c403c808704092021c084c808701012021a2054808680952021a2054482e8095120b9010c482e404310809010c411780171025c084c409701011025a2054409704090c03a0144300e40430c038812c300f801709079010c241f040905039010c140f04090428c102404a688150129)]),(48675285711648,[(17,0x2840d2101e0054821702092085a20348216840d2021a042c8086410b0c079010c281e880d08289010c0c03801502409010c090380150144a20340512440101449010c0512140f0144)]),(107864656779556,[(6,0xd003d1002880128079403c12024215048084164120209010148)]),(76535245196711,[(3,0x3800504859014c1216240d0485)]),(107323493458217,[(1,0x304070821)]),(96777091654956,[(1,0x30419048a)]),(105566759049793,[(1,0x290092028)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1599,
skip 2066,
skip 1745,
skip 1695,
skip 2293,
skip 1211,
skip 1745,
skip 1745,
skip 1703]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 1296] tree1296 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup323854f14fbaN0.H3 := by
  intro m hm
  change m ∈ ([1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1296

end E19InsideTwelveTwoGroup323854f14fbaN7

namespace E19InsideTwelveTwoGroup323854f14fbaN8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 403,
skip 1782,
skip 1347,
skip 411,
finish [(49706332556674,[(48,0xa02440c0280430300980240c02404303008a0440c02204303008410c0c0340090243c0464090ea00d0243a204c090e81130243a010c090e6009024390824090e404302438a044090e204302438410c090e0a150243d0024050308190140c04640502a00d0140a204c050284130140a044c050280430140980240502440701409010c0502281101408810c0502141701408410c050340090120c2064048301190120a8034048288130120a104c048281130120a02440482600901209101c0482281101208505c048204870120),(43,0x340094048a0244c012a00d2203a044c880e80912203a8034841288132104a044c841280912104a8034808688132021a104c808681132021a0244808740090a0ba8034282e88130a0ba044c282e80910a0ba010c282e60090a0b90824282e40430a0bd00242086a00d0821a204c208684130821a044c2086809108219802420864407082190824208628110821a0244142a6009050a9101c142a4043050a8505c142a1043050ad00240c02a00d0300a204c0c0281130300)]),(23923239591428,[(39,0x2a007208ba1044822e808b208bd0034411e84111047a0464411e440710479045c411f400d0c02a801c300a84110c02a0464300a808b0c029803c300a44070c029045c300a208f0c02d00342426a0070909a1044242681190909a022c2426600f09099101c242641170909884542426208f09099045c2086211508218823c208641170309884540c26208f0309860140c26091503099045c05162115014586014051609150145)]),(13265912697996,[(19,0x2a0052808a0254a022900b2088a402c808e40470c068885c301a41110a058885c28164047090694044141a41110506c4024051a900b014694044051b10090123a402c048e5011012390444048e180d0123)]),(6619024143373,[(16,0xa4034880a900d2102c400c4126900d1049a20444126501110499081441264045104988444281e20930a078824c142310030308a40340c222111012c8824c04b20911012c)]),(74458270406800,[(10,0xa4054c01242090c098a02c241f10130248a4054092250090248904240922210302488604c0922120f0248)]),(38077043288850,[(1,0x280531041)]),(57393207091607,[(2,0xa0144240e22070822)]),(100286681883039,[(1,0x280510c03)]),(12942259108640,[(2,0xa2034820a880d0904)]),(79277354457380,[(1,0x209010248)]),(75677737830438,[(1,0x2220f0246)]),(107977964293547,[(1,0x250170303)])] [(0,[(21,0x0)]),(0,[(23,0x1ec)]),(0,[(24,0x1ec0000000000000000000000000000000000000000000000000000000000001ec)]),(0,[(22,0x1ec1ec0000000000000000000000000000000000000000000000000001ec)]),(492,[]),(492,[]),(0,[(19,0x1ec1ec1ec1ec1ec1ec1ec0001ec0000000000000001ec0001ec000000)]),(0,[(16,0x1ec1ec000000000000000000000000000000000000000)]),(0,[(17,0x1ec1ec0000000000000000000000000000000000000001ec)]),(0,[(17,0x1ec1ec0000000000000000000000000001ec0000000001ec)]),(0,[(16,0x1ec0000000000000000000000000000000001ec0001ec)]),(492,[]),(0,[(14,0x1ec1ec000000000000000000000000000000)]),(492,[]),(492,[]),(492,[]),(0,[(9,0x1ec1ec1ec000000000000000000)]),(0,[(8,0x1ec1ec0000000000000001ec)]),(0,[(10,0x1ec1ec1ec0000000001ec0000001ec)]),(0,[(9,0x1ec1ec1ec0000001ec0000001ec)]),(0,[(8,0x1ec1ec0001ec1ec1ec0001ec)]),(0,[(9,0x1ec1ec1ec0001ec1ec1ec0001ec)]),(492,[]),(0,[(4,0x1ec1ec1ec)]),(492,[]),(492,[]),(492,[]),(492,[]),(492,[]),(492,[]),(492,[]),(492,[]),(492,[])],
skip 491,
skip 1355]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 2336] tree2336 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 387,
skip 479,
skip 479,
skip 399,
skip 1663,
skip 1343,
skip 407,
skip 1671,
skip 487,
skip 1351]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 2208] tree2208 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 403,
skip 1782,
skip 499,
skip 1697,
skip 1609,
skip 1846,
skip 507,
skip 1705]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 2368] tree2368 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 1211,
skip 1878,
skip 1371,
skip 1745,
skip 1411]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 2816] tree2816 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 3080] tree3080 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 3088] tree3088 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 3200] tree3200 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup323854f14fbaN0.H4 := by
  intro m hm
  change m ∈ ([2336, 2208, 2368, 2816, 3080, 3088, 3200, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified2336
  · exact verified2208
  · exact verified2368
  · exact verified2816
  · exact verified3080
  · exact verified3088
  · exact verified3200
  · exact verified3328

end E19InsideTwelveTwoGroup323854f14fbaN8

private theorem E19InsideTwelveTwoGroup323854f14fbaN0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := E19InsideTwelveTwoGroup323854f14fbaN0.main E19InsideTwelveTwoGroup323854f14fbaN1.checked E19InsideTwelveTwoGroup323854f14fbaN6.checked E19InsideTwelveTwoGroup323854f14fbaN7.checked E19InsideTwelveTwoGroup323854f14fbaN8.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := E19InsideTwelveTwoGroup323854f14fbaN0.checked
