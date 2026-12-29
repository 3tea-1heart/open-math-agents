import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup375e837415b2N0

private def H1 : Prop := ∀ m ∈ [672, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

private def H2 : Prop := ∀ m ∈ [800, 1184, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

private def H3 : Prop := ∀ m ∈ [784, 1104, 1312, 772, 1282, 1284, 1296, 2688, 2816, 3088, 3200, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

private def H4 : Prop := ∀ m ∈ [776, 1096, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 772, 776, 784, 800, 1096, 1104, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2688, 2816, 3088, 3200, 3328] : List Nat).all (fun m => (([672, 1216] : List Nat).contains m || (([800, 1184, 1288] : List Nat).contains m || (([784, 1104, 1312, 772, 1282, 1284, 1296, 2688, 2816, 3088, 3200, 3328] : List Nat).contains m || ([776, 1096, 1344] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([578] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 140, 578] [672, 772, 776, 784, 800, 1096, 1104, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2688, 2816, 3088, 3200, 3328] [800, 0, 0, 0, 0, 0, 8, 8, 8, 8, 210, 0, 0, 808, 808, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 1568, 480, 690, 1568, 1568, 484, 694, 400, 627, 496, 0, 0, 408, 0, 504, 594, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup375e837415b2N0

namespace E19InsideTwelveTwoGroup375e837415b2N1

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup5d613002a1b9N0

private def H1 : Prop := ∀ m ∈ [672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

private def H2 : Prop := ∀ m ∈ [1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 1216] : List Nat).all (fun m => (([672] : List Nat).contains m || ([1216] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19InsideTwelveTwoGroup375e837415b2N0.H1 := by
  intro h1 h2
  intro m hm
  change m ∈ ([672, 1216] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19StarGroup5d613002a1b9N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup5d613002a1b9N1

private def H1 : Prop := ∀ m ∈ [1296, 1288, 1282, 776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 672] ++ [m])

private def H2 : Prop := ∀ m ∈ [3088, 1284, 3200], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 672] ++ [m])

private def H3 : Prop := ∀ m ∈ [3328, 784, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 672] ++ [m])

private def H4 : Prop := ∀ m ∈ [1104, 1344, 1096, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 672] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 784, 1096, 1104, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 3088, 3200, 3328] : List Nat).all (fun m => (([1296, 1288, 1282, 776] : List Nat).contains m || (([3088, 1284, 3200] : List Nat).contains m || (([3328, 784, 1312] : List Nat).contains m || ([1104, 1344, 1096, 1216] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup5d613002a1b9N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([672] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 578, 672] [776, 784, 1096, 1104, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 3088, 3200, 3328] [342, 0, 0, 8, 8, 8, 8, 210, 0, 0, 808, 808, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 1568, 690, 1568, 1568, 484, 694, 400, 627, 726, 408, 0, 504, 594, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup5d613002a1b9N1

namespace E19StarGroup5d613002a1b9N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64584719994242,[(20,0xe004e80334011840cc101e023280914021980248402408914088901c411a12170821828540c0202810120)]),(12996811887244,[(25,0x1a006c80160832900b408aa0435012a808d40269801482224091140289014421a2085102686004241a104d04478185c051e028d0123)]),(97015195087117,[(17,0x18801c201e0422900d4206a0425009a600521028904442262093102984854142202950128)]),(29739998895249,[(12,0xd0056402f0205808aa405d081e410b20438a06420920a0d0446)]),(109142267543572,[(22,0x380039001c4056080701094400a100d0086421720819025c5002240310848810c30021203048082214110606130145)]),(98809125278230,[(14,0x3800fa00ac201d2022880f4080a0134c0264215140688214241204830125)]),(82257764693144,[(10,0x340178801c045cc00220470c0184134121e04990128)]),(12371925456282,[(10,0x340039009c40061002809120848842420a60a13024a)]),(41084793667999,[(8,0xe005e0426809520808905c409618070244)]),(77189598655904,[(5,0x14806a2015010e104f0482)]),(65113132128545,[(2,0x22091048c)]),(71509906071844,[(3,0x6040e88010480)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29379812605314,[(22,0x38013a00cd004610330407808ca104d011e805330049080481122811110088234302a1051050a82454112a06110140)]),(11252296942083,[(25,0x1c000d005620030801820bc1056022a88154104a022d0096601320869020c50322099102886014242a090504418185c092e04950141)]),(71117472268552,[(18,0x3800da008c4056081e900d440aa0134c00a4217208b90254500a240f110a88124120e060f0247)]),(58987822783242,[(15,0x7001740078809c203e082701054802a203cc00e4081120a8243c111e04950122)]),(48181183853196,[(19,0x6400a900d4400a1035012a808d4026904448122280d1206882143002104d0480822340c2e048d0123)]),(17884710809869,[(8,0xc400d201a840d41088903c40a60a15014a)]),(6123605199374,[(21,0x1a003c8066201702074401a100d01064209208790204502e241911048823c40b21209082582824122e0897024a)]),(14895377697041,[(6,0x32019808aa085c240a10490124)]),(3585661386772,[(2,0x301094807)]),(98787616887318,[(4,0xc085d2022804d3009)]),(99644451201177,[(2,0x3020f0c08)]),(68464233614763,[(2,0x320130143)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4282716316033,[(18,0x320098407c083d201a880d4203a0435010a600320818a054442e121708258285409320297012b)]),(64737191345538,[(21,0x1c009d004640330407808ca0415012260092100902245022240710468605420a20a15048a8223c0c0202810120)]),(28391003821060,[(13,0x1a006c201e081b02134400a104501324213208b8903c411612130821)]),(64096299387913,[(11,0x61007040f4802a104c8416408b12098600c243209110249)]),(14996616583946,[(20,0xe002e800f10138407c104e020a90054407a0834c00e420d20408a03c441a21091042824440c1a04950122)]),(56977276875404,[(8,0xa402d011e41111082882143002088d030b)]),(258188620045,[(9,0x1c00bc400d081a810912088844c242a0a15014a)]),(37090721179152,[(11,0x6401b1013808aa405d08328217404b8842c302610530448)]),(53147496186771,[(3,0x7001310152081)]),(12385244299284,[(4,0xc0424241612030441)]),(108440544223385,[(6,0x3020f204a8883c422a1811044b)]),(38773087625370,[(2,0x282112081)]),(58945408017054,[(2,0x302070487)]),(5900404793759,[(2,0x282131204)])] [(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2992741498242,[(20,0xe004e80334011840cc101e0232a00d4048902245022240710468605420a20a15048a822540c0202810120)]),(72824948097539,[(25,0x1c000d005620030801820bc1056022a88154104a042d0116804b20418a064482e2083102a86014242a090504418185c092e04950141)]),(49081210196746,[(19,0x7001740078407c044e020a90054205a083500964207204089054441a2085082b824440c1a04950122)]),(48189770117772,[(19,0x680132005820cc0425402aa00d4805a0455012a4217110b88214300212170826822340c2e048d0123)]),(9060733760525,[(13,0x1a002c400d201a840d4084a0134840a2807102986044142a0295012c)]),(41651541117454,[(17,0x1a003c8066040e88034201a043d01064081140b89064411e1209082582824122e0885024a)]),(23691470719249,[(7,0x640332017808aa085d009220590902)]),(3584319209492,[(7,0x6202b01095001a20048416220b0125)]),(82257763132568,[(2,0x288131023)]),(92497088749721,[(4,0xc083d4012900b0c0a)]),(91536762660250,[(2,0x32001014a)]),(67473072726431,[(3,0x6042680551025)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup5d613002a1b9N1.H1 := by
  intro m hm
  change m ∈ ([1296, 1288, 1282, 776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified1288
  · exact verified1282
  · exact verified776

end E19StarGroup5d613002a1b9N2

namespace E19StarGroup5d613002a1b9N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49653190703106,[(21,0x1a004c405e10330407808ca8035102a80913004908048112281112038823420ae1051050a82454111e06010121)]),(19525251800580,[(21,0x1a006c803e100f040d5003a20050822811940459805c8426411512078823c24261043048a8184c0922028b0129)]),(27061252367877,[(17,0x1a002c800e200b01054806a104500a2600b20859022c50062217102186034122a06190129)]),(62299862466952,[(15,0x6400b10154806a200d021a8049210b9045c812a2805120788854408a0a030247)]),(12996811887244,[(16,0xc8016083301135002a402d022a8095208890244500a2405104286004241a088f0146)]),(258173121677,[(13,0x1a002c400e100f04174806a1035009a420520428844c142202950128)]),(98553415374862,[(12,0xc203e082a8415404190804441220590c0b8482c20960885024a)]),(82515340712721,[(11,0x6022a880d40248846440b2120308248221c0c0a04930142)]),(40310426854162,[(2,0x280531041)]),(12371925456282,[(3,0x50122210b0c03)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46973206609282,[(22,0x38013a00cd004610330407808ca4045022280513004908048112281112038605420a20a15048a822540c0202810120)]),(81621041119747,[(22,0x38001a00ac400610030417820ac0455102a820940259043481062819102a86014242a090504418185c092e04950141)]),(73951210017924,[(18,0x3200d8403c104510028207408ca010cc02e4207208a9021c481e221309098410c122a06130143)]),(23803450694410,[(17,0x1c005d001e2027080f8209c0415101e820d3003908348102220d10848223c0c1a04950122)]),(56977276875404,[(12,0xd0036400a900b408a90444420a20470c0084134111e02970123)]),(67696256354830,[(22,0x34007900cc402e101f02074401a100d00a6600121049043c81022819120c88824421a205909048412c14120897024a)]),(27264859912335,[(8,0xc0405202e841740818a044440609030144)]),(59073694948496,[(8,0xc04552026841940818604c241e0495012a)]),(73727838931217,[(2,0x30115102c)]),(55938863739033,[(5,0x18107a4065021622090c08)]),(94129780105886,[(2,0x302070487)]),(41084793659807,[(2,0x3100f4080)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(50752777828354,[(20,0xd0046103304078082a80350402809130049080481122811120388234302a1057082882854122a088f0300)]),(99213227164163,[(22,0x340158400c1056021a88154104a022d0096601320869020c50322083102a86014242a090504418185c092e04950141)]),(12996811764364,[(18,0x3400d9002c1065402aa00d4089a0254c00a4111204888414410a18010823822340c2e048d0123)]),(35442553893133,[(16,0xd0046402708074206a0845009a600521028904442262093102984164142a0295012c)]),(107343060704526,[(17,0x1840bc203e0412841540879043481022819120a88824411e20590c0b84824209608850144)]),(107520928668560,[(12,0xd00264017040d808aa105d0206420914058483c141e0495012a)]),(29739864673041,[(14,0x34015900bc104e040b011544069042c48322119102c84124141a04930122)]),(110679171031826,[(11,0x6802b02158105c0425102e840d4045a014c842222010484)]),(46470230360084,[(9,0x19008a800d10022109090a8480c1202028b0125)]),(64743630569625,[(3,0x6080a2209024a)]),(91536760034714,[(3,0x6040aa00b3001)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup5d613002a1b9N1.H2 := by
  intro m hm
  change m ∈ ([3088, 1284, 3200] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3088
  · exact verified1284
  · exact verified3200

end E19StarGroup5d613002a1b9N3

namespace E19StarGroup5d613002a1b9N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(93633697953794,[(18,0x34019a008c405e080f01194100a023cc012420120448a034480e208d082882854122a088f0300)]),(20048440295939,[(24,0xd005620030801820bc1056022a88154104a022d0096601320869020c50322083102a86014242a090504418185c092e04950141)]),(44653438412293,[(18,0x340058802c0415201a84114083a01448216408b140189064442e20430c06824540c320257012a)]),(12996805997196,[(26,0x34011a006c20060832900b4406a1035022a808d4026980148222409112068885c420a2085102686034242e104d0447822340c2e048d0123)]),(76492346232078,[(20,0xc402e101f02074401a100d021e8083300090824821e4081140c89054421a208f102c8412c141208970144)]),(32590619785871,[(8,0xc04051022805721098484c20860a130244)]),(10763905424272,[(3,0x5202a42090507)]),(66698705920786,[(3,0x6041680530484)]),(11270800720404,[(6,0x3020b4807a082c421218150145)]),(82052265156761,[(2,0x3020f024a)]),(30353653963049,[(2,0x242110c0b)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(11252296942083,[(25,0x1c000d005620030801820bc1056022a88154104a022d0096410d204a8a064482e210d104c88154300a120704828220c0c2e0497024a)]),(18265209677317,[(19,0x6801720038802c0415202284114108a041d00a2410b20408a00c4086180d0906824540c320257012a)]),(13005398028940,[(21,0x1a004c801608330109500aa803520168115404a88414410a1801090b841341402088f04468185c091a028f0123)]),(94084538608142,[(17,0x18805c203e040e82034081a020c821a4081140c89064411e2053082582824112e04950129)]),(80867155647633,[(11,0x6040a840f208588464410e20590c0684124141a08870142)]),(79603764626323,[(7,0x6202b080b42078905c1212028d0144)]),(21181338894356,[(12,0xe006640331015810cc042540068801204b8a004141609010145)]),(98431189498390,[(6,0x340158403a803d101e804d0142)]),(101293181771929,[(8,0xe002e041ea00948059041c481210590120)]),(100332855678362,[(4,0xc20052022804f0509)]),(111453537837471,[(2,0x30213402a)]),(1141161894180,[(4,0xa200420920901012a)]),(37238680031665,[(2,0x288071028)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38196436745602,[(18,0x38013a00cd004610330407808ca404d011e600d2100902245022208d0828828540c0202810120)]),(2456203919875,[(25,0x1a00ac400610030417820ac0455102a82094086a022d0096601320869020c50322083102a86014242a090504418185c092e04950141)]),(58987755674378,[(17,0x1c005d001e2027080f8209c0415200a880f4088908348222210904878223c0c2a04810122)]),(56977199805068,[(17,0x1a006c80160832900b408aa025482224091110b884143002121708268223c111a06170123)]),(19867506838030,[(22,0x34007900cc402e101f02074401a0825021a80833000904348102281911048823c40b2181709058412c14120897024a)]),(1983121106448,[(9,0x19006c0455202a821721078842c40960a0f0147)]),(66698781287186,[(7,0x60417010940299084444022109048b)]),(12385244299284,[(5,0x1c00cc0424408e18010901)]),(108715421872281,[(4,0xe002d009622090507)]),(38773090246810,[(2,0x320134027)]),(5522464809375,[(2,0x242170c03)]),(29928762136865,[(3,0x6402e1047048c)]),(36325533786404,[(2,0x30207480c)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup5d613002a1b9N1.H3 := by
  intro m hm
  change m ∈ ([3328, 784, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified784
  · exact verified1312

end E19StarGroup5d613002a1b9N4

namespace E19StarGroup5d613002a1b9N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46973131111810,[(22,0x38013a00cd004610330407808ca8035202e809130049080481122811120388234302a10510482822540c0202810120)]),(108009320186371,[(25,0x1c000d005620030801820bc1056022a8415408aa022d0096601321099043481062083102a86014242a090504418185c092e04950141)]),(45844811521028,[(17,0x19007c0835400e8411408ca026500b26017210990454481e208f09028410c122a048b0129)]),(44653455189509,[(18,0x3400b9001c4016100b01054806a1045020e805120859020450062217102186034122a06190129)]),(48181183976076,[(7,0x6400a8095140284834209a088f0146)]),(70626858873101,[(14,0x38017a008c400e100e900d4206a0134840a241110898600c1116028b012c)]),(50104078699022,[(12,0xd001e080f020740419020450322209102c8482420960897024a)]),(37436504790161,[(7,0x6040a8087204388464301a12170302)]),(37659079787028,[(6,0x310158201c0465400621090901)]),(38036769214617,[(2,0x22115082c)]),(12395548037274,[(3,0x52022210b024a)]),(73341266015648,[(2,0x38015110b)]),(30388011082025,[(2,0x302174802)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(67245418364290,[(20,0xe004e803340118203c0465202680913004908048112240710468605c142a09150488822540c0202810120)]),(37640576008707,[(24,0xe0006802b10018400c105e082b0115420aa04550116804b30099043481062083102a86014242a090504418185c092e04950141)]),(73985569756164,[(19,0x6401b08078109a084d040e81194043a0164c02e4207208a9021c481e208f09098410c122a06130143)]),(106226106246661,[(19,0x6801720038802c2016020a900d420aa0845020e8051208590204442e20430c068285c122a0257012a)]),(56977276875404,[(15,0x70013400d9002c20260832900b404a90244420a180108268223c0c2e048d0123)]),(35476896526605,[(12,0xc400e100f04174206a0845009a420512078844c40a60a15014a)]),(29275708268697,[(9,0x18107c0415203221150c0884164141e0897024a)]),(21168018478490,[(5,0x1a001a084420a60895024a)]),(58945005462174,[(4,0xc081e020e2049090a)]),(400716276127,[(3,0x6042684090907)]),(24412998514080,[(6,0x2840d21018842c2412104f0240)]),(91501327309089,[(3,0x700162209044c)]),(22942163683631,[(3,0x5012a2217024a)]),(130403930163,[(5,0x1a001c100c442e12170824)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29381020564866,[(23,0x700274019a008c2066080f01195006a405d0122600921009042481122811120388234302a1051050a822540c0202810120)]),(11252296942083,[(24,0xe0006802b10018400c105e082b0115420aa08250116804b30099043481062819104188154300a1215044a8185c092e04950141)]),(72336706540548,[(20,0xe0036801b200f8403c084d400e8213404ca0164c02e411514078903c421e208f09098410c0c2602870123)]),(9469083100677,[(15,0x6801720038802c2016020a900d4208a014482164081110b8810c301a0895012a)]),(18340914135304,[(10,0x3800d880ac103d201a804d210b8903c442a20490247)]),(55403203955721,[(9,0x19000c103d200a420b20458840430060493012a)]),(39389385792140,[(6,0x320058804a8034420a0a0d0447)]),(17850300739853,[(6,0x2840d40269081442262053050a)]),(45719985625614,[(6,0x280831104881642412104b044b)]),(28293814494736,[(3,0x5082e1053024a)]),(56365709410324,[(2,0x301090901)]),(99610091462809,[(7,0x6041ea009204a8812430220a0f024a)]),(85333267489438,[(2,0x302070446)]),(12760352233769,[(4,0xc085d200a84070909)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(59548870655362,[(20,0xe004e802308198203c0465012260092100902245022240710468480420a20a15048a8223c0c2202810120)]),(2456203919875,[(27,0x7002b40158803c2056082f0415808aa105d082a8209408aa022d0096601320869020c50322083102a8485420a2090504418185c092e04950141)]),(102126197052420,[(22,0x3400d9007c201e081b02135003a104504268119404c9805c840e411520438903c411e120708218284c122a02870129)]),(41464355691402,[(15,0x7001740078809c104e041b0105420aa083481022109102481834092a028d0122)]),(39393680765580,[(10,0x320058084a8055401a8095108284134111a06170246)]),(97017285129229,[(8,0xc400e100e810940269081448222053050a)]),(111676729854478,[(17,0x1a003c402e101f04078103a100d010642092086902044412205909048412c14120897024a)]),(5023059436306,[(5,0x18105c042500a622010484)]),(55262028414996,[(7,0x6202b081950019025c421212150901)]),(29275708530841,[(3,0x5009621070507)]),(91546426368154,[(4,0xc804d4016804f014a)]),(41352802640542,[(2,0x30207140b)]),(21293643375007,[(3,0x5401642131080)]),(100297422330145,[(2,0x3800b1104)]),(91998629974071,[(2,0x2810b1101)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 672, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 672, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 672, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup5d613002a1b9N1.H4 := by
  intro m hm
  change m ∈ ([1104, 1344, 1096, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1104
  · exact verified1344
  · exact verified1096
  · exact verified1216

end E19StarGroup5d613002a1b9N5

private theorem E19StarGroup5d613002a1b9N1.checked : E19StarGroup5d613002a1b9N0.H1 := E19StarGroup5d613002a1b9N1.main E19StarGroup5d613002a1b9N2.checked E19StarGroup5d613002a1b9N3.checked E19StarGroup5d613002a1b9N4.checked E19StarGroup5d613002a1b9N5.checked

namespace E19StarGroup5d613002a1b9N6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(30315264556160,[(21,0x1c00ad0056202b0817820ba1024c022500d2208908448222409714058845c242e104105038242c111606090143)]),(2087581274497,[(18,0x320098407c103e041e8419410ca0435010a4407140a8885c421212170825822540c320297012b)]),(68344930123138,[(22,0x38013a008c8066080f01194082a0244c012420120448a034480e208d0a0b8480420a20a15048a8223c0c2202810120)]),(88216919868803,[(17,0x18803c205604130115420ba022cc026501322099043481062419108c8820c282e09050124)]),(31756110697476,[(6,0x3400d9007a045501325017208b)]),(49796215213065,[(12,0xe003e400308038087a0444c002420b208a8486412220493012a)]),(12385242913546,[(10,0x3800ba003c0414a00a408114048883442121057024a)]),(624426328459,[(8,0xd000e040a820730019040c480a140b0245)]),(6307649762317,[(7,0x620068211408494014810a22150488)]),(55231849224720,[(2,0x31013024a)]),(1156860463377,[(5,0x120858881428260a0d0249)]),(21177145315482,[(2,0x301094108)]),(21293643375007,[(2,0x282130480)]),(19499556486560,[(2,0x2820d1043)])] [(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 807,
finish [(33158410550658,[(18,0x38013a008c101e0232808f3004908048112280d110088234282e1043050a82454111e06110120)]),(9053290464643,[(24,0xe0056200f08158104c0455082e808b40259804ca026441320869020c5032209910288505c242a105104828220c0c2e02830124)]),(32754276930564,[(21,0x19006c4036100f02134208a084d0132805930079101c822e2411104785014242612070822824540c2602870123)]),(50700097889797,[(16,0xd002e400710058402c0415082a821140289102c81022803120c8885c142e0881030b)]),(71667362169096,[(14,0x3800d8408c103e022a804d300294004842e240f110a88124209209070247)]),(56977401580553,[(9,0x19000c103e021e821521058485409260299012c)]),(91558673718026,[(4,0xd001c50122049024a)]),(10224636637453,[(6,0x31003420694044840a4105050a)]),(6673769957902,[(9,0x1900cc402e040e500120868882440b20a09024a)]),(9950805995793,[(4,0xc104d042e410b102c)]),(99337372701206,[(3,0x7001f40150906)]),(23376705446042,[(2,0x28211280b)]),(93141939528364,[(2,0x340090147)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(103529260268930,[(20,0xe004e80230407808ca023cc012420120448a034480e208d0a0b8480420a20a15048a8223c0c2202810120)]),(5369977541636,[(26,0x3400d9006c4036100f040d8109a1045023281074045a021d008e6017280b91044880e4213208b89044411e1405082182454051602870123)]),(107291274679813,[(15,0x7000b400b9001c4015082a805122059041c810220430a0c8282412120881030b)]),(48181304888329,[(13,0x19000c200e021e811140249800488264219204584854122204930124)]),(73968635157258,[(19,0x7001740078407c084e020a8415280394014880e420d20408a02442122049082b8223c0c1a04950122)]),(11356802880140,[(5,0x140899402c500a0a0d0446)]),(71174765796880,[(8,0xc404d0832804720848a014242a0a05024a)]),(27545139530001,[(7,0x60826810f108c8816428260a0d0302)]),(14580612423834,[(7,0x62002809140278842440961217014a)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(41975974215042,[(17,0x1c009d0046080f01194047908048112280d10468505c24021051050a8223c0c2202810120)]),(61829865374211,[(26,0x380159000c401e102b0401808aa0825022a808b40259804ca026441321049020c50322083102a8505c242a105104828220c0c2e04970141)]),(50700765144581,[(23,0x6801720038802c2016020a82114083a025500a24419208590204442e2095102185054142e091504408185c092a0257012a)]),(55276903930634,[(18,0x3800ba003c203d02226007280394014880e420d108488124241a105705068223c0c2a04810122)]),(19866958728590,[(17,0x18805c081d021e808322009043c81022819110488434411e20590a0a8482c209604950144)]),(806023702032,[(3,0x7001a50091107)]),(19848566524177,[(5,0x1c00ac104d042e4111108c)]),(61647908135698,[(8,0xc1056042b020b4029888044212090b0441)]),(109814400823449,[(3,0x6041e60092801)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 1567,
skip 479,
skip 1567,
skip 1567,
skip 483,
skip 693,
skip 399,
skip 626,
skip 495,
skip 721,
skip 725,
skip 407,
finish [(44155632728066,[(20,0xd0026202f08198203c0465401a80913004908048112280d12038823420ae1051050a82454111e06010121)]),(97014254240259,[(24,0xc401e102b0115500ca04550116804b30099404c8826420920869020c50322219104188154282e1215082882414110604970141)]),(23957658049540,[(18,0x3400d9007c201e081a8411408ca022d00b2601722039045c4822208f09098410c122a06130145)]),(27611007854085,[(15,0x6800b20038082a105500a2440b20859022c442e20430a0c8285c110206170129)]),(39385215536137,[(7,0x64003010f40889082c242a0493012c)]),(107984809171850,[(12,0xd001d082a500728029101c81022109082b81834092a02810122)]),(6307642946573,[(12,0xc804e20070807820ba10350212500521028a04c482220530508)]),(80866131991313,[(9,0x18801a0124423220590a098480c140a08970249)]),(98248719901087,[(5,0x1840cc1065012a42131080)]),(81665774921135,[(2,0x3040d110a)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 503,
finish [(88136139782146,[(18,0x34011880bc2066080f01194047980248402408914068901c411a1057082882854122a088f0300)]),(17849417040387,[(26,0x31007840ac105e022a84174104a04550116804b30099404c8826420920869020c50322083102a8505c242a105104828220c0c2e04970141)]),(45718589974021,[(19,0x6802b10058082a1065082a821140289102c820e408b120c8885c40861419050b8245411020257012a)]),(92161773669385,[(12,0xc200e081f02198087a0444c002441320458485412220493012c)]),(65161806813962,[(15,0x6800e841540889401ca00a44072106902045012220d1084881240c1a04950122)]),(15172438668301,[(8,0xd0016100e810928028903c40b20a15014a)]),(31925569993359,[(8,0xc10550112808312068880c411a12130129)]),(12980108436368,[(2,0x34009090a)]),(19847475972881,[(11,0x608268217108c8845c40ae1413090282834110e04930142)]),(108155007668374,[(10,0x302094207a023d009a280d1201882142806104b0442)]),(30374683353241,[(4,0xc083ca0062115082c)]),(40968891490458,[(3,0x6100222050829)]),(72678560703134,[(2,0x302071024)]),(54268254790047,[(4,0xc403e103280951080)]),(32437258344737,[(2,0x280491087)]),(53887377790006,[(2,0x30201208c)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 578, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 578, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup5d613002a1b9N0.H2 := by
  intro m hm
  change m ∈ ([1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1216

end E19StarGroup5d613002a1b9N6

private theorem E19StarGroup5d613002a1b9N0.checked : E19InsideTwelveTwoGroup375e837415b2N0.H1 := E19StarGroup5d613002a1b9N0.main E19StarGroup5d613002a1b9N1.checked E19StarGroup5d613002a1b9N6.checked

private theorem checked : E19InsideTwelveTwoGroup375e837415b2N0.H1 := E19StarGroup5d613002a1b9N0.checked

end E19InsideTwelveTwoGroup375e837415b2N1

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup375e837415b2N2

private def H1 : Prop := ∀ m ∈ [800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

private def H2 : Prop := ∀ m ∈ [1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

private def H3 : Prop := ∀ m ∈ [1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([800, 1184, 1288] : List Nat).all (fun m => (([800] : List Nat).contains m || (([1184] : List Nat).contains m || ([1288] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19InsideTwelveTwoGroup375e837415b2N0.H2 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([800, 1184, 1288] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19InsideTwelveTwoGroup375e837415b2N2

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup375e837415b2N3

private def H1 : Prop := ∀ m ∈ [3088, 1284, 1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 800] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104, 1216, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 800] ++ [m])

private def H3 : Prop := ∀ m ∈ [1296, 1344, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 800] ++ [m])

private def H4 : Prop := ∀ m ∈ [3200, 3328, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 800] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1096, 1104, 1184, 1216, 1282, 1284, 1288, 1296, 1344, 3088, 3200, 3328] : List Nat).all (fun m => (([3088, 1284, 1096] : List Nat).contains m || (([1104, 1216, 1184] : List Nat).contains m || (([1296, 1344, 1288] : List Nat).contains m || ([3200, 3328, 1282] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup375e837415b2N2.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([800] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 578, 800] [1096, 1104, 1184, 1216, 1282, 1284, 1288, 1296, 1344, 3088, 3200, 3328] [8, 8, 8, 8, 210, 0, 0, 808, 808, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 1568, 480, 690, 388, 1568, 694, 400, 627, 722, 408, 0, 504, 594, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup375e837415b2N3

namespace E19InsideTwelveTwoGroup375e837415b2N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44705430517762,[(22,0x34009880bc101e023288154048a010c8402410520448a034420a208d0c0a8505c20ae1051050a82454111e06010121)]),(24473054125572,[(23,0x6801b200f8403c1035400e88014208a04650116500521099045c810e208f0a038484c20860915030981244090e028b0129)]),(31459294881285,[(18,0x340059001c4016020a900d420aa01448216408b110b882544086180d0a0c8285c122a06170129)]),(68347310637448,[(13,0x1808aa40351006810d402494004842e2805110a8841c408a0a030247)]),(42065266740745,[(11,0x6201f08038207c043d200a8111204588444302a12190249)]),(9707534389900,[(16,0xc8016083301095002a402d022a809528058a014442e18010a0584834141a088d0146)]),(812228391949,[(11,0x6200708075008a1035009a4085140388844422220530a07)]),(84714363968273,[(8,0xc400d081e8049108c88164240608870142)]),(66883927912472,[(2,0x304171023)]),(102829369631135,[(2,0x280951025)]),(83692999484847,[(2,0x222150822)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44705430519170,[(23,0x700274019a008c101e02329011440aa044500a24201208290224501a21050c0a8505c20a20a15048a8223c0c0202810120)]),(71752186762372,[(20,0xd0036401b100d8403c1035100284194103a04650086421321039045c810e221309098410c122a06130143)]),(68285057728776,[(21,0x1c006d0046081f01154806a2055021a804d28009085c812a28031105884144092140105058220c0c1e04930125)]),(21054671624970,[(11,0x6101f010541069401481022109082b8243c111e04950122)]),(30941351852175,[(13,0x18080a105d042e500f208188464408a140305098240c091202890129)]),(109101476109456,[(7,0x6100a901310238604c283204950147)]),(84715446062609,[(16,0xc805e040a840f410ba043ca02e410b20438a064423220490c0684124141a088d0122)]),(44034720737557,[(5,0x19006c4025201e28051083)]),(55938867933337,[(7,0x6041e900b402588824302a140d024a)]),(64059710202010,[(8,0xc804e20025017102585064142604990249)]),(68428271566240,[(9,0x1c00ac401602162805108288114241208930240)]),(59753012943137,[(2,0x310090126)]),(1697083365668,[(2,0x302090480)]),(49865664103717,[(2,0x302114406)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(27113244474754,[(21,0x1c009d006680230407808ca405d01224201208290224501a2105104686054282e1051050a8223c0c0202810120)]),(71784803243012,[(21,0x1c006d0036401f08078109a8065400e84194109a026500b24207208b8a03c421e208f09098410c0c2606070123)]),(57846919964165,[(21,0x1a005c800e200b08058082a800d082a821140289042c81022803110b88454412a18150a0684134112a0619012a)]),(24319641780488,[(18,0x3800da008c2056081f01154806a0134a002420b204a8882c4092140109058282c0c1e048f0125)]),(57595868482569,[(11,0x64003100f8401c103d40029005210588404302a0493014c)]),(36095813294732,[(13,0x19002a8055401a809528058885c420a2085090682834111e088d0146)]),(19504261620749,[(6,0x3100341069404440a61803050a)]),(45223917260174,[(13,0x18805c081d08068083280590434810220590a0a8412c110a04950144)]),(30561557227024,[(6,0x28419410b9402450160a0f024a)]),(102807702327830,[(6,0x3040d810ba40450412804d0142)]),(84738458034846,[(2,0x302070c05)]),(13323584325935,[(2,0x284150c02)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N3.H1 := by
  intro m hm
  change m ∈ ([3088, 1284, 1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3088
  · exact verified1284
  · exact verified1096

end E19InsideTwelveTwoGroup375e837415b2N4

namespace E19InsideTwelveTwoGroup375e837415b2N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(45295189922820,[(23,0x6401f08078206c08354032a0074208a04650132805928039084c840e411720438823c24261207082182454091602870129)]),(49051497702917,[(19,0x6801720038802c2016020a900d420aa041d00a2410b20408885c412a20430c0685064122a06170129)]),(53413641753991,[(20,0xe002680331005840cc1045402684114089a024d00a65017210b90424502a140509018242c091202810121)]),(44685748048524,[(18,0x380099002c10660212a005408aa025500aa500b14028885c410a18010a0584834111a028d0123)]),(74542022239760,[(7,0x6081a9015404b940248112280b030c)]),(37006244987412,[(20,0xe0066202b08018201c04654006808f280a9085c82124103204b8842440a21815090a8480c110606130145)]),(57896708103320,[(3,0x4408e1803024c)]),(14594571292826,[(9,0x18084a40450822804f11028842c20a60895030c)]),(76124404792736,[(6,0x3801580858885c422e140f0240)]),(47299692825260,[(8,0xe002680130209140988114302e10570442)]),(73448270182702,[(3,0x5202e420d0244)]),(67158258890175,[(4,0xc0804421214030123)]),(52869346136137,[(4,0xd000e041e9013108a)]),(65567441040378,[(2,0x290050148)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(106278081281410,[(21,0x1c009d006680230407808ca02448402410520448a034420a208d0a0b8480420a20a15048a8223c0c2202810120)]),(98174827140100,[(23,0x6801b200f8403c10360426a0195003a104504268119404ca0164a00e4207208b9021c411e121309038410c122a06130143)]),(66323250416649,[(14,0x320018401c103e021e821540889082c81162219090a8244409260299012c)]),(42014111505290,[(18,0x3800ba003c0836020aa00b420aa0834a00e500520408842440921057048781834092a028d0122)]),(12969371084304,[(17,0x18809c2016022a8419410aa045d012e80472804908548112280b0a0c8283c112204950127)]),(54598431031828,[(20,0xe0066202b08018201a800d0212808f4023940548206220b10848814428261203082382214110606130145)]),(61985544548505,[(6,0x3020f42058a0244412140d044b)]),(23962965647775,[(8,0xc8066201ea00b10258503c142e0901044b)]),(102805734086945,[(2,0x241090248)]),(32870090113326,[(4,0xc404c841a20871027)]),(59755966577491,[(2,0x340131102)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44705463876994,[(23,0x700274019a008c406610330407808ca8035012242012082902245022210510468605420a20a15048a8223c0c0202810120)]),(107828439157262,[(21,0x1a003c80662017080f8203c081d10068209404194004821a4081140c8821440b21209082582824112e060f0242)]),(4166835658256,[(17,0x1a004c404e100b040d808aa040d00aa501521048a02c241e1055050782244092a028f0127)]),(38219598413844,[(16,0xe00660212a0034400a043ca02a409710848811c300212150901824040c2604850125)]),(97154652953110,[(19,0x7001f4015900bc201e081a81014042a0134a02a421520468882440a618070480822140c1204830142)]),(13332253122713,[(6,0x3020f8082a8025041e21070c08)]),(92704993760666,[(9,0x18800c04251022804f2084888144216208b0829)]),(40940074646944,[(4,0xa0835009a40850482)]),(13950759799971,[(2,0x3020b4089)]),(83604533780772,[(6,0x320078103a2004842a0901012a)]),(27781999398315,[(2,0x2880d0143)]),(91280292160172,[(2,0x3020d4021)]),(11022321863085,[(2,0x2810d1041)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N3.H2 := by
  intro m hm
  change m ∈ ([1104, 1216, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1104
  · exact verified1216
  · exact verified1184

end E19InsideTwelveTwoGroup375e837415b2N5

namespace E19InsideTwelveTwoGroup375e837415b2N6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(62316943904130,[(22,0x38013a00cd0046080f0119440aa024500864201208290224501a210510468505c242e1043050a8223c0c0202810120)]),(53687999500940,[(15,0x680132005820cc042520168115404a9402c500a20850c008502c111a028f0123)]),(73992264474128,[(18,0x3800da004c404e100b0115480aa106502068097210490424811228050a0c82814112204950127)]),(84714363968657,[(18,0x320178102c0455081e810f40249405c82162819108c8821c40b2180d082482834110e06050142)]),(107374989165076,[(20,0xe000e400710158400c100d080681094047a010ca02a4217204b8842440a220430c0a84854240606130145)]),(100630191772182,[(9,0x18403a4045101e804d108088214241206090241)]),(110845064918168,[(17,0x1a008c804620070417808ba204d0822804d280890244412220470c018243c0c2a04990128)]),(11364755853466,[(5,0x18400a404440961053024a)]),(76124446735776,[(8,0xe0055010e420310228503c241209050144)]),(68549072410913,[(2,0x290150487)]),(6803397196963,[(4,0xc082d202a40910a0a)]),(72609417503012,[(5,0x18103a2004209209010248)]),(10850400965041,[(2,0x3020b4042)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(62297616039298,[(21,0x1c009d006680230407808ca404d01224201208290224420a208d0c0a8505c142a09150488822540c0202810120)]),(4002459256195,[(20,0xc4006102b04018104c04550412808b40259404c821a408311048820c40aa121504828220c0c2e04950141)]),(71786546500612,[(20,0xd0036401b100d8403c1036042684194103a0465010e805921039045c810e208f09098410c122a06130143)]),(110624148858373,[(17,0x1a005c800e200b08058082a4035082a82114083a0144442e20430c0685064142e0257012a)]),(37096718709005,[(15,0x7002f20118801c201d081a8211402694014840a221510898814c142a0891012c)]),(64073178383251,[(7,0x700128111280a88444408e12050823)]),(33123462095001,[(14,0x3800b9002c083e020a900b108a8810430321815082c8283c112e04950120)]),(20160848875674,[(4,0xc20050212210b024a)]),(23279127213472,[(6,0x3010b40859080c241208870240)]),(81405510525220,[(2,0x340070248)]),(105670166911273,[(4,0xc085c442614050821)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(26582811819394,[(19,0x700274019a008c101e02329013440aa023c820a4089140688234282e1051050a8223c0c2202810120)]),(13451336975747,[(24,0xe0006802b20018800c200608030209808aa20150116804b28099043481062819104c88154242a090504418185c092a02830124)]),(77096199913736,[(17,0x1c006d0046081f01154806a2055009a5001210590254500a220b10248500424160a0b0247)]),(55687408851722,[(5,0x1840790834410a09110447)]),(109176638645776,[(16,0xd002620270805808aa4055042e809728049083c8112280b110785064120a0891024a)]),(14346032892177,[(19,0x6403320178209c0455081e8217280b9042c810e2819110288164240a10490506822340c0a04930124)]),(1845528643604,[(15,0x700072003880ac206608070109480aa100d011e804320818882c408618010145)]),(97138349675030,[(3,0x6042e90110a08)]),(102392694972569,[(6,0x3020f10448605420b2060d0120)]),(109804329410975,[(7,0x60426840941099084c300e09010244)]),(1699230849316,[(9,0x1a007c8026100e8405410290854412210590489)]),(4130836470695,[(4,0xc80148126180f0a0a)]),(36028707704235,[(2,0x340150c0b)]),(83756325765422,[(2,0x310130501)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N3.H3 := by
  intro m hm
  change m ∈ ([1296, 1344, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified1344
  · exact verified1288

end E19InsideTwelveTwoGroup375e837415b2N6

namespace E19InsideTwelveTwoGroup375e837415b2N7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44705426847746,[(21,0x1a00cd0046080f01055009a2055040280912100904148112280d104686054282e1057082882854122a088f0300)]),(35996600480781,[(20,0xd0016402708074206a0845009a5011210290214500e2215108988444412620530a0784164142a0911012c)]),(48147342711696,[(18,0x340098402c1036022a84194107a040d012e4209140585064241e105505078224409320495012a)]),(31938887928593,[(21,0x1900cc805e08270205808aa2035081e810f280b9042c810e2819108c88164301a1049044b81814092602850122)]),(37109324202644,[(20,0xc804610030403808ca800d0416810f4047a011ca02a410920819025c441621090c0a84854240608830309)]),(61994316202137,[(5,0x15004a010444120495012a)]),(89312809113884,[(4,0xa205d100a220b0902)]),(92400626802980,[(5,0x18103a8024a01214090480)]),(56907396242343,[(3,0x6040280471046)]),(30085446083244,[(9,0x1a004c2055008620530a0c84814120204990147)]),(89087565515181,[(3,0x5021a20830908)]),(67814212501806,[(2,0x2a001014b)]),(97142542218420,[(2,0x2808d1021)]),(65773844074566,[(2,0x3020b404a)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(88685895628802,[(20,0xd0066802310178203c04650402808f2100904148112280d108288234302a1417082882854122a088f0300)]),(49051480925701,[(21,0x1a002c4016020a900d420ca10550422810740289042c81162217104a8810c301a1419050b824540c2e0257012a)]),(77249638829577,[(16,0xc403e1007040f810ac043d200a821921059022c442a2115102a8605424320493012a)]),(109015601847050,[(17,0x1a003c203e020a880f41069401ca00a408110848821440ae105704878223c0c2a04950122)]),(89652077869711,[(20,0xc0405102284174044a020d00ae500f2109904644406211910468811428061213050982224091202890129)]),(109187661209744,[(16,0xd0026202708058107a405502068097280490854502a210310258483c112204950147)]),(84715446061841,[(11,0x6040a880d4207a043c821628190c0684124092602850122)]),(10617965920788,[(2,0x308012081)]),(98832209420695,[(6,0x304154087a013ca0262805014c)]),(79303034675353,[(5,0x18107a402d008228111044)]),(75942735848094,[(6,0x3080781038505c242a090f0141)]),(39624068669732,[(2,0x304034400)]),(18436521659819,[(2,0x222070821)]),(30085463679660,[(2,0x308154021)]),(96884439763250,[(4,0xc4036102288054202)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4626312126849,[(21,0x19004c203e081f020f480ca101d021a808528019040c81322815110b8502c242e104b050a8226409320297012b)]),(18317151452546,[(22,0x38013a00cd004640330407808ca2055011e4201208290224501a208d0c0a8505c20a20a15048a8223c0c0202810120)]),(5754755581187,[(18,0x310018400c0825200e880540459404c821a4083140c8820c242a090504418185c092e02830124)]),(48696695196681,[(13,0x1c007c200e021e90054209a0444841622190c0a84864122206190249)]),(12247837514506,[(17,0x1c005d001e101f01054407a0834a00e500520408a03c42122085082b824440c2a04950122)]),(812239302925,[(11,0x6200704174806a10350422810921028885442222091050a)]),(18288401714574,[(2,0x288031104)]),(55346517869459,[(4,0x88444282a12050144)]),(10617965920788,[(4,0xa023c421218150441)]),(105691296964761,[(3,0x6041e21070c0a)]),(40914130849946,[(4,0xc804d04224103044a)]),(23348291681696,[(2,0x2820d0a07)]),(33062831489826,[(3,0x6801684011104)]),(28628952391972,[(3,0x6800e90094082)]),(21289420989100,[(2,0x340090902)]),(17977706591412,[(2,0x282010c04)])] [(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 800, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 800, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 800, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N3.H4 := by
  intro m hm
  change m ∈ ([3200, 3328, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3200
  · exact verified3328
  · exact verified1282

end E19InsideTwelveTwoGroup375e837415b2N7

private theorem E19InsideTwelveTwoGroup375e837415b2N3.checked : E19InsideTwelveTwoGroup375e837415b2N2.H1 := E19InsideTwelveTwoGroup375e837415b2N3.main E19InsideTwelveTwoGroup375e837415b2N4.checked E19InsideTwelveTwoGroup375e837415b2N5.checked E19InsideTwelveTwoGroup375e837415b2N6.checked E19InsideTwelveTwoGroup375e837415b2N7.checked

namespace E19InsideTwelveTwoGroup375e837415b2N8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(5936278720897,[(20,0xc8026101f040f8107a20350432810d40429800ca006440720818a054442e12170825822540c320297012b)]),(64496673176962,[(24,0xe004e80232019880cc2066080f01194082a0244c01244092100902245022240710468605420a20a15048a8223c0c0202810120)]),(64639614848009,[(14,0x320018807c200e021e88034088980048416408b0c0a8486412220493012a)]),(12945736145674,[(23,0x7001740078809c203e082701054106a0204a00e500522039083481022809110688424410a105704878223c0c1a04810122)]),(6859553353997,[(5,0x128028904442260a150245)]),(39659912699278,[(12,0xe001e200f02094401a080c821e4081120a88434411e120b024a)]),(35441487291920,[(5,0x1a004a085c42161813090a)]),(1706624698641,[(4,0x90444440a180d0506)]),(89805713859346,[(4,0xc082c420e09090140)]),(45450201760659,[(2,0x241031046)]),(24037938958870,[(4,0xd0056042e880f0c03)])] [(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 807,
finish [(29311093128578,[(22,0x38013a008c406610330407808ca023d00a6600922049080481122811110088234302a1051050a82454111e06110140)]),(11252330496515,[(22,0x380018800c2006082f01154402a022d0096601328099104c84124083140c8826440a2121504828220c0c2e04970141)]),(75515518615816,[(16,0xe0036202b08118207a2055009a5001210b9045c812a28051207888544092060f0247)]),(53075766745866,[(19,0x7001740078809c203e0827010544079801ca00e440720408a024482a204904878223c0c1a04950122)]),(39657631255054,[(18,0x320198103a200d01064209208790204502e24151047881642412104b05048245c112e0609024a)]),(10502717714705,[(18,0x34015900cc805e0826821740249405c8222408714068906440b2180d090284124110e04930124)]),(2498221195284,[(9,0x19001c0424a02a441720818900c24060a0b0145)]),(98237857403414,[(4,0xc085d009a6013280a)]),(97444892647577,[(8,0xc083e020a820f280c91054411218110120)]),(71131196400286,[(2,0x28085012b)]),(107594467785119,[(2,0x3100f4109)]),(20049353706912,[(3,0x5041a60030489)]),(53556800717987,[(2,0x2880b1101)]),(5547798337828,[(2,0x308074102)]),(73882469139370,[(2,0x241131046)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(64516000517506,[(22,0x38013a008c406610330407808ca02450086600922049080481122811120388234242e1043050a8223c0c0202810120)]),(59629751600515,[(23,0x7000310018400c0826022a88054045a012cc026501322099043481062819108c8820c40b22055090482414110606170141)]),(75480430091018,[(16,0xe002e800f080f8109c0415101e6007280394014841a411110848415c121e04810122)]),(14096916517516,[(22,0x3400d9002c1065101a8115404aa0234c00a500b220c9044481222805120288214300212170506822340c2e028d0123)]),(28644659546385,[(12,0xe0056802b20178209a043c50322119102c86034240a0a0d0249)]),(108027689976340,[(12,0xc800e202b0801808ca043d008e8043210b8810c302a10470242)]),(94405873646102,[(4,0xc085d020224130c03)]),(83907166352536,[(3,0x6082e24070487)]),(75907952582948,[(2,0x320090480)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(64496672652674,[(21,0x1c009d0046203308198203c04650122600922049080481122407104686054142a09150488822540c0202810120)]),(63935875745155,[(22,0x380018800c200604130115408aa022d0096601328099104c8106241911048820c40b22055090a82414110606170141)]),(40448453415940,[(21,0x1a006c803e100f040d8109a081d0232809940239805ca02e441122039045c481e220710478811c208609150123)]),(111173907293701,[(14,0x320038802c2016020a82114083a014482164081110b8810c30120a17030b)]),(41857739393550,[(17,0x19003c402e100f0207408698004a002420920869020440b2180b09048412c112e0609024a)]),(88217198110224,[(10,0x3800da004c0455042e8047210a8485420a60891024a)]),(19298810743057,[(17,0x1c00ad00560826821740249405c82224087108c86034240a104905068221c0c0a04930124)]),(24037133670934,[(9,0x1900bc201d011e4403210a88434121a04830142)]),(27076148142233,[(4,0xc083e020a21150907)]),(23367041734042,[(4,0xc400602122109024c)]),(2041393783199,[(2,0x24101014b)]),(88889450322209,[(2,0x210550148)]),(27682038153518,[(2,0x2220f0244)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 1567,
skip 689,
skip 1567,
skip 1567,
skip 483,
skip 693,
skip 399,
skip 626,
skip 495,
skip 721,
skip 725,
skip 407,
finish [(38108318611458,[(23,0x680231017840cc101e0232a00d440aa0244c01244092100902245022240710468605420ae1051050a82454111e06010121)]),(99213260718595,[(21,0x18800c2006022aa0194402a022d0096601328099104c84124083140c8886441062055090a82414110604970141)]),(63399374193032,[(19,0x6400b10158408a200d021a8093402494004881e4217208b90254500a240f110a88114140609070247)]),(14096919138956,[(20,0xd0046801b2005820cc044d400a8115404a98014a0164111140289014410a18010906822340c2e028d0123)]),(6859542344717,[(16,0xd0016200708074408a022d009a5011220290814810a221510898814c1422048b012c)]),(101230829766670,[(9,0x1900cc1054821a205909058412c0c1e04950144)]),(81415829347089,[(10,0x30115402b8846440b2180d09018221c0c0a04930142)]),(28862852776468,[(4,0xc100d021e21090823)]),(4742329152664,[(2,0x304174024)]),(14570948711834,[(3,0x6083222050829)]),(101799890912162,[(2,0x222090c07)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 593,
finish [(90884868357506,[(21,0x1a008c4066103304078100c0465011e60092204902245022240710468605420a20a15048a8223c0c0202810120)]),(20048423518723,[(21,0x18800c2006082f0115440aa022d0096601328099104c84124083140c8820c40aa121504828220c0c2e04970141)]),(61863271930634,[(20,0xd001e202704138082a083502226007280394014880e420d20408a024441a21091042881240c1a04950122)]),(105815591465229,[(16,0xc201d042281094045a0134a00a420512088885442262053082c82854122208910245)]),(77041565175054,[(18,0x3100b840bc081d100682094087a020ca002410f140c89054421a205909058412c141208970144)]),(30379381668495,[(11,0x6800704158080a2045008a4103110188234242604890129)]),(9114637982608,[(2,0x34009082a)]),(11270666732052,[(9,0x18105a082d021e8047208188424302a06130242)]),(107055496040598,[(2,0x242150c03)]),(40959227778458,[(2,0x241131102)]),(71132370805406,[(2,0x220490c05)]),(22635050042274,[(2,0x222090c07)]),(40723580494116,[(2,0x282050480)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 578, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 578, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N2.H2 := by
  intro m hm
  change m ∈ ([1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1184

end E19InsideTwelveTwoGroup375e837415b2N8

namespace E19InsideTwelveTwoGroup375e837415b2N9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 1567,
skip 479,
skip 689,
skip 1567,
skip 483,
skip 693,
skip 399,
skip 626,
skip 495,
skip 721,
skip 725,
finish [(66227869942275,[(48,0x9404c110644130441908241106410d0441888641106205504418485411071001030bc20040c2f0115030ba20140c2e808b030ba012c0c2e6013030b9404c0c2e410d030b8a0640c2e2083030b881540c2e0905030b8220c0c2f1001024bc2004092f0115024ba2014092e804b024b9804c092e5013024b90824092e410d024b8a064092e2219024b88154092e1215024b82414092f10010141c2004050704170141c0454050688050141a012c0506601301419404c0506441301419043405062819014188154050609050141),(48,0x9104c4432410d110cc4004410708011041c105c410701151041a20144106804b10419404c410644131041908244106410d1041c400440ab0801102ac105c40aa8805102aa022c40aa5013102a9104c40aa4209102a9043440ab0801090ac105c242a8805090aa022c242a804b090a9804c242a4413090a90434242a2819090a8820c242b10010482c105c120a808b0482a012c120a601304829404c120a4413048290824120a221904828820c120a2055048284854120b10010441c105c110701150441a012c110660130441),(48,0xc2004c02704173009c0454c02688053009a022cc026804b3009c2004a02704172809c0454a02688052809a022ca026804b2809c4004882708012209c0454882688052209a022c8826804b2209c4004841308012104c105c841301152104a20148412808b2104a012c841310012086c2004821b04172086a2014821a808b2086a012c821b1001140cc105c50330115140ca022c5032804b140c9404c50324413140c908245032410d140cc400444330801110cc105c44330115110ca20144432808b110ca012c44325013110c),(12,0xc4005100b04174402c0455100b10014045c2005011704174045c0455011710014025c2005009704174025c0455009710013009)]),(22274019859972,[(48,0xc8035010f200d4023a401cc01f200d2203c8034842690072109c8034822e9007208ba401c411f010d1023c80342427010d09098811c2427200d0823c1034208f010d0823a2004208e808b08239803c208e421308239045c208e208f0823c8034122a9007048a8411c122b200d0309a401c0c2610470309c80340922900702488411c0923200d0145a401c051610470145c803404a7100d0129c201c04a7040d0129c043404a690070129a200404a6808701299803c04a6440701299045c04a6208701298245404a604910129),(4,0xc8035200f040d4803c0435200f200d4400)]),(108733679214981,[(48,0x9022c48334005110ba4034442e8415110b9022c442f40050a0cc800c283301050a0ca0144283241070a0c9022c283228030a0c8885c283340050826a1054209a440b08269022c209a2803082689064209a22170826d0014142f2003050bc4014142f0105050ba4034142e8415050ba0144142e440b050b9041c142e408b050b89064142e1419050b84134142f40050483a1054120e408b048389064120e14190483d00140c2e408b030bd001409320a17024cd001404a6841501299022c04a6280301298906404a614190129),(24,0xd0015201b4005420ac800d082b1005420ac0415082b40054028a4034881684152083c800c811710052045c04148116900d2045a1054811680512045d00145006900d1401a10545006408b1401d001448331005120cc04144832900d120ca014448324107120c)]),(109013454363402,[(14,0xd001d101f080f2040a203c8103080f120aa203c482a5005120a90834482b40071042d001c111e24150447d001c0502241501409401c048a088f0122)]),(11897968759436,[(29,0x340114046c8014a01704192048a0234480b400d0c00c8014300304190c00c044c3002808d0c0098014300241110c0090244300224050c008885c300220850c00a20042816808d0a0598014281620850a05c1064141a8095050698014141a500b050688214141b200504468502c111a180101468502c051a18010123)]),(1361986826509,[(11,0x308074806c201d081a840d2802a1034840a840d1045a403440a6840d10298814c1422900d0448a10341122840d0148)]),(6124673735950,[(9,0x24081102cc203c282a42090a0a88164282a8415090590204241624150905c203c2096104b044b)]),(53375072848145,[(2,0xd005440b340150901)]),(94389570376214,[(1,0x2840f3009)]),(5291816531096,[(4,0xa1044300680490c018600c0c2a1803024c)]),(111463665635481,[(1,0x220490c0a)]),(99358968953247,[(2,0x9100c300e42130c03)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 503,
skip 593,
skip 1703]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 1288] tree1288 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N2.H3 := by
  intro m hm
  change m ∈ ([1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1288

end E19InsideTwelveTwoGroup375e837415b2N9

private theorem E19InsideTwelveTwoGroup375e837415b2N2.checked : E19InsideTwelveTwoGroup375e837415b2N0.H2 := E19InsideTwelveTwoGroup375e837415b2N2.main E19InsideTwelveTwoGroup375e837415b2N3.checked E19InsideTwelveTwoGroup375e837415b2N8.checked E19InsideTwelveTwoGroup375e837415b2N9.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup375e837415b2N10

private def H1 : Prop := ∀ m ∈ [784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

private def H3 : Prop := ∀ m ∈ [1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

private def H4 : Prop := ∀ m ∈ [772, 1282, 1284, 1296, 2688, 2816, 3088, 3200, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([784, 1104, 1312, 772, 1282, 1284, 1296, 2688, 2816, 3088, 3200, 3328] : List Nat).all (fun m => (([784] : List Nat).contains m || (([1104] : List Nat).contains m || (([1312] : List Nat).contains m || ([772, 1282, 1284, 1296, 2688, 2816, 3088, 3200, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup375e837415b2N0.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([784, 1104, 1312, 772, 1282, 1284, 1296, 2688, 2816, 3088, 3200, 3328] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup375e837415b2N10

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup375e837415b2N11

private def H1 : Prop := ∀ m ∈ [3088, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 784] ++ [m])

private def H2 : Prop := ∀ m ∈ [3328, 1284, 1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 784] ++ [m])

private def H3 : Prop := ∀ m ∈ [1104, 1216, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 784] ++ [m])

private def H4 : Prop := ∀ m ∈ [1184, 1312, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 784] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1096, 1104, 1184, 1216, 1282, 1284, 1288, 1312, 1344, 3088, 3328] : List Nat).all (fun m => (([3088, 1344] : List Nat).contains m || (([3328, 1284, 1096] : List Nat).contains m || (([1104, 1216, 1288] : List Nat).contains m || ([1184, 1312, 1282] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup375e837415b2N10.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([784] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 578, 784] [1096, 1104, 1184, 1216, 1282, 1284, 1288, 1312, 1344, 3088, 3328] [8, 8, 8, 8, 210, 0, 0, 264, 808, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 1568, 480, 690, 388, 484, 694, 400, 496, 1696, 408, 0, 504, 594, 1704, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup375e837415b2N11

namespace E19InsideTwelveTwoGroup375e837415b2N12

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(31459298547205,[(48,0x8810c241b40050504c800c141310050504a4034141284150504a01441412500d05049102c1412410b05049022c14122043050485064141340050484c800c121310050484a4034121284150484a01441212500d04849102c1212408b04848810c1212141904848483412134005030bc800c0c2f1005030ba40340c2e8051030b940340c2e410b030b9022c0c2e2043030b860340c2e0909030bd001404ab2003012ac401404aa900d012aa105404ae500d012a9102c04aa410b012a9022c04aa180d012a8506404aa0909012a),(48,0xc800d00a310054028c800ca01a84152806a0144a01b20032205c40148816900d2205a0144881720032085c40148216900d2085a1054821680512085c800c811710052045a4034811684152045a0144811740051021c40144086900d1021a10544086500d10219102c4086410b10219022c408740050c06c800c301a84150c06a0144301a440b0c069042c301a408b0c068810c301b40050a0cc800c283280510a0c9042c2832408b0a0c8810c283340050906c800c241a84150906a0144241a440b09069042c241a408b0906),(6,0xd0015201b20034806d0015082b2003420ac4015082b40054028)]),(72311422470407,[(48,0x90424482240971208c2024409f01091027a2024409e81091027a024c409f08090901c04242406a0130901a2024240681090901a024c240624110901a804c12128093048489044121340170244a804c091288130244a04340912805302449405c0912204f02448480c0912090b0244d0024050308090140c04240502a0130140a2024050284130140a04240502805301409405c050244170140904240502241101408813c050209090140c2024048701090121a804c048688090121a042404868093012189044048604890121),(42,0xd0025402708095009c0425402740174404c0425102708094209c0425082740174084c2025021b40094049c2025012701094049c202500a701094029c2024a02f0109280ba804ca02e8809280ba0424a02e8093280bc2024882f0109220ba804c882e8809220ba0424882e8093220ba804c821288132084a024c82130809204bc0424812ea013204ba2024812e8109204bd0024482308091208c0424482288091208a0424482280931208a014c482250171208)]),(40415970463241,[(31,0x320014088c403d0223040f4088c103d00ab0803208ac103c822b040f2045c403c422308031088c103c4222805510889022c4223040f0c0ac043c302a81110c0a88444302b08030a09c043c282681110a09884442827040f090c88444243320010249c403c092708030249c043c09264115024988444092618150249c103c04aa2111012a)]),(27369042725649,[(48,0xc805c208704130821c04542086880d0821a103c2086810f08219104c2086410b08219021c20862413082188464208620870821c104c141b01150506a043c141a2413050688464141a208705068410c141b4015044bc8064112f1003044bc104c112f0115044ba103c112e810f044b9104c112e410b044b8904c112e2119044b8410c112f01150302a20340c0a810f0302884640c0a208703028410c0c0a089703028410c09260a0d0249c805c050b10030142c104c050a211901428600c050a104301428821c048a08970122),(23,0x320174406c400d101b04134406c104ca02f10031209d00544232880d108ca103c42325017108c9104c423340151043c400c410f04131043c0454410e880d1043a103c410e810f10439405c410e441310439042c410e24130c018821c300740150821)]),(3093865444504,[(11,0x340111409c400c5027010f1409a1044502681091409a01245026408514098a04c0c2a2813024c8a04c050a28130128)]),(111351594552730,[(16,0xc4005401708014808c0425202320134048c4005012290111085a0244421708011045a40444116804f10458822c242f08010829a802c20a680910829a802c142680910509)]),(101557992202655,[(10,0xc106540170419404ac1064500e809514039100c500f04191025a802c300e80950c038a01c241f04190480)]),(9054237441440,[(9,0x2a0050a07a021c281ea0050443a0134110e205104438503c110e12090443a021c0c0a140f0143)]),(77060879287202,[(5,0x2900f04469404c111b080d0303a403c090e900f0144)]),(83604534001956,[(4,0x9403c5002411314008a004209210490489)]),(72163009437993,[(1,0x304074806)]),(84791840221487,[(1,0x2a0070306)]),(44717922623920,[(5,0x290071407a2034280e280f0a038824c280e2093048c)]),(71853771283636,[(1,0x290191207)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 578, 784, 3088] tree3088 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(71614615165956,[(48,0xd00341403200f0500c1034140290070500a0464140280870500a011c1402440705009045c1402208705008811c140210430500d0034122b200f048ac1034122b0213048aa401c122a8213048aa021c122a8047048a9101c122a2087048a8811c122a1213048a8410c122b400d0309c803c0c2708070309a401c0c2681190309a021c0c26804703099045c0c26208703098811c0c2610430309824540c27400d0129c803c04a708070129c103404a690070129a046404a6808701299101c04a6411701298821c04a609150129),(48,0xc803c822f0807208bc1034822f0213208ba401c822e8213208ba021c822e8047208bd0034410f08071047c1034410f02131043a401c411e82131043a0464410e8059104391044410e41171043d0034408f040d1023c084c408e82131023a0464408e8099102391044408e41171023d00342427200f0909c201c2427040d0909a0464242680870909a011c2426440709099045c2426208709098811c2427400d0821c803c208708070821c1034208702130821a084c208681190821a021c2086440708219045c208620870821),(31,0x3400d4803c803d200f040d4803c084d200f400d4109c803d042708074109c10350427400d408cc803d02330807408cc103502330213408cd0035010f200f4043c201d0133040d4043c084d010f400d4023c803d008f0807402cc1035008f02134023c803c880f08072208c084c880e90072208a084c880e81192203a0264880e80592203)]),(24312523298309,[(48,0xc4014881710052085a1054821720032040c4014810284152040a0844810281072040a0144810310051021a1054408640811021d0014301b20030c06a1054301a82110c06a041c301a80510c069102c301a410b0c0690204301a20430c06d0014283320030a0ca0844283281070a0ca01442832410b0a0c90204283220430a0ca1054241a40810906c401414128415050490204141214190504c401412128415048490204121214190484c40140c2e4081030b860340c2f1005012aa106404aa4081012a8603404aa1419012a),(6,0xd0015082b2003420ac4015082b10054108c4015020f10054028)]),(22591966011665,[(48,0xc0454240b01150824a104c209240870824c0454141a50170506d0054110f20170443c104c110f01150443a104c110e82170443a043c110e501704439042c110e2059044384814110e10490443c04540c0a501703028221c0c0b40150249c805c092701150249a085c0926810f02499405c0926410b0249881640926180d02498481409261049024982834092740150143c805c050f04130143c0454050e84130143a043c050e501701439042c050e2059014386034050e10490143c04540492501701248221c049204930124),(16,0xc045508270115410bc0455010f2019280bc104ca02f0115280ba104ca02e810f280ba021ca02f04132043c0454810f0115102c9405c40b304130c06c0454301a80870c06)]),(66821958730643,[(48,0xc202ca00682192801a0124a00780092081e0024482f1009120bc202c482e9009120ba0864482e8111120ba0124482e5003120b9040c482f80091088c40244223080b1088a4024422284191088a08644222804910889400c422244091088e0024411b10091046a1064411a50031046c202c4093800909028905c240a211109028905c2092211108249400c121224170484e00240c1e21110307e0024051b10150144c202c051290090146a01640512440901468905c05122111014482424051b800901228905c048a21110122),(3,0x3080b4804c202d083380092801)]),(100630216806934,[(30,0xe003c8807800f2046c201c811b02172046d00544203040d1080c085c4202808f1080902344203800f0a01c201c280702170a01a023c280621010a01882142807800f0504884041413800f0486e003c110b02170442a0134110a4403044288404110a14030442e003c090708070241c085c0906804d0241884040906090d0241)]),(32573706281113,[(16,0xc04152017020f2801c0414882b020f1204c0414481301051044e002c302b020f0c0a89024302a21150c0c88224302b01050a0ce002c20b224090507a402c112e2409044b)]),(6999933526431,[(7,0x302134204c403d010b0101402aa0214481380171025c403c110b100f0244)]),(21629859771808,[(2,0xd0054480240851200)]),(79206487499044,[(2,0xa4024811e90090248)]),(94027944070571,[(2,0xa405c409214110143)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 578, 784, 1344] tree1344 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N11.H1 := by
  intro m hm
  change m ∈ ([3088, 1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified3088
  · exact verified1344

end E19InsideTwelveTwoGroup375e837415b2N12

namespace E19InsideTwelveTwoGroup375e837415b2N13

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(18399172854275,[(21,0x18800c2006082f0115440aa08250116804b28039104c821a2819120b884344132205509038241411060617024b)]),(47402217149957,[(19,0x6800b10054806a1065082a82114083a01448816410b2045890644086180d0a0c8282412120617012a)]),(76150098365961,[(13,0x18401c103e041f010f408aa01548826408b120986054282612190249)]),(56788801624970,[(15,0x6800f010544079401ca00a4407204088424410a180f048781254051a024d0122)]),(27254793048719,[(16,0xc200e082b01014408a10550112805728079043c481a211910468500c242608910144)]),(106352697563280,[(22,0x340098809c2016041f0115480aa083d02068097280991064500a18130a0c8483c20a60a05044881264092a028f012a)]),(80867155364625,[(12,0xc0816022a880d42079042c50322119102c84124141a06050142)]),(59008567090194,[(5,0x18105c0425201e20830484)]),(40571118617491,[(3,0x4482e208d0824)]),(94033142986902,[(6,0x3040d408090234502620930124)]),(85350264742041,[(6,0x3040548058841c411210590507)]),(72094445150878,[(3,0x4811a10550487)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 784, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 784, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(79971790456195,[(20,0xe0006200308018104c0455100a804b28039104c821a2819120b8843440aa120704828220c0c2e02890124)]),(27771589008516,[(18,0x3400d9007c201e081a88014208a046500864407208b8a00448221213082182804122a06130248)]),(46302755853829,[(22,0x340059001c4015083284154108a041d00a2440b208590204483220430c0685064241a0a170484822240c2e0297012a)]),(71235258683535,[(13,0x18080a200d082e821740819403c811221190c08850542806104b0144)]),(80867223521553,[(13,0x1a00ac806608270115410b9405c50322119102c86034141a088d0124)]),(45133695459605,[(17,0x1c004c8026101b010748079104c821a4091140b8900c420e104f082682414111a02990125)]),(59236860703129,[(11,0x7001740038202c083d20164083140888124302a140d0507)]),(85471221940508,[(5,0x1840bc0855081a82150a09)]),(42180069335455,[(2,0x30419014b)]),(61830795574688,[(7,0x7002b10058085a0834420a20450240)]),(26467271588514,[(3,0x6041281010827)]),(79206487499044,[(5,0x18103a4024a01e0491012a)]),(15137985727915,[(2,0x218170248)]),(2760868245933,[(2,0x2900d0307)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 784, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 784, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(37065034087681,[(20,0xe003e4013080f8203a4065010a5003208190264502a2409108088124302a104b050a82264090e0299012b)]),(91664142664195,[(18,0x380018800c2006082e82094045a012ca00e4413140c8905c4106205509038220c0c2e04970141)]),(71786413857796,[(20,0xd0036401f040d8109c0435400e8213404ca016488224407208b8a0044822210f10478484c20860a010309)]),(18919495411205,[(17,0x1a005c800e200aa0034806a10550422805122059042c810228030a06848340c320257012a)]),(89903742630151,[(8,0xd005e1032a01342089405c409e04890140)]),(47079300844046,[(11,0x62017080f8103a020c8102208f10298505414120885024a)]),(31767064633617,[(15,0x6802b01154207a08150092501720438600c20860a05044681814090e02870124)]),(40571135689619,[(9,0x1880aa103c88122111104b86054282a02890122)]),(100608679068182,[(8,0xe003e042e901128088824c282208850142)]),(102942450786457,[(5,0x18107c04154012900b0c0a)]),(80890167337630,[(5,0x1808ba8014409214190446)]),(44030738897188,[(2,0x302094202)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 784, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 784, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N11.H2 := by
  intro m hm
  change m ∈ ([3328, 1284, 1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified1284
  · exact verified1096

end E19InsideTwelveTwoGroup375e837415b2N13

namespace E19InsideTwelveTwoGroup375e837415b2N14

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(106360069522819,[(21,0x1c000c400610030209808aa04550116804b28039104c821a241710868826440aa120704828220c0c2e02890124)]),(45295055707140,[(20,0xc803e100f040d8106a801d08228119404ca016488224407208b8a0044822208f09098410c122a048b0129)]),(49017145828869,[(20,0xe0016801720038102c0415201a84154028940348816410b2040882544086180d0a0c84834120e0617012a)]),(54719102129543,[(17,0x1c004d0066200b08198208a804d08228093280b89044422a204f0c02841140c2204890140)]),(77222048278032,[(14,0x340098809c2016022aa00b480aa045d012e500920448a014302614190829)]),(31388058866833,[(12,0xd0056402e840f40879021c50322119102c84124111a06170142)]),(93347693822867,[(7,0x70012408d140b8905c422214150144)]),(100664505254422,[(10,0x3800f820bc10352022408d10808500c110a04830142)]),(15144327106714,[(4,0xc042540160895024a)]),(40339064032419,[(2,0x290151201)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 784, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 784, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(76098770607361,[(26,0x320098407c101e041ea009420ca0865021a8085402c9400c880e410314048901c420220530a038485c20960a19048a81864090e0297012b)]),(807011975683,[(24,0xe0056200f0815820bc0455041281154045a012ca00e441320868a064482e210d104c88154282e120708288241411060617024b)]),(98174692924420,[(16,0xd00360426a0074208a084d02328099402c8a0044822208f09098410c140209150309)]),(18814965163525,[(16,0xd002e40070105420aa0845020e805120408810c2832120d050b8245411020617012a)]),(72369270309127,[(12,0xe0026802f041150099025c4822211510278413c091202810121)]),(57613129169674,[(6,0x3080f8082a802c810228090447)]),(19294507884817,[(5,0x1c00ac4055081e0a0d0124)]),(49367228711827,[(5,0x1880a90234412e02890122)]),(67758078697625,[(2,0x3020f044a)]),(50329774274714,[(2,0x30109014a)]),(24581440840095,[(2,0x3100f5005)]),(88002580455716,[(2,0x302072047)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 784, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 784, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(12351825347971,[(21,0x1c000c400610030209808aa20150116804b28039104c81062819120b8826440a2120704828220c0c2e02830124)]),(50803181463045,[(18,0x340059001c0816020a900d420ca10550422805122059020450062095102985034241a0907012a)]),(19541306687751,[(20,0xe0026802f2019840cc1046023284114049a014c821224111027850442406090b048481244091202810121)]),(57327539016458,[(16,0xe002e800f080f8082a102d0096500520408a03c482a2085082b8283c1222060d024a)]),(2825479260686,[(18,0x320198805c081d10068403404194004882a410d140b8823c40a61415082582824112e060f024a)]),(10498413283601,[(11,0x6802b0413410b9405c82162819120984124141a088d0249)]),(31775024841619,[(20,0xe0026401310098405a4025081e821940249400c88124103120b882344092181508238183c051a02890122)]),(1296092776468,[(5,0x18201c08660212808f0c00)]),(100608683250198,[(6,0x304178206a4044811a20850442)]),(82257628894360,[(4,0xd0044810a1803024c)]),(111738543808665,[(2,0x2900b0507)]),(17850330451360,[(3,0x6802b04154409)]),(14423096043823,[(2,0x29005024a)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 784, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 784, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N11.H3 := by
  intro m hm
  change m ∈ ([1104, 1216, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1104
  · exact verified1216
  · exact verified1288

end E19InsideTwelveTwoGroup375e837415b2N14

namespace E19InsideTwelveTwoGroup375e837415b2N15

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(93690956651777,[(23,0x64013080f8203c083d103282194086a021500b2500322039040c480e210110298485c20960a19048a81864090e0297012b)]),(35991342121475,[(20,0xe000620030801820bc0455100a808b40259401c88262819120b884344132205509038241411060617024b)]),(4836571036426,[(23,0x7001740078809c203e082701055005a08350216804b28029020450122109104288124301e105704888223c0c1a04950122)]),(40758224661006,[(13,0x1900cc402e040ea01922009043481022819120c8823c141208970129)]),(31389140524177,[(13,0x1c00ad0056402f10158102c045500922819120c86034141a02850122)]),(18875335198740,[(10,0x380195001a2005011e441720819025c300212150901)]),(100934148669974,[(5,0x1a00aa804d010a12090142)]),(88002580488484,[(2,0x340074400)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 784, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 784, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(806970032643,[(19,0x620030801820bc0455100a82094045a012ca00e4413140c884344132205509038241411060617024b)]),(50700798694917,[(22,0x340059001c4015202a82114083a025500a2410b2040882544086180d0a0c85054241a0a0904848185c092a0257012a)]),(57338488232714,[(18,0x3800ba003c203e020a880f40889401ca00a440710848821420ae0a0f04878223c0c2a04810122)]),(20416716344718,[(21,0x1900cc402e101f02074401a0825021e8083280091054821e4081140c88434411e20530a0a8412c092a02890129)]),(31389006306449,[(9,0x1a00ac8056040a8049140c88464301a08870142)]),(6071273175574,[(10,0x3800f820bc1034811a280d10298500c241208850142)]),(14981520564377,[(15,0x7001704058107c04152016441514088841c411220410c0a84164141e08970120)]),(101524709331098,[(4,0xc200520224103024a)]),(33388271280543,[(4,0xc084c880618070480)]),(88219074641312,[(5,0x1808590214281e09050143)]),(107244033769764,[(3,0x7001241130440)]),(107347649970473,[(2,0x304074086)]),(23219189066031,[(2,0x3040b2088)]),(54829842670001,[(2,0x290070142)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 784, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 784, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(98634464027009,[(20,0xc8026101f040f8107a4065080e810d40429400c88324103204c8a0544202121708258285411320499014b)]),(48146936761353,[(21,0x1c007c8006201f08038207c043d08268205408890444811624131088860542826121904888124c05320259012a)]),(13347340753674,[(19,0x7001740078407c0415041a8111280394014880e4081140788424410a10570507824440c1a04950122)]),(1702318171281,[(18,0x34015900bc0816022a840f410ba021ca02e441320858904c301a10490506822340c0a02850122)]),(40571118617491,[(9,0x1880ac4025081e4409208188234240a060f0122)]),(14363445840404,[(6,0x38019880aa023c50020a0b0441)]),(92761631275542,[(19,0x6802b20178206c085d2022880f4047940548806408d14068840441261403090482404110a04830142)]),(3093873838232,[(6,0x310174801a204c480e06150128)]),(76554171719833,[(4,0xc0415201620890c0a)]),(10798686538907,[(2,0x30107440b)]),(35226005610788,[(3,0x510024113082c)]),(111894984854955,[(2,0x214110505)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 784, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 784, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 784, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N11.H4 := by
  intro m hm
  change m ∈ ([1184, 1312, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1184
  · exact verified1312
  · exact verified1282

end E19InsideTwelveTwoGroup375e837415b2N15

private theorem E19InsideTwelveTwoGroup375e837415b2N11.checked : E19InsideTwelveTwoGroup375e837415b2N10.H1 := E19InsideTwelveTwoGroup375e837415b2N11.main E19InsideTwelveTwoGroup375e837415b2N12.checked E19InsideTwelveTwoGroup375e837415b2N13.checked E19InsideTwelveTwoGroup375e837415b2N14.checked E19InsideTwelveTwoGroup375e837415b2N15.checked

namespace E19InsideTwelveTwoGroup375e837415b2N16

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 265,
finish [(42038656074243,[(21,0x1c000c400610030417808aa04550116804b30099404c8826420920418820c40aa121504828220c0c2e04970141)]),(82229897925636,[(18,0x3400d9006c4036100f020d5003a04650132805922089101c822e240f10478410c122a048b0123)]),(82266640061068,[(22,0x38009a006c8016101304195002a0455012a600528059106482224091140289014410a18010906822340c2e028d0123)]),(38009450793486,[(19,0x64033100b8407c081d403280833000940048412410d20408a06448322209102c8412c112e060f024a)]),(4654314399248,[(9,0x1a004c0455008e421514058604c242a1053024a)]),(28640361731217,[(16,0xe0056802b1015840ac0815021e501720438846440b2180d08248221c0c0a02850122)]),(99231596954132,[(11,0x6080701195001a0215008e4217120888424240610470242)]),(23694744752662,[(2,0x220530904)]),(11407973322905,[(4,0xc041c882a21070120)]),(88811606167706,[(5,0x18084a013c880622051025)]),(39840521076128,[(5,0x1c00ac1055021622170482)]),(22321650434350,[(2,0x2220f0c0b)]),(2760088179766,[(2,0x3400b1101)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(94815197431171,[(21,0x1c000c400610030209808aa401d0116601328099104c8426410d20418820c242a104704828220c0c2e02830124)]),(49694040036356,[(20,0xc8036201b08078206c0835082281194083a021cc02e440721099045c4822208f0a028484c208602870123)]),(21321434338695,[(20,0xe0067001310058208a10450126601530049405c882e4217120888454300a1203048582424091202810121)]),(64639614848009,[(12,0xc80061007040f8087a401508268111204586034243209110249)]),(14446860770058,[(18,0x3800ba003c203e0427010528029101c841a408114078883442122085082b824440c1a04950122)]),(11897968759436,[(18,0x38009a006c8016083281154047a0234a016411120488a014480a22171042860042816088d0146)]),(4660530098445,[(7,0x620069003420689044442a21130445)]),(55231849290256,[(11,0x620270115480aa10650206410914058604c28320619024a)]),(41601910834067,[(5,0x190058845c282a09090307)]),(11339788864020,[(2,0x228010901)]),(29000159367321,[(2,0x3020f0c0a)]),(62318933189787,[(5,0x1a002c041c482608870140)]),(27015517700898,[(2,0x3400b4200)]),(92243351669931,[(2,0x34015480b)]),(24376521203888,[(2,0x340150909)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 807,
finish [(15650360231299,[(21,0x1c000c400610030209808aa022d0096601328099104c8426410d20418826440a2121504828220c0c2e02830124)]),(55740413549572,[(24,0xc803e201b08078206c0835200e8411404ca021d008e601722089101c8426411712088823c410e204709028411c122a048b0129)]),(108424458348037,[(19,0x6801720038802c2016020a900d420aa0144c016440b208590204500622170a0c84134122a06170129)]),(76615164657928,[(13,0x1c006c103e022a900d280090254500a240f110a881242802048f0149)]),(58976814846730,[(11,0x7001740078109a102ca00a4207140789054410a1057024a)]),(11897968759436,[(19,0x70013400d9002c1065012a808d30029402c82224091140289014442e20850c008502c111a028d0123)]),(99581014968846,[(6,0x30207420190824282a104b044b)]),(11047086937233,[(8,0xd0055081e2819102c84814209208870142)]),(99368903544985,[(7,0x6041f01074805a012c302a08970306)]),(4508469207710,[(4,0xc045c4092180b090a)]),(110354085224863,[(5,0x142049100c840618070244)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(6854283985411,[(21,0x1c00ac400610030417808aa04550116804b30099404c8826420920418820c40aa121504828220c0c2e04970141)]),(90832939558405,[(19,0x6801720038802c2016020a900d4083a0144c016440b208590204442e20430c0685064122a06170129)]),(58437999860490,[(20,0xe002e800f080f8109c041502226007280394014880e420d208888424410a105704878223c090202570122)]),(20416716344718,[(18,0x320198805c081d021e8083280090824821e4081140c88434411e20590a0a8412c0c1e04950144)]),(4654314399248,[(16,0xe003680130115480aa025d008e50092204908545016220f0c098506420a60495012a)]),(108164996567193,[(11,0x7000b04058107a402d00962107104488104302a08970120)]),(62412590207130,[(6,0x32013480b88814282e0895024a)]),(30616141748513,[(7,0x6082e9015210190424441210470148)]),(107869223721257,[(3,0x4421220490909)]),(52941321670707,[(4,0xe000e801a41010904)]),(62404965892405,[(2,0x21805014c)]),(72853652986425,[(4,0xc805c500a120f0902)]),(64878369932604,[(6,0x34007820cc04445006120f0148)]),(3391323115593,[(2,0x281130900)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 1567,
skip 479,
skip 689,
skip 1567,
skip 1567,
skip 483,
skip 693,
skip 399,
skip 626,
skip 495,
skip 721,
skip 725,
skip 407,
skip 503,
finish [(103611324006915,[(19,0x61003010d408aa022d0096601328099104c8412410d20418820c40aa121504828220c0c2e04970141)]),(82231776975876,[(19,0x6801b200d8403c0835400e8411408ca026500b2441122039045c4822208f09028410c122a06130245)]),(39844891177997,[(20,0xd0016402708074206a0134a02244052102902144822221510898824c40a618030a07841641116028b012c)]),(48714276264848,[(19,0x680130419808aa10650206809740239802c88124209208490224501620910907841540c320495012a)]),(31938887928593,[(17,0x18209c0816022a810f280b9042c810e2819108c88164301a1049044b81814092602850122)]),(6102558708246,[(8,0xa043d011e501514068904c40a614030904)]),(64184531456153,[(9,0x18202c041d012a6009108386054283209070120)]),(88800866128026,[(10,0x30801820cc08160212a00b30019405c82061419044a)]),(83955068739999,[(10,0x301015005a02148406241710808601c241e02970129)]),(15575184180130,[(6,0x2a011404590254441209050243)]),(66302115545390,[(5,0x18204c045d023241191107)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(92003757819906,[(17,0x1a008c405e10330407808ca405d012280433004908048112280d120388234208609050300)]),(24446486807043,[(21,0x18800c2006082f0115408aa022d0096601328099104c8412410d20418820c40aa121504828220c0c2e04970141)]),(55614194624005,[(18,0x3400b8802c0415082a810740289802c88164107204589064442e20430c0685064120e06170129)]),(67223424670474,[(16,0xd001e04266007280394014880e420d20408883442122085048881834092a02570122)]),(11897965613708,[(20,0xd0046100304194806a0455012a808d280590444500a2405110b88834410a180d0a0584834111a028d0123)]),(13456614732045,[(14,0x310178403a4035081a804d280291014840a211310498814c3006088b0145)]),(89652077935247,[(5,0x18080a105c842614030909)]),(13529862232976,[(4,0xa10648812280b024a)]),(63846847755282,[(11,0x6042b020b4809a10350116805320858901c281a08830246)]),(56798138086552,[(6,0x3021740848a04c408e1803024c)]),(29000159367321,[(3,0x6080a21150a0c)]),(36035048034458,[(11,0x6042684194048910648206220510858415c20a60895024a)]),(83673272853150,[(5,0x1408288124242a10550141)]),(108446880047401,[(2,0x221170909)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 578, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 578, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N10.H2 := by
  intro m hm
  change m ∈ ([1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1104

end E19InsideTwelveTwoGroup375e837415b2N16

namespace E19InsideTwelveTwoGroup375e837415b2N17

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 1567,
skip 479,
skip 689,
skip 387,
skip 1567,
skip 693,
skip 399,
skip 626,
skip 495,
skip 721,
skip 725,
skip 407,
finish [(61829865374211,[(48,0xc04541106804b04419804c1106501304419104c110642090441888641106205504418485411071001030bc20040c2f0115030ba20140c2e808b030ba012c0c2e6013030b9404c0c2e4083030b8a0640c2e2083030b881540c2e0905030b8220c0c2f1001024bc2004092f0115024ba2014092e804b024b9804c092e5013024b90824092e2819024b88864092e2055024b84854092e0905024bc4004050708010141c105c050701150141a20140506804b01419804c0506501301419104c05062819014188154050609050141),(48,0xa022c4432804b110c9404c44324413110c9020c443310011041c2004410704171041c0454410688051041a012c4106501310419104c410642091041c400440ab0801102ac105c40aa8805102aa022c40aa5013102a9104c40aa4209102a9020c40ab0801090ac105c242a8805090aa022c242a804b090a9804c242a4413090a9020c242a2819090a8820c242b10010482c105c120a808b0482a012c120a601304829404c120a4413048290824120a4083048288864120a2083048288154120a12150482c4004110704170441),(48,0xc105d009701154025c4004c02708013009c105cc02701153009a2014c026808b3009a012cc02708012809c105ca02701152809a2014a026808b2809a012ca02710012209c2004882701152209a20148826808b2209a012c882710012104c2004841304172104c0454841288052104a022c8412804b2104c4004810708012041c105c810701152041a20148106804b2041c400450330417140cc04545032808b140ca012c50325013140c9104c50324209140c9020c50331001110cc200444330417110cc045444328805110c),(9,0x310014402c105d100b01154402c4005011708014045c105d011701154045c4005009708014025)]),(107634838512005,[(48,0xa01442832600b0a0c9041c2832408b0a0c8885c283220430a0cd0014142f2003050bc4014142f0105050ba4034142e8095050ba0144142e600b050b9102c142e4107050b9022c142e2043050b85064142f40050483c800c120e900d048385064120f4005030bc800c0c2e900d030b9041c0c2e180d030bd0014092b2003024aa4034092a4107024a86034092a0a17024ad001404a720030129c401404a701050129a403404a6809501299802c04a6440b01299041c04a6408b01298603404a6141901298241c04a604950129),(39,0x340054806c800d201b01054806d0015012b2003404ad001500a320034028a4034c01720032205a4034881720032083c4014820e900d2083a0254820e80512083c800c8116900d2045d0014442e900d110b9041c442f40051021c04144086900d10219041c408740050c06c800c301b01050c06a0254301a80510c069802c301a440b0c069041c301a408b0c068885c301a20430c06d0014283320030a0cc0414283280950a0c)]),(109015534738186,[(48,0xa0444a00a81112203a0444841b080f2088a203c822340071084c203c4212880f10849401442124407108490834421340071042a0444410a41111042d001c20af080f082bc041420ae880f082ba044420ae6007082b9101c20ae420d082b9044420ae2109082b8821420ae10570487d001c111e8111044790444111e210904478415c111e8111030a884240c2a1057030aa04440902210902408415c090340070140a044405024111014088424050210570140c203c048a880f0122a0444048a5007012288424048a088f0122),(4,0xd001d101f40074088c203d022281113003)]),(13547160703628,[(34,0xc1065201720054406c8015022b0419408ac8014a01704192088a04548123400d1402a402c500a8115140290444500a8115110ba402c410b04190c00a0454300220850c00a2034281681150a058a014281620850a05c1064141a811505069402c141a20850506c8014111a900b04468502c111b20050146a402c051a180101468502c051b041901238a014048e20850123)]),(4660521709837,[(10,0xc201d201b10034084c804c840a900d2102c400c4226900d1089a022c4226804d1089a042440a621130508)]),(97932286494734,[(13,0x304151086c203c282a42010a0a88434282b20190905a043c2416410f090588434241620590905c8064209704150825a020c2096104b0504)]),(61937066684440,[(2,0x908043006210f0c01)]),(109691590217114,[(3,0x2408310849020c20a622050829)]),(55739208016542,[(3,0x34007090ac043c242a2817082a)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 593,
skip 2183]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 1312] tree1312 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N10.H3 := by
  intro m hm
  change m ∈ ([1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1312

end E19InsideTwelveTwoGroup375e837415b2N17

namespace E19InsideTwelveTwoGroup375e837415b2N18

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
skip 209,
skip 341,
skip 341,
skip 263,
skip 799,
skip 341,
skip 341,
skip 267,
skip 341,
skip 341,
skip 341,
skip 341,
skip 383,
skip 383,
skip 383,
skip 799,
skip 479,
skip 689,
skip 799,
skip 799,
skip 341,
skip 341,
skip 399,
skip 626,
skip 341,
skip 341,
skip 341,
finish [(22823727963652,[(41,0x3040d208bd0034122b200f048ac1034122a8411048a94014122a4407048a89044122b400d0309c803c0c2708070309a801c0c2681190309940140c2641170309824540c27400d0248c803c092308070248a801c092281190248940140922411702488484c092210430248824540923400d0129c803c04a708070129c103404a6a0070129a104404a681190129a022c04a6500501299101c04a6411701298904404a6091501298220404a604910129)]),(28710519481861,[(26,0xc0414301a410b0c06d0014283301050a0c9042c28334005050bc800c142f1005050bc0414142e900d050ba1054142e410b050b85064142f1005048aa4034122a2217048a85064122b1005030bc04140c2e900d030b860340c2f10050129c041404a6900d01298603404a614190129)]),(38766748651657,[(21,0x3080f2105c103c8417010f2105a04448417040f0c0a9082c302b040f0501a04441406420b04818a00c0c2621110309c403c0927010f0249a40140926420b02498a00c0926211102498605409260a0302498a00c04b22111012c)]),(101590422364427,[(2,0x890143002204d0245)]),(10807046017676,[(3,0x281150a058a014281624050506)]),(3561007461389,[(3,0x308070a0790814281e8811012c)]),(79216805829393,[(2,0xa20340c0a880d0249)]),(4742864974744,[(1,0x22215024c)])] [(0,[(23,0x0)]),(800,[]),(0,[(22,0x156000000000000000000000000000000000000)]),(0,[(20,0x156156000000000000476000320000156)]),(342,[]),(0,[(18,0x476000000156156000000000000000320000320320)]),(0,[(19,0x476000000000156156476156000000320320000320)]),(800,[]),(800,[]),(0,[(15,0x320000000156156000156156000000000320320156)]),(0,[(16,0x476476000000156156476156156156000000000320320156)]),(342,[]),(800,[]),(800,[]),(342,[]),(342,[]),(0,[(10,0x156320156000156156156156156156)]),(0,[(12,0x320320000000000156156156156000156156)]),(342,[]),(342,[]),(342,[]),(342,[]),(342,[]),(342,[]),(342,[]),(342,[]),(342,[]),(0,[]),(0,[]),(342,[]),(800,[]),(342,[]),(342,[])],
skip 341,
skip 341,
skip 341,
skip 341]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 772] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 772] tree772 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 1567,
skip 479,
skip 689,
skip 387,
skip 1567,
skip 483,
skip 693,
skip 399,
skip 626,
skip 495,
skip 651,
skip 651,
skip 407,
skip 670,
skip 503,
skip 593,
skip 651]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 1282] tree1282 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 807,
skip 479,
skip 689,
skip 807,
skip 807,
skip 483,
skip 693,
skip 399,
skip 626,
skip 495,
skip 1695,
skip 1803,
skip 407,
skip 807,
skip 503,
skip 593,
skip 807]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 1284] tree1284 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 1567,
skip 479,
skip 689,
skip 387,
skip 483,
skip 693,
skip 399,
skip 626,
skip 495,
skip 1695,
skip 725,
skip 407,
skip 503,
skip 593,
skip 1703]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 1296] tree1296 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 407,
skip 721,
skip 503,
skip 593,
skip 721]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 2688] tree2688 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 407,
skip 725,
skip 503,
skip 593,
skip 725]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 2816] tree2816 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 3088] tree3088 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 3200] tree3200 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N10.H4 := by
  intro m hm
  change m ∈ ([772, 1282, 1284, 1296, 2688, 2816, 3088, 3200, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified772
  · exact verified1282
  · exact verified1284
  · exact verified1296
  · exact verified2688
  · exact verified2816
  · exact verified3088
  · exact verified3200
  · exact verified3328

end E19InsideTwelveTwoGroup375e837415b2N18

private theorem E19InsideTwelveTwoGroup375e837415b2N10.checked : E19InsideTwelveTwoGroup375e837415b2N0.H3 := E19InsideTwelveTwoGroup375e837415b2N10.main E19InsideTwelveTwoGroup375e837415b2N11.checked E19InsideTwelveTwoGroup375e837415b2N16.checked E19InsideTwelveTwoGroup375e837415b2N17.checked E19InsideTwelveTwoGroup375e837415b2N18.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup375e837415b2N19

private def H1 : Prop := ∀ m ∈ [776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

private def H2 : Prop := ∀ m ∈ [1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

private def H3 : Prop := ∀ m ∈ [1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 578] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 1096, 1344] : List Nat).all (fun m => (([776] : List Nat).contains m || (([1096] : List Nat).contains m || ([1344] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19InsideTwelveTwoGroup375e837415b2N0.H4 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([776, 1096, 1344] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19InsideTwelveTwoGroup375e837415b2N19

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup375e837415b2N20

private def H1 : Prop := ∀ m ∈ [3088, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 776] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104, 1216, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 776] ++ [m])

private def H3 : Prop := ∀ m ∈ [1296, 1312, 1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 776] ++ [m])

private def H4 : Prop := ∀ m ∈ [3328, 1184, 1284], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 776] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1096, 1104, 1184, 1216, 1282, 1284, 1296, 1312, 1344, 3088, 3328] : List Nat).all (fun m => (([3088, 1344] : List Nat).contains m || (([1104, 1216, 1282] : List Nat).contains m || (([1296, 1312, 1096] : List Nat).contains m || ([3328, 1184, 1284] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup375e837415b2N19.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([776] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 578, 776] [1096, 1104, 1184, 1216, 1282, 1284, 1296, 1312, 1344, 3088, 3328] [8, 8, 8, 8, 210, 0, 0, 264, 808, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 1568, 480, 690, 1568, 484, 694, 627, 496, 1696, 408, 0, 504, 594, 1704, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup375e837415b2N20

namespace E19InsideTwelveTwoGroup375e837415b2N21

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(18976432889348,[(48,0xa1044208a81190822a022c208a440708229084c208a408b082289044208a208f0822d0034122b200d048ac4034122b040d048aa801c122a8411048aa022c122a4407048a9084c122a408b048a89044122a208f048a85014122a1213048a84114122b400d0248c80340923100d0248c201c0922a0070248a20040922811902489084c09221213024884114092209150248d00340517200d0145c4034051708070145c10340516a0070145a2004051684110145a04640516440701458904405161405014584114051609150145),(48,0xa1044811681192045d00344823100d1208c201c482288011208a04644822808b12089084c4822408b1208d0034411f100d1047c201c411f040d1047a2004411e84111047a0464411e440710479084c411f400d0a02c8034280b08070a02a801c280a88010a02a0464280a808b0a029084c280a408b0a028823c280b400d0909c8034242708070909c10342426a0070909a2004242684110909a04642426808b09099101c2426408b0909890442426208f0909d0034208b200d0822c201c208b040d0822a801c208a88010822),(41,0x3400d5003c4035400f040d5003d00351003200d4400c40351003040d4400d00350823200d4208c4035082308074208d00350233200d408cc403502330807408cc10350233400d4045c80350117100d4045c201d0117040d4045c8034880f100d2203a2004880e81192203a022c880f200d2109c4034842708072109c10348426a0072109a2004842684112109a04648426808b2109c80348117100d2045c201c8117040d2045a801c811688012045)]),(32558810179077,[(48,0x9102c4086408b1021d0014301b20030c06c0414301a84150c06a0144301a440b0c069022c301a20430c06c0414283280510a0c8810c28334005050bc800c142f1005050bc0414142e900d050ba1054142e8051050b9102c142e408b050b8810c142e1419050ba4034122a8051048a8810c122b4005030bc800c0c2f1005030bc04140c2e900d030ba01440c2e408b030b8810c0c2e180d030b824540c2f40050129c800c04a710050129c041404a6900d0129a105404a6440b01299022c04a6180d01298506404a609150129),(19,0x340054806c800d201b01054806c0415082b40054028c800d00a310054028c041500a301052205a4034881680512205c04148116900d2045a0144811740051021c4014408701051021a4034408684151021)]),(37117464415753,[(23,0x308034802c103d200b08032209c043c841690052105c043c412e9005104bc103c302a81110c0a9082c302a20970c0ac043c243308030309a04440c2620970309c043c0926900502498605409270803012ac103c04aa8111012a8825c04aa0493012a)]),(108454838094602,[(29,0x3080f4025c203ca00a840b2802a012ca00a804b2103c0414482a804b120a94014482b40071106c203c441b01051106a102c441a804b110694014441a40811106a012c410b0105082b8883420ae50050488888341222500503068415c0c1a804b024a94014092a220d024ac04140502804b014094014050224150122)]),(11906557645452,[(45,0x301095002c0425012b40091402c1064500b01091402a402c500a81151402a0254500a42171402a402c480b0419110ba402c442e8115110ba0254442ea0050c00a0254300224050c008885c300228050a058885c281628050906c1064141aa0050506a0454141a8095050689014141a20850506d0024111b20050446c1064111b01090446a8014111a900b0446a0454111a4217044689014111a221704468502c111a900b01468a014051a18010146a8014048e809501238a014048e088d0123)]),(5762178200589,[(20,0xc804ca02281092808c400c500e840d1403a0134500e5011140391014500e4085140394044411708071029a204440a6810910299404440a642051029a0134242a2053090a94044142a2053014aa204404b25011012c)]),(99376304228878,[(16,0xc1054a00288032800a020ca002281708258412c1413100b0442a100c110a5001044284824110a104b0442a200c0c1e808303078a05c0c1e088503078a05c092a0a09024a)]),(84164482292497,[(5,0x301154406c0454a02e8087102c88164112e20590249)]),(111351594552730,[(5,0x308015005a802ca02ea00b2209c4004440a44131102)]),(101557992202655,[(2,0xc106500a304191025)]),(14543610822048,[(2,0xa0144112644010449)]),(76561039171881,[(1,0x2a0090303)]),(88243284689205,[(1,0x28801110c)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 578, 776, 3088] tree3088 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111723664156165,[(48,0x8810c2833400b050bc800c142f1005050bc0414142e900d050ba1054142e8107050ba0144142e440b050b90204142e2043050b85064142f400b048ac800c122b1005048aa4034122a8211048aa0144122a440b048a90204122a2043048a85064122b400b030bc800c0c2f1005030bc20140c2f0105030ba40340c2e8107030ba01440c2e4081030b8810c0c2e180d030b824540c2f400b012ac800c04ab1005012ac201404ab0105012aa403404aa8415012ba041c04aa440b012a9020404aa180d012a8506404aa0915012b),(48,0xc401500a308054028c041500a320032205c4014881708052205c04148816900d2205a0844881681072205a0144881720032040c4014810308052040c04148102900d2040a1054810282112040a041c810280512040d002c408710051021c2014408701051021a4034408684151021a08444086810710219102c408640811021d002c301b20030c06c0414301a84150c06a0844301a81070c06a0144301a440b0c0690204301a20430c06d002c283320030a0cc2014283301050a0ca0844283281070a0ca0144283240810a0c),(20,0xd002d201b20034806c2015201b01054806d002d082b2003420ac4015082b0805420ac0415082b400b4108c800d042310054108c2015042301054108d002d020f20034083c4015020f08054083d002d00a320034028)]),(72380007678215,[(48,0xc8064842f0819210bc1044842f0119210ba4014842e8093210be0024810304112040e0024482b4017120ac2064482b0119120aa4014482a8093120a9405c482a4217120a90204482b80090901d005c240720190901c2064240704110901c046424068093090190204240624150901e0024121704110484a024c1212501704849085c1212241504848480c121340170244c8064091308190244c04640912900502449405c0912421702448480c0912090b0244e0024048704110121a024c04865017012189054048604890121),(13,0x304114802d005d012720194049c2065012704114049c046501278009280bc8064a02f0819280bc1044a02f0119280ba024ca02f8009210b)]),(91423415802634,[(37,0x2820d2802e002c880f800b1042d001c410b080f1042c044c410a820d10429401c410a44071042e002c20af4007082bc804c20af080f082bc041420ae820d082b9101c20ae4081082b8821420ae208504878415c121f800b0447d001c111f20130447c0414111e820d044794014111e440704478415c111f800b0306940140c1a208503068415c0c1a088f0306e002c092a820d024a8415c092a088f0122)]),(14558290326541,[(46,0xc105d042304174084c105d009a840d2802a0424a00a804d2802c400c840a840d2102a0424840a804d2102c400c482281091208a0134482310031045c105c4116900d1045a1034411681091045a0134411642051045c105c40a6500510299081440a6840d090aa0424242a804d090a8822c242a2053090ac105c142a5005050a89044142a208b050aa103412134005014ac400c052b0807014ac105c052a900d014aa1034052a8109014aa0134052a5005014a89044052a2053014a82424052a208b012c)]),(46599743998478,[(30,0xc081d080702074086c402d010702074041c081ca00302072040c081c482b02071047c081c282a80830a0a8823c282b02070825a100c2096810d0825a020c209624150825a020c1412104b0504c402c110b02070442a100c110a810d044289054110a1415044284824110a80830307c402c092b0207024aa0434092a0a09024a)]),(71520226527505,[(8,0xa0814482644130902c104c209304130443a0124110e20590443a0124092620590249)]),(64622934721427,[(11,0x380091023e0024302a24170c0a88234302b80090a0ae0024051b2009014691024051a1815014485054051210470144)]),(5121090348184,[(2,0x9085430061803024c)]),(33123462095001,[(8,0xc083d2017020f220ac083c302a420f0a0c9083c20b3800b0507a402c112e420f044b)]),(23900768708892,[(3,0x2808d2202c08544086808d1021)]),(4800910270879,[(4,0xc084d00ab04190c03a0214300f02130483)]),(92039170655395,[(9,0x3100f1101c203c440681051101a022c4406804b1101940044406408111018880c282a22030482)]),(88255508024747,[(1,0x301150143)]),(31736218747182,[(6,0xc1024441f01171107a404c441e220f08298883c1106220f0244)]),(23768944888111,[(2,0xe002c442a440d110a)]),(2328084975667,[(2,0xd0034442e840b110b)]),(30622089229492,[(1,0x222010c04)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 578, 776, 1344] tree1344 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N20.H1 := by
  intro m hm
  change m ∈ ([3088, 1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified3088
  · exact verified1344

end E19InsideTwelveTwoGroup375e837415b2N21

namespace E19InsideTwelveTwoGroup375e837415b2N22

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(110208360220035,[(21,0x1c000c400610030209808aa042d0116804b28099104c84264083120b8820c40aa121504828220c0c2e02830124)]),(48696667085828,[(19,0x6801b200d8806c201e041aa0074208a04650132805928029101c8116208f09028411c122a06130245)]),(50116661650949,[(15,0x7000b400b9001c0415201a841540289102c810220430c0685064120e06170129)]),(54787821666567,[(17,0x1a00bc8066082301195009a104501265017220b9085c810224110c028480c121204890121)]),(90862652050186,[(14,0x3800ba003c203e020a840b402594014840e4081120a8883420ae0911024a)]),(46884771304076,[(19,0x70013400d9002c10660212a005408aa025500aa421714028885c410a18010a0584834111a028d0123)]),(72283055008781,[(11,0x6800b0807820ba400c840a241110458814c281e088b014a)]),(72747501791758,[(13,0x18805c081d2016440120408a05c40b2141509048413c110a060f024a)]),(36336978481425,[(6,0x3041342079405c503210490446)]),(38208164741652,[(2,0x308015001)]),(57897648153752,[(2,0x302170c01)]),(14594571323546,[(7,0x62002a00b48089104c440a1053014a)]),(67364787097003,[(2,0x2840d0143)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 776, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 776, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(76079460050177,[(23,0x64013080f8203c083d401284194080a026500b2500322039085c81322809102985064242e104b050a8226409320297012b)]),(105728325467522,[(19,0x7002740118203c04650122501720448a034480e208d0a0b8480420a20a15048a8223c0c2202810120)]),(4651009802755,[(24,0xe0056200f0815820bc045540168209408aa02550096441321049020c50322417104188154282e105104828220c0c2e04970141)]),(83982910395396,[(13,0x1a006c8036201b02135003a10450232809920458823c208a09150123)]),(77076554383623,[(5,0x1c004d005d009e20550244)]),(63574471347209,[(2,0x32001410a)]),(55815685362442,[(14,0x3800ba003c203e020a840b4088a012ca00a408111068812420ae060d024a)]),(107828825033230,[(8,0xc806620170207420189064141208970307)]),(14000163235344,[(3,0x6801282152804)]),(52972139986964,[(6,0x3101540479105c441614130441)]),(65448063418797,[(3,0x6081e22130483)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 776, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 776, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3732886053249,[(17,0x19004c203e081f020f4806a2035080e821728019101c842e281508258285409320297012b)]),(61970771387909,[(16,0xd0016400710058082a4035082a821122059022c483222170c0685064120e0617012a)]),(72448861307143,[(19,0x700338009a00bc8066082301194802a044d01265017220b9085c8102208109018242c121204890121)]),(45947916127241,[(16,0xe003e1007040f8087a104d0222420b20458904c412e18150a098486412220493014c)]),(12247837514506,[(14,0x3800ba003c203e020a880f4106940148102280f120a8821420ae09110306)]),(1912824476685,[(12,0xe005e800b10038403a0424a00a4205204289044442a208b050a)]),(40381999898128,[(22,0x3800da004c803620270805808aa405508328103404b910648412280b120c8604c2832120f082982244092a028f012a)]),(1152564447505,[(9,0x18209c0455042e810f40439405c141a088d0302)]),(40880355509139,[(3,0x6201288190a0a)]),(35379937165332,[(6,0x2880140478882c240610550441)]),(98740229870102,[(9,0x1810ba0435011e408d120988214280609010442)]),(74355148464281,[(2,0x3020f0c0a)]),(4441866505371,[(2,0x21407050a)]),(23339703831968,[(3,0x6082a22090240)])] [(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 776, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 776, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N20.H2 := by
  intro m hm
  change m ∈ ([1104, 1216, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1104
  · exact verified1216
  · exact verified1282

end E19InsideTwelveTwoGroup375e837415b2N22

namespace E19InsideTwelveTwoGroup375e837415b2N23

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(86160027194885,[(16,0xd0016400710054806a1065082a80512205902044086180d0a0c82824120e0617012a)]),(73831238146826,[(19,0x7001740078407c084e0227010544079401ca00a4407204089054410a105704878223c0c1a04950122)]),(11906557645452,[(21,0x1a004c8016083301094805a2035022a809540469085c500a24051042860042816120d050682234051e028d0123)]),(99032735197710,[(20,0xc80662017080f8103a040d0106500b2200902045032241510478814c282a1209082582824112e060f024a)]),(27540843514129,[(11,0x60827011542079405c810e2819102c848142092090d0446)]),(96952588191764,[(11,0x700331015840cc086510025015220b88144300212030145)]),(98809083564566,[(14,0x3800f8403c10352022808f402590824501a20850a0184824120208850241)]),(82258702644376,[(6,0x2841140248901c410a1803024c)]),(72043010505119,[(5,0x1c00bc403c8426204b0503)]),(76115856788896,[(4,0xc042d008a42090828)]),(64151294335265,[(6,0x2840b40239400c20aa090f0148)]),(77007464243492,[(6,0x308078103a4025080a8049210a)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 776, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 776, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4655260729859,[(22,0x310018400c105e022a88054104a042d0116804b28099104c84124083140c8820c40aa121504828220c0c2e04970141)]),(50975655110149,[(17,0x1a002c800e200b01054806a0845012a805120408885c4086180d0a0c8241c0c2e0495012a)]),(55689489226506,[(17,0x1c005d001e101f01054407a0444a00e5005220390834410a105704888223c0c2a04810122)]),(49742662611213,[(18,0x320118801c201e082f01114806a0425009a5005220290814500e2091102884854142a0295012c)]),(19867909491214,[(17,0x1900cc203e040e88034104a04350106500120408a05c411e20590a0a8412c14120897024a)]),(5238430082576,[(15,0x7001b40098402a040d012e500922049083c8112280b11078604c283210530127)]),(35379937165332,[(8,0xe00651002220b102386004240608830145)]),(19644246364694,[(10,0x340158206c085d2022804d220188824241209010442)]),(75661632365720,[(4,0xd0044410a18030509)]),(67360480649370,[(6,0x38001a0008505c20a60a13014a)]),(5177752061091,[(2,0x3020b0c0a)]),(111717480864041,[(3,0x6080e18170821)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 776, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 776, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(40913341562113,[(18,0x3800f9004c203e080e901928019101c842e4099120488124302a104b050a82264090e0299012b)]),(92763654291971,[(20,0xe000620030801820ba08250116804b28099104c84122819120b8820c40b22055090a8220c0c2e04970141)]),(66287234094084,[(18,0x3200d8806c201e0426a0074208a084d0132805928029101c8116208f0a028484c208a06130123)]),(58948582221317,[(13,0x1a005c2015400684154108a014488164081140185034209a0619012a)]),(72386449998087,[(10,0x38009a00bc104540268093210b89044282212030244)]),(54847089413129,[(6,0x2a00148029022c412e1815014c)]),(38294836550284,[(13,0x1a004c1065402a900b404a8885c410a18010a0582834111a048f0146)]),(10691747591181,[(9,0x1a002c400d081a804d21028814c281e0a15014a)]),(2393789995534,[(3,0x5201628170307)]),(31585906875920,[(3,0x5083218130448)]),(22593039086737,[(8,0xc081520068217140688164301a088d0302)]),(52972148246548,[(6,0x38019880ac2064a02a44171105)]),(49272280081560,[(2,0x280490c01)]),(24072550623516,[(2,0x302151205)]),(22393155002783,[(2,0x302130244)]),(93138682283171,[(2,0x240811101)]),(82602967247910,[(3,0x5081a220f0822)]),(11011550757293,[(2,0x2804d1109)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 776, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 776, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N20.H3 := by
  intro m hm
  change m ∈ ([1296, 1312, 1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified1312
  · exact verified1096

end E19InsideTwelveTwoGroup375e837415b2N23

namespace E19InsideTwelveTwoGroup375e837415b2N24

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(20598198206979,[(22,0x310018400c105e022a900b440aa08250116804b22099082481062819120b8820c40a2121504828220c0c2e04970141)]),(50701423125253,[(22,0x340058802c1066020a900d420ca10550422810740289102c842e408b110b8810c301a140d050b824540c320499012a)]),(72301836504585,[(12,0xc200e042b010f48029104c81162215104b8605424320493012a)]),(65024401414922,[(11,0x6800f011341069401ca00a24151042824440c1a04950122)]),(72988023065102,[(19,0x6101f04158103a200d0806810d40419400481022817120a8823c282a1209082582824110a060f024a)]),(28629182593679,[(12,0xc0405102284154044a020d00ae500b11018500c112202890129)]),(110750744074384,[(15,0x68013020f808aa083d02068097220c908245016181309078414c1122028f012a)]),(57776203216017,[(6,0x30205280b8905c40b220570c06)]),(107590144200854,[(3,0x60412804d0480)]),(103711292400023,[(2,0x222070822)]),(3373760455326,[(2,0x210550485)]),(93138682283171,[(2,0x3400f440b)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 776, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 776, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44155708063106,[(22,0x38013a008c406610330407808ca8035012250172204902245022240710468605420a20a15048a8223c0c0202810120)]),(39835339948547,[(21,0x1c000c400610030417808aa802d100a804b22099082481062819120b8820c40aa121504828220c0c2e04970141)]),(3039127229194,[(21,0x1c005d001e2027080f8209c0415041a8111402594014840e4081140489054441a208510248415c0c1a04950122)]),(82275897258636,[(14,0x340099002c0425022a8095220c9085c442e1801090b84134111a048d0123)]),(37459694979598,[(18,0x320198103a806510068083280090204502e24191047881642416104b05048245c112e060f024a)]),(5197627809296,[(7,0x5042a8103402a91064302608910147)]),(27540851935505,[(7,0x640332017410ba043d00920a0d0486)]),(35367073431572,[(5,0x1a001a2004441620510c00)]),(19571500880406,[(5,0x1810ba043d009a44030c03)]),(93735785915802,[(2,0x32001014a)]),(109528729536815,[(2,0x22215048c)]),(72582995678003,[(2,0x288050129)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 776, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 776, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83820081153411,[(20,0xe0006200308018104c0455100a810b40259404c88264083140c8905c40aa121504828220c0c2e02830124)]),(31619877084292,[(18,0x3400d9006c4036100f040d4400a10450232804328029101c8116241109028411c122a06130248)]),(50975655110149,[(21,0x1a002c800e200b01054806a1065082a821140289102c81022809110b8810c301a14190483822240c2e0297012a)]),(31048421714694,[(15,0x6401702138089a102504128045210b8a0543022140d090b841141116048f014b)]),(21054671624970,[(9,0x1c005c203d041a500522038905420ae04950122)]),(32150476370957,[(19,0x6800b10038403c105d201a840d4108a0425009a500521029021448222053090a8285412220295012c)]),(64191930042894,[(8,0xc8066101e880340868505420960a09024a)]),(72884526135439,[(6,0x28103280589034440618110825)]),(57974185942160,[(7,0x60832901314058811c30260891024a)]),(35379937165332,[(6,0x380194400a043c441618010249)]),(48432230541589,[(3,0x7001288052109)]),(102049911956632,[(2,0x244190509)]),(55938867933337,[(8,0xe002e080b020f8082a402c4412140d0507)]),(67358316388506,[(2,0x308011102)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 776, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 578, 776, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 578, 776, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N20.H4 := by
  intro m hm
  change m ∈ ([3328, 1184, 1284] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified1184
  · exact verified1284

end E19InsideTwelveTwoGroup375e837415b2N24

private theorem E19InsideTwelveTwoGroup375e837415b2N20.checked : E19InsideTwelveTwoGroup375e837415b2N19.H1 := E19InsideTwelveTwoGroup375e837415b2N20.main E19InsideTwelveTwoGroup375e837415b2N21.checked E19InsideTwelveTwoGroup375e837415b2N22.checked E19InsideTwelveTwoGroup375e837415b2N23.checked E19InsideTwelveTwoGroup375e837415b2N24.checked

namespace E19InsideTwelveTwoGroup375e837415b2N25

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup1f5770370ae0N0

private def H1 : Prop := ∀ m ∈ [1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 1096] ++ [m])

private def H2 : Prop := ∀ m ∈ [3088, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 1096] ++ [m])

private def H3 : Prop := ∀ m ∈ [3328, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 1096] ++ [m])

private def H4 : Prop := ∀ m ∈ [1312, 3200], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 578, 1096] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1184, 1282, 1296, 1312, 3088, 3200, 3328] : List Nat).all (fun m => (([1296] : List Nat).contains m || (([3088, 1184] : List Nat).contains m || (([3328, 1282] : List Nat).contains m || ([1312, 3200] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup375e837415b2N19.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([1096] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 578, 1096] [1184, 1282, 1296, 1312, 3088, 3200, 3328] [266, 808, 0, 0, 808, 0, 0, 384, 384, 1568, 480, 690, 1568, 1568, 484, 694, 400, 627, 496, 722, 726, 0, 504, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup1f5770370ae0N0

namespace E19StarGroup1f5770370ae0N1

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(14550848603523,[(48,0xc4004110702090441a012c1106601304419404c110644130441904341106210d044188154110612150441e00040c2f1001030bc20040c2e808b030ba012c0c2e6013030b9404c0c2e410d030b9020c0c2e2819030b884340c2e2099030b881540c2e0883030be0004051310010144c20040512804b01449804c0512501301449104c0512410d01448a0640512210d014488154051380010124c4004049308010124a022c0492601301249404c049244130124904340492408301248a0640492210d012488264049208830124),(48,0xa012c81078001140cc400450330209140ca022c5032804b140c9404c50324413140c9043450324083140ce0004421b10011086c2004421b02091086a022c421a804b10869404c421a441310869020c421b8001104cc400441330801104cc08244132804b104c9404c41324413104c9043441338001102ac400440ab0801102ac082440aa808b102a9404c40aa4413102a9043440aa4083102ae0004242b0801090aa022c242a804b090a9804c242a4413090a90434242a4083090a8a064242a210d090a88264242b80010441),(33,0x310014045c2005011702094045c4005009708014025c0825009780013009c4004c02708013009c0824c026808b3009a012cc02780012809c2004a02702092809a022ca026804b2809e0004882710012209c2004882702092209a022c8826804b2209e0004821b10012086c2004821b02092086a022c821a804b2086e0004810710012041c2004810702092041)]),(4166975656964,[(48,0xc4035082308074208c084d0823200d4043c8035008e84113007c8034880f200d208ba1044822f100d1208c201c482302131208a021c4822804712089045c482284111047c8034280b08070a02c084c280a80870a02a011c280a600f0a029045c280a208f0a02c8034242684110909890442427200d0821c201c208702130821a10442086808708219803c2086440708219045c2086241108218823c2087200d03098410c0c27200d0143a1044050e2411014385014050e10430143c8034048e8411012389044048e14050123),(1,0x3200d4208)]),(108939858781701,[(45,0x3400b420ac0415082b400b4028c041500a301053005c0414881720032040c0414810284152040d002c500701051401a10545007400b108ad002c412b0105104ae0014302b400b0c0ac800c302b02050c0ac0414302a80510c0a9802c302a440b0c0a9042c302a40810c0ae0014281b400b0a06c0414281a40810a068a00c281a21150a06e0014209b400b0826c0414209a408108268a00c209a21150826d002c112b2003044ac0414112a140d044a84134112b400b0129c041404a618150129)]),(31154766231815,[(47,0x340174802c1045200b40174049c1045012704113004a4014c0129005220be0024842f0411210ba4014842e8093210be0024482b4017120aa4014482a4217120ac1044422a9005108a9085c422b40171027c1044409e900510279085c409f04110c04a024c301242170c0489054301221150c048813c301340170901c10442406204f0901e0024092340170244a40140912600902489085c0912211502448813c0912180902488480c091340170140c104405029005014086024050304110121a4014048604890121)]),(47700260162569,[(11,0x3040f4024c103c8117010f12099022c4827010f090cc80040927100f0249c200c0927010f0249a01240927010f014c)]),(11356802880140,[(22,0xc8015201720052805c1064a01704191402a402c500a500b1202c1064410a900b104288214300320050506c4024141b04190506a402c141a8095050698014141a500b050689014141a208505068502c141b04190446a402c111a24050446)]),(73923544847888,[(22,0xc2015202b0115404bc0454a02684192809c8034841310132104c2014841301152104a1064841280472104a405482129015204490824500a84190c0990824283242090829a10641122420904489404c092a4109024a8a014092a1053024a)]),(102635907584534,[(8,0xc045d202242151042e003c141340150504c045c1412840f0504a012c1412408d0504)]),(82257630475416,[(3,0x34017030ac04440c2a1803030a)]),(36686806172063,[(6,0xc040440964403050388404140e204b0503c084c09120a070244)]),(1357656047008,[(1,0x220450a07)]),(63051732375841,[(1,0x210550504)]),(24295599972649,[(4,0xc085d201a8407108ba101c4092900d0303)]),(41526247067051,[(1,0x241190503)]),(19984693297454,[(2,0xc1024820b04090829)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 1096, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 578, 1096, 1296] tree1296 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup1f5770370ae0N0.H1 := by
  intro m hm
  change m ∈ ([1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1296

end E19StarGroup1f5770370ae0N1

namespace E19StarGroup1f5770370ae0N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(45804900163586,[(48,0xc0464111ea00d0447a405c111e6009044790804111e2407044784144111f40090300c405c0c0308190300c04640c02a00d0300a405c0c0280910300980240c02408903008a0340c02208d0300860540c02105103008223c0c0340090147c405c051f08190147c101c051f01190147a8034051e9017014798024051e280d01478901c051e1815014784144051f40090121c405c048708190121c101c048701190121a8034048690170121a0244048660090121902240486280d01218901c0486208d0121860540486088f0121),(48,0xa405c480e8091120390804480e40891203d0024411b10171046c2064411b04071046c0464411a9017104690804411b40090c0ac101c302b01190c0aa8034302a80910c0a98024302a42010c0a90224302a24070c0a88234302b40090828c206420a304070828c046420a2a00d0828a024420ae600908289080420a2408908288a03420a2240708288823420a34009050ac405c142b0407050ac0464142aa00d050aa405c142a8091050a98024142a4089050a8901c142a208d050a84144142b40090447c405c111f04070447),(45,0x340095006c405d401b08195006c101d401b01195006d0025202f0819480bc101d202f0119480bd0025012310174048c2065012304074048c0465012310173004c2064c01304073004c0464c01290173004a0244c01310172100c2064840304072100c04648402a00d2100a405c840280912100c405c811308192044c101c811301192044a8034811290172044d0024501b10171406c101c501b01191406a405c501a8091140690804501a40891406d0024480f10171203c2064480f01191203)]),(22308390607876,[(48,0xc803c822f0807208bc1034822ea007208ba022c822e8059208ba0164501e440714079045c501e805912089045c4823400d1087c201c421f040d1087a022c421e805910879101c421e805910479101c411e41171047d00342427200f0909c201c2427040d0909c04342426a0070909a022c2426805909099805c2426440709099045c2426280f0909890442426210f09098823c2427200f08219101c2086411708218843c2087200f0309a01640c26411703098843c0c27200f0145a01640516440701459045c0516210f0145),(13,0x3200f4045d003500b3200f402cc201d00b3040d402cc043500b28059300bc803c880f08072208c0434880ea0072208a022c880e80592203)]),(27610336929285,[(48,0xc4015082b10054028a1054c01710052205a4034881710052085a4034821684152085c800c811684152045a0144811684151401d0014442f1005110ba4034442e8415110ba0144442e440b110b9042c442e408b110bd0014283320030a0ca800c283280510a0c9802c2832410b0a0c9022c283228030a0c8885c2832841508268885c209b2003050ba1054142e8051050b9102c142e410b050b85064142f2003044aa0144112a440b044a9042c112a2217044a85064112b20030129a105404a6440b01299042c04a614190129),(3,0x320034806d0015082b2003420a)]),(38904170810377,[(22,0xc80048417100f1080a40144202420b10809022c420320010c0a9104c302a21010c0a9022c243320010249c403c092708030249c043c0926a0010249a40140926600102499082c092621010249860540926121902498840404aa0493012a)]),(812094174221,[(30,0xc201d081b20132808c201ca022840d2808a0134a022840d2102a0134840b0807110a94044442a840d1089940444226840d104994044412740051029c400c40a708071029a403440a6840d10299404440a6420510299021440a708070a0790814281e21130a078824c281e20530a0794044142a211305088814c14225011012c)]),(2894824774926,[(10,0xa020c44128083102c9043440b280830a0aa1054241620590905a1054110a205904428482c110a20590307)]),(30572294546320,[(11,0x3010d420cc1064a013010d2804a0244a012500914059402411234009024a94024092a280b024aa1064052250090148)]),(39657591952146,[(4,0xc102c4403010b1100c042c281a140d0140)]),(61762045816856,[(6,0xa801ca00284110c01a012430065001030ca012409320a13024c)]),(57834749338270,[(5,0x3010f10249104c409241170c0588124301620490141)]),(98259457319327,[(2,0xc10644096204b0244)]),(81963881666852,[(1,0x210490248)]),(72158715519273,[(1,0x22117044c)]),(49332701643948,[(1,0x241010247)]),(80085227151663,[(1,0x222150c02)]),(110688620128688,[(1,0x250071201)]),(102588023540029,[(1,0x222110243)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 1096, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 578, 1096, 3088] tree3088 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90563248962817,[(48,0xc8024142b0407050aa0214142a804d050a9400c142a4407050a9040c142a2409050a88404142a2049050a8412c142b800f044cc802411330407044ca013411325003044c9101c11324103044c8902411322101044c881241132104b044ce003c090f20090243c203c090e804d02439400c090e410302438a054090e2101024388124090e1819024384864090e104b024382854090f800f014cc80240533080f014cc101c0532804d014c9400c05324407014c9040c05322815014c8902405322101014c881240532104b014c),(48,0x9040c4813800f1080c203c420304071080a02144202804d10809400c420244071080e003c4093080f1024c101c4092808510249400c4092440710249040c4093800f0c0cc8024303304070c0ca02143032804d0c0c9101c303241030c0c89024303221010c0c881243033800f090cc80242433080f090cc101c24328085090ca013424324407090c9040c24322815090c8902424322101090c881242433800f0825c80242097080f0825c101c2096808508259101c2096410308258a054209624090825884042097800f050a),(35,0x320094042c203d010b04074042c8025009b080f4026c101d009b800f2801c8024a007080f2801c101ca00680852801a0134a007800f2203c8024880f080f2203a0214880e804d2203e003c820720092081c203c820704072081a02148206804d2081e003c502b0407140aa0214502a804d140a9400c502a4407140a9040c502b800f1204c203c481280851204a0134481250031204)]),(45804941884802,[(48,0x9080420a2408908288823420a34011050ac4064142b0119050a98024142a4089050a88234142b40110447c4064111f0119044798024111e42010447e004c0c0340110300c40640c0308190300c04640c0280910300980240c0241090300902240c02280d0300882340c0218150300841440c02088f0300d0044050310190140c046405026009014086054050380130120d0044048310190120c2064048304070120c046404828091012098024048241090120902240482280d01208901c0482208d0120860540482088f0120),(46,0xc4065012301194048e004cc01310193004c2064c01304073004c0464c01280913004e004c840310192100c2064840304072100c0464840280912100c4064821380132044c4064811308192044c101c811301192044d0044501b10191406c0464501a4201140690224501b40111203c4064480f0119120390804480e40891203e004c411b40111046c4064411b08191046c101c411b0119104690804411a41091046d0044302b01190c0a98024302a42010c0a90224302a208d0c0ac046420a260090828)]),(40939102503427,[(18,0xc40050096804b3009c40048826804b2104a012c4106501310419104c41071001102a9082440aa6013090a8820c242a12150441a012c0c2e5013030b881540c2f1001024b9804c092e4209024b)]),(83879162713092,[(30,0xd0035400f040d5003c084d400f010d5003d003501330213404cd003500b30213402cc043500b30213300bc084ca02f010d280ba801ca02f02132203c0434880ea0072208c084c822ea007208bc084c501f02131207d0034421f02131087c084c411f400d0821c084c2086a0070821c803c048e5017012391044048e210f0123)]),(80463320940808,[(11,0x2804d204ae0034442b0811110ac103c442a804d110a94004442a4417110a9045c442a4097110a90254409222150247)]),(65292449877001,[(16,0xc200d400320012105a8004841720012045a80048116420b10809022c4202a0010c0ac043c2432a001090c9022c2433010f0249a80040926a001014ca800404aa0493012a)]),(81725549517452,[(8,0xc4025401b10091082a8054141aa0150446c80140c2ea00d030b884140c2f400d0247)]),(72658020506126,[(17,0x320194101c401d0407080f4101a080c821a82032040a080c50328203120ac401c441280831104a080c411e8203102ca080c301622090c05a080c209622090825a080c112e2209044b)]),(1899092925968,[(5,0x34009410ac0435042a82153004a0854a02740090907)]),(77041071112978,[(5,0x282012205c082c810701091100c082c302f020b0441)]),(85523814175254,[(2,0xc1035041282091089)]),(94285541725594,[(4,0xd000c440b40031025c042440968205024c)]),(101810909520542,[(1,0x302071024)]),(27879916708255,[(1,0x302130244)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 1096, 1184] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 578, 1096, 1184] tree1184 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup1f5770370ae0N0.H2 := by
  intro m hm
  change m ∈ ([3088, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified3088
  · exact verified1184

end E19StarGroup1f5770370ae0N2

namespace E19StarGroup1f5770370ae0N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89785407223810,[(48,0xc101c20a301190828a080420a2808f08289802420a2420108289042420a2408908288a03420a2240708288823420a34011050ac405c142b0407050ac0464142a9017050aa023c142a6009050a90424142a4089050a8901c142a208d050a84144142b40110447c405c111f04070447c0464111e90170447a0804111e6009044790804111e410904478901c111e10510447d00440c0310170300c20640c0301190300a405c0c02808f0300980240c0241090300902240c02280d0300882340c0218150300841440c02088f0300),(48,0xc405c811308192044c101c811301192044a405c811282012044d0044501b10171406c101c501b01191406a405c501a82011406a023c501a4201140690424501a40891406d0044480f10171203c2064480f01191203a405c480e82011203a023c480e4201120390424480e40891203d0044411b10171046c2064411b04071046c0464411a90171046a0804411a4201104690424411b40110c0ac101c302b01190c0aa0804302a808f0c0a98024302a42010c0a90424302a40890c0a8901c302a208d0c0ad004420af08190828),(33,0x34011480bc2065202f0407480bc0465202f40114100c405d040308194100c101d040301194100d0045011f10174047c2065011f04074047c0465011f10173004c2064c01304073004c0464c01290173004a0804c012808f3004c405c840308192100c101c840301192100a405c8402808f2100c405c821308192084c101c821290172084a08048212808f2084)]),(23346916459011,[(48,0x9104c41071001102ac200440ab0417102aa082440aa808b102a9404c40aa4413102a9082440aa410d102ac2004242b0417090aa022c242a804b090a9804c242a4413090a90434242a2819090a8820c242a804b04419404c11064413044188154110612150441a012c0c2e5013030b881540c2f1001024bc2004092e8209024ba012c092e6013024b9404c092e4209024b90434092e2819024b88154092e1215024bc4004050708010141c105c0506804b01419804c0506501301419104c0506410d01418a064050620550141),(21,0x310014025c2005009704174025a012cc02708012809c105ca02682092809a022ca026804b2809c4004882708012209a08248826808b2209a012c8826804b2104a012c821a804b140c9404c50324413140ca012c410650131041)]),(47367186653957,[(47,0x34015420cc4015082b0105420ad005500a301054028c0414881684152083a1054811680512045a105450068051120cd0054442f1005110bc1064442f0105110ba1054442e8051110b9102c442e4107110b9022c442f40150a06c0414281a82110a06a0144281a41070a069022c281a28030a068885c281a8419044a8885c112a140d044ad005409330105024c8885c09334015012bc401404ab0419012ac041404aa8419012a9102c04aa4107012a9022c04aa2803012a8906404aa140d012a8225404ae0499012a)]),(91680645286921,[(36,0xc0865200b02193005c0864882690052209c0864822b02192045c0864500302191200c403c420308031080c0864420290051080a08644202441310809082c4202408b1080c0864302a44130c0a88404302b010f090c9022c24322401090c88404243302190249a4014092621010249860540927010f014ca401405322401014c8840405321815014cc200c04aa9005012a9802c04aa2101012a)]),(103515896224522,[(14,0xc203d082a84153003c0414a00e84152802a1054841b080f110694014441b40071084a1054421250051084a1054410a21090440884240c1a50070122)]),(13547232893580,[(20,0xa402c441a80951106c1064420a808d10828885c301b08010a05a0234281660050a0588414281620850a05d0044241a500b050688414141a140b050682834091f401101468502c051a808d012b8821404ae180d012b)]),(10158079848717,[(12,0x940144822804d1089c044440a6900d1029a103440a6840d0c01a0134300620530c01a1034142a804d050a91014142a2053050a)]),(73194883030286,[(15,0x30209420ac0825010702091047c082440b24081102cc0824282a42090a0a88164282a8415090588164241702090825a10542096220908258843420970209044b)]),(31377961663119,[(1,0x284150144)]),(66045871018770,[(1,0x3020b4029)]),(32573706608793,[(2,0xc083ca0064415082c)]),(75426935382686,[(2,0xd004c409210550141)]),(39074313085220,[(1,0x210490248)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 1096, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 578, 1096, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4284457046401,[(48,0xc083c112a900d044aa101c112a4407044a8885c112a2109044a8412c112b2009030cc20540c32900d030ca02140c322815030c884240c321815030c8412c0c320895030cc802409330815024cc083c0932900d024c8a05409322217024c8842409321815024c8412c09320a17024cc802405330815014cc103c0532900d014ca101c05324407014c8a05405322109014c860540532104b014cc802404af0815012bc103c04ae900d012ba101c04ae8085012b9101c04ae2815012b8842404ae1815012b8225404ae0499012b),(48,0xa0214880f040f140ac083c502a900d140aa101c502a8085140a9101c502b0815110bc103c442e900d110ba101c442e8085110b9101c442f08151084c103c4213020f1084a4034421284071084a0214421244071084c8024302b040f0c0ac083c302a84070c0aa0214302a44070c0a8885c302a21090c0ac8024209708150825c103c2097020f0825a101c2096808508259101c2096281508258885c209621090825c8024142f040f050ba4034142e8407050ba0214142e4407050b88424142e104b050bc8024112b040f044a),(15,0x320094806c2055201b040f4806c083d201b20094203c2055080f020f4203c8025010b08154042c103d010b020f4042c8024880f08152203c083c880e900d2203)]),(88218102520323,[(48,0x9404c50324209140c90434503310011041c2054410704171041c0804410701151041a401c4106820910419404c410644131041908244106410d1041c105c242a808b090a9804c242a4413090a90434242a2819090a8820c242b01150823a0824208e6013082390824208e410d08238820c208f10010441c04541106820904419804c110650130441908241106410d04418485411071001024bc0454092e8209024b9804c092e5013024b90824092e410d024b84854092f10010141c04540506601301419404c0506410d0141),(40,0xc0455200f10014104c2055041304174104c0455041310014045c0455011710013009c2054c02704173009c0804c02701153009a401cc02682093009a022cc02708152809c105ca02702012809c0454a02682092809a022ca02710012209c0454882682092209c4004841308152104c105c841301152104a401c8412808b2104c4004821b08152086c105c821b02012086a401c821a82092086a022c821b1001140cc045450328209140c)]),(31102873015300,[(47,0x3400d4109c803d0427400d404ce0034c02f800d2203e0034822f200f208be0034501f400d1407e00344823400d1208c201c482302131208a084c4822809912089045c4823800d1087d0034421e82131087e00344117400d1045e0034280b400d0a02c803c280b08070a02c084c280a82130a02a0264280a60170a029045c280a280f0a028843c280a208b0a02e00342427400d0909c803c242708070909890442426210f0909e00342087400d0821890442087800d0309d00340c26601703099045c0c26208b0309)]),(32316550535431,[(30,0xd005d200b40174208a1044c0138009280ba1044a02f8009204bc1044812e9005204ba1044812e900512089405c482240971208e0064301340170c0498054301240970c04890443012841109019025c240780190244d005c091380090140d005c050224110140e0024048740170121980240486501701219025c048624110121)]),(98055373029640,[(17,0x3800d210bc2044812b0115204bc0454481e42171207e0034442a5001110a9045c442a4097110ac0454280242170a0090254280222150a0090254208301150307940040c1e40950307)]),(47700254395401,[(11,0x320012105c80048116821520459082c4202408b1080c043c302a420b0c0ac043c24321413014cc043c04aa1413012a)]),(11356802718348,[(19,0x320052805c40244833400d110bc4024442f100910829402c420a820d0c008821430031009050698014141a500b050689064141a208505068502c141b400d044789064111a140b0446c402404ae2085012b)]),(812239401229,[(11,0x310034206c0445081a840d2102a1034820b0111110aa103441278017050ac0444142a4105050ae005c11224105012a)]),(2817694636558,[(1,0x310070307)]),(55346519442323,[(1,0x310152046)]),(12439300491796,[(2,0x9025c500240970505)]),(102567053890070,[(2,0xc085c811b40150504)]),(32573706608793,[(1,0x241030c0a)])] [(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 1096, 1282] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 578, 1096, 1282] tree1282 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup1f5770370ae0N0.H3 := by
  intro m hm
  change m ∈ ([3328, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified3328
  · exact verified1282

end E19StarGroup1f5770370ae0N3

namespace E19StarGroup1f5770370ae0N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5754730414595,[(48,0x9804c242a4413090a90434242a2819090a8820c242b10010441c105c110682090441a012c1106601304419404c110644130441908241106410d044188154110612150441c40040c2f0801030ba022c0c2e804b030b9804c0c2e5013030b904340c2e2819030b8820c0c2e2055030b8220c0c2f1001024bc2004092e8209024ba012c092e6013024b9404c092e4209024b90434092e2819024b88154092e1215024bc4004050708010141c105c0506804b01419804c0506501301419104c0506410d01418a064050620550141),(48,0xa012ca02710012209c2004882682092209a022c8826804b2209c4004841308012104c105c8412808b2104a012c841310012086c2004821b04172086a0824821a808b2086a012c821b1001140cc105c50328209140ca022c5032804b140c9404c50324413140c908245032410d140cc4004410708011041c105c410682091041a012c4106501310419104c4106420910419043441071001102ac200440ab0417102aa082440aa808b102a9404c40aa4413102a9082440aa410d102ac2004242b0417090aa022c242a804b090a),(19,0x310014104c2005041304174104c4005011708014045c105d011710014025c2005009704174025c4004c02708013009c105cc02682093009a022cc026804b3009c2004a02704172809a0824a026808b2809)]),(57497324524548,[(48,0xd0034411f02131047d0034280b200f0a02c201c280b02130a02a081c280a80870a02a011c280a60170a029045c280a280f0a028843c280a208f0a02d00342427200f09098843c2427400d0821c803c208708070821c084c208682070821a021c2086601708219101c2086411708218a03c2086210f08218823c2087400d0309c803c0c26210f03098410c0c27400d0143c803c050e210f014385014050e10430143d0034048f200f0123a0264048e6017012391044048e411701238a03c048e210f01238823c048e14050123),(22,0xd0035040f200f4103d0035010f200f4043c084d010f400d4023c803d008f02134023c084cc02f200f2203c084c880f200f208bc084c822f400d1407c084c501f400d1087c201c421f02131087a081c421e80871087a011c421e44071087)]),(49600582592005,[(48,0xc04145006900d1401902045007400b110bc4014442f0805110bc0414442e900d110ba0144442e4419110b9042c442e4081110bc0414412a900d104ac0414282a40810a0a8885c282b0105082690204209a22170826d002c142f2003050bc4014142f0105050ba4034142e8051050b91064142e410b050b90204142e2095050b85054142e104d050bc04140c2e900d030b902040c2f400b024ac800c092b0105024aa4034092a2217024a84134092a0a17024ac401404ab0805012ac041404aa900d012a9020404aa0495012b),(16,0xd002d201b20034806c2015201b01054806c0415042301054028c04148832900d220ca4034821720032040c4014810308052040c04148102900d2040a0844810280512040)]),(106851734225160,[(23,0x3040f4806e0034c00b01153002a4034c00b800d2800c0454a003800d210bc0454842e900d210be0034812b040f204ae0034442b040f110a94004442b800d1024c04544092900d1024902544093800d0a009085c280220490a00e00340c1f800d0247)]),(52938361346826,[(14,0xe002c880f800b1084940144212420d1084902044213800b1042e002c111f40070447c0414111e21090447884240903800b01229401c048a088f0122)]),(19881453984270,[(22,0xc8064841280831104c401c421a900b1086c8064301682030c05a020c301642090c059043c301640810c05888243016210d0c058823c301620590c05902042412205909049082420972019044ba402c112e2209044b8412c112e180b0304)]),(3554802771472,[(10,0xc0455012f200d2804d0024302701150c09a011c302660090c09910243026141904488604c092a1813012a)]),(67145474654994,[(7,0x3020b4809c082c810704151084c082c110701090140a404c05030415012c)]),(41543349064214,[(10,0xc085ca02b800f1406e003c2413800f0504c1034141280850504980541412501505048844c1413800f0142)]),(106515865940121,[(5,0x3020f1020e002c302b04050c0ac083c302a20410507)]),(62963554017434,[(1,0x21817014a)]),(31446503826078,[(1,0x30117090a)]),(107055550341535,[(1,0x302130244)]),(80522451303840,[(1,0x380152085)]),(71469918699809,[(1,0x3800b082a)]),(4604910963875,[(1,0x3400f1021)]),(49353624937896,[(1,0x304150825)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 1096, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 578, 1096, 1312] tree1312 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(11398407044353,[(48,0xc04042096808508259101c2096410308258a054209624090825c8024142b0407050ac0404142a8085050aa0134142a4407050a9040c142a2409050a88124142a104b050ac802411330407044cc04041132804d044c9101c11324103044c8902411322049044c8412c113320090243c203c090f01010243a0134090e410302438a054090e2049024386054090e121902438412c090e0a150243c80240533080f014cc101c05330101014ca013405324407014c9040c05322815014c8902405322049014c860540532104b014c),(48,0xc0404880e80852203a0134880f20092081c203c820704072081a02148206804d2081c101c502b0101140aa0214502a804d140a9101c502a4103140ac203c481301011204a02144812804d12049040c4813080f1024c101c409301011024a02144092440710249040c409320090c0ac101c302b01010c0aa0214302a804d0c0a9101c302a41030c0a89024302a20490c0ac80242433080f090cc101c24330101090ca02142432804d090c9101c24324103090c8a05424322409090c88124243320090825c203c209704070825),(10,0xc8025010b080f4042c101d010b01014042c8025009b080f4026c101d009b01014026c8024880f080f2203)]),(45804942112770,[(48,0xa0804811340111406a0804501a4201140690224501b40111203a0804480e4201120390224480f40111046c2064411b04071046c0414411a8201104690804411a41091046d0044302a82010c0a98024302a42010c0a90224302a208d0c0ad004420ae820108289802420a2420108289022420a2208d0828d0044142a6009050a90224142a208d050ad0044111e8201044798024111e42010447d00440c0308190300c04140c0280910300980240c0241090300902240c02280d0300882340c0218150300841440c02088f0300),(17,0x340114100c2065040304074100c0415040308193004c101cc01301053004a0804c01280913004c2064840304072100c0414840280912100a0804821308192044c101c811301052044)]),(102511753658883,[(28,0xa012cc02708012809c0434a02682092809a022ca026804b2809a08248826804b21049404c5032804b10419404c410644131041a082440aa5013102a9082440aa6013090a8820c242a50130441848541106804b030b9404c0c2e2055030ba0824092e6013024b9404c092e4209024b9804c050650130141)]),(83879431148548,[(42,0xd0035400f400d404cd003500b3200f280ba801ca02ea0072208a801c822e50171208d0034421f08071087a0264421e805910879405c421e44071087d0034280b200f0a02c201c280aa0070a02a0264280a80590a029805c280a41170a028a03c280a210f0a028823c280aa00708218843c2087200f0309a801c0c26210f0309d0034048f200f0123a0264048e601701239405c048e441101239045c048e280f012389044048e210f01238823c048e14050123)]),(109272914988041,[(22,0xc200d4003040f5000c043d400320012105a8004841720012045a80048117040f10809082c4202408b1080a8004302a21010c0aa8004092621010249a800405322101014cc200c04ab040f012ac043c04aaa001012a9022c04aa0493012a)]),(35996466263053,[(32,0xd0015081b20134206c201d081b20134108a1034a022840d2102a1034810a804d2042d0014442b0807110aa1034442a804d110a94044442a4085110aa1034422682111089a1034412740051029a103440a640851029a0844281e42050a0790214281e22150a078814c281e840d082c8885420b2840d050a94044142a2113050a8503c142a840d012c)]),(108441498590478,[(20,0xc0825082b02092086a1054821b02092040c082450328415140cc0824482a410d1104c0824411f0209102cc0824282a8415090490204241302090825c0824110a8415044288824110a14150442a1054051214150144)]),(48164522533776,[(6,0xc0435083284193004c1064a01340090907d0024092a0891012a)]),(27059855444753,[(8,0xc0815009302052801c0814423302050c06a103c301a2119044bc0814090e180d0122)]),(106178129314578,[(7,0x302154045c0854881701091100a022c4402440b110088804302f01090a06)]),(41644679901337,[(3,0x3020f3004c1014441221070907)]),(89312809105692,[(1,0x2220b0249)]),(80656533856671,[(2,0xc085d4016a00b0907)]),(12720168895394,[(3,0x2a0110504a8044111b400b0144)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 578, 1096, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 578, 1096, 3200] tree3200 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup1f5770370ae0N0.H4 := by
  intro m hm
  change m ∈ ([1312, 3200] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1312
  · exact verified3200

end E19StarGroup1f5770370ae0N4

private theorem E19StarGroup1f5770370ae0N0.checked : E19InsideTwelveTwoGroup375e837415b2N19.H2 := E19StarGroup1f5770370ae0N0.main E19StarGroup1f5770370ae0N1.checked E19StarGroup1f5770370ae0N2.checked E19StarGroup1f5770370ae0N3.checked E19StarGroup1f5770370ae0N4.checked

private theorem checked : E19InsideTwelveTwoGroup375e837415b2N19.H2 := E19StarGroup1f5770370ae0N0.checked

end E19InsideTwelveTwoGroup375e837415b2N25

namespace E19InsideTwelveTwoGroup375e837415b2N26

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 1567,
skip 479,
skip 689,
skip 387,
skip 1567,
skip 483,
skip 399,
skip 626,
skip 495,
skip 721,
skip 725,
skip 407,
finish [(48003922900994,[(48,0x8415c142b40090488c405c122304070488a404c12228091048a980241222420104889022412222407048888234122210570488d0024112b1017044ac101c112b0119044aa404c112a6009044a90804112a2407044a8415c112b40090300c405c0c0308190300c04640c0290130300a02440c0260090300902240c02208d0300860540c0210570300824440c0208950300d0024048710170121c2064048704070121c0464048690130121a0244048660090121902240486240701218823404861815012182444048608950121),(48,0xc2064811304072044c0464811290132044d0024480f10171203c2064480f01191203a404c480e8091120390804480e40891203d0024411b10171046c2064411b04071046c0464411a9013104690804411b40090c0ac101c302b01190c0aa0244302a60090c0a90804302a40890c0a8901c302a208d0c0ad002420af0819082bc101c20af0119082ba024420ae6009082b9080420ae4089082b8901c20ae208d082bd0024142b1017050ac101c142b0119050aa404c142a8091050a98024142a4089050a8901c142a208d050a),(22,0xd0025202708194809c101d202701194809d0025012310174048c2065012304074048c0465012310173004c2064c01304073004c0464c01290133004a0244c01310172100c2064840304072100c0464840290132100a0244840310172044)]),(64028905406979,[(48,0x9104c242a410d090a9020c242a2083090aa012c120a501304829104c120a2219048288154120a12150482a04541106804b04419404c1106441304419043411062219044188154110612150441a04540c2e804b030b9404c0c2e410d030b881540c2f1001024bc2004092f0115024ba0454092e804b024b9804c092e5013024b90824092e410d024b88864092e2055024b84854092e0905024bc4004050708010141c105c050701150141a04540506804b01419804c0506501301419104c0506410d014188154050609050141),(48,0xa0454a026808b2809a012ca02710012209c2004882701152209a04548826808b2209a012c882681152104a012c841310012086c2004821b04172086a022c821a804b2086a04548106804b2041c400444330801110cc105c44330115110ca04544432808b110ca012c44325013110c9104c4432410d110c9020c443281151041a012c4106501310419104c4106410d1041c400440ab0801102ac105c40aa808b102a9404c40aa4413102a9082440aa410d102a9020c40ab0801090ac105c242a808b090aa012c242a6013090a),(12,0xc4005022b0801408ac105d022b10014025c2005009704174025c0455009681153009a012cc02708012809c105ca02701152809)]),(22308390607876,[(26,0xc803d200f400d408cc803d0233200f4043d0035008f200f4023c803c880e90072208c803c822e9007208bd0034408e81191023d00342427200f0909a0464242620470909c803c2086811908219101c208641170821c803c122b200f0309d00340517200f0145a401c051610430145)]),(33074206254597,[(44,0xd002d082b2003420ac4015082b0105420aa1054c01684152083c800c811684152045d002c442e900d110ba1054442f01051021a4034408684151021c800c301a84150c06a0144301a440b0c069041c301a22170c068810c301b400b0a0cc800c283301050a0ca01442832600b0a0c9041c2832408b0a0c8885c283220430a0cc800c142e8415050ba0144142e440b050b9041c142e2043050b85064142e8415048385064120f20030129a105404a6440b01299041c04a614190129)]),(110664869288714,[(25,0x3080f420aa1054a00a84152106d001c4213080f1084a10544212500510849101c4212420d108490204421284151042a105420ae220d082b8842420ae8415044788424111e21090306d001c092a2109024a8415c092a841501408842405025007012288424048a04950122)]),(812231012621,[(14,0xc804ca00b20132102a04244822804d120894014482310031084a4034421280911084a013442128109050894014142221090508c804c112281090128)]),(31122048277392,[(4,0xc0454241e84190907c8034092a0a0f024a)]),(83614852340497,[(5,0x2810f0c0688464301a21190901860340926180d0142)]),(61765268090904,[(1,0x241011203)]),(107065619124377,[(6,0xc1014420e81070a0ca0254283221070a0c8822428321419044b)]),(106404865707418,[(1,0x22419014a)]),(97159979254175,[(1,0x224090907)]),(3849953499425,[(1,0x290150244)]),(33102430413097,[(3,0x308010a0290844280a1405014b)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 503,
skip 2185]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 578, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 578, 1344] tree1344 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup375e837415b2N19.H3 := by
  intro m hm
  change m ∈ ([1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1344

end E19InsideTwelveTwoGroup375e837415b2N26

private theorem E19InsideTwelveTwoGroup375e837415b2N19.checked : E19InsideTwelveTwoGroup375e837415b2N0.H4 := E19InsideTwelveTwoGroup375e837415b2N19.main E19InsideTwelveTwoGroup375e837415b2N20.checked E19InsideTwelveTwoGroup375e837415b2N25.checked E19InsideTwelveTwoGroup375e837415b2N26.checked

private theorem E19InsideTwelveTwoGroup375e837415b2N0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := E19InsideTwelveTwoGroup375e837415b2N0.main E19InsideTwelveTwoGroup375e837415b2N1.checked E19InsideTwelveTwoGroup375e837415b2N2.checked E19InsideTwelveTwoGroup375e837415b2N10.checked E19InsideTwelveTwoGroup375e837415b2N19.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := E19InsideTwelveTwoGroup375e837415b2N0.checked
