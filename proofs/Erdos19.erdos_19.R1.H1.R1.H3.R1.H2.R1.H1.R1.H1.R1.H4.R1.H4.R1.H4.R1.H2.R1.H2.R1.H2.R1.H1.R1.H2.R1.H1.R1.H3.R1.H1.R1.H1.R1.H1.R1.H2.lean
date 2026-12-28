import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup97fcad8f15baN0

private def H1 : Prop := ∀ m ∈ [560, 672, 2592, 2576, 2624, 2568], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

private def H2 : Prop := ∀ m ∈ [548, 704], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

private def H3 : Prop := ∀ m ∈ [530, 592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

private def H4 : Prop := ∀ m ∈ [580, 578], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([530, 548, 560, 578, 580, 592, 672, 704, 2568, 2576, 2592, 2624] : List Nat).all (fun m => (([560, 672, 2592, 2576, 2624, 2568] : List Nat).contains m || (([548, 704] : List Nat).contains m || (([530, 592] : List Nat).contains m || ([580, 578] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([328] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 140, 328] [530, 548, 560, 578, 580, 592, 672, 704, 2568, 2576, 2592, 2624] [0, 800, 0, 0, 0, 0, 0, 800, 800, 0, 0, 800, 800, 800, 800, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 384, 384, 800, 480, 1666, 800, 484, 0, 0, 0, 0, 800, 800, 8, 8, 8, 8, 8, 8] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup97fcad8f15baN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup97fcad8f15baN1

private def H1 : Prop := ∀ m ∈ [560], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

private def H2 : Prop := ∀ m ∈ [672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

private def H3 : Prop := ∀ m ∈ [2592, 2568], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

private def H4 : Prop := ∀ m ∈ [2576, 2624], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([560, 672, 2592, 2576, 2624, 2568] : List Nat).all (fun m => (([560] : List Nat).contains m || (([672] : List Nat).contains m || (([2592, 2568] : List Nat).contains m || ([2576, 2624] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup97fcad8f15baN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([560, 672, 2592, 2576, 2624, 2568] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup97fcad8f15baN1

namespace E19InsideTwelveTwoGroup97fcad8f15baN2

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup6cf085d56689N0

private def H1 : Prop := ∀ m ∈ [3088, 1104, 1282, 2816, 770, 1168], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [3136, 1216, 1284, 704, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [3200, 1296, 2624, 1184, 578, 772], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [3328, 1090, 1092, 2688, 580, 3104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([578, 580, 704, 770, 772, 1090, 1092, 1104, 1168, 1184, 1216, 1282, 1284, 1296, 1312, 2624, 2688, 2816, 3088, 3104, 3136, 3200, 3328] : List Nat).all (fun m => (([3088, 1104, 1282, 2816, 770, 1168] : List Nat).contains m || (([3136, 1216, 1284, 704, 1312] : List Nat).contains m || (([3200, 1296, 2624, 1184, 578, 772] : List Nat).contains m || ([3328, 1090, 1092, 2688, 580, 3104] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup97fcad8f15baN1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([560] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 328, 560] [578, 580, 704, 770, 772, 1090, 1092, 1104, 1168, 1184, 1216, 1282, 1284, 1296, 1312, 2624, 2688, 2816, 3088, 3104, 3136, 3200, 3328] [0, 0, 800, 0, 0, 0, 8, 8, 8, 0, 0, 0, 808, 0, 0, 0, 0, 0, 0, 0, 384, 1568, 480, 1666, 1568, 484, 400, 0, 0, 0, 408, 0, 0, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup6cf085d56689N0

namespace E19StarGroup6cf085d56689N1

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(71316640932096,[(18,0x31015820ac0455401e8083402b9804490164111204b90104440e180d090b8220c091202870120)]),(49068538345474,[(23,0x680131017840cc101e0232a00d440aa044d0122805320448901c4402208d102886054282e1211082b84144142a088f0121)]),(19385665358852,[(19,0x6801b200f8403c1035400e88014208a046501168059300b9045c4822208f10218484c208608430145)]),(89961773009422,[(15,0x6800320078805c201d10068403208690204441220590a0a8412c142e0885024a)]),(82480989461265,[(18,0x32019900bc400e022aa00f4406a105d021e8087280b9204444321803082482124092602850122)]),(91526324650899,[(10,0x308018205a103cc02e5003120b8825c408e14150144)]),(4639404989076,[(7,0x4c02e501720429011c141608830423)]),(111831864590870,[(20,0xd0056402708078206a4045081e8101402694044900e41152046901544826221310498500c090602850125)]),(108877693390234,[(5,0x18084a4044c006204b0509)]),(33243493240224,[(2,0x2140f0422)]),(70513628633634,[(2,0x248131025)]),(97548808563875,[(3,0x5202a08910425)]),(12200957714729,[(2,0x2880d202b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49067867258242,[(23,0x700274019a008c2066080f01195006a405d02268091402990224480e2201104688144302a1417090884144111e02810121)]),(107356552462851,[(20,0xe000620030815820ac04550816808b40259804ca026410d20288820c40a21807090a82254092e04950141)]),(45773944556548,[(18,0x3400d9007c1036041aa0074208a046501328059300b9045c4822208f102184814208608430245)]),(52968511546885,[(12,0xc800e200aa011420aa041ca01a410720458885c283208950129)]),(54203902568711,[(17,0x1c004c806608230119500aa104d01268053300a9202c80ae24110c028480c091202810124)]),(83383218146186,[(16,0xe002e041b0105408898024a00a4081202b88834301e140304408215c092a028d0122)]),(40188421450765,[(12,0xc400d201a810d240290424808a2411110a8822c40a61403042c)]),(36908905040658,[(4,0xc082d202648110241)]),(67784013874067,[(4,0xc802d202a50031207)]),(38003084472473,[(4,0xa402cc02a4803082c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(28181758381060,[(16,0xd0036401f08078206c084d10028411408aa0264c02e411712088822c240a10430421)]),(112433665551750,[(20,0xd00064017040d8109c044d0816820930009404490162403110b8820c302a121708228285c112a08450247)]),(12670876584842,[(23,0x7001740079009c204e041b01054407a0444c012500520839020480ae2415110688214301e1403082b81254051a024d0122)]),(30586794256910,[(15,0x62017080f4401a080d021e80832040890644412208f0a0a84824110a0857024a)]),(53479502727696,[(16,0xd003620270805820cc0435202a8419410ba040d012e5009202a8504c141e04990127)]),(3586735203473,[(10,0x28413410ba021c821640910c018225c109202850122)]),(56239678653331,[(6,0x310158804c102cc02e41030144)]),(94239166845462,[(10,0x3800f900ba103d0202808f24039012c280612090142)]),(13898531277976,[(5,0x18801c105c900240810128)]),(39058705034650,[(11,0x64026901130019040c8106240b11028822c14260847014a)]),(2292499614875,[(5,0x1c008c0865200640470424)]),(28296899399072,[(3,0x7002a40430443)]),(37459405275428,[(2,0x38007050a)]),(30106693142825,[(2,0x2900d2407)]),(84822014525742,[(2,0x290170441)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10589572336644,[(17,0x18403c1036042701155003a200508228119404ca0164a00a411712088823c240a10430421)]),(14178124674061,[(16,0xe005e202f08074806a103504225011240290214808a2411110a8822c40a61403012c)]),(45981307898382,[(14,0x308074401a100d0106410d20409014c441220590a0a8482420960885024a)]),(107767578956431,[(14,0x30103500ba085d01128057240190114482a22030a058500c241608890422)]),(703137499280,[(21,0x18809c2016083301155005a4055042e8103404b9402481124055120c888544096141308298283c093204950127)]),(64888805509393,[(18,0x30413808aa104d042e810f40439405c9022410b12098881440ae1803082482234109204930124)]),(109118510695315,[(15,0x6202b10098405c102e040a840f28019040c482e2097102386024282a10470144)]),(21700351988629,[(12,0xe00262013010748079043480a61219082682864111a0845014c)]),(32666985742486,[(8,0xc08252022810f402692054810a404b0142)]),(91824528371098,[(9,0x18800a802d009e408310458605c14260499014a)]),(62972006015391,[(7,0x7002f0213440a9010c300e04890129)]),(44144651747746,[(2,0x302090446)]),(80506383042851,[(2,0x240910425)]),(46255531852068,[(4,0xc402510028405050a)]),(48474230589873,[(2,0x288150142)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2889662348674,[(24,0xe004e80334011900cc2066080f01195006a084d0122410520448901c4422208d0c0a8505c24221051050a8223c10aa02810128)]),(98570475537667,[(18,0x380018800c105e041288054205a082d0116804b280990434482a20830c0384854092e02830124)]),(19386604753924,[(19,0x6801b200f8403c10360426a0074400a104502328099402c890444116140509098410c1116048b0121)]),(47855382891402,[(13,0x19009c204e041b01054205a042ca00a408111068603c20ae04950146)]),(48178946746894,[(11,0x6201702075001a200d021e8083204088824110a0857024a)]),(88663874817552,[(15,0x6801310138402c0435402e9015420ca040d00ae5009204489064141e04950127)]),(12112247376145,[(18,0x320178209c0455401e8413410ba043d010e501724088904c440a1205082482234109204930124)]),(19591596903186,[(13,0x18807c082d2026805324089042c440220830a068225c109604830140)]),(44245445918740,[(2,0x301094400)]),(76647450853910,[(5,0x1c007c805e081a90112403)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1168 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90849305968002,[(18,0x38013a008c406610330407808ca8035082681134048a014c81122201104688144282e088f0121)]),(102408699610499,[(13,0x1c000c400604130115500ca20150816808b30099401c821a40510124)]),(72162223492100,[(14,0x3400d9007c201e081b02135003a046501166017280b9045c4822208f0421)]),(19593028831758,[(16,0xc801e20170807500ca200d08068083208690204441220590a0a8412c142e0885024a)]),(91411009691152,[(10,0x340098402c0454c0165009202a85064141e04950127)]),(38500576676113,[(21,0x1900cc805e202b0413808aa803d081e810f4043a015cc032501724089042c809222050c0182234109a0493012b)]),(47545859539859,[(3,0x4482e18090122)]),(4645839063572,[(9,0x1c00cc100e0406810920428500c141608810423)]),(101554007847446,[(6,0x3800fa00a9201c301a14030241)]),(90185995718042,[(5,0x140279020c481618170509)]),(17756406225442,[(5,0x1810c9204c301a14070243)]),(56904468595626,[(2,0x224010445)])] [(0,[(23,0x0)]),(808,[]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x328)]),(0,[(21,0x328328000328)]),(808,[]),(0,[(19,0x328000328000000000328328328328328000000000000000328328328)]),(0,[(19,0x328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x328328)]),(0,[(11,0x328328328)]),(0,[(12,0x328000000328328328)]),(0,[(11,0x328328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[]),(0,[]),(0,[]),(0,[]),(808,[]),(808,[]),(0,[]),(808,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1168 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1168] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1168]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 1168]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 1168] tree1168 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup6cf085d56689N0.H1 := by
  intro m hm
  change m ∈ ([3088, 1104, 1282, 2816, 770, 1168] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified1104
  · exact verified1282
  · exact verified2816
  · exact verified770
  · exact verified1168

end E19StarGroup6cf085d56689N1

namespace E19StarGroup6cf085d56689N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46868835614082,[(27,0x6803340118203c08060232a00d480ba104d042681134048a014c81124043120388804411a20510c0a8505c24221051050a8223c108602810128)]),(89764351607299,[(17,0x18800c105d4016900b4104a022d0096410d204a9014c410620510c0384854092e04950141)]),(80958316514308,[(14,0x3200f8802c1035200a8411408ca026500b26017208b89044240a10430421)]),(109771497212810,[(22,0x340079009c400e041b0105420aa0444c012500520839020480ae220d10248600c28061057044081254051a024d0122)]),(45981307898382,[(4,0xc801c821a0a0f024a)]),(62275595652624,[(9,0x18809c1036021a8217404ba011ca0120a150127)]),(20908338301713,[(18,0x32019900bc104e0216a00f4209a085d021e8087300c9405c90222219082482124092602850122)]),(48619870113172,[(6,0x31015300b9205c40a212030500)]),(74998275396118,[(7,0x6042e804d280a9201c482620930a01)]),(12211695126825,[(2,0x290052407)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46867861749122,[(23,0x700274011880cc2066080f01195006a104d042681134048a014c81124043120388804411a14170821828541422088f0120)]),(98560459407875,[(22,0x380018800c2056082f0415808aa102d0412808b40259804ca026410d20288820c40a21215082882254092e04950141)]),(80958316514308,[(19,0x6801b200f8403c10360426a0074208a046501328059300b9405c822e241110478810c240a10430421)]),(56984184883978,[(16,0xe002e800f20138082a0444a00a410720409015c441a20490a0182204109e04950122)]),(110555022340365,[(16,0xe005e200701114206a0845021260052802920144822208b10298500c10a20295012c)]),(107553958955534,[(3,0x4810212090442)]),(9499037519376,[(5,0x1808694024242a0a0f024a)]),(20908390631697,[(12,0xc8066402f04135007a085d010e80492408888142092084d0249)]),(1724524563218,[(9,0x18105a804c90224091202885034112e04830140)]),(47545859539859,[(2,0x3200b0144)]),(57422397178388,[(4,0x9805c820620510505)]),(41458850615830,[(4,0xd0054900e120d0142)]),(91820230628762,[(2,0x320130502)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10589572336644,[(19,0x6801b200f8403c1036042688014208a046500b28047300b9045c48222213102384814208608430149)]),(32588396253321,[(18,0x320018407c103e041f01114802a044500aa600124059022c80921815090c8412414060493014c)]),(65772508514830,[(17,0x1a003c801e2017080f8103a200d08068053204089064441220590a0a8482420960885024a)]),(28602741756047,[(16,0xc046510228417410ba040c90064045120a8884c4406140b0a018412c111208450149)]),(53479502732432,[(15,0x680130805820cc0435202684194081940248112221510238504c141e04950127)]),(38500593453329,[(17,0x1a00ac8066402f04134407a103d042e6011280b92044821622050c0182234109a04930124)]),(2068130335506,[(11,0x6201e900f40859204482164091202885034112e084b012c)]),(32667052560918,[(13,0x1c007a0134c02a50152403902348096241310258500c241204830142)]),(65846445944218,[(14,0x380018400a404504228051280b9040c8106240b11028812c302e104f0509)]),(63652264381856,[(8,0xe0056201f100541029800c110e08450144)]),(54221363501345,[(3,0x7001624010123)]),(50292088702115,[(2,0x3020b2800)]),(2275033186596,[(2,0x31009050a)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree704 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2888420834690,[(25,0x1c009d0066802308198203c0465102a84134109a044d0122805320449010c480e2201104688144282e1211082882854111e02810128)]),(89754409536516,[(20,0xd0036401f08078206c084d400e90194400a104502328099402c9805c822e241110478810c240a10430421)]),(4070221351690,[(17,0x1c005d001e4027080f8082a4015041a600920839015c4092140309068415c109e04950122)]),(75679908869133,[(12,0xc400d201a840d410890214808a241110458814c10b20295012c)]),(88656102664718,[(10,0x320078805c081d1006810340419043481020885024a)]),(14068880727568,[(9,0x18809c0435202a8097208488854141e04950127)]),(38500518054161,[(11,0x6022aa00f40249806480ae22050a098221c109a04930124)]),(88551589204754,[(14,0x3100f8105a804d2026805330039042c81224051110385034140208970140)]),(59640487445395,[(2,0x3200b0144)]),(89817028829337,[(2,0x320050507)]),(79736439262635,[(2,0x308035006)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified704 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 704] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 704]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 704]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 704] tree704 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(28732856243204,[(18,0x3400d9007c201e081b02134400a0264c02e411720238823c4086140509098410c1116048b0121)]),(44344247100933,[(21,0x1a002c800e200b0105480aa204504228107404aa0144820e408b110b8810c301a141509068285c092a0257012a)]),(57052870806282,[(19,0x7001740079009c203e020a880f408898024a00a4107202b8821440921403082b82204109e04810122)]),(49225060430093,[(16,0xe005e200708078208a403504226005280192014442a209310298500c10b20491012c)]),(21792043403790,[(9,0x18805c203e040e82094087902044412104b0442)]),(765221031440,[(16,0xe0036801310138402c1036022a9015410ba040cc012405510488504c20a60a0f0147)]),(59537139270547,[(6,0x3200b82049040c811a20470144)]),(13459102222868,[(4,0xe0065100212030142)]),(23870963716630,[(12,0xe003e402f08074080a023d009a480720469012c441220930904)]),(39047968140698,[(9,0x18084a0245009e6003280b8822c302e0a13014a)]),(96921243425314,[(5,0x1820cc042c9026404b0c07)]),(6311623525539,[(9,0x18105a405501225001204090104302a08570425)]),(100475420543273,[(7,0x6080f021740219203c242610430421)]),(13763494383019,[(2,0x2084b0143)]),(57270323612081,[(7,0x700069007402c92024302e08890142)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup6cf085d56689N0.H2 := by
  intro m hm
  change m ∈ ([3136, 1216, 1284, 704, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified3136
  · exact verified1216
  · exact verified1284
  · exact verified704
  · exact verified1312

end E19StarGroup6cf085d56689N2

namespace E19StarGroup6cf085d56689N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49068630620162,[(24,0xd0046103304078082a8035102a82014089a024500a6408920218901c4402208d102886054282e1211082b84144142a088f0128)]),(89716959521294,[(15,0x64033080f500ca080d010a410d2040890544412208f102c8482420960885024a)]),(44683560668688,[(23,0x6801308058107c0455402a8815420ca08550206809730059402481124055110a8812c302a1413090a8414c141e04950127)]),(29704483653905,[(23,0x6403320178209c0455401e880d4207a085d021e8049300c9405c9022410b20248881430061205082482234109a04930124)]),(4645839045140,[(17,0x19008c100e041701195001a0425011e6017280b9040c810a405710288282c110208470142)]),(6274478526998,[(11,0x6802b20178403a103d011e804d280a9201c482614030142)]),(91824523128218,[(11,0x6040a841940279405c8206240b10458605c28321053014a)]),(90235963408676,[(5,0x1a007c081c900220910425)]),(57249926634407,[(5,0x1240789034408e14150423)]),(31588701347884,[(2,0x288150147)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64461030053250,[(23,0x700274019a008c2066080f0119440aa104d02268091402990224480e208d102886054282e1217090884144111e02810121)]),(1793479314436,[(18,0x3400d9007c201e081b02134208a046501168047300b9045c4822208f102184814208608430145)]),(105916872566277,[(17,0x1a002c800e040b01054806a2045082a80513005940348216408b10218603428320a170129)]),(98757857290766,[(16,0xc801e201708074207a040d0106410f204089064411e205309048412c110a04950129)]),(71140951383568,[(18,0x340098809c2016081b0115480aa10650206809730059202480aa204b0a0c8484c140a04950127)]),(29704433420561,[(13,0x1900bc104e022a810f402b98044a02e48110c0184124111a08490249)]),(82730231628691,[(8,0xc40561012901540469400c482e208d0144)]),(92590411102742,[(12,0xe003e402f0217480894054900e4115202a8904c412604830142)]),(12670425968026,[(5,0x18800a013c4816208b0509)]),(63017422969121,[(6,0x3800b480a9011c20aa0a09044c)]),(26533171913250,[(6,0x3801980859802c80a6404b0c07)]),(68056073438371,[(6,0x3100f8105a4054810208910425)]),(72643777364260,[(5,0x1c004c40251002084b0248)]),(30106693142825,[(4,0xa203480ae14050421)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(11684513856898,[(30,0x380139008c4046080f0211808cc0445102a84134109a044d012280533008940448222408920288901c4402208d102886054282e1211082882854111e02810128)]),(107356504098179,[(22,0x380018800c1056041301155005a402d100a820b4045a012c821a408320288820c40a21807090a8220c092a02830124)]),(10729158773124,[(10,0x3200f8109a801d02328099300b9045c240a10430248)]),(55134599031302,[(14,0x320038109c044d2012840b30019404481162083090b8285c108a048f014b)]),(102029911580176,[(6,0x3101350059802c28320a0f0127)]),(47296610978065,[(12,0xe003e402f04135007a085d021e5017202488814109a04930124)]),(26978840007442,[(9,0x18807a404d0116410b120388804281a08570425)]),(91526324650899,[(2,0x250031023)]),(92600335224212,[(2,0x2808f280b)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 2624] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 2624]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 2624]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 2624] tree2624 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55802468121986,[(25,0x1c009d0046203308198203c0465102a82134089a024500a6600920849022480862407110088234302a1211082882854111e02810128)]),(36977851403268,[(19,0x6801b200f8403c10360426a0074400a046501328059300b9405c822e240f10478810c240a10430421)]),(88324689667589,[(12,0xd0016400710058082a0844a01a408b110b8810c30120a17012a)]),(37184812222990,[(14,0x320078805c201d403288032086902044412205909058412c110a0857024a)]),(6200603364880,[(12,0xd0026022aa00b408ba025cc0165009202a86054141e04950127)]),(33003379247377,[(19,0x7002b2017880ac104e022aa00f410ba043d00925017240690124440a1803090284124111a04930124)]),(47442511889299,[(6,0x3200b81059400c408e18010144)]),(4645835145748,[(6,0x38019808ca800c40a208470142)]),(23866665079318,[(4,0xa023c900e24131042)]),(10263680260385,[(5,0x1810b9020c808e08990240)]),(35348321737250,[(2,0x248131028)]),(81439870386468,[(4,0xc081d040a48010425)]),(57249926634407,[(2,0x2480f0141)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree578 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49067909201282,[(23,0x700274019a008c2066080f0119440aa044d0122805320448901c4402208d102886054282e1211082882854111e02810128)]),(37115290356740,[(18,0x3400d9007c201e081b02135003a200508228119404ca0164c02e411710478810c240a10430129)]),(111925029506057,[(18,0x320018401c103e041e9005410aa044500aa6001208a9022c412e18150a098486409260299012a)]),(89755572283918,[(14,0x320078805a103d040681034041904348102241510478816420960885024a)]),(66845539491344,[(17,0x1a004c404e100b01155005a40550832600b208490224442a204b0a0c8285411220495012a)]),(12112238889233,[(16,0xd005640330413808aa803d101e840f410ba043d00925017110288164110e04930124)]),(44571126715154,[(11,0x6201f020b8084a804d2026840d40298901c440208970140)]),(109118510695315,[(10,0x308098105a103d0432500320818905c412e18090144)]),(17857166852116,[(10,0x38019880aa800d1002808f300894054820618010505)]),(85443610694166,[(2,0x3800f0241)]),(99025443238041,[(3,0x520160a0f024a)]),(62817727447586,[(2,0x320110505)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified578 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 578] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 578]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 578]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 578] tree578 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(54569980300292,[(20,0xc803e201b08078206c084d401ea0074208a04650132805928029045c4822204309028410c110208430149)]),(58976675319945,[(17,0x19000c203e081f020f8088a40150222805524059044480921815090c8412414060493014c)]),(35202033410321,[(25,0x1a00ac8066402f0413808aa803d101e840f410ba043d010e8049280b920348216241311028600c240a1049050682234109a04930124)]),(54844688468498,[(20,0xc403e102b020b808aa804d2026840d4100a022d00a648112084901444402140d044b8212c09060281012c)]),(29953673495443,[(4,0xc8025043250030a0a)]),(50259171787286,[(12,0xe003e802a9011408794044900e4115202a8500c241204830142)]),(21453634088346,[(11,0x6800710018084a40450422240b10258605c28320a13024c)]),(23302384947870,[(2,0x248171024)]),(109696955224479,[(11,0x7002f100f8109a20548086241711098812c300e02970129)]),(106910772301216,[(4,0xe0054482e08870422)]),(50653801089959,[(2,0x38005050a)]),(604294355241,[(2,0x2880d0a02)]),(57744061304235,[(2,0x3800d0821)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup6cf085d56689N0.H3 := by
  intro m hm
  change m ∈ ([3200, 1296, 2624, 1184, 578, 772] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3200
  · exact verified1296
  · exact verified2624
  · exact verified1184
  · exact verified578
  · exact verified772

end E19StarGroup6cf085d56689N3

namespace E19StarGroup6cf085d56689N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90849300725122,[(25,0x1a00cd0046103304078100c0465082682134089a023d00a6408920218901c4402208d102886054282e1211082882854111e02810128)]),(74568601537038,[(19,0x6800f100b8407c1056040e88034201a043d01064081120c88824411e20590a0a8482420960885024a)]),(28602741756559,[(18,0x30415808cc040d10228415410ba022501068057240190114482a220310448502c2806120b0422)]),(9579037645712,[(20,0xd0026202708058206c0455202a84194107a025cc016480920849022480aa221510488812c241e0a0f024a)]),(56088418568465,[(19,0x6802b0413808aa104d021e8087300c9405c9022410b20488905c440a180308248225c109204930124)]),(56341952562067,[(15,0x6202b10098400c082d10028219300b9400c82062417104b8811c282a02890122)]),(4663027303060,[(5,0x1880aa010cc02e08470142)]),(94239703715990,[(5,0x18104a0134a02a48070142)]),(39058705034650,[(8,0xa4045009e501720818902c440a0a13014a)]),(5710222496414,[(3,0x500a240530246)]),(94272553813155,[(4,0xc081ca00208910425)]),(82742975038378,[(4,0xc0855201a40570124)]),(84959453479214,[(5,0x1808ca405c110608430244)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1090 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1803385898371,[(22,0x38015a00ac4006041301154803a102d0416811540459804ca026410d204a90144410620510c0384854208e02830124)]),(89754409536516,[(20,0xd0036401f08078206c084d400e84114109a046501326017240b9045c80ae241110478810c240a10430509)]),(40188421452813,[(18,0x38017a002c400e100e900d4206a0844a0224805208490214808a2411110a8822c40a61403012a)]),(48180297247246,[(20,0xc801e201708078203c081d04068103404192004821a4081202089064441220590a0a84824209e0885024a)]),(3556672365713,[(14,0x34015900cc805e022a840f300c9405c902222050c0184814111a02850122)]),(77129862710163,[(13,0x18804c202e08170409500b9805ca006408d120785054281202890122)]),(103035796738582,[(9,0x1c007d0054a02a408d0a0184824141208850241)]),(49082903366808,[(11,0x6402f0417808ba400cc022408112038604c280604990128)]),(56651964557466,[(7,0x6200301095005a4044302e0a13044a)]),(5026250622107,[(2,0x2a0130240)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1090 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1090] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1090]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 1090]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 1090] tree1090 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10589572336644,[(19,0x6801b200f8403c10360426a0074208a084d02328059300b9045c4822208f102186014240a10430509)]),(53037231023621,[(22,0x3400b9001c4016100b01055008a10550422810740289802ca01a410720458885c4086141909068285c052e0257012a)]),(5004049363981,[(20,0xe005e800b10038403a4035081a8211408494044900a41092042901144822221510458814c28060859012c)]),(46194927800463,[(11,0x60232a017402b9200c808a24151101882242416104b0422)]),(19808893777041,[(17,0x1a00ac8066402f0205808aa803d021e8049280b92034821622190c0184124109204970122)]),(73910516286355,[(12,0xc80260817020b480c9805c482e18090a0a8411c140a02850122)]),(75031771480212,[(9,0x1c00c9805c810a40470c008480c141608470142)]),(31413436550171,[(9,0x19009c40660833021928019011c440e20490245)]),(1774673169824,[(5,0x1820ac042d201e40850422)]),(1451212527905,[(5,0x1c005a4054810610550244)]),(35588705163938,[(6,0x3080d820c9802c90260a0b0243)]),(23903809635491,[(2,0x3020b2040)]),(81439870386468,[(2,0x282050248)]),(74842112678823,[(6,0x25015240789034243204970141)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10589572336644,[(17,0x19007c201e081b02135003a200508228119404ca0164c02e411512088823c408612050421)]),(9159854040581,[(18,0x302178082a8045201a8811420aa084500a2600b20859022c4086180d0a0c84834142e0257012a)]),(99115064470022,[(16,0xc802e081b02138089a40250816804530019202c480620830c0884114108a048f014b)]),(98513052543502,[(17,0x1c001c8066101e820340429043481024053120a88824411e20590a0a8482420960885024a)]),(702944595472,[(15,0x6401708058086a405508328103404b90224808e22150a098411c141e04950127)]),(100322417673107,[(10,0x3080b8205a086482062417104b8811c281e02890122)]),(45836563718297,[(14,0x380159002c103540124803204a890244112140d082c8283c092a02970120)]),(29941739654304,[(14,0x380158202c0815400a880d40439800c902640430a0784814108a04810143)]),(27833052961057,[(14,0x3800b8404c085e022ea005480aa102d02168049110486024113202910126)]),(26552499247650,[(11,0x6083282094080a022cc01648132025888444096180f0446)]),(106904057348387,[(4,0xa014c810222030425)]),(36359625212196,[(2,0x28801082c)]),(70994761505703,[(2,0x284172407)]),(71262803867822,[(2,0x28201042b)]),(92454695700913,[(2,0x288151105)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree580 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82053258034562,[(25,0x1c009d0066802308198203c0465102a84134109a044d0122805320218901c4402208d102886054282e1211082882854090e02810128)]),(63366071749636,[(19,0x6801b200f8403c10360426a00f5003a104502328099402c9805c822e2411102186014240a10430421)]),(53037239412229,[(18,0x340059001c4016020aa0114806a2045082a82114048a0144c016410b110b8810c28320a17012a)]),(62884162321672,[(19,0x7001b20058207c0445400a900d440aa103d041a804d280090454481e2215102285054141608430249)]),(53471730575886,[(8,0xc402e040e8803408189054411e1415024a)]),(58034414083600,[(10,0x310138402a802d202a600b208490154412204950147)]),(3556664035601,[(4,0xc805ca02e40490124)]),(35775033627410,[(6,0x3100f8105a404c80a2084b0140)]),(29953673560979,[(6,0x320098404c082ca00620970142)]),(31051306369172,[(4,0xe0065011e6017280a)]),(67851424649750,[(2,0x28101280a)]),(62267299791394,[(2,0x22095042b)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified580 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 580] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 580]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 580]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 580] tree580 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(75714687705472,[(18,0x31015808aa803d10268105402b9804490164111204190104440e20830c068485c111604890120)]),(49067858476418,[(23,0x6803340118100c0465401a9013440aa044d0122805320449010c480e2201104686054282e0a1505088223c091e02810128)]),(36977851403268,[(15,0x6801b200f8802a801d200a8801408ca0264c02e411712088823c408612050821)]),(37185214876942,[(13,0x19003c402e100e8083208690204441220590a0a8412c110a02890124)]),(29705505065745,[(12,0xc805d401e8217300c9405c902222190c0184124092602850122)]),(4663009495572,[(6,0x2820b300b88144140208810242)]),(94215079534745,[(8,0x98054a0064803120488224281a10590507)]),(35827608461467,[(4,0xa0854409218030a03)]),(89409995414433,[(3,0x4a0062045044c)]),(83638205701031,[(2,0x2480f1023)]),(54155672716202,[(2,0x280832806)])] [(0,[(21,0x0)]),(0,[(21,0x1fc)]),(0,[(24,0x1fc0000000000000000000000000000000000000000000000000000000001fc)]),(508,[]),(0,[(20,0x1fc000000000000000000000000000000000000000000000)]),(0,[(19,0x1fc1fc1fc1fc1fc0001fc0001fc0000001fc0001fc000000000000000)]),(0,[(17,0x1fc1fc1fc000000000000000000000000000000000000)]),(0,[(17,0x1fc1fc0000000000001fc000000000000000000000000)]),(0,[(19,0x1fc1fc1fc0001fc0000000001fc000000000000000000000000)]),(0,[(17,0x1fc1fc0000001fc0001fc000000000000000000000000)]),(0,[(14,0x1fc1fc1fc0001fc1fc1fc000000000000000)]),(0,[(14,0x1fc1fc1fc0001fc1fc1fc1fc0000000001fc)]),(0,[(14,0x1fc0001fc1fc0001fc1fc0001fc0000000000001fc)]),(0,[(16,0x1fc0001fc1fc1fc0001fc1fc1fc0001fc0001fc0000001fc)]),(508,[]),(0,[(11,0x1fc1fc1fc0000001fc1fc1fc1fc)]),(508,[]),(508,[]),(0,[(10,0x1fc1fc1fc1fc0001fc1fc1fc0001fc)]),(0,[(10,0x1fc1fc1fc1fc0001fc1fc1fc0001fc)]),(508,[]),(0,[(6,0x1fc1fc0001fc1fc1fc)]),(508,[]),(508,[]),(508,[]),(0,[(5,0x1fc1fc1fc1fc1fc)]),(508,[]),(508,[]),(508,[]),(508,[]),(508,[]),(508,[]),(508,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 3104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 560, 3104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 560, 3104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 560, 3104] tree3104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup6cf085d56689N0.H4 := by
  intro m hm
  change m ∈ ([3328, 1090, 1092, 2688, 580, 3104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified1090
  · exact verified1092
  · exact verified2688
  · exact verified580
  · exact verified3104

end E19StarGroup6cf085d56689N4

private theorem E19StarGroup6cf085d56689N0.checked : E19InsideTwelveTwoGroup97fcad8f15baN1.H1 := E19StarGroup6cf085d56689N0.main E19StarGroup6cf085d56689N1.checked E19StarGroup6cf085d56689N2.checked E19StarGroup6cf085d56689N3.checked E19StarGroup6cf085d56689N4.checked

private theorem checked : E19InsideTwelveTwoGroup97fcad8f15baN1.H1 := E19StarGroup6cf085d56689N0.checked

end E19InsideTwelveTwoGroup97fcad8f15baN2

namespace E19InsideTwelveTwoGroup97fcad8f15baN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 799,
skip 799,
skip 799,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(99110147949059,[(27,0x7000340158800c2056082f0415808aa1055041281154045a012cc026481520869025480a2208310288485420a2089504288185c092e04950141)]),(82616305488900,[(18,0x3200d8403c084d400e8411408ca026500b26017210390454810e240f090384114108606130143)]),(18505701631493,[(12,0xd0016400701054208a084500a2600b208590204442e0881012a)]),(59183211289354,[(15,0x7001740078407c104e020a8111210690204441a2085102482204109e04950122)]),(105605072531725,[(9,0x1c00bc400d081a81092402908144822208b012c)]),(107328070519310,[(14,0x320198805c203e040e8083240b90204482a22091047881642412104b0442)]),(94161416019472,[(17,0x1a004c404e100b040d8086a802d08328103404b9802c84124089202a8411c141e04950127)]),(23657169701137,[(13,0x1900bc0455401e821740249203482164049120c88814141a088d0249)]),(5023059432210,[(6,0x340158105a804c80a224070140)]),(55223372661268,[(4,0xc04654006120b0901)]),(38160207188502,[(4,0xd0056042e120d0241)]),(29344429842585,[(3,0x7001620890507)]),(91271545316762,[(2,0x2204b0509)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 799,
skip 799,
skip 799,
skip 799,
skip 383,
skip 383,
skip 799,
skip 1665,
skip 799,
skip 483,
finish [(30323027535105,[(12,0xc8026041e900d4406a0134902a40530c0a8485c20960a150243)]),(90313652273667,[(16,0xe000640331001820ba20550412808b40259804c80a22419104188144300a0617024a)]),(12247561311236,[(14,0x3200d8400c084d400e88014208a026500b2601721039021c481e08430309)]),(62486435014149,[(13,0x1c008c800e200a900d4408a1054c016421720408285c0c2e0257012a)]),(63378789083654,[(16,0xc802e081b02134804a10250412804530019202c842e2403104186044112a08450247)]),(19944171899529,[(11,0x7001f080382079200c812e20970c018286410860493012a)]),(22875718898570,[(9,0x1c0059015c482a220d1024822040c1a04950122)]),(56976382468107,[(4,0xc203d040e48010305)]),(80939791550990,[(6,0x3100b40419205c44120885042b)]),(2002172141072,[(6,0x30805420ba025c80aa0a0f0127)]),(62689782253841,[(9,0x150079203480ae24190c0182834111a04930124)])] [(0,[(19,0x0)]),(800,[]),(0,[(22,0x0)]),(0,[(20,0x320000000)]),(0,[(18,0x320)]),(0,[(19,0x320320)]),(0,[(17,0x320320320)]),(800,[]),(800,[]),(0,[(18,0x320320320)]),(800,[]),(800,[]),(800,[]),(800,[]),(0,[(13,0x0)]),(800,[]),(0,[(12,0x320320000000320320000000000320000)]),(0,[(12,0x0)]),(800,[]),(0,[(5,0x0)]),(800,[]),(0,[(5,0x0)]),(0,[(4,0x320320000000)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(800,[]),(800,[]),(0,[])],
finish [(28741403771395,[(21,0x1c000c806620030417820ac0455102a82094045a012cc026410d204a90144410620510c02848540c2e0497024a)]),(36986438720516,[(17,0x1c00cc8036201b08078206a801d08228219408ca026500b26017208a9010c481e08430309)]),(27301819819525,[(11,0x6400710058082a20450822810730059042c8102180d012a)]),(54582696055302,[(15,0x6401704134804a10250412804530019202c480620830c0884114112a08450247)]),(53538171224456,[(17,0x1c008c8016202b040f8088a8015201a804d208b9024c80ae240f110a8282c1086060f0247)]),(32588882435600,[(9,0x18402a802d202a8419404b9802c141e04950127)]),(111618049689873,[(18,0x3800f900bc400e082701155007a043d010e480d208589064440a18030506822340c0a04930124)]),(89320317096853,[(2,0x240530446)]),(55732705239193,[(2,0x220890120)]),(99119996305826,[(2,0x220510446)])] [(0,[(21,0x0)]),(800,[]),(0,[(22,0x0)]),(0,[(22,0x320000000)]),(0,[(18,0x320)]),(0,[(19,0x320320)]),(0,[(19,0x320320320)]),(800,[]),(800,[]),(0,[(18,0x320320320)]),(800,[]),(800,[]),(800,[]),(800,[]),(0,[(13,0x0)]),(800,[]),(0,[(12,0x320320000000320320000000000320000)]),(0,[(12,0x0)]),(800,[]),(0,[(5,0x0)]),(800,[]),(0,[(4,0x320320000000)]),(0,[(5,0x320320000000000)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(800,[]),(800,[]),(0,[])],
finish [(11684513463682,[(24,0xe004e080f01198088a804d202688154209a044d0122805321009044481124051120388804411a1815050a8223c10a206110140)]),(107906240971267,[(22,0x380018800c105e082b01154405a08250116804b30099043481064051104188144300a121504418185c092e04950141)]),(12378557813764,[(24,0xc8036200f02138103a801d10028411408ca026500b26017210390454810e240f10478601c2426120708228281c110e06130143)]),(98563160844806,[(11,0x64007040d8109a402504126003090b84114108a06170247)]),(36946441538958,[(20,0xc8066201702078087a200d0806808320869020480a6241511048823c40b2181709058412c110a04950124)]),(98731278149136,[(8,0xc404d202a810330049083c141e04950127)]),(50045390047505,[(8,0xe003e0826a00f410b89064209204930124)]),(91500689376660,[(6,0x2900f40479040c40a20a0b0423)]),(100070859723418,[(2,0x310015005)]),(43988261016349,[(2,0x281191022)]),(73377542635811,[(2,0x3100f0425)]),(66163186344620,[(2,0x2420d1022)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 799,
finish [(29276649176450,[(20,0xd00668023200d8100a8035202688154209a024500a6408920218901c4402208d0c0a82854111e08510308)]),(72721466229251,[(16,0xd004e20030417820aa20550412808340259804c80a220510c02848540c2e0497024a)]),(3999068230660,[(10,0x310058403c103508228099402c9805c840e08430309)]),(9709851715077,[(10,0x340058802a40351022841530059022c142e0257012a)]),(62355747471624,[(12,0xc8046100704115002a4035102a4217202b88854141608430247)]),(2351851637385,[(13,0x1900ac200e081f02194802a08649006420b104b8600c10860493012a)]),(19367140395534,[(8,0xc402e082a840340419205c40b208850307)]),(19594358184848,[(2,0x21053024a)]),(29705505065745,[(6,0x32017500792044483208970122)]),(14059679011602,[(7,0x50402808b40299205c84220897012c)]),(91501494553236,[(2,0x260110441)])] [(0,[(19,0x0)]),(800,[]),(0,[(22,0x0)]),(0,[(20,0x320000000)]),(0,[(18,0x320)]),(0,[(19,0x320320)]),(0,[(17,0x320320320)]),(800,[]),(800,[]),(0,[(18,0x320320320)]),(800,[]),(800,[]),(800,[]),(800,[]),(0,[(11,0x0)]),(800,[]),(0,[(12,0x0)]),(0,[(10,0x320320000000320320000000320000)]),(0,[(10,0x0)]),(800,[]),(0,[(6,0x0)]),(800,[]),(0,[(5,0x320320000000)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(800,[]),(800,[]),(0,[])],
finish [(46870051567618,[(19,0x6801310178203c0465401a9013440aa024484024089120388804411a1815050a8223c10a206010121)]),(19394252676100,[(14,0x3400d9006c4036100f040d4400a10450232808b402c9805c822a08430309)]),(27301769487877,[(10,0x320038082a104500a2600b20838810c301a06190129)]),(62334272635272,[(16,0xc8016202b04118088a8015201a880340249085c822e4057110a88114140608430247)]),(98531977595406,[(12,0xc80662017080f820aa100d0106481721009043440b208850307)]),(82480989461265,[(18,0x34015808aa803d202e84174087a021d00ae4811202b8600c2406104905068225c0c0a04930122)]),(64339899461656,[(12,0xc204e102284114084a0124c022420120268284c112604990128)])] [(0,[(21,0x0)]),(800,[]),(0,[(22,0x0)]),(0,[(22,0x320000000)]),(0,[(18,0x320)]),(0,[(19,0x320320)]),(0,[(19,0x320320320)]),(800,[]),(800,[]),(0,[(18,0x320320320)]),(800,[]),(800,[]),(800,[]),(800,[]),(0,[(11,0x0)]),(800,[]),(0,[(10,0x320320000000320320000000320000)]),(0,[(12,0x320320000000000320320000000000320000)]),(0,[(10,0x0)]),(800,[]),(0,[(6,0x0)]),(800,[]),(0,[(5,0x320320000000)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(800,[]),(800,[]),(0,[])],
finish [(72416152822144,[(17,0x1880ac0455401e88134082a015cc022480b21089044481062207104186034242e088b0244)]),(48105786064258,[(23,0x680334011840cc08060232a00d440aa044d0122805330049042481124043120388804411a1815082882854111e06110140)]),(72721868882435,[(19,0x6802b1001808aa20550412810d4045a012cc026410d204a90144410620510c02848540c2e04830141)]),(21043654333444,[(20,0xd005e401b08078109a801d10028119404ca0164c02e4207208a9021c481e1213090384114108606130143)]),(44893955532293,[(20,0xd0016400710058404c0415201a88114108a041d012a600b20839022c442e20430c0681864092a0257012a)]),(36946441538830,[(15,0x64033100b8103c043501064817120a88824411e205908258221410ae060f0124)]),(58841489454225,[(9,0x15007a085c901a2419082482234109202850122)]),(2351822898195,[(6,0x2901912078825c208e048d0144)]),(90917077328025,[(4,0xc8016041e0a0f024b)]),(6271115240094,[(2,0x320092028)]),(5866061472159,[(5,0x188078812c142608510244)]),(92157935639457,[(3,0x61032420d1022)]),(90974018864291,[(4,0xc082d202640410425)]),(1175521632548,[(5,0x1480c9203c842a0a150440)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(46868835220866,[(22,0x34019a008c101e040301195006a404d082681134048a014c81124043120388804411a1815050a8223c108606110140)]),(90314054926851,[(17,0x18800c105d0412808b40259804c821a409520288820c40a21805090a8185c092e04950141)]),(82616305488900,[(25,0x1a003c8036200b02075003a401508228119404ca0164c02e4807210390454810e240f0c038484c240e104505038221c108606130143)]),(111650512098058,[(20,0xd001e402710038082a1055041a811130049081c820e4081120a88834410a20490c0282204109e04950122)]),(45755419462158,[(9,0x1820ac081e021e481711048823c40b212090825)]),(67773271301648,[(10,0x301155005a4055012e420910258411c142a04950127)]),(20908338301713,[(12,0xc80660826a00f410b9204480ae1803082482834092602850122)]),(29344426172569,[(4,0xc083c411204950120)]),(108866952746394,[(2,0x29011024a)]),(93554207328689,[(2,0x304032105)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 799,
skip 799]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 328, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 328, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 328, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 328, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup97fcad8f15baN1.H2 := by
  intro m hm
  change m ∈ ([672] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified672

end E19InsideTwelveTwoGroup97fcad8f15baN3

namespace E19InsideTwelveTwoGroup97fcad8f15baN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 495,
finish [(64710981493120,[(46,0xc0454c01e88133007c0454842288132108a1024842288132088a1024822301152041a204c810684092041a044c810680572041c0454301a84090c06a044c301a80930c06a015c301a600f0c0690844301a41110c069020c301b01150a049803c281242110a0490444281240830a04c04540c0e88130303a044c0c0e80930303a015c0c0e600f0303904440c0e408303038820c0c0e180d0303c0454091288130244a044c0912805702449803c0912421102449044409122207024486034091212170244)]),(44120827745666,[(48,0xa02448086a00d0c0aa0804302a40430c0a8901c302b08110a0b92044282e40430a0bc0414112aa00d044aa104c112a8201044aa044c112a8053044a90444112a4043044a8901c112a2201044a8505c112b01050428a803410a284130428a080410a2811304289022410a2240704288880410a2208d04288505c10a308190308a80340c2240430308822540c2308110120c04140482a00d0120a2054048284130120a044c0482809101209204404824111012090224048224070120882340482181501208505c048208950120),(16,0xc04149022a00d2408a104c902308192088a8034822282012088c20448112a00d2044a0804811308112021c04148086a00d2021a2054808684132021a0804808681132021)]),(102408733164035,[(14,0xc8064a027010d2809a2014a02720192104c8064821b20192029c80640c2e5013030b881440c2f20190241a08240906501302419014c090620510241)]),(39396398638597,[(22,0xc085cc0170217280ac085c820f20032045c085c811720030c06c085c301b02170a0cc800c142f0105050ba8044142e8415050ba041c142e8051050b9802c142e5015050b9041c142e408b050b85064142f2003012a9802c04aa5015012b)]),(106228961643022,[(3,0x302072029c081c110a20590442)]),(29704431318161,[(11,0x28413280bc805c902302052408c805c111a50170446c805c1093020504249405c1092410b0424920440c0a08490302)]),(4645839061524,[(5,0x2808f05059015c141660170440a023c108e60170423)]),(103613968264085,[(5,0x308052807c20148426240d050c9084c111a42130422)]),(64537476268185,[(5,0x2a009024a9200c092a1041024a8283c092a0497012a)]),(90175255700122,[(3,0x308073001c201c09330205024c)]),(9007814714014,[(1,0x2a0092101)]),(83370818838943,[(1,0x208510244)])] [(0,[(19,0x0)]),(808,[]),(0,[(22,0x0)]),(0,[(20,0x328000000)]),(0,[(18,0x328)]),(0,[(19,0x328328)]),(0,[(17,0x328328000328)]),(808,[]),(808,[]),(0,[(19,0x328000000000328328328328328328000000000000000000328328328)]),(0,[(18,0x328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x328328)]),(0,[(9,0x328328328)]),(0,[(9,0x328328328328)]),(0,[(11,0x328000000328328328328)]),(0,[(9,0x328328328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[]),(0,[]),(0,[]),(808,[])],
finish [(64461021265282,[(48,0xc046410a290130428a104c10a2811304289022410a2240704288880410a2208d04288505c10a308150308c04640c2290130308a20540c2281130308a014c0c22408903089010c0c22208d0308860540c22088f0308c2044091f02010247c0444091e90130247a2054091e81130247a014c091e4811024790444091e4043024788804091e1815024782854091e08510247c2044050301110140a404c050288150140a104c050281130140a014c050248110140904440502404301408901c0502181501408505c050208510140),(48,0xc0444302a84130c0aa044c302a80910c0aa014c302a41110c0a90224302a40430c0a8901c302a22010c0a88234302b08110a0bc0804282f01110a0ba2054282e81130a0ba0244282e80530a0b92044282e41110a0b90224282e40430a0b88804282e208d0a0bc0444142a9013050aa104c142a8113050aa0244142a8053050a90444142a4089050a9010c142a2407050a88234142a1417050ac0804111f01110447a404c111e84130447a044c111e8053044790444111e404304478901c111e220104478505c111f02010428),(48,0xa2054811284132044a044c811280532044c2044808702012021c0444808690132021a2054808684132021a044c808680912021c2044480f02011203c0444480e90131203a2054480e81131203a0244480e8053120392044480e4111120390224480e40431203c2044440301111100a404c440288151100a104c440281131100a02444402805311009204444024111110090224440240431100c2044411b02011046c0444411a90131046a2054411a84131046a044c411a8053104692044411a411110469010c411b02010c0a),(32,0xc2045202702014809c044520270201440ac0445102b08114209c0805082701114209c2045022702014089c2055012302014048c0465012308114029c080500a701114029c0804902301192408a404c902284132408a044c902280532408c2054822302012088a404c822288152088a104c822280532088c2044811302012044c0444811290132044)]),(23243895964163,[(48,0xa2054a02682092809a022ca026804b2809c4004841288152104a022c8412804b2104c4004821a82092086a022c821b10012029a082480a710011041a082441065013104190824410710011028a205440a282091028a022c40a2501310289082440a2410d1028a022c242a804b090a9804c242a410d090a9014c242a2083090a88144242b1001030ba022c0c2e6013030b9404c0c2e410d030b881440c2f10010241a08240906601302419404c09064209024188144090612150241c40040506601301419404c050620510141),(9,0x31001440ac4005041310014045c4005009710013009a2054c02682093009a022cc026804b3009)]),(14508634643212,[(48,0xc2005041b100b408ac2004a01a840d2808a0454a01b100b2408a0834902280952408c2004841a900b2106a0454841b100b2048a08348123100b1202a0834480a500d120290834480b100b110b94034442e820d0a0590834281708010906a0454241a4811090690244241a24050906c402c1082820d0420a02541082500d04209083410824111042084834108248110306821040c1b100b012bc200404ae900b012ba103404ae8115012ba025404ae500d012b9204404ae4111012b9024404ae2405012b8821404ae140b012b),(1,0x3100b4206)]),(75668113164814,[(28,0xc203c40b30207102cc043440b28403102ca043c40b24081102c88164282b010d0904a200c241284030904c203c209702070825c0434209688030825a100c2096810f0825a020c2096410f082590204209624190825888242096208f0825c402c110a2059044284824110a104b04428412c0c1e104b024a)]),(31351520830095,[(10,0xc040d042f01033006a1054c01b01032107a1054841e600d0a01a085c1112600d04449083c1112600d0422)]),(73684896429201,[(13,0x30205280bc0454a02e4811102ba085c300620570c01a085c2092481108249405c111a10490142c0454048a880d01228600c048a088d0122)]),(63935739954195,[(8,0xc2004c02f0205300ba4024c02e900910239805c208e420508239805c048a048f0122)]),(3540564460180,[(4,0xc40541416601105059405c141620430505)]),(33245232475029,[(1,0x2104d050c)]),(101787146658199,[(1,0x2810f3000)]),(70582616498846,[(2,0x9805c301642030c05)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 328, 2592] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 328, 2592] tree2592 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 399,
skip 399,
skip 399,
skip 799,
skip 799]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 328, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 328, 2568] tree2568 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup97fcad8f15baN1.H3 := by
  intro m hm
  change m ∈ ([2592, 2568] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2592
  · exact verified2568

end E19InsideTwelveTwoGroup97fcad8f15baN4

namespace E19InsideTwelveTwoGroup97fcad8f15baN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 503,
finish [(23285707354753,[(48,0xa403410aa5003042a9101c10aa4103042a8821410ab2009030ca80240c32900d030ca01340c325003030c9040c0c324053030c882140c322053030c822540c320855030cc8024090ea0090243a4034090e804d02439400c090e481902439040c090e405302438814c090e0a17024382154090f2009014cc101c0532a009014ca40340532804d014c9400c05324407014c9040c05324053014c8814c05320855014cc802404b30407012ca802404b2900d012c9400c04b24407012c9040c04b22085012c8225404b20487012c),(48,0xa0134880f20092081c101c8206a0092081a40348206804d2081c802480a704072029a802480a6900d2029c101c410a900d1042a0134410a5003104292064410a440710429040c410a40531042c101c40a6900d10299400c40a6481910299101c40a641031029c8024142f0407050ba8024142e900d050ba0134142e5003050b9101c142e4103050b9014c142e2085050b8814c142f2009044ac101c112aa009044aa4034112a804d044a9400c112a4407044a9040c112a4053044a8814c112b2009042ac101c10aaa009042a),(17,0x304075004c8025201b04074806c8025009b04074026c8024a00704072801a8024a006804d2801c802490330407240ca80249032900d240ca0134903320092203a8024880e900d2203)]),(89764349444611,[(47,0x320194104c4005041304174104c8065011710014045c105d011710014025c4004c02704173009a0824c026808b3009a012cc02682092809a022ca02710012209a08248826808b2209c4004821a82092086a022c821b10012029a082480a6808b2029c4004410682091041c400440a282091028a022c40a32019090ac105c242a808b090aa012c242a6013090a9104c242a410d090a9014c242a2083090a88144242b1001030ba022c0c2e6013030bc4004092e8209024b9804c092e1215024bc4004050660130141)]),(81407140600836,[(48,0xa0464411f200f0c03c1034300e84110c03a0864300e81190c03a0264300e80590c039805c300e41170c039010c300e24110c038823c300ea0070902a1044240a8119090289044240b200f0821c10342086a0070821a1044208682190821a04642086809908219805c2086440708219045c2086241108218823c208710050443a1044110e82190443a0464110e6017044389044110e120504438410c110f10050423a1044108e82190423a0464108e809904239805c108e2411042384814108e811903098601c0c2610430309),(22,0xc4015400f200f4208c40150823200f408cc40150233040d408ca4014c02e8411300ba0464c02e81192203a1044822e84112021a0464808710051208a4014482282191208a0464482280991208a01644822411712089010c482284111047)]),(21049705337350,[(24,0xc044d201301134204c044d041310112405c044c901684092405a0824901681192405c044c410701130c08c044c242e480b090bc044c208a480b0822c044c091e8119024786044091e10450247c044c051684090145a04640516480b014b86044051610450145)]),(109451555701514,[(38,0xc0414c01281112802c0414880f20132040c400c810304152040c04148102820d2040a044481030105120a94014482a4081120ac400c441b04151106c0414441a8111110694014441a440711069041c441a40811106c04144092811110249020440924081082b8883420af010504408883411030105042790204109e220d0427c04140c1a4081030688834092b10030122a0444048a6009012290204048a24150122)]),(49829598243342,[(20,0xc043d010684152040c043c80a684151104a020c441240531104a105440b320070a0ac043c282a82030a0aa040c282a80830a0a90434282a40810a0a9014c282a22090a0a8823c282a20590a0a90204241214150442)]),(24206873185041,[(17,0x3010b5007c042ca02e8413280ba021c9022a00f0c01c400c141b010b0506a104c141a810f0506a021c141a10490506920440c0b010b0122a104c048a8087012292044048a18030122)]),(49169894350228,[(2,0xa800c810a48171108)]),(98124060175253,[(8,0xc041d0082900f2049a0104812648131206a403c44328041110c9024c1432240d050c)]),(29893649309849,[(8,0x9025c302aa0090a069200c281a140d05078503410822409014b85034052e140d0120)]),(108866958512794,[(3,0x222050c0b8813c302e60030502)]),(45887835016352,[(2,0xa0134281e60030a07)]),(88134885198886,[(1,0x2440b0c08)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 799,
skip 799]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 328, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 328, 2576] tree2576 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 807,
finish [(24343407591939,[(48,0xc105c810701152041a202c810682092041a012c810710012029c105c80a701152029a202c80a682092029a022c80a710010441c105c110701150441a08241106804b04419804c1106501304419104c110642090441904341106405304418814411071001030bc04540c2e880b030ba022c0c2e804b030b9804c0c2e5013030b904340c2e4083030b9014c0c2e2083030b881440c2e0883030bc4004092f0115024ba202c092e8209024ba012c092e6013024b9404c092e4209024b90434092e4053024b88144092e1215024b),(19,0x310013009c105cc02701153009a202cc02704172809c0454a026880b2809c4004882701152209a202c882710012104c105c841301152104a202c841310012086c105c821a880b2086a0824821b10012041)]),(27221830573060,[(36,0xc084cc02f02132203a4014880f0213208ba4014822e8411208bc1034300f02130c03c0454300e84110c03a0464300e80990c03a0164300e60170c0391044300e41170c03c084c110e90050443a1044110e81190443c4014108f040d0423c084c108f01150423a4014108e84110423a0464108e809904239805c108e441104239045c108e208f0423a40140c26811903098601c0c2608470309)]),(49910478054917,[(33,0x2900d2045a1054811681072045a0844301a408b0c06c0414283241070a0c9022c28331005050bc0414142e900d050ba1054142e8107050ba0144142e440b050b9041c142e408b050b85064142e821104299022c10a6221704298506410a71005012ac041404aa900d012aa204404aa8419012aa041c04aa440b012a9041c04aa408b012a8603404aa1419012a)]),(2907763485190,[(10,0xa4024842e8409210b9085c302242170422c084c091e90090247a0464091e1811024784114091e08450247)]),(74377475430926,[(3,0x284152029a040c80a624150442)]),(26945018608271,[(7,0x28415280798034280642130a018880c1112140304449403c108a24150422)]),(13959361092496,[(7,0x240550a0cc1064141e8097050798024141e405505078885409320a0f024a)]),(55538654267665,[(9,0x240490c018905c3006501705068905c141b041301249405c0492241701248221c049204930124)]),(40949074985875,[(4,0xc0814a00702050a0a9805c048a208d0122)]),(26585894079381,[(1,0x2900f2029)]),(82876363251865,[(1,0x280950120)]),(6397415695006,[(1,0x302032029)]),(40363163984287,[(1,0x302172042)])] [(0,[(19,0x0)]),(808,[]),(0,[(20,0x0)]),(0,[(18,0x328000000)]),(0,[(20,0x328)]),(0,[(21,0x328328)]),(0,[(19,0x328328000328)]),(808,[]),(808,[]),(0,[(15,0x328328328328328000000000000000328328328)]),(0,[(18,0x328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x328328)]),(0,[(9,0x328328328)]),(0,[(9,0x328328328328)]),(0,[(9,0x328328328328)]),(0,[(11,0x328000328328328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[]),(0,[]),(0,[]),(808,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 328, 2624] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 328, 2624] tree2624 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup97fcad8f15baN1.H4 := by
  intro m hm
  change m ∈ ([2576, 2624] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2576
  · exact verified2624

end E19InsideTwelveTwoGroup97fcad8f15baN5

private theorem E19InsideTwelveTwoGroup97fcad8f15baN1.checked : E19InsideTwelveTwoGroup97fcad8f15baN0.H1 := E19InsideTwelveTwoGroup97fcad8f15baN1.main E19InsideTwelveTwoGroup97fcad8f15baN2.checked E19InsideTwelveTwoGroup97fcad8f15baN3.checked E19InsideTwelveTwoGroup97fcad8f15baN4.checked E19InsideTwelveTwoGroup97fcad8f15baN5.checked

namespace E19InsideTwelveTwoGroup97fcad8f15baN6

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupf5cc3aebc7c0N0

private def H1 : Prop := ∀ m ∈ [548], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

private def H2 : Prop := ∀ m ∈ [704], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([548, 704] : List Nat).all (fun m => (([548] : List Nat).contains m || ([704] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19InsideTwelveTwoGroup97fcad8f15baN0.H2 := by
  intro h1 h2
  intro m hm
  change m ∈ ([548, 704] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19StarGroupf5cc3aebc7c0N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupf5cc3aebc7c0N1

private def H1 : Prop := ∀ m ∈ [3088, 656, 784, 1184, 1284], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 548] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104, 2576, 1216, 1312, 3080, 1072], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 548] ++ [m])

private def H3 : Prop := ∀ m ∈ [1168, 3200, 1282, 2816, 2568, 642], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 548] ++ [m])

private def H4 : Prop := ∀ m ∈ [1296, 3328, 2688, 704, 770, 1154], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 548] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([642, 656, 704, 770, 784, 1072, 1104, 1154, 1168, 1184, 1216, 1282, 1284, 1296, 1312, 2568, 2576, 2688, 2816, 3080, 3088, 3200, 3328] : List Nat).all (fun m => (([3088, 656, 784, 1184, 1284] : List Nat).contains m || (([1104, 2576, 1216, 1312, 3080, 1072] : List Nat).contains m || (([1168, 3200, 1282, 2816, 2568, 642] : List Nat).contains m || ([1296, 3328, 2688, 704, 770, 1154] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupf5cc3aebc7c0N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([548] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 328, 548] [642, 656, 704, 770, 784, 1072, 1104, 1154, 1168, 1184, 1216, 1282, 1284, 1296, 1312, 2568, 2576, 2688, 2816, 3080, 3088, 3200, 3328] [112, 112, 0, 0, 0, 0, 0, 8, 8, 0, 112, 112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 1568, 480, 1666, 1568, 484, 0, 0, 1744, 0, 0, 0, 0, 1744, 1744, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupf5cc3aebc7c0N1

namespace E19StarGroupf5cc3aebc7c0N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44120735628674,[(21,0x1a004c101e0232a00d4809a2055082681134048a014c84122407110088234302a1417050a8223c10a206110120)]),(19284674911236,[(19,0x6801b200f8403c1035401ea0074208a04650116805930079045c4822208f09098410c110206130145)]),(99303338123531,[(20,0xd000e4033080f8088a4025020a8087300192004840a4105120288164300212150440821040c160295012a)]),(97657548802574,[(19,0x6400f100b8407c105510068415404290804821a241911048823c40b2141509048413c110a08570307)]),(56092712290577,[(17,0x1900cc400e082701155007a203d081e810f4043a015ca02e4811110284124109206050124)]),(5214661882771,[(17,0x19004c405620130809480aa103cc02e500320238905c412e20470c0485054242a060f0144)]),(84130420043800,[(4,0xa2025009a60112800)]),(85288161190180,[(10,0x304034400a0244a012480f202488244281208810148)]),(23958698198053,[(7,0x640070117280090444809210410505)]),(70475074183465,[(5,0x15004a042c80ae20490507)]),(56904913158570,[(2,0x24057110a)]),(106122538421675,[(3,0x6202a600f0503)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree656 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89199494158851,[(15,0x6200f04158100c0455100a82094045a012cc026410d20288820c40a218050141)]),(29730169590788,[(17,0x19007c201e0426a00f5003a104502328099402c9803c822a2411104785014208608810308)]),(57420955714824,[(20,0xe0036400b10118207c08460222a005440aa0435011a804d240190454442a20450c0185004141608430307)]),(27063319136782,[(16,0xc80662017080f8203a200c902e410d120a88824411e20590c0b8413c110a08570142)]),(54029224992272,[(20,0xd0026202708058086a802d202a8419404b9802c808e2415110a88254283210470507822540c2a02950127)]),(47296619268369,[(15,0x6802b2019900bc104d101e840f410ba043cc0324811208b9015c209208490124)]),(66787313025939,[(8,0xc2025081e8219120b8811c301214150122)]),(5757441773973,[(11,0x60812900f408392014820e240d110c8825c111a0845014c)]),(57405820912150,[(10,0x3800fa00ac805e042e901140269012c482620930142)]),(84869226504345,[(7,0x70017400548058605420b2060d0120)]),(4071664177822,[(2,0x340171024)]),(49846451708319,[(2,0x290151025)]),(29482320288033,[(3,0x7001660050448)]),(63501949371306,[(2,0x28203044c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified656 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 656] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 656]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 656]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 656] tree656 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29917271089665,[(16,0xc8066102b04078107a4035010a804d2801920548206240910428814c142a0885042a)]),(58413168581123,[(16,0xc401e082f0201808aa20150412808b40259401c80a22417104188144240e08850141)]),(38526262612996,[(21,0x19007c201e0426a00f5003a104502328099402c94014822e241110478501424261207082182804110206130143)]),(74030498489861,[(19,0x6800b20038102a4035102284154048a0144821640531021860342832120d08268285c0c2e0257012a)]),(28915131595015,[(18,0x38009a00bc8066082301194209a080ca00a480b202789044409e140509018213c0c2202810124)]),(57360825123080,[(11,0x7001b40158207c0445400a4817208390154412a0843012a)]),(27288804624910,[(8,0xc402e101e410d10478221410ae060f0129)]),(21043876290064,[(13,0x1a004c404e100b010d5005a405508324055104a8414c141e0885014a)]),(82480989778193,[(13,0x1a00ac104e022aa00f410ba043c9022410b0c0684124109202870124)]),(85479010698131,[(2,0x30809410c)]),(101386194041366,[(2,0x290110142)]),(102289615429785,[(6,0x3800b120488224302a10590507)]),(62267434172962,[(2,0x310192409)]),(107443071048867,[(3,0x6201e81132020)]),(90412574483628,[(4,0xe0025020220450442)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(53054360141186,[(22,0x38013a008c406610330407808ca20550226809140299802482124043120388804411a1815082882854111e06110120)]),(40836065231363,[(18,0x38001a000c4006082f01154402a022d0096601328099082480a22083102884854110a06170141)]),(64914541679620,[(20,0xc803e100f02135003a04650132805930079405ca00e4207208b89044411e121309038410c110206130143)]),(92722199307781,[(12,0xd0016400710054404a0844c016410b102186024209a0a17012a)]),(83774740726536,[(19,0x7002340159002c4056081f01115002a041ca0024817210b9045c80ae240f110a88114141608430307)]),(35855117191694,[(9,0x18407c081d4032880340428823c40b2120b042b)]),(1252700413456,[(10,0x308058086a8055042a5009210486054242a02950127)]),(29155080063249,[(9,0x18209a085c901a2419090284124111a08490124)]),(22806849487763,[(2,0x218010144)]),(24437047083540,[(4,0xa800cc02208470145)]),(14500486520985,[(7,0x6041ea00941079200c411218110147)]),(97603216398620,[(2,0x302152028)]),(30444915038878,[(4,0xa080d010a48172029)]),(79859181913122,[(2,0x280572409)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(67209261603331,[(16,0xc401e082f0201808aa20150412804b30099404c8412410d202888144242a08850141)]),(29730169590788,[(19,0x6401f08078109a10450232804330079401c840e411712088884c280a121309038410c110206130149)]),(27148507425542,[(23,0x68003200b8109c044d101284094104a04250092600128089202c842e41190c0a85034242e104b050b82254108a0617014b)]),(101410010759432,[(18,0x3800da00ac8046081f011128009205c842e4115202a888544092140105058220c1086060f0145)]),(90369752671755,[(22,0x38007a001c203e040a90094400a081d020e60032400908548222240b120286014242a104d050a822041082060b012a)]),(62473168325134,[(9,0x1a003c402e101e8803120c8882440b208570307)]),(72376646312079,[(2,0x222030c08)]),(54029258546320,[(14,0x30805820cc04352026841940819402480aa2415110a8811c283202950127)]),(3167641981458,[(7,0x6201e840d40859204480a22407012c)]),(44240877234453,[(4,0xc402480a62219050c)]),(29368278585878,[(2,0x320174808)]),(40214495896983,[(2,0x3200b0123)]),(3530768799130,[(2,0x2204b0c0b)]),(74429725975198,[(2,0x240530c05)]),(40466377351583,[(2,0x304190c03)]),(26552600068770,[(2,0x304190827)])] [(0,[(19,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf5cc3aebc7c0N1.H1 := by
  intro m hm
  change m ∈ ([3088, 656, 784, 1184, 1284] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified656
  · exact verified784
  · exact verified1184
  · exact verified1284

end E19StarGroupf5cc3aebc7c0N2

namespace E19StarGroupf5cc3aebc7c0N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44120735300994,[(21,0x1c009d0066802308198203c0465401a90134209a044d01228053120388804411a18150a0b8223c10a206110120)]),(111189726714371,[(20,0xe0056200f0815820bc0806022a81154045a012cc0265013240990824821a4051104188144242a08850141)]),(47322355766276,[(21,0x19007c2036100f020d5007a801d08228119404ca0164c01e500721039045c4822208f0a028481c208608810143)]),(54195327735175,[(19,0x7001320198802c10460232841140499805cc012501724059085c809e1805090184114109e02810124)]),(66182714262280,[(12,0xc8015400a900d420694004902e4217120788854408a14010149)]),(77022060751885,[(9,0x1a002c400d201a6013202289044442a20530a01)]),(44880990669326,[(12,0xd001e400f100b8103a0214821a2209102c84824209e08570307)]),(106805816581648,[(5,0x1a0049402420a606150148)]),(66684502246291,[(3,0x5202a41030122)]),(73748425909655,[(6,0x3020b30009045c808618130303)]),(36353814538393,[(4,0xc0815201648030306)]),(11636228434204,[(4,0xa8034808620430c07)]),(64666692901153,[(2,0x310095002)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(32024889514499,[(16,0xc8066082f01154402a08250116804b30099404c821a4051104188144242a08850141)]),(38627057525764,[(20,0xe0066401b100d8403a803d400e8411404ca0164c01e4117202189044411e120504408210c0c2606070123)]),(53468068063750,[(18,0x3200b8089a402508128209408c94044901641190c0a8485c20960a17044a821140c2e02970122)]),(57420955713928,[(20,0xe0046400b040f8088a8015201a88154086a0235009a5001240b9045480aa2215102285004141608430307)]),(108869270423825,[(17,0x1c007c805e200704135007a203d081e82174087a021c9022410b110284124141a08970124)]),(31602940937107,[(16,0xc40562013080b8404a103d0432601728018905c412e20470c0485054208e02890122)]),(19501337127829,[(10,0x3080d8083a403d020e601720298903444322097050c)]),(22221448823318,[(3,0x4900e24131049)]),(58480951632025,[(4,0xe002d401218150147)]),(57037479761306,[(6,0x28091402788814302e1419044a)]),(68538149380511,[(2,0x240430c03)]),(41307427635492,[(2,0x288011206)]),(54705889903530,[(2,0x304010c06)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(102393633692163,[(22,0x380158803c2056082f0201808aa0825022a808b40259804ca026420920869014441062051090a84144110a08510141)]),(82506727724036,[(21,0x19007c201e0426a00f5003a104502328099402c9803ca00e4207208b89044411e140509038410c110206130143)]),(41464337355658,[(20,0xe002e800f20138409c0415082a811130049400c820e2415104288124241a1057044081834051a024d0122)]),(103408196530445,[(17,0x18801c105e0222840d4108a042500b2480512088822c40a61403082c8216410a20295012c)]),(106453641824782,[(12,0xd001e400f100b8407a0214821a22090a0a8413c110a08530307)]),(10048793337360,[(20,0xd00262027040d8086a805508328415410aa0255008e5009202a89054442a20950a0c8505420a60a0f0127)]),(20908340201745,[(14,0x38015900cc805d401e82174087a021c9022410b11028504c141a08490302)]),(49195126981523,[(4,0xc8024808e24170307)]),(59621419272724,[(6,0x2a00330089015c442220510505)]),(67277044129945,[(2,0x3020f2401)]),(108393251580188,[(2,0x248110902)]),(81094135415722,[(2,0x282031200)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(61726786159107,[(22,0x38001a00ac800620030417820ac0455100a82094045a012cc026501321049045480a22083102884854110a06170141)]),(29832306660356,[(17,0x19006c4036100f0213404c9803c840e411720238823c280a1213082282204108606130123)]),(101400749638920,[(20,0xe0036400b040f8088a4035101a8107404694004902e4217208b9045480ae2215102285004141608430307)]),(59251894080266,[(15,0x7001740078407c0415101e811130049400c840e208510248415c1102084f0122)]),(36030943441933,[(13,0x1a002c400e100e900d41089804c900a4045110a8822c281e0859012c)]),(35859403442702,[(9,0x1a003c401e080f02074401a043c40b212090827)]),(1321419908624,[(16,0xd0026202708058206c0455042e8103300492024441e1419082982854112a02950127)]),(10549346978324,[(2,0x301190901)]),(32695476496789,[(8,0xc2015201e804b110c8823414320845014c)]),(111257509765273,[(15,0x7001740059002c083e020a900b28019200c820620891020860540c1a028f0120)]),(61587990078874,[(8,0xa084501228051300190814440a18170a0b)]),(29482320812321,[(2,0x290150448)]),(97436203451426,[(2,0x248130904)]),(1913577014435,[(4,0xc103d021640410c0a)]),(102119872928041,[(3,0x6042e80432407)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(140287294850,[(21,0x1a00cd0046401b04075006a404d102a84134048a014c80862407110088234302a1417050a8223c10a206110120)]),(76004951951875,[(18,0x340138803c105e040288054104a020d0096601328099082480a22419104188144242a0885030b)]),(150777533444,[(23,0x6401b10058403c10360426a00f5003a401508228099402c9803ca00e420712088823c280a1213090384114108606130143)]),(45374321665029,[(11,0x6802b20038802a0844c01622170a0c84134142e0895012a)]),(22222356710152,[(10,0x308034806a1034a0024217202a88854408a14010505)]),(2351851637385,[(19,0x6402b08038207c0865200a82193000940349016420b104b860542432104904218185405320295012a)]),(18492711602702,[(2,0x288030827)]),(19061780208528,[(6,0x340098809a1065012e4809014a)]),(56092712290577,[(3,0x5401e48111102)]),(84360171717523,[(5,0x144009011c408e18090144)]),(111810092470806,[(4,0xa0134900e24130a08)]),(36340880293276,[(2,0x248111022)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1072 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44121138281858,[(18,0x38013a008c101e0232a00d4809a20550226809140298901c4402208d0c0a8505c1422088f0120)]),(47423153310724,[(16,0xc803e100f02135003a04650132805930079081c822e241110478810c240a10430123)]),(13406130766600,[(16,0xe0046802b20058207c0445400a900d440a94004842e4115120288814408a14010505)]),(97657414584974,[(13,0x1a003c801e101f020744019043448322209102c8502c2412104f0144)]),(96774642518289,[(8,0xc104e022a501724068481420920a0d0124)]),(93072244442003,[(13,0x1880ac40260817040981059805ca006404712078825c408e14090144)]),(32867275221397,[(9,0x1c006c40260212900f09078413c141a02990146)]),(23868786891286,[(3,0x6202f08070125)]),(23159138132121,[(5,0x18107a8024900618150147)]),(20686227790113,[(10,0x3800b880ac4025401690154085a0124c00a22090148)]),(106247731348514,[(5,0x19005c0464c016204b0c07)]),(35301439506729,[(2,0x242110c0b)]),(75607162192174,[(2,0x2600f0501)])] [(0,[(21,0x0)]),(0,[(23,0x70)]),(112,[]),(112,[]),(0,[(20,0x70070000000070000000070070070070000000070070000000000000000)]),(0,[(18,0x0)]),(0,[(18,0x70000000000)]),(0,[(19,0x70000000070000000000)]),(0,[(18,0x70070000000000000)]),(0,[(15,0x70070070)]),(0,[(16,0x70000070070070070)]),(0,[(15,0x70070000070070070)]),(0,[(16,0x70000070070000070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(11,0x70000070070000000000070070070070)]),(0,[(11,0x70070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(6,0x70000070070000000)]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1072 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1072] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1072]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 1072]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 1072] tree1072 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf5cc3aebc7c0N1.H2 := by
  intro m hm
  change m ∈ ([1104, 2576, 1216, 1312, 3080, 1072] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1104
  · exact verified2576
  · exact verified1216
  · exact verified1312
  · exact verified3080
  · exact verified1072

end E19StarGroupf5cc3aebc7c0N3

namespace E19StarGroupf5cc3aebc7c0N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1168 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44120733007234,[(24,0xe004e80334011880cc101e0232a00d440aa104d02268091402988804411a20510c0a86044282e1051050a8223c10a206070120)]),(102393633690115,[(17,0x18803c105e0402a0194402a022d00966013280990824821a4051110c8820c40a208850141)]),(73710634701828,[(20,0xc803e100f02135007a04650116805930079405ca00e4207208b89044411e14050821822040c26028b0143)]),(75021731692808,[(19,0x7001b20118207c0445400a88034049a0134a0024817210b9045480aa2215102485004140608430307)]),(18492711602702,[(10,0x340078805c203e040e8803120c8882440b20a17042b)]),(89213630756368,[(10,0x340098402c04550832810328049082480aa02910127)]),(38500576577809,[(8,0xc8066402f10154207a043c9022410b012b)]),(103601884383764,[(7,0x70033011930088282c108e028b0121)]),(103203008942614,[(6,0x3800f24038904c410a028d0125)]),(80333742776473,[(8,0xc0816020e4803208189024302a10590147)]),(4056631792286,[(4,0xc805cc02e40530c05)]),(106247732102178,[(5,0x18104a1004c016404b1208)]),(100350318981800,[(2,0x242090c06)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1168 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1168] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1168]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 1168]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 1168] tree1168 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(102408733164035,[(17,0x1a000c0435100a82094045a012cc026501321049043480a62083102884854110a06170141)]),(22245173560584,[(19,0x6802f20118207c0445401a88154049a0124a0024817210b90454442a2085102285004141608430307)]),(88861455780366,[(18,0x340079003c205e101f0207500ca200d010a410d120c88824411e205909048413c110a08570307)]),(45233182301712,[(29,0x1a004c2016041f010d500aa205508328415410aa040d012e809530059402484124055120a88854412a18150a0c85054242a10530507822540c2a02950127)]),(29704433223953,[(13,0x1900cc805e0826840f410ba043c9022410b090284124112e08490124)]),(6844862188052,[(10,0x320118201a800d02126011202b8884440a208470145)]),(62750230446233,[(12,0xc80254012804124019040c8082241511048825c302a060d0147)]),(35879013090338,[(5,0x1820ca10044822204b0c07)]),(94084254212388,[(2,0x302072407)]),(56904913158570,[(3,0x5040624010c0c)]),(28736707285036,[(3,0x6102b02094021)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(103129455568000,[(18,0x38015880ac205e082b0115480698044a01a421120888903c440e20830c068485c111602870123)]),(3139781218817,[(19,0x6403308158203c083d2032821740429802490062409104286054242e104b0442821540c320297012c)]),(28080767933444,[(16,0xd0036401f08078206c084d08228115404c9803c822e2411104584814208608810309)]),(110230347328902,[(25,0x1a000c802e081b02138089a4025081682094084a0224c002480b210b90464808a2403110b8820c302a121708258285c112a0845030b)]),(101409742323976,[(19,0x7001b40159008c103e0222881528009205c842e4117208a90154442a20930a0084104141608430307)]),(67635678630666,[(6,0x340079009a0835022250050122)]),(2305880859019,[(5,0x1a001a101c90020295012a)]),(26994591275534,[(6,0x310074101a043d010a08570307)]),(54029258545680,[(12,0xc404e100a84194081a025ca01240550a0c8283c112a02950127)]),(57888946094995,[(4,0x9805c808e14090144)]),(15634521148692,[(7,0x5100260112023888442406028b0125)]),(94237007286806,[(2,0x302170a01)]),(111257509765273,[(5,0x1a002c083d102250031204)]),(2292499614875,[(2,0x310194403)]),(41307696079140,[(4,0xc4025040a480f0a04)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(102393633692163,[(17,0x18803c2016040301154402a08250116804b280990824821a4051104188144242a08850141)]),(66748385108741,[(19,0x6200b0815820ca8045201a8811420aa084501228051240a9042c442e20430a068285c0c2e0257012a)]),(4584266989832,[(17,0x1c006c103e0222a005440aa0134902e4217208390154481e2215102485004241608430307)]),(44880990669326,[(15,0x6102f080f8103a200d010a410d2029890644412208f0a0a8413c110a08570307)]),(107561017877135,[(11,0x610030103500ba105d042e4803210788224242608890422)]),(1252700412048,[(21,0x18809c20160833010d480aa10650206500921049015448322415110a88254283210530507822540c2a02950127)]),(64888805312785,[(9,0x1410ba043ca02e481112098815c240a10490424)]),(63657895898261,[(13,0x18804c1026020e900f4106a041c8426410d12018603c111a0845014c)]),(40214546227607,[(2,0x220990303)]),(84869230698649,[(13,0x1c005c083d4012900b28019200c41121815082c8283c0c1a028f0120)]),(4060929905310,[(7,0x60406810540429014c441220490c05)]),(44694541926818,[(2,0x302094200)]),(81056138856739,[(2,0x290152020)]),(26436073363753,[(5,0x1c006a101d009a1817044c)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29223784866305,[(19,0x6403308158207c083d201a880d404698024a006481520298902440a61217082582854112a0855014b)]),(111204389979523,[(17,0x1c000c4006041288054045a012cc026501320288906441062051090a822140c2e02830124)]),(64914541679620,[(19,0x6100302135007a801d08228099402c9805ca00e4207202189044411e140509038410c110206130143)]),(62967203800069,[(19,0x640071005840ac1065201a841541089802c902a4217110b8810c301a1419050b822540c2e0257012a)]),(62264161085958,[(11,0x604268409410494044901642170c0a8412c108a0617014b)]),(83816482537736,[(13,0x1c006c8046081ea005440aa0134a0024817210b90124442a14010505)]),(19944171899529,[(10,0x3800f8207a4015008a480b104b8605420920a190421)]),(55322822680587,[(4,0xa081d010e24050c00)]),(79839877270030,[(6,0x310074401a02144412104f042b)]),(64888805312785,[(3,0x5401e08490124)]),(22738128438163,[(2,0x240470c04)]),(54685709216661,[(3,0x5041a4053104b)]),(48036128039065,[(2,0x2a0090c0a)]),(6296868424864,[(4,0xc403d400a140f0422)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree642 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44121347997058,[(19,0x700274019a008c101e0232a00d4809a0244480e2201104686054282e0a1504478215410a206110120)]),(67213571228163,[(14,0x38001a000c4006082f0115440aa08250116804b300990824821a2051030b)]),(58419206329348,[(17,0x19006c201e081b02134208a046500b2600f21099081c822e18010a0282204108206070123)]),(10259228304901,[(18,0x3400b9001c4016020aa0114806a2045082a82114048a01449012180d0a068285c10920617012a)]),(13449080537352,[(5,0x1c006c103c902e41150505)]),(62473134770702,[(10,0x340078805c205e040e880340879205c40b208850307)]),(67234135496976,[(2,0x281030507)]),(85479010698131,[(2,0x308090122)]),(55243447748628,[(2,0x260110505)]),(76126188054933,[(2,0x308054106)]),(102607977462175,[(2,0x28213044b)])] [(0,[(21,0x0)]),(800,[]),(0,[(20,0x0)]),(0,[(21,0x320)]),(0,[(21,0x320)]),(0,[(18,0x320320000)]),(800,[]),(0,[(19,0x320000000000320000000000320000320000000000320320320)]),(0,[(19,0x320320320)]),(800,[]),(800,[]),(800,[]),(800,[]),(0,[(13,0x320320000000000320320000000000320000)]),(0,[(13,0x320320000000000320320000000000320000)]),(0,[(13,0x0)]),(800,[]),(0,[(7,0x0)]),(800,[]),(0,[(6,0x320320000000000)]),(0,[(6,0x320320000000000)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(0,[]),(800,[]),(800,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified642 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 642] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 642]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 642]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 642] tree642 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf5cc3aebc7c0N1.H3 := by
  intro m hm
  change m ∈ ([1168, 3200, 1282, 2816, 2568, 642] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1168
  · exact verified3200
  · exact verified1282
  · exact verified2816
  · exact verified2568
  · exact verified642

end E19StarGroupf5cc3aebc7c0N4

namespace E19StarGroupf5cc3aebc7c0N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(61712921679234,[(20,0xe004e803340118203c0465202688154209a044d01228053120388234302a1417090b8223c10a206110120)]),(43412788228,[(22,0x3400d9006c4036100f040d8109a10450232808b4043a0164c02e4207208b89044411e140509098410c0c26028b0143)]),(107016384194053,[(17,0x1a005c800e040b01054806a2045082a809140289802c821620430c0685064142e06170129)]),(30554686897543,[(20,0xe0026403310058208c04650822810d4049a014cc02a6009280b9202c842e241510278480c109e02810124)]),(101410010759432,[(17,0x1c006c8046081f02158088a200ca0024817210a9045480aa20950a008280c1086060f014a)]),(97657540413966,[(10,0x320078805c203e040e880320878814c209e08850129)]),(71690162101776,[(13,0x1c006c404e100b0115480aa10650206809724049082480aa10530502)]),(29704433223953,[(2,0x26011044b)]),(57991220003731,[(9,0x18404a4054a0064047120b8825c301212150144)]),(23124778229913,[(5,0x1210189024302a0a0f0147)]),(10274941199770,[(2,0x25017044a)]),(27185571464226,[(3,0x60412404b0446)]),(76492068167972,[(2,0x242150440)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23243895964163,[(19,0x680031001820bc0455102a82094045a012cc026501321049043480a62083102884854110a06170141)]),(39837359603976,[(17,0x1a00ac4006081f0111440aa0134c02e5001240b9085c822a4055110a85004141608430307)]),(71269261347342,[(21,0x1a003c402e102f080f820ac081d100684154087a0214821e241911048823c40b2141509048413c110a08570307)]),(28396180677263,[(12,0xc200602068415410ba022500ae4803210788224280612130422)]),(10128250446736,[(18,0x340098402c1036022a9015420ca083d022e80973004940249012420f202a8825420a60a0f014a)]),(56092710188177,[(22,0x34015820bc0816022a880f4207a085d021e808730089405c9022410b120b8815c301a1049044b821240c0a02850122)]),(57991220003731,[(10,0x3100984009400c808e2417104b86024282a02890122)]),(6838428125844,[(6,0x2820b20238900c442220430505)]),(28301725117589,[(11,0x60212900f40259084c821a240d110c8812c111a0845014c)]),(84869230698649,[(5,0x18107a402c4112060d0120)]),(4060929905310,[(5,0x18103a014480a622090c05)]),(35846800147490,[(2,0x242090c07)]),(26803326621993,[(2,0x2900d2028)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(58417480303107,[(16,0xe000640330417808aa20550412808b40259804c84124051104188144242a06170141)]),(12137983546372,[(21,0x19007c201e0426a00f5003a104502328099402c9803c840e411512088823c280a1213090384114110206130143)]),(10259365668357,[(18,0x302178082a8045201a8811420aa08450122805130059042c4086180d0a0c8285c0c2e0257012a)]),(97448533174790,[(17,0x19005c1036042701134804a102504128119240590464302a104b050b82254108a0617014b)]),(97657548802574,[(17,0x1c001c203e040e90034401a0214821a4053120c88824411e20590a0a84824209e0885042b)]),(1252700413456,[(15,0x6401708058086a40550832810321049011c482a2215104a8283c112a02950127)]),(3316154157329,[(15,0x7001f20178209c0455401e808724089015c440a1417090284124141a08490124)]),(101971685114771,[(5,0x121029011c482e20970c04)]),(49684854415513,[(3,0x4900624091044)]),(74427523453598,[(6,0x38005408b9205c441220490c05)]),(23451730190751,[(2,0x28213120b)]),(23893349436576,[(4,0xa0134c00648130422)]),(107453813162275,[(2,0x280531101)]),(41307696079140,[(2,0x242150425)]),(1929298215850,[(2,0x3080d4101)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree704 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44120773377410,[(23,0x700274019a008c101e0232a0134809a2055082681134048a014c80862407104688144282e105105008223c10a206110120)]),(76009666347523,[(19,0x7000340018800c105e022a88154104a022d0096601321049043480a62083102884854110606170141)]),(91543336293380,[(24,0xc8036201b08078109a803d400e9019440ca104502328099402c9803c840e411710478501424261207082282204108606130143)]),(22245173494024,[(14,0x3800d9008c103e0222880d4206a0134822a4055110a8500420920a0b0421)]),(6269244625674,[(13,0x19009c203e020a820d30049081c820e241510248483420ae084f0122)]),(27097678776846,[(4,0xc402e040e2415102c)]),(62990707645968,[(12,0xd0026202708054081a025cc0124047120a88854142a028f0127)]),(38500517857553,[(5,0x1410b9042c440a14130443)]),(29396941777301,[(2,0x2900f110c)]),(82831800541599,[(2,0x302132021)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified704 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 704] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 704]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 704]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 704] tree704 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38258847982720,[(21,0x1a00bc805e202b0817820bc045d401e900d402b94034902e421120888903c440e2097090b84134110602870123)]),(105693462281602,[(22,0x38013a008c101e0232a00d4809a104d02268091402990414480e2201104686054282e0a1504478215410a206110120)]),(100744097815043,[(17,0x1a00ac8056200f04178100a20150412808b40259404c8412410d120c8820c242a08850141)]),(21035810984964,[(15,0x6401b100d8403c084d400e8411408ca026500b24207104585014242608430303)]),(5296529909253,[(16,0xd0016400704054408a105504228091402892024442e180d0a0c8285c10920617012a)]),(79993785953670,[(17,0x1a000c084e022690094205a08250212808928089202c842e1815090b8412c142e0845030b)]),(48633183142152,[(8,0xe00360222881528009205c842e20930905)]),(50054406165386,[(6,0x3800b4205a042c301e10570146)]),(46286345970059,[(5,0x18407a081c1082060b014a)]),(10570602777102,[(2,0x288030827)]),(89213630635536,[(4,0xc404c28320a0f014a)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1154 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38326997394816,[(18,0x38013880ac1056022aa00f4409a105d022680933008940448422411120288903c4106180d0123)]),(102393631595011,[(13,0x18803c105e040301155005a0824c026501321049043480a220510442)]),(43414361092,[(15,0x6801b200f8403c084d400e8115404c9805ca02e500721039045c411e14050309)]),(22245173560584,[(18,0x3800d9002c103e0222a00d440aa024ca0024817210b90454442a2085102485004141608430307)]),(62247657671182,[(8,0xc8066200f0207120a88824110a08570307)]),(106805816678928,[(16,0xd003620270805420aa085502064209202a89054300a1415050782254108a06150127)]),(29704970613009,[(8,0xe0056402f1015420992044301a08970124)]),(49092316201875,[(4,0xc802c808e14090307)]),(112397977405972,[(5,0x1300885054141608810423)]),(103030813905430,[(2,0x302172403)]),(109609748058782,[(2,0x302070c05)])] [(0,[(21,0x0)]),(808,[]),(0,[(20,0x0)]),(0,[(21,0x328)]),(0,[(21,0x328)]),(0,[(18,0x328328000)]),(808,[]),(0,[(19,0x328000328000000000328328328328328000000000000000328328328)]),(0,[(19,0x328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[(13,0x0)]),(0,[(11,0x328)]),(0,[(11,0x328328)]),(0,[(11,0x328328328)]),(0,[(12,0x328000000328328328)]),(0,[(11,0x328328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[]),(0,[]),(0,[]),(0,[]),(808,[]),(808,[]),(0,[]),(808,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1154 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1154] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 548, 1154]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 548, 1154]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 548, 1154] tree1154 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf5cc3aebc7c0N1.H4 := by
  intro m hm
  change m ∈ ([1296, 3328, 2688, 704, 770, 1154] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified3328
  · exact verified2688
  · exact verified704
  · exact verified770
  · exact verified1154

end E19StarGroupf5cc3aebc7c0N5

private theorem E19StarGroupf5cc3aebc7c0N1.checked : E19StarGroupf5cc3aebc7c0N0.H1 := E19StarGroupf5cc3aebc7c0N1.main E19StarGroupf5cc3aebc7c0N2.checked E19StarGroupf5cc3aebc7c0N3.checked E19StarGroupf5cc3aebc7c0N4.checked E19StarGroupf5cc3aebc7c0N5.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupf5cc3aebc7c0N6

private def H1 : Prop := ∀ m ∈ [3088, 3200, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 704] ++ [m])

private def H2 : Prop := ∀ m ∈ [2576, 2592, 3080], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 704] ++ [m])

private def H3 : Prop := ∀ m ∈ [3104, 2816, 2568], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 704] ++ [m])

private def H4 : Prop := ∀ m ∈ [3328, 3136, 800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 704] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([800, 1312, 2568, 2576, 2592, 2816, 3080, 3088, 3104, 3136, 3200, 3328] : List Nat).all (fun m => (([3088, 3200, 1312] : List Nat).contains m || (([2576, 2592, 3080] : List Nat).contains m || (([3104, 2816, 2568] : List Nat).contains m || ([3328, 3136, 800] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupf5cc3aebc7c0N0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([704] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 328, 704] [800, 1312, 2568, 2576, 2592, 2816, 3080, 3088, 3104, 3136, 3200, 3328] [800, 800, 800, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 808, 808, 808, 0, 384, 384, 1568, 480, 1568, 484, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupf5cc3aebc7c0N6

namespace E19StarGroupf5cc3aebc7c0N7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46867366821250,[(24,0xd002610330407808ca8035202688154209a044d0122805330069080481122407110088234282e1043050a8223c10a206110120)]),(23373539875844,[(22,0x3400d9006c4036100f040d5003a406510028411408ca022d00b2601722089101c822e208f09098411c108606130145)]),(105775046918922,[(17,0x1a003c804e101f0105480298024880e42072083890544092120d082b8213c0c1a04950122)]),(98070679888139,[(9,0x1900ca041482062215102c84854142a08810245)]),(4761450820621,[(16,0xc804e200708074806a1035021242052042901144822208b10298503c242a0295012c)]),(99307621747214,[(11,0x6201704154401a020c8802410d110488164282a0885024a)]),(81381469444881,[(12,0xc400e022aa00f4406a0124882e405705068221c0c0a04930142)]),(40722741209874,[(3,0x60816808b2028)]),(57179329735594,[(2,0x24049110a)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2889091136898,[(23,0x6802308198203c0415402688154209a044d0122805321009022480862407110088234282e0a150447821440c2202810120)]),(101309171204611,[(18,0x3010d440aa08250116804b30099104c8412410d20419014c41062051090a8220c0c2e04970141)]),(6960830785029,[(17,0x1a002c800e042ea0114404a10550422805130019102c8216408110218285c11020617012a)]),(70590641296138,[(17,0x1a003c804e101f010541069101c840e4107120a882144092120d082b8213c0c1a04950122)]),(39945822909453,[(10,0x320134206a0844810a404510298503c242a1059014a)]),(88656102853134,[(10,0x320078103a80650106241510478482420960885024a)]),(109719951825808,[(14,0x340099005c2015102a8103404b9802488122215090a8411c142a0499024a)]),(54443493176465,[(7,0x6040a810f40439042c809214130426)]),(111091485397778,[(3,0x4c016140d042b)]),(4646510150164,[(7,0x60806820b40849805c82122051090a)]),(91270472361370,[(2,0x304190827)]),(81128999485861,[(2,0x2880d0905)]),(64682912874798,[(2,0x241051107)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38208751025538,[(21,0x1c009d004610330407808ca404d102a81134047a014c8402410920449010c4402208d0a0b82854111e06110120)]),(4552147960323,[(18,0x31001820bc0455102a82094086a012cc02644132104904348106405310288485411060617024b)]),(40724405064708,[(12,0xd0036401f08078109a4064c02e441122039045c280a06130123)]),(44412945081861,[(13,0x1a002c800e200a900d30019106481162217050b82254092a0257012a)]),(56503131722506,[(17,0x1c005d001e4027080f8082a04450102600922039081c820e408110428501420ae084f024a)]),(49772691305485,[(5,0x18801a403504222215042c)]),(20142776158734,[(4,0xc081c81020885024a)]),(67111112299282,[(5,0x1820ac082c80a208570425)]),(3549959390371,[(4,0xc800c8082084b0304)])] [(0,[(19,0x0)]),(808,[]),(0,[(22,0x0)]),(0,[(20,0x328000000)]),(0,[(20,0x328)]),(0,[(21,0x328328)]),(0,[(19,0x328328000328)]),(808,[]),(808,[]),(0,[(19,0x328000328000000000328328328328328000000000000000328328328)]),(808,[]),(808,[]),(808,[]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x328328)]),(0,[(11,0x328328328)]),(0,[(12,0x328328328328)]),(0,[(12,0x328000328328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[]),(0,[]),(0,[]),(0,[]),(808,[]),(808,[]),(0,[]),(808,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf5cc3aebc7c0N6.H1 := by
  intro m hm
  change m ∈ ([3088, 3200, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3088
  · exact verified3200
  · exact verified1312

end E19StarGroupf5cc3aebc7c0N7

namespace E19StarGroupf5cc3aebc7c0N8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82051780853122,[(25,0x1840cc2046080f01198088a804d202688154209a044d0122805320889022480862407110088234282e1043050a8223c10a206110120)]),(30940427026947,[(21,0x1c000c806620030417808aa20550412808b40259804c8826410d20419014c41062051090a8220c0c2e04970141)]),(40965725920260,[(19,0x70033200d8806c201d400e90194400a104504328119404c9805c88224407208b84814208e08430309)]),(55272038306310,[(10,0x301135004a10250212121708228282c108a048f0145)]),(65117495099784,[(10,0x3800d9002a103d041a810d110a8811428020a0b0247)]),(61794581807882,[(12,0xe002e402708134802a0834c0124407120a88124241a04950122)]),(4761408877581,[(8,0xc400e100e900d300989044281e0295012c)]),(30555114626576,[(5,0x188099802488122215050a)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64459594808706,[(26,0x38013840cc2046023301115009a404d102a84134089a024500a6420120889022480862407110088234282e1043050a8223c10a206110120)]),(92513078116867,[(19,0x7000320198800a20550412808b40259804c8412410d20419014c410620510a03848540c2e04970141)]),(35406302761738,[(14,0x320138407c0415200a820d2083890544092120d082b8213c0c1a04950122)]),(57869777078798,[(15,0x6400f100b8103a200d08068083204089054411e20590a0a8482420960885024a)]),(63789285525777,[(9,0x1900ba803d042e810f110284814141a08870249)]),(102295386510098,[(17,0x18807c08060212a0134809a103501168053208590144480e220105008215c10960281012c)]),(91526324650899,[(9,0x18405c2026040b011142079805c208e02890122)]),(47348929339545,[(5,0x18107a402d021660150507)]),(29697823827354,[(2,0x2204b0509)]),(2288240066715,[(4,0xc4065021e2049014a)]),(101408919194784,[(3,0x4c00608870422)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 2592] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 2592]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 2592]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 2592] tree2592 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2889091136898,[(24,0xd0046401b08198203a804d202688154203a024500a6420120449010c480e220110468505c24020a150447821440c2202810120)]),(74817401881091,[(19,0x680271001820ba20150412808b40259804c882a4209120c8882441322051090a828240c2e04970141)]),(5642295874564,[(22,0x3200d8802c201e0426a00f5003a401510328411404ca0164c01e4411220389044411e1405090984114108606130123)]),(294353315333,[(12,0xd00164007100541089802c8816408b110b85064209a0a17044a)]),(111375215200905,[(7,0x6400308034802a085410860493012a)]),(17814116717322,[(7,0x6800f080f21038812420ae084f024a)]),(22353636865037,[(8,0xc400d201a840d410890214808a20530a07)]),(19895829170702,[(6,0x3041581038816420960885024a)]),(21776199373712,[(2,0x24047024a)]),(81381469430545,[(6,0x3020550079015c20ae04930142)]),(111810221986326,[(2,0x302172046)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf5cc3aebc7c0N6.H2 := by
  intro m hm
  change m ∈ ([2576, 2592, 3080] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified2576
  · exact verified2592
  · exact verified3080

end E19StarGroupf5cc3aebc7c0N8

namespace E19StarGroupf5cc3aebc7c0N9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46732654295042,[(24,0xd0046202f0819808ca804d202688154100a0244c01242012084902248086240710468505c24021057050a8223c10a206010247)]),(74920892072451,[(20,0xc4006022a88154104a04350116804b30099104c8412410d20419014c410620510a03848540c2e04970141)]),(23371660825604,[(21,0x1a006c8036201b08078109a801d20328801408ca026500b2601722089101c822e208f090984114108606130123)]),(54108603569034,[(14,0x340079004c204e020a810b40259081c81022415082b81254051a024d0122)]),(37734970592526,[(17,0x19003c402e100f02078086a200d0106440120869020448322209102c85054209608850124)]),(28056237618321,[(8,0xc8065401e8217408582234109202850122)]),(89181683867,[(9,0x1a002c804d0092440b20238881c142a08970424)]),(84480531243423,[(3,0x6042e40430244)]),(29945361075616,[(2,0x340031028)]),(73918703568035,[(4,0xa4055022640411101)]),(28126760016807,[(3,0x502162047050a)]),(72398968068393,[(2,0x2900d1024)]),(24414743989675,[(2,0x2900d0143)]),(64618488463662,[(2,0x2220f0243)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 3104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 3104] tree3104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73255688355202,[(23,0x7002708158203c0465102a84134089a024500a6420120829022480862407110088234282e1043050a8223c10a206110120)]),(101309171204611,[(20,0xe000620030805808aa20550412808b40259104c8412410d20419014c41062051090a8220c0c2e04970141)]),(94601280134148,[(17,0x18206c084d400e88014208a04650132805922089101c822e404312088823c240a10430309)]),(46475945290246,[(14,0x3040d8109c044d401284094104a0424842e121708228222c108a048f014b)]),(44202399963914,[(12,0xc203e082a900541069101c841a241510248213c0c1a04950122)]),(46531063613966,[(8,0xc081d0806440120408882440b21415024a)]),(4166835656848,[(14,0x310138086a405508328103220c9011c483222150a0c828540932028f0127)]),(63789287059729,[(4,0xc405d021e20570426)]),(58314921497618,[(13,0x18807c08054026901340459042c810622010a0682804112e0857012c)]),(82807642202265,[(2,0x2900b1044)]),(91270474982810,[(4,0xa0844409614190509)]),(58021922021791,[(2,0x308195005)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73255687830914,[(23,0x70027200d840cc101d40269013440aa104d0122805321009022480862407110088234282e1043050a8223c10a206110120)]),(110104861573635,[(19,0x700031001820ba20550412808b40259804c882a420920418906441062051090a8220c0c2e04970141)]),(14577446853636,[(19,0x6401b100d8400c084d400e90194400a104501328059300b91044880e408b104784814208e08430309)]),(88255971239429,[(12,0xc800e200a900d420aa0844c006440b110b8810c28320a17012a)]),(67779385371142,[(11,0x6401702134804a10250412404108228222c108a048f014b)]),(17814116717322,[(5,0x18407a0834409204950122)]),(30036200103947,[(3,0x6040a240b1026)]),(48741932741645,[(6,0x31003840390114281e1215014a)]),(81715435702798,[(4,0xc081c44121415024a)]),(63789285482769,[(3,0x5401e0a0d0249)]),(67111014519570,[(2,0x2a0130140)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf5cc3aebc7c0N6.H3 := by
  intro m hm
  change m ∈ ([3104, 2816, 2568] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3104
  · exact verified2816
  · exact verified2568

end E19StarGroupf5cc3aebc7c0N9

namespace E19StarGroupf5cc3aebc7c0N10

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2886943653250,[(22,0x34011840ac101e02329013440aa104d0226808f40299080481124043120388234282e1043050a8223c10a206110120)]),(74920892137987,[(21,0x18800c2016082f0115440aa08250116804b30099104c8412410d20419014c41062055090a8220c0c2e04970141)]),(44412945081861,[(20,0xd0016200b01054806a2045082a82114040a0144c006440b20859022c442e20430a0c8285c112a0617012a)]),(61794586008330,[(13,0x1a003c0415200a820d30039101c482a204909068213c0c1a04950122)]),(72919334291982,[(20,0xc402e100f04158103a200d0806810f404191004821e4081120c88824411e20590a0a8482c20960885024a)]),(12877029221264,[(6,0x2820f408b98024808e22150823)]),(54995340996881,[(4,0xc405c821622050426)]),(67111020286738,[(12,0xd0046041690134206a014cc022405112038502c10ae084b0140)]),(96839344726423,[(3,0x5021e1045014c)]),(38493916849562,[(2,0x20a13024c)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47831629281282,[(24,0xd0046202f0407808ca804d202684134100a044d012280533004908048212408920218901c411a1201082b82854112a08430300)]),(92513078182403,[(18,0x31001820ba08250116804b30099104c8412410d20419014c41062051090a8220c0c2e04970141)]),(84946191031300,[(16,0xd0036401aa0074802a104502328099402c91044880e411709028411c110e08430309)]),(105603248247562,[(19,0x6800f20138801c0415200a8415410698024880e4207208389054441a2049082b82834109e04950122)]),(13557543842829,[(16,0xd00164026900d4206a0845021242052042901144822208b10298503c10b20295012c)]),(46531063613966,[(16,0xc1056040f010f4201a020c8802410d2040890644412208f102c8505420960885024a)]),(63546905896464,[(10,0x3010d4081a025d008e6009110a85064142a04950127)]),(19808818279569,[(7,0x60216a00f0a098415c110e02850122)]),(23130554880786,[(6,0x3020b5009a404d00a64051042b)]),(48207821688212,[(4,0xc100c808e22110125)]),(89817032499353,[(2,0x3020f4083)]),(108862663546266,[(2,0x2a00b024a)]),(22169555931933,[(2,0x3020b3003)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(11683036675458,[(24,0xe004e80334011840cc101e0232a0134809a2055082681134048a014c84024105204488804411a1417050a8223c10a206110120)]),(23373674091524,[(11,0x6401b100d8109a200508228119404ca0164822e08430309)]),(53204647236362,[(18,0x3800ba003c804e101f01055005a4015041a420720839015c4092120d082b82834109e04950122)]),(28938877340174,[(10,0x320198805c081d10062209102c85054112e060f024a)]),(54993194037521,[(9,0x18209a104d042e810f40249015c110e06050249)]),(48969170440978,[(8,0xc403e04168201404590144281a0a01012c)]),(73978672819238,[(2,0x288092025)])] [(0,[(19,0x0)]),(800,[]),(0,[(22,0x0)]),(0,[(20,0x320000000)]),(0,[(20,0x320)]),(0,[(21,0x320320)]),(0,[(19,0x320320000320)]),(800,[]),(800,[]),(0,[(19,0x320000000000320000000000320000000000320000320320320)]),(800,[]),(800,[]),(800,[]),(0,[(14,0x0)]),(800,[]),(0,[(13,0x320320000000000320320000000000320000)]),(0,[(13,0x320320000000000320320000000000320000)]),(0,[(7,0x0)]),(800,[]),(0,[(6,0x320320000000000)]),(0,[(6,0x320320000000000)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(0,[]),(800,[]),(800,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 704, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 704, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 704, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf5cc3aebc7c0N6.H4 := by
  intro m hm
  change m ∈ ([3328, 3136, 800] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified3136
  · exact verified800

end E19StarGroupf5cc3aebc7c0N10

private theorem E19StarGroupf5cc3aebc7c0N6.checked : E19StarGroupf5cc3aebc7c0N0.H2 := E19StarGroupf5cc3aebc7c0N6.main E19StarGroupf5cc3aebc7c0N7.checked E19StarGroupf5cc3aebc7c0N8.checked E19StarGroupf5cc3aebc7c0N9.checked E19StarGroupf5cc3aebc7c0N10.checked

private theorem E19StarGroupf5cc3aebc7c0N0.checked : E19InsideTwelveTwoGroup97fcad8f15baN0.H2 := E19StarGroupf5cc3aebc7c0N0.main E19StarGroupf5cc3aebc7c0N1.checked E19StarGroupf5cc3aebc7c0N6.checked

private theorem checked : E19InsideTwelveTwoGroup97fcad8f15baN0.H2 := E19StarGroupf5cc3aebc7c0N0.checked

end E19InsideTwelveTwoGroup97fcad8f15baN6

namespace E19InsideTwelveTwoGroup97fcad8f15baN7

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupa623266417d7N0

private def H1 : Prop := ∀ m ∈ [530], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

private def H2 : Prop := ∀ m ∈ [592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([530, 592] : List Nat).all (fun m => (([530] : List Nat).contains m || ([592] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19InsideTwelveTwoGroup97fcad8f15baN0.H3 := by
  intro h1 h2
  intro m hm
  change m ∈ ([530, 592] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19StarGroupa623266417d7N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupa623266417d7N1

private def H1 : Prop := ∀ m ∈ [3136, 1168, 1312, 704, 1090], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 530] ++ [m])

private def H2 : Prop := ∀ m ∈ [3200, 1184, 1092, 2688, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 530] ++ [m])

private def H3 : Prop := ∀ m ∈ [3328, 1216, 1284, 2816], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 530] ++ [m])

private def H4 : Prop := ∀ m ∈ [1072, 1104, 1296, 672, 800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 530] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 704, 800, 1072, 1090, 1092, 1104, 1168, 1184, 1216, 1282, 1284, 1296, 1312, 2688, 2816, 3136, 3200, 3328] : List Nat).all (fun m => (([3136, 1168, 1312, 704, 1090] : List Nat).contains m || (([3200, 1184, 1092, 2688, 1282] : List Nat).contains m || (([3328, 1216, 1284, 2816] : List Nat).contains m || ([1072, 1104, 1296, 672, 800] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupa623266417d7N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([530] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 328, 530] [672, 704, 800, 1072, 1090, 1092, 1104, 1168, 1184, 1216, 1282, 1284, 1296, 1312, 2688, 2816, 3136, 3200, 3328] [112, 147, 0, 0, 181, 0, 49, 120, 0, 0, 0, 0, 264, 0, 0, 0, 0, 0, 0, 0, 384, 384, 1568, 480, 1666, 1568, 484, 400, 496, 531, 0, 0, 408, 433, 504, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupa623266417d7N1

namespace E19StarGroupa623266417d7N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(22186195739265,[(18,0x340039004c101e041ea0094806a0435009a5003240a9101c82062085102982854112a08550243)]),(46870127032322,[(19,0x6802310178203c0465401a90134100a024481122407110088234409a1815082b82854111e08430300)]),(81509009232900,[(23,0x6801b200d8802c1036040ea0074802a104502328099402c9805c880e411712088883c411e204f0a028484c208a0a070421)]),(37161413615879,[(20,0xd005e40330411808ca805508228093402998054c012480b22089025c482212030824822040c2204890140)]),(112211038655370,[(21,0x19009c400e041a84154102a0445008a600928029203c880e4107204089054441a20490c078415c0c1a04950146)]),(47630533044750,[(6,0x3010f41019203c810214150442)]),(67223364427280,[(3,0x6021a80972804)]),(48620507515412,[(4,0xa083ca02e08410142)]),(72249093669398,[(2,0x214030142)]),(28656698798233,[(2,0x2900b014a)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1168 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72609839617028,[(21,0x1a006c803e100f040d8109a801d100281194045a0164c02e501722039045c4822220f10478813c280a10430145)]),(72354375639303,[(22,0x38009a00bc8066082302194209a04350126804f300a9802490164411204b890443012104f082482124092204890140)]),(21242295921166,[(21,0x19003c402e100f0207500ca205d0206808322009020448322209104788164282a104b050b822140c2a060f024a)]),(101403533264916,[(23,0x7003310158801c1066080701095001a2005011e804f300b92004821241032042860042806104305058220c108e06030142)]),(98633329426966,[(8,0xe003e100e840f280892054822a20530241)]),(81570695827609,[(11,0x7000b010528019200c882a2409104488154302a0a0f0306)]),(94584042229146,[(6,0x34003808488814409618170509)]),(6255671812766,[(4,0xc041ca02608970246)]),(50395804901791,[(3,0x6201f0101420a)]),(12885071053987,[(2,0x2500b042b)]),(48454479716644,[(6,0x3400f420288244140208810425)]),(54155720993706,[(2,0x3400d0300)]),(70375561170347,[(3,0x7001a22130425)]),(41327405009329,[(3,0x5080e48091105)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1168 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1168] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1168]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 1168]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 1168] tree1168 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(37427613438980,[(24,0xd0036401b100d8403c1036042688014103a0465020e80994043a0165008e601722039045c441e208f102785014242610430143)]),(10773193269511,[(20,0xe0026802f20198208c0465200a8081402998054c012480b220b9025c301212030824821240c2204810140)]),(59801708548874,[(24,0xe002e800f20138407c0415100a82054088a0205008a600928029101c820e408110428812420ae0a0f05028213c108a0605024a)]),(44264842304140,[(16,0xc80160832880d4106a0455008e500b220890244442e20850c0082834111a08470146)]),(46476303904909,[(14,0x38017880bc201d201a8211408492014810a221510498814c281e08590248)]),(41033496857102,[(13,0x18805c081d1006410f20408821440b2141509048412c112e060f024a)]),(5719432865296,[(5,0x1808aa085ca012220f0a0c)]),(17859331853203,[(6,0x3080b80849400c411a060f0144)]),(13298696469012,[(7,0x700331015808ca203cc02e0a0b0441)]),(47909844034711,[(4,0xd002e040a08990424)]),(107821535998105,[(10,0x3800b8107a402ca0064803208188104302a140d0507)]),(107309133676841,[(3,0x5201a820d044c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree704 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49066432019842,[(23,0x700274011840cc101e0232a0134809a205508268113404890224480e2201104688134282e1043050a8223c10aa08510308)]),(62836347340163,[(20,0xe000620030209808aa20150116804b30099104c821a4083120c8820c40a2120708288220c10a206170141)]),(90305110643588,[(22,0x3400d9006c4036100f040d8109a803d400e90194400a04650132805930079101c822e220f0a028484c208a08430248)]),(81234084733191,[(12,0xe0026802f04115009a1044c0122055090181844092204890140)]),(1332179712778,[(16,0xd001e4027080f8082a0834c0124407208389054410a2049082b8223c109e060d024a)]),(82824586977421,[(9,0x1880bc201d201a840d4108a0434810a140f014a)]),(91404839979534,[(5,0x19003c081d0806410f2040)]),(62440951832080,[(4,0xc404cc0124409050a)]),(22678916830232,[(4,0xc805d00920a11024c)]),(57185617132954,[(4,0xc804c82060a13014a)]),(111968456057247,[(2,0x304194109)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified704 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 704] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 704]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 704]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 704] tree704 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1090 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1813451998595,[(20,0xe0056200308158104c0455200e811540459804ca026441320868906441062051090a82814112a06170141)]),(90305119032196,[(22,0x3400d9006c4036100f040d8109a803d400e8411408ca0264c01e481722039045c4822220f0a028484c208a0a130248)]),(72345785704711,[(20,0xe006700134017900cc10460232a0154209a024cc02a480b22089025c482218090901841240c2204890140)]),(58426919488521,[(14,0x320018401c103e041e90054209a04449016408b104b8605420920a190249)]),(30038347352590,[(17,0x19003c402d20168403408792004821e408111048823c40b2180b0a0a8482420960885024a)]),(24206873179281,[(13,0x1a00ac8066402f01155007a104d042e500324089042c300610430446)]),(77129921430419,[(3,0x7001214150144)]),(54141319006228,[(10,0x38019880ac100e0212820f30089105c442208850441)]),(98637347574294,[(9,0x1a00ac201e081a8209280a90234412614030241)]),(32642428379289,[(4,0xc0414a00622150a06)]),(6647326003354,[(5,0x1a000a4045040a24191025)]),(48086858272160,[(2,0x304151028)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1090 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1090] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1090]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 1090]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 1090] tree1090 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa623266417d7N1.H1 := by
  intro m hm
  change m ∈ ([3136, 1168, 1312, 704, 1090] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified3136
  · exact verified1168
  · exact verified1312
  · exact verified704
  · exact verified1090

end E19StarGroupa623266417d7N2

namespace E19StarGroupa623266417d7N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(37161413615879,[(19,0x6802f20158208c046508228093402798054c012480b22089025c482212030827821240c2204890140)]),(91366185019918,[(20,0xc8066102f080f8103a80650406810f22009043c8102241511048823c40b212090825822140c2a060f024a)]),(39824414493332,[(18,0x320118400c1066080701195001a082d011e8047300b9405c8206408508238282c110608410142)]),(1880332714518,[(17,0x1a00ac805e100f040d810ba103d021e808f402694044902a411520468824c280604830142)]),(66659457438744,[(18,0x34017900ba204d08228049300090214480e208510238604424220a1505088224c109a0615024c)]),(37452791820441,[(18,0x304058107c041d402a820f408a9400c90064415208189034442a2089102a86054281a0a0f014b)]),(94985677768090,[(10,0x340018102a802d0832821140489800c409618170a0c)]),(85580176990623,[(8,0xc106604330101440b9100c300e10510428)]),(15107716613283,[(8,0xd003d102e81133001940044406084b0303)]),(57250991977383,[(2,0x214190423)]),(28143893492009,[(4,0xa2034822e1405014c)]),(54156259951018,[(5,0x1404188854303214010445)]),(31485638916140,[(2,0x281010c0b)]),(63867390757297,[(3,0x5080e80591105)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47006358322562,[(25,0x1c009d0046203308198203c0465401a82134089a024500a66009208490224480e2201104688134302a1051050a8223c10aa06110140)]),(37425199092740,[(20,0xd0036401f08078206c084d400e8801408ca026500b26017280b9101c822e241111078823c242610430309)]),(1977041494279,[(21,0x1c004d005e40330411808ca024d009e6015240591044812e24110c048480c209e10490427821240c2204890140)]),(38834037369358,[(15,0x6400f100b8403c081d40328203408191004821e4081110488164110a0857024a)]),(22237891807252,[(17,0x1c00cc40560212a0034400a083d0212501724009105c810a208509058282c110608470142)]),(23865457119766,[(8,0xe003e402e501524038814c24120a070241)]),(12726680036503,[(3,0x6040a18090242)]),(75454745154584,[(3,0x510262047024c)]),(11064512753817,[(3,0x6041e4803110a)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73257198140546,[(21,0x1a008c405e10330407808ca8035202684134109a044c81122407110088234409a1815082b8285410aa06110140)]),(11140281832324,[(22,0x3400d9006c4036100f040d8109a803d400e8411408ca0164c01e4407208b89044441e18050a028484c208a0a130248)]),(83777738124038,[(19,0x68003200b8109c044d4012840d4104a0114902a480b22068820c281a12170822821140c1a048f014b)]),(10773168103687,[(15,0x7001320198208c046500a6601530049205c8822409712088480c109206110140)]),(3354807099533,[(19,0x7002f10178403a400d081a821140869804ca0224805220290214442a208b10298503c240608590428)]),(46187008888975,[(10,0x30119500ba085d00ae500f20878903441120845030a)]),(75008786712724,[(5,0x1c00c9405c82060a0b0142)]),(41462742929814,[(7,0x7001f20178206c0824a02a408d0241)]),(5104661009432,[(4,0xc805d20062047024c)]),(28656698798233,[(7,0x70017020f48059040c40aa1815082c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(54040254317955,[(16,0xe000640330209808aa20150116804b30099104c48322083102886014240e06170141)]),(81509009232900,[(19,0x6401b08078206a801d10028411408ca026500b260172203904544822220f10478813c280a10450421)]),(11358877312261,[(20,0xc1066042f01055008a4035102284154108a0144c016440b2085902044086180d0a0c84834142e0617024c)]),(100214576097798,[(16,0xc802e081b02138089a40250812820940229205490162083090884114108a048f014b)]),(89937971749127,[(12,0xe00264032901340499202c821a4097120884124109206110140)]),(100162278042126,[(19,0x7000720198407c081d0406810f22009043c81022415110488164282a12090825822140c2a060f024a)]),(74482284120084,[(14,0x380198209c04254006900f40479805c900222110c008282c110608470142)]),(71728133155733,[(7,0x6100a900f12068824420960a19014c)]),(38689738137753,[(6,0x32005240188124281a0a0f014a)]),(76626563474078,[(6,0x308175004a045c301608970141)]),(31130648320289,[(2,0x28049044c)]),(66677927301164,[(2,0x281012405)]),(90255672445361,[(2,0x284070444)]),(14897119601343,[(2,0x281170505)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(63376036824323,[(18,0x380018800c105e041290074402a022cc0265013220990434410612150502821140c2e04970141)]),(28732451099652,[(20,0xd0036401b100d8403c1036042688014208a04550132601722039045c4822220f104585014242610450421)]),(107530152026375,[(21,0x1c004d005e082301194802a10450126601530049405c90164411204b89044301212030824821240c2204890140)]),(15408926642954,[(21,0x1c005d001e4027080f8082a0835040a8111300494014880e4107204089054441a2085082b8283c109e060d024a)]),(27289567930894,[(14,0x320198805c081d02064401208690204483222090a0a84824209608850307)]),(40897362419216,[(8,0xe0036100b0115480aa106428320a0f0147)]),(35451516849043,[(8,0xc802e20130109410c88234301214150144)]),(13436135426580,[(11,0x7003304198201c04650826820f40849805ca02e08830142)]),(94239166831126,[(5,0x1900ba0404900e20930a01)]),(5086739185816,[(6,0x34017900ba400c30220891024c)]),(107821535998105,[(10,0x3800b8107c041d2016881124019040c812e220f0c0a)]),(94249199930531,[(2,0x2810b0c0b)]),(24308466998055,[(2,0x282012407)]),(84822014525742,[(2,0x310132402)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa623266417d7N1.H2 := by
  intro m hm
  change m ∈ ([3200, 1184, 1092, 2688, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified3200
  · exact verified1184
  · exact verified1092
  · exact verified2688
  · exact verified1282

end E19StarGroupa623266417d7N3

namespace E19StarGroupa623266417d7N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72345785704711,[(24,0xd005e2013080b8404c1066023290054404a104d01268053402498054c012480b22089025c301212030824821240c2204890140)]),(93611291577865,[(17,0x18401c103e041f01114802a08650222600124059022c412e1815090684124143208430249)]),(9011554655244,[(25,0x1a006c402e100304194806a1035041a8115404aa0235009a501124089106482222405110b88214281a120d08268211c0c1a048d0146)]),(74018812111374,[(20,0xc402e100f04158103a105504068103404191004821e4081120c8882440b2141509048412c110a060f024a)]),(28594822845071,[(11,0x6023301034408a015ca01e410f12068880c411214030448)]),(9561314581392,[(9,0x1a004c404d0832820f404b9802440aa14190507)]),(35451516849043,[(9,0x1880aa2004a0062417102386024282a10470144)]),(13436135426580,[(7,0x60416804f300b9405c82060a0b0441)]),(81433256931481,[(9,0x18083a402c9006441520818903440aa18150507)]),(6259969925790,[(2,0x34013044b)]),(94272553813155,[(3,0x6040e88170245)]),(4474031201191,[(2,0x2220d0c07)]),(89340632039850,[(2,0x290070445)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46867979189634,[(21,0x1c009d0046203308198203c0465401a8213404890224480e2201104688134282e1043050a8223c10aa08510308)]),(81405932639236,[(20,0xd0036401f08078206c084d400e8411408ca026500b26017280b9101c822e241111078823c409e14050821)]),(63538953822471,[(22,0x38009a00bc806608230119500aa104501268053300a98024a02e480b22089025c24061049042481844092204890140)]),(59743701383946,[(19,0x7001720138407a1055040a8111402294014901e4407208390204441a2085102482204109e060d024a)]),(100109686759565,[(12,0xc201d0422810d3002940144822208b10298503c24060891014a)]),(109203184200206,[(10,0x3100b8103a040c8802410f204084824110a0853024a)]),(88663874657808,[(9,0x18809a106502068047300a9402488120a0f024a)]),(57423068153876,[(6,0x3101524009040c28260a0b0142)]),(37064704803350,[(2,0x30217240a)]),(64115948728473,[(2,0x248031204)]),(12212233781545,[(2,0x320010507)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(28631521989636,[(20,0xd0036401f08078206c084d10028411408ca010cc02e4407208b89044441e204f0a028484c240e10430149)]),(31001179990790,[(22,0x340019005c084e0226840d4205a0825008a6001240a9202c881a18110a068485c208a0a17044a821140c1a048f014b)]),(28365320593671,[(23,0x700134017900cc1046023290054405a104500a6601530049202c88224097120886024240610490445821240c2204890140)]),(32038640431241,[(10,0x3080f8207c083d200a811124059022c302a0a030249)]),(96869601755788,[(12,0xc80160832880d4106a0454a016409112028502c141a088d0146)]),(65222719089166,[(15,0x6201708074101a040d00a6440120879020448322209102c822140c2a060f024a)]),(72575288479887,[(11,0x6023284174081a015ca01e481120878880c30220845030a)]),(84877827530256,[(12,0xe003620270115480aa1064c01220470a0c8414c141e04950147)]),(32666649893398,[(8,0xe003e100e5015240390454409608470241)]),(39114984268951,[(2,0x3100b0424)]),(110639930938392,[(6,0x310034801a204c442a20470c08)]),(55044974719129,[(8,0xe002e041e901928019040c442a18150507)]),(84516503589683,[(2,0x310132406)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(11140267676676,[(21,0x18403c1036042701155003a200508228119404ca0164a00a4407208b89044441e208f102785014242610430421)]),(45957506638087,[(21,0x1c004c1046021a84114049a014ca0124817240491044821a4097120888124301212030824821240c2204890140)]),(30121043266573,[(16,0xe005e2006900d4206a0845021a5011240291014810a2411110a8822c40a6140f0821)]),(47630533044750,[(18,0x308078103a080d0206440120879020448322209104788164282a12090825822140c2a060f024a)]),(107759660044943,[(12,0xc040d402e8811420ba085d00ae500f24019023c11220845030a)]),(66538072957201,[(17,0x18209c0455082682174087a021ca006410b12098881440ae1803082182834111a08490249)]),(71734574033813,[(10,0x380098804c2016020e900f22019043481260a190446)]),(32666649893014,[(8,0xe003e102f0209408092054280608470142)]),(82670207443097,[(11,0x70017040d8107a802520164415104486054281a0a0f014a)]),(70996944506267,[(5,0x1880ca201d010208490140)]),(6259969925790,[(3,0x6102ea0050246)]),(6346695844255,[(7,0x7002f100f5005a0154142606130244)]),(53623372087598,[(2,0x290170244)]),(46275207334321,[(4,0xa401d102a06010242)]),(45880263689784,[(2,0x290170425)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa623266417d7N1.H3 := by
  intro m hm
  change m ∈ ([3328, 1216, 1284, 2816] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified1216
  · exact verified1284
  · exact verified2816

end E19StarGroupa623266417d7N4

namespace E19StarGroupa623266417d7N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1072 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49205306080642,[(26,0x38013a008c2066080f01195006a20550226809130049205482124089120388804411a204d0c0a8505c28221211082882854111e08550140)]),(46324639634436,[(21,0x1a006c803e100f040d8109a801d10028119404ca0164c02e4407208b89044441e208f102185014242610430445)]),(1977041527047,[(15,0x700134017900cc0465021a8053300a9202c882240970c048480c141608490244)]),(65222719089166,[(17,0x18805c201e040e88174081a020c8802410f2040890644412208f102c8412c142e0885024a)]),(5651250208272,[(15,0x6801310138402c04354016901540489802ca012440920448812c141e04950148)]),(22254374373908,[(4,0xc4055009e08470145)]),(23870556871190,[(9,0x1c007c805e081a8101402594054412608470241)]),(100687610258583,[(2,0x302050424)]),(19860605776025,[(9,0x18107a402ca0064803208189034442a20890c0a)]),(50603577118106,[(3,0x640269011014a)]),(92073530492067,[(4,0xc403c902e18150245)]),(10551707246889,[(5,0x18203a4034113208430243)]),(71747909125034,[(2,0x250070445)]),(99803146559558,[(2,0x28801280c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1072 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1072] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1072]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 1072]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 1072] tree1072 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(63916839965572,[(22,0x3400d9006c4036101b08078206c0835400e8411408ca022d00b2600f22039045c48221405090984114108604910145)]),(54753599660295,[(22,0x38009a00bc806608230119500aa104501268053300a9802490164411204b89044300a12030824821240c2204890140)]),(73723551262861,[(21,0x1c00bd0016202f08078088a400d081a810d300994044900a4405204289044442a208b10298503c2406088b042c)]),(74018812111374,[(18,0x320078805c201e040e900b4081a020c821e408111048823c40b2180b0825822140c2a060f024a)]),(111203829538320,[(8,0xc0435401690154048a011ca01204950148)]),(39824414493204,[(7,0x7003304198201a013ca02e41030441)]),(97537835932182,[(8,0xe003e402f040d402594054822a20930241)]),(58980714222616,[(3,0x6082e90031023)]),(38002410836121,[(8,0xe0016040a500324018815420b2060d014b)]),(7024746466714,[(4,0xa802d00a22205044a)]),(30494672227744,[(2,0x30415110b)]),(30862712912679,[(2,0x250191206)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2344172033028,[(23,0x6801b200d8806c201e081b02134208a04650116805940239805c880e411712088823c409e20470a028484c208a08430145)]),(107016384194053,[(22,0x3400b9001c0415201a8811420aa0144c016500d24049102c821640811021860342832120d082a8285c10920617014a)]),(72345785704711,[(18,0x38009a00bc8066082301194802a043501268053300a9202c88224097102786024240604890140)]),(100407091177998,[(19,0x6400f100b8403c081d0206808322009043c8102241910478814c282a12090825822140c2a060f024a)]),(61736716700563,[(8,0xe00261016900928018905c411a14150823)]),(101397065648660,[(16,0xe006700071015820cc100e043301194084a023d009e501720818900c141608830420)]),(89841254545942,[(6,0x3800f810b94054902a20930241)]),(108440623518744,[(12,0xd005e022e9003420898004480e20850c08828441126084d024c)]),(19826245972121,[(4,0xe002e041e900b0c0a)]),(74475179281824,[(2,0x380150300)]),(92049908260003,[(3,0x6201e48171205)]),(39658428629284,[(5,0x18804c081d100220910248)]),(30312822885159,[(2,0x2880f1206)]),(13081607655498,[(2,0x3040b440b)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82053291195778,[(22,0x38013a00cd0046080f01195006a084d02268091402990224480e2201104688134302a0a1504478215410a206110140)]),(54570705916932,[(18,0x3200d8403c084d400e88014208a046501328059300b904544822220f10478484c208a08430309)]),(81141878694151,[(20,0xe0026802f20198208c046508228093402998054c012480b204b890443012120308248213c0c2204890140)]),(29812458564110,[(20,0xc80662017080f8103a080d02068083240b9043c8102241511048823c40b2181709048412c110a08570307)]),(32039126621712,[(14,0x340098809c2016022aa00b480ba4055082e600b20448812c20a60a0f024a)]),(100073177598225,[(12,0xc104d401e8413410ba043cc03248112085888143006088d0249)]),(3565394428819,[(4,0xc4056101641030144)]),(56877615595540,[(15,0x7003310158201c0425201e880124009040c810a241110288220c108e06130142)]),(32666649893398,[(2,0x3800f0241)]),(49685391286425,[(7,0x70017200581079040c20b20a0f024a)]),(59399667006874,[(7,0x6402710018100a4045009e22051045)]),(19867219296548,[(3,0x6801e88010248)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(11684547018114,[(25,0x1c009d006680230407808ca8035202684134109a044d012280532082902244402208d102686054282e0a1504478215410a206110140)]),(19386602263556,[(20,0xd0036401b100d8403c10360426a0195003a200508228119404ca0164822e220f10478813c242610450421)]),(10773193269511,[(22,0x38009a00bc8066082301194209a080d0126805328029202c90124097102486024280a12030824821240c2204890140)]),(44268465101452,[(11,0x6400aa00d4805a0454a0222217104286004111e08470247)]),(12391418290317,[(14,0x38017880bc201d201a8211408694044900a4085110a8822c40a6140f0248)]),(29488591538702,[(12,0xc402e100f02074401904348102141509048413c110a060f0242)]),(67223498710544,[(5,0x188099402420a60a0f024a)]),(91277084576017,[(2,0x2a00f2408)]),(30982586775572,[(5,0x1880ac2066021288010142)]),(98637347574294,[(3,0x6042e5015240a)]),(83439105348759,[(2,0x320050504)]),(90366788849817,[(5,0x1c005c083d20161815082c)]),(72643777462564,[(2,0x288012807)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 530, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 530, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 530, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa623266417d7N1.H4 := by
  intro m hm
  change m ∈ ([1072, 1104, 1296, 672, 800] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified1072
  · exact verified1104
  · exact verified1296
  · exact verified672
  · exact verified800

end E19StarGroupa623266417d7N5

private theorem E19StarGroupa623266417d7N1.checked : E19StarGroupa623266417d7N0.H1 := E19StarGroupa623266417d7N1.main E19StarGroupa623266417d7N2.checked E19StarGroupa623266417d7N3.checked E19StarGroupa623266417d7N4.checked E19StarGroupa623266417d7N5.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupa623266417d7N6

private def H1 : Prop := ∀ m ∈ [3088, 1184, 800, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 592] ++ [m])

private def H2 : Prop := ∀ m ∈ [3104, 1312, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 592] ++ [m])

private def H3 : Prop := ∀ m ∈ [3200, 2688, 3136], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 592] ++ [m])

private def H4 : Prop := ∀ m ∈ [3328, 2816, 672, 3080], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 592] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 800, 1184, 1216, 1296, 1312, 2688, 2816, 3080, 3088, 3104, 3136, 3200, 3328] : List Nat).all (fun m => (([3088, 1184, 800, 1296] : List Nat).contains m || (([3104, 1312, 1216] : List Nat).contains m || (([3200, 2688, 3136] : List Nat).contains m || ([3328, 2816, 672, 3080] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupa623266417d7N0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([592] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 328, 592] [672, 800, 1184, 1216, 1296, 1312, 2688, 2816, 3080, 3088, 3104, 3136, 3200, 3328] [800, 0, 800, 800, 0, 8, 8, 8, 8, 8, 8, 808, 808, 0, 0, 808, 808, 0, 0, 384, 1568, 480, 1666, 1568, 484, 400, 496, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupa623266417d7N6

namespace E19StarGroupa623266417d7N7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(71866396778752,[(19,0x6202b0417808aa803d10268083402b9804488224111204b90104440e180d090b8220c091202830120)]),(20075004992516,[(22,0x3400d9006c4036101b08078206a801d10028411408ca022d00b2601722089101c822e208f09098411c108606130145)]),(29878750586373,[(18,0x340059001c4016020aa0114806a2045082a805122059041c81162217102185064112a06170129)]),(65117495263624,[(15,0x6400b01115006a40351006810d402494004812a22151022850041086048f0149)]),(2392776356877,[(18,0x340059009c400e100e900d4206a0424a0224085202289044442a209310298503c10b2028b012c)]),(102415030327822,[(11,0x6082a84154081a020c821a4081120a881642412104b0442)]),(84680004229905,[(13,0x1900bc0455401e840f40879405c809222190c0184124110e06050249)]),(108877693357466,[(13,0x1a001c0425202288114048a013cc0065017120c8822c40961817024a)]),(31044469984672,[(3,0x5011a60030a07)]),(80890651410724,[(2,0x304032807)]),(73223853252905,[(4,0xc2006080e900d0243)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47006324768130,[(23,0x700274011880cc2066080f0119440aa084d022680914029980248212408920218901c4402208d0c0a84144111e06110140)]),(35888262906371,[(16,0xe000620030417808aa20150116804b30099401c88264051104188144240e0617024b)]),(37433117940740,[(20,0xd0036401f080d8403c1036041aa0074400a046501328059300b9405c88224407208b8903c240a10430309)]),(91451425859077,[(15,0x6800b20038802c041510128211220590204442e2095102186024112a0257012a)]),(40841976519182,[(17,0x19003c401e100ea0194101a040d01064401208690204482a208f102c8482c110a08570307)]),(37401006426385,[(18,0x38015a00ac805e102b0413810ac0455401e8217408598064a02e410b11028600c110e084d0249)]),(37631849316884,[(15,0x7003308018201a800d011e6011280a9040c808e241110288211c090a02850125)]),(18368972722710,[(5,0x1900bc085c811a40551042)]),(11751707451545,[(5,0x19002a083ca0324415014b)]),(65996736740762,[(2,0x21053024a)]),(59478885573278,[(4,0xc081d020a20490128)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10035246022018,[(22,0x38013a00cd0046080f01195009a404d102a84134109a044d01228053204488804411a18150a0b8223c10a206110140)]),(71072618218883,[(21,0x1c000d0056400310018200c0826022a88054045a012ca00e410d204a9014c4106205509038185c092a02890124)]),(20075139208196,[(23,0x6801b200d8806c2036100f040d8106a8065400e88014208a04650132805928039045c810e208f090384114108606130143)]),(65065294800389,[(15,0x6800b20038802c04154022900d420aa084481024053110b8810c28320257012a)]),(59251961189130,[(15,0x7001740079009c203e020aa00b410694014820e2049082b82204109e04950122)]),(27083451476494,[(10,0x3100b8403c081d0206410d102c8505424120897024a)]),(68494809015824,[(8,0xc2015202a8117280490154442a10530127)]),(90178017415441,[(5,0x1900b9042c440a18030249)]),(82504277709586,[(5,0x18105a404c82164051044b)]),(90916544651417,[(4,0xc083c408218150120)]),(108446788911650,[(2,0x240530c07)]),(101968999943331,[(2,0x290150245)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2482818948100,[(20,0xd0036401b100d8406c201e081b020d4803a10450232808740239805c88224407208b8821c408e08430309)]),(47642756294149,[(15,0x6800b20038102c0415201a8811420aa01448816410b204089064283206170129)]),(99149782823949,[(15,0x6200708074806a2045081a8109300994044810a404512078824c281e0859012c)]),(102399989557774,[(17,0x19003c402e100f02074081a020c8802410f120a8814c282a12090825822140c1e04950129)]),(31904530286865,[(17,0x1900cc805e082701154407a103d021e6011280b9042c810e18030446821240c0a04930124)]),(66684519023507,[(9,0x1c004a0124c02e500322049040c482e18150122)]),(20375999160473,[(7,0x70017020f280191054812e18150306)]),(13220181759386,[(11,0x6800720138084a40450122804f20278605c112a0619024a)]),(72276156026272,[(6,0x38015820a9010c112608450240)]),(35816297193789,[(2,0x30201202a)])] [(0,[(23,0x0)]),(808,[]),(0,[(20,0x0)]),(0,[(22,0x328000000)]),(0,[(20,0x328)]),(0,[(21,0x328328)]),(808,[]),(808,[]),(0,[(16,0x328000328000000000328328328328000000000000328328)]),(0,[(18,0x328328)]),(808,[]),(808,[]),(808,[]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x328328)]),(0,[(11,0x328328328)]),(0,[(11,0x328328328)]),(0,[(12,0x328000328328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[]),(0,[]),(0,[]),(0,[]),(808,[]),(808,[]),(0,[]),(808,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa623266417d7N6.H1 := by
  intro m hm
  change m ∈ ([3088, 1184, 800, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified1184
  · exact verified800
  · exact verified1296

end E19StarGroupa623266417d7N7

namespace E19StarGroupa623266417d7N8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47007532726274,[(21,0x1a008c405e10330119440aa08050122600920849022480862407110088234302a1417082b84144111e06010247)]),(71072634995203,[(15,0x6200301154402a08250116804b30099401c88264051104188144240e06170241)]),(20073125942276,[(21,0x1a006c8036201b080d8403c0835400e8801408ca026500b2601722089101c822e208f090984114108606130123)]),(47470936630789,[(20,0xd0016400708098082a8045201a82114083a01448832410720458885c40861419044a8185c092a0257012a)]),(40827346791694,[(17,0x19003c402e100f02078086a040c8802410d20408905440b2141509048412c110a02890124)]),(31904528321297,[(20,0xd0046403320178102c0455401e880d410ba042cc032501722089021c44321803044382124092602850122)]),(37625409192596,[(9,0x18400a800ca02a4047120888144302a08470142)]),(11751707451801,[(8,0xc8016041e900b408a9010c48122089014b)]),(574513031323,[(5,0x140248904c280608490140)]),(1725814210852,[(2,0x290190425)]),(83639145225127,[(2,0x280490c07)]),(46835574386985,[(2,0x2900d3004)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 3104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 3104] tree3104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(703890817539,[(16,0xc4006082f01154402a08250116804b30099401c88264051104188144240e0617024b)]),(37666385728516,[(24,0xd0036401b100d8406c201e081b020d4400a081d01328047300b91044880e411711038823c408e1405090984114108606130123)]),(94749983286789,[(20,0xd0016400710058082a20450422810740289102c820e4081110b8810c301a14190906822540c2e0257012a)]),(46476303903757,[(17,0x1c00bd0016100e900d40849804ca0224405204290114442a209310298503c11160859012c)]),(23235152357902,[(9,0x19003c201e040e810320879020420960885024a)]),(23803565015955,[(18,0x380099005c4056101690094024940548806410310468811c302a141509028411c0c1e028d0144)]),(11237133500948,[(14,0x38019820cc046510028109404798044812e40470c0a8220c090a02850125)]),(3161870901401,[(8,0xc8016041f010548059400c80821815082c)]),(65986002998682,[(4,0xd000d202e2205024a)]),(6879626437278,[(2,0x340170141)]),(31681343953185,[(2,0x30417480a)]),(2441086307491,[(2,0x208590245)]),(5208020192683,[(3,0x6022a084b0143)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108440059919746,[(21,0x1c009d0046080f01195009a104d042681134048a014c81124043120388804411a141708218223c10a206110120)]),(97460897285507,[(22,0x380018800c205604130115408aa022d0096601328039104c821a4051104188144240e1051044a821440c2e02890124)]),(81407140600836,[(20,0xd0036401f080d8403c1036041aa0074208a046501328059300b9405c88224407208b89044240a10430309)]),(21082682729989,[(11,0x6800b2003420aa084488164081110b8810c28320881012a)]),(63642110050567,[(18,0x38009a00bc1045402684114101a044d00a66009204b9015c48221411090181244091202810124)]),(111211123350030,[(8,0xc801e200f0807410190434810224150429)]),(88835673400848,[(10,0x310138402c04350832821728048885428321053024a)]),(23107355166993,[(9,0x1900bc4055401e410b2024888142826084d0249)]),(55217602576916,[(2,0x304031028)]),(35961183420950,[(8,0xd0056402f021720468500c109604830142)]),(1254140239000,[(2,0x22047024c)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa623266417d7N6.H2 := by
  intro m hm
  change m ∈ ([3104, 1312, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3104
  · exact verified1312
  · exact verified1216

end E19StarGroupa623266417d7N8

namespace E19StarGroupa623266417d7N9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(97460930839043,[(15,0x6021a88054104a022d0096601328039104c821a4053104188144240e0617024b)]),(37577148445709,[(19,0x6800b20138403a103504228059280891014810a4045120888854412620530a078416410b2028b012c)]),(93599609952782,[(15,0x6400f0807500ca080d010a4401208690204482a205909048412c110a060f024a)]),(31904528190225,[(22,0x320178209c0816022aa00f4406a103d042e810f300c9405c82164087110c8600c20920897042481814092602850122)]),(2447486894612,[(14,0x304038105c04650212808f280a8904440a21815090a8480c110208470125)]),(776811332118,[(16,0xd0056100f040d810ba804d101e840f4087a023d009a4115202a8904c280612090241)]),(38139986518169,[(8,0xc083e020a8115220a88224303218150a06)]),(92374278919578,[(10,0x34003820ca013cc006404f10458605c28320895030c)]),(89686744432932,[(2,0x281132201)]),(54155672748970,[(2,0x28083110a)]),(66527270473131,[(2,0x308033007)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(53480415396355,[(17,0x1c000c8066082f0115440aa08250116804b30099104c80a22083102886014240e0617024b)]),(11038396423172,[(20,0xc803e101b08078206c0835400e88014208a046501328059300b91044880e411512088823c240a10470309)]),(12286589707781,[(20,0xc2056042f01055008a4035102284154108a01448816411520408885c40861419090b822540c2e0257012a)]),(98565308656134,[(18,0x3200b8206c084e022690094204a0825008a440d20458820c302210450445821140c1a048f014b)]),(102395702974990,[(14,0x380039003c201d0406808520869020480a6241510478505420960885024a)]),(31904530286865,[(16,0xe003e402f04135007a043d010e601920858881430061205082482234109204930124)]),(111106512001810,[(16,0xc08060212a0134809a204d081a6007208590144480e220110438503410960281012c)]),(29206452248729,[(4,0xe002c48121815014b)]),(32689445080224,[(2,0x220570143)]),(31681343658273,[(4,0xc2025021640830148)]),(54502372344100,[(2,0x281131026)]),(38039481364777,[(3,0x5021640570a02)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(24385218988673,[(16,0xd000e401304078107a8025201a810d40269400c880e410310428814c112a08530243)]),(88664837816835,[(15,0x6200304174104a022d0096601328039104c821a4053104188144240e0617024b)]),(81647656147972,[(21,0x1a006c8036200b040d8106a801d200a8411408ca026500b2601722089045c411e180709028411c110e08430309)]),(11188869379085,[(19,0x6800b2013880ba4035081a8211408494044880a4085202289044442a209310298503c10b2028b012c)]),(49638472194574,[(14,0x304158087a10550406808322009043481022415102c84824209608850307)]),(111936121447312,[(13,0x18086a802d202a8097402398024a0124089202a8885420a60619024a)]),(23107353070353,[(15,0x60827010b5007a085d009260192085901244432180308248221c092602850122)]),(24230069130002,[(12,0xc082e0212a0134045a014cc00e410b204890144281a08970425)]),(48620138548628,[(4,0xa023c810a18150125)]),(29343893495961,[(6,0x3020f80829400c481220890c0a)]),(109427449189786,[(4,0xa013c4832204b0c0b)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa623266417d7N6.H3 := by
  intro m hm
  change m ∈ ([3200, 2688, 3136] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3200
  · exact verified2688
  · exact verified3136

end E19StarGroupa623266417d7N9

namespace E19StarGroupa623266417d7N10

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(18296093639171,[(17,0x18800c105e022a88154104a022d0096601328039104c821a4053104188144240e0617024b)]),(56267029652997,[(20,0xd0016200b01054408a1065082a82114083a014488164107204589064442e20430a0c822540c2e0257012a)]),(76026742872590,[(16,0xc201e082a84154101a040d01064401208790204482a208f102c84824209608850307)]),(28594286039695,[(22,0x340038401c105602328415410ba022500ae500f20879023c808a4043120a8880c411214150a018484c112208450421)]),(58287433337105,[(22,0x30413808aa203d081e82174087a0124c03250172085902448092241711028815c300610490443821340c0a04930124)]),(41498830799763,[(18,0x310158400a2005081e500322049040c482e208d10238605430121415082382124051a02890122)]),(5739587715732,[(6,0x304038084a010cc02240470142)]),(82326607437977,[(17,0x18107c041520168115404a9400c882a4103204b89024411218150a0c841640c1a02970120)]),(39608460826010,[(15,0x6800704198109a40450832809140279800c809e220510258605c20a60895024a)]),(1930649707166,[(6,0x34013840b9804c282e048d0141)]),(10669145164576,[(2,0x244010422)]),(38062609695650,[(3,0x6101a900f1108)]),(90424321836195,[(3,0x6040e88130425)]),(108408225542441,[(2,0x2900d0421)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(85992229883393,[(15,0x6102b04078107a4035010a804d28019101c8206241910428412c110a08530243)]),(38766702664708,[(21,0x18806c201e081b0213808aa801d10028411408ca026500b2500522089101c822e4043104784814208e08430309)]),(91453573867013,[(17,0x18802c04154022900d4408a10550422805122059020480a622171021850640c2e0257012a)]),(47438017964550,[(16,0xc1036042701134804a10250412804528088820c3022121708228222c108a048f014b)]),(29571287462925,[(12,0xe005e20065011220290214808a2411110a8822c40a6140f012c)]),(49638472194574,[(14,0x310078403a080d0206808320869020480a62415102c84824209608850307)]),(107759123239567,[(14,0x308038081a805d1022808920879023c482a22030a0a8500c112208450421)]),(6915614726288,[(15,0x620270805820ca040d012e4103202a89064442a1419082981264092a028f0127)]),(67087820278033,[(14,0x304134407a043c8826410b20248904c440a20570c018221c0c0a04930124)]),(20600840360853,[(8,0xe00248806410d090c84134111a08450148)]),(82533302837401,[(9,0x1c005c1016041ea009204b8605428321059014b)]),(92385018958490,[(4,0xa802d01221817024a)]),(45853559196448,[(2,0x220510144)]),(37031817544098,[(2,0x3020b1028)]),(29185389304105,[(2,0x3800d0243)]),(63964149156524,[(2,0x288030147)]),(101318491214643,[(2,0x380190305)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82053257641346,[(21,0x1c009d006680230407808ca804d102a82134089a024500a6408920218901c4402208d0c0a8223c10a206110140)]),(35888229351939,[(20,0xe0006802b1001820ac0455102a82094045a012cc026410d204a90144410620510c028481c0c2e0497024a)]),(55259511297028,[(21,0x19006c2036100f020d5003a200508228119404ca0164c02e411520438903c411e1213090384114108606130143)]),(12458387482117,[(15,0x6800b20038802c0415201a88114208a0844c016410b20408885c40860617012a)]),(32045883496974,[(13,0x19003c402e100e8203408190434482a20590c0b8482420960885042b)]),(102272192366865,[(16,0xc805e082701155007a103d021e6019202489064440a180308248221c109a04930124)]),(31941775334162,[(11,0x6201f020b5009a404d0116405110438225c10960281012c)]),(57200643718554,[(7,0x680069011120c8812c209e0495014a)]),(111854263930272,[(2,0x380150828)]),(31680538351905,[(2,0x302170244)]),(38077773611554,[(3,0x6101a40531108)]),(92435238247335,[(5,0x1c002c0804408e180f0123)]),(79870574480044,[(4,0xc20552006048f0126)]),(93253035374894,[(2,0x30409480b)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72069025661443,[(19,0x680271001820ba20150412808b40259804ca0264415202888824413220510a03848540c2e04970141)]),(2481199944708,[(21,0x19006c4016101b08078106a803d400e90054208a026500b2600f22089101c411e1405090984114108606130123)]),(6788360644101,[(20,0xd0016400710055001a4035102284154108a0144a01a440b20408885c2832120d0826822540c2e0257012a)]),(4172915149449,[(15,0x6402b08038207c0865200a821930009104c812e20970c0a8210c09260299012a)]),(19984962401293,[(14,0x320138801c201d201a840d280890214808a2411110a8814c10b2028b012c)]),(23250193127950,[(9,0x1820aa105504068083120a881642412104b0442)]),(40699539114769,[(17,0x1900bc104e040aa00f4406a103cc032501720248886430061049044381814092602850122)]),(46421572850196,[(3,0x5011e20510c0a)]),(111810221982230,[(5,0x1a00aa203d009a50111209)]),(90779103404185,[(3,0x6041e24090c0a)]),(109966470206490,[(3,0x68006804f0c0b)]),(2034936881822,[(2,0x340170428)]),(10521907233060,[(2,0x302091026)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 592, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 592, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 592, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupa623266417d7N6.H4 := by
  intro m hm
  change m ∈ ([3328, 2816, 672, 3080] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified2816
  · exact verified672
  · exact verified3080

end E19StarGroupa623266417d7N10

private theorem E19StarGroupa623266417d7N6.checked : E19StarGroupa623266417d7N0.H2 := E19StarGroupa623266417d7N6.main E19StarGroupa623266417d7N7.checked E19StarGroupa623266417d7N8.checked E19StarGroupa623266417d7N9.checked E19StarGroupa623266417d7N10.checked

private theorem E19StarGroupa623266417d7N0.checked : E19InsideTwelveTwoGroup97fcad8f15baN0.H3 := E19StarGroupa623266417d7N0.main E19StarGroupa623266417d7N1.checked E19StarGroupa623266417d7N6.checked

private theorem checked : E19InsideTwelveTwoGroup97fcad8f15baN0.H3 := E19StarGroupa623266417d7N0.checked

end E19InsideTwelveTwoGroup97fcad8f15baN7

namespace E19InsideTwelveTwoGroup97fcad8f15baN8

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup99a8928edfb6N0

private def H1 : Prop := ∀ m ∈ [580], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

private def H2 : Prop := ∀ m ∈ [578], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 328] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([580, 578] : List Nat).all (fun m => (([580] : List Nat).contains m || ([578] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19InsideTwelveTwoGroup97fcad8f15baN0.H4 := by
  intro h1 h2
  intro m hm
  change m ∈ ([580, 578] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19StarGroup99a8928edfb6N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup99a8928edfb6N1

private def H1 : Prop := ∀ m ∈ [3088, 1184, 672, 800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1296, 1104, 2688, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [2576, 3328, 2816, 3080, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [3200, 784, 1312, 2568, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 770, 784, 800, 1104, 1184, 1216, 1282, 1296, 1312, 2568, 2576, 2688, 2816, 3080, 3088, 3200, 3328] : List Nat).all (fun m => (([3088, 1184, 672, 800] : List Nat).contains m || (([1296, 1104, 2688, 1216] : List Nat).contains m || (([2576, 3328, 2816, 3080, 1282] : List Nat).contains m || ([3200, 784, 1312, 2568, 770] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup99a8928edfb6N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([580] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 328, 580] [672, 770, 784, 800, 1104, 1184, 1216, 1282, 1296, 1312, 2568, 2576, 2688, 2816, 3080, 3088, 3200, 3328] [800, 800, 0, 0, 0, 0, 8, 8, 8, 8, 8, 0, 808, 808, 0, 0, 0, 808, 0, 0, 384, 384, 1568, 480, 1666, 1568, 484, 0, 0, 1746, 0, 0, 0, 0, 1746, 1746, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup99a8928edfb6N1

namespace E19StarGroup99a8928edfb6N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47419270412290,[(24,0xd0026202f08198203c0465401a9013440aa044d0126809140299101c84022407110086054282e1057050a821440c0204870121)]),(21724213713924,[(19,0x6801b200d8806c201e081aa0074208a046501168059300b9101c822e180509098411c108606130145)]),(31046981690885,[(16,0xd0016400710058082a4035082a600b22059041c442e20430c0685064142e06170129)]),(100216007072270,[(15,0x6800320078803c201e082a84154081a020c88024201120a8823c40b212090825)]),(79422964259601,[(18,0x32019900bc400e022a880d4207a025d0092501720859012430061203050681814092602850122)]),(37424208794386,[(10,0x308158205a804d2026410b20288901c4402140d0140)]),(79733044391960,[(17,0x18408c105e021ea0094801a202502128049300894004410a2047050a821340c2a04990128)]),(109977205017114,[(9,0x140499405c8226241911028822c409618170142)]),(58831584404126,[(2,0x220890a0b)]),(84665225330726,[(3,0x5022a40491047)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38621959281155,[(18,0x31007820bc0806022a88054086a022d0096601328099104c84124051104188144242a04970141)]),(65462284227588,[(20,0xd0036401f08078206c084d400e8119404ca0164c02e501722089101c822e24110c028484c208606130123)]),(92619656963589,[(18,0x340059001c4016020a88094108a0144c016440b20858885c412a20430c048285c0c2e0257012a)]),(79394008301832,[(19,0x7001b40159008c103e0222a005440aa041cc00a4415210b90154481e221510248282c1086060f0247)]),(369871926285,[(17,0x1c00bd0016200708074108a022ca022420520228904441162053090a8216409160295012c)]),(38642953263630,[(8,0xc401e100ea019410190824482a208f0825)]),(3857598012944,[(16,0xc2016021aa015440aa0855012e5013210490154442a181309078414c142a04950127)]),(35442501470481,[(9,0x1c00ac104d042e410b202488814300608490249)]),(19494219202708,[(2,0x380190823)]),(65996736811546,[(5,0x19009a802c820610530142)]),(29952338862495,[(2,0x302130428)]),(9587878268067,[(2,0x218150143)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38637008421379,[(21,0x1c000d000620030417820ac0455102a82094045a012cc026411520288820c40a21805090a8185c092e04950141)]),(56908720018436,[(20,0xc8036100f02135007a801d08228119404ca0164c02e4207208a8903c300a1213090384114108606130143)]),(13454820091397,[(17,0x1a002c800e200b01054806a10450422805130059042c442e20951021860340c320257012a)]),(12873563126024,[(20,0xe0036802b20118207c0445400a900d440aa103d009a6005210b90154481e2215102484804141608430249)]),(29846860241422,[(10,0x3100b8403a080d02064209120a8823c40b2104b042b)]),(30546524841488,[(13,0x1a004c404e100b010d480aa040d012e4055110a8414c142a04950127)]),(41249297123601,[(8,0xc104d401e810f20858906420ae0a0d0124)]),(84703301063186,[(9,0x18807c082d402688132084901444402048d012c)]),(54667854921876,[(5,0x1c00cc2005201e028b0125)]),(30470067737110,[(3,0x6042e90111049)]),(49135635472537,[(4,0xe002c411210590507)]),(62199722806299,[(2,0x288070821)]),(91627934949791,[(2,0x302131025)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73806331369987,[(20,0xd0056400310078200c0806022a88054104a022d0096501321049045480a62083102a84854092e04950141)]),(54159940948996,[(21,0x19007c4036100f02135007a801d08228119404ca0164a00e4207208b8823c280a1213090384114108606130143)]),(83823564989957,[(18,0x340059001c4016020aa0114806a10550422805120858885c4086180d0a0c8285c0c2e0257012a)]),(72195600039176,[(16,0xe0036081f01115006a4035101a810d28009085c822a2215102285054240208430247)]),(55953426305802,[(15,0x7001740078407c04154016820d28019081c80ae208510248415c109e04950122)]),(64880493354512,[(19,0x6801308058206a405508328103404b9404c84124055110a8604c2832120f08298283c092a028f0127)]),(88219059374353,[(3,0x4809222050302)]),(46220393566994,[(5,0x18105a404d10264051012c)]),(38174576459924,[(2,0x288010309)]),(80896484484503,[(2,0x220990123)]),(93115567906969,[(7,0x70017020f480588224302a0a0f0306)]),(70995874024475,[(2,0x288070821)]),(92621416107424,[(2,0x380150144)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup99a8928edfb6N1.H1 := by
  intro m hm
  change m ∈ ([3088, 1184, 672, 800] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified1184
  · exact verified672
  · exact verified800

end E19StarGroup99a8928edfb6N2

namespace E19StarGroup99a8928edfb6N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65010785375618,[(22,0x38013a008c2066080f01194809a2055022680934048a014c880e4201120386054282e1217042881844090e02810121)]),(110211839862277,[(17,0x1a002c800e040b01054806a105500a2600b22059042c412a20430c0685064142e06170129)]),(100817263148296,[(17,0x1c006c8016081f01114401a103d009a6015280090854822a240f102284804140608430249)]),(100200974690830,[(16,0xc801e201708078103a040d01064401210489054411e205309048412c0c1e04950129)]),(26647490316561,[(16,0xd005640330413808aa205d081e809730089405c821610490506821240c0a02970124)]),(67234274837395,[(20,0xe0026401710158804c202d2012841940249805ca006410320238905c411a20470a0a84854208e0a050142)]),(98648320133268,[(5,0x1880ac08651002808f280a)]),(13220181793306,[(3,0x5021250170509)]),(9368485681436,[(6,0x302014402a041cc016208b042b)]),(38198634660255,[(10,0x3100f820cc084e02028815404a9010c300e08510244)]),(75029204897184,[(5,0x1820aa042c808620850300)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47418599390338,[(21,0x1a008c405e10330407808ca8035202684134089a0244880e4201120388804302a1057042881844090e02810121)]),(108990703458819,[(19,0x7002b1007840ac105e04030115408aa022d0096601328099104c84124051104188144242a04970141)]),(48112492813316,[(19,0x6801b200d8806c201e041aa0074208a046501328059300b9101c822e180509028411c108606130245)]),(48639184512517,[(17,0x1a005c800e100b01055008a4035082a810740289802c820e2217102186034283206170129)]),(61784600642824,[(11,0x7001b20058207a0134842e4115120788854280208430149)]),(47439448939022,[(4,0x89054411e12090825)]),(109711361943056,[(8,0xc043501225009202a888542832120f0127)]),(40699541309713,[(10,0x32019900ba803d082650172024888143006084d0302)]),(55016487113490,[(5,0x18105a404c80a224070a06)]),(67784064205715,[(7,0x700125003120786054242a10470122)]),(55679964535960,[(6,0x28411208788214300606150128)]),(40202105399449,[(5,0x1c002d0015201620890306)]),(45909761432490,[(3,0x4411a14070424)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(109005752599043,[(18,0x38001820bc0435102a82094045a012cc0264413210490144410620510c02848540c2e04970141)]),(12687605144580,[(19,0x6401f08078206c084d401ea0074208a046501328059300b91044880e4115120886014240a10470309)]),(13454820812293,[(19,0x6102b02178082a8045201a84154108a0144c016440b20858885c4086180d0a0c8285c0c2e0257012a)]),(99647556528646,[(14,0x3200b8206c084e022690094204a08250232411910418412c108a048f014b)]),(100196679719438,[(12,0xe000e400f08074101a021484124053120a8823c282a104b024a)]),(3857598012944,[(13,0x19005a405508328103404b90824808e22150a0c8411c142a04950127)]),(6064924936465,[(16,0xe003e402f04135007a203c8216404911028505c240a10490506821340c0a04930124)]),(111091479466514,[(14,0x302015009a404d1026808b22059084480a224070a068215c10960281012c)]),(102339199467795,[(6,0x3080b8084a0424481e20470144)]),(72260041195668,[(2,0x224110505)]),(49727161084821,[(4,0x9805c412e0a190422)]),(49135098601625,[(2,0x220890120)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44120102255746,[(21,0x1c00cd0046202f08198203c0465402684134089a0244880e404312038823440a2105708288285410a206110243)]),(100194610436611,[(22,0x380158803c2056082f0201808aa0825022a808b40259804ca026441321049014441062051090a8414410a204970141)]),(83056349322244,[(18,0x3400d9007c201e081b02135003a104502328099402c9805ca02e4407208b89044240a10430309)]),(22250913834501,[(17,0x1a002c800e020aa011420aa084500a2600b22059042c442e20430a0c8285c0c2e0257012a)]),(38842412374666,[(9,0x1a003c804e101e810b28018213c0c2a04950122)]),(96811218973709,[(16,0xd001620070807820ba1035021250052102901144822208b0a078285410b20295012c)]),(109012100094478,[(4,0xc801d04064209120a)]),(92119175833104,[(12,0xc404e100b010d4081a025ca01222150a0c8483c20a608470127)]),(17850315196689,[(11,0x7002b2017880ac104c8216404911028504c109a04930124)]),(2239920591634,[(6,0x3020b5009908448216140d0140)]),(54667855151252,[(2,0x380190901)]),(39259718308374,[(2,0x320170142)]),(66727288316057,[(2,0x241031044)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup99a8928edfb6N1.H2 := by
  intro m hm
  change m ∈ ([1296, 1104, 2688, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified1104
  · exact verified2688
  · exact verified1216

end E19StarGroup99a8928edfb6N3

namespace E19StarGroup99a8928edfb6N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29825866258947,[(16,0xc8066082f01154402a08250116804b30099404c88264051104188144242a04970141)]),(39316399758340,[(22,0x380199006c4036100f040d5007a801d08228219408ca026500b2601722089101c822e40430c0284814208e08430309)]),(31047032022533,[(21,0x19001c4016102b01055008a10550422810740289802c8816410b110b8810c301a141909068285c0c2e0257012a)]),(55667091417606,[(14,0x3200b8089a40250812811928089046441061811082582114091e02970122)]),(56836798036360,[(17,0x1c008c103e0222900d440aa0134a0024115202a8903c442a20450a0a84804141608430249)]),(105811245418769,[(11,0x7001f100382099405c809222050824828340c0a04930124)]),(46220293427986,[(13,0x18807c2055402690134409a022cc00e4051120388804281a0281012c)]),(81056134076564,[(9,0x1c00cc20054006880140479405482060a0b0142)]),(20590102948757,[(7,0x70013080948079104c412e104d050c)]),(80832505909272,[(10,0x310038408a80251012810912038821430060619024c)]),(57793754570905,[(2,0x22409082c)]),(31048764951712,[(4,0xa0834482e20970a07)]),(10764550177829,[(2,0x2880d0820)]),(88865964755385,[(2,0x290150304)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91399056047490,[(21,0x1a008c2066080f0201808ca404d0226808f40299101c8086240711008823c302a1417050a821440c2204870140)]),(21044872708611,[(19,0x680031001820bc0455102a82094045a012cc026501322099082480a620831028848540c2e04970141)]),(48639167735301,[(19,0x6800b10058082a4035083284154108a041d00a2440b208389064442e20430c0685064142e0617012a)]),(39244611992840,[(17,0x18800c103e0222900d440aa103cc02e5001210b90454481e22150a0a84804141608430249)]),(73827728005646,[(14,0x30807820aa105504068103404191004841224151047881642412104b0307)]),(31892820933263,[(15,0x6800708034408a1055042e808928079040c8086220310448500c108a08430144)]),(12851259530768,[(16,0xd0026100b020f808aa1065012e6009280490824821222150c098414c142a04950127)]),(53034685183121,[(9,0x1820bc0814412e20570824821340c0a02850122)]),(63812487861010,[(3,0x604168813012c)]),(40949074985875,[(2,0x288010823)]),(1891363766804,[(3,0x502126011280a)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(100194610436611,[(17,0x18803c2016040301154402a08250116804b28099104c84124051104188144242a04970141)]),(10179344243716,[(17,0x18403c1036042701155007a801d08228119404ca0164880e4117104784814208608430309)]),(92621804971525,[(18,0x310058082a8045201a84154108a01448816410b20298885c4086180d0a0c8285c0c2e0257012a)]),(50719289092614,[(14,0x3040d8109a402508128209408c94044842e20830c088412c108a048f014b)]),(1826855861512,[(18,0x3800d8207c0445401a900d4406a0435009a440f210b90454481e2215102285054240208430247)]),(47439448939022,[(8,0xc401e100e82034081a020c80a624150825)]),(111057658133135,[(11,0x61006a01740449403c82062415110188224282a14030144)]),(83022435211408,[(14,0x30805820ca405502068097202a89064442a1813082982854093204950127)]),(61968217158801,[(7,0x6040a880f280b8904c209206050122)]),(2239928980242,[(4,0xc403e0416140d0425)]),(64742366751893,[(6,0x3800928098825c301e104d014c)]),(38564070465943,[(2,0x220990503)]),(85968742326425,[(6,0x3800b280188224141e060d0120)]),(55790820696479,[(2,0x380172021)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(56215380211714,[(22,0x34011880bc2066080ea0134809a2055040280934048a014c84024043120388804302a1417082b8285410a206010243)]),(73805928696323,[(19,0x680271007820bc0805100a82094041a012cc0265013220a9082480a22419104188144242a0617024b)]),(4132614871300,[(20,0xc8036201b08078109a803d400e90054208a026500b2601722089101c300a140509028411c108606130248)]),(50837520065541,[(16,0xd001640071005820ca800d201a8811420aa0844c016440b110b85064142e0257012a)]),(65631548890376,[(9,0x19002c200d201a5001202b88854408a14150505)]),(5100630706825,[(16,0xc80561007040f4802a2015010a600128069082c412e181508248286410860299012a)]),(21051169872398,[(4,0xa10548412208f102c)]),(93465472089487,[(10,0x34003500ba105ca01e4043120a88224280608450144)]),(65730871711248,[(2,0x204950127)]),(79216805913361,[(4,0xa0124301a02850122)]),(11310899905298,[(5,0x188079102c480e0281012c)]),(109966470234650,[(3,0x4409618170142)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4797638402561,[(19,0x6403308158203c083d201a880d410ba0435010a6009220c9016448122085090b8412c142a08550243)]),(37625526869251,[(11,0x6200f04178100a401d100a601328099104c821a4051024b)]),(30520306736132,[(16,0xd0036401b100d8403c103604268411408aa0264c02e4407208b8822c300a08430309)]),(66403177637381,[(17,0x1a002c800e200b01054806a1065082a821130059102c821620810c0685064142e0617012a)]),(108581088275846,[(14,0x340019005c103602269009420594044842e22170c0a8285c108a06170247)]),(100816994712840,[(9,0x1c006a2054a0024417210b90454282a0a0b0421)]),(41803407274253,[(8,0xe005e20070807300294014840a2411012a)]),(39239538597392,[(10,0x3800d8402a106502068097202a8604c283204950127)]),(258129152273,[(6,0x320178209c0454809206050124)]),(40949074985875,[(2,0x224170c04)]),(37075736086676,[(2,0x288010125)]),(100836224012822,[(2,0x302170a01)]),(54508103706007,[(2,0x3800b0303)]),(110707753951385,[(2,0x288110306)])] [(0,[(21,0x0)]),(808,[]),(0,[(22,0x0)]),(0,[(18,0x328000)]),(0,[(22,0x328)]),(0,[(19,0x328000328)]),(808,[]),(808,[]),(0,[(16,0x328000328000000000328328328328000000000000328328)]),(0,[(18,0x328328)]),(808,[]),(808,[]),(808,[]),(0,[(13,0x0)]),(0,[(11,0x328)]),(0,[(11,0x328328)]),(0,[(11,0x328328328)]),(0,[(11,0x328328328)]),(0,[(12,0x328000328328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[]),(0,[]),(0,[]),(0,[]),(808,[]),(808,[]),(0,[]),(808,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup99a8928edfb6N1.H3 := by
  intro m hm
  change m ∈ ([2576, 3328, 2816, 3080, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified2576
  · exact verified3328
  · exact verified2816
  · exact verified3080
  · exact verified1282

end E19StarGroup99a8928edfb6N4

namespace E19StarGroup99a8928edfb6N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47418590936450,[(22,0x34011840cc101e040301055006a2055022680934048a014c880e4043120388804302a1417050a821440c2204870140)]),(100209709908483,[(17,0x1a000c0435100a82094045a012cc026501322099082480a620831028848540c2e04970141)]),(64600623164934,[(23,0x68003200b8206c084e0226a0094205a082502128089402494044842e4119104186054242e104b050b821140c2e048f014b)]),(35554218849293,[(15,0x6800b20138403a103504225011220290814808a241110458814c281e1215012c)]),(91400586697230,[(6,0x320078403a080c880224150825)]),(65730896879120,[(18,0x3200b8402c0435402a8815420ca040d012e6009280490424442a18150a0c8414c142a04950127)]),(107792952972050,[(2,0x2410b1203)]),(6845533045268,[(12,0xc10660416810930089405482062411102886054141608470125)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(12233680214531,[(16,0xc401e082f0201808aa20150412808b40259401c88264051120b8826440a21207024b)]),(36567620688900,[(21,0x1a006c8036201b08078206c084d401ea0074208a04650132805922089101c822e208f09028411c140208430309)]),(73930107295237,[(17,0x1a002c800e200a900d4408a10550122805122059042c80a620430a0c828240c2e0257012a)]),(30667344034055,[(17,0x1c004d005e0822a0134409a080ca02e4109202b89044409e1203050181844091202810124)]),(63399507014920,[(12,0xe0036400b040f8088a8035201a840f280090454282a08430247)]),(47424416565774,[(11,0x6400f08078103a080d0206241510478814c282a104b024a)]),(21750398213648,[(10,0x308058086a4054a0124055120c8414c142a04950127)]),(79422973391121,[(15,0x6802b20178209c0455081e821740439042c30061049042481814092602870124)]),(98996952224530,[(10,0x3100f840ac082d2026805322058901c281a084b0140)]),(107375693678740,[(8,0xe00654006810f280a88144302a02850125)]),(19667430712727,[(2,0x2810f2021)]),(101739859615897,[(10,0x3800b8107a402c882a2409104486064302a10590120)]),(92385018993178,[(3,0x5009e404f0c0b)]),(1727424960804,[(2,0x28801082c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65010238347779,[(20,0xc8006200f04018100c0455100a82094086a022d0096601328099104c84124051104188144242a04970141)]),(39315594449924,[(22,0x3400d9006c4036100f040d8109a081d01328047300b91044880e411711038811c300a1405090984114108606130123)]),(48639192901125,[(20,0xd0016400710058082a4035102a8115404aa01448832410b110b8810c301a1419050b8185c092a0257012a)]),(44277280650253,[(18,0x38017a002c201d201a821140849804ca0224405210290114442a209310298503c142a0859012c)]),(36085694532110,[(9,0x18403a043c8412410f10428412c1412060f024a)]),(4055165984272,[(11,0x7001b01152804908248212405510488604c20a6060f024a)]),(23232334365587,[(9,0x1c004c202d20328049208185054208e028d0144)]),(15635192070292,[(7,0x70033041980848605424060a0b0145)]),(19529933038999,[(4,0xc041410920499014c)]),(5360894156953,[(2,0x3020f4805)]),(67635272503834,[(2,0x340030142)]),(97399182003227,[(2,0x288070821)]),(98821875112233,[(2,0x304074806)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108990300805635,[(18,0x31007820bc0805100a82094045a012cc0265013220a9082480a22419104188144242a04970141)]),(12928120691716,[(18,0x3200d8806c2006081b02135007a801d08228099402c9805c882244070c0284814208e08430309)]),(111311355683845,[(19,0x6400710055008a40351022841541089802c88164217110b8810c301a1419050b8185c09320257012a)]),(64463184439814,[(14,0x3200b8206c084d20128409410494044842e20830c088412c108a048f014b)]),(83223734926600,[(18,0x3800d9002c200e081e900d4207a0134a0024417210b90124481e221510228505424020a0b0249)]),(22692950968969,[(14,0x3800f8401c103d100a8085300094034412e181508248286410860299012a)]),(109630534033419,[(9,0x1c003a021c809a2405110a86004209a060b012a)]),(44348181197837,[(5,0x18403a08444116140f014a)]),(14300634889615,[(10,0x2a01740449402c482a22030a0a8500c108a08430144)]),(35442501241105,[(2,0x250170302)]),(63812479472402,[(4,0xc0805402640510a06)]),(44668949127576,[(2,0x22085030a)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3438880800130,[(22,0x38013a008c806610330407808ca8035202681134049a024500a6440720828901c302a1417050a8215410a206010243)]),(100219742684419,[(16,0xe000680031001820bc0825100a808b40259404c882624191041848540c2e04970124)]),(54021159818244,[(15,0x6401f100d8403c10360426a00f4208a046500b24213208b8822c280a08430123)]),(4660874749445,[(14,0x340058802c0415201a841541089102c821622170c0685064142e0849012a)]),(82192809209222,[(12,0xc103604270113410494044842e22170c0a8412c142e08450247)]),(30413891321096,[(7,0x7001b20058088a2034841641150a0a)]),(6784758141578,[(2,0x3080f0122)]),(12255034907150,[(2,0x308074101)])] [(0,[(21,0x0)]),(800,[]),(0,[(22,0x0)]),(0,[(18,0x320000)]),(0,[(22,0x320)]),(0,[(19,0x320000320)]),(800,[]),(800,[]),(0,[(16,0x320000000000320000000000320000000000320320)]),(0,[(18,0x320320)]),(800,[]),(800,[]),(800,[]),(0,[(13,0x320320000000000320320000000000320000)]),(0,[(13,0x320320000000000320320000000000320000)]),(0,[(13,0x0)]),(800,[]),(0,[(7,0x0)]),(800,[]),(0,[(6,0x320320000000000)]),(0,[(6,0x320320000000000)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(0,[]),(800,[]),(800,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 580, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 580, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 580, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup99a8928edfb6N1.H4 := by
  intro m hm
  change m ∈ ([3200, 784, 1312, 2568, 770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified3200
  · exact verified784
  · exact verified1312
  · exact verified2568
  · exact verified770

end E19StarGroup99a8928edfb6N5

private theorem E19StarGroup99a8928edfb6N1.checked : E19StarGroup99a8928edfb6N0.H1 := E19StarGroup99a8928edfb6N1.main E19StarGroup99a8928edfb6N2.checked E19StarGroup99a8928edfb6N3.checked E19StarGroup99a8928edfb6N4.checked E19StarGroup99a8928edfb6N5.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup99a8928edfb6N6

private def H1 : Prop := ∀ m ∈ [3088, 1312, 800, 1284], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 578] ++ [m])

private def H2 : Prop := ∀ m ∈ [1296, 1184, 672, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 578] ++ [m])

private def H3 : Prop := ∀ m ∈ [3200, 784, 2688, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 578] ++ [m])

private def H4 : Prop := ∀ m ∈ [3328, 1104, 2816, 772], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 328, 578] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 772, 784, 800, 1104, 1184, 1216, 1282, 1284, 1296, 1312, 2688, 2816, 3088, 3200, 3328] : List Nat).all (fun m => (([3088, 1312, 800, 1284] : List Nat).contains m || (([1296, 1184, 672, 1216] : List Nat).contains m || (([3200, 784, 2688, 1282] : List Nat).contains m || ([3328, 1104, 2816, 772] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup99a8928edfb6N0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([578] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 328, 578] [672, 772, 784, 800, 1104, 1184, 1216, 1282, 1284, 1296, 1312, 2688, 2816, 3088, 3200, 3328] [800, 0, 0, 0, 0, 8, 8, 8, 8, 210, 0, 808, 808, 0, 0, 0, 0, 0, 0, 384, 384, 1568, 480, 1666, 1568, 484, 400, 627, 496, 0, 0, 408, 0, 504, 594, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup99a8928edfb6N6

namespace E19StarGroup99a8928edfb6N7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(22377107463684,[(20,0xd0036401b100d8403c1035400e88014208a046501164407210989044411e121308238184c0922028b0129)]),(42106066308105,[(17,0x19000c200e081e90054088980048826420b20458825c302a1413090c8184c09260299012a)]),(99082095863822,[(19,0x6403310078407c1055082a8103404198004a0024401210090434482a208f102c8412c110a060f0144)]),(79732201904913,[(21,0x1a00ac805e200701155007a2035081e810f40249405c821620590c068480c20920a0d044381814092602850122)]),(37973966859026,[(15,0x6201708158205c04551026840d4045a014c84224091120388804281a140b044b)]),(5636487656600,[(8,0xc043d1026804930008901c410a18030509)]),(109977205018010,[(16,0xd000e0212a00b4808a0245009e5017220c9044c8106241911028812c302e10530509)]),(79790603051300,[(2,0x308075004)]),(62791373970599,[(4,0xa8024822614190500)]),(28384408838441,[(8,0xd0045201a810d110b88124280a08990243)]),(70591286757805,[(2,0x3040f050b)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4002425700867,[(20,0xc400610030417808aa20150412808b40259804ca026441321049020c41062051090a8220c0c2e04970141)]),(55403401990922,[(17,0x1c005d001e4027080f8082a203d100a810b4040a012ca00a420720408821420ae04950122)]),(49762400279180,[(22,0x3400d9002c1065101a820d408aa0255011a804730029402c88224091110b8821430020a0d044782234091e028d012b)]),(18837111048718,[(19,0x6400f100b8403c081d100682094087a020cc0025001208790204411e205909048412c112e0609024a)]),(5169710605840,[(19,0x7001b40098809c2016022a9015410ba040d012e600922049083c8112220f102a85064142a08910127)]),(64362335851282,[(9,0x1c00ac1056041701094809a204d00a6140d0140)]),(13436135260692,[(11,0x700330419808c9040c408e181509018282c0c26028b0125)]),(2612115087513,[(11,0x6400b020f48059100c820620890c0a8506420b20a0f0306)]),(68219474038938,[(9,0x1a000a404500a2411311028812c20a60619024a)]),(98753155635497,[(2,0x242110c0b)]),(122779110827,[(3,0x6802a10430143)]),(9018719488429,[(2,0x3040f0825)]),(54829765103667,[(2,0x3400d090b)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2889628401026,[(20,0xe004e803340118203c046540269013440aa0244820a408910468810c302a1417050a8223c0c2202810120)]),(74371153102211,[(22,0x38001a00ac8006200308018200c0826022a88054045a012ca026410d20418820c40aa121504418185c092a02830124)]),(77118642326537,[(17,0x1c007c80061007040f4802a04448416408b110c8825c302a121908248186409260299012a)]),(46607309034250,[(15,0x6800f20138407c0415041a810b402594014840e408111068821420ae0881024a)]),(49766023109260,[(8,0xc8015401a8115404a94044442e0a0d0247)]),(27648239639054,[(10,0x310074101a040d010642092086881642412104b0242)]),(67395196757520,[(15,0x6801310138402c043508328217408194024811222150a0c8414c141e08910127)]),(88528297019665,[(14,0x320178209c0455401e880f4207a085d0092410b110288164240a10490506)]),(81954521895698,[(8,0xc082d202688134206a014c8422140d0140)]),(30982586908692,[(3,0x6202aa0032105)]),(90366788837529,[(6,0x320058107a8024302a140d082c)]),(67919674155423,[(5,0x18109a084d022a80550c03)]),(66047085009831,[(3,0x5082e208d0c07)]),(22010068667819,[(2,0x308035006)]),(59016360764076,[(2,0x340090902)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83167246124419,[(15,0x7000310018400c0826022a880540259404c8826410d204188144110606170124)]),(31173200485508,[(16,0xd0036401b100d8403c103510028411408ca010c880e4213110984814208e06130248)]),(33309973285897,[(15,0x7001f20018401c103d200a811130009104c8416408b0c0a8504c11060493012a)]),(19920783495562,[(11,0x64027020d808294014840e4111120a88834110204950122)]),(62817576159758,[(12,0xc402e040e8803420198004a002410f204088164112e060f024a)]),(72575288549519,[(15,0x602328417410ba040d00ae500f20879040c811e24150c088500c142604890129)]),(56943393791120,[(10,0x34009820cc043520266009280985064142a0891012a)]),(35751736784017,[(6,0x340158102a085c301a08870302)]),(107958971736217,[(6,0x3800b9002c083c882a140d0507)]),(72230669165214,[(2,0x290152087)]),(47543309468835,[(2,0x290150303)]),(28384411457833,[(2,0x30407208b)]),(13213840379307,[(2,0x310150503)])] [(0,[(21,0x0)]),(808,[]),(0,[(22,0x0)]),(0,[(18,0x328000)]),(0,[(23,0x328328)]),(0,[(19,0x328000328)]),(808,[]),(808,[]),(0,[(16,0x328000328000000000328328328328000000000000328328)]),(0,[(18,0x328328)]),(808,[]),(808,[]),(808,[]),(0,[(13,0x0)]),(0,[(11,0x328)]),(0,[(11,0x328328)]),(0,[(11,0x328328328)]),(0,[(11,0x328328328)]),(0,[(12,0x328000328328328328)]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(808,[]),(0,[]),(0,[]),(0,[]),(0,[]),(808,[]),(808,[]),(0,[]),(808,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup99a8928edfb6N6.H1 := by
  intro m hm
  change m ∈ ([3088, 1312, 800, 1284] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified1312
  · exact verified800
  · exact verified1284

end E19StarGroup99a8928edfb6N7

namespace E19StarGroup99a8928edfb6N8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(50730359589897,[(18,0x3800f9000c200e081e81114024980048826408b12098825c302a1413090c84124092602990124)]),(81493451428618,[(17,0x1c005d001e101f010544079401ca00a4407210390204482a2085082b822040c1a04950122)]),(98001943046670,[(20,0xc801e201708078103a040d0106440121049043c8102241510478814c282a120908258225c0c1e04950129)]),(26956727961873,[(20,0xd0056403320178209c0455101e840f408798044a02e410b204388164240a10490506822340c0a04930124)]),(101397065777684,[(20,0xe0067000710158400c100e043301194201a023d0086501520849040c480620430c0a8282c110a06130145)]),(84801324856472,[(8,0xd005e200701114208a0124c00220850c01)]),(19826243346585,[(13,0x18107c041520164415210189024411218150a0c8283c112e060d0120)]),(13220181792922,[(6,0x3201348089040c4116204b014a)]),(74303380589984,[(2,0x280873001)]),(67965225294113,[(4,0xa4054c00a40830244)]),(65307294205091,[(7,0x6801f080f8105a4055011660030a0a)]),(70994510029092,[(6,0x310098103a2005080a8049210a)]),(30793993444263,[(2,0x2880f0a0c)]),(28384411459881,[(3,0x6080e900d2108)]),(101174769651115,[(3,0x6802a880d0143)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47006324768130,[(23,0x700274011880cc2066080f0119440aa044d0122805330049080482124089120388804411a1815082882854111e06110140)]),(39186797789699,[(20,0xe000620030801820bc0455100a808b40259804ca026441321049020c41062051090a8220c0c2e04970141)]),(68333286722569,[(16,0xc80061007010f4401a0445012e600128059102c8416408b104b8605420920493012a)]),(4516867560202,[(19,0x7001740078407c104e020a820d408894014880e4081120a88834410a2049082b822040c1a04950122)]),(36428902828558,[(20,0xc801e201708078103a8065100680833000940048412410d204089064411e205909058412c112e060f024a)]),(4166835658256,[(13,0x1a004c404e021aa015410aa040d012e600928098483c142a028f012a)]),(26956736383249,[(10,0x32019900bc104d401e8217402488164141a04930124)]),(39830081323028,[(4,0xa800c882e18010505)]),(103030167982614,[(8,0xc805e042e810140269100c40a618070142)]),(11201951637657,[(4,0xa083c820618110120)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47968430538114,[(23,0x700274019a008c2066080f01195006a404d082681134048a014cc01a420120448901c4402208d0c0a82854112a06110140)]),(39186764235267,[(23,0x7000340158800c2006082f0415808aa20550412808b40259804c821a4083104188144300a121504418185c092e04950141)]),(41934270237705,[(15,0x7001f20018401c103d200a811130009082c811620970c018486409260299012a)]),(99074901103370,[(7,0x6800e820d120a88834110204950122)]),(27647836985870,[(16,0xc801e201708074101a040d01064209208690204482a208f102c84824209608970307)]),(30561557227024,[(13,0x1a004c404e021a9017420ba025cc0122215102a8414c142a0495012a)]),(35751738984721,[(15,0x6802b20178209c0455401e841340249042c440a205909028415c141a04930124)]),(81954522026770,[(14,0x340158807c082e0212a0134409a103500a6421120418901c44020897012c)]),(57427371409428,[(4,0xa403d100241030901)]),(46386856403097,[(9,0x1c005c083d0216601520818822430221059024a)]),(98629680931486,[(7,0x6402f02074402a0214409210550141)]),(47543309632675,[(2,0x3020b4809)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108440596790658,[(17,0x1c009d0046080f01195009a024484024089120388804411a1417082182854111e06110120)]),(4002408924547,[(23,0x7002b1007840ac0826022a8417408aa022d0096601328099104c821a4083104188144282e121508288220c0c2e02830124)]),(85907055744004,[(20,0xd0036401b100d8403c10360426a0074208a046501326017280b91044880e4213208b89044280a10450123)]),(68395561126921,[(15,0x6400308038207c043d0222600122099082c81162413090c84854142a0495014c)]),(42003104092938,[(20,0xe002e800f20138407c0415041a804b300494014840e4081120a882144092120d082b822040c1a04950122)]),(106798049659406,[(4,0xc402e040e410d024a)]),(92134208218640,[(10,0x310138402a1065042e8103402394024881222150a0c)]),(18159552842001,[(12,0xc40560826a00f4207a085d0092501720858881440b20a0d0249)]),(57423068282900,[(3,0x5400612150145)]),(41462751318550,[(2,0x340150142)]),(88586696007972,[(2,0x308075004)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup99a8928edfb6N6.H2 := by
  intro m hm
  change m ∈ ([1296, 1184, 672, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified1184
  · exact verified672
  · exact verified1216

end E19StarGroup99a8928edfb6N8

namespace E19StarGroup99a8928edfb6N9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(100759465722371,[(19,0x61003010d4402a08250116804b30099404c8826420920869020c41062051090a8220c0c2e04970141)]),(112303014415369,[(15,0x6400308038207a0445012e600122099082c811620970c0a8412409260299012a)]),(89201563441678,[(15,0x6400f0807500ca080d010a44012104904348102241509048412c112e060f024a)]),(111369219365776,[(17,0x1a004c802e100b010d500aa083d0206809730049404c442a120f08298283c11220499024a)]),(53343922828433,[(17,0x1a00ac805e040b01155007a203d081e810f40249405c8216205908248221c0c0a02850122)]),(108342708949778,[(18,0x308158105c0425402688134206a080501168053210890244480e22010c0b85034112e0281012c)]),(39824414622356,[(13,0x18201a082d008e501520849040c812e24110c0a84854141608850309)]),(6278379229718,[(13,0x1a00ac805e081b02174407a103d021e808f22018824c280612090241)]),(37452789457049,[(7,0x6080aa015408a91054481220890507)]),(92374278955162,[(9,0x1820cc08150832600320818812c302e14190509)]),(92164667398428,[(2,0x244051105)]),(12358937380003,[(2,0x3400f0c0a)]),(57250991987623,[(2,0x340131206)]),(88194210216365,[(2,0x3040f1109)]),(64618756899118,[(2,0x241051107)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(12798501946755,[(19,0x7000310018400c0826022a88054045a012ca00e441320868905c4132205109038220c0c2e02890124)]),(20075004992516,[(21,0x1a006c8036201b08078206c084d400e88014208a04650132805922089101c822e208f09098411c140206130129)]),(31217041127687,[(15,0x7001340178208a804d10268411280b9025c4822204f090181844091202810121)]),(49623397878286,[(17,0x19003c402e100f02074101a040d01064401208690204482a208f10298505420960885024a)]),(92127732325904,[(15,0x6801308058086a802d202a841928099106448321419082982814112204950147)]),(79732210905361,[(20,0xd0056403320178209c0455401e8413410ba043d010e501720859021c40b2180d044381814092602870124)]),(20582965725716,[(3,0x7003302190c0a)]),(61803733434902,[(11,0x7001f20178206c085d2022804d208a90234412614030241)]),(49616951186584,[(7,0x500924085120388214408e18030509)]),(98991080546457,[(9,0x1c005a402c882a18190a0c84164141e060d0120)]),(92385018992794,[(4,0xa4045042250171025)]),(28938458771753,[(2,0x2880d0a02)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(59537795678723,[(22,0x38001900cc2006082f0115440aa08250116804b30099104c84124083120c8820c40a21805090a8220c0c2e04970141)]),(15717787241481,[(17,0x1c002c8006101f040f4802a0444c002441321059022c412e18150a098486409260299012a)]),(10041026415118,[(19,0x6400f08078103a200d08068083300090824821a4081120c8823c40b2181709048412c112e060f024a)]),(4166835658256,[(17,0x19005c2016021a9015420ca040d012e6009110a881542832120f0823828541122028f012a)]),(26956727961873,[(17,0x1c007c104e022aa00f4407a085d021e410b110288164240a10490506822340c0a04930124)]),(108342700561170,[(13,0x1840ac0805402690134409a014c84224083120388804281a0281012c)]),(46386319532185,[(11,0x6041ea00922069040c481220890c0a8503420b20a0f0120)]),(72228516962974,[(5,0x18101a045d008a410f0141)]),(74562297157921,[(6,0x29015408591004821224011104)]),(21142150218915,[(4,0xa4054440618150303)]),(71750809967527,[(5,0x14804a0124810620470500)]),(53056211452842,[(2,0x282030a00)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(6996728996225,[(18,0x32009840ac083d201a880d4203a0435010a4407120488214242e104b050a8221409320297012b)]),(50837726432265,[(19,0x7001f20018807c200e081e9005410aa0444c002420b208a9022c482620970c0a84864092a0299012a)]),(11021628021514,[(21,0x1c005d001e4027080f8082a203d041a6007280394014880e420d204089054441a2085082b8223c0c1a04950122)]),(27646900574734,[(12,0xc401d100682034086a020cc0025001210490434209608970307)]),(39248128531984,[(21,0x1c006d002620270805808aa405508328103404b98054a0264209110a8604c2832120f050a82244092a028f012a)]),(808967063825,[(14,0x30413808aa103d010e6011280b9042c810e2205082482834111a04930124)]),(40949074985875,[(10,0x3200b880ac042510324409208188234301214150307)]),(14558900406292,[(4,0xc100d100244170c00)]),(93139680383510,[(4,0xc085ca02a408d0a01)]),(107958974881945,[(7,0x6041f010548059040c441e18150306)]),(74396626850461,[(3,0x5041618050a02)]),(80427727225634,[(2,0x302093005)])] [(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup99a8928edfb6N6.H3 := by
  intro m hm
  change m ∈ ([3200, 784, 2688, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3200
  · exact verified784
  · exact verified2688
  · exact verified1282

end E19StarGroup99a8928edfb6N9

namespace E19StarGroup99a8928edfb6N10

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21594628522499,[(21,0x18800c2006082f0115440aa08250116804b30099404c8826420920869020c41062051090a8220c0c2e04970141)]),(46062187357701,[(22,0x340058802c0415201a8811420ca10550422810740289102c8216408b110b8810c301a1419050b822540c2e0257012a)]),(63890530063114,[(14,0x340078409c0415041a500728029081c81022415110688214110204950122)]),(71613669181966,[(21,0x18805c201e082b02074401a100d021e80833000940048412410f204089064411e205909048412c112e060f024a)]),(26945555473039,[(15,0x6082b01034044a020d00ae500f210789054440620890a018484c142604890129)]),(13959361092496,[(12,0xd0026100b0419480aa025cc01242090a0c8483c141e0499012a)]),(53339631012113,[(6,0x34015808aa085c440a10490506)]),(64362243838738,[(8,0xd0046041690134206a014c480e140d0140)]),(13436135555604,[(7,0x60416810940479805c482218150145)]),(81776851624089,[(7,0x6041e900b408a9105441121815082c)]),(1861923414686,[(4,0x8602c20aa048d0141)]),(231216030111,[(3,0x6083242130c03)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(109555525191043,[(21,0x1c000c400610030209808aa04550116804b30099404c8826421320869020c41062051090a8220c0c2e02830124)]),(49212063161348,[(19,0x6801b200d8806c201e041aa0074208a046501328059300b91044880e4117104784814208e06130245)]),(42002987093001,[(18,0x3800f9000c200e081e90054088980048826420b20458904c412e18150a098486409260299012a)]),(45225398503950,[(15,0x6400f100b8403c081d08068083280090824821a4081120c8816420960897024a)]),(74542022239760,[(19,0x6801310138402c0435202a84194081a025d008e5009220490224442a20550a0c8414c0c320495012a)]),(35751738984721,[(15,0x6802b08158209c0455401e8057280b9042c440a2059090284124110e0493012b)]),(36324791472914,[(10,0x3020b8084a103500a6410b120385034209608970140)]),(39824414622228,[(11,0x6080701195001a023c842e4103204b860540c26028b0125)]),(55679964765336,[(6,0x340174208a0124480e20470c01)]),(38002411055257,[(7,0x7000b020548059040c302a1059044b)]),(13220181758106,[(4,0xa4044440a204b0c0b)]),(73375625711008,[(4,0xe0055400a22170a07)]),(40979270307910,[(2,0x340070149)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46298344018698,[(16,0xc203e082b010541069401ca00a4407210390204482a220d1042822040c1a04950122)]),(45225398503950,[(17,0x18403c081d100684034041940048412410d204089064411e205909048412c112e060f024a)]),(106110392672911,[(22,0x30103500ba2045082e82174044a020d00ae500f21079043c81122415110188224282a140309098284c111204890129)]),(4166835656848,[(23,0x620270805820cc0435202a84194081a025ca0264419210489064442a20550a0c8483c20a60a15044881264092a028f012a)]),(62140017953041,[(12,0xc104d101e82174087a01248826410b102c8815c20920a0d0302)]),(20381770339090,[(13,0x18807c20560402a0134809a204d00a6440d204188804281a0281012c)]),(71184818219925,[(14,0x380098804a403d041a500f22099084c821a4093120188864209a0a190446)]),(27718780702870,[(10,0x3800f8104a4045021e408d10498500c241202850124)]),(81570695815321,[(14,0x3800b8206c083e020aa0094805910348206240910448605420b2060d0120)]),(92408679587994,[(13,0x1c000c405d202282114048a013c8226220510458812c302e0499014a)]),(1724484461214,[(4,0xa045c840640970c05)]),(64545256868640,[(2,0x310150302)]),(46049067827490,[(2,0x284010c07)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(100744366250499,[(15,0x6200f0801820bc0806022a88054104a022d00965013220990824821a20510441)]),(57561420831876,[(20,0xc803e201b08078206a803d400e8411408ca026500b2500522039084c4822221309028411c110206130248)]),(59698235592841,[(13,0x1c007c8006101f040f8088a401500aa441321058605428260a030249)]),(31697766783628,[(15,0x680132005820cc0425401a900b404aa0154a01618010a0582834111a048f012b)]),(809007952145,[(11,0x6802b01154207a085c82162413102c860340c0a04930124)]),(108342750892562,[(9,0x18807c205604168813410090424281a048d012c)]),(48620507644436,[(12,0xe0066803310155001a0424820624110c0a8282c110606130125)]),(19998041514137,[(4,0xc083c882a18150120)]),(98481509278366,[(2,0x30207408b)]),(82213459501471,[(2,0x32019440a)]),(71734990146976,[(2,0x2810d0a07)]),(79790603051300,[(4,0xd001e040e88014202)]),(30871302838311,[(2,0x284170500)]),(35406914668973,[(3,0x5201a88070307)])] [(0,[(21,0x0)]),(800,[]),(0,[(22,0x0)]),(0,[(18,0x320000)]),(0,[(23,0x320320)]),(0,[(19,0x320000320)]),(800,[]),(800,[]),(0,[(16,0x320000000000320000000000320000000000320320)]),(0,[(18,0x320320)]),(800,[]),(800,[]),(800,[]),(0,[(13,0x320320000000000320320000000000320000)]),(0,[(13,0x320320000000000320320000000000320000)]),(0,[(13,0x0)]),(800,[]),(0,[(7,0x0)]),(800,[]),(0,[(6,0x320320000000000)]),(0,[(6,0x320320000000000)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(800,[]),(800,[]),(0,[]),(0,[]),(0,[]),(0,[]),(800,[]),(800,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 328, 578, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 328, 578, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 328, 578, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup99a8928edfb6N6.H4 := by
  intro m hm
  change m ∈ ([3328, 1104, 2816, 772] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified1104
  · exact verified2816
  · exact verified772

end E19StarGroup99a8928edfb6N10

private theorem E19StarGroup99a8928edfb6N6.checked : E19StarGroup99a8928edfb6N0.H2 := E19StarGroup99a8928edfb6N6.main E19StarGroup99a8928edfb6N7.checked E19StarGroup99a8928edfb6N8.checked E19StarGroup99a8928edfb6N9.checked E19StarGroup99a8928edfb6N10.checked

private theorem E19StarGroup99a8928edfb6N0.checked : E19InsideTwelveTwoGroup97fcad8f15baN0.H4 := E19StarGroup99a8928edfb6N0.main E19StarGroup99a8928edfb6N1.checked E19StarGroup99a8928edfb6N6.checked

private theorem checked : E19InsideTwelveTwoGroup97fcad8f15baN0.H4 := E19StarGroup99a8928edfb6N0.checked

end E19InsideTwelveTwoGroup97fcad8f15baN8

private theorem E19InsideTwelveTwoGroup97fcad8f15baN0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := E19InsideTwelveTwoGroup97fcad8f15baN0.main E19InsideTwelveTwoGroup97fcad8f15baN1.checked E19InsideTwelveTwoGroup97fcad8f15baN6.checked E19InsideTwelveTwoGroup97fcad8f15baN7.checked E19InsideTwelveTwoGroup97fcad8f15baN8.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := E19InsideTwelveTwoGroup97fcad8f15baN0.checked
