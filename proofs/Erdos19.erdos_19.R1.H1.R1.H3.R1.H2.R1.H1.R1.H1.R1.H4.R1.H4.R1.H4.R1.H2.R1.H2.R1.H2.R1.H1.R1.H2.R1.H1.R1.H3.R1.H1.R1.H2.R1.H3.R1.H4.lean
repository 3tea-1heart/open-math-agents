import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupac0f6d43d87eN0

private def H1 : Prop := ∀ m ∈ [2184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 52] ++ [m])

private def H2 : Prop := ∀ m ∈ [2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 52] ++ [m])

private def H3 : Prop := ∀ m ∈ [2120, 2688], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 52] ++ [m])

private def H4 : Prop := ∀ m ∈ [2240], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 52] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([2184, 2208, 2120, 2240, 2688] : List Nat).all (fun m => (([2184] : List Nat).contains m || (([2208] : List Nat).contains m || (([2120, 2688] : List Nat).contains m || ([2240] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([2184, 2208, 2120, 2240, 2688] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupac0f6d43d87eN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupac0f6d43d87eN1

private def H1 : Prop := ∀ m ∈ [2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 52, 2184] ++ [m])

private def H2 : Prop := ∀ m ∈ [2592, 2816], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 52, 2184] ++ [m])

private def H3 : Prop := ∀ m ∈ [2336, 2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 52, 2184] ++ [m])

private def H4 : Prop := ∀ m ∈ [2624, 2320], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 52, 2184] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([2320, 2336, 2368, 2576, 2592, 2624, 2816] : List Nat).all (fun m => (([2368] : List Nat).contains m || (([2592, 2816] : List Nat).contains m || (([2336, 2576] : List Nat).contains m || ([2624, 2320] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupac0f6d43d87eN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([2184] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 52, 2184] [2320, 2336, 2368, 2576, 2592, 2624, 2816] [0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupac0f6d43d87eN1

namespace E19InsideTwelveTwoGroupac0f6d43d87eN2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(3554941968640,[(19,0x7002704095007a104d0426805730079202c88224111204b8881c420a180b0906842341106024700c1)]),(89292912396929,[(17,0x18203a4065041a808540269400c9006440320419014c420220530c058485c122a0895042a)]),(29011600835971,[(17,0x1c000a201500966013280991054821a4051120c8820c40b22055090a82414110a024900ca)]),(11326159116676,[(19,0x70033040d5003a200508228219402c9805c880e4097120888454411e180708458410c140e09010445)]),(3685277872520,[(16,0xe0045400a900d440aa1035011a804d20499015c480a22051022850041416090700c9)]),(99026196990601,[(15,0x7001f04134202a0444c002480b208588854412a1815090c84124112e084300c8)]),(806029429770,[(15,0x502228105300494014901e44072083888244212208510248500c2102084f0122)]),(2414213282061,[(7,0x5041a4805120989044281e08910428)]),(102276773582992,[(13,0x1480aa10650206809730049402482064089202a8822c20a60a0f0127)]),(62262430917777,[(5,0x15007a043ca02224170424)]),(44881364033820,[(4,0x9101480861089050b)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[]),(0,[])],
finish [(47532588507520,[(18,0x380135007a104d042680573007908448222408312078881c420a208f0c058485c209a088300c2)]),(90584251991427,[(16,0xe0005100a804b30099404c821a4051120c8820c40b22055090a82414110a024900ca)]),(11326159247748,[(22,0x2a0074400a104500b2601728039201c840e4107204b89044422a208f0c038501c240a108b08218281c120208430121)]),(99026196990601,[(19,0x7001f02154202a0445008a600124059082c82164049110a88254302a140d090c84124112e084300c8)]),(97419175463818,[(16,0xe0016041a8111408294014840e4081110688424410a20490c078500c2102090f0122)]),(110281206893330,[(14,0x302015009a204d01164817210890144440221070a0684164121208590120)]),(83056918168595,[(6,0x302054207a0464900624171024)]),(82643229683865,[(5,0x1c00aa8024a006140d0507)]),(39314294592922,[(8,0xa084501226003280b9040c4816204b0509)]),(99577115655328,[(10,0x2820d40439204c8086180f0a07848241412084500c5)]),(92467978458017,[(14,0x3020d480aa0834841a4103204888824421e2045084482834121e08990126)]),(2253285556642,[(2,0x2404b084a)]),(23515114996899,[(6,0x290153001920048082084b00c2)]),(89203023781412,[(2,0x28105050a)]),(67897404504614,[(2,0x290011206)]),(6780456379440,[(2,0x290071049)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[]),(0,[])],
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 52, 2184, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 52, 2184, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupac0f6d43d87eN1.H1 := by
  intro m hm
  change m ∈ ([2368] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2368

end E19InsideTwelveTwoGroupac0f6d43d87eN2

namespace E19InsideTwelveTwoGroupac0f6d43d87eN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
finish [(29392802890240,[(15,0x5201a84134109a015cc022500d20418881c422e180b09068420c209a024700c2)]),(92783275246979,[(15,0x60412804b30099404c821a2819120c8820c40b22055090a82414110a024900ca)]),(79824445168644,[(18,0x3200f5003a401508228059300b9201c812e404712088823c240a108b0821824041086024300ca)]),(76631311951878,[(17,0x19001c084d081680453001940449016420120808a05442321411084884114142e09150422)]),(93295475524360,[(17,0x19002c082d400a900d4206a0434a0024217204a9015c480a22051022850041416090700c3)]),(58961668311689,[(17,0x19000c0865200a82194088980049016420b208590124500218150a0684864112e0843012a)]),(109101515869194,[(18,0x2820d4088a0414840e410720409015c5012220d108488214409218030a018420420ae088f0427)]),(21054664777102,[(2,0x282030487)]),(20081573667985,[(13,0x1900ba104d010e501724089042c4232104905068242c112e08490122)]),(24519299926802,[(7,0x60402808324089084480a222010a06)]),(75360336774035,[(2,0x248031024)]),(32065289601177,[(5,0x150048825c302a0a0f0448)]),(20038481368090,[(5,0x14108a024cc006240b1025)]),(32506864417440,[(3,0x5400a48132085)]),(35238656934306,[(3,0x5011624110c07)]),(92224099329062,[(2,0x280891407)]),(64549341514157,[(2,0x2808d0908)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(7,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(7,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(1,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(1,0x0)]),(0,[]),(0,[])],
finish [(57980088426880,[(16,0xc202d042680573007940348422411120418a02c440e21170c05848342106104d00c2)]),(66169479087490,[(18,0x308158100a20550122600920449010c502a2811120388434411a1417082182854122a024100c2)]),(22414531069315,[(15,0x60412881540259804ca026410d120c8820c40b22055090a82414110a024900ca)]),(6803704621574,[(22,0x308158109a402508128209408ca0114c006480b210b904048082281512018822c30221411090b84244208a09150422)]),(29179089399047,[(15,0x5201288134208a04250112421720869015c442a21150a0284204121a024900c4)]),(35364959585032,[(11,0x61006900d4206a0434902e4217204988814408a141500c3)]),(67732361513994,[(14,0x28111408294014840e40811106884244092180f0a0184204111e084f0122)]),(62470778892813,[(11,0x5201a840d410894044900a404510898824c40a60891012c)]),(73831220813070,[(8,0xa080d010a205909058413c110a085700c2)]),(72687406851217,[(10,0x284134087a021d0092501124089042c423210830506)]),(58111748113299,[(2,0x288010902)]),(84841847734425,[(2,0x290190507)]),(38214741353882,[(2,0x2204b0509)]),(39072555992098,[(2,0x2808b0c07)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(1,0x0)]),(0,[(2,0x0)]),(0,[(1,0x0)]),(0,[(2,0x0)]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2592] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2592]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 52, 2184, 2592]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 52, 2184, 2592] tree2592 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 52, 2184, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 52, 2184, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupac0f6d43d87eN1.H2 := by
  intro m hm
  change m ∈ ([2592, 2816] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2592
  · exact verified2816

end E19InsideTwelveTwoGroupac0f6d43d87eN3

namespace E19InsideTwelveTwoGroupac0f6d43d87eN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(79215086379392,[(18,0x380158405a803d0826805730079202c88224111204b90104440e210f0c0584834211a024100c2)]),(27362333394307,[(18,0x380018402a201500966013280991054821a405114028826440b22055090a82414110a024900ca)]),(15174449798148,[(16,0xe00661002a0074400a10450432805922039045c812e211510478421c208609010445)]),(55944395554949,[(17,0x1c008c2025201a84154108a044500a2410b20408a00c44062107090b8413414120909012a)]),(58351931172870,[(16,0xe00250816804528089202c88024101108c8822c408a18110a0684244142e09150122)]),(29433881308295,[(10,0x2820340899802490164417202b881542102104500c4)]),(53163301110152,[(15,0x61006a0054806a2055021a808d28009024c80ae22051022850541416090700c9)]),(1808513108617,[(16,0xe0015402a90054088980549016410b204b88864422a20810c0a850342432084300c8)]),(3554808498698,[(6,0x2500522038a024280610810427)]),(6846619595021,[(4,0xa4035042250052202)]),(8960036871566,[(10,0x29003404291054821a281911048482c209e08850124)]),(22119086897807,[(10,0x28811410ba045d0112808330069200c28060a110444)]),(105693140237457,[(6,0x2840f410ba021c422e18030424)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[]),(0,[])],
finish [(52826815701376,[(17,0x1c009a403508268213402b980448822421120829025c440e210f0c0584834211a090500c2)]),(10319903163779,[(18,0x380018104a201500966013280991054821a4051140c8820c40b22055090a82414110a024900ca)]),(76747100969348,[(18,0x2a0195003a20050822805922039025c8086211510478601c240a108b08218281c1202088b0121)]),(49693276252166,[(17,0x1c004c084d401290094205940448802420120808a00c4232208b090b8424420960a170422)]),(105939858948872,[(19,0x70023020b5002a4035102a840d408698014a0024417210b9024c80ae22051022850541416090700c3)]),(1787063667337,[(15,0x5200a811121059042c812e2215108a88254302a140d090c8225c1086025500c8)]),(35846524308362,[(5,0x18106a0414409218030840)]),(14972261317263,[(19,0x604268811410ba045d01128083402b98034a01e421320448a0444406208d10228500c241609110444)]),(83572189024400,[(9,0x1410ba040d012e4109202a8882c420610530127)]),(35474711291025,[(4,0xa085c2092084d00c5)]),(75563776853402,[(4,0xa0244c00610530509)]),(74288348216480,[(5,0x140439805c8802180f0422)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[]),(0,[])],
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 52, 2184, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 52, 2184, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 784,
skip 784,
finish [(70418994929920,[(15,0x6101704154405a104d0426805730079202c88224111110388414301a120d0846)]),(19665751999875,[(15,0x5102a804b30099404c882a4051140c8906441062059102a84854120a024900ca)]),(108929432791046,[(15,0x50816804530009202c88024101140a8822c3022140d090b84244209609150422)]),(38869649949064,[(17,0x18401c103d201a88154206a0435011a601728009024c480a22051022850041416090700c9)]),(88120175889033,[(12,0xc200e081e9005410ca0444901640971040860542432084300c8)]),(61691490012170,[(11,0x6082a810528028a0244412210910248603c280610810427)]),(3684613062923,[(10,0x3080f4403a0815020a4801204189014409a104d0420)]),(71082441743630,[(14,0x29003420aa021488024053140c890544412208f09058422c209e085700c2)]),(71597110213263,[(3,0x5042e14030488)]),(45473031621013,[(3,0x6080621070825)]),(99383575974295,[(2,0x220810822)]),(82642824478873,[(2,0x290191083)]),(90854693984540,[(3,0x5011224130c07)])] [(0,[(23,0x0)]),(785,[]),(0,[(18,0x0)]),(785,[]),(0,[(19,0x0)]),(785,[]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x311311000000000000000)]),(0,[(16,0x311311311000000000000000)]),(0,[(16,0x311311311311000000000000000)]),(0,[(13,0x311311311311)]),(0,[(13,0x311311311311)]),(0,[(13,0x311311000311311311311)]),(0,[(14,0x311311000311311311311311)]),(0,[(12,0x311311311311000311311311311)]),(0,[(12,0x311311311311311000311311311311)]),(785,[]),(785,[]),(785,[]),(785,[]),(785,[]),(0,[(8,0x311311311311311311)]),(0,[(9,0x311311311311311311)]),(785,[]),(785,[]),(785,[]),(785,[]),(785,[]),(785,[]),(785,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 52, 2184, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 52, 2184, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupac0f6d43d87eN1.H3 := by
  intro m hm
  change m ∈ ([2336, 2576] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2336
  · exact verified2576

end E19InsideTwelveTwoGroupac0f6d43d87eN4

namespace E19InsideTwelveTwoGroupac0f6d43d87eN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
finish [(73717519860224,[(18,0x304154806a104d04268057300791044820a409714058881c421e180b090684234120a024700c2)]),(24510911316483,[(17,0x1820ba202d0412804b30099104c8412410d20419014c41062055090a824141106025100ca)]),(71249542961540,[(22,0x3040d4802a2005040e8107402c9805c88224407204b8a01c440e211510838823c300e120508458410c140e09010121)]),(108517115930630,[(16,0xc084d081680453000910048402410114018822c30221411090b84244208a09150422)]),(42168184537864,[(16,0xc103d201a88154206a0434a002421720499015c481e22051022850041416090700c3)]),(74380970335630,[(22,0x304154801a1055081e810f4042980048802420920298a0644412210d1047881642416108b082782824110a024900c2)]),(27204328249999,[(12,0xc105501128083402b90224481a22030a018482c211209110422)]),(40178129109907,[(11,0x6040a8801408c94054482e2117104684124108e024500c8)]),(44373519796629,[(6,0x2820d20838905c481a088d0422)]),(79344390242457,[(9,0x18107a02550082500310838606428320891012a)]),(35238626526242,[(7,0x50116411320258901c40ae180f0504)]),(40893768506916,[(4,0xa0414a01e28010c0c)]),(35411223249317,[(2,0x302112024)]),(72158717024553,[(2,0x302131024)]),(81544679195562,[(5,0x1810aa40350406500d0a00)]),(65054572848176,[(2,0x290070427)]),(96929401130034,[(2,0x3020d204b)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(1,0x0)]),(0,[(1,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2624] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2624]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 52, 2184, 2624]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 52, 2184, 2624] tree2624 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2320 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(47534744740224,[(17,0x1c009c205d201a84134109a015cc022500d210890444810621170c058485c2106104d00c2)]),(88934984549763,[(18,0x380018402a20150096601328099043480a22805120c8843441322059102a84854120a024900ca)]),(14609661723652,[(21,0x1c00ca801d10028411410c9805ca00e4217208b9041c812e4047140089044411e120508458410c122a084300ca)]),(100683129038854,[(14,0x38009840aa0114c006480b210090404502a21190a068485c212209150422)]),(4063234982280,[(10,0x2a00540469405c822e4093202b850541416090700c9)]),(5107069717129,[(10,0x308034102a0444901640490c0a850342432084300c8)]),(101267466161034,[(5,0x14088a0414a00a20490840)]),(2584799445259,[(4,0xa201d020a14090826)]),(52940501982606,[(5,0x14801a021480a6120b0827)]),(53455168354959,[(4,0xa105d010648030422)]),(61712675649809,[(2,0x280870c01)]),(48815661779730,[(4,0xa404c902209090425)]),(82643229753497,[(2,0x2a0090c0a)]),(45770422303017,[(2,0x2480f0821)])] [(0,[(23,0x0)]),(773,[]),(0,[(18,0x0)]),(773,[]),(0,[(19,0x0)]),(773,[]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x305305)]),(0,[(18,0x305305305)]),(0,[(16,0x305305305305)]),(773,[]),(773,[]),(773,[]),(773,[]),(773,[]),(0,[(9,0x0)]),(773,[]),(0,[(9,0x0)]),(773,[]),(0,[(8,0x305000000305000305000)]),(0,[(9,0x0)]),(773,[]),(0,[(1,0x0)]),(773,[]),(0,[(1,0x0)]),(773,[]),(0,[(1,0x0)]),(0,[]),(0,[(1,0x0)]),(773,[]),(0,[]),(0,[])],
finish [(20940970115584,[(15,0x7002704155007a104d04268057300791044812e210f0c058485c211a024700c2)]),(109173273101699,[(14,0x380014402a012cc026441320869020c80a22805104188154242a090500ca)]),(70699787016580,[(18,0x380198206a801d10028411410c9805c880e4097202189044422a208f0c0384814211610430480)]),(47906570905606,[(17,0x1c004c103508168045280891004840241011401884644116140d090b84244209609150422)]),(109616350953864,[(14,0x2a005440aa0234c00a5001210b9045c812640571022850041416090700c9)]),(5085594880649,[(13,0x1820aa08150222441321059042c812e24150c0a8504c2432084300c8)]),(71039484732298,[(6,0x2811140829401440921081082b)]),(13322993928847,[(7,0x5402e8217404198034a01e120b0422)]),(80286541027472,[(7,0x6083290154081a025c821240550829)]),(90711065840152,[(4,0xa4024808209110429)]),(83676216164641,[(3,0x5202a105500c7)]),(1153774453154,[(2,0x2808b0c07)]),(80542056659494,[(2,0x290012206)])] [(0,[(23,0x0)]),(773,[]),(0,[(20,0x0)]),(773,[]),(0,[(21,0x0)]),(773,[]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x305305)]),(0,[(16,0x305305305)]),(0,[(18,0x305305305305)]),(773,[]),(773,[]),(773,[]),(773,[]),(773,[]),(0,[(9,0x0)]),(773,[]),(0,[(9,0x0)]),(773,[]),(0,[(8,0x305000000305000305000)]),(0,[(9,0x0)]),(773,[]),(0,[(1,0x0)]),(773,[]),(0,[(1,0x0)]),(773,[]),(0,[]),(0,[(1,0x0)]),(0,[(1,0x0)]),(773,[]),(0,[]),(0,[])],
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2320 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2320] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 52, 2184, 2320]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 52, 2184, 2320]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 52, 2184, 2320] tree2320 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupac0f6d43d87eN1.H4 := by
  intro m hm
  change m ∈ ([2624, 2320] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2624
  · exact verified2320

end E19InsideTwelveTwoGroupac0f6d43d87eN5

private theorem E19InsideTwelveTwoGroupac0f6d43d87eN1.checked : E19InsideTwelveTwoGroupac0f6d43d87eN0.H1 := E19InsideTwelveTwoGroupac0f6d43d87eN1.main E19InsideTwelveTwoGroupac0f6d43d87eN2.checked E19InsideTwelveTwoGroupac0f6d43d87eN3.checked E19InsideTwelveTwoGroupac0f6d43d87eN4.checked E19InsideTwelveTwoGroupac0f6d43d87eN5.checked

namespace E19InsideTwelveTwoGroupac0f6d43d87eN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 3,
skip 3,
branch [skip 15,
skip 15,
skip 7,
skip 7],
skip 15,
skip 15,
branch [skip 7,
skip 7,
finish [(73854958805376,[(16,0xa403508268213402b9803c8822421120829025c501622071087848342106090500c2)]),(18331495662979,[(18,0x302098086a202d0416808b4025980648826410d20288a06448322083102c88154220e090500ca)]),(71180823484804,[(20,0xc084e022a90054400a081d020e8059300b91044880e409714038881c422a210710478601c220e10430483)]),(42169392497416,[(17,0x18105a2055081a600528009085c822e4093202b8903c440a204508838282c120e084300c3)]),(55259789069194,[(10,0x2500521039041c501e210910248600c20ae024500c8)]),(90461334183310,[(7,0x52006810d40429014c503220590827)]),(28922315061903,[(13,0x1808cc040d082a82174041a015ca006240d10468482c211210430422)]),(62553382816530,[(7,0x520268083220590144420e08590425)]),(44373514570133,[(3,0x5020e240d0422)]),(79550548672665,[(2,0x2840b0c08)]),(38553044390303,[(5,0x140809400c8086240b0c03)]),(30998410711969,[(2,0x290151200)])] [(0,[(21,0x0)]),(769,[]),(0,[(20,0x0)]),(769,[]),(0,[(19,0x0)]),(769,[]),(0,[(17,0x0)]),(769,[]),(0,[(16,0x0)]),(769,[]),(0,[(18,0x301000000301000301000000000301000301000000301000301000)]),(0,[(13,0x0)]),(769,[]),(0,[(12,0x0)]),(769,[]),(0,[(13,0x301000000000301000301000000301000301000)]),(0,[(14,0x301000000000301000301000000000301000301000)]),(0,[(8,0x0)]),(769,[]),(0,[(7,0x0)]),(769,[]),(0,[(8,0x301000000000301000301000)]),(0,[(8,0x301000000000301000301000)]),(0,[(9,0x301000000000000301000301000)]),(0,[(2,0x0)]),(769,[]),(0,[(1,0x0)]),(769,[]),(0,[(2,0x301000)]),(0,[(2,0x301000)]),(0,[(2,0x301000)]),(0,[]),(769,[])]],
branch [skip 7,
skip 7,
skip 7],
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 52, 2208] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 52, 2208]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 2 0 [42, 52, 2208]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 2 0 [42, 52, 2208] tree2208 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupac0f6d43d87eN0.H2 := by
  intro m hm
  change m ∈ ([2208] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2208

end E19InsideTwelveTwoGroupac0f6d43d87eN6

namespace E19InsideTwelveTwoGroupac0f6d43d87eN7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2120 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 479,
skip 479,
skip 3,
skip 3,
skip 15,
skip 15,
skip 479,
skip 3,
skip 7,
skip 7,
skip 7,
skip 3]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2120 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 52, 2120] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 2 [42, 52, 2120] tree2120 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
branch []]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 52, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 2 [42, 52, 2688] tree2688 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupac0f6d43d87eN0.H3 := by
  intro m hm
  change m ∈ ([2120, 2688] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2120
  · exact verified2688

end E19InsideTwelveTwoGroupac0f6d43d87eN7

namespace E19InsideTwelveTwoGroupac0f6d43d87eN8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 3,
skip 3,
skip 3,
skip 15,
skip 15,
skip 15,
branch [skip 7,
skip 7,
skip 7],
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 52, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 2 [42, 52, 2240] tree2240 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupac0f6d43d87eN0.H4 := by
  intro m hm
  change m ∈ ([2240] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2240

end E19InsideTwelveTwoGroupac0f6d43d87eN8

private theorem E19InsideTwelveTwoGroupac0f6d43d87eN0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := E19InsideTwelveTwoGroupac0f6d43d87eN0.main E19InsideTwelveTwoGroupac0f6d43d87eN1.checked E19InsideTwelveTwoGroupac0f6d43d87eN6.checked E19InsideTwelveTwoGroupac0f6d43d87eN7.checked E19InsideTwelveTwoGroupac0f6d43d87eN8.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := E19InsideTwelveTwoGroupac0f6d43d87eN0.checked
