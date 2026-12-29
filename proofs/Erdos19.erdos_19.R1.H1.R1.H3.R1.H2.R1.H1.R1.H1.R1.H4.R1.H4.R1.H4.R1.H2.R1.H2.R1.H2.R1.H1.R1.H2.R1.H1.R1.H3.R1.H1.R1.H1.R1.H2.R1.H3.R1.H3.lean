import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupd47c5cf5e96cN0

private def H1 : Prop := ∀ m ∈ [784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([784, 1184, 1288, 1344] : List Nat).all (fun m => (([784] : List Nat).contains m || (([1184] : List Nat).contains m || (([1288] : List Nat).contains m || ([1344] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([784, 1184, 1288, 1344] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupd47c5cf5e96cN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupd47c5cf5e96cN1

private def H1 : Prop := ∀ m ∈ [3088, 1344, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 784] ++ [m])

private def H2 : Prop := ∀ m ∈ [3328, 1282, 2336], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 784] ++ [m])

private def H3 : Prop := ∀ m ∈ [1104, 1216, 2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 784] ++ [m])

private def H4 : Prop := ∀ m ∈ [1184, 1312, 1096, 2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 784] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1096, 1104, 1184, 1216, 1282, 1288, 1312, 1344, 2208, 2336, 2368, 3088, 3328] : List Nat).all (fun m => (([3088, 1344, 1288] : List Nat).contains m || (([3328, 1282, 2336] : List Nat).contains m || (([1104, 1216, 2368] : List Nat).contains m || ([1184, 1312, 1096, 2208] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupd47c5cf5e96cN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([784] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 580, 784] [1096, 1104, 1184, 1216, 1282, 1288, 1312, 1344, 2208, 2336, 2368, 3088, 3328] [8, 8, 8, 8, 8, 0, 0, 264, 808, 0, 0, 0, 808, 0, 0, 0, 384, 384, 384, 1568, 0, 2146, 1188, 0, 0, 1204, 1746, 1696, 1608, 0, 1746, 1746, 1704, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupd47c5cf5e96cN1

namespace E19InsideTwelveTwoGroupd47c5cf5e96cN2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(17669825928196,[(21,0x1a006c803e100f040d5003a2005082281194045a016488224407208b89044411e1213082182454108606130145)]),(31562377762309,[(17,0x1a002c800e200a900d420aa024500a2440b20838810c2832120d0504824240c2e0257012a)]),(67179078235400,[(15,0x6400b01074806a200d0092500122078a014481e20450a0a84804140608430247)]),(41375578710802,[(14,0x3100f8205c042d2026840d404590144480e20830a068245c1096060b0140)]),(111351594551834,[(20,0xd000e402710018400a802d2022809340279405c809e210b10458812c242e105708298284c121202850127)]),(101386193510815,[(20,0xd00664033100f820cc04054016809540289100c80862807120b884044116204b0c038281c10a204890129)]),(9157316687264,[(10,0x310058085a2035081a410520218845c0c0a04810128)]),(79277354457380,[(11,0x6200f08098201a100d020a500f082c82824120204910124)]),(17636506360869,[(3,0x4822228150820)]),(83924343459878,[(8,0xc20450802811520248a03c422a14090144)]),(72231460544809,[(6,0x2a009420390444302e14050149)]),(111826254990763,[(6,0x30115408688124302e10430308)]),(81074239349169,[(3,0x4a02a28090300)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23387710724609,[(21,0x1900cc2056080f020f480ca085d021a804d28019101c8206240710808814c242e104b050c8240410aa0487014b)]),(62345244673411,[(22,0x38001a000c4006102b0209808aa04550116804b28039104c80a2241710868826440aa12070504824140c2e02890124)]),(72645348596740,[(13,0x1a006c803e081a90074109a021c822e208f10438410c140208430309)]),(22216554092037,[(16,0xd0016400710054806a1065082a809140289042c80a620430a0c8483414120909012a)]),(91918089860360,[(7,0x7001a840f280090454282a08430247)]),(11017058333709,[(12,0xc400e100f0417810ba10350422810920228844c4126140f012c)]),(66821959025555,[(19,0x70013200b420ca08650222804922049040c808e2417108888234408e18150a0a8411c0c1e02850122)]),(15566070237332,[(3,0x60212808f0c0a)]),(106769308755351,[(9,0x18805c04152026820f20218604c109204990123)]),(32745504972953,[(6,0x340058107c0414302a1419082c)]),(44341663610272,[(3,0x6021684011028)]),(35296889346340,[(2,0x3400f0248)]),(19455170982185,[(2,0x304070c0b)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(67827736873475,[(17,0x18803c105e040301154402a08250106804b28039104c80a22819104188144240e0905024b)]),(70444762436612,[(21,0x19006c4036100f02134400a081d01328059402391044880e411710478811c280a1213082282454108606130123)]),(50803856414213,[(18,0x340059001c4015201a8419420aa08450122805122059014c4086141909068282412120617012a)]),(19672361916679,[(23,0x700134017900cc1046023282034049a014ca02e441720849013c4822204f09018280c121609090308812240502024f0124)]),(75996688036104,[(12,0xe0036081f01154806a2054a00228051207850541086060f0247)]),(57362167190282,[(15,0x7001740078407c0414a0064107140489054410a2049082b8283c109e04950122)]),(5711697324558,[(5,0x18805c203e040e8203120c)]),(106893829889552,[(15,0x7001b40099006c2016022a90154402a025c88324109202a8604c283204950127)]),(58967857021714,[(7,0x6201f020b48078820c281a084b0140)]),(31706305364883,[(7,0x61016840f28019040c411a10470142)]),(106825989245076,[(8,0xc10660433010942018a004480620510c0a)]),(50791775245719,[(4,0xc102d080a10450424)]),(111910342500505,[(3,0x4411218150306)]),(107983263283615,[(2,0x282130c03)]),(88322128678304,[(4,0xa204d009a180f0143)]),(26749738815526,[(2,0x2280f0144)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupd47c5cf5e96cN1.H1 := by
  intro m hm
  change m ∈ ([3088, 1344, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3088
  · exact verified1344
  · exact verified1288

end E19InsideTwelveTwoGroupd47c5cf5e96cN2

namespace E19InsideTwelveTwoGroupd47c5cf5e96cN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(18364813115907,[(20,0xd000620030417808aa20550412808b40259401c88264053140c8905c421a2099102a8481c120a0617024b)]),(17669825928196,[(26,0x3400d8403c1036042701154803a200508228119404ca021d00b2804722089101c822e2411108a8823c410e204709028410c122a08430309)]),(50803831248389,[(17,0x1a002c4015201a8419420aa0845020e809140289102c820e405310218506414120909012a)]),(35293241029896,[(12,0xc4006081e900d420790454500a240f108a85054141608430247)]),(56823161363338,[(16,0xd001e020a880f28019101c50122109104288124301e090f030681254051a024d0122)]),(106344107628688,[(17,0x18402c083e022a90154107a040d012e5009208490154500a18130a0c8414c140a04950127)]),(67763857777426,[(11,0x52026840d4100a014c8216405112038820c281a084b0140)]),(40261880972179,[(10,0x310158400a103ca0062417104684124140a02850122)]),(6769977215124,[(5,0x14201a043c480618150142)]),(85522063433881,[(3,0x6080a18150120)]),(72025725674142,[(4,0xc201c421e20490a0b)]),(26686129412896,[(2,0x304150144)]),(35296889346340,[(2,0x2500f0424)]),(29807921076521,[(4,0xa2035008618170a02)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(32183803746817,[(22,0x32019840ac101e041e90194406a085d021a808528019101c82064043120488404242e104b050c8240410aa0487014b)]),(26465918950404,[(18,0x3400d9007c201e081b02134400a1045022a809922039045c4822208b09028410c122a08430309)]),(100713914447112,[(18,0x3800d9002c103d2002840f28009105c822e411514028845441261415090084104141608430247)]),(74404545501962,[(19,0x7001740078407c0415101e820d280394014880e4111140488424410a104304888213c0c1a04950122)]),(36525085711888,[(19,0x7001b40099006c404e100b0115480aa1065012e4419208490154501624190c0985064241e04950127)]),(58095164294035,[(12,0xe0026202a840f410c9011c422220970502824240c1e02850122)]),(14466625358356,[(12,0xc405608330219808ca200502124047140088424302a02850125)]),(4663316320790,[(5,0x1810ba083d021e21130a01)]),(59490265765271,[(6,0x340058809a403c141208490303)]),(76725970411673,[(6,0x30105480588224302a0a0f0306)]),(62490916430875,[(4,0xd0015102214070140)]),(30357676890409,[(2,0x2820d0c0b)]),(63359814745668,[(2,0x2140d0485)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(15066244679043,[(20,0xe0006800310018402c0826022a88054045a012ca00e441320288a014421a2099102a8481c120a02830124)]),(96833857819652,[(20,0xd0036100f0213808aa8065400e88014208a0264880e4117108a8823c280a1213082182454108606130123)]),(45306298279429,[(19,0x6802b10058404c0415201a84154108a024500a2441920859014c420e20430a0c8285c122a0617012a)]),(3854080574728,[(17,0x1c006c082d201a88154207a0835021a804d20838a014422a20450a0a8482c120e08430247)]),(30984487115658,[(16,0xe002e041b01055005a102d0216804b28018a024410a180f050781834092a028d0122)]),(94579917074701,[(5,0x14806a0844a00a20931048)]),(18383504056464,[(15,0x6801310135005a085d02068097220490154502a210b10258604c20a60a050248)]),(41382063086610,[(5,0x18807a404c8216084b0140)]),(41954349303956,[(4,0xc2005021e41030c0a)]),(54071522600085,[(5,0x1c0049404c209a0845014c)]),(32629969879324,[(2,0x308010249)]),(41457544367531,[(2,0x214110143)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupd47c5cf5e96cN1.H2 := by
  intro m hm
  change m ∈ ([3328, 1282, 2336] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified1282
  · exact verified2336

end E19InsideTwelveTwoGroupd47c5cf5e96cN3

namespace E19InsideTwelveTwoGroupd47c5cf5e96cN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(106310644046339,[(23,0x7002b1007840ac105e04030115408aa022d00965007220b9105480a2241710868826440aa18070a0384854120a0617024b)]),(45294996986884,[(21,0x19007c201e081b020d5007a801d08228119404ca0164880e4117140089044411e180509098410c122a08430245)]),(22766305715717,[(17,0x1a002c800e020a900d420aa024500a2440b208588254408614190906824540c2e0257012a)]),(54856733988231,[(22,0x380098802c10454026811340299405c882e410920278a0544822204f0c028480c208a09090308812240502024f0124)]),(91918089860360,[(13,0x1c006c8016081e900d420794004822a2805108a850541086048f0149)]),(106893829842448,[(14,0x340098402c045540169015408b8a02c483218130a0c8414c092a02910127)]),(31697296806161,[(5,0x1108c84124109206050124)]),(41444390449682,[(6,0x3100f8105a404d081a40510425)]),(93313334084499,[(4,0xc802e101640471023)]),(41542134960281,[(2,0x340051083)]),(30803951859104,[(3,0x6802b010b0422)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(70495012657665,[(21,0x1900cc2056080f020f5004a0405010a804d28019100c8206280912038842440a61407090b8412c142a0855014b)]),(80685527374852,[(20,0xd0036401f08078206c084d400e8411408ca0164a02e4407208b8a0044822208f082182804122a08430309)]),(18918019212805,[(18,0x3400b9001c0415082a82114048a01448816410b20298810c2832120d050b824540c2e0257012a)]),(10865523081479,[(23,0x7001340178208a804d0822811340299405c88224109202b8a0544822204f0a088413c121609090248812240502024f0124)]),(57372879436554,[(16,0xe002e800f080f8082a802d082a500320838a02442122085082b8213c0c1a04950122)]),(10136840152592,[(19,0x620270805808aa1065042e8215408ba025d008e500922049040c80aa280b120c8483c20a604950127)]),(19569385791761,[(7,0x7002b10158209a085c141a08490302)]),(6208478747410,[(8,0xc403e0417010920288820c281a0281012c)]),(49298509235091,[(9,0x1c004c40550432404710888825c408e12050484)]),(59546526959764,[(2,0x310155001)]),(24420379566495,[(3,0x604260a070244)]),(13379952057255,[(2,0x32005024b)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23386636982913,[(26,0x340198203c083e023290194406a0435010a804d28019101c82064059120388404411220530c058485c14320901042a81864090e0297012c)]),(35956967703171,[(21,0x1c000d000620030417808aa802d2016880528039104c80a2241710868826440aa120704828185c092e02890124)]),(90237534641156,[(20,0xd0036200f040d8109a803d400e8411408ca026500b24407208b89044411e180709028410c140208430309)]),(83789205247493,[(14,0x340054806a2045082a809140289042c80a620430a0c8282412120257012a)]),(52885427074312,[(7,0x70022840f208a88454282a0a0b0421)]),(48439368424330,[(2,0x301050507)]),(31526571187345,[(11,0x6802b010b4209a085ca02e21190c0184124109204870142)]),(76532075436562,[(9,0x18807c10350402440b208490144480e20830484)]),(24407858254231,[(4,0xe003d101e10450484)]),(85625142321305,[(8,0xe002e041f010550048841c411218150a0c)]),(92099406189082,[(3,0x5042250171025)]),(89617886565022,[(3,0x5020a14170141)]),(101489184413769,[(2,0x282010a08)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupd47c5cf5e96cN1.H3 := by
  intro m hm
  change m ∈ ([1104, 1216, 2368] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1104
  · exact verified1216
  · exact verified2368

end E19InsideTwelveTwoGroupd47c5cf5e96cN4

namespace E19InsideTwelveTwoGroupd47c5cf5e96cN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(93759676128513,[(25,0x19004c101e041e880d410ca0435010a804d28019101c8206405912038840441122053090b8412c14320901042c81864090e0297012c)]),(35957024326147,[(21,0x1c000d000620030417808aa2015021a808b40259401c88264051140c8905c421a2099102a8481c120a0617024b)]),(84685408010504,[(10,0x3800d8207a8015041a410714028282c1086060f0247)]),(4596321303306,[(23,0x7001740078809c203e082701055005a08350222500322039041c50122109104288124301e105704888213c0c1a04950122)]),(40895663614478,[(8,0xc402e101f0207500ca020c503224190504)]),(1349303557648,[(9,0x18402c045540168097202a890643026120f0127)]),(18864194996372,[(3,0x6403302190c0a)]),(21839243612694,[(3,0x6100e804d0c03)]),(59592151770519,[(10,0x3400b8809c0415401e820f20218a024301202870142)]),(15153319256217,[(3,0x6800b01050507)]),(67371126307354,[(4,0xc2004809e0a130142)]),(10453047693982,[(2,0x380070141)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(70666794572289,[(22,0x32019840ac101e041e90194406a085d0202808540269400c88064103140a8842440a6121708258285410aa0487014b)]),(772593517955,[(20,0xd000620030209808aa2015021a808b40259401c88264051140c88434413220550903824140c2e02890124)]),(50803856414213,[(18,0x340059001c4015201a82114048a01448216405310838810c28320a0904848185c092a0257012a)]),(30345439753480,[(11,0x7001a5001208a8a014422a20450a0a84804141608430247)]),(57372847971082,[(14,0x3800ba003c203e020a440710428812420ae0a0f04878213c0c2a04810122)]),(23234212834702,[(6,0x3080f8103a080d0206208f0a0a)]),(1340981552656,[(17,0x1c006d0026401b0805808aa4055042e8117404b9102480aa210b10488812c30261419024a)]),(15566070237332,[(5,0x1c00c9040c302a02850125)]),(50692982613399,[(5,0x18809c1014808608490123)]),(15153319256217,[(7,0x6080b020f8082a402c411218150306)]),(67371129977370,[(4,0x9040c411614170142)]),(94202620815644,[(2,0x288050a09)]),(5517626549548,[(2,0x280430c0b)]),(54693333930417,[(2,0x304150484)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(40979896769025,[(21,0x1c007c8066102b04078107c043d2032808540269400c880e410312038840440a6121708258285c10aa0487014b)]),(94216015940099,[(15,0x6200f04178100a08250106804b28039104c80a2281910868820c40aa1207024b)]),(70444773446660,[(22,0x3800da006c803e100f02135003a084d0132805922089045c501e241110878823c280a121308218284c108606130123)]),(18920166172165,[(17,0x1a005c800e200aa0034806a105482164053140a8840c4086141909068285c0c2e0257012a)]),(89869441612039,[(9,0x1a00bc20660822a013280b81844091202810124)]),(23220129902856,[(2,0x301150307)]),(27728992689680,[(18,0x340098809c2016021aa00b420ca025ca0124419208490154501624190c098506420a604950127)]),(13761513382161,[(9,0x1900bc104e022a840f410286034109206050143)]),(76560043070226,[(10,0x3100f8105c04252026840d20288820c281a084b0140)]),(59477815871636,[(6,0x38019202b8a004421218150142)]),(85625142380953,[(3,0x6041e20890c0a)]),(54433571447454,[(2,0x220490c05)]),(10659077959977,[(2,0x2804d0c02)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(107832453380480,[(17,0x1c009d005e101701155007a404d01268057220b90444808221170c068485c0c0e04890120)]),(5795524680193,[(21,0x1840ac083d2032880d4086a0215009a500322039040c480e210110298485c20960a190480821540c2e0487014b)]),(35956965541251,[(16,0xe00068003010d44029401c80a22819120b8826440aa18070903824140c2e02890124)]),(61650291039236,[(8,0xd0035400e8411208b84814208609150421)]),(98082856412677,[(13,0x1a005c800e020a900d4208a08448816410b20298810c142e0915012a)]),(93084845452806,[(7,0x60226840941048412c108a048f0147)]),(47937624749320,[(3,0x7001a0a0b0421)]),(55734775618062,[(2,0x380030825)]),(41953946519700,[(4,0xa800d021e40470142)]),(41541598322841,[(2,0x2a0090507)]),(98413304828574,[(2,0x28105012b)])] [(0,[(21,0x0)]),(0,[(23,0x860000000000000000000000000000000000000000000000000000000000000)]),(0,[(24,0x860860860860860860860860000000000000860000000860860000860000000000000000)]),(0,[(22,0x860000000000000000000000000000000000000000860000000000000000)]),(0,[(18,0x860000000000000000000000000000000000860000860000)]),(0,[(18,0x860000000000000000000000000000000860860000000000)]),(0,[(19,0x860000000000000000000000000000000000860000860000000)]),(0,[(18,0x860860000000000000000000000000000000860860000860)]),(0,[(19,0x860860860000000000000000000000000000860860000860000)]),(2144,[]),(0,[(14,0x860000860000000000000000000000000000)]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(0,[(12,0x860860860860000000000000000000000)]),(0,[(11,0x860860860000000000000000000000)]),(0,[(12,0x860860860860860860860000000000000000)]),(2144,[]),(0,[(5,0x860860860860860)]),(0,[(5,0x860860860860860)]),(0,[(4,0x860860860860)]),(0,[(4,0x860860860860)]),(0,[(5,0x860860860860860)]),(0,[(4,0x860860860860)]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 2208] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 784, 2208]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 784, 2208]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 784, 2208] tree2208 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupd47c5cf5e96cN1.H4 := by
  intro m hm
  change m ∈ ([1184, 1312, 1096, 2208] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1184
  · exact verified1312
  · exact verified1096
  · exact verified2208

end E19InsideTwelveTwoGroupd47c5cf5e96cN5

private theorem E19InsideTwelveTwoGroupd47c5cf5e96cN1.checked : E19InsideTwelveTwoGroupd47c5cf5e96cN0.H1 := E19InsideTwelveTwoGroupd47c5cf5e96cN1.main E19InsideTwelveTwoGroupd47c5cf5e96cN2.checked E19InsideTwelveTwoGroupd47c5cf5e96cN3.checked E19InsideTwelveTwoGroupd47c5cf5e96cN4.checked E19InsideTwelveTwoGroupd47c5cf5e96cN5.checked

namespace E19InsideTwelveTwoGroupd47c5cf5e96cN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 807,
skip 807,
finish [(63979446176259,[(19,0x6200f04178100c0455100a808340259804ca026441321049014450322083102884854120a0617024b)]),(75343719923976,[(20,0xe0036802b10158207a2055009a6005280a9105c842e4117202b8a014481e221510248282c1086060f0247)]),(45424081481997,[(20,0xe005e200708078088a0844c00a5011220790814820a2411110a8824c40a61215082c8244410a2048b012c)]),(41988735932942,[(16,0xc8066101e820340419100484122817120a8823c2412104b05048245c10ae0609024a)]),(19371160306579,[(17,0x1c004c802e2017080b40249805ca006440920818905c411a20470c00824240c1e02850122)]),(1523667093652,[(13,0x18400c10660212880340479040c80ae2803120188844300210470125)]),(47492165057943,[(11,0x6801704058082a02148086280508228281c10a202990123)]),(97616691339417,[(11,0x6800b04058107c0415041e50191204882243022120f082c)]),(12152714634267,[(7,0x6800b20134403a0854808e22070140)]),(70925037970078,[(6,0x3400781039043c3016090f0246)]),(107433548882335,[(4,0xc084c8426180f0428)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(59595391862147,[(21,0x1c000d000620030209808aa20150116804b30099404c88264051140c8846441062059102a84824120a06170141)]),(101727838241032,[(21,0x1c006d0056402b040f810aa200d020e804d300291054842a405514028903c420a204905018210c0c1e048f012a)]),(96779005440269,[(26,0x380118801c201e042301114408a042501168051300294014880a420512088844c41262053082c828541422091104288122c052202590128)]),(80634573849491,[(22,0x380099005c402e10168049300b9400c8812410320238905c422e208d102386004242a10470502824240c1e02850122)]),(108165556521108,[(15,0x6083301094400a043d010a5015210b9040c500224030c0a8480c208e04850145)]),(12209025498519,[(8,0xc802e020a808521029045c240e0851014c)]),(83598004204696,[(3,0x6082e20870488)]),(97607699204634,[(2,0x340030829)]),(744191174940,[(2,0x302150c07)]),(26945722110622,[(3,0x6800e180b012b)]),(29917979124127,[(2,0x302132080)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(63925809415555,[(21,0x1c000d0006200308158104c0455022a808b40259804ca026441320288882441062055090a824140c2e02830124)]),(111345705985541,[(19,0x6801720038802c2016020a82114083a0144c016440b20838885c412a20430c048285c122a0617012a)]),(101727838241032,[(18,0x3800da00ac2056081e8107402698014882a4217202a8903c442a210510248282c1086060f0247)]),(8818075218189,[(21,0x1c00bc400e100f01114108a042501166005280291014840a2411110a8842441261059050a8242410a2048b012c)]),(55017516435982,[(14,0x320078403c081d010a420920868905440b2180b09058412c10ae060f024a)]),(88225788044816,[(11,0x7001b40099006c0455042e81032804901543026120f0829)]),(45450201760659,[(7,0x70012410312078845c300210470142)]),(11408533276820,[(10,0x30419404294054820621090c0a8480c208e028b0125)]),(21005118520727,[(4,0xc802e020a0851014c)]),(27247946834073,[(5,0x18107c0415041e2409108a)]),(26945722372766,[(3,0x6080e20890487)]),(94783489215915,[(2,0x282070424)]),(88228569958829,[(2,0x3040f4102)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 1567,
skip 1841,
skip 1567,
skip 1567,
finish [(5575724513664,[(20,0xe004e802f100d840bc0455401e81054049a015cc0224417210890444440e21170c068485c12160607024b)]),(9017856984451,[(22,0x340018803c2016041301154402a04350116804b30099404c8826405114028846441322059102a84824120a06170141)]),(4970814996744,[(19,0x7001b40158105a8015102a8107402698014882a4217202a8a014442a210510248282c1086060b0247)]),(111944536437005,[(20,0xc400e100f02158088a08450212808b300294014880a4205108988444412620911029841640c2a048b012c)]),(77007186627982,[(15,0x6201702078086a0214821a281911048821440b21209082582824121a04950144)]),(21788507650703,[(16,0xd000e200702138080a805d1022821740419400c4406208d0c018484c122208450144)]),(70618569136272,[(7,0x680128215202a8a02c302610530127)]),(36708037085332,[(13,0x1c007a800d1002501520819015c44222085102386054208e09010125)]),(110131577826453,[(6,0x3800941069044c821a0845014c)]),(73884806199703,[(2,0x250030503)]),(54656990749087,[(2,0x282132021)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1845,
skip 2001,
skip 2066,
skip 1745,
skip 1873,
skip 1877,
finish [(15824090315265,[(19,0x6403308158203a2035010a804d30049400c88062815120488404302a1217082582854090e0297012c)]),(74501311338756,[(17,0x1a006c803e1002a007402c9803ca02e4407208b89044411e180509028410c120208430309)]),(35600107526407,[(16,0xd005e0822a0134409a080c882e4057120a8845440aa180905018242c091202810124)]),(22565953832200,[(14,0x30803440aa0124882e4217208a9015c500a22151042881141416060f0247)]),(4166475319945,[(6,0x2420b20858210c092a0299012a)]),(80608455136269,[(5,0x188018824c1222048b012c)]),(24413164576014,[(8,0xc401c4412205909048412c141208570307)]),(92157251829135,[(3,0x4842622030488)]),(61822451471888,[(2,0x240550907)]),(13338116080402,[(4,0xc1054440218170425)]),(79515709670291,[(5,0x190058845c108e060f0122)])] [(0,[(19,0x0)]),(0,[(21,0x7da7da7da7da7da7da7da0007da7da0007da000000000000000000000000000)]),(0,[(24,0x7da000000000000000000000000000000000000000000000000000000000)]),(0,[(20,0x7da000000000000000000000000000000000000000)]),(0,[(18,0x7da0007da7da000000000000000000000000000000)]),(0,[(20,0x7da0000000007da0007da7da000000000000000000000000000000000000)]),(0,[(17,0x7da0000000000007da0000000000007da000000000000000000)]),(0,[(18,0x7da0000000007da0000007da7da0000007da7da000000000000000)]),(0,[(17,0x7da7da7da7da7da7da7da0007da0007da000000000000000000)]),(0,[(18,0x7da0000007da0007da7da0000000007da7da000000000000000000)]),(0,[(12,0x7da7da0000007da0007da7da7da0007da7da)]),(0,[(13,0x7da7da7da7da7da7da7da0007da0007da7da000)]),(0,[(13,0x7da7da7da7da7da7da7da7da0007da0007da000)]),(0,[(11,0x7da7da7da7da7da7da0007da0007da000)]),(0,[(12,0x7da7da0007da0007da7da0007da7da7da000)]),(0,[(12,0x7da7da0007da7da7da0007da0007da7da000)]),(0,[(9,0x7da7da0000007da7da0007da7da)]),(2010,[]),(2010,[]),(0,[(9,0x7da7da7da7da7da0007da7da000)]),(2010,[]),(2010,[]),(0,[(6,0x7da7da7da7da0007da)]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[])],
finish [(88812781318657,[(22,0x34003900cc101d101a81014042a0134c012440720818a054481221010c0a8482c20960a19042c81864090e0297012c)]),(99178917757443,[(21,0x1a000c4006022aa0194402a04350116804b30099404c8826420920298a06444322083102a84854120a04970141)]),(21724216335876,[(18,0x3200f8403c1035400e811940459803ca02e411712088823c300a1213082182454108606130145)]),(31359094063368,[(11,0x6081ea005210b90154481e2215108288124140608430307)]),(13815598781580,[(13,0x19002c40260212a005280890444480a1801090682834108206170123)]),(6391394808845,[(16,0xc804e20070807402c94014881e420520228844c41262053082c828441222048b012c)]),(98997981547022,[(7,0x6101ea01920868882440b2120b0825)]),(27911952451732,[(6,0x30109210b9011c442218150823)]),(79211205865496,[(2,0x3010f1023)]),(53334026330782,[(2,0x220490c05)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1745,
finish [(20014080557571,[(21,0x1a000c4006082f0115440aa04350116804b30099404c8826420920298a06441062055090a824140c2e04970141)]),(40155187085576,[(17,0x1a00ac4006081e88154083a0134c00a4415210b90154481e221510828282c1086060f0247)]),(111944509502477,[(21,0x1a002c400e100e82114084a022cc00a5005220790814808a2411110a8844c41262053090a841641222048b012c)]),(41936647920910,[(14,0x31007840ba080d0106410f140c89054411e205909048412c121a08570307)]),(30584600672911,[(16,0xc200e082b01014408a085d0112804528019084c481a220310468600c242608450144)]),(9045918506512,[(12,0xd0026041f0115404b98024a026405514058604c20a604950127)]),(35314078385043,[(9,0x122049040c422e208d0c0a841240c1e02850122)]),(2612037468692,[(18,0x304198105c0465021e8083402194054882e410920818904442122083102186054208e0a0b0242)]),(106914047332502,[(2,0x3040d0124)]),(100273034934679,[(2,0x241171103)]),(70926212375198,[(2,0x302070487)]),(54656990749087,[(6,0x30213440b90404409608510129)]),(40794447452452,[(2,0x28801082c)]),(107463617583159,[(2,0x222030c06)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 580, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 580, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupd47c5cf5e96cN0.H2 := by
  intro m hm
  change m ∈ ([1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1184

end E19InsideTwelveTwoGroupd47c5cf5e96cN6

namespace E19InsideTwelveTwoGroupd47c5cf5e96cN7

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
skip 1671,
skip 1673,
skip 1567,
finish [(67295721078146,[(48,0xe004c20a308150828c046420a2808f08289802420a2420108288880420a38013050ad0044142b0119050aa023c142a8053050a98024142a4043050a8505c142a1051050ae004c0c2308150308c04640c22808f0308a014c0c22600903089010c0c2218150308e004c090f40110243c2054090f01190243a014c090e6009024390804090e404302438a044090e2201024386054090e1051024382854090f80130140d0044050308150140c0464050280530140980240502404301408a0440502181501408505c050210510140),(48,0xc046500a780133004c2054c01301193004a023cc01280533004e004c840308152100c04648402808f2100a014c840380132021c2054808701192021a023c808780131408c04645022808f1408a014c5022420114089010c502380131100d0044440308151100c04644402808f1100a014c440240431100e004c302b40110c0ac0464302a808f0c0aa014c302a60090c0a90804302a40430c0a88804302b80130a0bd0044282f08150a0bc0464282e808f0a0ba014c282e60090a0b90804282e40430a0b8a044282e22010a0b),(5,0x340114047c2055011f01194047d004500a708154029)]),(10118417187331,[(48,0xc045441328815104ca08244132804b104c9404c41324413104c9082441324051104ce000440a340011028c400440a308051028c045440a288151028a082440a2808b10289404c40a2441310289082440a38001090ad0004242b0805090aa022c242a804b090a9804c242a4413090a90144242a2819090a88264242a2051090ad00040c2f1001030ba20540c2e5013030b8a0640c2e2099030b881440c2f1001024ba2054092e8209024b9404c092e2051024b84854092f10010141a20540506501301419104c050620510141),(40,0xd0005102b1001440ad0005041310014104c2015041301154104c4005011710014025c4004c02688153009a0824c02780012809c2014a02701152809a2054a02682092809a022ca026804b2809e0004882710012209c2014882701152209a2054882682092209a022c8826804b2209c4004841288152104c400480a288152028a082480a34001140cc400450328209140c9404c50324413140ce000441334001104cc400441330805104c)]),(47710809203461,[(41,0x34005420ac4015082b0809420ac0415082b10052085c2024821684152085a0844821680912085a01448216841514019042c50071005110ba1054442e410b110ba1054301a82110c069042c301a82110a069042c281b4005048ac4014122a8419048aa0844122a8091048aa0144122a2217048a85034122a410b030c824540c334005012ac401404ab0809012ac041404aa8419012aa024404aa410b012a8a00c04aa180d012a8503404aa0915012b)]),(57216933628430,[(41,0x302074201c081d010b02072200a100c841302072080c081c502e44011104c081c410a8403104290404410b0207102ca100c40b24101102cc081c282a20850a0a88164282a8403090490404241302070825a100c20964401082590404209628170825882142097100b0504a100c141244010504904041412208505048816414130207048691004121a4209048688214121a2059048684824121a104b04868412c0c1f0207024a90404092a090d024a)]),(22340814879375,[(24,0xc084d00af02132807c084c8086500f1101c084c302220890c08c04042426500f0481d000c108b02130421c0404108682130421a02241086500f04219084c1086410304228880c108a208904218500c108a121304218210c0c26410301448240c051208430144)]),(35329833419538,[(23,0x340114807c205d201f020b4807c082cc022900f3008a1034c022900f2205a403c8216900f2028a103480a2900f1041c403c1096900f0425a10341096601104259102c10b2900f0300a403c0502840d0140a403c0482601101209102c048220830120)]),(107551132320659,[(9,0x301114804e0024820690091102a4064409290090502a40641212601704849011c121380090122)]),(72236563734935,[(1,0x2820f0822)]),(85522063433881,[(7,0x2900b140488104302b4005082c9400c141e900b024b9400c048204970120)]),(59604751655327,[(3,0x244030c03e005c10a208510244)]),(75613320481568,[(4,0xc042d101a880d2085a20342412880d0828)]),(29195209344163,[(1,0x290152103)]),(2317982964004,[(2,0xc0825100288010124)]),(70582578863015,[(1,0x380050485)]),(59490712295721,[(2,0xa20344426880d0a02)]),(31557440733486,[(1,0x284012809)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 2213,
skip 1599,
skip 2066,
skip 1745,
skip 1695,
skip 2293,
finish [(66193510203907,[(48,0x9404c120a4413048290824120a4051048288864120a2083048288154120a12150482d00040c2f1001030bc04540c2e8805030ba022c0c2e804b030b9804c0c2e5013030b901440c2e2819030b8820c0c2e2055030b824140c2f4001024bc4004092f0115024ba2014092e804b024b9804c092e5013024b90824092e4051024b8a064092e2219024b88154092e1215024b82414092f40010141c4004050704170141c0454050688050141a012c0506601301419404c0506441301419014405062819014188154050609050141),(48,0x9404c50324413140c9082450324051140cd000444331001110cc105c44330115110ca20144432808b110ca012c44325013110c9104c44324051110cd0004410710011041c105c410701151041a20144106804b10419404c41064413104190824410640511041d000440ab1001102ac105c40aa8805102aa022c40aa5013102a9104c40aa4209102ad0004242b0417090aa2014242a808b090aa012c242a6013090a9104c242a4051090a8a064242a2083090ad0004120b10010482c105c120a808b0482a012c120a60130482),(45,0x340014402c4005100b04174402c0455100b40014045c4005011704174045c0455011740014025c4005009704174025c0455009710013009c105cc02701153009a2014c026808b3009a012cc02704172809c0454a02688052809a022ca026804b2809c4004882701152209a20148826808b2209a012c882710012104c105c841301152104a20148412808b2104a012c841310012028c105c80a301152028a201480a2808b2028d000450331001140cc105c50330115140ca022c5032804b140c)]),(22274506300932,[(48,0xa401c411e411710439045c408f200d0909c201c2426411709098811c2427400d0822c8034208b08070822c1044208a808708229803c208a440708229045c208a20870822c8034122a9007048a84114122b400d0421c80341087100d0421c1044108690070421a021c1086600f04219101c1086411704218821c108612130421c80340c2708070309a401c0c2641170309841140c2608430309c8034091708070245a401c09164117024584114091608430245c8034051708070145a401c05164117014584114051608430145),(17,0x3400d4803c8035200f04114803c8035010f08074045c8035008f08073007a401cc01f200d2203c8034822f100d208bc201c822f0411208ba401c822e8087208ba011c822f08071047)]),(11616648402060,[(48,0xc04243002808d0c0090444300240470c0089014300222170c00d0034281720050a05c0424281688010a05a0234281641110a059011c281622170a05d0044141b20050506c4024141b04190506c0424141a8095050694044141a411105069011c141a240505068502c141a240504808502c120301090420940441082240504208885c1082140b042089014051a180101468502c051b400d0123c8014048f10090123c1064048f01090123a2004048e808d012394044048e4111012389014048e180101238502c048e09010123),(16,0xc8015100320052808a2004822320052023d0034480b10091202c0424480a88011202a0234480a5011120290444480a4047120290444442f400d0c00c8014300304190c00)]),(1121468657933,[(44,0xc201d201b01114806c804d081b10034206c201d081b01114206c201d00a308072802a1034a00b08072202a4034880b20132102c201c840a900d2102a1034840b0807202ca403480b2840d202cc201c4822900d12089081448230807110aa4034442a840d110aa1034411708071029c044440a6900d1029a103440a6900d0508a103414228051050a910141422208b05088814c1422840d0488a103410a242050428a1034052308070128a403404a2840d01289101404a2208b0128)]),(96799364090382,[(18,0xd0005080684032086a100c502e410d140bc203c282a42010a0a8a05c282a208f0a0a88164282a840309048905424128403082590804209628170825890542096220908258412c14120a09024a)]),(35878112838418,[(2,0xa014c480e80530a06)]),(89980421637011,[(5,0x2840f300b9805c282a880108239805c140a60170122)]),(94421669431956,[(8,0xa010c302a60110c0a9105c302a42170c0a8820c302a20430c0ac0424240628010123)]),(94802155672086,[(1,0x290111403)]),(79218991771672,[(1,0x204990128)]),(111360586420377,[(2,0xc041c20b218150306)]),(99187170261407,[(1,0x218070244)]),(79283260037668,[(1,0x284030c04)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1745,
skip 1745,
skip 1703]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 1288] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 1288] tree1288 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupd47c5cf5e96cN0.H3 := by
  intro m hm
  change m ∈ ([1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1288

end E19InsideTwelveTwoGroupd47c5cf5e96cN7

namespace E19InsideTwelveTwoGroupd47c5cf5e96cN8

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
skip 2143,
skip 1841,
skip 1567,
skip 1567,
skip 1355,
skip 1781,
skip 1782,
skip 1745,
skip 1873,
skip 1877,
skip 2009,
finish [(48037745702914,[(48,0xa024c10a2600904289101c10a2420104288901c10a214170428d00240c0310170300c20640c0301190300a404c0c0281130300a02440c0280530300980240c02181503008415c0c0209110300821440c0340090243c405c090f08190243c0464090e90130243a044c090e8053024398024090e4201024386054090e1057024382854090e0911024382144090f40090121c405c048708190121c101c048701190121a404c048681130121a02440486600901219101c0486240701218605404861417012182444048604870121),(48,0xc2064282f01190a0ba044c282e80910a0ba014c282e60090a0b90804282f4009082bc206420af0407082bc046420ae8113082ba024420ae6009082b9101c20ae4201082b8901c20af4009050ac405c142b0407050ac0464142a9013050aa044c142a8091050aa014c142a6009050a9101c142a2407050a8505c142a1057050ad0024122310170488c101c122290130488a024c12228053048898024122244070488908041222240704888505c122210570488d002410a310170428c101c10a301190428a404c10a281130428),(48,0xd002500a710174029c206500a704074029c046500a710173004c2064c01304073004c0464c01290133004a044cc01280913004a014cc01310172203c2064880f01192203a404c880e81132203a0244880e80532203c405c840308192100c101c840301192100a404c840281132100a0244840280532100d0024480f10171203c2064480f01191203a404c480e81131203a0244480e8053120390804480f40090c0ac101c302b01190c0aa044c302a80910c0aa014c302a60090c0a9101c302a42010c0a8901c302b40090a0b),(13,0x340094809c2065202704074809c0465202740094089c405d022708194089c101d022740094048c405d012308194048c101d012301194048)]),(63994545668611,[(48,0xa012c4106501310419104c4106420910419014c41074001102ac400440ab0417102aa022c40aa5013102a9104c40aa4209102ad0004242b0417090aa022c242a804b090a9804c242a4413090a9014c242a2083090a9404c120a4053048288864120a2083048288154120a121504829404c0c2e4053030b8820c0c2e2055030b9404c092e4053024b88864092e2055024b84854092f40010141c4004050708150141c105c050701150141a04540506804b01419804c0506501301419104c05064053014188154050609050141),(29,0x308152809c105ca02701152809a0454a026808b2809a012ca02710012029c205480a704172029c045480a681152029a022c80a74001110cc400444330815110cc105c44330115110ca04544432808b110ca012c44325013110c9104c44324053110cd0004410710011041c2054410704171041c0454410681151041)]),(33280364684805,[(42,0xc800d201b4005420ac800d082b1005420ac2015082b0105420ac800d00a284153005c800c881720032083c4014820f08052083a4034820e84152083a0144820e900d110ba1054442e4107110bc2014408701051021a40344086841510219041c408720030c06a1054301a41070c068885c301a20430c06c800c283241070a0c8885c283220430a0cc800c142e8415050b9041c142e2043050bc800c122b2003030b9041c0c2f20030129a105404a641070129)]),(571712549901,[(31,0x320134084c804ca00a840d2802c804c840a840d2102c804c808a900d2022a1034808a5005120890114482340051084c400c421308071084c105c4212900d1084a10344212500510849103c421242051084901144212900d1049a10344126810910299401414224045050888424142220930508a103412125005012c8842404b22093012c)]),(35878114929426,[(11,0x240510a05c802c10ae840d04259402c10ae22010425c802c0502900f0140a10340502240701408502c0502084b0140)]),(92179445941139,[(22,0x9040c482e8049108b9040c411a21170a0a88234282b200b0902c2004240a84190902a0444240a410309028905c240a211709028811c240b200b0823a1064208e410308238845c208e208d08238845c0c1e410301428845c050a10470142)]),(106962539909273,[(4,0xa0254420e21070c0a88224302a2209082c)]),(11562473207200,[(7,0x304152085a021c8217010b09049042c108a211704228821410a212090422)]),(47863284710563,[(3,0x240410c0bc800c091618170143)]),(83824299258536,[(1,0x320174042)]),(33106457010473,[(1,0x22117024c)]),(23700250571951,[(1,0x24111024a)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1371,
skip 2185]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 1344] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 1344] tree1344 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupd47c5cf5e96cN0.H4 := by
  intro m hm
  change m ∈ ([1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1344

end E19InsideTwelveTwoGroupd47c5cf5e96cN8

private theorem E19InsideTwelveTwoGroupd47c5cf5e96cN0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := E19InsideTwelveTwoGroupd47c5cf5e96cN0.main E19InsideTwelveTwoGroupd47c5cf5e96cN1.checked E19InsideTwelveTwoGroupd47c5cf5e96cN6.checked E19InsideTwelveTwoGroupd47c5cf5e96cN7.checked E19InsideTwelveTwoGroupd47c5cf5e96cN8.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := E19InsideTwelveTwoGroupd47c5cf5e96cN0.checked
