import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupa4e7efc25db1N0

private def H1 : Prop := ∀ m ∈ [672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 1096, 1312] : List Nat).all (fun m => (([672] : List Nat).contains m || (([1096] : List Nat).contains m || ([1312] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([672, 1096, 1312] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19InsideTwelveTwoGroupa4e7efc25db1N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupa4e7efc25db1N1

private def H1 : Prop := ∀ m ∈ [1296, 1288, 2336, 3200], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 672] ++ [m])

private def H2 : Prop := ∀ m ∈ [3088, 1282, 2576, 1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 672] ++ [m])

private def H3 : Prop := ∀ m ∈ [3328, 784, 1312, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 672] ++ [m])

private def H4 : Prop := ∀ m ∈ [1104, 1344, 3080, 776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 580, 672] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 784, 1096, 1104, 1216, 1282, 1288, 1296, 1312, 1344, 2336, 2576, 3080, 3088, 3200, 3328] : List Nat).all (fun m => (([1296, 1288, 2336, 3200] : List Nat).contains m || (([3088, 1282, 2576, 1096] : List Nat).contains m || (([3328, 784, 1312, 1216] : List Nat).contains m || ([1104, 1344, 3080, 776] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupa4e7efc25db1N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([672] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 580, 672] [776, 784, 1096, 1104, 1216, 1282, 1288, 1296, 1312, 1344, 2336, 2576, 3080, 3088, 3200, 3328] [374, 0, 0, 8, 8, 8, 8, 8, 0, 0, 808, 808, 0, 0, 808, 0, 0, 0, 0, 384, 384, 384, 1568, 1842, 1568, 1568, 0, 1846, 2002, 0, 1878, 0, 0, 1746, 1746, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupa4e7efc25db1N1

namespace E19InsideTwelveTwoGroupa4e7efc25db1N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64530957620610,[(19,0x700274019a008c101e023288134049a0244c012420114088901c302a1217082881804090e02810120)]),(110211844052485,[(15,0x6800b20038802a4035082a809140289800c821620430c0682824121206170129)]),(97118274302221,[(17,0x18801c201e0422900d4206a0424c00a4205202c8904442262093102984854142208510128)]),(81493567013779,[(18,0x380099004c4056101690154207a012482062417108b88234409218010902828141212060f0142)]),(109275812907156,[(18,0x310158400c10660212900f4400a100d021e808f210b9040c808e2811140188424410a18150480)]),(98674102243862,[(14,0x3800fa00ac405e100e90114080a0134842a410d202a8a04c422620850241)]),(12371925754394,[(14,0x320138400a0424840a410910848822c4096105708298284c121204990142)]),(40912961126815,[(16,0xe005e403304198109c0405012a805120809010c500e241710258601c140e08510244)]),(73341282792864,[(5,0x140859010c108a06010144)]),(65119572842785,[(4,0xe002e802e0919042c)]),(71580764641572,[(7,0x64013020944008a004409210590480)]),(91656155280040,[(2,0x284030829)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64529766438274,[(21,0x1c009d006680230407808ca204d082680934048a014cc012420120218a044480e22010c0a841440c2204870140)]),(11217937203715,[(23,0x7000340018800c105e082b0115440aa08250116804b30099045480a22819104c88144300a121504828185c092e04950141)]),(48638505199109,[(20,0xd0016400710058082a4035083284154108a024500a24107140189064442e104d050b824540c2e0257012a)]),(70945673675016,[(18,0x3800da008c4056081e900d440a98014842e4117202b8903c442a204905058241c1086060f0247)]),(17953430286605,[(13,0x1c00bc201d201a840d41089804c840a405112078822c40a60851012c)]),(1880183839246,[(15,0x6403308178407a080d01064209120a88824411e120908258282410ae060f024a)]),(12491276006545,[(14,0x320178102c0455081e808730089042c501a24190c0184124109202850122)]),(28957526295443,[(6,0x320098405a0124820640470142)]),(3722697689236,[(8,0xc10660212880342019045c242a12030125)]),(46942409244055,[(4,0xa403c093202990123)]),(99816249893017,[(5,0x18107a406500962089024a)]),(6065770668702,[(3,0x6040e20490487)]),(111281705296287,[(2,0x302132021)]),(55222550735910,[(2,0x320094400)]),(26743567097926,[(2,0x3020b4407)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(9018913948163,[(23,0x7000340158803c2016022a88154104a022d0096601321049045480a22805104c88154300a1209048281824092e04950141)]),(48639192901125,[(20,0xd0016200b08098082a4035082a82114048a0144c006410b110b8841c4086180d050b824540c2e0257012a)]),(22890166762127,[(18,0x340038801c200e04270101500ba405d10228417410ba020d00ae220310468600c122208450144)]),(72259246643344,[(20,0xd002620270805808aa405d202a84174081a025cc0124209208490154501621030c098414c0c1e04950127)]),(108111633941523,[(15,0x70012a009408c9040c808e2117104b8811c240a10470502824240c1e02850122)]),(39456556105876,[(4,0xa2004820620470125)]),(58454531255445,[(14,0x38009810ca0834c026421320868a05c44322107090c8413c209a0845030c)]),(70586271316375,[(9,0x15007a1014840a404311038481c140e0851024c)]),(99816249893017,[(4,0xc083d02162041024a)]),(27110995634460,[(3,0x5020e2215042b)]),(85229903237790,[(2,0x302072028)]),(1212028688676,[(2,0x28801082c)]),(56741933226281,[(2,0x2880d1084)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(12945673736193,[(23,0x6401308158203c083d101a81014042a0134c0124103140a8840441121815090b8412c14320901042a81864090e0297012c)]),(99178867425795,[(20,0xd0006082b010d440aa08250116804b30099045480a22819104188154300a121504828185c092e04950141)]),(63398031502854,[(24,0xd00064017040d8109c044d08128209408ca022500926003210b90464502a240310818820c30221217082582454108a048f014b)]),(42125522711565,[(13,0x1a002c804e100f04174206a0844840a411120228904442262053012c)]),(107343102647566,[(12,0xc203e04128415404290434441220590c0b848242096090d042b)]),(63463154146832,[(4,0xc0455020640550127)]),(30083462056721,[(6,0x34015808aa2035081e24190506)]),(110644811260690,[(8,0xd005604170109440ba014c842240511100)]),(6417522721683,[(3,0x4808e20470502)]),(46607533916692,[(15,0x610030419808ca800d10028109202b88144302a121508238282c120206130145)]),(64640551354521,[(8,0xd0016080aa00940859041c44120495012a)]),(91549644510618,[(3,0x6040aa00b2102)]),(32646495450528,[(2,0x2a0170422)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupa4e7efc25db1N1.H1 := by
  intro m hm
  change m ∈ ([1296, 1288, 2336, 3200] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified1288
  · exact verified2336
  · exact verified3200

end E19InsideTwelveTwoGroupa4e7efc25db1N2

namespace E19InsideTwelveTwoGroupa4e7efc25db1N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46938771568642,[(20,0xd0026202f0407808ca8035102680934048980248402281112038605420ae1051050a824540c0204870121)]),(19525193080324,[(20,0xd0036401f08078206a803d400e8411408ca022cc01e411512078823c300a1213082182454108606130145)]),(31046981690885,[(17,0x1a002c800e200b01054806a10550122805130019041c442e20430c068285c122a06170129)]),(62128063873416,[(18,0x32005880ac1045201a88034086a0124842e4117202b8a014481e221510228280c120e08430247)]),(12687574242444,[(13,0x18805a801520168115404a9011c500a20850c00848340c2e028d0123)]),(361252336781,[(12,0xd001620070807820ba4035081a420520228844c142208510128)]),(102846272244238,[(9,0x18407908044412208f102c8482420960a09024a)]),(82858938096401,[(11,0x6022a880d402490124423218030901841240c0a04930142)]),(40276067083026,[(4,0xc042d00a62083042b)]),(55641907445143,[(4,0xa105501322805108b)]),(109152571296282,[(4,0xc2005009e204b0142)]),(58842320413342,[(2,0x2880b1044)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4144803373569,[(21,0x1900cc2056080f020f4806a2035042e810d40429802480b2281512048885c4212121708258285410aa0487014b)]),(97329523556616,[(21,0x1c006d0046081e9001440aa0434c00a4217208b90154500a240f110a884144126104105058241c1086060f0247)]),(296843325709,[(18,0x380178801c201e0222900d4206a0845021260052102901644822221510898824c20a20a15012a)]),(37075688793616,[(18,0x340099006c404e081b0115420ca085d02068097300590154502a210b0c098483c20a604950127)]),(37513101902739,[(13,0x19005c40561016840f20818905c411a18010902824240c1e02850122)]),(98671560495638,[(5,0x1c007c085d081e20850904)]),(45847167417751,[(10,0x3400b8809c0415080a809921029045c10a204990143)]),(108612342915225,[(11,0x70017020f8082a2044820e280912048883c3022060d0120)]),(38773086377370,[(7,0x64026821140499081482061807030c)]),(29361220730272,[(2,0x380150144)]),(29523778437922,[(5,0x1880cc0825101a808b0482)]),(36396400777508,[(2,0x282050480)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92107189039617,[(20,0xe0036403304074806a2035010a804d30049040c80a62815120488404242e104b050c8240410aa0487014b)]),(33207096018307,[(23,0x7000320198800c1056022a88154104a022d00966013208a901445032211910418816440aa18050904824140c2e04950141)]),(39316536595972,[(21,0x19007c201e081aa00f5003a104504328119300b904548086241110478601424261207082182454108606130143)]),(31047032022533,[(16,0xc800e200b0105420aa041d0122805130019042c442e20430c068285c122a0257012a)]),(54601941625350,[(14,0x310138209c044d401290094204a04644806210310418412c108a048f0122)]),(62214147420552,[(9,0x1c006c1045400a900d110a88114141608430247)]),(12859372811404,[(4,0xa402c410a0a01030b)]),(32444866780688,[(8,0xc2015202a8419404b8a02c092a028f0127)]),(49072151716626,[(2,0x240511100)]),(33344844824851,[(4,0xc202d009221171023)]),(30110975707284,[(8,0xe0066100301094400a043c502222110125)]),(23270159166357,[(2,0x222190826)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46938788347266,[(22,0x38013a00cd0046080f01195006a405d012680913004908048212404314088901c302a1051050a81804090e02810120)]),(90367725242883,[(18,0x340158803c105e082b02014104a020d0096601320288a064410620550c02848540c2e0497024a)]),(72267928343556,[(22,0x3800da006c803e100f02135007a801d04268099402c9805c822a240f1087860142426104305098210c0c2602870123)]),(22250226132485,[(15,0x6800b20038802a4035082a809140289802c820e2803110b84134142e0257012a)]),(18409641752840,[(19,0x7001b4015880ac2056081e900d4207a0134842e4117202b8903c442a20490c0a84804141608430249)]),(361193910541,[(12,0xe005e200708074806a1034840a410520288844c41260851012c)]),(50069714110990,[(10,0x320198407c081d0806420911048823c20960a09024a)]),(28278756943376,[(6,0x310138086a802d082e82170907)]),(75666689872402,[(3,0x6201e840d0140)]),(107866845528212,[(5,0x1820cc0424421220851028)]),(55807221742999,[(2,0x22101024c)]),(82018307813529,[(4,0xc0415009622090c08)]),(21181974078874,[(3,0x61002204b0142)]),(18164578695452,[(4,0xc08560202900f042b)]),(22769274429855,[(2,0x320192021)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupa4e7efc25db1N1.H2 := by
  intro m hm
  change m ∈ ([3088, 1282, 2576, 1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified1282
  · exact verified2576
  · exact verified1096

end E19InsideTwelveTwoGroupa4e7efc25db1N3

namespace E19InsideTwelveTwoGroupa4e7efc25db1N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90919287017474,[(21,0x1a00cd0046202f0407808ca204d040280934048980248402404314088901c411e1815082b841440c0204870147)]),(20014080557571,[(21,0x1a000c4006082f0415808aa08250116804b30099045480a62819104188154300a121504828185c092e04950141)]),(48639167735301,[(20,0xd0016200b01054806a1065082a81074048a0144c0064107120c8885c4086180d050b824540c2e0257012a)]),(72233892486414,[(22,0x3100b840bc203e041284154101a040d01064209140c890544412210d104788164302e120b08258282410ae060f0124)]),(32785771412111,[(13,0x1a001c200e082b01014408a105500ae421311018484c122208450144)]),(10686596013584,[(15,0x6100b040d8107a405d202a84173004908248212405514058483c20a604950127)]),(66664346149650,[(9,0x18105a014cc022410b202888804122e08570425)]),(37513101902739,[(5,0x144009040c422e02850122)]),(3711960270996,[(8,0xc10660416900f4401a043c808e21090145)]),(32066319297685,[(8,0xd0025201e804b108b8825c209a09050422)]),(98623767493015,[(6,0x3040b20218881c140e0851024c)]),(82224063848601,[(2,0x2810b024a)]),(38773086377370,[(2,0x2210b024a)]),(228883931551,[(2,0x288171025)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92107187460609,[(20,0xc8066102b04078107a4065101a810d4042a01348206240710808814c242e104b050c8240410aa0487014b)]),(11217937203715,[(22,0x38001a000c4006082b0115440aa08250116804b208a901445032241710868826440aa18050903824140c2e0497024a)]),(1726907325444,[(15,0x6801b200f8403c10360426a0074208a0464822a208f09028410c122a08430309)]),(22216554096133,[(16,0xd002e400710058082a4035082a821140489042c80a62043050b824540c2e0257012a)]),(88636776788232,[(7,0x7001aa00548068a014141608430247)]),(94221977561614,[(14,0x3100b8407c101e040e820340818a0644832208f08258282410ae04950129)]),(19482655481360,[(10,0x310138402c045540168417202a8a02c302610530127)]),(30083462063249,[(9,0x1a00ac805e040b01154207a043c300608490142)]),(109024155814036,[(9,0x1c00cc40560212a0034400a043c808e28010142)]),(98674123225622,[(2,0x2840f1080)]),(101464980463769,[(6,0x3800b480588454411210590120)]),(67638388282014,[(2,0x302072028)]),(1212028688676,[(2,0x288010124)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38142728885634,[(19,0x700274019a008c101e023288134049a02448402404314088823c40861815082881804090e02810120)]),(61795472081411,[(26,0x38001a00ac8006200f0417820ac0455102a82094086a022d0096601321049045480a22819104188154300a1209048281824092e04950141)]),(48639192901125,[(20,0xd0016400710058082a40350422809140289800c8216221710838810c301a0a17048a8185c092a0257012a)]),(41273612372494,[(22,0x34007900cc402e102f080f8203c081d021e808521049043c5032210d1042881642412104b05048243410ae060f024a)]),(1890779309584,[(11,0x6100b040d480ba4055042e6009202a8a054421620910829)]),(64465397900050,[(13,0x1820ac082e021290134100a014c8422405111008842c301e084b0140)]),(37203862946707,[(5,0x184059805c108e02850122)]),(12518789662868,[(8,0xe00661002880140879040c442221090125)]),(19509315375638,[(2,0x308074026)]),(108612342657177,[(4,0xe002c441210590507)]),(106275832604956,[(5,0x1c000c0855100a6005042b)]),(5728589554079,[(2,0x240430509)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(109683302491393,[(17,0x19004c101e041e81014042a01348206405914048840441121217082582854122a0499014b)]),(83434440659972,[(21,0x1a006c803e100f040d8109a803d400e8411408ca0164c02e4207208a89044411e1207082182454108606130143)]),(22250913834501,[(16,0xd001640070105420aa08450122805130019042c442e2043050b824540c2e0257012a)]),(18164954562824,[(20,0xe0036802308158207a1055021a809330029085c80aa240f110a884144092104905058241c1086060f0247)]),(41453752490634,[(17,0x18809c203e0827020d8082a102d041a810b300388424410a204904888213c0c2a04950122)]),(97083949363469,[(12,0xc400e100e840d41089081480a22411102984164142a0295012c)]),(111642365168142,[(7,0x62017080f404290434441220590904)]),(32676828456464,[(10,0x340098809c04550832821520238a02c241e10530127)]),(5091778880274,[(9,0x18807c042500a6421120288901c440220830140)]),(55399466320020,[(11,0x7003310158084a800c82064057140888214240606130125)]),(54712055414167,[(3,0x5401e0a07024c)]),(29447507222681,[(2,0x2820f1204)]),(91546423222810,[(2,0x242051405)]),(2996599118113,[(2,0x3800b0148)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupa4e7efc25db1N1.H3 := by
  intro m hm
  change m ∈ ([3328, 784, 1312, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified784
  · exact verified1312
  · exact verified1216

end E19InsideTwelveTwoGroupa4e7efc25db1N4

namespace E19InsideTwelveTwoGroupa4e7efc25db1N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46938771570050,[(20,0xe004e803340118203c0465401a90174049a0244c012420114088901c302a1051048281804090e02810120)]),(107974960448003,[(24,0xe000680031001840ac105e082b0115420aa04550116804b30099084c822a4051104188154300a121504828185c092e04950141)]),(48043910272004,[(23,0x6401f08078206c0835401ea0074208a046501328059300b9081c822a2411104786014242612070821824541086048b0143)]),(48639184512517,[(17,0x1a005c800e200b08058082a4035082a81074048a0144820e2217102186034122a06170129)]),(70729938088205,[(15,0x7002f40118801c201d201a840d21029016480a2241110898824c3006028b012c)]),(50069714110990,[(11,0x6800f100b8203c081c4412205909048412c10ae060f024a)]),(111841665721872,[(8,0xc404e022a810340239011c5016120f0823)]),(100416764400785,[(9,0x1900bc081500924049108c84124109a0605024b)]),(98467944337942,[(8,0xc1035081e808f20868a04c501a21130904)]),(107387673423255,[(6,0x3100b8082a803d201e40430428)]),(73341266015648,[(4,0xe0054808622170422)]),(47952003219753,[(3,0x6042e90051404)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(37606216270339,[(23,0x7000340018800c2056082f0415808aa1055022a808b40259804c822a4051104188154300a121504828185c092e04950141)]),(106363544249861,[(21,0x1a005c800e200b08058082a4035082282114083a024500a2600b20838885c412a20430c06824540c320257012a)]),(97329791959304,[(18,0x3800da008c103d201a810d402698014842e4055120788854420a204905058241c1086060f0247)]),(35545616003341,[(13,0x1c00bc400e100f04174206a0844840a405912078844c41260851012c)]),(58865806838286,[(21,0x1a003c801e2017080f8103a402d08068085210490434482a22091047881643016120908258282410ae060f024a)]),(63901380969363,[(7,0x640128111120b8845c300212050142)]),(11236541644948,[(5,0x18084a403c482212030145)]),(29447506960537,[(10,0x3800b8107c04150216804b108a84164141e04950120)]),(38774160056858,[(6,0x2820540498842c20a604990142)]),(18164578703644,[(4,0xc08560202600b0421)]),(58842463117982,[(4,0xc805e040e40530487)]),(46952986949024,[(4,0xc042c840608450144)]),(3540482906401,[(5,0x1410698014208e0919042c)]),(36396400941348,[(2,0x30409082c)]),(30464908460334,[(2,0x240511107)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46938788345858,[(23,0x6803340119006c405e080ea00d4409a08050126809130049080480862811120388434302a1057082882854122a06010243)]),(37605805229443,[(22,0x340018800c1055100a808b40259804c822a4051140c8906442322083102c88154300a121504828185c092a02830124)]),(72302288083204,[(18,0x3400d9007c20060426a0074802a026500b2600f208a8903c411e180509028410c120208430309)]),(4658040087557,[(17,0x1a002c800e200b04194806a10550422600b20838a00c442e104d050b8245409320257012a)]),(23115709908232,[(11,0x61006900d40249085c80ae221510428811430060a0b0247)]),(2523650329225,[(13,0x1900ac200e081f02194802a20150432420b090c8210c092a0299012a)]),(19380027038990,[(12,0xc402e101f0209420aa080c5032208f102c8605c2416090d042b)]),(94369429372303,[(7,0x5402e881140448880c208608450144)]),(63463128978960,[(5,0x15005a105c841240550127)]),(30083462056721,[(6,0x302054801a103c423208490142)]),(13887880282898,[(2,0x3020b2028)]),(107446539915798,[(2,0x308071089)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(56921894183425,[(16,0xc8066102b04078107a4035101a8101402690164502a2409090b8285410aa0487014b)]),(72790588359171,[(23,0x7000340018800c105e082b0115440aa08250216808b40259014c50322417104188154300a121504828185c092e04950141)]),(73744991818756,[(18,0x3200d8403c084d401ea0074208a04650132805921038903c411e1207082282454108606130143)]),(101415751034373,[(16,0xd0016400710058082a4035082a821140489014c4086180d050b824540c2e0257012a)]),(13931466281738,[(18,0x3800ba003c203e020aa00b4802a0834840e4057140489054441a2049082b82444109e04950122)]),(9163812975629,[(10,0x31003820ba4035081a810921028a01c41161811012c)]),(37058512984590,[(5,0x11047881642412104b0504)]),(81055340191248,[(4,0xc1036022a120f0829)]),(82858812224657,[(2,0x302050c01)]),(13990909207058,[(6,0x3100f8206a022d00a622010425)]),(47692828033172,[(8,0xc4056083301095001a200440a218150125)]),(92668887441561,[(3,0x70016a0090507)]),(91549644710426,[(2,0x222050c03)]),(2257875635227,[(7,0x5102288074208a0444842a22070821)]),(23656715211422,[(2,0x302071024)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 580, 672, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 580, 672, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 580, 672, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupa4e7efc25db1N1.H4 := by
  intro m hm
  change m ∈ ([1104, 1344, 3080, 776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1104
  · exact verified1344
  · exact verified3080
  · exact verified776

end E19InsideTwelveTwoGroupa4e7efc25db1N5

private theorem E19InsideTwelveTwoGroupa4e7efc25db1N1.checked : E19InsideTwelveTwoGroupa4e7efc25db1N0.H1 := E19InsideTwelveTwoGroupa4e7efc25db1N1.main E19InsideTwelveTwoGroupa4e7efc25db1N2.checked E19InsideTwelveTwoGroupa4e7efc25db1N3.checked E19InsideTwelveTwoGroupa4e7efc25db1N4.checked E19InsideTwelveTwoGroupa4e7efc25db1N5.checked

namespace E19InsideTwelveTwoGroupa4e7efc25db1N6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 265,
skip 807,
finish [(108052070545921,[(22,0x3800f900cc2056080e8085402698024a0064403210c9040c80b22815120488404302a104b050a82164090e0299012c)]),(59582634933634,[(19,0x700274011880ca024d012280533004908048212404314088901c302a1051050a81804090e02810120)]),(40889701992963,[(16,0xc401e082f02014041a012cc026501322099082480a22819104188154242a0617024b)]),(66218198471684,[(25,0x1c006d0036401f08078206c084e021aa0074109a026500b26017280b91044880e411712088843c300a121308218284c108606130123)]),(5926178478343,[(13,0x1c004d005d40268203202b881543012120305018213c091202810124)]),(80291522248968,[(13,0x1c006c4056102b040f40269105c842e4117202b88854409208430247)]),(18486048174349,[(14,0x380178801c201e022282112102904144226209310298416410a2048b012c)]),(107980905290254,[(11,0x6403310078407a080d01064209140c88824411e180b0825)]),(1899067760144,[(8,0xd0026202708058086a802c841240551405)]),(76010278863634,[(3,0x6021222010140)]),(38586742491284,[(3,0x6803250171108)]),(22784144577046,[(3,0x6802a20850504)]),(27718955868575,[(2,0x320192021)]),(91951410185130,[(2,0x32011014a)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 807,
skip 807,
finish [(12852155505155,[(19,0x7002b1007840ac105e040301154045a012cc026501322099082480a2281910868826440aa1215024b)]),(4648011994116,[(24,0xc8036201b08078109a022d010e805940239805c88224407208b89044421e18050a028484c20860a1304218184c051602870123)]),(98124385761544,[(22,0x3800d900ac2056081f0215808aa4035081e600528008a054481e2115104a88124282a120105018210c09260295012a)]),(18163884241165,[(20,0xe004620070807820bc0445201a840d220290854820a405912078824c40a6140f050882144052202590128)]),(73908512462352,[(17,0x1a004c8036022a9015420ca025d008e4209208490154500a18130a0c8483c20a604950127)]),(81714758124435,[(6,0x2901528019011c411a20470307)]),(108955839121556,[(7,0x68033010914008900c42120a0b0145)]),(102498737066518,[(2,0x340151042)]),(45818719843480,[(7,0x6082f011714098821c408e1803030c)]),(36480647741855,[(2,0x380170c03)]),(39145180043556,[(4,0xd003c412210590424)]),(94268804085160,[(2,0x340091029)]),(18263050035497,[(4,0xe0006080e10430303)]),(106494168817208,[(2,0x340070301)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(72865820457473,[(21,0x1c007c8066102b04074806a085d010a804d30049400c8806421920818a0544202205308258285410aa0487014b)]),(39258845664642,[(20,0xe004e802308198203c0465202e80914029908048212404314088823c302a1417082881804090e02810120)]),(67277981059587,[(18,0x320018803c1006040282094041a012cc026501322099082480a22819104188154242a0617024b)]),(57428546327556,[(19,0x6801b200f8403c084d040e8087300b91044880e4117108786014280a121308218284c108606130123)]),(106679935533320,[(14,0x3800da00ac103e022a900d40269801480aa2215102485004141608430247)]),(17940545385485,[(11,0x6800b10032808901145022211110498814c30060859012c)]),(2783728176526,[(9,0x18803c041d0412410f10428816424160a090144)]),(3539744695824,[(3,0x6022a50092204)]),(12508053227668,[(12,0xe0066202b08018084a0214a02a441720819011c442218150901)]),(23333899866646,[(4,0xd0056042e90111104)]),(106412786725017,[(2,0x22209082c)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 1567,
skip 487,
skip 2145,
skip 1567,
skip 1567,
skip 491,
skip 2213,
skip 399,
skip 1778,
skip 495,
skip 1873,
skip 1877,
finish [(22239612410884,[(22,0x3400d9007c201e081b010d5007a801d01168059300b91044880e411712088843c300a121308218284c108606130145)]),(99393416186119,[(16,0xc40260822a0134208a024d00a66009220b9013c502a1203050181244091202810124)]),(571576005645,[(20,0xd0016402710038403a4035081a501122079081480b22411110a8844c412620530a078285414220847012c)]),(79732201904913,[(17,0x1a00ac805e200701154207a0124a02e410b202488464301a1049042b81814092602850122)]),(39726311265042,[(13,0x18205c042d2026808b4029908448416410b11008820c281a060b0140)]),(90813963999764,[(13,0x1820cc04654006808f300894054842e4103140088844302a06130125)]),(57387905492375,[(8,0xd002e2016901330009081450021045024c)]),(61762850893848,[(9,0x18408c105e022e410f10438811c30060615024c)]),(98053298889119,[(3,0x5012a204b0907)]),(14311277442464,[(2,0x220510144)]),(83125645154596,[(3,0x4842a2091082c)]),(81710287831078,[(4,0x8a03c441e14090246)]),(57429577753256,[(4,0x9800c442e140b0829)]),(27059143057705,[(2,0x2a0090a02)]),(81975037928879,[(2,0x220930902)]),(33027577753935,[(2,0x250091209)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 503,
skip 2185,
finish [(90919253424130,[(21,0x1a008c405e10330407808ca405d0402808f3004908048212404314088901c411e1815082b84144142a06010243)]),(21648248506883,[(19,0x6200f0815820bc0806022a82094041a012cc026501322099082480a22819104188154242a0617024b)]),(71718172530948,[(22,0x3400d8403c084e022a90074109a021d008e601722089101c822e210f10438811c280a120508218284c108606130248)]),(45511760782085,[(16,0xd0016200b04194806a1065082a809140289102c820e2803120c8885c301a140d012a)]),(36551734606088,[(15,0x6200308158207c0455081e600528009085c481e22150a0a84804141608430249)]),(9230213297165,[(13,0x1880bc201d201a840d300994044840a221510898824c40a61803012c)]),(12335838242320,[(9,0x18107c0455083240550c098506420a604950127)]),(66114590331666,[(16,0xd0046102b020b8084a404d081a805330089102c82164051120388804281a084b0140)]),(2853017012756,[(9,0x1880ac1064a02e4057140888424408618150145)]),(98624842801559,[(3,0x4440e1045014c)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 580, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 580, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupa4e7efc25db1N0.H2 := by
  intro m hm
  change m ∈ ([1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1096

end E19InsideTwelveTwoGroupa4e7efc25db1N6

namespace E19InsideTwelveTwoGroupa4e7efc25db1N7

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
skip 2143,
skip 1841,
skip 1567,
skip 1567,
skip 1845,
skip 2001,
skip 2066,
skip 1745,
skip 1873,
skip 1877,
finish [(13625068108289,[(48,0x9100c142a2101050a8814c142a104b050ac20540c32900d030ca20340c32804d030c980240c325003030c8a0540c322101030c8814c0c321815030c8412c0c3320190243c2054090e900d0243a2034090e82170243a0134090e600902439400c090e2815024388404090e2053024386054090e104b024382854090e804d014b9100c052e2815014b88404052e2053014b86054052e104b014bc205404b30407012ca403404b2880d012ca021404b26009012c9400c04b24403012c8a05404b22101012c8605404b20487012c),(33,0x304074026a20348806804d2201c101c502a804d140a9100c502a804d10809100c420308151029c101c40a6880d10299100c40a720190c0ac101c302a804d0c0a98024302a44030c0a88404302a20530c0ac8064209708150825c101c2096880d0825980242096440308258a054209621010825c8064142b0407050aa4034142a804d050a98024142a5003050a)]),(55201764259842,[(37,0x308192021c101c8086881520219010c5022805310479010c411e40430c0a8823c302b08190a0ba2054282e80530a0b9010c282e28110a0b8823c282e208f0828c405c142a4043050a8823c142a1417050ac405c122b0407048aa014c122a4201048a9010c122a208f048a8505c122a1051048ad00440c03101703009010c0c02208f0300824540c0340110243c405c090e420102439010c090e09150243)]),(35406781973891,[(19,0x24051108c910544106804b090a90144242a2819090a88464242a2083090a88164242a601304829404c120a4415048288154120a1215048290144050609050141d00040493100101248820c049209050124)]),(46061516432389,[(15,0x2440b110bc800c2832600b0a0c8885c283222170826c800c122a900d048a8885c122b2003030b9041c0c2e4107024a8885c092b2003012a9041c04aa1419012a)]),(19817174762760,[(3,0x2804d110a9015c442a20450a00)]),(6915254389385,[(12,0xc80541087100f0421c103c108690050421980041086500d04219082c1086410b04218486410861219024a8210c092a0843014c)]),(17627135151374,[(6,0x88434282a210d042b8821410ae1415042b8215c0c1e14150144)]),(81165000704915,[(2,0x9100c240a44030423)]),(20204684888596,[(1,0x222110c0a)]),(20558292721815,[(1,0x3400b0424)]),(41975877216540,[(1,0x22215042b)])] [(0,[(19,0x0)]),(0,[(21,0x7da7da7da7da7da7da7da0007da7da0007da000000000000000000000000000)]),(0,[(24,0x7da000000000000000000000000000000000000000000000000000000000)]),(0,[(20,0x7da000000000000000000000000000000000000000)]),(0,[(18,0x7da0007da7da000000000000000000000000000000)]),(0,[(20,0x7da0000000007da0007da7da000000000000000000000000000000000000)]),(0,[(17,0x7da0000000000007da0000000000007da000000000000000000)]),(0,[(16,0x7da0000000007da0007da7da0000007da7da000000000000)]),(0,[(15,0x7da7da7da7da7da7da0007da0007da000000000000000)]),(0,[(17,0x7da0000007da0007da7da0000007da7da000000000000000000)]),(0,[(16,0x7da0000007da7da7da0000000007da7da000000000000000)]),(0,[(13,0x7da7da0000007da7da0007da7da7da0007da7da)]),(0,[(14,0x7da7da7da7da7da7da7da7da0007da0007da7da000)]),(0,[(14,0x7da7da7da7da7da7da7da7da7da0007da0007da000)]),(0,[(12,0x7da7da7da7da7da7da7da0007da0007da000)]),(0,[(13,0x7da7da0007da7da7da7da0007da0007da7da000)]),(0,[(9,0x7da7da0000007da7da0007da7da)]),(2010,[]),(2010,[]),(0,[(9,0x7da7da7da7da7da0007da7da000)]),(2010,[]),(2010,[]),(0,[(6,0x7da7da7da7da0007da)]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[]),(2010,[])],
finish [(46405646073218,[(48,0xc04640c0288150300a023c0c02804303009010c0c02281103008823c0c0218150300841440c0209150300d0024090f08190243c0464090e88150243a010c090e420902439010c090e2811024386054090e1051024382854090e09150243d0024050308190140c101c050301190140a20540502804301409101c0502404301408a0440502181501408505c05021051014082454050340090120c2064048304070120c0464048288150120a023c0482440701208a0440482208f01208605404821417012082454048204870120),(48,0xc0464302a808f0c0aa010c302a44070c0a90824302a40430c0a8823c302b40090a0bc2064282f01190a0ba2054282e808f0a0ba010c282e42090a0b9010c282e28110a0b8823c282f40090828c206420a304070828c046420a288150828a023c20a2440708289082420a2208f0828d0024142b0407050ac0464142a808f050aa010c142a4407050a9010c142a208f050a8505c142a1051050ad0024122b0407048aa023c122a8043048a9101c122a4209048a9010c122a208f048a8505c122a1051048ad00240c0308190300),(46,0xd0025102b0407440ac0465102b40094047c2065011f04074047c0465011f40094021c2065008704074021c0465008708192203c0464880e88152203a023c880e80432203c2064841304072104c0464841288152104a023c841280432104c2064808704072021c0464808688152021a023c808740091408c101c502301191408a023c5022804314089101c5022420914089010c502340091047c2064411f04071047c0464411e88151047a010c411e4407104790824411e40431047d0024302b04070c0a)]),(61795522413059,[(48,0x9104c44324053110cc40044106810d10419404c41074001102ac400440ab0417102aa201440aa810d102aa022c40aa5013102a9104c40aa4209102ad0004242b0417090aa2014242a810d090aa022c242a804b090a9804c242a4413090a9014c242a2819090a8820c242b100104829804c120a5013048288864120a2055048284854120b1001030ba04340c2e6013030b9404c0c2e2055030bc4004092e810d024b9804c092e5013024b88864092e2055024b84854092f10010141a04340506601301419404c050620550141),(37,0x310014402d0005021b10014086c105d021b10014045c4005009710013009c105cc02701153009a2014c026810d3009a022cc026804b3009c105ca02701152809a2014a026810d2809a022ca026804b2809c40048826810d2209c40048412810d2104c400480a6810d2029c40045032810d140c9404c50334001110cc400444330417110cc045444328805110ca04344432808b110ca012c44325013110c)]),(28593093182728,[(48,0xc8015100720054086c8015009a900d300bc8014881e900d2207c8014842e900d210bc8014822b040f208aa4034822a8803208aa0134822a900d140290454500a900d110aa4034408a41151022c80142802810d0a009805c280241150a0088854280220450a00c80141406900d0501a043414066017050190454140620450501c80141087040f0421a40341086810d04219805c1086440f04219085c10864115042188854108614010421c80140c1e900d0307904540c1e08430307c8014091e900d024790454091e08430247),(2,0xc8015201b040f4806)]),(13265840346252,[(28,0xd0035201701094805c8015011b20052808c40248222808d208890444442f20050c00a0454300241110c008885c30031009050694044141b400d0420c4024108301090420a0234108250110420c8014051a900b014690444051a08410146c8014048f10090123a402c048e8115012394044048e41110123)]),(4420003247117,[(25,0x308074806c201d021308073002c201ca00b20132022a4034808b0807110ad0014422710031089c201c422704171089a40344226808b1089940144226440f108990814422640451089a40344127080710298844c142320130488a40341222211302459801404b22113012c)]),(97897907883278,[(18,0xc203c821a410d104788434282b20190904c203c2412410d090488434241220590904c80642096810d082590434209622090825884342096210d042b8823c10ae1209042b884340c1e210d0144)]),(39176555080466,[(1,0x2600b0c07)]),(57291285505431,[(3,0x30105090398004208a28090822)]),(105863045324953,[(1,0x221070c0a)]),(109691590216218,[(1,0x280511084)]),(55533049586334,[(2,0xc043c409220490c05)]),(10742539828640,[(1,0x2880d1082)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1745,
skip 2183]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 580, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 580, 1312] tree1312 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupa4e7efc25db1N0.H3 := by
  intro m hm
  change m ∈ ([1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1312

end E19InsideTwelveTwoGroupa4e7efc25db1N7

private theorem E19InsideTwelveTwoGroupa4e7efc25db1N0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := E19InsideTwelveTwoGroupa4e7efc25db1N0.main E19InsideTwelveTwoGroupa4e7efc25db1N1.checked E19InsideTwelveTwoGroupa4e7efc25db1N6.checked E19InsideTwelveTwoGroupa4e7efc25db1N7.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := E19InsideTwelveTwoGroupa4e7efc25db1N0.checked
