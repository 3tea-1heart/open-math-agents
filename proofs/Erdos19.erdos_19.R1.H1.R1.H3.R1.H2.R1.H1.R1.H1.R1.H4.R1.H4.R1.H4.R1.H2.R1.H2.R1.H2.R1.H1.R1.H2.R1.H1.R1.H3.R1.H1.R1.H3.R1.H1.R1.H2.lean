import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup63ebc44e0c6dN0

private def H1 : Prop := ∀ m ∈ [648, 200, 2312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H2 : Prop := ∀ m ∈ [642, 2184, 2320], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H3 : Prop := ∀ m ∈ [770, 584, 328, 2568, 2688, 2816], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H4 : Prop := ∀ m ∈ [776, 784, 2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([200, 328, 584, 642, 648, 770, 776, 784, 2184, 2312, 2320, 2568, 2576, 2688, 2816] : List Nat).all (fun m => (([648, 200, 2312] : List Nat).contains m || (([642, 2184, 2320] : List Nat).contains m || (([770, 584, 328, 2568, 2688, 2816] : List Nat).contains m || ([776, 784, 2576] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([176] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 84, 176] [200, 328, 584, 642, 648, 770, 776, 784, 2184, 2312, 2320, 2568, 2576, 2688, 2816] [96, 0, 4, 4, 4, 100, 0, 16, 16, 16, 112, 0, 0, 867, 0, 867, 0, 867, 0, 0, 867, 867, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 384, 0, 867, 0, 0, 867, 867, 0, 0, 867, 867, 0, 0, 8, 8, 8, 8, 8, 8] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup63ebc44e0c6dN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup63ebc44e0c6dN1

private def H1 : Prop := ∀ m ∈ [648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H2 : Prop := ∀ m ∈ [200], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H3 : Prop := ∀ m ∈ [2312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([648, 200, 2312] : List Nat).all (fun m => (([648] : List Nat).contains m || (([200] : List Nat).contains m || ([2312] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19StarGroup63ebc44e0c6dN0.H1 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([648, 200, 2312] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19StarGroup63ebc44e0c6dN1

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup63ebc44e0c6dN2

private def H1 : Prop := ∀ m ∈ [3328, 832, 1312, 2336, 3104, 2240, 2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 648] ++ [m])

private def H2 : Prop := ∀ m ∈ [1344, 3136, 770, 772, 2624, 3200], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 648] ++ [m])

private def H3 : Prop := ∀ m ∈ [1282, 2368, 1288, 2312, 3080, 784, 2592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 648] ++ [m])

private def H4 : Prop := ∀ m ∈ [1284, 2816, 1296, 2320, 3088, 800, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 648] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([770, 772, 784, 800, 832, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2240, 2312, 2320, 2336, 2368, 2576, 2592, 2624, 2816, 3080, 3088, 3104, 3136, 3200, 3328] : List Nat).all (fun m => (([3328, 832, 1312, 2336, 3104, 2240, 2576] : List Nat).contains m || (([1344, 3136, 770, 772, 2624, 3200] : List Nat).contains m || (([1282, 2368, 1288, 2312, 3080, 784, 2592] : List Nat).contains m || ([1284, 2816, 1296, 2320, 3088, 800, 1216] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup63ebc44e0c6dN1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([648] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 84, 176, 648] [770, 772, 784, 800, 832, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2240, 2312, 2320, 2336, 2368, 2576, 2592, 2624, 2816, 3080, 3088, 3104, 3136, 3200, 3328] [0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup63ebc44e0c6dN2

namespace E19StarGroup63ebc44e0c6dN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72414802551552,[(18,0x31015840bc0856022a900d4209a084d00ae4411204b8a02c440e210f0c068420c0912024700c2)]),(91011894005762,[(21,0x1a008c405e080f01194809a0805022680934048a014cc012420120449010c5022240d10468423c2086090500c7)]),(45130850672773,[(14,0x34015820ca1045020e600321058a00c483222170c0684134122a0481012a)]),(66701833603722,[(22,0x340078209c0836020a90054405a042cc0124407210390204441a2109104288124301e1081082b8215c092a024d0122)]),(3892348878996,[(19,0x6202b0819820cc082e021288034105a040d011e600324019105c808e221110848840c300209030125)]),(102403474514327,[(9,0x18805a1015041e80992021882041092049900c2)]),(84236659992729,[(2,0x2880b00c3)]),(26539756542236,[(9,0x18400c0855100a840d24088904c2086085700c3)]),(19526333304221,[(6,0x29003408c9205c410e10830246)]),(1665676382623,[(9,0x18807c205d0426809524019080c4096091700c0)]),(45329900935460,[(2,0x280492407)]),(89651547547686,[(2,0x308112044)]),(76501172784552,[(5,0x18406a100d00a620851029)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree832 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(58540962614529,[(18,0x3400f9004c101d201a810140269100c81064059110488404410a108b08258214c090a025300c0)]),(21639573820546,[(21,0x1a008c405e080f01195009a404d102684134089a02448402408920218903444222111104688144212e10430120)]),(22037807668228,[(19,0x6801b200f8403c10360426a0074400a104500b24407210b9022c481e208f08428411c122a084300c5)]),(97907432915077,[(20,0xd002e0832900d4408a104504228051220c9082c81024053104a8814c301a10950826824240902025500c3)]),(49109647559306,[(16,0xc804e101f020d8082a4015021644071106884244092180f082b8244410ae04950122)]),(47872814219412,[(12,0xe0066202b08015001a023c882e4047110888424300209030125)]),(72034387005855,[(16,0xe005e4033100f8109c040540168213404a9080c8086241710808812c210a048500c0)]),(46375397692064,[(10,0x3100f8802c2056022a820d4043a0134482e180f0422)]),(30295719025575,[(3,0x7000a240d1046)]),(35980289680556,[(2,0x380090828)]),(38059056841133,[(2,0x3800d0422)]),(62228750423220,[(2,0x380052048)]),(24197086631991,[(2,0x340154041)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified832 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 832] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 832]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 832]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 832] tree832 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(76110600086785,[(20,0xd003e401304074806a2035042e810140269206488062815110b884044092108b08258214c090a025300c0)]),(89111341990021,[(18,0x3400b820ca40350422805130019082c81022803110b8841c301a10950826824240902025500c3)]),(57905690249866,[(22,0x340078407c104e041b01054802a202d0216600922039081c501e2109104288124301e1081082b8215c0902024d0122)]),(3892348878996,[(20,0xe0066202b0801820cc04251006810340429800c9006441720238a00c44222103102386004120604850125)]),(82160677889176,[(19,0x7002320178801c205e042f01174801a022500924801210a90204809a20470c0984244209a09110426)]),(110795796656281,[(8,0xe002e041f01054805a082c412e109700c3)]),(65154923156890,[(4,0xd000d021280912041)]),(88387285426460,[(3,0x6102e404300c3)]),(1734395877791,[(4,0xc403d0426404300c0)]),(80855589265446,[(4,0xc2045100282192044)]),(3907439958951,[(4,0xa011c808e208d0485)]),(74430091199402,[(2,0x310111046)]),(2861800114605,[(2,0x248071041)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2006606684544,[(19,0x70027100d840ac085e022aa00f4209a084d00ae60112405908448122220710878605c2106048900c2)]),(111293898450177,[(17,0x1a007c085d201a880d4080a013490324403140a888244202108b08258214c090a025300c0)]),(53926968852613,[(16,0xd002e1012900d4208a084500a26003210590204500622170c068413412120481012a)]),(57905337928330,[(19,0x6800f080f8082a40151016810b30049101c840e408110428815c301e1081082b8243c109e04950126)]),(37223051534480,[(17,0x18806c2016041b0115420ca040d012e4809210790154502a220f10818414c0922024f00c8)]),(3892348878996,[(16,0xe003e202b01095001a2005081e808f30089200c882e404714088811c300209030125)]),(84236659992729,[(10,0x3800b8107c04152016840b40258825c4082181100c3)]),(12206569477530,[(6,0x340135005a08450122204b0829)]),(45769597111709,[(10,0x380058801a803d041e481722068821c208209170420)]),(54613940146591,[(8,0xc084d202a8415404a9010c210a09170428)]),(36875124154406,[(3,0x5043240491049)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72409710666112,[(17,0x1880ac205e042b01155007a084d020a805730089202c8422409111038843c2106048900c2)]),(14537948931329,[(19,0x6801f2009810ba4035101a8101402692064880e28151204884044092108b08258214c090a025300c0)]),(47031370110082,[(21,0x1a008c405e040301195006a404d102681134048980248812408920218a044481a208d08478410c120a024100c7)]),(1150410719365,[(17,0x1a005c2025201a8211404aa0144c006420b20408a00c442e180d082682424092a025500c3)]),(57905287596682,[(13,0x19004c203e020a880b408598024880e4207110688214301e090f0427)]),(79375786757133,[(16,0xc400e100f0215808ba0845011648112202901144822221510498814c300e09110247)]),(3892348878996,[(5,0x15001a0214808e21090c00)]),(13867915815321,[(2,0x2804b104b)]),(1837382013343,[(10,0x3200b8807a802d042e809521019010c482e204b0428)]),(1315644872996,[(2,0x2408f1026)]),(89651682353190,[(4,0xa08648112240d0428)]),(92022251979690,[(2,0x32011204b)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 3104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 3104] tree3104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2006606690816,[(17,0x1c009c105e042f01155007a104d0426805730089202c8422409111038845c2106024700c2)]),(32130134975105,[(17,0x1a007c80260202900d4406a0405009a481922018a0544812210110248214c090a025300c0)]),(55261887300099,[(20,0xe0006082f0215440aa0824c026481322099084c80a22819120c8846441062059102a8241410a2049700c6)]),(29176043314180,[(16,0xd0036401f040d8106a801d203288014208a0164c02e4217204b8903c411e09150421)]),(61619255124101,[(17,0x1a002c1066042f01054806a10450422600322059085c5006221708268245410a6049900c3)]),(57905740581514,[(17,0x1a003c104e0222880b408598024880e42072040888344212208510248420420ae08570126)]),(70458096687373,[(4,0xc0425201a81092028)]),(12484054024723,[(6,0x3200b5004a08241212048f0122)]),(74261093056660,[(14,0x34017820cc04254006808f30089200c882e4047140088844421209030125)]),(49052287903897,[(2,0x32009084a)]),(65051843941786,[(10,0x320138102a802d0122480721099020c5016204b0829)]),(3007289002907,[(9,0x1c008c804e042a841140879011c210610430487)]),(72034387005855,[(3,0x5012a24170842)]),(62888296061220,[(4,0xa10145002204d0848)]),(24450463473701,[(2,0x224110829)]),(54467310198822,[(2,0x280930428)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4205630464256,[(19,0x70027200f880bc2056082f01155007a104d0426805730089202c8122220f10828605c210604890123)]),(84905619371265,[(18,0x3800d9004c101d201a880d4080a013490324403140a888244202108b08258214c090a025900c0)]),(27538714951813,[(16,0xc1065202284114108a041d00a2600320408a00c442e180d0826824240902025500c3)]),(38613067075590,[(17,0x19005c404e081a84094044a01149016440120478a054440621190c0884114122a084500c5)]),(82533495382408,[(21,0x1c006c80162023040f5002a2055041a804d24019105c812e409520248903c442a20450c018241c1086048f00c9)]),(1385593047305,[(17,0x18401c103e021e88054202a08550222805524019102c809620810c01841241086025500c8)]),(5129182448266,[(9,0x18407c0415200a880b40859802440921081042b)]),(44049626411277,[(17,0x1c00bc400e100f01178088a4035081a40511209890444226209310298424420a20911012c)]),(30280627945620,[(7,0x61003010940479804480ae28010125)]),(29982228883609,[(2,0x2a009082c)]),(48043773449626,[(3,0x50122240b1025)]),(3026705730587,[(6,0x3101940879011c48261081048b)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN2.H1 := by
  intro m hm
  change m ∈ ([3328, 832, 1312, 2336, 3104, 2240, 2576] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified832
  · exact verified1312
  · exact verified2336
  · exact verified3104
  · exact verified2240
  · exact verified2576

end E19StarGroup63ebc44e0c6dN3

namespace E19StarGroup63ebc44e0c6dN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5741857099009,[(18,0x3400f9004c101d201a82174086a013490324403110488424410a204908458412c10a6048500c0)]),(65620080874626,[(22,0x34011880bc101e023290134209a044d012260092100902248086240d110888444411a20510c0b8425c208609050120)]),(45130874814597,[(19,0x7000b08054806a10450422805130019102c84164081120c8885c412a10950826824240902025500c3)]),(9007009221645,[(15,0x7002f10038403c045d04228109240891014808a240f10848814c300e048f012c)]),(18844609792273,[(19,0x6802b2019900bc2056042a840f4087a021c90224091202b890644232180308438415c1092049300c5)]),(65438979303955,[(6,0x3200b880a9805c120208470122)]),(12688441901204,[(3,0x5011e44171108)]),(3064565933208,[(11,0x620070217808ba400d01128049300890854408e09110426)]),(31460101793945,[(7,0x6400b020f402591054841e20970c08)]),(46375313805984,[(2,0x380150422)]),(36506459478308,[(2,0x3100900c9)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(77357487831552,[(18,0x31015810ac0455401e900d4209a084d00ae60112405910448422409111038845c2106024700c2)]),(40926227997313,[(17,0x1a001c8066080e900d4080a013490324403140a89024420220490c058214c090a025300c0)]),(48027894857730,[(23,0x6802310178203c0465401a90134100a044d012680914029980248402408920218a044481a208d0c0b8425c208609050421)]),(90480619127299,[(13,0x18800a0824c0264813220a9014442322083102a82414092e025100c6)]),(45130850705541,[(13,0x1a00ac10650822810722059082c5006221708268245410a6048100c0)]),(110682298714762,[(15,0x6041b0105420aa042c840e4081110688424410a20490c018420420ae0857024a)]),(8905037138957,[(8,0xc804d4026820d240890114442a09070247)]),(23787979783313,[(10,0x32017810aa103d010e4811210290244483221190843)]),(47872814186644,[(3,0x5011e22110125)]),(2764681874459,[(6,0x32013810ca1044808e1043048b)]),(28178486217501,[(2,0x248170820)]),(98422666072479,[(3,0x5010a44031025)]),(554348455226,[(2,0x302031408)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(58516933453057,[(18,0x3400f9004c101d201a880d408092064880e4217140a890244202108b08258214c090a025300c0)]),(22587966036996,[(19,0x6801b200f8403c10360426a0074400a104500b24407210b9022c481e208b08428411c122a08430129)]),(97901662642309,[(16,0xd002e0832900d4208a084500a24809220590204500620810826824541092049900c3)]),(5129182448266,[(21,0x1a003c203e0827020d8082a802d200a880b40859101c840e220d108488214301e1081082b8215c092a024d0122)]),(39075613687956,[(18,0x38019880ac2006083301095001a0425011e4803220b9082c5002241111058600420aa09030125)]),(31460101859481,[(15,0x70017020f8082a80252016840b40259204450222209108a8825c3022109700c3)]),(63967583736480,[(16,0xc8056201f1005840ac0455041a810b4043a0134810a241711048845c301e08450240)]),(74306328264867,[(4,0xe004e202a084b00c2)]),(71718216206628,[(5,0x18804a2005080a8205084c)]),(5757985653029,[(2,0x3081500c3)]),(39091812047783,[(3,0x6800b02014044)]),(30381311361962,[(2,0x3100d1045)]),(38045903505837,[(2,0x3800d204a)]),(64636384883143,[(2,0x380050248)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91400682621441,[(21,0x1a007c8066102b04078107a80352032880d4080a01349032440310808814c302a108b08258245410a6048500c0)]),(27617950803974,[(22,0x340139009c802e2027040d8109a10250412808940229202c88024201140a8880c42321811082582454108a048f00c7)]),(31979714651400,[(20,0xe0036400b10118207c0845400a900d440aa0435009a480320248903c4416204508408241c1086048f00c9)]),(53601532301449,[(15,0x7001f080f8087a4015100a8085402a9082c80962803120088444302a1049024a)]),(13925275470474,[(21,0x1a003c203e082701055005a8015200a880b4085a0214880e42071106884244092180f08408215c092a024d0122)]),(90859600663959,[(11,0x6202701054202a083d021e404314028424c1212024700c2)]),(31460101859481,[(6,0x3800b8082a102c902244150120)]),(57418140625947,[(5,0x1a002c804d042224130124)]),(1665554485663,[(3,0x5082a82131025)]),(54467310198822,[(3,0x610228401410c)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(107559722957312,[(20,0xe004e401f1017820bc085e022aa00f4209a084d00ae600f210890244440e21170c0b8420c120a024700c2)]),(84929241680513,[(17,0x19004c101d201a880d4080a013488064083202c8a054441221010c0582154090a025300c0)]),(12945754740098,[(21,0x1c009c101e023301115009a404d102a81134049a024500a6600921009022480a2280d120688234208609050120)]),(108072805171715,[(19,0x700031001820bc0855102a820930099105481064051120c8846441062059102a86014120a049700c6)]),(13233124727172,[(8,0xc0835400e88014208a0164880e208f0248)]),(106699232051333,[(11,0x50822821130019102c842e2803110b8413410a6048100c3)]),(98131904203017,[(10,0x3800f9000c043d080a441320258900420920843024a)]),(44089409227789,[(7,0x62006900d408490854412620530423)]),(32584072805521,[(8,0xc805e040a8087120c88464300610870424)]),(91853279101076,[(4,0xa800d011e44131108)]),(11673796944280,[(10,0x31017810ba400d01128049220c90134500e10910826)]),(47574414928025,[(4,0xa8024422a10590420)]),(36974579239709,[(6,0x3020b808ca203d023220450848)]),(36850014917023,[(2,0x280951025)]),(3612643328418,[(2,0x284011028)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2624] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2624]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 2624]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 2624] tree2624 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5741855909121,[(20,0xd000e401304074406a0865021a8099402692064880628151204884044092108b08258214c090a025300c0)]),(48130076497282,[(18,0x340118203c0806020aa00d440aa044d0122805330049022480862811120688234208609050120)]),(109531533518854,[(18,0x3200b8206c084d081282094044a01149016440121008a054440621190c0884114122a08450247)]),(75497909848714,[(20,0xd001e101f020d8082a202d041a810b22039081c8102220d1084882144092180f08408415c10ae04950122)]),(35396110359565,[(12,0xc804e100f01174108a01649022404512088884c412618070247)]),(67631417504275,[(12,0xc802e1002a009420c9103c811a2209104b8211c091a024500c8)]),(3892340490388,[(6,0x308194105a023cc02240571084)]),(64637186169368,[(11,0x508226011210a90134480e204708488244c1222084d024c)]),(39156280600729,[(6,0x3020f8082a102c3022109700c3)]),(80830480028063,[(6,0x2a00b24019080c8086108500c0)]),(89310398028068,[(2,0x3400f4201)]),(55034730650535,[(2,0x2a0090c07)]),(91506855838634,[(4,0x9803c3032108b00c5)]),(12750727173300,[(2,0x2840d300b)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN2.H2 := by
  intro m hm
  change m ∈ ([1344, 3136, 770, 772, 2624, 3200] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1344
  · exact verified3136
  · exact verified770
  · exact verified772
  · exact verified2624
  · exact verified3200

end E19StarGroup63ebc44e0c6dN4

namespace E19StarGroup63ebc44e0c6dN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5740375319809,[(19,0x6801f20098203a4035101a8407410ba043490324407140a89024442e108b08258214c090a025300c0)]),(106697755664517,[(18,0x3400b820ca40350822821130019102c842e408114018885c4102104d048a8126404ae025500c3)]),(66701026728586,[(21,0x1a003c203e0827020d8082a400d1016810b30039101c8102220d108488214301e105704878215c092a024d0122)]),(92466411058189,[(19,0x7002f10038403c045d201a840d4108a0424c026440520228903c4426211310498241c108e048f012c)]),(56650041569811,[(7,0x6401710158105a103c811a090100c8)]),(11860653188248,[(21,0x1900bc400e102f0417810bc045d10268085300892004842a408120268a04c480e109108268244c1222084d0128)]),(110795796656281,[(8,0xe002d0416420f120688454302a109700c3)]),(11803440450715,[(13,0x1c008d001508228081300290204808e220710878600c2102104900c7)]),(28901024891426,[(2,0x320110c06)]),(36533839894820,[(6,0x3800740899203c842a28011048)]),(28079031132198,[(4,0xc20450126440900c9)]),(33038007998761,[(2,0x2480f1084)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(54821819070976,[(17,0x1c009c4056042b01155007a104d0426805730089202c88224097110388414211a024700c2)]),(23334041952897,[(19,0x6801f0407810ca4035101a810140269206488062409110c88404413220490c058214c090a025300c0)]),(38253697795459,[(18,0x380018800c0855401688054205a012cc0264805220a9014448322119104188154120a025100c6)]),(53922672967813,[(18,0x3400b820ca4035102284114108a0144c006440b210b90204442e2095084a841341212048100c3)]),(13925275470474,[(14,0x3020d8082a202d02166009210390204421220490c078420420ae0857024a)]),(47020020599835,[(22,0x34005880cc10660433010f8083a04450102600520409011c4826220710878824c3006108108218245c109204870124)]),(107343323417373,[(9,0x1c002a083c902e240710228605c208208410248)]),(55192923641248,[(14,0x380158802c1055400a808722009080c80862417110b88144302608530240)]),(18914273434148,[(5,0x1a007a8025080a18090825)]),(42042649518117,[(2,0x2820b2024)]),(45671082436646,[(4,0xa40050802404b0428)]),(23724614651304,[(2,0x3010f480c)]),(85767590287415,[(2,0x280832400)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73706262682628,[(22,0x3800d9006c2036100f040d8106a2005040e8087402ca011cc02e440720458903c411e2043048a8210c048e018b00c3)]),(45130875830405,[(18,0x3400b820ca40350822821140289800c84164081140189064442e180d0826824240902025500c3)]),(6177474062342,[(20,0xc802e2027040d8109a10250412808940229202c8802420120478a05444061811082282454108a048f00c7)]),(17803106429965,[(18,0x38017a002c400e100f011741089804c9022440520228903c4426208b10298601c1222048f012c)]),(6349634181646,[(13,0x1900cc203d0406601922008a05c482a22091047842142096090d042b)]),(30261048879635,[(5,0x19005c202d2012840f1046)]),(12688440871060,[(14,0x38019880ac1066021290154400a023c9006441720238a044442210850125)]),(82229397365912,[(17,0x1900bc205e042f01174801a104500924801210a90204809a2085102384244209a084d00c2)]),(102000643156121,[(5,0x1c005a202d0816420f084b)]),(105830959033371,[(7,0x6800a88114403a0204210e10430243)]),(50112892145064,[(4,0xe00568012104b0421)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(45126178242693,[(19,0x7002340158806c1065201a841541089800c8816421720408a00c442e104d04848120404ae025500c3)]),(88682976074377,[(19,0x7001f08038207a4015020a80854022980049016409712008825c302a104904218125c092a025500c8)]),(27600455535242,[(22,0x38005a009c404e101f04138106a402d1016840b4105a042cc0124081120a88834410a20490c078420410ae04950122)]),(76718380454414,[(13,0x18803c203e040e808522008a05c4412208f08428412c121a085700c6)]),(37223051446416,[(11,0x6201b0805820cc083508328103404b9082480aa281500c8)]),(21484936544404,[(15,0x7003310158400c10654006880140479200c808e2811120888144210a09010125)]),(82209433858201,[(13,0x18107a80251016804b220a9083c481a2209104a86054212e091100c3)]),(10530395838879,[(12,0xc403d401690154080a01548812420320218882c4096085100c0)]),(47593108440226,[(5,0x150089012c301e104b0243)]),(71718211983652,[(10,0x3400f810aa80251002840541029203c811e220d0824)]),(1690751744550,[(6,0x2821940209102480ae280f0c08)]),(74515695162279,[(2,0x240531046)]),(92022277243818,[(2,0x340114041)]),(1908109775296,[(2,0x340174022)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 2312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 2312] tree2312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(14536875205889,[(17,0x1a007c8026080e900d4406a013490324403140a888244202108b08258214c090a025300c0)]),(30537890452866,[(19,0x68023200d8100a8035202688154049a024500a6600920449010c5022240d108688234208609050120)]),(45126153085061,[(17,0x1a00ac10654006900d420aa0844c006440b210b8a00c442e21030826824540902025700c0)]),(32565719574534,[(20,0xc802e2023040d8109a10250412808940229202c8802420120478a054440621190c0882454108a048f00c7)]),(106834008017546,[(21,0x1a003c404e101f04138106a202d00ae600922039081c8102220d1084882144092180f08408415c10ae04950122)]),(17803119016973,[(14,0x310038403c103d0422481120228904c4822221310498814c300e09110247)]),(93293271723407,[(10,0x31001500ba084c9006420f12068422c1222084500cc)]),(3892347848852,[(7,0x61032a003480aa023c808e108500c2)]),(80829272068511,[(9,0x1a001c205d202a8415404a9015c4096108500c0)]),(10145560828196,[(2,0x284051048)]),(19574319352255,[(2,0x2a0090c02)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(32126895428865,[(19,0x6801f20098203a4065101a810d4042a013490324083140a8840440a6108b08258214c090a025300cc)]),(99278859633155,[(21,0x1c000c4006082f0215440aa082501164813220a901445032241910868820c40b220550c0282414092e025100ca)]),(65001346148358,[(16,0xd004e401710138109a102504128045240591004502a21190c0884114122a084500c7)]),(49178098600842,[(20,0xe002e800f020d8082a402d200a880b4088a022c901e440720408821440921081082b8243c10ae04950126)]),(26599170100237,[(15,0x6800b20178801c201e022e8211408691014808a241110498814c300e048f012c)]),(21484533893268,[(14,0x310158400c1066043301095001a023c882e4047140888424210a09010125)]),(75440566970521,[(11,0x6020aa0094805a102d00964097104b86044212e024100c3)]),(100304935507354,[(13,0x1a001c40061002a00b4808a0845009e480720419013c48161053024a)]),(73361054518299,[(4,0xa1044808e24130840)]),(107218759094687,[(5,0x15005a084c482e10850428)]),(24448070261033,[(2,0x284071024)]),(30398490969002,[(2,0x3080d00c5)]),(62679680625606,[(2,0x3080b420a)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(81171443884416,[(19,0x7002b200f880bc2056042f01155007a084d00ae600f2405908448106220710878605c2106048300c2)]),(84906693108993,[(17,0x19004c085d201a880d4080a0134903228151204884044092108b08258214c090a025300c0)]),(62723061874821,[(16,0xc2025201a84114108a0144c006420b20408a00c442e180d0826824240902025500c3)]),(1374880958729,[(18,0x3800f900ac40361007010f4402a10150222480321059022c8092180308248210c092a025500c8)]),(57920739478154,[(18,0x3080f8082a202d041a810b30049081c8102405711048842441122085102486014210210570122)]),(54728147905038,[(16,0xc80662017080f8103a080d010a6001240b9014c4412208f0c0b842142096090d042b)]),(56773731778835,[(5,0x1880aa103c422e20891024)]),(64915243190420,[(12,0xe0066202b01095001a403d011e4047140888424410a09010125)]),(29982228883609,[(13,0x1c005c083e020aa0094205a012c841e409512068825c302a1097082c)]),(38594845398426,[(8,0xc4006100282114048a013c8426240b1025)]),(1837382013343,[(7,0x7002ea00b20218905c409609170428)]),(28629192124454,[(2,0x2240d048a)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2592] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2592]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 2592]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 2592] tree2592 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN2.H3 := by
  intro m hm
  change m ∈ ([1282, 2368, 1288, 2312, 3080, 784, 2592] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1282
  · exact verified2368
  · exact verified1288
  · exact verified2312
  · exact verified3080
  · exact verified784
  · exact verified2592

end E19StarGroup63ebc44e0c6dN5

namespace E19StarGroup63ebc44e0c6dN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5740783226113,[(19,0x6801f20098203a4035101a82174086a013490324403140a8882440a6108b08258214c090a025900c2)]),(45130875830405,[(18,0x3400b820ca40350822821140289800c84164081140189064442e180d0826824240902025500c3)]),(22721368492682,[(22,0x340078407c104e041b01054405a042cc0124407210390204501e220d108488124301e1081082b8215c092a024d0122)]),(3892348878996,[(20,0xe0066202b0801820cc04251006810330019200c882e404714018904c44222109108186004120604930125)]),(99821583410328,[(17,0x18801c205e042f01174801a104500924801210a90204809a2407102384244122609110426)]),(110618496608409,[(9,0x1c005c083d2016840b40259083c420e109700c3)]),(11796997999643,[(10,0x320138083a102d0422408120238843c3006091700c7)]),(70520222701852,[(3,0x61002821500c3)]),(10461605564831,[(8,0xe005e4033100f41099080c4096085100c0)]),(85297268428200,[(2,0x380150825)]),(2861531417005,[(2,0x3800d204a)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(84905617804545,[(21,0x18203c0866023290194406a0405009a481922018a0544832220910808826440b2108b08258214c090a025900c0)]),(89335794403593,[(22,0x3800f8401c103e021e88054202a0855022a805524019082c8116404b1200884443006104904218125c092a025500c8)]),(49040663841674,[(20,0xc104e041b01054805a40150416808b220a90204441a2109104288124301e108104878215c092a024d0122)]),(38083042529687,[(18,0x310138082a1015041e810f220a9081481064043140288804422e20810849841141212084900c2)]),(29810432813209,[(18,0x3800b8202c083e020aa0094805a102c90224415210789034441220970c0a8425c20b2024100c3)]),(48793877228571,[(12,0xc205d4022808120409011c48262207104984204208609170243)]),(36974579240349,[(5,0x1c0029205c502e2045048b)]),(55171490714272,[(15,0x6201f10058409a8015201a808740269204c8802420320218905c40a208530240)]),(45329966504228,[(8,0xc402510028405402590854500209130125)]),(36875124154406,[(2,0x280931407)]),(74276184136615,[(2,0x302012023)]),(33244163283241,[(3,0x7001a84071024)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65722270930306,[(19,0x7002740118203c0465202688154089a024d0122805330049080481122811120688234208609050120)]),(45130875830405,[(18,0x3400b9002c1066040a900d4208a0144c006421720408a00c4832180d0826824240902025300c3)]),(75497926625930,[(23,0x7002740078407c104e041b01054802a202d0216600922039081c8102280f1084882144092180f08408415c10ae04950122)]),(96843396395277,[(16,0xc400e100f01114806a10350212600524029103c4822211310498814c20a2048f012c)]),(83037608061843,[(12,0xe0026401710158405a04650112804922048845c408e090100c8)]),(109445464115348,[(16,0xc4056100304198084a20050206808f24019105c842e404714018840c410a10850480)]),(108617626100888,[(13,0x1900bc400e042e88134208a022500924801220c90204480e10910426)]),(36918674899359,[(10,0x38017900cc084d202a841520218905c212e085100c0)]),(71718211983652,[(4,0xe00251002480f00c9)]),(21499624954791,[(3,0x5011240470c0a)]),(94093359877544,[(2,0x240490243)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2320 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(112507525800192,[(18,0x380138806c2056082f01155007a104d0426805730089202c840e409110828605c210604890123)]),(32129061238017,[(21,0x1c006d003e083301194806a20350202804d240c9100c502a241910808826440b2108b08258214c090a025300c0)]),(45130875830405,[(17,0x1a00ac40360832900d4208a084500a26003210b902045006180d0826824240902025500c3)]),(101886205692554,[(15,0x6101f04138082a40151016810b30049101c840e4081104288124301e1057042b)]),(17696570815501,[(19,0x620070807820bc045d201a840d4108a04249022440f20429011448222093102c86044120e08470247)]),(56668905982100,[(17,0x1c00cc4056100304198084a800d1002808f30089200c882e4047140888424210a09010123)]),(46736973570072,[(7,0x501124801210a8901c408e18130426)]),(11668492530073,[(4,0xa80250416240d082c)]),(1734362323359,[(4,0xa802c8086085100c0)]),(45329932917028,[(2,0x3400f5004)]),(50352402632104,[(3,0x6801280850825)]),(83175049102250,[(2,0x3080d00c5)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2320 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2320] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 2320]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 2320]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 2320] tree2320 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(77323153711360,[(18,0x31017840ac105e022aa00f4209a020d00ae601124059081c8122220f10828605c210604890123)]),(47031378556930,[(21,0x1a004c405e080f01195006a404d102a81134049a024500a660092100902245022240d10468423c208609050121)]),(72903465468419,[(18,0x31001820ba8065102a808b30099204c882a4051120c8846441062059102a86014120a049700c6)]),(27538664628357,[(13,0x1a005a40350822805121058a00c442e180d0826824540902025300c0)]),(110682298714762,[(21,0x1a003c203e082701054802a202d0216600922039081c8102220d1084882144092180f08408415c10ae04950122)]),(79372301179917,[(9,0x18801c201e022e9011408492044808a24110423)]),(3892347848852,[(5,0x1220b9011c502222110842)]),(11552577888280,[(16,0xc805d102684114087a022500924801220c90854408e1091082682444109a04990126)]),(108894873275802,[(7,0x64027080148089201c8106180700ca)]),(105601447403804,[(2,0x2085700c3)]),(1734302810527,[(5,0x1900ca802d082a40430428)]),(10145560828196,[(2,0x284051048)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(76109524782337,[(18,0x3400f9004c101d2032880d4080a01349032281511048840440a6108b08258214c090a025900c0)]),(107241368902660,[(17,0x1a006c803e101b08078206c0835400e88014208a01648116208f048a8210c090e024700c5)]),(80315247919237,[(17,0x1a005c1065201a84114108a01448416408114018885c420e180d0826824240902025500c3)]),(49315805989514,[(21,0x18407c104e041b01054805a40151016820b40859081c81024057110688424410a20490c078420410ae04950126)]),(47977771664275,[(16,0xc8026202b010b4207a0464811a2817110b88444411220470c008411c1212024500c8)]),(26947464904852,[(16,0xe0066202b0801820cc04254006880140479082c80ae280111058842440a209010125)]),(75440566970521,[(11,0x7001701055004a102d00964095104b86044212e049500c3)]),(91543202223514,[(11,0x6800720138800c20060212a00b4048a013c900e18070827)]),(80479676766500,[(10,0x320078804c0855040a420f140084264209609130241)]),(72059496144934,[(7,0x64012840140499015c8092085100c9)]),(39091745137575,[(2,0x302014044)]),(15411462740265,[(5,0x1810ba4035080e480f0121)]),(12788722467754,[(3,0x5040648171046)]),(20453718509997,[(4,0xe0034900e10450422)]),(66077577467060,[(2,0x310050424)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(40926227997953,[(19,0x6801f20098203a086502028099402692064880628151204884044092108b08258214c090a025300c0)]),(48130168476802,[(17,0x1c00cd0046202f0407808ca80350826811340489802484024089202188234208609050120)]),(90487061578243,[(15,0x700031001810aa105d0412601324099105480a22119102c8815420a2090500c6)]),(17638790013061,[(11,0x6800b04198082a104500a2440b210b8885c209a091500c3)]),(21461115185158,[(9,0x1c009c802e2026808924009085c44062119048a)]),(57905723804298,[(12,0xc203e041b010540859101c840e4081110688424409210570122)]),(4624837843981,[(6,0x308074108a0164c00a40852022)]),(73678731295251,[(3,0x54012440f00c8)]),(56668898623636,[(4,0xc0424900640571108)]),(91440123008410,[(4,0xc804d401648072041)]),(19257828872607,[(4,0xc80661032404300c0)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(875,[]),(875,[]),(0,[(22,0x36b00000000036b00036b36b36b36b36b00000000000000036b00036b00036b000)]),(0,[(22,0x0)]),(875,[]),(0,[(15,0x0)]),(875,[]),(0,[(15,0x0)]),(0,[(14,0x0)]),(875,[]),(875,[]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x36b36b)]),(0,[(11,0x36b36b)]),(0,[(12,0x36b36b00036b36b)]),(0,[(11,0x36b36b36b36b36b)]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(0,[]),(0,[]),(875,[]),(875,[]),(0,[]),(0,[]),(0,[]),(875,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 648, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 648, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 648, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN2.H4 := by
  intro m hm
  change m ∈ ([1284, 2816, 1296, 2320, 3088, 800, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1284
  · exact verified2816
  · exact verified1296
  · exact verified2320
  · exact verified3088
  · exact verified800
  · exact verified1216

end E19StarGroup63ebc44e0c6dN6

private theorem E19StarGroup63ebc44e0c6dN2.checked : E19StarGroup63ebc44e0c6dN1.H1 := E19StarGroup63ebc44e0c6dN2.main E19StarGroup63ebc44e0c6dN3.checked E19StarGroup63ebc44e0c6dN4.checked E19StarGroup63ebc44e0c6dN5.checked E19StarGroup63ebc44e0c6dN6.checked

namespace E19StarGroup63ebc44e0c6dN7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 3,
skip 3,
skip 3,
skip 95,
skip 15,
skip 15,
skip 15,
skip 95,
finish [(2397750967426,[(12,0xd0046202f0407808ca8035202681134048980248112208d0847)]),(41971377341827,[(17,0x1c000c40060412a00b440aa08250116804b30099204c882642132086890644132205500c6)]),(109449921502212,[(9,0x19007c201e081b021342089084c822a40970842)]),(17637982281861,[(19,0x6801704198082a40350822821140289800c9012408114018885c422a2095084a8212404ae025500c3)]),(27497020631046,[(11,0x6401710138109c044d008a421720808880c4232108b00cc)]),(14304745850889,[(13,0x1c007c8056100690054402a0445010a440b210c9025c04b2025500c8)]),(52957904833162,[(15,0x6800f10138407c0836020a880b4106a042c880e4107204088834421220490122)]),(102006434863630,[(6,0x320194807a080c821a20590842)]),(40175125315732,[(6,0x380195001a023c482221090125)]),(14709685236630,[(2,0x302094807)]),(44652899215513,[(3,0x700162209084a)]),(37949526544799,[(2,0x280951105)]),(82710788080554,[(2,0x340114041)])] [(0,[(23,0x0)]),(0,[(24,0x60)]),(96,[]),(96,[]),(0,[(23,0x60060000000000060060000000000000060060000000060060000000000)]),(0,[(18,0x60060000000000060060000000000060060000000000)]),(0,[(17,0x60060000000000060060000000000060060000000)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(96,[]),(96,[]),(0,[(14,0x60060000000000000060060000000000)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(96,[]),(96,[]),(0,[(13,0x60060000000000060060000000000000)]),(0,[(7,0x60060000000)]),(0,[(7,0x60060000000)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(96,[]),(96,[]),(0,[(6,0x60060000000)]),(0,[(6,0x60060000000)]),(0,[]),(0,[]),(96,[]),(96,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 770,
finish [(21488991280132,[(16,0xd0036401f08078206c084d400e90194400a104500b24213208b9025c411610850823)]),(89087525136390,[(19,0x68027200b8206c084d401290094205a0825021280894022940449002421720808880c4232104b012b)]),(181380123274,[(15,0x62027080f8082a802d1016810b22039081c820e220d10848821420ae024d0122)]),(39722916485772,[(11,0x60212900b410a9402c81222405110b88414410a108d012b)]),(13351345043729,[(13,0x1a00ac805e102b0413810aa103d042e501722098904c440a084900c5)]),(4991860506772,[(11,0x7003310158084a023c8416410314088882c421210550125)]),(91440123008410,[(5,0x18800c04250422804f2041)]),(67266118619808,[(2,0x2810b2042)]),(107481841984801,[(9,0x1c005c40252016804924019080c4122024d00c7)]),(74856083849379,[(6,0x3801350059402c5006109500c2)]),(82163576113444,[(5,0x14400a04142132104900c9)]),(31999965269172,[(2,0x380052048)])] [(0,[(23,0x0)]),(0,[(24,0x60)]),(96,[]),(96,[]),(0,[(23,0x60060000000000060060000000000060060000000000060060000000000)]),(0,[(21,0x60060000000000060060000000000060060000000060060000000)]),(0,[(18,0x60060000000000060060000000000000060060000000)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(96,[]),(96,[]),(0,[(14,0x60060000000000000060060000000000)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(96,[]),(96,[]),(0,[(13,0x60060000000000060060000000000000)]),(0,[(7,0x60060000000)]),(0,[(7,0x60060000000)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(96,[]),(96,[]),(0,[(6,0x60060000000)]),(0,[(6,0x60060000000)]),(0,[]),(0,[]),(96,[]),(96,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 770,
finish [(94320186123521,[(17,0x19004c101e041e90194406a0405009a5003240c9100c4412205308458412c10a6048500c0)]),(50767088158083,[(15,0x7000310018104a20150116804b28099204c8826421320288905c4106205500c6)]),(83300250034309,[(18,0x340058802c1066020a900d420aa01448816421720408a00c480622030840841340932025500c0)]),(71495339091974,[(18,0x340139005c10360426a0094804a102d04128109404492004842e408f140a8880c2096048f00c7)]),(44161845234314,[(21,0x1a003c404e101f04138089c04151016811128029101c840e4081120a88834410a2049082b8215c092a024d0122)]),(26477631777037,[(14,0x310038403c0445201a840d410694044900a440f12088822c108e025900c8)]),(49230455544334,[(5,0x18407a080d010a20590842)]),(22147440161041,[(6,0x320174207a021ca02e280d0424)]),(88141588155802,[(5,0x18084a802d012250172201)]),(73361059513371,[(9,0x19009c1065202284114108a0204808e04810124)]),(73133898633631,[(11,0x7002f100f840cc04054016404311058421410a204850129)]),(92448269893795,[(4,0xe004c812240411401)]),(14928520066472,[(4,0xe0055023240490825)]),(32694411135273,[(2,0x284071021)]),(29933009276076,[(2,0x308154021)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 770,
skip 95,
skip 95,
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
finish [(22729541649795,[(17,0x1c000d004e200302095005a20150116601322099084c821a4051140c890644106205500c6)]),(47840597581957,[(16,0xe0046800b1005820ca4035082a8211220590204500624031101841340932025500c0)]),(45089072465926,[(13,0x18809c1036042e8409280892004842e4101140a8880c2096048f00cc)]),(94731363748489,[(16,0xe003e1007040f4802a0414c002480b20859025c4802209708248210c092a025500c8)]),(26500943907466,[(13,0x18809c203e0827020d4405940148102241511068812410ae04950126)]),(71770443913742,[(5,0x18407a080c8802410d0429)]),(98842369473167,[(4,0x9403c842620890422)]),(35573783998608,[(7,0x6100b0419480aa106502064209202a)]),(57768418640020,[(2,0x240471108)]),(29542489010326,[(16,0xe003e802b08178206c08252022501524039100c842a4115202a8a034480610910124)]),(80009474748569,[(2,0x22209084b)]),(8976754070554,[(5,0x150059400c8106204b084b)]),(22232963525659,[(2,0x282112023)]),(55540504629663,[(8,0xd000d40164803202b8812c210a08510242)]),(30875619786915,[(2,0x26003084a)])] [(0,[(25,0x8000000000000000008008008008008008000000000000000000000000000000000000000)]),(0,[(22,0x8000000000000008008008008008008000000000000000000000000000000000)]),(0,[(22,0x8000000000000008008008008008008000000000000000000000000000000000)]),(0,[(21,0x8000000000000008008008008008008000000000000000000000000000000)]),(0,[(21,0x8000000000000008008008008008008000000000000000000000000000000)]),(0,[(21,0x8000000000000008008008008008008000000000000000000000000000000)]),(0,[(18,0x8000000000000000008008008008008008000000000000000000)]),(0,[(18,0x8000000000000000008008008008008008000000000000000000)]),(0,[(17,0x8000000000000008008008008008008000000000000000000)]),(0,[(17,0x8000000000000008008008008008008000000000000000000)]),(0,[(17,0x8000000000000008008008008008008000000000000000000)]),(0,[(12,0x0)]),(0,[(12,0x8)]),(0,[(12,0x8008)]),(0,[(11,0x8008008)]),(0,[(11,0x8008008008)]),(0,[(11,0x8008008008008)]),(0,[(11,0x8008008008008008)]),(0,[(12,0x8008008008008008008)]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(8,[])],
skip 770,
skip 95,
skip 95,
finish [(88252347490437,[(17,0x1c008c40160832900d420aa044500a2600b210590204500624031101841340902025500c3)]),(36292979435526,[(16,0xc802e2027040d8109a1025008a501124009085c811e28151101884642096048f00c7)]),(23262034201225,[(17,0x1c007c80061007040f4802a0445010a804530009202c812e240108248210c092a025500c8)]),(61662003861773,[(15,0x620070807820ba1035041a8109300294044900a408b12088211c091e025900c8)]),(80566671153678,[(12,0xc8066200f08178407a080d010a440111048823c2096085300c6)]),(53621730453657,[(19,0x7001708118202c083d4012900b4405a102d00964415210788824420e2097084b8425420b2024100c3)]),(100236216030234,[(16,0xc802e200308015005a40450422811140499802c8806421320418a02c40961097024a)]),(101398605736987,[(20,0xc804e200f0419810ca205d100e84114108a0204c00a500324029011c5026241310878824c210e048700c7)]),(81928783696287,[(18,0x380178807c20660832a00b420aa0455012a480321019015c4416210110258421410a2048500c0)]),(5693425521824,[(5,0x1c00aa8014a00640431028)]),(19521482165537,[(3,0x6042e2045042c)]),(92670530782371,[(6,0x3020b480aa204d022640912020)]),(90959665436964,[(2,0x281051048)]),(54141588868268,[(2,0x288031022)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 770,
skip 95,
skip 95,
finish [(42108415738627,[(19,0x700032019820bc0855102a840b4104a022d0096601324099043480a2241910418816440aa105100ca)]),(96869332396038,[(15,0x70013040d8109c044d0816804524059100484022815110188464208a084500cc)]),(52957904833162,[(13,0x18407c104e020a880b4106a042cc012420720839020442122049082b)]),(84723659742606,[(4,0xc203d1006024900c6)]),(75360604684436,[(8,0xc04254006900f4087a023c820640471084)]),(31889554714646,[(5,0x1900bc08252022810100c2)]),(30002569894424,[(3,0x5200660111023)]),(44653838739609,[(4,0xa8024820e105900c3)])] [(0,[(23,0x0)]),(771,[]),(96,[]),(96,[]),(0,[(23,0x60060000000000060060000000000000060060000000000060060000000000)]),(771,[]),(0,[(16,0x60060000000000060060000000000060060000000000)]),(771,[]),(0,[(15,0x0)]),(771,[]),(96,[]),(96,[]),(0,[(13,0x60060000000000000060060000000000)]),(771,[]),(0,[(12,0x0)]),(771,[]),(96,[]),(96,[]),(0,[(12,0x60060303000000060060303000303000)]),(0,[(5,0x60060000000)]),(771,[]),(0,[(4,0x0)]),(771,[]),(96,[]),(96,[]),(0,[(5,0x60060303000)]),(0,[(4,0x60060303000)]),(0,[]),(771,[]),(96,[]),(96,[]),(0,[]),(0,[])],
finish [(103681083672067,[(19,0x7000310018402c0825100a840b4105a022d00964813220a9043480a22805120c8820c40aa105100c6)]),(36310967230470,[(17,0x18206c084e021690094404a102501128045280892004842e41011101884644216104b00c5)]),(44092861516682,[(12,0xc404e0827020d8082a402d04168111280291054810221091024)]),(107638496101007,[(8,0xe00062002a01728079043c421a084500cc)]),(389411909776,[(7,0x6100b011540819022480aa21030829)]),(38312823267735,[(2,0x301052021)]),(80010009520281,[(5,0x18082a802420b2024100c3)]),(2765101240735,[(4,0xa802c840640431025)]),(83633920311587,[(2,0x290132020)])] [(0,[(23,0x0)]),(771,[]),(96,[]),(96,[]),(0,[(21,0x60060000000000060060000000000060060000000000060060000000000)]),(771,[]),(0,[(18,0x60060000000000060060000000000000060060000000000)]),(771,[]),(0,[(17,0x0)]),(771,[]),(96,[]),(96,[]),(0,[(13,0x60060000000000000060060000000000)]),(771,[]),(0,[(12,0x0)]),(771,[]),(96,[]),(96,[]),(0,[(12,0x60060303000000060060303000303000)]),(0,[(5,0x60060000000)]),(771,[]),(0,[(4,0x0)]),(771,[]),(96,[]),(96,[]),(0,[(4,0x60060303000)]),(0,[(5,0x60060303000)]),(0,[]),(771,[]),(96,[]),(96,[]),(0,[]),(0,[])],
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 84, 176, 200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 84, 176, 200] tree200 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN1.H2 := by
  intro m hm
  change m ∈ ([200] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified200

end E19StarGroup63ebc44e0c6dN7

namespace E19StarGroup63ebc44e0c6dN8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(35773113080836,[(19,0x7003308018206a801d10028411410ca0164c02e4407208b9025c8086240f10478421c208e09010421)]),(38268664393734,[(17,0x18206a10250112804528089202c88024101140a8880c30221111082582454108a048f0122)]),(52845473481096,[(22,0x380118808c200e081ea005440aa0134a0024817220b9045c81264057120788854408a1107082a8241c091e024900c9)]),(5783907993865,[(17,0x18401c103d200a8405410aa0414a0164097202a88204302a110d04218125c092a025500c8)]),(1761663847306,[(17,0x18809a402d1016820b4082a022cc012480f220a89054441a208510248420410ae04950122)]),(64528026291213,[(7,0x7002e8211300990114482220530c03)]),(20935181779092,[(10,0x38019880ac2005021e808f30089011c5002110900c2)]),(22012002405269,[(4,0xa403d0202410d0826)]),(49224089219225,[(5,0x1880ca802508161815084c)]),(105694055972253,[(2,0x24085140b)]),(50361346359714,[(2,0x284011028)]),(19639980851363,[(4,0xa404c50061091048b)]),(48628425857316,[(2,0x282051400)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(82854399975808,[(18,0x38015840ac0855401e8213402b9803c9016421120889020c502e2207084184134122e048900c2)]),(15054188223492,[(18,0x308018109a801d10028411402c9401c842e408720238903c411e1087082382404108604870121)]),(40742565554182,[(17,0x18809c084d081682094044a0114c00650112405908048202208b0c0884444209608450247)]),(38769281992969,[(19,0x7001f0803810aa4015100a8405408298004a016409711008820440aa181504218125c092a025500c8)]),(102435558853258,[(12,0xc404e041a880b40829081c820e408111068815c210210570122)]),(58953858847246,[(13,0x18805c203d0406808520298906444122059088584214121a049500c6)]),(98145508494354,[(12,0xe004d2026840d4045920448216405912038820c221209090120)]),(49224089219225,[(5,0x150049400c481a18150120)]),(738004603295,[(9,0x18807a802d0202408520218905c409618070887)]),(100801181322400,[(2,0x248131028)]),(19468182159523,[(5,0x1880aa404ca01640411401)]),(39832374778148,[(7,0x51002840540829203c500211090125)]),(61613869640230,[(5,0x14800a0205008242091407)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(14044595273090,[(17,0x18203a404d102a80934048a014cc012420120889022480a2280d120688804411a10430482)]),(106973176104323,[(18,0x380018800c0825100a840b40259804c882a410d2041901444832208310288441c121a025100c6)]),(70957485179268,[(19,0x6081b020d5003a200508228059300b9101c842e4117204b9010c481e208f0c038441c120208430248)]),(102530219215113,[(18,0x3800f4802a2015080a810530009402c8826420b204589004412e181504218125c092a025500c8)]),(5335064826000,[(20,0xe005e201b04198106a4055102e84194081a025ca026440921079042480aa280b11058424420a604950127)]),(41380291654801,[(13,0x14107a023d00925017208590244501a24190c018442c210e084d0122)]),(91303925956756,[(10,0x304135001a043d011e44131400881442212024b00c2)]),(91388998328728,[(5,0x1880198004212209130426)]),(49224089219225,[(12,0xc10154012820b280191034441220950c0a842641222084100c3)]),(44239335459739,[(2,0x2104300c3)]),(35819297495455,[(9,0x18807a802ca006420311058812c300e110f084b)]),(10527138677027,[(3,0x6202a82132020)]),(57424560822564,[(5,0x15004a08144096104b0241)]),(31938496895273,[(2,0x2900d1024)]),(40926124802986,[(2,0x282153007)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(88549671214084,[(20,0xc2006081b020d5003a200508228059300b9101c842e4117204b9010c481e208f08458421c208e09010421)]),(90760206254213,[(19,0x700230419810ba4035082a821130019082c81022803104a86034220e104d04848120404ae025500c3)]),(8865008371080,[(19,0x7001b040f5002a2055009a4817220b9085c822e4093120788854408a1107082a8241c091e024900c3)]),(14408227490057,[(17,0x1c007c203e081e90054402a1015020a6001204b888044102181508868210c092a025500c8)]),(19353849891722,[(16,0xe002e0827020d4805a082d020a808b300491054482a220d102484444210208570122)]),(13496327639566,[(20,0xc203e040e820340429205c8802410d20298a05c48322209104788164302e110b08428412c121a049500c6)]),(41616225221263,[(4,0xa020d00ae42131408)]),(103365696674067,[(2,0x284191023)]),(73711739912340,[(6,0x380194807a043c820640471400)]),(31652511242776,[(2,0x28109210a)]),(58020178047129,[(3,0x54012804b0c0a)]),(20905888354719,[(5,0x1480aa1055022a48030828)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 84, 176, 2312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 84, 176, 2312] tree2312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN1.H3 := by
  intro m hm
  change m ∈ ([2312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2312

end E19StarGroup63ebc44e0c6dN8

private theorem E19StarGroup63ebc44e0c6dN1.checked : E19StarGroup63ebc44e0c6dN0.H1 := E19StarGroup63ebc44e0c6dN1.main E19StarGroup63ebc44e0c6dN2.checked E19StarGroup63ebc44e0c6dN7.checked E19StarGroup63ebc44e0c6dN8.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup63ebc44e0c6dN9

private def H1 : Prop := ∀ m ∈ [642], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H2 : Prop := ∀ m ∈ [2184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H3 : Prop := ∀ m ∈ [2320], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([642, 2184, 2320] : List Nat).all (fun m => (([642] : List Nat).contains m || (([2184] : List Nat).contains m || ([2320] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19StarGroup63ebc44e0c6dN0.H2 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([642, 2184, 2320] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19StarGroup63ebc44e0c6dN9

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup63ebc44e0c6dN10

private def H1 : Prop := ∀ m ∈ [3328, 3136, 1312, 2624, 800, 2184, 2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 642] ++ [m])

private def H2 : Prop := ∀ m ∈ [1288, 2368, 832, 2336, 3104, 2240, 2592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 642] ++ [m])

private def H3 : Prop := ∀ m ∈ [1344, 3080, 1296, 2568, 784, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 642] ++ [m])

private def H4 : Prop := ∀ m ∈ [1284, 2312, 776, 2320, 3088, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 642] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 784, 800, 832, 1160, 1216, 1284, 1288, 1296, 1312, 1344, 2184, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 3080, 3088, 3104, 3136, 3328] : List Nat).all (fun m => (([3328, 3136, 1312, 2624, 800, 2184, 2576] : List Nat).contains m || (([1288, 2368, 832, 2336, 3104, 2240, 2592] : List Nat).contains m || (([1344, 3080, 1296, 2568, 784, 1160] : List Nat).contains m || ([1284, 2312, 776, 2320, 3088, 1216] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup63ebc44e0c6dN9.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([642] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 84, 176, 642] [776, 784, 800, 832, 1160, 1216, 1284, 1288, 1296, 1312, 1344, 2184, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 3080, 3088, 3104, 3136, 3328] [256, 0, 0, 0, 0, 8, 8, 8, 8, 8, 256, 0, 0, 256, 0, 0, 0, 0, 0, 384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 640, 0, 0, 0, 0, 640, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup63ebc44e0c6dN10

namespace E19StarGroup63ebc44e0c6dN11

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72414265680640,[(16,0xd0056102f02154806a104d04268057204b8a02c440e210f0c06844342106048900c2)]),(92111212690818,[(16,0xd0046080f0201808ca404d0226808f402998024902a4089140889034411a09050120)]),(53921865990277,[(21,0x1a005c1066020a90114208a08450102600324049020448322217104a8441c212a090904248120404ae025500c3)]),(88521795405833,[(21,0x18401c0866021e90054402a0445010a6001220590854822a409714008904c302a110d024b8125404b2025500c8)]),(76717665327630,[(21,0x18803c205e101f04154807a10550406810d300091004841e410d120a88824411e2059088584214121a049500c6)]),(26772885340815,[(16,0xc400e082b0119440ba02250106805724019083c821e408914088880c411a204d0422)]),(56649278208531,[(8,0xc4056081f020b408c91024422e08410122)]),(37427956859028,[(2,0x3020b1028)]),(112554950013078,[(9,0x1a00ac201e081a804d220190854410a20530c03)]),(84235351392409,[(4,0xa0254820e21070c08)]),(22131172265373,[(3,0x5101e48171083)]),(2215490916767,[(2,0x3100f2401)]),(90471516144803,[(3,0x6801e88130848)]),(45302518420004,[(2,0x242151086)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72306631457280,[(17,0x1a00ac405e082f02155007a104d040e805730089202c8222409111038845c302e108300c2)]),(48130831464450,[(21,0x1a008c405e080f01195006a404d040281134049a024500a660092100902245022240d10468605c212e09050421)]),(90480885466499,[(21,0x18800c08254016900b4205a082500966013240991054821a2819120c8826440b220550c028441c120a025100c6)]),(82502358325636,[(19,0x6401b10058206c0835400e90054208a0164c02e4407210990454812e180108838241c108204910129)]),(45130067935365,[(18,0x340158082a40350822821140409202484162803110b8441c212a090904248120404ae025500c3)]),(12203286967309,[(9,0x19009a08450212481122028884c2116048f012c)]),(50329388358158,[(8,0xd003e40330415210788164210a049500c6)]),(23788114001041,[(10,0x32017810aa403d010e804f208588464300608490122)]),(46224050077844,[(6,0x310158084a0425011e21091028)]),(47046481946136,[(4,0xc085d021e40811023)]),(5229419561113,[(3,0x6020e44151083)]),(30927265286941,[(2,0x221050248)]),(98972421886367,[(5,0x18204a0214880642031080)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(39334737395074,[(14,0x38013a008c101e023290134089a023d00a6420120448a044411a09050120)]),(89106238079109,[(20,0xd002e083301054806a084500a260032404902045006221710838441c212a090904248120404ae025500c3)]),(44541315614729,[(19,0x7001f20158401c043d200a88034088a0214c0024219204b88864302a110d024b8125404b2025500c8)]),(41327134808590,[(16,0xc8066200f080f4807a080d021a600122009083c821a2085102c8442c121a049500c6)]),(1460507665170,[(20,0xc403e041701094807a084d0126808b40299205c8822440b20858841c301e110908478245c10ae084b0120)]),(37427956859028,[(11,0x7003310158084a200d021e8085220b9040c500220470420)]),(18557980128150,[(18,0x34015900bc405e100f040d8104a0405009a6013240390854811a280d11048814c300e109100c0)]),(100755147110679,[(4,0xc802c840a20810424)]),(5070514192537,[(9,0x1c005c083c8806410711048841c412e1811084b)]),(112300515318044,[(4,0xc2006042a88051082)]),(108561744138405,[(6,0x304058108a2044820e10810242)]),(80855589265446,[(3,0x51002420b108a)]),(6091363769255,[(3,0x7000a480f1046)]),(85845675773352,[(3,0x68012880d1042)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(12946459278466,[(19,0x6202f0407808cc0445401a90134409a104d0226809130049080482224089140888234212e09050120)]),(106423806165507,[(22,0x380018800c105e042a88154205a082500966013220a90824821a241910418816440aa1805088382414092e025100c6)]),(13233124721028,[(21,0x19007c1036041aa0074400a104500b2601722039084c822a409712078823c3002111508838241c108204910129)]),(106698424123525,[(16,0xc8056202b01054806a10450422805120408a00c442e1107084a824241092048100c3)]),(79784674446216,[(8,0xe00360422440f208b90254500a22151022)]),(18153036548105,[(10,0x320158087a40150222808522058a004302a110d024a)]),(67921574402574,[(6,0x32019480791004483220590842)]),(9180699296527,[(12,0xe00060232a017440ba02250106410f12068880c2116084500cc)]),(32584207027089,[(15,0x6082702054807a103d041e810f404390244483221190c018421c109204930122)]),(92920336210195,[(3,0x5023280891023)]),(90204514992276,[(7,0x7003310198084a800c882621091028)]),(5070514192537,[(5,0x18206a0104441221070c08)]),(39723358309149,[(5,0x14407a0464841622051082)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2624] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2624]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 2624]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 2624] tree2624 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(12946459377026,[(19,0x700274019a008c101e0232a00d4809a044d01268091402990804820a4089140888414411a09050120)]),(107241368886276,[(20,0xd0036401f080d8403c1036041aa0074400a104500b24213208a9025c411e1801088a82454108204870129)]),(80310145056901,[(21,0x1a005c1066020a900d4208a084500a2480920408a00c442e2107104a8441c212a090904248120404ae025500c3)]),(106173002795912,[(19,0x7001b20058808c10460422a005440aa103d009a420b2083902544416204508808241c0926024900c3)]),(106113949992969,[(14,0x3800f900ac200e021e90054402a0855022a8085108886054221a049700c8)]),(55913513388938,[(17,0x1c005d001e2027020d8082a802d0416810b40459081c820e2109104288124300a1081042b)]),(23941151234574,[(7,0x64033080f4101a0214441220590842)]),(40143780174355,[(7,0x6401710154804a0464900228171023)]),(28631058530452,[(2,0x281091105)]),(5070514192537,[(6,0x3800b810792044501222090c08)]),(90443690595738,[(3,0x5401680912403)]),(98972421886367,[(2,0x30213480a)]),(61769637270176,[(2,0x2880d0843)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(56823576837506,[(18,0x38013a008c101d401a90134089a024d0122805330049080481122811120688234120a08550120)]),(4986787503108,[(21,0x1a006c803e101b08078206c0835400e88014208a0164c02e4407210b90454812e240f10478422c210e09150420)]),(71514052034693,[(20,0xd002e083302174806a10450422805130019202481022803110b88254212a090904248120404ae025500c3)]),(35745625081865,[(18,0x3800fa005c80561007040f4802a0415010a8045300090864812e1815024b8125404b2025500c8)]),(23941109291534,[(14,0x38003900cc203d2006820322009083c821a2419110488164121a049500c6)]),(26772885341583,[(15,0x70002a017440ba045d0112808324019043c8112281112068880c409a108900cc)]),(2243584770196,[(12,0xe00661032a0034807a0425011e441720818a004421208410125)]),(62126124478486,[(10,0x34015900bc10360412840f4080a023c900e20530c03)]),(46473963778201,[(14,0x3020f5004a202d0816820b40259041c481a2209108a8825c302a10970120)]),(88219761772955,[(5,0x1a002c1064880e210f0c01)]),(21086588319776,[(3,0x484064085108b)]),(9110201468066,[(3,0x54022210b0243)]),(89870600372389,[(2,0x288110242)]),(6106396119975,[(2,0x2480f1086)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 2184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 2184] tree2184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2045541294336,[(15,0x70027200f840ac1055201a84134109a015c90164097110388414220a10830244)]),(85282486002945,[(21,0x1c006c8026201f0407480ca2035041a8085402692054880e410320418a05448122101102486054211609150429)]),(48130831464962,[(19,0x7002710178203c04660222a00d4809a084d0226809140299802482222811120688234212e09050120)]),(27533612253317,[(23,0x6402b1015820cc0415202284114108a041d00a2600324049020450062217104a86034220e090904248120404ae025500c3)]),(38613067081734,[(8,0xa10250112440120808880c4232048f0122)]),(53396437322120,[(8,0xa8015102a40931207881142202048f0124)]),(52916997316876,[(5,0x18084a8034902244190c05)]),(47383322145805,[(8,0xc201cc026440520888904441261111012c)]),(17976792318735,[(11,0x700030811808ca805d102e80833006890344406084500cc)]),(57748848566547,[(6,0x284194044910244092111100c8)]),(28631863836820,[(5,0x18400c0425021244131028)]),(29981289361561,[(2,0x2880b104b)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN10.H1 := by
  intro m hm
  change m ∈ ([3328, 3136, 1312, 2624, 800, 2184, 2576] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified3136
  · exact verified1312
  · exact verified2624
  · exact verified800
  · exact verified2184
  · exact verified2576

end E19StarGroup63ebc44e0c6dN11

namespace E19StarGroup63ebc44e0c6dN12

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65721675849090,[(17,0x1c009d0046080f01194809a101d0126809140299080481122811120388804411a0905042a)]),(73706262672388,[(26,0x3800d9006c2036100f040d8109a2005040e8087402ca011cc02e4407210990454812e240f10478810c30021115048a8210404a6024700c3)]),(45254070960773,[(19,0x6802b2003820cc0415201a84114108a014490124107120c8885c220e090904248120404ae025500c3)]),(20999364785165,[(19,0x7002f40058801c201d081a8211300992044880a411112078884c4126181104838211c091e025900c5)]),(1366928955918,[(12,0xc401d0406808540279205c8802410f140b881642216049500c6)]),(30248163981843,[(4,0xa4024c02e28170122)]),(101827537436825,[(15,0x70017020f8083a406504168041220a9041c5012240911048812430221097012a)]),(88112121436444,[(7,0x6042b01014402a104cc01648111105)]),(107768514908575,[(11,0x6201f04198109a102490064203102584214122e08510242)]),(55064884215971,[(6,0x3400f880a9800c812228030848)]),(28079031132198,[(7,0x6401308114800a2004212610890244)]),(556647092279,[(2,0x3100d440b)]),(65130160292800,[(2,0x340171020)]),(111269125161934,[(2,0x340014406)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(54821819070976,[(17,0x1c009d0056042aa00f4209a084d00ae601124059104482224097110388414220a108d00c2)]),(37704327333251,[(22,0x380018800c08554016900b440aa102d0412804b30099204c882a410d120c8826440b220550c028441c120a025100c6)]),(38521894257028,[(20,0xc1036041b01155003a200508228059300b9101c84264115204b8903c411e180108838241c108204910129)]),(53921866055813,[(16,0xd002e083301054806a084490124081110b88254212a090904248120404ae025500c3)]),(35745222592521,[(21,0x1c007c0856021e90054402a0445010a6001220590864812e2215108a88154302a110d024b8125404b2025500c8)]),(76698336406030,[(10,0x3400f8805a203c841e2415110488164301e1085024a)]),(55842574968344,[(8,0xd005e20068809404490204480e09110429)]),(110092102486813,[(7,0x7000a8119240b8901c420a20870420)]),(52993900385696,[(6,0x31005820aa021c421620510c09)]),(18914272905764,[(5,0x1a007c4065020a1819084c)]),(98447775309862,[(2,0x280932405)]),(180760019115,[(2,0x304154086)]),(4176266125871,[(2,0x2808f2084)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree832 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21742552300674,[(19,0x6802310178203c0465401a90134409a104d022680912100902244222208d10288425c122208510120)]),(44600301308808,[(21,0x1c006c8016202302115006a2035081e804d22079085c820e4097204a8903c442a204508808241c0926024900c3)]),(79725687179273,[(20,0xe003e402b08038087a40150222808522059086482224097102486054221a0849024b8125404b2025500c8)]),(41513964317198,[(18,0x320198805c205e101f01074807a080c8802410d120a88864411e2059088684214121a049500c6)]),(10598808668433,[(21,0x1a00ac8066102b0413810aa104d042e808722099042c81222413110288464302e110b084b8245c1092049300c3)]),(63816235925652,[(8,0xe00661002a003408489044441621090c0a)]),(106516671411094,[(12,0xe005e802b08078104a403d021e804d10808821440a618070848)]),(72584147276191,[(2,0x282130c03)]),(44176374436512,[(2,0x304154026)]),(29196207397799,[(2,0x301154023)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified832 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 832] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 832]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 832]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 832] tree832 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(100094545402884,[(19,0x6101b08078106c04554032a0074400a104500b24407210990454812e208f0c008421c122a08410129)]),(53921731936389,[(23,0x6801708098082a40350822821140289800c9012440b20859020450062217108388254301a1107084a824540902025500c3)]),(53337408636937,[(22,0x3800f8401c0856021e90054402a0445010a6001220590864812e2801110a8845440aa181508868125c092a025500c8)]),(76511508994574,[(12,0xc401d0406600122009083c821a2209104288164121a049500c6)]),(17976792318607,[(18,0x380018801c084d402e88174044a020d00ae4803208790224502222031046881341222084500cc)]),(36573226437650,[(14,0x340158807c082d2026840d4100a022cc0224811108384424109604830120)]),(105852482257427,[(5,0x1880aa8025023208470247)]),(2243584770196,[(2,0x2840f1023)]),(84235351392409,[(4,0xe002c40821811084b)]),(48518376181149,[(5,0x15007a0464902e20870881)]),(44290291815582,[(2,0x340175004)]),(55163830178207,[(2,0x281010842)]),(1322087387684,[(4,0xd003d100281131025)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(48130831464450,[(20,0xd0046202f01195006a404d040281134049a024500a6600922049080481122811120688234212e09050247)]),(1145173639301,[(25,0x1a005c2026020aa0154806a0845012a80513001920248816410b20408a00c482a2217104a8441c212a0915024c8125404ae025500c3)]),(9356943525897,[(21,0x1900ac40360433010f4802a20150432811140429800488164219204b8a004302a110d024b8125404b2025500c8)]),(36585534954894,[(18,0x320198803c203e021a820340429205c8802410d120c88824411e20590c0b8442c121a049500c6)]),(10257945037586,[(23,0x6201f08178105c0425202682014049a022d00a6481722089102c8216240711008841c4106110908418242410b2084b0120)]),(286480990739,[(10,0x3200b5004a0464c02e408d11048845c108e048f00c8)]),(37427956859028,[(7,0x61003020b5001a403d021e41031028)]),(13866607215001,[(6,0x2804120418841c40921811084b)]),(94708329273628,[(4,0xa2015020e48111105)]),(2387272044959,[(13,0x1a00bc802e102ea00b4403a015c84064101120b8812c300e10850428)]),(1322053308964,[(3,0x6801e42151086)]),(90201169731622,[(2,0x28801108a)]),(89763342799926,[(2,0x288091049)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 3104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 3104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 3104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 3104] tree3104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1937887279616,[(16,0xe004e802b0417810aa803d08268213402b980449016411120488881c422e108300c2)]),(9098168384642,[(17,0x1a008c101e020aa00d4809a204d0826811340489802481122811120688234220a108f0482)]),(47605971780995,[(20,0xe00060413010d5005a2055081682094045a012c9026441521048a06448322099102c88154220e090500c6)]),(50788319680900,[(19,0x6801b200d8208c084d400e880142089805c880e4213208a9025c481e208f08838241c1082048b0121)]),(62717959012485,[(17,0x1a005c1066042f01054806a084500a2480914018885c220e10810484821240902025500c3)]),(10472441358342,[(14,0x3200b8206a08250112804524009085c82022815110188464211608450247)]),(2000528026887,[(11,0x7001340174809a204d01264417210b88454109604910121)]),(26949129570313,[(9,0x1900aa40150222440b210c82154092a025500c8)]),(67921574402574,[(8,0xc80652006440120868882440b21085024a)]),(72612328947860,[(4,0xd005d021248171028)]),(1908040567707,[(4,0xc0855102e810f1103)]),(72584142819743,[(2,0x304091025)]),(111653089909033,[(2,0x240991024)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(80003212845440,[(18,0x380159007c405e102f02155007a084d00ae600f24059081c8222409111038843c302e048300c2)]),(48130831465858,[(19,0x7002701198088a8035202681134049a024500a6600921009044481122811120688234120a048f0120)]),(80853089819652,[(19,0x6401f08078106a801d10028411402c9805c842e4115204b8903c411e1801088a82454108204870129)]),(62717824794757,[(20,0xc8056202b08098082a40350822821140289800c9012410b14018885c412a1107084a8245404ae025500c3)]),(36895080163334,[(15,0x640171013840ac084d0816820940449202c84022815108c86044211609150422)]),(79784053689224,[(14,0x3800d8808c082e022a881542079082c822e40951207881142202090700c3)]),(35745222592521,[(9,0x1900ac40361007010f4402a0445010a18150886)]),(58455060482698,[(9,0x19004c404e020a880b408588834410a10810427)]),(88651125219596,[(7,0x5401a8215240689014420a108b0123)]),(59125481380366,[(6,0x3080f4807a080c40b21085024a)]),(26772885340943,[(6,0x3800140448880c2116084500cc)]),(56785945407763,[(5,0x18105a0464900220490c00)]),(63815430619284,[(5,0x14807a023c421220510420)]),(2387272044959,[(2,0x30213480a)]),(38561600702756,[(2,0x288011086)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2592] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2592]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 2592]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 2592] tree2592 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN10.H2 := by
  intro m hm
  change m ∈ ([1288, 2368, 832, 2336, 3104, 2240, 2592] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1288
  · exact verified2368
  · exact verified832
  · exact verified2336
  · exact verified3104
  · exact verified2240
  · exact verified2592

end E19StarGroup63ebc44e0c6dN12

namespace E19StarGroup63ebc44e0c6dN13

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65723017575554,[(19,0x6802310178203c0465202684134089a0244c01242012044890344222208d10288425c120a08510120)]),(45130069508229,[(23,0x7000b400b8402c1066020a900d4208a084500a2600324049082c81022419110b88254220e10950484821240902025500c3)]),(53337406539785,[(21,0x1c007c80561007010f4802a0445010a6001220590864812e2413102486054221a0849024b8125404b2025500c8)]),(12203270190093,[(20,0xe005e800b10038403a1035042281092408910148222240f1109884244126181108458241c108e048f012c)]),(59106150361614,[(9,0x1900cc402d201682032086881643016108500c6)]),(23792411592977,[(20,0xd0056402f0413810aa103d021e80874027980449022410b2048890644232180308858421c1092049300c5)]),(65438979111443,[(6,0x3200b8105a40248812208d0480)]),(28332996493465,[(5,0x18802c083d008244151024)]),(3939344965921,[(3,0x6802e48031023)]),(28081047087142,[(2,0x280931107)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1937887273984,[(19,0x6802b1017840bc105e042aa00f4209a084d00ae6011240590444812e220710878605c2106048900c1)]),(14915947996417,[(20,0xc8026201f04078107a4065101a8085402692054880628151204884044092181508458245410a6025300c0)]),(56926925002754,[(18,0x34011880bc101d402690134203a08050126809140299080481122811120388234212e090500c7)]),(73714586786052,[(21,0x19006c2006081b02135003a401510028059300b9101c84264115204b8903c411e1801088282454108604910129)]),(45126150463621,[(16,0xd00554006900d420aa08449012440b20838a00c442e209508838245410920481012b)]),(172155964041,[(6,0x320158401a0865010a410b0886)]),(20999379989517,[(2,0x320134206)]),(18993348909582,[(7,0x6101e841541019040440b2110b024a)]),(88345536497039,[(6,0x2881740449083c811222031026)]),(90204514992276,[(2,0x2808f3008)]),(98971213926815,[(4,0xd000c840621011025)]),(29883218202656,[(2,0x340034409)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73706261093380,[(25,0x19006c2036100f040d8106a401d1002808b4043a0165008e601722039084c822a409712078823c410e2047088a8421c122a08410129)]),(106698424123525,[(20,0xd002e400b04198102c0415201a841140289800c90124081140188254220e10950484821240902025300c3)]),(64357146151816,[(17,0x1c006c4045102a804d300b9103c842e4117204a89014408a110104838210c0926024900c3)]),(44534869428233,[(17,0x1c007c80561007040f8087a044500926001210c9022c500224130c0a8125c092a024900c8)]),(100141931278605,[(15,0x6200708078088a1035021248052207890444226209310298601c2116048f012c)]),(39057142495763,[(7,0x6081f020b480aa0464881221170420)]),(107796164167828,[(9,0x1880ac04251006808f220b9085c820628011084)]),(48387396582165,[(7,0x70013200940209044c420e180d0847)]),(108619107935384,[(9,0x1a00ba400d1026841140449204c842a24071023)]),(37468564930975,[(3,0x6042680950c03)]),(36506458950180,[(6,0x38005a007a04148122210d1048)]),(795949042860,[(2,0x3400b0c0b)]),(26531364612525,[(2,0x3800d2403)]),(92499008838836,[(2,0x2840d2087)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(76659013723393,[(19,0x640130407480ca20350202804d240a9100c502a2409108088124302a1085048a8214c0932025300c0)]),(74519110532482,[(19,0x70027200d8203a8035202681134049a024500a660092100902245022240d108688234222e09050120)]),(18153170601993,[(15,0x7001f08034802a0445010a804530009102c843240970c0a84434092a025500c8)]),(23271392742026,[(19,0x62027080f820ac0835200a880b408598024880e420720408883442122085102484204109e04950122)]),(67760404291852,[(20,0xc402e101b04198106a8035083282152408920348832420d204889014442e21050c008422c108204990123)]),(85479534926350,[(11,0x6403310074101a013cc00222091047881642216090d00c2)]),(97141629518607,[(13,0x1c000c400d402e88174044a020c9006281111018442c2116084500cc)]),(62960060589202,[(7,0x60402840d4045a0164c01611090484)]),(57735829903635,[(11,0x70013200b8104a10650412808924008a05c412e204700c8)]),(81408421970068,[(2,0x308015001)]),(65165661450393,[(2,0x220970c0a)]),(19876378892703,[(2,0x302135005)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(32505927869697,[(22,0x3400f9004c403e080f020f5006a4065101a808540269205482064083140a89024420220490c0a8422c122a08530129)]),(21742552399234,[(16,0xe004e80230407808ca8035202682134089a024500a64089140889034411a09050120)]),(99141687018883,[(22,0x380018800c0825401688154104a022d009648132209904345032241910868826440b220550c028441c120a025100ca)]),(20938292894724,[(17,0x19006c201e081b02134208a0164880e4115204b8903c411e1805088a84214122a08410129)]),(18428256093701,[(17,0x1a005c800e200b01054806a105500a24809102986034220e10950484821240902025500c3)]),(82593532192774,[(10,0x3200b810ba102504124101140a88464211608450247)]),(70923123329033,[(9,0x1900ac200e081f020f410aa0444302a049500c8)]),(35427622019340,[(2,0x2a00d024c)]),(50329388358158,[(5,0x1840bc203d201e44011029)]),(20384990808212,[(10,0x38019880ac20060212a0034084a023c882e10850420)]),(13203024493333,[(6,0x380098402a0404900a21070241)]),(793970750358,[(2,0x281011029)]),(8874254637348,[(3,0x51002048300c9)]),(90764758614181,[(2,0x301174408)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(109600134970754,[(17,0x1c009d0046080ea00d4203a024d0122805330049080481122811120688234120a08550120)]),(75364658387972,[(20,0xe0036801b200f8403c084d400e8801402c9805c880e4217208a9025c481e208f0c0084214122a08410245)]),(36329679945861,[(21,0x1a005c1066020aa0034208a084500a2600324049020450062217108188254212a091504248120404ae025500c3)]),(835728410633,[(15,0x7001f20158401c043d100a80852205908645002240111008605404b2025500c8)]),(99137426623114,[(17,0x18809c203e0827020d5004a202c880e4207208390204441a210910428603c10ae04950122)]),(53928778261266,[(14,0x3100f810ac082d040280934045a014c8816410b12038841c302e090900c1)]),(31347685579283,[(16,0xe002e202b040b420ca0824c02e480122049040c811a2817120b8811c1202048f00c8)]),(107755387111444,[(2,0x2808f2400)]),(14159929422742,[(7,0x6402f08078104a103c900e280d0c03)]),(82036294559897,[(9,0x1c005c083e020e880b404b8841c40921811084b)]),(54991956775327,[(4,0xc8065042642031025)]),(79360754913952,[(3,0x6102a820d1028)]),(38730350134186,[(2,0x340111024)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN10.H3 := by
  intro m hm
  change m ∈ ([1344, 3080, 1296, 2568, 784, 1160] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1344
  · exact verified3080
  · exact verified1296
  · exact verified2568
  · exact verified784
  · exact verified1160

end E19StarGroup63ebc44e0c6dN13

namespace E19StarGroup63ebc44e0c6dN14

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(48130831465858,[(17,0x1c009d0046080f01194809a044d0222805340289802484024089140889034120a024100c8)]),(73706262676612,[(22,0x3200d8406c201e081b020d4400a081d020e8043300b9101c84264115204b8903c44261801088a824541082024700c3)]),(97902331101317,[(20,0xd002e083301054806a10450422805130019202481022803120c8441c212a090904248120404ae025500c3)]),(1965050669830,[(17,0x1a000c802e042f01134204a0825008a4815240590804502a2203108c86044211608450247)]),(44537020581897,[(10,0x3800f900ac200e021e90054402a0444302a110d024a)]),(62973805632014,[(18,0x310078407a080d00a66001240b91004841e241911048843440b2181708858243410ae049500c6)]),(11039208032276,[(16,0xe0066202b04198084a403d1002810924009105c82062801110888424108604930125)]),(97722750219158,[(11,0x6802b10178403c10360412900f4207a0404811a204b0848)]),(39182497003799,[(4,0xc802c810621170849)]),(3066034136216,[(3,0x5102620470848)]),(107490451816601,[(5,0x1c005c041c882a2049084b)]),(81367350940063,[(4,0xa1024822e204b0842)]),(37694958011555,[(2,0x3400f4409)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83313861377410,[(18,0x34011840ac101d401a90134049a024500a66009210090224502a2811120688804411a0905042a)]),(62717959012485,[(23,0x70023400b8806c1065201a84114108a044500a2600324049020450062217104a8441c212a090904248120404ae025500c3)]),(88522183215113,[(18,0x3800fa005c200e081e81054042a0114c0024219204b8825c302a110d024b8125404b2025500c8)]),(103071720970766,[(16,0xc401e101e82034087a013c8802410d120c88824411e2059088584214121a049500c2)]),(97141629518479,[(16,0xe0006200688174044a020c9006420f2087902245022240d110188224409a084500c4)]),(18979696135186,[(20,0xe004e081b02158105a404d081a80934045a014cc016481122059042c480e110908478242410ae084b0120)]),(110512521206291,[(13,0x1880ac102d40129009420c9200488122817102384444091e024500c8)]),(84407114936473,[(18,0x308118107a80251016840b410598024882a4107120688824412a20490c0a84464212e024100c3)]),(258831550875,[(5,0x1a002c102d100e44070c01)]),(11080285870495,[(4,0xc084d02024203084b)]),(71690831039012,[(9,0x1a007c081d10028405210a90244501a204b0241)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 2312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 2312] tree2312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(94251199767809,[(19,0x6801f20098203a80352032880d4080a013490324403120488124302a110b08428214c0932025300c0)]),(4150366354818,[(17,0x1c009d0046080f01195006a404d022680934048a014c81122811120688234222e09050120)]),(80310145056901,[(20,0xd002e083301054806a10450422805124049085c81022803110b88254220e10950484821240902025500c3)]),(72182534088710,[(18,0x3200b8109a80250816808940229202c8802420120478a05444061811084582454108a048f00c7)]),(97318007277577,[(15,0x7001f08038087a4015020a808540229102c843224130c0a84434092a025500c8)]),(41371990995212,[(13,0x18805a803508328215240891064811e2405110b86004108204990123)]),(50295162837518,[(15,0x640331007840bc203d0406810f402791004502e2209104788164210a090d00c6)]),(48390114236947,[(3,0x50832408d1023)]),(106516667216790,[(15,0x7002f2017880bc201e0412900f4207a043c900e420920468821440a611110848)]),(72584142819743,[(9,0x1c00bc403e04270101404a8905c4416204b0428)]),(61768560478880,[(2,0x308155002)]),(13822052243748,[(6,0x3021544009083c811e220d1048)]),(82174824022181,[(2,0x301174408)]),(38231803042727,[(2,0x2208d0c0a)]),(24274436001192,[(2,0x310034406)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2320 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(107594085900544,[(17,0x1c009d0056201b08175007a104d0426805724059104484224111204888414220a10830244)]),(92111296576002,[(19,0x700274011880bc101e0232a00d4809a044d0126809140299802484022811120688234212e09050120)]),(91298447137796,[(20,0xe0066100f040d5003a200508228219402c9805c880e4213208a9025c481e208f088a8421c122a08410129)]),(45130070556805,[(18,0x340158806c1066020a900d4208a084500a26003240490204500611070484821240902025500c3)]),(62192530344328,[(10,0x3800d8800a205484164117204a88114220209070247)]),(79719241517065,[(15,0x7001f08038207c043d0222600121059022c422a20550c0a8125c092a025900c8)]),(6348923247118,[(9,0x1840ba403d0406440120868906440a6108500c6)]),(76457939450511,[(14,0x30101500ba2045082e80894041920449006240d1081882344086084500cc)]),(45367975205906,[(9,0x18084a404d0126808b22059042c502e21070884)]),(2243047901332,[(5,0x1840ca0425011e44170420)]),(30795210537749,[(6,0x3401340209104c822621170c06)]),(47114930692120,[(6,0x340174208a0224480e20470c09)]),(13866576261529,[(3,0x54012820b0c08)]),(45405094349348,[(2,0x3400f4400)]),(76462255397799,[(2,0x2208d0c0a)]),(88791237495980,[(2,0x281012405)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2320 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2320] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 2320]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 2320]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 2320] tree2320 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72409713811712,[(15,0x6802b08175007a104d0106805724059104482224091110388414220a10830244)]),(48130755966978,[(21,0x1a004c405e080f01195006a404d102a81134049a024500a66009240a9080481122811120688234212e09050121)]),(72766292854147,[(17,0x18800a802d102a808b40259804c9026441321099043448322059102a86014220e090500c6)]),(27533561766021,[(17,0x1a005c1066020a900d42089800c820e2803110b88254220e1095048a821240902025300c0)]),(21476190046600,[(11,0x62023040f440aa103c84164095120288854408a08430247)]),(35745222592521,[(20,0xc8056100704138087a4015100a811140429800488164219204b8a004302a110d024b8125404b2025500c8)]),(3407193945101,[(16,0xd0016402708074408a10350212481122029044448222213104986044211609070423)]),(103105946491406,[(5,0x1a000c203d201e20590842)]),(91833650297363,[(6,0x3040f5004a4024422e08410122)]),(11930535010328,[(8,0xc805e1027010f4087a0225009220470426)]),(72059496243238,[(3,0x51002420b108a)]),(11803673436457,[(2,0x31001108b)]),(72023658338349,[(2,0x221130c08)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90349888963971,[(20,0xe0006200302095005a105d0412808b40259804c9026441321099043450322419104c88154220e090500c6)]),(19837005529221,[(18,0x34005820cc04150822821140289800c81022803110b88254220e108104848120404ae025500c3)]),(80841185536006,[(17,0x19005c1036042684094104a0225008a4801210b904044406211908478422c122a08450247)]),(88521789114377,[(17,0x1c007c80561007010f4088a0214c002440b210a904545002110d084b8125404b2025500c8)]),(76683441904142,[(18,0x31007840bc203d403282034087a013cc0024401120c88824411e205908858421410a6049500c6)]),(82652411310611,[(14,0x3800b880ac202e081ea009420ca04449002440911048845c412e08470122)]),(107801021136916,[(7,0x60212a00324008904440a208430125)]),(19807584686495,[(2,0x304191025)]),(3494452597408,[(10,0x38015900bc403e102a810b20428905c422e20510429)]),(83641040603428,[(7,0x6801f02075004a0414811e24030420)]),(101952241566634,[(3,0x6802280831087)]),(18407463488684,[(2,0x3400b1022)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 642, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 642, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 642, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN10.H4 := by
  intro m hm
  change m ∈ ([1284, 2312, 776, 2320, 3088, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1284
  · exact verified2312
  · exact verified776
  · exact verified2320
  · exact verified3088
  · exact verified1216

end E19StarGroup63ebc44e0c6dN14

private theorem E19StarGroup63ebc44e0c6dN10.checked : E19StarGroup63ebc44e0c6dN9.H1 := E19StarGroup63ebc44e0c6dN10.main E19StarGroup63ebc44e0c6dN11.checked E19StarGroup63ebc44e0c6dN12.checked E19StarGroup63ebc44e0c6dN13.checked E19StarGroup63ebc44e0c6dN14.checked

namespace E19StarGroup63ebc44e0c6dN15

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 1183,
finish [(907095056768,[(16,0xe004e101702175007a104d042660112405908448222409111038843c3016048900c2)]),(101743810747396,[(16,0xd00361003020d500ca2004880e4217208b9025c422a208f08458421c208e09010421)]),(91594978043910,[(14,0x3021728089202c8802420120808880c4232208b102286044208a09150247)]),(28759458286217,[(14,0x308034802a0444c002480b20859025c442a205504218125c092a025500c8)]),(56805826300554,[(13,0x1c002d001cc012500522038821440ae1081082b8213c092a024d0122)]),(19852476749198,[(5,0x1220088824210a104b00c6)]),(98550311631503,[(8,0xc0804a01e48032109902245022208d00cc)]),(38772249693202,[(8,0xa404cc022481122058841c211e09090120)]),(3342593065108,[(16,0xe003e1032a0034400a103d021e808f220b9040c808e28111108884243002024b00c2)]),(38486623948822,[(13,0x1c007d0056100f0217480894054842a4055140688214300e10850480)]),(31631900551321,[(2,0x2a0092801)]),(63362858302877,[(5,0x1a0098a05c440a10410246)]),(53514428518815,[(2,0x240430242)]),(2448979433764,[(2,0x3400f00c8)]),(40942869447077,[(2,0x2820b2024)])] [(0,[(23,0x8000000000008008008008008008000000000000000000000000000000000000000)]),(0,[(22,0x8000000008008008008008008000000000000000000000000000000000000000)]),(0,[(24,0x8000000000008008008008008008000000000000000000000000000000000000000000)]),(0,[(19,0x8000000008008008008008008000000000000000000000000000000)]),(0,[(20,0x8000000008008008008008008000000000000000000000000000000000)]),(0,[(20,0x8000000000008008008008008008000000000000000000000000000000)]),(0,[(20,0x8000000000008008008008008008000000000000000000000000000000)]),(0,[(19,0x8000000008008008008008008000000000000000000000000000000)]),(0,[(16,0x8000000000008008008008008008000000000000000000)]),(0,[(16,0x8000000000008008008008008008000000000000000000)]),(0,[(16,0x8000000000008008008008008008000000000000000000)]),(0,[(15,0x8000000008008008008008008000000000000000000)]),(0,[(15,0x8000000008008008008008008000000000000000000)]),(0,[(10,0x0)]),(0,[(10,0x8)]),(0,[(10,0x8008)]),(0,[(9,0x8008008)]),(0,[(10,0x8008008008)]),(0,[(9,0x8008008008008)]),(0,[(10,0x8008008008008008)]),(0,[(10,0x8008008008008008008)]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(0,[]),(0,[]),(0,[]),(8,[])],
finish [(53722307967488,[(17,0x1c009c0855401e84134109980449016441120889025c440e211710418602c211a024700c2)]),(81685482406659,[(15,0x700030417810aa20150816441520869014444122083102a82414092e024900ca)]),(40171159601540,[(19,0x6801b040d8106a801d10028411300b9101c842e4117204b8903c422a208f0c038422c120208430248)]),(28690738809481,[(19,0x7001f02154802a0444a016480b22059082c82164097120088854422a20490c0a8210c092a025500c8)]),(10626743732874,[(14,0x3041381069801ca00a4407210390204441a210910428812421021057024a)]),(71510192433678,[(5,0x12086890542096090d00c6)]),(90549365395600,[(4,0xa040d012e40551081)]),(55860420270616,[(2,0x304172400)]),(107343323413277,[(9,0x1a0099404c902e2205104388114208209170122)]),(13278101461407,[(4,0xa802ca00640570c03)]),(20007342544420,[(2,0x3400f00c8)]),(38744113061925,[(4,0xa082c80922411084c)]),(48419861506086,[(2,0x290012025)])] [(0,[(23,0x8000000000008008008008008008000000000000000000000000000000000000000)]),(0,[(22,0x8000000008008008008008008000000000000000000000000000000000000000)]),(0,[(22,0x8000000008008008008008008000000000000000000000000000000000000000)]),(0,[(21,0x8000000000008008008008008008000000000000000000000000000000000)]),(0,[(22,0x8000000000008008008008008008000000000000000000000000000000000000)]),(0,[(20,0x8000000000008008008008008008000000000000000000000000000000)]),(0,[(20,0x8000000000008008008008008008000000000000000000000000000000)]),(0,[(21,0x8000000000008008008008008008000000000000000000000000000000000)]),(0,[(16,0x8000000000008008008008008008000000000000000000)]),(0,[(16,0x8000000000008008008008008008000000000000000000)]),(0,[(16,0x8000000000008008008008008008000000000000000000)]),(0,[(15,0x8000000008008008008008008000000000000000000)]),(0,[(15,0x8000000008008008008008008000000000000000000)]),(0,[(10,0x0)]),(0,[(10,0x8)]),(0,[(10,0x8008)]),(0,[(9,0x8008008)]),(0,[(9,0x8008008008)]),(0,[(10,0x8008008008008)]),(0,[(10,0x8008008008008008)]),(0,[(10,0x8008008008008008008)]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(0,[]),(0,[]),(0,[]),(8,[])],
finish [(40171159591940,[(21,0x1c00cc803e1003040d5003a200508228219402c9805c880e4117204b9010c481e208f08458421c208e09010421)]),(36619396950022,[(18,0x3200b8206a10250112804528089202c88024101140a8880c42321811082582454108a048f0122)]),(84731310682504,[(22,0x3800d9002c200e081ea0054806a2055009a5001240b9105c822e4097204a9015c481e221510228241c091e024900c9)]),(2313574418697,[(17,0x1900ac200e081e90054202a0855020a500b204b901544102181504218125c092a025500c8)]),(44049626411277,[(15,0x7002f08074806a1035042260052402890444226209310298601c091e025900c8)]),(27531847846036,[(12,0xe0066100288014087a023cc022441320429015c502222111084)]),(29446371400216,[(7,0x52006820940848a04c408e1091012a)]),(57366941950105,[(8,0xa802502162209108386054212e105900c3)]),(44745239084058,[(4,0xa04450126240b1025)]),(44681648068892,[(2,0x240430c07)]),(72094029449505,[(3,0x490061091082a)]),(24587783176355,[(2,0x2280300c2)]),(55225495623972,[(2,0x281052407)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(48185423962496,[(18,0x38013840ac085d401e84134109a015cc01e421120889020c440e21170c058420c209a048900c2)]),(13851600018436,[(19,0x6401f08018106a801d10028411402c9805c820e408720238903c411e108b0821824041086024300c3)]),(38543542298630,[(19,0x6401708158109a102d0412808940229800ca022480b210090404502a21190c0884114122a08450247)]),(2302862395657,[(18,0x3800f900ac200d200a88054202a0414a016480b21059022c8092181504218125c092a025500c8)]),(80325616278030,[(12,0xe000e101e88034042904344832220910478816410ae049500c6)]),(109140624772498,[(15,0x7002702014809a084d01164811208590144480e220110838820c211e09090120)]),(71512044519572,[(12,0xe003d400688014207a043c808e281110848821440a209010125)]),(29281015388696,[(12,0xc085520068109300892004842a408114098811c302610910128)]),(47574419122329,[(5,0x150049400c481a22090c0a)]),(737870385567,[(6,0x2810128079080c482e204b0828)]),(98052402265248,[(4,0xa8015041a48131028)]),(24415984484515,[(2,0x2280300c2)]),(90409909655844,[(2,0x281051106)]),(67502410334629,[(3,0x4a00242091041)]),(88020012389287,[(2,0x2208d0c07)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(12395998920066,[(20,0xe004e080ea0134809a2055022680934048a014cc012420120889022480a2280d120688234208609050120)]),(59694176109955,[(18,0x380018104a20150816804b3009910548226408320288a06448322083102c88154120a025100c6)]),(13782880534916,[(19,0x6401f040d8106a801d10028411402c9805c88224407210b9045c812e240f10478601c211609010248)]),(82841524850056,[(18,0x380119002c103e0422a005440aa0134a0024117204a8903c440a2045082a8241c091e024900c3)]),(99059885639945,[(15,0x7001f20014802a1015020a600128059104c8416408b1200860541086049500c8)]),(41792608511121,[(17,0x1c007c805e040a840f4107a043d011e501120859024448321803084384124109a024500cb)]),(71512312957076,[(14,0x380198209a800d1002810f40479405488264047110888424410a18150125)]),(91026745730200,[(13,0x19003c105e042e90094044940048082281310238600c2122084d024c)]),(48536489437337,[(11,0x6041ea0094805a102d0096440d10838825c212e10590420)]),(89869068012443,[(5,0x148088881c421e10830243)]),(36974579235613,[(6,0x28119210588814420a20450420)]),(35819163277727,[(2,0x284151105)]),(4987032863138,[(2,0x240931085)]),(55225537567012,[(5,0x141029100c500220910241)]),(5757960487333,[(2,0x304054105)]),(70427826410023,[(5,0x141049803480a6210d0485)]),(20067063553088,[(2,0x282051020)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(38646624135174,[(19,0x6082702134205a0225008a501124059100484024101140a8880c4232208b0c0884114122a08450247)]),(90274513029385,[(20,0xe003e1007040f4802a2015080a82154082a0154a01640971100884444102181504218125c092a025500c8)]),(107346438488719,[(18,0x38001500ba2045042e81174041a015ca01e480321079043c811e28111206882341222084500cc)]),(105942528184464,[(14,0x308058106a405508328103404b9082482124089202a8a054420610530127)]),(73433279191576,[(20,0xc204e082f02154801a1045041281092400908548102281312038811c21220913048882134093202550128)]),(57917101453465,[(15,0x7001708118202c083d4012880b4085a012c882a2209108386054212e024100c3)]),(36974579236253,[(10,0x3800fc002a203ca026441320898901c408a18170820)]),(566075888031,[(14,0x38017820ca802d082a809520218905c4416204b0c0384214122e048500c0)]),(24278549201059,[(3,0x5202a40411401)]),(46429478132004,[(5,0x15004a08148806104b00c8)]),(67330611642789,[(2,0x241070840)]),(39623903223846,[(2,0x290012206)]),(70427826344871,[(4,0xa082480a6208d0c07)]),(6202407289788,[(2,0x288012029)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 84, 176, 2184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 84, 176, 2184] tree2184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN9.H2 := by
  intro m hm
  change m ∈ ([2184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2184

end E19StarGroup63ebc44e0c6dN15

namespace E19StarGroup63ebc44e0c6dN16

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2320 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(3917206036872,[(21,0x1c006c4046100704155002a2055009a4817220b9085c81264049120a88454408a1107082a8241c091e025500c9)]),(22716569619081,[(19,0x7001f08038207a10150222804530009202c812e2115104088154302a110d04218125c092a025500c8)]),(79467159523854,[(16,0xc401e101e82034042980648802208f10298442c210a104b04868215c092a025300c6)]),(79208895406228,[(15,0x700331015820ca2005021e808f30089200c882e40471408884242212024700c2)]),(54434710522773,[(18,0x380098402c100d201e820d4080a0104c026500f22099084c80a6240d108b84244209a04830125)]),(91026142076952,[(15,0x6200690034208a02250092480121008a04c480e204708488244c1222084d024c)]),(63517332485657,[(13,0x15004a202d0816820b22069080c8106404312068825c302a10970120)]),(99749338291227,[(9,0x14808a201d0822808128018901c410e104300c7)]),(18227111451039,[(10,0x2a00b410aa0254a006480714038812c300e09070428)]),(3494402266272,[(2,0x221170c07)]),(55746839222820,[(2,0x228010825)]),(97897884756006,[(3,0x5200240891407)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(86153605947776,[(16,0xe0056201b08158082a803d0426805730079202c8422411120418843c2106048300c2)]),(88833381729667,[(23,0x7000310018402a20150816820b4045a012cc0264813208690144500a241910868826440b220550883824140906025100ca)]),(14401355832324,[(17,0x1c00cc201d400e88014208a0864c02e410720438a004481e208f0821824541086024300c3)]),(39094103418886,[(19,0x6202708154205a08250112804530019404484024101140a8846441161811082582454108a048f0122)]),(3918414072200,[(8,0xa8015102a421720499015c408a11010421)]),(98587272350346,[(15,0x62027080f8082a202d021660092803940148102208508408213c092a024d0122)]),(52906544900622,[(9,0x18083a021480a6241910478814c210a104b0486)]),(50355675826962,[(5,0x18084a1034a02224070847)]),(52820616333460,[(4,0xc0425021e40471408)]),(107224153344917,[(15,0x7001308054807a0404c026500f20869014c502e240d108b84244209a04830125)]),(29453490921496,[(7,0x6022e9003240090804408e09110426)]),(45925146441241,[(8,0xc04154012420320419010c481a181500c3)]),(28659522489757,[(4,0xa0464902e20450820)]),(17780360122783,[(6,0x3801550059403c4096180700c0)]),(21202275206307,[(5,0x1480aa044c8122181700c2)]),(38183107336484,[(2,0x28105210a)]),(36325099806758,[(2,0x290011044)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(24580954798592,[(15,0x70027100d820aa803d08268213402b9803c8422411120488845c2106024700c2)]),(14332636348804,[(21,0x1c00cc1035400e88014208a086500b2601722089101c842e4117204b8a004481e208f0c038441c122a09070248)]),(83083209329032,[(18,0x3800d8800a2055081e804d28009103c842e4117204a9015c500a204508808241c1086048f0124)]),(1486774114448,[(21,0x1c00bc403608330115480aa205d08328103404b9404c8812420f2084901545016210310458424420a604950127)]),(27086649407761,[(15,0x60827010b410ba021ca02e4091120c8845c412e20570c018442c1092049300cb)]),(88004988422292,[(7,0x60212a0034087a023cc02240470884)]),(1658152209301,[(14,0x2900f4106a04050082601328079012c482e240d108b84244209a04830125)]),(29266591686680,[(11,0x6022e8089402498004408e180308488244c1222084d0128)]),(49230123774361,[(10,0x310195004a082ca0324083202189034302a10590420)]),(41372625750813,[(5,0x14107a0464810a20450420)]),(35269466970527,[(5,0x122019010c500e204b00c0)]),(55792473248292,[(3,0x51002104b00c9)]),(64032076779557,[(2,0x2500100c3)]),(80305698711590,[(4,0xa40048112085100c9)]),(1424070708648,[(4,0xc043d2032104b0486)]),(31938496895273,[(2,0x2900d1024)]),(40375295509418,[(2,0x281130c03)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(50969234383104,[(16,0xe004e102b04155007a104d0426805730079081c82224091108284414210604890123)]),(100735474051078,[(21,0x1c004c1036023284094104a0225008a480b22009080482022815108c8822c30221119082582454108a048f0122)]),(6159708785546,[(20,0xe002e082701118082a402d200a880b4105a044501166007220a9041c4212208510248415c10ae04950122)]),(39966953061007,[(14,0x30101500ba20450106805730069200c8426408f1206882341222084500cc)]),(27877202598032,[(11,0x608329015420ca040d012e4209204490154502a21030829)]),(98417894349075,[(13,0x1c004c102d403284194104a046488122817120b84444208e024900c8)]),(70412802377876,[(12,0xe0066103301095001a403d1002810f40479104c808e28110884)]),(89790881301397,[(10,0x308054800a0834882641132029890342122104d0241)]),(27491507679254,[(6,0x29011408090154501a10910480)]),(29453488300056,[(11,0x6102701174801a10449002420110238443c212209110426)]),(53449934385561,[(7,0x54012880b20419010c481a1811084c)]),(28865680985501,[(5,0x1408c9205c812220450820)]),(88046025103775,[(4,0x9010c4096180700c0)]),(56820716213408,[(4,0xc2054c02e180f00c5)]),(77158182879395,[(2,0x2901300c2)]),(64135155974565,[(3,0x6102a40531041)]),(5195218387882,[(2,0x281130c0c)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2320 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2320] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2320]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 84, 176, 2320]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 84, 176, 2320] tree2320 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN9.H3 := by
  intro m hm
  change m ∈ ([2320] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2320

end E19StarGroup63ebc44e0c6dN16

private theorem E19StarGroup63ebc44e0c6dN9.checked : E19StarGroup63ebc44e0c6dN0.H2 := E19StarGroup63ebc44e0c6dN9.main E19StarGroup63ebc44e0c6dN10.checked E19StarGroup63ebc44e0c6dN15.checked E19StarGroup63ebc44e0c6dN16.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup63ebc44e0c6dN17

private def H1 : Prop := ∀ m ∈ [770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H2 : Prop := ∀ m ∈ [584], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H3 : Prop := ∀ m ∈ [328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H4 : Prop := ∀ m ∈ [2568, 2688, 2816], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([770, 584, 328, 2568, 2688, 2816] : List Nat).all (fun m => (([770] : List Nat).contains m || (([584] : List Nat).contains m || (([328] : List Nat).contains m || ([2568, 2688, 2816] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup63ebc44e0c6dN0.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([770, 584, 328, 2568, 2688, 2816] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup63ebc44e0c6dN17

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup63ebc44e0c6dN18

private def H1 : Prop := ∀ m ∈ [3080, 2184, 2368, 3104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 770] ++ [m])

private def H2 : Prop := ∀ m ∈ [3136, 2240, 2568, 1296, 2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 770] ++ [m])

private def H3 : Prop := ∀ m ∈ [3200, 2312, 2624, 1312, 2592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 770] ++ [m])

private def H4 : Prop := ∀ m ∈ [1288, 1344, 3088, 2320, 2336], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 770] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1288, 1296, 1312, 1344, 2184, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 3080, 3088, 3104, 3136, 3200] : List Nat).all (fun m => (([3080, 2184, 2368, 3104] : List Nat).contains m || (([3136, 2240, 2568, 1296, 2576] : List Nat).contains m || (([3200, 2312, 2624, 1312, 2592] : List Nat).contains m || ([1288, 1344, 3088, 2320, 2336] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup63ebc44e0c6dN17.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([770] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 84, 176, 770] [1288, 1296, 1312, 1344, 2184, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 3080, 3088, 3104, 3136, 3200] [8, 8, 8, 8, 8, 8, 8, 8, 8, 260, 0, 0, 0, 0, 384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 644, 0, 0, 0, 0, 0, 644] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup63ebc44e0c6dN18

namespace E19StarGroup63ebc44e0c6dN19

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1147623513092,[(22,0x3400d9007c4016100f02135003a40150822805922039084c822e409712078822c220a10850823824541086048b0129)]),(277190190597,[(20,0xd0016400710055001a4035082a805124049082c8216408b110b86034220e104d048a821240902025500c3)]),(102040305248262,[(20,0xc802e2023040d4204a08250112804524059100484024101140a8880c42321811082582454108a048f012b)]),(17704579304330,[(19,0x6800f10138209c08351016820b4045a015ca00a4107110688424410a1081082b8215c092a024d0122)]),(19348904588301,[(13,0x19009c201e081e900d4206a0844a022440512098884c422620930483)]),(83587313089043,[(12,0xc2006081f020b5004a08248812408d120b8845c2222105500c8)]),(90850404255764,[(9,0x1840cc082d40068801404792004882e280100c2)]),(30433552831136,[(5,0x1900aa204c840640850887)]),(13409870190884,[(9,0x1a007a8024a01e480f20478a0042212109900c8)]),(9056520536357,[(6,0x30211440892024480a20830c0a)]),(57320198187046,[(5,0x14800a024c501e240d088a)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82674155297796,[(18,0x3200f8400a801d10028411402c94014880e4213208b9025c481e208f08438410c1202048b0121)]),(58059873691654,[(21,0x19005c085d081282094044a0114a022481524059100484024101140a8880c42321811082282454108a048f012b)]),(20383917064340,[(14,0x380199008c20060832a0034084a023c882e4103140089044410a1801082a)]),(50343535008280,[(21,0x1a008c804610270417810aa400d041281092400908548102281312038424420860913048882134093202550128)]),(75024956394779,[(21,0x1a002c804e08330219440ba201d0822808128019102c810e2413110a8881c421e20930c018420c2086024900c7)]),(30433553257120,[(7,0x60802a0054106a0134410e08530422)]),(110040456167587,[(11,0x70027400f5005a4054a016280311018840c2122084b00c2)]),(40348042430756,[(7,0x6040ea00941029203c841e209100c9)]),(88221357736229,[(6,0x3800d240490824812204990125)]),(74808275312678,[(2,0x290012204)]),(36886130923817,[(8,0xc203d201a810b4026940448216211700cc)]),(54571261690794,[(4,0xd005e1022804d1107)]),(72450599227961,[(2,0x2900d1040)]),(110849367968189,[(2,0x3800f0486)]),(93789676908877,[(2,0x281191104)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 2184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 2184] tree2184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(58120353954304,[(18,0x38013a00ac0855401e84134109a015c9016440920889025c48122207108284414211a024700c2)]),(38521893214596,[(22,0x3100d8206c0836022aa0074400a104500b2500522039084c812e240f108a8822c300e1107048a8241c108604910129)]),(58438638741510,[(18,0x340138109a8025011250112405910048402410111018846441161811082582454108a048f012b)]),(8908486282122,[(19,0x7001740078809c104e041b01054405a082d0222808b28029041c441a208508408415c10ae04950122)]),(97455394507025,[(12,0xc104e0216820f4087a021c9022441320488904c3006084900cb)]),(38073846122516,[(5,0x18801a20049002104300c4)]),(66816306118809,[(6,0x3800b280192044412e181500c3)]),(111741369928477,[(3,0x4810a24070820)]),(48024623190560,[(5,0x1c006a021c8406110f00c5)]),(22211737717284,[(3,0x502264215084c)]),(37094847193125,[(3,0x5041610990483)]),(98997531123750,[(13,0x1a005c10252002480b22069082c481a220f108a821440912025700c9)]),(30272011835689,[(6,0x3800d8109a4034821640910485)]),(72034598556467,[(5,0x18080a4065083220930824)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72959466480000,[(16,0xd0056102f02155007a084d020a80532405908448222409111038843c2106048900c2)]),(12407439631745,[(21,0x19004c2056041e90194406a0405010a481922039085c82062815120488404302a108b08258214c090a025900c0)]),(18730951285764,[(20,0xd0036401f08078106a801d10028059220b9101c84264117204b8903c4116110508438411c122a08430129)]),(286182801541,[(19,0x6800b10058082a4035012a805124049102c8216280312018880c220e104d048a81264092a025500c3)]),(56256020155018,[(15,0x6401310138407c04154016880b408594014840e208108408415c109e0481012b)]),(46526069712396,[(10,0x3400d8804a8034a0164811204889014420a20850c00)]),(46869939374100,[(4,0xa2005010a22110484)]),(30433552831136,[(9,0x1900ac40150412804d220088824301e110f0422)]),(74975265752227,[(3,0x50426500b00c2)]),(4648006912292,[(8,0xc041d2032820520478a0044806104b0489)]),(49737871958309,[(2,0x301170c0a)]),(92400192987174,[(5,0x1404994024501e220f048a)]),(45682358163753,[(3,0x60402804d2808)]),(36366388036917,[(2,0x301032808)]),(18855621395009,[(3,0x5202282111041)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 3104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 3104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 3104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 3104] tree3104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN18.H1 := by
  intro m hm
  change m ∈ ([3080, 2184, 2368, 3104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3080
  · exact verified2184
  · exact verified2368
  · exact verified3104

end E19StarGroup63ebc44e0c6dN19

namespace E19StarGroup63ebc44e0c6dN20

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(75708245555712,[(17,0x1a00ac0855401e84134103a015c901644092108904448122240911038845c2106024700c2)]),(94329228591619,[(19,0x6200304174205a082500964813220a90824821a2819120c8885441061107082a82414092e025100c6)]),(82502316382596,[(19,0x6401f10058206c0835401ea0074208a0164880e4213204b8903c4116180708838241c108604910129)]),(76024382334982,[(22,0x340139001c1036042ea0094205a0225008a50112405910048402410114018880c4232104b048a82114091e025700cc)]),(105665509526410,[(21,0x1a003c400e0827020d8082a105504168111404594014820e220d10848821430061081082b8215c092a024d0122)]),(77106244739724,[(18,0x3400d9002c1066042f01095006a402d042a500b204889014442e2105104284234108204990123)]),(10655890775053,[(5,0x19009a0424880a24110c03)]),(68559132796304,[(11,0x6022a90154081a011c90124409210790224502a105300c1)]),(18290555862161,[(6,0x3401540438904c3006110b00cb)]),(46773302577172,[(2,0x301091400)]),(4709600789667,[(3,0x5202a10910482)]),(79406742675749,[(2,0x22815084c)]),(92710728540198,[(3,0x52002410b1407)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5339501312512,[(19,0x700274015820ac0855401e84134109a015c901644092108904448122240911038845c2106024700c2)]),(59013425889923,[(20,0xe0006402b04178104a802d100a481322099084c821a2819120c8885441061107082882414092e025500c6)]),(47489784797572,[(19,0x6401f04118109a801d203288014208a0164a00a440721099025c481e208b08838410c120e048b0121)]),(14320732055558,[(21,0x1a009c802e081b0213808ca1025041280894022940449002421720808880c42321119082582454108a048f012b)]),(2000528026887,[(8,0xd005d1026841140499105c501221151040)]),(52888951393162,[(16,0xe002e800f04138088c04151016820b408894014441a208508408415c10ae04950122)]),(110095217558415,[(8,0xa805d0106500f12068422c1222084500cc)]),(42170853664144,[(11,0x64017020d808aa805d202a810322049083c8112281500c1)]),(79725811349777,[(6,0x32017808590244482610870426)]),(72611792078996,[(6,0x3010940849205c882e28010420)]),(67250867197338,[(10,0x340038084a40450422804f280b9040c500e22050423)]),(39228572111520,[(2,0x2810b120b)]),(110040455938211,[(5,0x1480a92004500621030848)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73807017037057,[(19,0x6401304078107a4065101a8101240a9101c842e28151080860542116104b048a8214c090a025700c0)]),(66855966713862,[(21,0x1c004c802e081b02174204a08250112804528089202c88024201140a8880c42321811082582454108a048f012b)]),(19414279850633,[(17,0x1c007c8006100690054088a0215008a480b210c9025c4802181508868210c092a025500c8)]),(44162113670026,[(22,0x380058809c1056041aa00b4405a0445020a808b402594014880e4207110688424410a1081082b8215c092a024d0122)]),(44832501307918,[(13,0x18803c205e101e840f4101910044412208f0886842142096090d00c2)]),(82053338153492,[(10,0x310038400a800ca006280112088842420aa090900c2)]),(56920298913945,[(12,0xe002e080b020f41059400c9022280912048825c302a1119084b)]),(101413638113691,[(8,0xa4045102e880742088904c440e20930883)]),(2394932581024,[(11,0x6201f1005820aa8015041a481320428845c301e110f0827)]),(92979771769123,[(3,0x60416a00b2048)]),(57940228475172,[(4,0xa2005080a408f1400)]),(101300663298086,[(2,0x240891107)]),(89662689057065,[(2,0x240970485)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3337518504964,[(23,0x6401f100d8406c201e081b020d4208a041d01168087402ca011ca00a440721099025c481e208b048a8210c04a6024700c3)]),(80549994762373,[(20,0xd002e200b04194806a105500a2480922059042c81022803120188204220e104d0484821240932025500c3)]),(6211819644934,[(19,0x68027200b8206c084d081681194044a0114a022480b220090404502a2119104786044209608450247)]),(70687294819210,[(20,0xe002e800f020d8082a402d1016808b28029101c840e4107140788424410a1081082b8215c092a024d0122)]),(55116079272588,[(12,0xc80160833010948059402c902240911202882143002108d0123)]),(96843385909517,[(11,0x7002310038403c0445201a840d402692014481e21130247)]),(39606898309651,[(4,0xc802e04161111082a)]),(107796164167828,[(9,0x1880ac20060832880340479082c82061109082a)]),(21636386077344,[(4,0x9080c810a21170c07)]),(75566502680868,[(10,0x380099004a2005080a810540249023c2226109900c9)]),(17852596781349,[(5,0x1840a860542102091500c3)]),(70960076890150,[(2,0x288011206)]),(26531364612525,[(3,0x7001a18110483)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82600946099457,[(18,0x3800d9004c101d2032880d4106a02149006440720418a0544202181508458412c122a0485012b)]),(49230343093634,[(18,0x38013900cc101e023301115006a404d0426811340489041481122811120688234208609050120)]),(55140103858182,[(19,0x70013200b4205a0225008a5011240a9202c88024101140a8880c42321811082582454108a048f0122)]),(57794483833224,[(19,0x7002320058808c103d400a8815402694004820e4097204a8903c442a210708808241c1086048f0124)]),(44092858370954,[(14,0x310138082a202d0222808b28029203c882a410711068821421020857024a)]),(26457436696845,[(21,0x1c00bc400e102301114806a10350422804d280892014881e408b12098904444262113104982144091e025900c8)]),(28631326967956,[(10,0x310158400a800d0212808f22099040c50021109082a)]),(71558481955733,[(7,0x6100b010741009403c4806110f0848)]),(47574419124377,[(14,0x304058082a80251016840b40259400c902228110c0a844642132105900c3)]),(49727400629658,[(2,0x282110423)]),(1184681220511,[(7,0x64032821540808905c300e085100c0)]),(46493227680162,[(2,0x320114200)]),(61918978277669,[(2,0x3081500c3)]),(77012011211687,[(2,0x2208d0c0a)]),(5678319307179,[(2,0x22093088c)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN18.H2 := by
  intro m hm
  change m ∈ ([3136, 2240, 2568, 1296, 2576] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified3136
  · exact verified2240
  · exact verified2568
  · exact verified1296
  · exact verified2576

end E19StarGroup63ebc44e0c6dN20

namespace E19StarGroup63ebc44e0c6dN21

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65081927310340,[(19,0x6101b08078109a801d10028411402c9405c880e4213208b9025c481e208f08438410c122a048b0121)]),(67234698209286,[(23,0x68027200b8206c084e0232a0094205a0465011280452405910048402410111018846430221119082582454108a048f012b)]),(73779652922250,[(14,0x340078209c04151016820b404594014820e408110848821420ae0857024a)]),(37044169841677,[(14,0x340059009c201d0422810d2808910144826241111098844c41261807082c)]),(39971115873171,[(16,0xc805e1003040b4207a04648812408d140b888244112180108888411c091a024500c8)]),(46320174942228,[(13,0x19008c20660212a0034400a023c9002420b20818a0044416104300c4)]),(100801223266976,[(5,0x14106a021c482e110f0422)]),(101466598868131,[(10,0x3400f9001c082d401681132805910242122084b00c2)]),(13444099934500,[(14,0x3400f8103c041d1002840541029203c500224031106844242132091300c9)]),(92538930012198,[(7,0x60806805728048a03c422a108900c9)]),(9978108970293,[(2,0x24815104c)]),(82478599326019,[(3,0x6021e50111040)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(79466912857474,[(16,0xd0046102b04075006a404d0126809140299041481122815140889034411a10430482)]),(94181070539401,[(18,0x3800f8401a4015020a808540229202c8432410b120086054221a0843024b8125404b2025500c8)]),(26500672326538,[(20,0xe002f000b10138209c08351016820b4088a041501165005120a88834410a1081082b8215c092a024d0122)]),(11135415989772,[(17,0x1a006c402e1002a00d480aa1065042a4811220c90244442e20850c058422c1082024700c7)]),(44832367090190,[(18,0x310078407a103d0406810f280591004841e410d140b88824411e110d08428412c121a049500c2)]),(41621097957520,[(13,0x1a00ac1066041a9015420ca040d012e4419210490454811228150127)]),(55020008685716,[(7,0x70033041950019082c5002110900c2)]),(75612399239321,[(11,0x7001704058107a0104a0064811220a88824302a109700c3)]),(3007613766043,[(11,0x700234005810ca205d100e440720838441c122e024900c7)]),(30433553255072,[(8,0xe0036200aa0054406a0134810a110f0240)]),(45393682531490,[(5,0x1a00cc08254022500b0243)]),(75566502680868,[(4,0xa2004901e42150825)]),(88221357736229,[(2,0x242091041)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 2312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 2312] tree2312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(13233124721028,[(20,0xc803e081b020d5003a20050822805928029101c84264117204b8903c41161807088382454120e04910129)]),(47391407410058,[(21,0x18801c104e041b01055005a402d0416808b280291054820e40811084882143006105704888215c092a02570122)]),(6986481837456,[(18,0x3100d820cc0836022aa017480aa205d08328103280491024841e4089140a8414c092a024f00c1)]),(27086650456337,[(21,0x1c007c8066402f0413810ac042d081e821740439405c8826410b20488904c440a21190c018421c1092049300cb)]),(90203978123412,[(14,0x380198084a800d0212808f22099082c8206280111058442420aa08410125)]),(3593987588249,[(12,0xc04150416804114048902444122107088c8426420b2024f00c3)]),(46320428075805,[(10,0x380059003c0465101e8119120388814420a20870820)]),(36300259103135,[(8,0xc403d40164203120b8882c42021085048b)]),(12176404545827,[(7,0x6202a90134089a014c44061815084a)]),(57389668436900,[(6,0x3800544008a004213209130241)]),(30495384213801,[(3,0x5201a28091203)]),(102428900098475,[(2,0x32013480b)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2624] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2624]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 2624]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 2624] tree2624 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73978891216129,[(20,0xc8026080f020f480ca203502028085240a9101c502a22171080860542116104b048a8214c090a025700c0)]),(5662080313350,[(17,0x1a009c802e081b02134044a0114a022480b210090404440621190c088412c122a048b012b)]),(65053186919050,[(21,0x1a003c404e101f04138106c04151016820d408594014880e420720838842441021081082b8213c090202570122)]),(1757506882573,[(16,0xe005e800b10038403a4035041a808b2808910145022221510888824c120e048f012c)]),(35829710887438,[(12,0xc8066200f080f41019402c8802420f10428442c10ae049500c6)]),(37977175804052,[(11,0x7003304198084a200d010a4103140088844221210550420)]),(6363736253592,[(18,0x320118801c205e08230217808ba400d102680492400908548102281308488410c1222084d0128)]),(67353946412442,[(13,0x1a001c0425202e810940289405c8806410320418a01c440a21090884)]),(6132442388895,[(11,0x7002f02138080a084c9006420310428601c2202025300c0)]),(21636386067104,[(3,0x5041240850c07)]),(4693494661283,[(4,0xe004e801e109500c2)]),(83812839921956,[(4,0xe00250092408f00c9)]),(5641888389175,[(2,0x280571044)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(81755559436672,[(16,0xe0056401f0815810aa803d042680532405908448222408311038843c2106048300c2)]),(50879610535298,[(20,0xe004e023301115006a404d022680934048a014c8402410520448a044481a210510468410c120a048f0120)]),(80312058156036,[(17,0x19007c201d400e88014208a0164a00e4207208b9021c481e208b0c0284214122a08430129)]),(61858833956997,[(18,0x310058404c0415201a84154028920248216409514018900c440611070826824540902025500c3)]),(40743370860550,[(18,0x320139005c404e102b02134205a082501125011240590804442e21190c088412c122a08450247)]),(44367601011594,[(15,0x6401310138106c04154016900b4405a082d0216500511068821421020857024a)]),(55321567142540,[(6,0x38015280592044410a18010420)]),(53456258771470,[(12,0xc8066102f01074101a043ca016420f120c8823c221a085700c6)]),(57335701221651,[(8,0xc082e0222811924008905c3002111100c8)]),(37976907366548,[(4,0xe003d4006808f0884)]),(47574419124377,[(10,0x3020f4405a082ca00628111083844642132105900c3)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2592] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2592]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 2592]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 2592] tree2592 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN18.H3 := by
  intro m hm
  change m ∈ ([3200, 2312, 2624, 1312, 2592] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified3200
  · exact verified2312
  · exact verified2624
  · exact verified1312
  · exact verified2592

end E19StarGroup63ebc44e0c6dN21

namespace E19StarGroup63ebc44e0c6dN22

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(71516357825540,[(22,0x3200d8806c201e042688014103a021d00b2804722039084c822e409712078822c300a1085048a8210c04a6024700c3)]),(44257655293445,[(21,0x1a002c800e200b01054806a1065082a805124049082c81162419110b86034220e104d0484821240902025500c3)]),(5662080608262,[(20,0xd004e4017040d8109a102d042e80894022940449016440121008880c30221111082582454108a048f012b)]),(11135421232652,[(15,0x6801b100b8084a20050832840d410a920448832409114068885c410a108b0123)]),(1756970200077,[(12,0xe005e100e900d4206a0834a022240f11098822c120e048f012c)]),(851899881998,[(14,0x3080f4207a080ca0164401210790434502e220910478442c2096049500c6)]),(30797919795731,[(5,0x18205a4024502e208d00c8)]),(90204380774548,[(12,0xe0066100304198084a200d011e420b20818a004221210550420)]),(21636386065056,[(4,0xc1055102640850240)]),(57263898034339,[(8,0xe004e801f020b480a8a00c302e109100c2)]),(66220653844772,[(6,0x3800940249203c8806408f1400)]),(30966228525094,[(7,0x6080690014400940248812410b0844)]),(36718434125882,[(2,0x301052805)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21030534401281,[(17,0x19004c101e041e9019408092054880e22171080860542116104b048a8214c090a025700c0)]),(111208727685126,[(21,0x19009c802e2027040d810ba102d0112804528089202c8802420120808880c3022104b048a82114091e025700cc)]),(59514058695308,[(21,0x1a006c8016101304198084a402d0832821528059204481222405110b88414410a180108468244c108204990123)]),(1756701766669,[(17,0x1c00bd0016200708074108a0425009a501122028903c4426210910498600c120e048f012c)]),(18294852405521,[(12,0xd0056102b0215410ba043d010e410b20488904c4232108700c5)]),(65988734925331,[(15,0x64017040f8105a10650412480122048905c4412208d0888841541082048f0122)]),(11039140923540,[(11,0x7003308018084a0425011e441721059040c221210550420)]),(48024581247648,[(9,0x1c00ad0056201e804d210190214480a21170887)]),(6688124035361,[(8,0xe002e802e901524019080c8212104700c7)]),(21529769607331,[(2,0x38013084a)]),(39793186343460,[(4,0x9083c811e10990825)]),(105813543780645,[(6,0x30117402890824820e20830840)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23254233098246,[(22,0x340139005c4046081aa009440aa102d0232808940249202c8802420120808880c42321811082582454108a048f012b)]),(105871666908042,[(20,0xd001e020aa00b4805a202d0222808b28029101c840e4107110688424410a1081082b8215c092a024d0122)]),(11144145376780,[(16,0xd0036400b100b8084a801508324811204889014442e20850c0084234209608410123)]),(70437943750925,[(19,0x6402710038403a4035081a8109402694044900a440f12098904444262113104982444091e025900c8)]),(92383406111251,[(19,0x6401708018207a80252012840f408c91024811a241711048845c22221055048082104091e024500c8)]),(140703582740,[(11,0x620070403808ca0425011e4417210b9040c502210430123)]),(111093896500634,[(13,0x1a001c2006021290114048a013ca02e410320418a01c48161109024a)]),(41279478225180,[(9,0x1a008c2005100a500f240890844301e110500c3)]),(112234764292129,[(5,0x140249080c48021095048c)]),(13444095710116,[(6,0x2880142028a0042212109900c9)]),(74912384231462,[(5,0x18201a2004a01640891206)]),(10704174913833,[(2,0x250110485)]),(23270471796267,[(5,0x18401c1054412611190840)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2320 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91582160799107,[(19,0x7000310018402a20150816820b4045a012c90264417220a8a014482e2083088384154120a025100ca)]),(45369917608069,[(22,0x340158802c1066020e900d420aa01449012410b20408a00c480620810c068441c209a090904248126404ae025500c3)]),(67234731763718,[(19,0x68027040d5004a102d0112804528089202c8802420120808846441161811082582454108a048f0122)]),(64391556221320,[(13,0x1c006c4005400a881528009085c820e4097204a8841c220208430247)]),(96869416504202,[(18,0x3800ba003c404e082701054405a082d0222808b28029041c4212208508408415c10ae04950122)]),(24028911900816,[(10,0x30115480aa040ca0124419210490224502a24191081)]),(2243047901332,[(6,0x308198084a800d0212420b2081)]),(11724402794520,[(10,0x308134801a01249002440121008a04c480e1091024c)]),(31631934128281,[(6,0x3800b41059400c8406181500c3)]),(56820758155936,[(5,0x1840aa042c810a21170c07)]),(48628467798948,[(6,0x2a0094202a044c901e109900c9)]),(35444799602981,[(2,0x21081048a)]),(39623771695142,[(4,0xc2045043250092044)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2320 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2320] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2320]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 2320]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 2320] tree2320 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2590722236800,[(18,0x38013a00ac4036102b02155007a104d042680532405908448222409111038843c2106048900c2)]),(103393078189060,[(20,0xd0036101b08078106c0455400e8801420894014880e4213208b9025c422a208b08438411c122a08430129)]),(44266647912581,[(18,0x340058802c2026020a900d420aa01449012410b14018880c420e11070826824540902025500c3)]),(102419103557638,[(20,0xd004e102b02135004a102d0112804528089202c8802420120808880c4232208b0c088412c122a048f012b)]),(44095948524042,[(14,0x340078809c203e041a900b40859401450122209104284204109e04950122)]),(39422074790032,[(11,0x6201b0115480aa040d012e4809220c90854811228150829)]),(38772249693202,[(11,0x6041682014049a022c9022440b104184424211e09090425)]),(2243047901332,[(9,0x1c007a800c882e420b14088442420aa08410125)]),(73679731466647,[(9,0x18082a083d021e4083140286024208a084900c2)]),(31631934128281,[(7,0x70016820b280191054412e181500c3)]),(14577391423898,[(2,0x240830884)]),(4648006912292,[(5,0x14400888342212048300c9)]),(72746512752678,[(2,0x310094400)]),(54532194196148,[(2,0x380050485)]),(29471473278520,[(2,0x290152107)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 770, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 770, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 770, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN18.H4 := by
  intro m hm
  change m ∈ ([1288, 1344, 3088, 2320, 2336] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified1288
  · exact verified1344
  · exact verified3088
  · exact verified2320
  · exact verified2336

end E19StarGroup63ebc44e0c6dN22

private theorem E19StarGroup63ebc44e0c6dN18.checked : E19StarGroup63ebc44e0c6dN17.H1 := E19StarGroup63ebc44e0c6dN18.main E19StarGroup63ebc44e0c6dN19.checked E19StarGroup63ebc44e0c6dN20.checked E19StarGroup63ebc44e0c6dN21.checked E19StarGroup63ebc44e0c6dN22.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup63ebc44e0c6dN23

private def H1 : Prop := ∀ m ∈ [1288, 2816, 3328, 2688], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 584] ++ [m])

private def H2 : Prop := ∀ m ∈ [770, 784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 584] ++ [m])

private def H3 : Prop := ∀ m ∈ [2312, 2184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 584] ++ [m])

private def H4 : Prop := ∀ m ∈ [2320, 1282, 642], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 584] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([642, 770, 784, 1282, 1288, 2184, 2312, 2320, 2688, 2816, 3328] : List Nat).all (fun m => (([1288, 2816, 3328, 2688] : List Nat).contains m || (([770, 784] : List Nat).contains m || (([2312, 2184] : List Nat).contains m || ([2320, 1282, 642] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup63ebc44e0c6dN17.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([584] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 84, 176, 584] [642, 770, 784, 1282, 1288, 2184, 2312, 2320, 2688, 2816, 3328] [0, 787, 0, 867, 0, 867, 8, 8, 8, 8, 112, 112, 112, 112, 0, 787, 0, 787, 112, 112, 0, 867, 0, 0, 867, 867, 112, 112, 0, 0, 112, 112, 112, 112, 112, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup63ebc44e0c6dN23

namespace E19StarGroup63ebc44e0c6dN24

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74427807734788,[(24,0xc8036101b08078109c0435200e88014043a0165008e601722089101c842e408b12078823c410e204708438411c1086024300c5)]),(50304969246213,[(19,0x6800b20038802c0415201a8419420aa01448832420b204089064442e180d0883841340902025500c3)]),(4716514093062,[(16,0xc802e081b02178089a102d042e80452200908048116281511018412c108a048f00c7)]),(17700864535565,[(17,0x1a002c400e100f0417808ba4035081a820d300994014808a241111098822c108e048f012c)]),(32447053019667,[(17,0x1a005c802e202b040f4404a0824a02a2809110b88234302a1809088884424091a024500c6)]),(10489418664084,[(16,0xe0066202b0801820ca40551002808f300894054882e4057140088844302a11090125)]),(100900831101081,[(15,0x7001704058107a102d04168041280190104441220950c0a84464212e105900c3)]),(5775400920091,[(7,0x70033400590099011c482610870243)]),(108936778787231,[(13,0x1c00bc403e08328213404a9400c8406280b10258601c221e10970428)]),(53409434337443,[(2,0x380132048)]),(31686711445542,[(2,0x340034049)]),(49013380517288,[(5,0x1a004a4065080620530243)]),(61823468704565,[(2,0x280810824)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 584, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 584, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(110665759460609,[(19,0x6080f020f5006a4065101a810140269400c88064083140a884044092181508458412c090a025300c0)]),(46344010835974,[(15,0x70013040d5004a102d011280452808910048402408f1101884642096084500c7)]),(89335794403593,[(19,0x7001f08038207c043d200a8405410aa045500aa500b22099082c8116404b120088444221a025500c8)]),(52958223469194,[(14,0x310138407c04154016880b4106a042c840e210910428812420ae024d0122)]),(26496954938381,[(9,0x18801c205e022e900d4206a0424808a2213102c)]),(4237702606992,[(8,0xc403508328097202a8906420a6024f00c8)]),(56920267960473,[(6,0x3020f5004a202c50222209088c)]),(57259774224799,[(6,0x380178109a802d012a40431025)]),(92670531011747,[(2,0x288132020)]),(45879722322212,[(2,0x220910884)]),(57765710342182,[(2,0x28093088a)]),(11253917616425,[(4,0xc4005008620490882)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(867,[]),(867,[]),(0,[(19,0x0)]),(867,[]),(0,[(19,0x0)]),(867,[]),(0,[(16,0x0)]),(867,[]),(0,[(16,0x0)]),(0,[(15,0x0)]),(867,[]),(867,[]),(0,[(13,0x0)]),(867,[]),(0,[(12,0x0)]),(867,[]),(0,[(12,0x363363000000000363363000000363000)]),(0,[(5,0x0)]),(867,[]),(0,[(4,0x0)]),(0,[(4,0x0)]),(867,[]),(867,[]),(0,[(4,0x363363000000)]),(0,[(5,0x363363000000)]),(0,[]),(0,[]),(867,[]),(867,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 584, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 584, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74064069960448,[(13,0x1840ac1056042a900d4109a044d00ae441114058881c421e024700c2)]),(61754299714186,[(15,0x6800f10138106c04151016810b300494014880e4207110688424410a2049082b)]),(41243146789779,[(15,0x6801710158400a2005081e501522048905c442e208d0c04844442092084700c6)]),(593814014100,[(9,0x1820cc082e0212820b404798044a02a28110884)]),(109806842032278,[(5,0x140269082480aa111100c0)]),(100205390758295,[(8,0xc102d041e809930009020c5002104500c2)]),(83308645056665,[(2,0x2840b1083)]),(3314943824287,[(6,0x30817820ca084d012a204b00c0)]),(40931886405924,[(3,0x50806204b0884)]),(92950082431014,[(2,0x290013005)]),(75401661156776,[(2,0x290191029)])] [(0,[(23,0x0)]),(787,[]),(112,[]),(112,[]),(0,[(19,0x0)]),(867,[]),(0,[(19,0x70070000000000000000)]),(867,[]),(0,[(16,0x70070070)]),(867,[]),(0,[(16,0x70070000070070070070)]),(0,[(15,0x70000070070000070070070)]),(867,[]),(867,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(10,0x70070313000070070070070070070)]),(0,[(12,0x363363000000000070070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[]),(787,[]),(112,[]),(112,[]),(0,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 584, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 584, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(93176652668929,[(18,0x320098203a4065101a810140269101c84064083140a890244202204908808412c10aa025300c2)]),(48417496800260,[(12,0xc2036100f020d5003a1044c02e404310878823c222a104700c5)]),(102305480474757,[(10,0x304198082a403504226003110b86034220e104d00c3)]),(99086206609414,[(8,0xe0025041280891101884642232104b00c7)]),(22919349085576,[(5,0x1c006c0845102a22051022)]),(10170973980937,[(2,0x3800f3000)]),(70550392736394,[(5,0x18407c04150216220d1024)]),(99530290569491,[(2,0x284191024)]),(70962558191764,[(2,0x301095001)]),(30071897743896,[(2,0x282091023)]),(56782824845465,[(2,0x2a009082c)]),(20907096314271,[(2,0x280951025)])] [(0,[(23,0x0)]),(787,[]),(112,[]),(112,[]),(0,[(21,0x0)]),(867,[]),(0,[(21,0x70070000000000000000)]),(867,[]),(0,[(14,0x70070070)]),(867,[]),(0,[(14,0x70070070070070070)]),(0,[(13,0x70000070070070070070)]),(867,[]),(867,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(12,0x363363000000000070070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(4,0x70070313000)]),(0,[]),(787,[]),(112,[]),(112,[]),(0,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 584, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 584, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN23.H1 := by
  intro m hm
  change m ∈ ([1288, 2816, 3328, 2688] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1288
  · exact verified2816
  · exact verified3328
  · exact verified2688

end E19StarGroup63ebc44e0c6dN24

namespace E19StarGroup63ebc44e0c6dN25

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(58963610062081,[(18,0x320098203c083d2032880d40809101c84324099140a88404302a108b08258214c090a025700c0)]),(22038210223108,[(21,0x1a006c803e100f040d8109a801d10028411402c9101c8426408b14078903c421e208b088284214208e08430129)]),(52889502419594,[(19,0x6800f10138407c0836020aa00b4805a202d0816820b40859401442122085082b8213c092a02570122)]),(36425052658316,[(17,0x1a006c8016083301095006a402d042a500b210b90244480a2217104286004211a08410247)]),(26496954938381,[(13,0x18801c201e022e840d4108a0425009a5011220290854482222130247)]),(35778152548500,[(17,0x1c00cc4056100304198084a800d011e5015220b9082c5002220b0c0a8442420aa08410125)]),(68465171005593,[(12,0xe002d0416804128018a0244812220910838825c302a109700c3)]),(39228572111520,[(6,0x320158807a021c810a2417108b)]),(53409164361891,[(12,0xe004e801f10158105a802d102682134049902444406111500c2)]),(72267972020516,[(4,0xa10142212048300c9)]),(6857497280805,[(4,0xc2055080a181500c3)]),(77105610958886,[(2,0x380030246)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 584, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 584, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(15166102668675,[(21,0x1c000c4006041288054205a082d0216808b40259401c882a4051140c8905c421a2099102c88154220e025100ca)]),(22037807668228,[(20,0xd0036401f08078206c084d400e88014208a0164880e408b14008903c421e208f0c0284214208e084300c5)]),(64639897808902,[(15,0x68027200b8206c085e0226840b40229404488022815108c86044209608450247)]),(70550392736394,[(16,0xd001e2027080f8082a802d1016810b28029101c40921081082b8213c092a024d0122)]),(26599170100237,[(15,0x7002f4005900bc201e022e82114086901144822209310298601c10b2048f012c)]),(49780345575950,[(9,0x1900cc203d0406808508858421420960857024a)]),(18186001860756,[(8,0xe00660212a00340479011c302a11090842)]),(48694876972184,[(9,0x18801c105e022e8089204090104408e110f0128)]),(100900730440089,[(7,0x7001740038202a082c81061119082c)]),(102512548700698,[(12,0xd000e402708014808a024c8806408320278902c412a204b024a)]),(76109833587739,[(8,0xc1066043301074808a0444421e024900c7)]),(4593955836576,[(2,0x2810b2042)]),(36359907856673,[(2,0x29015042c)]),(4644238003372,[(2,0x29005140a)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 584, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 584, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN23.H2 := by
  intro m hm
  change m ∈ ([770, 784] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified770
  · exact verified784

end E19StarGroup63ebc44e0c6dN25

namespace E19StarGroup63ebc44e0c6dN26

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89783561423497,[(18,0x3800f8401c103d200a81054042a0114c0024413204b89004412e181508868210c092a025500c8)]),(26501212342922,[(22,0x38005a009c404e101f020d4805a202d0816820b4085a0414c0125005120a88834410a204908408213c092a024d0122)]),(105661792136205,[(16,0xc400e100f040f4806a1035041a8109280891014842a404512088884c411608470247)]),(39422074695824,[(18,0x3100d8402c1066042a84194081a025ca0124209204490154502a181308898414c092a024f00c8)]),(53370774798484,[(16,0xe0066202b0801820ca800d1002808f280a9011c500220510c0a84424108e024b00c2)]),(58590481622168,[(12,0xc400e082f02154409a01248832408120208a04c408e1091024c)]),(83308949680281,[(10,0x3020f5004a082d00965003220a88824302a109900c3)]),(12179797485983,[(5,0x1c00ba802c8406204b084b)]),(46596389702945,[(9,0x1a001a08350092420d120088824222a104700c7)]),(27021155270819,[(5,0x15005a084d012640911101)]),(49727979428132,[(9,0x1a003a80251002820522018a0044122104b0241)]),(5088070875686,[(4,0xa40051012420b1407)]),(40217289066920,[(3,0x7002a60030825)]),(101401261247660,[(2,0x3400b0c0b)]),(30835768136776,[(2,0x340194045)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 2312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 2312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 584, 2312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 584, 2312] tree2312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55724031655298,[(20,0xe004e802304075009a404d102a81134049a024500a66009280b9080481124043140689034411a10430120)]),(48417496800260,[(20,0xd0036401f08018206c0835400e88014208a0164c02e4407210b9022c501e240f10878823c210e10470421)]),(55946749790214,[(18,0x3200b8209c085d081281094022940448802420120478a054440621190c0884114108a048f00c7)]),(56693722228104,[(17,0x1c008c80161007040f8108a2055081e5001220b9085c812a4049120788854408a048f00c3)]),(36937076017801,[(15,0x7001f20018401a40150222808530009102c4802181504218125c092a025500c8)]),(61754299714186,[(11,0x7000b40074405a0414880e220d108488124210204950122)]),(61681327027213,[(14,0x340058403c105d201a840d41089804c880a404511098824c108e048f012c)]),(20093531625998,[(6,0x320194101a02144412104b00c6)]),(27082626368911,[(10,0x34001500ba085d0106500b20478a044421a108b00cc)]),(18185999009940,[(7,0x540064417202388424410a18150125)]),(91812938428438,[(5,0x18104a4045011e40550848)]),(49863643914776,[(5,0x14804a0824480e20470c01)]),(74375012690073,[(2,0x2900b1083)]),(12179663268255,[(2,0x280951025)]),(20071204359457,[(2,0x340030c0c)]),(40931886405924,[(2,0x2a0090241)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 2184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 2184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 584, 2184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 584, 2184] tree2184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN23.H3 := by
  intro m hm
  change m ∈ ([2312, 2184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2312
  · exact verified2184

end E19StarGroup63ebc44e0c6dN26

namespace E19StarGroup63ebc44e0c6dN27

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2320 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92397961911300,[(22,0x38019a006c2036100f040d5003a200508228219402c9805c880e421720458a004481e210f10478421c208e084300c5)]),(47047711766534,[(17,0x18206c044d081680452808910048402408f140a88464411e1811082582114091e024500cc)]),(85113741704,[(17,0x1c006c4046081e88154207a0134881e4217204a90124500a240f10228441c2102084300c9)]),(96938671803018,[(18,0x340078809c203e020a880b408598024a00a4407210388424410a204908408415c109e04950122)]),(105558712917005,[(18,0x340058801c201e082f01174806a083502126013280891014842a404512088824c300e08470247)]),(21829888645264,[(19,0x68013100d8406c1066021a90154081a025cc012500921049022480aa281510818604c20a6024f00c8)]),(591666530452,[(13,0x1c00cc4056103301095001a023cc0225015220b9011c302a11090125)]),(30531988893849,[(8,0xa802504165003120684464213210590120)]),(3383629752735,[(6,0x28213404a8905c409618070428)]),(5364703667489,[(6,0x3800ba00ba4054501211150240)]),(45948945019172,[(4,0xa8024412211090241)]),(28846103660841,[(2,0x2900d1024)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2320 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 2320] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 2320]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 584, 2320]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 584, 2320] tree2320 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(6908606424321,[(17,0x19004c101e041e90194406a101d042e4407140a89024442e181508458412c10a6025900c0)]),(30834303245316,[(19,0x6801b200f8403c1036042688014208a0454c02e4407210b9022c501e240f10878822c220a10850822)]),(111890371092613,[(16,0xd0016200b010548069802c8416408114018900c440620810c068441c209a025500c3)]),(61753224403594,[(12,0xc404e101f020d8089a400d02165007280288834421220850122)]),(210916199437,[(10,0x380174108a0424c026501112078885441261807012a)]),(56773742735888,[(8,0xc2015012e5013202a8a05420a6024f00c1)]),(55550530105875,[(4,0xc802d041250150888)]),(109696826093721,[(8,0xe002e020a820b1083860542232109900c3)]),(14552219520155,[(4,0xe0045010218030824)]),(31377566015526,[(2,0x28093088a)]),(22625146015144,[(2,0x380151406)])] [(0,[(23,0x0)]),(0,[(24,0x70)]),(112,[]),(112,[]),(0,[(21,0x0)]),(0,[(19,0x70000000000000)]),(0,[(19,0x70070000000000000)]),(0,[(19,0x70000070070000000000000)]),(0,[(16,0x70070070)]),(0,[(16,0x70000070070070070)]),(0,[(15,0x70000070000070070070)]),(0,[(15,0x70000000070000070070070)]),(0,[(16,0x70000070070000070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(11,0x70000070070000000070070070070070)]),(0,[(12,0x70070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 584, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 584, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree642 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(103597048603905,[(17,0x1a007c8026080e90194406a0405009a4403140a89024420220490c0a8421410a6025300c0)]),(12977934270979,[(19,0x700031001820bc0855102a820940459804c882a4209140c8906441062059102a86014220e025100c6)]),(23685296226437,[(18,0x3400b820cc0415201a84114108a0144c006408114018885c422a20950c0a8441c212a025500c3)]),(11614953448328,[(7,0x7001b20058808a103c442a20450880)]),(15404391532553,[(5,0x1840198004221a025500c8)]),(97997032691980,[(6,0x3100b8084a8034480a18010845)]),(52885234005005,[(7,0x6100e8109210a89044442620930845)]),(85223620293139,[(8,0xc405540128809110b884242222024500c8)]),(35778689417364,[(5,0x1c00cc2006021221091028)]),(109168016499864,[(2,0x302170848)]),(83135839764633,[(4,0xe002e041e2107084b)]),(38568076552607,[(2,0x302135005)])] [(0,[(23,0x0)]),(0,[(24,0x70)]),(112,[]),(112,[]),(0,[(21,0x0)]),(0,[(21,0x70000000000000000)]),(0,[(21,0x70000070000000000000000)]),(0,[(16,0x70070070)]),(0,[(15,0x70070070)]),(0,[(15,0x70070070070070)]),(0,[(14,0x70000070070070070)]),(0,[(14,0x70000000070070070070)]),(0,[(15,0x70000070070070070070070)]),(112,[]),(112,[]),(112,[]),(0,[(13,0x70070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(6,0x70000070070000000)]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified642 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 642] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 584, 642]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 584, 642]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 584, 642] tree642 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN23.H4 := by
  intro m hm
  change m ∈ ([2320, 1282, 642] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified2320
  · exact verified1282
  · exact verified642

end E19StarGroup63ebc44e0c6dN27

private theorem E19StarGroup63ebc44e0c6dN23.checked : E19StarGroup63ebc44e0c6dN17.H2 := E19StarGroup63ebc44e0c6dN23.main E19StarGroup63ebc44e0c6dN24.checked E19StarGroup63ebc44e0c6dN25.checked E19StarGroup63ebc44e0c6dN26.checked E19StarGroup63ebc44e0c6dN27.checked

namespace E19StarGroup63ebc44e0c6dN28

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 15,
skip 15,
skip 15,
skip 99,
finish [(64072407891330,[(18,0x38013a008c101e0232a00d4809a044d012680914029908048112240d11008823440a208550428)]),(21486272970885,[(22,0x3400b820cc04154022900d4408a10450422805130019202481022217104a86054220e109504248120404ae025500c3)]),(30005281531910,[(18,0x3200b8206c085e0226840b402292054901644012100904044406181108888422c108a048f00cc)]),(102502634138126,[(18,0x320198805c205e101e82034087a013cc00244012086890644412208f102c84434210a049500c6)]),(96909934833937,[(12,0xc805e102b02154207a043d010e4811208590244483218030885)]),(81375463070227,[(12,0xc802e202a9009420ca04649002440920468903c408e08410122)]),(39077090082964,[(9,0x1c00cc40561002a0034807a023cc02241030125)]),(76981141357333,[(9,0x1c004c2015201e4413210988244301a110f0241)]),(15809197388694,[(9,0x1a00ac405e0412900f300990854410a20530c06)]),(82759223148697,[(12,0xe002e400b10058107a202c900644152081890244092109700c3)]),(58553578153249,[(4,0xc085d401644012084)]),(18914272905764,[(4,0xa2005010a4403210a)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 866,
finish [(89304739620097,[(17,0x1a007c8026080e900d4406a0405009a48192201890244092108b08258214c090a025300c0)]),(23140642226309,[(17,0x1a005c1065201a88114208a084500a26003210590204442e180d084a841340902025500c3)]),(5129182448266,[(22,0x340078809c203e0827020d8082a40151016810b30049101c840e24151106882144092180f082b8215c092a024d0122)]),(2857454941197,[(17,0x18801c201e082f01174806a103504228109240891014808a241111098824c302208470247)]),(102537572690446,[(13,0x1900cc402e101f01074101a0214c00244011104842142096085700c6)]),(96909797995665,[(18,0x34015900bc2056040aa00f4207a085d021e8087240890814812224190c018421c1092048700c3)]),(12654484832404,[(13,0x1c00cc4056083301095001a2005011e601120238904440a208470125)]),(82759189604505,[(13,0x1c005c083e020aa00940259200c882a420f110488254302a109700c3)]),(1343043415067,[(4,0xc804e0432404700c7)]),(31970872568223,[(6,0x3100f420aa01548086204b084b)]),(39250005134752,[(6,0x380158807c042c810a20510240)]),(58553574483233,[(3,0x70016a00b0823)]),(26429763690534,[(2,0x28219102b)]),(63520578868135,[(2,0x308054024)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 866,
skip 99,
skip 99,
skip 99,
skip 99,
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
finish [(40466681266947,[(16,0xe000680270417810aa20150816820b404591054821a405111048820c40a2024900ca)]),(63982455659524,[(19,0x6801b200d8400c084d400e880142089805c880e4217208b9025c481e208f08458421c208e08430121)]),(57492938008582,[(13,0x19005c085ca022480b2200908048202240d110184114108a048f00cc)]),(91343412544904,[(18,0x3800d9002c200e081ea005480694004902e4417210b9045c812a22151022842040926024900c3)]),(23372601272846,[(4,0xe000cc002049500c6)]),(28731356939663,[(7,0x5042e811728079200c811e22031046)]),(35199842104465,[(9,0x1a00ac805e040a410b2048890643006024500c5)]),(21484936544404,[(8,0xc804610030419500198044808e24110423)]),(91263183130646,[(4,0xa4045020240550842)]),(45237954330777,[(5,0x1820291054412a1811082c)]),(14378686523807,[(5,0x130019080c8086204b0c03)]),(23369739242785,[(5,0x1a00188824303218090240)]),(70410228801574,[(2,0x240490246)])] [(0,[(25,0x8000000000000000008008008008008008000000000000000000000000000000000000000)]),(0,[(22,0x8000000000000008008008008008008000000000000000000000000000000000)]),(0,[(22,0x8000000000000008008008008008008000000000000000000000000000000000)]),(0,[(21,0x8000000000000008008008008008008000000000000000000000000000000)]),(0,[(21,0x8000000000000000008008008008008008000000000000000000000000000)]),(0,[(21,0x8000000000000000008008008008008008000000000000000000000000000)]),(0,[(21,0x8000000000000008008008008008008000000000000000000000000000000)]),(0,[(17,0x8000000000000008008008008008008000000000000000000)]),(0,[(17,0x8000000000000008008008008008008000000000000000000)]),(0,[(16,0x8000000000008008008008008008000000000000000000)]),(0,[(16,0x8000000000008008008008008008000000000000000000)]),(0,[(12,0x0)]),(0,[(12,0x8)]),(0,[(12,0x8008)]),(0,[(11,0x8008008)]),(0,[(11,0x8008008008)]),(0,[(11,0x8008008008008)]),(0,[(12,0x8008008008008008)]),(0,[(11,0x8008008008008008008)]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(8,[])],
skip 866,
skip 99,
skip 99,
finish [(11205897526276,[(18,0x3200d8400c084d400e88014208a0164c02e4407210b9022c481e208f08438411c1086024300c5)]),(92650393993349,[(17,0x1c008c40160832900d420aa0144c016420b20408900c4406180d0883841340902025500c3)]),(39917932652550,[(19,0x64017040d810ba80252012840b4104a0225008a50112405910048402408f11018412c108a048f00c7)]),(19414817245833,[(19,0x7001f20018401c103d200a81114042980049016409712008825c4092181508868210c092a025500c8)]),(64430106096653,[(17,0x18801c201e082e900d4206a084502126013280891014808a241111098824c108e048f012c)]),(84945252422158,[(9,0x18805a080d010a4401120c8882440b2110b0842)]),(61725425906833,[(10,0x302055007a103d042e50172408890643006110b0843)]),(83057588748436,[(11,0x700331015820ca800d1002808f24019011c40a2110900c2)]),(62967581913241,[(10,0x3800b8202a202ca0064803220688824302a1099082c)]),(23104911616415,[(8,0xc80660426841521019015c409618070842)]),(23507215944993,[(3,0x6042e810b0823)]),(14382945304867,[(2,0x2500b1021)]),(89310398028068,[(4,0xa2005022610990241)]),(1734380521896,[(2,0x281192104)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 774,
skip 99,
skip 99,
finish [(39712579528710,[(17,0x19005c1036042701195004a102d041281094044a011490164401210090404440611190825)]),(14595839793678,[(16,0xc801e100e8203404298004902e440120869014c483222091047881642216104b00c6)]),(97872433029395,[(20,0xe0026401708098207c082d401290094404a106502328049210290234442e20490c04844442092084700c8)]),(74261495726228,[(16,0xe0066100304138084a800d201e880140479805c8826410320238904440a211090125)]),(32989068447766,[(12,0xc805e102f02094207a0405009a4815204290154410a10910124)]),(54171484696729,[(6,0x3800b44058605420b2024100c3)]),(83093031161248,[(2,0x2804d3001)]),(23369239618849,[(2,0x204810126)]),(107444000983337,[(3,0x6042e810b3008)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(867,[]),(867,[]),(0,[(21,0x0)]),(867,[]),(0,[(21,0x0)]),(867,[]),(0,[(16,0x0)]),(867,[]),(0,[(15,0x0)]),(867,[]),(0,[(13,0x0)]),(867,[]),(0,[(12,0x0)]),(0,[(12,0x0)]),(867,[]),(867,[]),(0,[(12,0x363363000000000363363000000363000)]),(0,[(5,0x0)]),(867,[]),(0,[(4,0x0)]),(0,[(4,0x0)]),(867,[]),(867,[]),(0,[(5,0x363363000000)]),(0,[(4,0x363363000000)]),(0,[]),(0,[]),(867,[]),(867,[]),(0,[]),(0,[])],
skip 99,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 84, 176, 328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 84, 176, 328] tree328 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN17.H3 := by
  intro m hm
  change m ∈ ([328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified328

end E19StarGroup63ebc44e0c6dN28

namespace E19StarGroup63ebc44e0c6dN29

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 1199,
finish [(74608733921664,[(15,0x6102f02155007a084d020a805730089202c8422409111038845c2106048900c1)]),(13541516518657,[(21,0x19004c083d2032880d4080a0134a006481522039014c502a24091080881242116104b048a8214c090a025300c0)]),(48680637551746,[(21,0x19006c405e0402a00d4809a204d0226809130049405c8812408920218a044481a210d10468410c120a024100c7)]),(88252347490437,[(19,0x6200b08094806a04450102805130059082c8116280312018880c301a11070826824540902025500c3)]),(10067894667913,[(12,0xc8006201b0219410ca0214c002480b204b89004302a110d0421)]),(55157179615882,[(10,0x310138407a202ca00a4407210388834410a20490427)]),(83224077454349,[(10,0x308074108a022c880a408b202288854412620530c03)]),(40434496738702,[(6,0x2820322008823c2216104b0486)]),(12933625777298,[(7,0x6102e8059240890144420e20830884)]),(5247126372883,[(4,0xa8024422e18010423)]),(12939802849689,[(5,0x15004a202d04165003088c)]),(1184681220511,[(2,0x3200b2101)]),(26585211802272,[(2,0x220510887)]),(765889059108,[(2,0x282051400)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(77357512997376,[(16,0xc803e042aa00f4209a081d00ae600f2405910448422409111038845c2106024700c1)]),(39723637166721,[(18,0x320198203c083d2032810140269400c902a440320298a054420220490c058214c090a025300c0)]),(48680729884674,[(18,0x3200d880bc101d401a90134100a044d0122600921009022480862811120688434411a10430482)]),(91030257501571,[(17,0x1900cc40060412840b40259804c9026441520288a06448322083102a8441c120a025100c6)]),(44271874023557,[(15,0x6200b04194806a1055020e808122059082c81162203088384134122a025500c3)]),(30572049442822,[(2,0x302170825)]),(13852839459853,[(8,0xa804d041a5011204590114442620530483)]),(22842310693390,[(2,0x282030885)]),(30531988893849,[(2,0x2a009088c)]),(19381317909277,[(2,0x248170820)]),(97941704464799,[(3,0x5010a42031025)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(875,[]),(875,[]),(0,[(22,0x36b00036b36b36b36b36b36b00000000000000000036b00036b00036b000)]),(0,[(18,0x0)]),(875,[]),(0,[(19,0x0)]),(875,[]),(0,[(13,0x0)]),(875,[]),(0,[(14,0x0)]),(0,[(12,0x0)]),(875,[]),(875,[]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x36b36b)]),(0,[(9,0x36b36b)]),(0,[(11,0x36b36b00036b36b)]),(0,[(9,0x36b36b36b36b36b)]),(0,[(9,0x36b36b36b36b36b36b)]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(0,[]),(875,[]),(0,[]),(0,[])],
finish [(109736886642694,[(19,0x64017040d810ba10250412808940229202c88024201140a8880c4232181108478412c122a08450247)]),(22918141355400,[(19,0x61007040f8108a20550126804928009205c812a4049120288814408a1101084984154120e048f00c3)]),(72132587948297,[(22,0x320018401c103e043288054202a0865020a809730009402c812e2201104086054221a109704218125c092a025500c8)]),(39244401056781,[(15,0x6402708074108a043500b24405204590114482220930c038416412220847012c)]),(22842310693390,[(12,0xc203e082b0207500c980048802110b08258243410ae049500c6)]),(3687944651027,[(14,0x2840f4104a046500926017220490814502e2117104b8811c2222024900c8)]),(49068014486036,[(10,0x308015001a2004a0064417202b8a004421210470125)]),(64707126387224,[(8,0xc801d0822820940849204c808224070128)]),(96952890627232,[(9,0x1840aa80149026420320428905c422e20510c07)]),(82503273709986,[(3,0x54022500b2049)]),(99267575612579,[(2,0x2a00b0848)]),(88760642214180,[(6,0x28801240790854811e28011048)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(74613825807104,[(18,0x30817810aa403508268213402b940348822409714058881c422e180d08868420c0912024700c1)]),(44271882379397,[(20,0xc40160832900d420ca10550222808140289082c8116280312018880c301a11070826824540902025500c3)]),(75618866729486,[(21,0x18803c205e101f04158103a10550406810d4042980048802241511048823c2216108508258243410ae049500c6)]),(40156654123283,[(19,0x6202b08018207c082d10026017220490814482e21171046844442112104904808211c091e024900c8)]),(5087532597780,[(15,0x620070819820cc082d0416810940479105c808e281112088842440a2090900c2)]),(108157574590614,[(17,0x18403c10352022840f4080a023d009a4807204290154480620850c03844442122024900c0)]),(99105879150999,[(4,0x9020c808622010424)]),(83308547027097,[(9,0x18202a202d012a804b280189034441221070488)]),(19382393191837,[(6,0x3020b44079205c810a10410246)]),(1114712627615,[(12,0xc403d102e841541099200c8406405711058812c300e10850242)]),(35984084080932,[(6,0x28105280c9023c4122204b0884)]),(94049594058790,[(8,0xa40051002600b2802902248096210f0428)]),(70453858830760,[(4,0xa406500a660031029)]),(79412227935146,[(4,0x9803c902e210f0c0c)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 84, 176, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 84, 176, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 1407]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 84, 176, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 84, 176, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 84, 176, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 84, 176, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN17.H4 := by
  intro m hm
  change m ∈ ([2568, 2688, 2816] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified2568
  · exact verified2688
  · exact verified2816

end E19StarGroup63ebc44e0c6dN29

private theorem E19StarGroup63ebc44e0c6dN17.checked : E19StarGroup63ebc44e0c6dN0.H3 := E19StarGroup63ebc44e0c6dN17.main E19StarGroup63ebc44e0c6dN18.checked E19StarGroup63ebc44e0c6dN23.checked E19StarGroup63ebc44e0c6dN28.checked E19StarGroup63ebc44e0c6dN29.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup63ebc44e0c6dN30

private def H1 : Prop := ∀ m ∈ [776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H2 : Prop := ∀ m ∈ [784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

private def H3 : Prop := ∀ m ∈ [2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 84, 176] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 784, 2576] : List Nat).all (fun m => (([776] : List Nat).contains m || (([784] : List Nat).contains m || ([2576] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19StarGroup63ebc44e0c6dN0.H4 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([776, 784, 2576] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19StarGroup63ebc44e0c6dN30

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup63ebc44e0c6dN31

private def H1 : Prop := ∀ m ∈ [3136, 2624, 3104, 2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 776] ++ [m])

private def H2 : Prop := ∀ m ∈ [3200, 2688, 1296, 2320, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 776] ++ [m])

private def H3 : Prop := ∀ m ∈ [3328, 3080, 1312, 2336], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 776] ++ [m])

private def H4 : Prop := ∀ m ∈ [2240, 2368, 3088, 2184, 2592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 776] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1296, 1312, 1344, 2184, 2240, 2320, 2336, 2368, 2576, 2592, 2624, 2688, 3080, 3088, 3104, 3136, 3200, 3328] : List Nat).all (fun m => (([3136, 2624, 3104, 2576] : List Nat).contains m || (([3200, 2688, 1296, 2320, 1344] : List Nat).contains m || (([3328, 3080, 1312, 2336] : List Nat).contains m || ([2240, 2368, 3088, 2184, 2592] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup63ebc44e0c6dN30.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([776] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 84, 176, 776] [1296, 1312, 1344, 2184, 2240, 2320, 2336, 2368, 2576, 2592, 2624, 2688, 3080, 3088, 3104, 3136, 3200, 3328] [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup63ebc44e0c6dN31

namespace E19StarGroup63ebc44e0c6dN32

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72959466486272,[(17,0x1900bc0856022ea00f4209a081d00ae480b2208908448122281711038420c122e024700c2)]),(44282683373570,[(21,0x1a008c405e080f01195006a404d040281134049a024500a6408920218a044481a208d0c0b8425c208609050421)]),(92679524943235,[(17,0x18800c08250816810b40259204c882e441520298a064482e2083102a8441c120a025100c6)]),(49219676340357,[(22,0x340158802c1066020a900d420aa041d0102805122059082c8102280312018880c220e104d04848214c0902025500c3)]),(74924870707206,[(13,0x1a009c800e081b02175004a102d0112804524058412c122a08450247)]),(108496428769930,[(18,0x340078106c0415082a811128029081c81022809120a8883441122085102484204109e024d0122)]),(10554019359757,[(10,0x32013820bc045d201a820d408494044808a22130247)]),(47031432288782,[(7,0x64033040f4101a021440b2110d024a)]),(22688468153489,[(9,0x1900bc0855081e8087280b908143006048700c3)]),(4641582580763,[(5,0x1810ca401d009250030487)]),(23229607562013,[(2,0x2a0070881)]),(101171445141919,[(5,0x122018882c409618070129)]),(18776877862312,[(3,0x5203248090825)]),(63362500493738,[(2,0x290071024)]),(13276576744757,[(2,0x2a001280c)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108143838509568,[(17,0x1c009c803e082b0215808ba803d08268213402b908448122281711038420c120a024700c2)]),(84827236207233,[(18,0x320098203c083d401a90194406a0405009a500322019020c4092180b088582154090a025300c0)]),(110271710987651,[(17,0x1c000c4006041288054205a042d0096441520419014c482e2083102a8441c120a025100c6)]),(70957485179268,[(12,0xc10351002841128029085c481e208f0c038441c120e08430248)]),(110788040917125,[(17,0x18802c0415201a841540289102c842e408114018900c4406110708268242410a6048100c3)]),(98579654084873,[(10,0x3800f9000c043d200a880520258825c302a0843024a)]),(49674704167818,[(20,0xc400e082b020d8082a802d100a810b404594014880e4207140488834410a204908818420420ae09110122)]),(45738408225805,[(13,0x1c006c400e082f0117410694044880a404512088884c411608470247)]),(38235473485198,[(8,0xc80650406808520298a05c221a10850825)]),(31484561175697,[(6,0x2820f404389064300610870424)]),(40821793671965,[(2,0x2220b0c02)]),(39598793986463,[(4,0xa802d042640431025)]),(50891774767522,[(2,0x380010827)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2624] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2624]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 2624]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 2624] tree2624 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72959466486144,[(17,0x1900bc205e042b01175007a084d020a80572405908448122281711038420c122e048900c2)]),(14641028146433,[(19,0x64013020f5006a4065101a810140269400c903244071204881242216108b08258214c090a025300c0)]),(18902747356164,[(19,0x6801b200d8406c201e0426a0074400a0164880e421720458903c411e10870822824541086024300c5)]),(5239219585157,[(19,0x6800b10058404c0415201a809540289082c8102280312018880c301a1107082682424092a025500c3)]),(55706264341130,[(12,0xd001e2027080f8089c04151016811128029101c441a20850427)]),(80923048719373,[(20,0xd001620070807810aa403504228109404594044880a404512088884c4116205304888211c091e025900c5)]),(38235473485198,[(8,0xc80650406808522008a05c411e110d0825)]),(14060319417496,[(9,0x19008c043d10264215204090104408e110f0848)]),(4586295300511,[(14,0x3200b8807c084d40168217408ba0254a006480722049010c409618070483)]),(75525021566115,[(3,0x4a0164041140b)]),(28885979372455,[(5,0x141049203c481a208d0c0a)]),(28283738053804,[(2,0x290052405)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 3104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 3104] tree3104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(58413170595073,[(20,0xc8026080ea00d480ca2035010a804d280192064880e4083202988124302a110b08458412c10a604850129)]),(35773113080836,[(20,0xe0066401f080d8403c1035400e88014208a086500b2500522039022c481e208f08438411c122a084300c5)]),(31627523817605,[(17,0x18802c1066020a84154083a01448102280312018880c301a11070826824240902025500c3)]),(57339127113734,[(13,0x1c004a102d0112480b22008a05444061811048a82114091e024500c7)]),(55045704696200,[(15,0x7002310115002a2054a0024817220b9015c481e2215102284404120e084300c9)]),(76588347787529,[(15,0x6400308038087a4015100a840540829202c8096240108868210c092a025500c8)]),(2930427628170,[(13,0x18809c203e020a880b408894014901e4407110688214409210810126)]),(29206215766285,[(13,0x18801c045e0222900d4206a0844a022480511098824c40a609110247)]),(47574419136665,[(5,0x18082a8024a0062811084c)]),(56874267628954,[(7,0x6100301014108a0244481620950884)]),(57452531305499,[(4,0xc4065010240471040)]),(4483216103839,[(3,0x5042a40430c03)]),(50911102173602,[(2,0x220950c06)]),(53576232409380,[(3,0x5040a404b1400)]),(63502471040172,[(2,0x29005140a)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN31.H1 := by
  intro m hm
  change m ∈ ([3136, 2624, 3104, 2576] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3136
  · exact verified2624
  · exact verified3104
  · exact verified2576

end E19StarGroup63ebc44e0c6dN32

namespace E19StarGroup63ebc44e0c6dN33

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(110115643303942,[(20,0xd004e4017040d8109a80250816808940229202c88024201140a8880c3022108f082582454108a048f00c7)]),(20170569205128,[(18,0x320118207a20550126804928009205c812a24051102881142202109304838210c091e024900c3)]),(73299155028618,[(20,0xd001e101f020d8082a202d041a500522039081c8102241511068821440921081082b8213c092a024d0122)]),(36942298590221,[(19,0x6800b20138403c045d081a820d4086a0164a02244052022890444426208b082c82444108e048f012c)]),(108604083444238,[(11,0x6101f0415420aa080d010a4401140b8823c40b2110d00c6)]),(66836894343704,[(10,0x30417810ba204d08228109204090104408e109100c2)]),(102016354682019,[(8,0xc082d4016501528059024480822817088a)]),(9595809241380,[(12,0xd003d401284054102a0414901e42151400882442212104b0125)]),(94805390721962,[(8,0xa080d02068083204b90134411a18190124)]),(89856392988716,[(5,0x180828a054482620450c0b)]),(92231210912173,[(2,0x301055006)]),(13286039094069,[(2,0x308055000)]),(53967635482938,[(2,0x301012408)]),(93702024141146,[(2,0x301094040)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(84906688685313,[(20,0xc8026080f01015006a4065101a8101402692064880624091024860542216108b082582404090a025300c0)]),(44569206103044,[(20,0xc803e101b08078206c0835400e88014208a0164880e4217204b8903c411e111508438411c122a084300c5)]),(101755724660869,[(17,0x1820cc0415201a84114108a01448416408114018885c301a11070826824240902025500c3)]),(101285229864966,[(21,0x1c004c802e081b0213808ca1025041280892405910048402408f140a8880c30221119082582454108a048f00c7)]),(15015696632073,[(17,0x1c007c8006021e90054402a1015020a480b20459012c4802181508868210c092a025500c8)]),(11847060199950,[(14,0x3080f4101a0214902e4053140b890644412208f102c8605c210a090d024a)]),(97868004307219,[(10,0x380098104a10650232408d140b8885c412e20470124)]),(22006607942047,[(9,0x1820cc084d40169015404a9080c8086204b0129)]),(75387587297571,[(2,0x38013084a)]),(53404475562276,[(4,0xa2005020a420f1106)]),(93169134895525,[(2,0x301171041)]),(9980784840104,[(3,0x6101a90191041)]),(6741408711594,[(4,0xc2046101a81030126)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49789967820033,[(19,0x6401304078107a4065101a810140269400c9032440312038814c302a110b08458412c10a6048500c0)]),(67920623097218,[(19,0x7002740118203c0465202688154089a024d012280532100902245022240d10468410c120a024300c7)]),(49219680501893,[(17,0x1a002c0816020a8419420a9085c81022803104a86034220e10950826824240902025300c3)]),(4012813166598,[(14,0x340139005c084d0816808928089202c88024217140a86044222209150422)]),(73299171805834,[(20,0xe004e800f10138407c04151016500522039081c8102280f120a8821440921081082b8213c092a024d0122)]),(98514932968461,[(13,0x18801c201e022e900d4408a10350212501120228903c411609110247)]),(99807988324878,[(8,0xc8066200f080f40428814c121a025300c6)]),(37944745376275,[(2,0x2840f1023)]),(593814014100,[(9,0x1c00cc806610030419810ca023c808e28110884)]),(36918809117087,[(7,0x7002f100f40289010c300e109700c0)]),(77215770122532,[(6,0x380099004a1014901e408f0125)]),(88595801744808,[(2,0x3080d4029)]),(10154422769961,[(4,0xc4005201a480f104b)]),(36374617753917,[(2,0x301012406)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2320 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(59803986370816,[(18,0x38013840bc105e022ea00f4209a084d00ae480b22049025c4812180d08828420c122e04890123)]),(49219680501893,[(20,0xd0016201b04198082a4035082a8051210b9020450062403104a86034220e10950826824240902025500c3)]),(66135220135942,[(18,0x340138206a8025081680892405910048402408f140a8822c3022104b048a82114091e024500c7)]),(61642774454664,[(17,0x1c006c40060222a005440a9205c882e4217204b902548092204508838241c1086048f00c9)]),(99687450872458,[(18,0x340078809c203d1016811128029101c840e4081120a8821440921081082b8213c092a024d0122)]),(3050967177742,[(11,0x6200f080f4101a0214502e241910478814c221a104b00c6)]),(73158867925647,[(11,0x60202a017410ba020d00ae500f2401882241222084500cc)]),(22379646556304,[(10,0x30419480aa10650206809728049106480aa28150848)]),(67999534723222,[(12,0xe005e100e90114207a043d009a5015240390154501a24031042)]),(82093146972184,[(6,0x304174801a1044408e18130426)]),(31631903174809,[(2,0x304054405)]),(3439474593181,[(5,0x1c002d0055041e48170820)]),(1734362323359,[(3,0x5042640430c03)]),(86009323029418,[(2,0x281030c0c)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2320 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2320] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2320]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 2320]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 2320] tree2320 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49219676340357,[(21,0x1a005c4016100b04198082a4035083284154083a01448816420b20408900c440611070826824240902025500c3)]),(110109216057350,[(16,0xc804e401710138206c085d0112480b220090804811e22030c088412c122a084500c7)]),(90891357850250,[(18,0x340079009c404e101f020d8082a0444a00a4407210390204441a208510248420420ae024d0122)]),(10554002746381,[(14,0x380178801c201e022e900d4206a08350212501122029011444260909012c)]),(55827525310990,[(9,0x19003a402d04068085104788164221a104b00c6)]),(75469321254033,[(6,0x3020541029405c8122110b00c3)]),(64333024442899,[(4,0xc102d083220470480)]),(5264260277400,[(8,0xc8046082f0217404490104221e025100c2)]),(23179037573283,[(3,0x70026409100c2)]),(97556739463460,[(9,0x1c004a0414901e42151024844642212104b0125)]),(32479093598246,[(4,0xc1035200250092408)]),(37079868411052,[(2,0x218170126)]),(36719045380410,[(2,0x301012405)]),(2362946191937,[(2,0x380111021)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(875,[]),(875,[]),(0,[(22,0x36b00000000036b00036b36b36b36b36b00000000000000036b00036b00036b000)]),(0,[(18,0x0)]),(875,[]),(0,[(19,0x0)]),(875,[]),(0,[(17,0x0)]),(875,[]),(0,[(16,0x0)]),(875,[]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x36b36b)]),(0,[(11,0x36b36b)]),(0,[(12,0x36b36b00036b36b)]),(0,[(11,0x36b36b36b36b36b)]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(0,[]),(0,[]),(875,[]),(875,[]),(0,[]),(0,[]),(0,[]),(875,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN31.H2 := by
  intro m hm
  change m ∈ ([3200, 2688, 1296, 2320, 1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified3200
  · exact verified2688
  · exact verified1296
  · exact verified2320
  · exact verified1344

end E19StarGroup63ebc44e0c6dN33

namespace E19StarGroup63ebc44e0c6dN34

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74064069993216,[(18,0x30817810ac045d201a84134109a015c88124097140589024440e180d08418245c0912024700c2)]),(49219684696197,[(20,0xd0016200b04198082a4035082a808140289082c8102280312018880c301a11070826824240902025500c3)]),(64503078783626,[(20,0xd001e2027020d8082a202d0222500522039081c8102241511068821440921081082b8213c092a024d0122)]),(73419709258254,[(16,0xc401e102f080f820aa10550406810d404291004502e208f102c842142096090d00c6)]),(110340573644944,[(14,0x340098809c2016041b01154107a040d012e500921049022480aa28150848)]),(37944745384851,[(8,0xc200608168801220488234408e111100c8)]),(594216665236,[(10,0x304198105c04251006820b20238a0444822220b0884)]),(107607818776726,[(10,0x30807808ba4045081e8101402690154410a180700c0)]),(93204554330265,[(14,0x304058107c04152032840b4105a012ca00648111206888242132024100c3)]),(4414455452063,[(14,0x3100f820ca084d022e809524019010c4096180708878241c10a2048500c0)]),(93220286825635,[(4,0xa102ca0160917042b)]),(35984119765284,[(4,0x94064901e2091082c)]),(71003614651816,[(3,0x5203220530421)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(14434869722369,[(18,0x320098203a80352032880d40269400c903244031024860542216108b08258214c090a025300c0)]),(1147623610628,[(22,0x3400d9007c201e082302135003a40150822805922039085c8116240f10478810c300a10870823824541086049100c5)]),(49219684696197,[(20,0xd0016200b04195001a4035082a808140289082c8102280312018880c301a11070826824240902025500c3)]),(102040305248262,[(18,0x3200b8808c10350812820940449202c8802408f140a8880c30221111082582454108a048f00c7)]),(6219603446409,[(9,0x18401c0865200a821940429202c4802110d012a)]),(20522613672586,[(16,0xd001e2027080f8106a202ca00a4407210390204482a220d104288124210210570126)]),(19350112545805,[(16,0xd005e402710038403c103d201a840d410694044808a241111098822c1222048f012c)]),(20643153222158,[(6,0x28203140b8823c40b2110d0842)]),(92654395863193,[(4,0xc2045401280972801)]),(101170237182367,[(9,0x18109a802d012a405710258601c221e108500c0)]),(93220286825635,[(6,0x3020b44099402c80822817048b)]),(62372367374628,[(2,0x2480f1048)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(76213679301889,[(20,0xc8026080f020f480ca2035042e810140269400c90324403110b881242216108b08258214c090a025300c0)]),(49215389761669,[(17,0x1a002c4016083301054806a025500a2421720408a00c440611070826824240902025500c3)]),(4562568685574,[(16,0xd004e4017040d8109a0225008a480b21009023c502a2203102286044122a048b00c7)]),(55706935429770,[(19,0x6800f10138407c0836020a880b408894014880e420714078821440921081082b8213c0902024d0122)]),(45738374835213,[(18,0x38017a002c400e100f01174806a08350212501122029011450222213104982444108e048f012c)]),(38235326683662,[(6,0x3080f404291004411e110d00c6)]),(20365444823571,[(2,0x3040f1046)]),(594216665236,[(9,0x1c00cc10651006808521059011c408e11090125)]),(5264224625816,[(16,0xc804620070817810bc045d200688134044a0124900240812020882142122084d00c2)]),(67353946443162,[(4,0xa0425012250172041)]),(4483174947231,[(11,0x7002f010141099200c880640430c038425c120e025300c0)]),(5586851528867,[(5,0x1c0099402c81221091048b)]),(2497700305831,[(2,0x2208d0c0a)]),(9980784676264,[(2,0x282192041)]),(88758102000554,[(2,0x281130c0c)]),(83128061267124,[(2,0x38005082c)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2590722242944,[(18,0x380138806c2056042b01175007a104d042680572405908448122281711038420c122e048900c2)]),(58015777718405,[(18,0x340058802c2026020a900d420aa01448416408114018880c301a11070826824240902025500c3)]),(92523498907654,[(18,0x340138109a80250816808940229202c8802420120478880c411620450c088412c122a048f00c7)]),(55706314672778,[(19,0x6800f10138407c044e020a880b408894014880e420720408821440ae1081082b8213c092a024d0122)]),(99808120445454,[(12,0xc401e101f010d4101a0214880222091047844342096085700c6)]),(83402539813008,[(14,0x3100d8402c0835202a84194081a025ca0124419202a8a0540922024f00c8)]),(41611255656598,[(15,0x7001e90114207a043d009a501524039100c80aa280d104284444212209070124)]),(31631903174809,[(11,0x70017020f5004a202d04165003110488104302a024100c3)]),(93192469665178,[(4,0xc084d4016204b0884)]),(49617886760349,[(6,0x380055007a0464440a18050420)]),(57362853433759,[(7,0x60427010150059010c442e18070428)]),(31975130595491,[(2,0x290150425)]),(799747676452,[(7,0x6801e880141029203c80961109082c)]),(44957859063208,[(2,0x380150825)]),(79858933007274,[(2,0x284030426)]),(71353662742842,[(2,0x29005102c)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN31.H3 := by
  intro m hm
  change m ∈ ([3328, 3080, 1312, 2336] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified3080
  · exact verified1312
  · exact verified2336

end E19StarGroup63ebc44e0c6dN34

namespace E19StarGroup63ebc44e0c6dN35

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2590722243072,[(18,0x38013900bc1056042b01175007a104d042680572405908448122281711038420c122e024700c2)]),(57460793116035,[(19,0x7000302094402a102d0216804b28099204c8826421320298a064482e2083102a8441c120a085100c6)]),(66807575806085,[(21,0x1a002c1066042f01054806a105500a2440b210b902045006240311018441c2102104d04848214c0902025500c3)]),(13221220427782,[(18,0x340139009c802e081b0213808ca08250112804524009085c502a2203088c8412c122a08450247)]),(55722018120330,[(17,0x1a003c0446020a880b4402a0444a00a4081110688224410a204908408415c092a024d0122)]),(54534769781773,[(10,0x30109410694044880a404512088884c411620530247)]),(11847060462094,[(6,0x320198207a021488022419102c)]),(101336769157776,[(11,0x6801304195005a040d012e4409202a8440c212204950127)]),(45099745390865,[(6,0x32019900bc104d021e8087280b)]),(67250867228058,[(7,0x64002a00b48089405c9026204b0829)]),(66248593671195,[(5,0x19009c1065100e40471040)]),(74783166075295,[(2,0x380170242)]),(111139967565987,[(4,0xa802d202a4041042b)]),(54672020899884,[(2,0x290051047)]),(37246665476398,[(2,0x380010829)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(99347744963072,[(15,0x70027100d820ac0855401e84134109a015c9016421120488881c220a024700c2)]),(39902966809987,[(19,0x700031001810aa20150816810b40259204c882e441520298905c41062059102a8441c120a025100c6)]),(66807575806085,[(21,0x1a002c4016083301055008a40351022841540289102c842e408112018880c220e104d04848214c0902025500c3)]),(57339127113734,[(18,0x340138109a80250816808940229202c8802420120478880c41161811082582454108a048f00c7)]),(99687453989514,[(20,0xd001e041b01054405a2015080a8111280394014880e4081120a88834410a204908408415c109e04950122)]),(73419711355406,[(14,0x310078207c043d04068085220089064411e20590886842142096090d024a)]),(39731314673808,[(14,0x38017820cc0835202e9015410ba040d012e420f202a8424420a604950127)]),(101853305222289,[(13,0x1a00ac042d401e820f4087a021ca02e4811120c8600c210e084900c3)]),(48669288041499,[(9,0x1820cc043e020e5003202388204300609170124)]),(18363479562788,[(9,0x15004a012ca01e4215202588134303210990241)]),(46220299282982,[(5,0x1c0009402c8096220f0428)]),(72851395599271,[(2,0x380050c0a)]),(98652486012076,[(2,0x290051047)]),(109728944464688,[(2,0x290071024)]),(88274942713400,[(3,0x5202a48070826)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44282599487490,[(21,0x1a004c405e080f01195006a404d102a81134049a024500a650172104902245022240d10468425c208609050121)]),(75102371284355,[(17,0x18800a8065100a840b4085a022d00964813220b9105480a62417104188154220e090500c6)]),(49219684696197,[(20,0xd0016200b04198082a4035082a808140289085c8102280312018880c301a11070826824240902025300c3)]),(22154755024902,[(22,0x340139005c4046081aa0094808a20550816808940249202c8802420120478a05444061811082582454108a048f00c7)]),(37453518651784,[(14,0x32005820794004902e4217204a9015c481e22151022844041086048f00c9)]),(108483543894666,[(17,0x1a003c203e020a811128029101c840e4081120a88834410a204908408415c109e04950122)]),(1757926501389,[(9,0x19009c201e022e900d4206a0424a0224045012c)]),(99807990422030,[(8,0xc8066101e8415404284434210a104b00c6)]),(111093896531354,[(7,0x6100301015005a4045009e48131025)]),(101171445141919,[(6,0x2480320218812c300e10850128)]),(112234797846817,[(4,0xa042c900618190823)]),(53650937521576,[(2,0x24049140b)]),(59621018633130,[(2,0x2208d0c0c)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(66811870740613,[(19,0x700234005820cc085d201a84154088a01448416408114018900c4406180d0826824240902025500c3)]),(57510117877766,[(20,0xd004e4027200b810ba10250412808940229202c8802420120478a05444061811082282454108a048f00c7)]),(55044495689096,[(20,0xe0046400b08038207a8015102a804d28009205c882e4217204a8903c44162045082a8241c091e024900c3)]),(41403975535241,[(11,0x7001f20018401c103d200a810540429202c48020843012a)]),(64503078783626,[(19,0x7000b40078106a202d0222810528029101c840e4081120a88834410a204908408415c109e024d0122)]),(20643153222158,[(11,0x7000708178407a400d04068085220089064411e20590486)]),(48673930752153,[(13,0x19004c2046080b020f5004a102d0416804b280188254302a10990120)]),(31029861559323,[(14,0x32013820cc0855202288114208a08450102500320238904c4102091700c0)]),(13279174908319,[(12,0xe005d4016841540809201c8086220b10258601c212e09070428)]),(55564567741602,[(2,0x340195008)]),(111139967795363,[(4,0x9402c808228030848)]),(35984088308004,[(2,0x2480f1048)]),(88222406320549,[(2,0x240490242)]),(109992513189926,[(2,0x308112025)]),(2497683542951,[(2,0x2208d0c07)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 2184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 2184] tree2184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(81755559442816,[(17,0x1c00ac803e102b0215808ba803d042680572405908448106281711038420c122e048300c2)]),(84802674386177,[(16,0xc8026041ea00d480ca20350202804d2801920644092181508458214c090a025300c0)]),(10106520132612,[(19,0x6401b080d8403c084d400e88014208a0164a00e420720438903c411e10870822824541086024300c5)]),(66811870740613,[(18,0x310058404c0415201a841540289082c8102280312018880c301a11070826824240902025500c3)]),(39643859232774,[(13,0x19005c404e102b02134104a022490164201140a86044209609150422)]),(6219603609865,[(19,0x7001f20158806c200e021e90054402a1015020a480b2045901244826181508868210c092a025500c8)]),(38114799717002,[(16,0xc404e101f020d8082a202d0222500521039020480ae220d104288124210210570427)]),(55827525310990,[(10,0x2820340429014c502e241911048823c40b2110d0486)]),(53887516127507,[(6,0x301114207a0464502e20891023)]),(49773442379929,[(10,0x380158107c04154012820b28019204450221119082c)]),(4036539486623,[(8,0xe005e201ea00b404a9400c8086204b0129)]),(35984088308004,[(2,0x2480f1048)]),(11363436071847,[(4,0xe0016022a80891041)]),(14311947442473,[(3,0x5201a20970c07)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2592] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 776, 2592]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 776, 2592]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 776, 2592] tree2592 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN31.H4 := by
  intro m hm
  change m ∈ ([2240, 2368, 3088, 2184, 2592] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified2240
  · exact verified2368
  · exact verified3088
  · exact verified2184
  · exact verified2592

end E19StarGroup63ebc44e0c6dN35

private theorem E19StarGroup63ebc44e0c6dN31.checked : E19StarGroup63ebc44e0c6dN30.H1 := E19StarGroup63ebc44e0c6dN31.main E19StarGroup63ebc44e0c6dN32.checked E19StarGroup63ebc44e0c6dN33.checked E19StarGroup63ebc44e0c6dN34.checked E19StarGroup63ebc44e0c6dN35.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup63ebc44e0c6dN36

private def H1 : Prop := ∀ m ∈ [3080, 2184, 2568, 2336], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 784] ++ [m])

private def H2 : Prop := ∀ m ∈ [3136, 2240, 2624, 2592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 784] ++ [m])

private def H3 : Prop := ∀ m ∈ [3200, 2312, 2688, 3088], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 784] ++ [m])

private def H4 : Prop := ∀ m ∈ [3328, 2368, 3104, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 84, 176, 784] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1312, 2184, 2240, 2312, 2336, 2368, 2568, 2592, 2624, 2688, 3080, 3088, 3104, 3136, 3200, 3328] : List Nat).all (fun m => (([3080, 2184, 2568, 2336] : List Nat).contains m || (([3136, 2240, 2624, 2592] : List Nat).contains m || (([3200, 2312, 2688, 3088] : List Nat).contains m || ([3328, 2368, 3104, 1312] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup63ebc44e0c6dN30.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([784] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 84, 176, 784] [1312, 2184, 2240, 2312, 2336, 2368, 2568, 2592, 2624, 2688, 3080, 3088, 3104, 3136, 3200, 3328] [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 875, 384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup63ebc44e0c6dN36

namespace E19StarGroup63ebc44e0c6dN37

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10584414797057,[(20,0xc8026080ea00d480ca2035010a804d28019205481062815108088124302a108b08258245410a604850129)]),(41417649522051,[(21,0x1a009c4006042aa00b4402a020d00965007240991054821a2819120c8843441062059102a8441c120a024900c1)]),(1147623610628,[(21,0x1a006c803e100f04118109a40150822805922039045c812e280112078823c300a110508438411c122a08430248)]),(1376701818373,[(16,0xc800e200aa0034806a1054a01a408120298814c301a11070826824540902025700c3)]),(4574468377225,[(18,0x320158401c103e041e8219410a9202c82164097202a8904c4102181508868210c092a025500c8)]),(19452344515597,[(9,0x18801c201d40268211280891014808a21131029)]),(89104509716628,[(7,0x61002880140479105c808e28010842)]),(111300051770394,[(7,0x68007080141089405c880610970829)]),(103369260437919,[(7,0x6201e841541099200c500e21010428)]),(26585262133920,[(2,0x2820d0489)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(41417614394755,[(21,0x1c000d004e042aa00b4402a022d00965007240991054821a4051140c8906442322083102c88154120a024900ca)]),(80311923934212,[(21,0x1a006c803e1003040d5003a20050822805922039045c812e280112078823c300a10850823824541086024700c3)]),(39690120989321,[(21,0x19000c200e081f020f410aa044500aa500b24059102c82164097202a8904c4102181504218125c092a025500c8)]),(29386891922314,[(19,0x7000b04138106a402d1016810540459203c880e408110848821440921081082b8243c10ae04950122)]),(28249242844173,[(5,0x1a002a0845021a40450247)]),(18735754823828,[(6,0x320118400a043d011e28111084)]),(47045000124952,[(14,0x340119008c204e042a90034208a08249002281312038811c21220911024c)]),(74959130603673,[(6,0x3800b50048841c302a105900c3)]),(15092784878618,[(8,0xa802d2022821120899013c212e1053024a)]),(14994834096412,[(5,0x14206a0854808621050c07)]),(15409407365535,[(3,0x5012a204b0c03)]),(33061366663457,[(2,0x2901500c7)]),(110881192346787,[(2,0x284132805)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 2184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 2184] tree2184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72157065942273,[(22,0x320098203c083d401a90194406a0215009a5003240a9020c80a62815108088124302a108b08258245410a604850129)]),(32758288713091,[(22,0x38001900cc4006041288054205a082d0216808b40259204c882a4051140c89064421a2083102c88154120a025100ca)]),(36331458823172,[(22,0x3200f8400c10360426a0074400a104500b2440720459010c5002240f104786014220e108508238210c048e018b00c3)]),(56960362063878,[(10,0x380094204a0824a02244010c088412c108a048f00c7)]),(19413717813897,[(16,0xc200e081ea0054802a08150222808524059025c4802181508868210c092a025500c8)]),(63432809630733,[(10,0x380178801c201d021a501120458904c412620530247)]),(82215938593294,[(7,0x6200e820322008814c22161085042b)]),(53335198911381,[(9,0x1c004c2015201e810122098841c221e10910826)]),(67915378995609,[(2,0x2a0092206)]),(94257621584922,[(4,0xc400540169011104a)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(105944815247744,[(16,0xe004e201b0815810aa803d08268213402b9202c8812411120488843c2106048900c2)]),(15166102668675,[(23,0x7000310018402c0825100a840b4105a022d00965007240991054821a405114028843441322059102a8441c120a025100ca)]),(97904109984772,[(19,0x6801b0213808aa8065400e88014208a0164880e4117204b8a004422a208f0c0284214208e09150421)]),(55637599390346,[(18,0x340078809c203e020a900b4405a042ca00a480f2083902044222208508408213c092a024d0122)]),(89821088697357,[(13,0x1c00bd0016042e8211408691014808a281110298601c1222048f012c)]),(18531353862288,[(11,0x68013020d808aa405502068097280492024881210530248)]),(41520978430994,[(9,0x14809a08050126405908848423c1212084b0241)]),(1143571630228,[(7,0x60212a00320238811c221210850125)]),(35415702124694,[(8,0xd0055401e808f280a90234300e111100c0)]),(85507967693209,[(4,0xc0415041640831020)]),(94257621554586,[(5,0x18400a40450422204b0829)]),(50167643622813,[(3,0x7000a10410420)]),(59561876689311,[(2,0x2085100c0)]),(85288173162785,[(4,0xa40545012104700c7)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN36.H1 := by
  intro m hm
  change m ∈ ([3080, 2184, 2568, 2336] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3080
  · exact verified2184
  · exact verified2568
  · exact verified2336

end E19StarGroup63ebc44e0c6dN37

namespace E19StarGroup63ebc44e0c6dN38

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72959466486272,[(14,0x302155007a104d040e80572405910448222409120208845c2106024100c2)]),(36972693869185,[(19,0x6800720198203c083d401a90194042a0134a006481520819020c502a210110248602c10a604850129)]),(45416059878530,[(19,0x6802310178203c08060232a00d480ba044d0122408920218a044481a208d084b8410c120a08430120)]),(94193503011459,[(21,0x18800c105e0412a00b40289401c902644132086901445032241910868820c40b22055088382414092e025100ca)]),(18739272794500,[(16,0xd0036401f040d4208a084c880e409714008903c411e1807088384214120e08430248)]),(10656251497485,[(9,0x19009a0845021a501122029011440a618070247)]),(22688602373265,[(12,0xd00564033010b4207a085d010e501724088600c2216084900cb)]),(67869342487962,[(13,0x19009c400602129011420ca08150122805122019040c40961053024a)]),(103370468397471,[(2,0x2204b0842)]),(5328076080291,[(4,0xa404d020a481700c2)]),(27196853000489,[(4,0x9203c4212104300cc)]),(65052926298541,[(2,0x320090828)]),(11249351132469,[(2,0x282172808)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108130953607680,[(16,0xe004e082b02155007a104d0426805724059044481224041108b8420c2082024700c2)]),(28176600846977,[(20,0xc8026081f020f8080a80352032880d4042a0134a006481520819020c502a210110248440410a604850129)]),(56361281488259,[(17,0x1c000c0825100a840b40259401c9026441320288a064482e2083102a8441c120a085100c6)]),(47317986269572,[(12,0xc803e0822a007480ca1044880e409712078823c122a09070245)]),(13770976241670,[(16,0xc802e023284094104a0224a022440d20808a0544232208f088c8412c122a08450247)]),(46841639013258,[(18,0x340078209c0836020a8111404594014901e408110848821440921081082b8215c092a024d0122)]),(54739795817485,[(15,0x7002f4005900bc0425081a8211220290114502624111029844241222048f012c)]),(84123815098641,[(9,0x1a00ac8066402e821740439042c4832104900cb)]),(71512315775124,[(9,0x1a00bc8065400688014087a023c808e28010842)]),(41527099961753,[(7,0x68006a00940259105448121097084a)]),(67250867191194,[(4,0xd000d2022404f00ca)]),(76982189330847,[(2,0x21085048b)]),(35380281414304,[(2,0x2810b120b)]),(61804894259748,[(4,0xa2005022644030825)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(80953158980225,[(18,0x320098203c083d401a90194406a0215009a500320819020c502a210110248602c10aa04850129)]),(106423420290435,[(19,0x7000310018104a20150816804b28039105c882a410d20288905c421a2099102a8441c120a025100c6)]),(9943179772292,[(20,0xc803e081b02135003a20050822805922089101c822e409714008903c411e1805088384214122a09070248)]),(48490904882058,[(22,0x310038209c0836020a820b4088a022ca00a44152083902044212208510248600c2102105704888215c092a024d0122)]),(45840623586317,[(9,0x1c006c805d0422810d20228904c482218070247)]),(31484695918865,[(14,0x3800f900cc104e0216840f410ba021ca02e4091120c8600c2216084900cb)]),(89104501819540,[(11,0x7003304138084a800d1002810f40479011c500211090842)]),(558640581525,[(12,0xe0026401301074807a08350082441320258a05c482e240d0826)]),(11674473472408,[(2,0x290030488)]),(50323192951193,[(3,0x54012840b082c)]),(67877932421658,[(4,0xc400540169011104a)]),(74323431803803,[(4,0xc041d100e20930821)]),(41797817242015,[(5,0x18807a802d0426280700c0)]),(14134906520739,[(2,0x2901300c2)]),(53009871245860,[(2,0x2104b00c9)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2624] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2624]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 2624]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 2624] tree2624 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(81755559442816,[(16,0xe0056401f0815810aa803d0426805724059044481064041108b8420c0906024100c2)]),(94330939868547,[(24,0xe0006403310018104a20150816820b4045a012ca00e48132086901445032241910868820c40b220550883824140906025100ca)]),(10011899255812,[(20,0xc803e100f02135003a20050822805920839021c808e280112078823c300a10850821824541086024300c3)]),(40193615046662,[(10,0x31013840aa082501125011108c86044209608450247)]),(64708566125194,[(19,0x6401310138106c04152016880b4205a042ca00a410720409015c4222208508408213c092a024d0122)]),(10656251497485,[(7,0x7002f080740869022c482220530c03)]),(57854347225614,[(12,0xc203e020e820340429402c4832208f102c84434210a104b042b)]),(3626532309778,[(4,0xc042500a64817140b)]),(75341009434899,[(4,0xa0464811a11110824)]),(106111757044629,[(7,0x7001308054807a0404900a240d0826)]),(50323192951193,[(4,0xc041540121815088c)]),(41481063421338,[(4,0xc4005401690111025)]),(83168914327707,[(5,0x15008a4044a006091700c7)]),(6785318556063,[(4,0xe005d020228070428)]),(33061370843425,[(2,0x290151404)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2592] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2592]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 2592]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 2592] tree2592 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN36.H2 := by
  intro m hm
  change m ∈ ([3136, 2240, 2624, 2592] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3136
  · exact verified2240
  · exact verified2624
  · exact verified2592

end E19StarGroup63ebc44e0c6dN38

namespace E19StarGroup63ebc44e0c6dN39

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(41416976860547,[(21,0x1810ac043540168805420ba022d0096500724099104c821a4053140c8906441062059102a8441c120a025100ca)]),(64910131895300,[(19,0x6101b08078206c084d400e88014208a0164880e4117204b8a004481e208f08458421c208e09150421)]),(110665406457862,[(17,0x19005c1036042ea0094205a0225008a480b220090404502a21190c088412c122a08450247)]),(37250730931213,[(18,0x340059009c201d081a8211402c94044880a410920228904c4822211310498814c300e09110247)]),(45124027598996,[(14,0x320118400c1066043301094400a0425011e4417202b8a004210a10470125)]),(64637871072408,[(15,0x680232011820bc045d1026808924099020450262047084882134093202550128)]),(67777943744665,[(14,0x320098202c04150416500324088a024420e1815088c8425c20b2024100c3)]),(94257621554586,[(8,0xd000e1002a00b41089020c22121053024a)]),(85173787039,[(7,0x68033081781099400c212e085100c0)]),(96952932569760,[(11,0x68006820d408590214482e211710288603c221e08450240)]),(14124169102499,[(3,0x50226500b240b)]),(88210886400292,[(4,0xa2005020a21131048)]),(9604666956073,[(2,0x2820d0485)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(22312928249219,[(22,0x38001a009c4006041288054205a082d0116804b28039204c882e441520869014c5032241710418816440aa110700ca)]),(1147086740484,[(19,0x6801b08078206c084d400e88014208a0164880e4117204b8903c411e20430c0284214208e09150421)]),(92535398599305,[(19,0x61007040f8107a08550222805524059042c812e4055120988204302a110d04218125c092a025500c8)]),(29249454541706,[(21,0x1c005e0016202704138106a402d101681114082a022ca00a480f204089054410a204908408215c092a024d0122)]),(73419711353358,[(12,0xc401e101e8203404291004502e1085082582434092a025300c6)]),(11037400251023,[(11,0x7002f1001500b9403c9006408f20228a0441222024500c4)]),(36123539818640,[(10,0x30805820ca405508328103280491064500a10530127)]),(53920532285588,[(5,0x18400a800c808e11090842)]),(61978057388182,[(3,0x6802a81010124)]),(76711472017817,[(9,0x1c005a802504164811220a9010c302a10590120)]),(15092842550298,[(5,0x1a000a802d20224113024a)]),(15478332381599,[(2,0x280950c03)]),(32524886409379,[(4,0xa40548082091700c2)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 2312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 2312] tree2312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(41416926528899,[(23,0x700032019810ac0435401688154104a022d0096481322099043480a22819120c8820c40b220550c028441c120a025100ca)]),(57854520567814,[(20,0xe002640170217808ca10250412808940229202c88024101140a88464411e1811088c8412c122a08450247)]),(101166673418515,[(21,0x1c004c802e08170209420ca082502328089402491024811a2817120b8825c408e1111082382404091e024900c8)]),(71512315807892,[(19,0x7003320198400c104e043301095001a403d1002810f40479104c82064047140088424221210850125)]),(18151771575189,[(10,0x3080d4807a083502028041120684244209608450241)]),(27491487756310,[(9,0x1840ba803d081e820f204690154420210910480)]),(58947490951321,[(8,0xc10154012880b240886054212e105900c3)]),(24205634605471,[(10,0x304195005a40548086204b084b8245c10a2048500c0)]),(79360746525344,[(9,0x1840aa40350216408720428905c40a2180f0422)]),(30862345523489,[(4,0xc2025202a480300c7)]),(75387587821859,[(2,0x28113240b)]),(52854715554084,[(3,0x51002408f0241)]),(1280271647147,[(3,0x61006900d1049)]),(72607794741456,[(2,0x30105204a)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(76738753824131,[(20,0xc4005403288054205a022d00965007240991054821a4051140c89064421a2083102c88154220e090500ca)]),(36903762905480,[(16,0xc80162023040f5002a200d009a5001208b9025480ae240f102284404120e08430247)]),(108620445977482,[(18,0x340078082a402d10168111404594014901e44072083902044212208510248420420ae0857024a)]),(75745465211147,[(19,0x68007200f8807c103d201284074082a021c90024103120288464412e204d0c028425c209a08410245)]),(80818837238797,[(17,0x1a002c805e100e900d4206a0444a022440520228904c4822211310498814c300e09110247)]),(1143579494548,[(6,0x301095001a0424808e28010842)]),(11861304877080,[(14,0x340118409c105e021e84114044a0124810a281312038443c21220913024c)]),(15092784354714,[(6,0x308018084a802c820620950829)]),(6682239353247,[(10,0x30817820cc045d40168051280191024300e085100c0)]),(8992002347680,[(2,0x240850c07)]),(9046049200420,[(5,0x1a007a8024501a104b00c9)]),(83570008596518,[(2,0x3200900c9)]),(10704174915881,[(2,0x2900d00cc)]),(72573414156717,[(2,0x2104b0480)]),(67706570899758,[(2,0x290171401)])] [(0,[(21,0x0)]),(0,[(26,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN36.H3 := by
  intro m hm
  change m ∈ ([3200, 2312, 2688, 3088] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3200
  · exact verified2312
  · exact verified2688
  · exact verified3088

end E19StarGroup63ebc44e0c6dN39

namespace E19StarGroup63ebc44e0c6dN40

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23962195690883,[(22,0x310018104a20550816820b4045a012ca00e4813220a9043480a22819120c8843441062059102a8441c120a025100ca)]),(20929704549380,[(23,0x6201b080d8403c1036042701154400a1045040e81074043a011ca00a4407204b8a004481e21151047824541086024700c3)]),(40143771786131,[(17,0x18400c102d1002840f410ca046488124111140b8905c411a204708448411c1202024500c8)]),(1143579494548,[(6,0x3020b8084a0424882e40470842)]),(105958526169238,[(22,0x340158403c1036041301174207a083d0202808f40269201c8806408d202a8a034480620850c03844442122024900c0)]),(103503925645719,[(7,0x6800a809920418424c208a09090424)]),(85507565040025,[(17,0x1a001c1016041f0105480ca202c9022441520419010c5022240d108386054212e10590120)]),(41481063421338,[(15,0x6800710018400c084d2022821140279040c8106404f104a8812c22121053024a)]),(23780439707037,[(9,0x1808ca203d0232411910838440c1082048d0122)]),(6613478707615,[(8,0xc045c9006410114038812c300e09170242)]),(93289006302371,[(3,0x52026084b00c2)]),(29945628399913,[(4,0xa4034a022090b024c)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108143837985280,[(16,0xe004e201b0415810aa803d08268213402b9202c82224091202088414220a024100c2)]),(19380507824769,[(18,0x304078107a80352032880d4042a0134a006481520819020c4202209910248602c10a604850129)]),(41416944878211,[(21,0x1c000c4006082f02155005a2014a00e481322099043480a2241910868820c40b22055088382414092e025100ca)]),(90198938665348,[(15,0x6801aa0074400a104500b2500522039025c481e208f0c038441c120e08430248)]),(11657267448714,[(22,0x3800ba003c104e041b01054805a202d0222808b28029203c820e408110848821440921081082b8215c092a024d0122)]),(101853439975697,[(14,0x340158085a803d0826820f4087a021ca02e24190c018442c1092049300cb)]),(67869342487962,[(13,0x18800c0425401690114108a0245009e440320278902c412a204b0829)]),(111741369928477,[(2,0x281192209)]),(61768560480928,[(9,0x1c006c4015041a810b40439010c3026090b0429)]),(105763916450340,[(9,0x15002a012c8806404b12018426420b2091300c9)]),(35427594653733,[(2,0x2820b084c)]),(101216299408295,[(4,0xa105c882620470c0a)]),(29722256021801,[(3,0x5201a090b00cc)]),(91023721776696,[(3,0x5082a10970826)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72959466486144,[(15,0x6102f02155007a084d020a805724059044481224041108b8420c0912024100c2)]),(19586666243329,[(20,0xd000e4013020f5006a4065101a804d28019205482064083140a890244202204908458412c122a08530129)]),(45416059753602,[(19,0x6802310178100c0465401a88134089a02448812408920218a044481a208d084b8410c120a024100c7)]),(76738753824131,[(23,0x6200302094402a082d021a808b40259401c902644152086901445032241910868820c40b220550883824140906025100ca)]),(36331458829316,[(16,0xd0036401f10058403c084d400e9005402c9105c880e4117204b8903c411e18050421)]),(81024995478541,[(12,0xd0016402f08074108a04350116501120228814c300e048f012c)]),(1143579494548,[(2,0x301090242)]),(11861296161944,[(12,0xc8046102f010f4087a02250092481320408811c221e084d0242)]),(15138820862361,[(8,0xc04154012820b10838605422321059024b)]),(6716599079327,[(6,0x3200b808ba085ca006085100c0)]),(26585262133920,[(4,0xd000c301e110f00c3)]),(112226207846689,[(5,0x18087a4054808e048100c7)]),(37637697307957,[(2,0x308050824)]),(2510620832071,[(2,0x3080d1080)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(24,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 3104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 3104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 3104] tree3104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72363224376577,[(20,0xc8026080f020f480ca2035042e808540269400c902a410320418a0544202204908458412c122a04850129)]),(6370009646467,[(21,0x18800c0825100a820b4086a022d00965007240991054821a4051140c8843441062059102a8441c120a025100ca)]),(3337518504964,[(12,0xc803e201b080d8403c1035020e500522039025c1086024700c3)]),(56737191758730,[(12,0xe002e800f0105408894014820e210910428812420ae024d0122)]),(98617181522957,[(8,0xd0016100e404510888814c300e0911012c)]),(38028776086030,[(7,0x64033080f2200904342216104b00c6)]),(1143571630228,[(6,0x38019900cc0424882e40470884)]),(3065201370264,[(6,0x30411808ba400c900240812020)]),(111655329607833,[(6,0x3800b820292044302a111900c3)]),(102503958767002,[(8,0xd000e02129011280b9100c8106110900ca)]),(105803072444708,[(2,0x380092047)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(875,[]),(875,[]),(0,[(18,0x36b00000000036b00036b36b36b36b00000000000036b00036b000)]),(0,[(18,0x0)]),(875,[]),(0,[(17,0x0)]),(875,[]),(0,[(17,0x0)]),(875,[]),(0,[(16,0x0)]),(875,[]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x36b36b)]),(0,[(12,0x36b00000036b36b)]),(0,[(11,0x36b00036b36b)]),(0,[(11,0x36b36b36b36b36b)]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(0,[]),(0,[]),(875,[]),(875,[]),(0,[]),(0,[]),(0,[]),(875,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 84, 176, 784, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 84, 176, 784, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 84, 176, 784, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN36.H4 := by
  intro m hm
  change m ∈ ([3328, 2368, 3104, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified2368
  · exact verified3104
  · exact verified1312

end E19StarGroup63ebc44e0c6dN40

private theorem E19StarGroup63ebc44e0c6dN36.checked : E19StarGroup63ebc44e0c6dN30.H2 := E19StarGroup63ebc44e0c6dN36.main E19StarGroup63ebc44e0c6dN37.checked E19StarGroup63ebc44e0c6dN38.checked E19StarGroup63ebc44e0c6dN39.checked E19StarGroup63ebc44e0c6dN40.checked

namespace E19StarGroup63ebc44e0c6dN41

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
finish [(17983885025664,[(12,0xc803e102aa00f4109a015cc01e480b208890244440e210f00c2)]),(22885201126657,[(15,0x6401290194406a0834a006481522039040c810628151204884044092104b048a)]),(38269234173058,[(18,0x31011808ca803510268113404898024a022408920218a044481a208d084b8410c120a024100c7)]),(41820427033604,[(11,0x6401f10058406c201d400e9005220b9101c822e40430823)]),(38553030347144,[(17,0x19002c4045400a88154083a0134a002411720499015c481e2215102284404120e048f0124)]),(56633977277066,[(8,0xc04152016880b40859101c441a10570122)]),(92585990002955,[(9,0x18807a0415010e4801110c88464409a1805012a)]),(81918348669965,[(7,0x6100e821128089011442262053012c)]),(3597858931219,[(5,0x14804910243002084700c8)]),(1693325641876,[(7,0x61032820b404298044882628010884)]),(10212037435416,[(4,0xc043c900220470887)]),(44065634703775,[(2,0x2204b00c0)]),(79964507281700,[(2,0x220910884)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(875,[]),(875,[]),(0,[(18,0x36b36b36b36b36b00000000000000036b00036b00036b000)]),(0,[(18,0x0)]),(875,[]),(0,[(17,0x0)]),(875,[]),(0,[(13,0x0)]),(875,[]),(0,[(12,0x0)]),(0,[(14,0x0)]),(875,[]),(875,[]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x36b36b)]),(0,[(11,0x36b00000036b36b)]),(0,[(9,0x36b00036b36b)]),(0,[(9,0x36b36b36b36b36b)]),(0,[(9,0x36b36b36b36b36b36b)]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(875,[]),(0,[]),(875,[]),(0,[]),(0,[])],
skip 874,
finish [(65035676526598,[(18,0x3200b808ca8025081681194044a01149016440120808a05444061811082582454108a048f0122)]),(82533495458184,[(17,0x19002c103d400a8815402494004822e4093202b8903c442a204508808241c1086048f0124)]),(3161533559821,[(23,0x6402708078084a804d081a8211402c9804ca0224805220290214808a241312088884c4226209310298601c221209110247)]),(39626468411540,[(15,0x610030413808ca20050416810f40479104c82064085202b8a004421210470123)]),(98050103411605,[(14,0x308098083a1005041a804128079104c821a4053120688864420e10910826)]),(80268045889558,[(12,0xc10350202808f280a9201c501a20850c0384444212209010124)]),(66624292757912,[(7,0x6402e88134044980042122084d0128)]),(38228570288281,[(14,0x304054405a102d041e809540259400c881a240d11048605420b2024100c3)]),(90959086671258,[(2,0x280911025)]),(98602158068896,[(11,0x6102b04055002a0834c02e481320218845c40a2084500c5)]),(10207158928547,[(6,0x2a00b40899800c902e1091082c)]),(79964507248932,[(5,0x190068a0044122104b00c9)]),(88002414519334,[(2,0x28219048a)]),(61753412323755,[(6,0x2880d40868824c409210810425)]),(92089772378156,[(2,0x281011209)]),(20505860682699,[(2,0x2410f1049)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(38553030347144,[(17,0x18800c103d102a804d300b94004822e4093202b8903c442a204508808241c1086048f0124)]),(38916028340491,[(21,0x18807c0445100e8407410aa08150222810540439040c50022405108c88134300a10970826824441082048b012a)]),(41805921564947,[(19,0x6202b08018207a2005081e8119300b91024482e21171046844442112104904808211c091e024700c8)]),(1693325641876,[(16,0xc2066082701094401a082d021e808f30089104c82064085202b8a00c442221090884)]),(107058037797014,[(21,0x18403c1036022e840f4080a023d009a480722019023480aa281314068900c442620850c03844442122024900c0)]),(100205390762391,[(7,0x62026820f24049020c440220810822)]),(82209035399321,[(15,0x6080b0105480ca102d012a804b280191034812e240d11048841c20b2024100c3)]),(38182528538010,[(9,0x18400a40450422501722019040c809e204b024a)]),(24330195520925,[(3,0x4902e21070246)]),(1115920587167,[(4,0xa084c9006204b00c0)]),(45391531017379,[(7,0x5202a811330019402c902e18170425)]),(90166943623206,[(2,0x250051407)]),(101201265974183,[(2,0x250191046)]),(29739473639721,[(3,0x5201a20990485)]),(31032518806700,[(2,0x29005140a)]),(59251794466358,[(2,0x241191049)])] [(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 84, 176, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 84, 176, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 84, 176, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup63ebc44e0c6dN30.H3 := by
  intro m hm
  change m ∈ ([2576] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2576

end E19StarGroup63ebc44e0c6dN41

private theorem E19StarGroup63ebc44e0c6dN30.checked : E19StarGroup63ebc44e0c6dN0.H4 := E19StarGroup63ebc44e0c6dN30.main E19StarGroup63ebc44e0c6dN31.checked E19StarGroup63ebc44e0c6dN36.checked E19StarGroup63ebc44e0c6dN41.checked

private theorem E19StarGroup63ebc44e0c6dN0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := E19StarGroup63ebc44e0c6dN0.main E19StarGroup63ebc44e0c6dN1.checked E19StarGroup63ebc44e0c6dN9.checked E19StarGroup63ebc44e0c6dN17.checked E19StarGroup63ebc44e0c6dN30.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := E19StarGroup63ebc44e0c6dN0.checked
