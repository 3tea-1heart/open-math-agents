import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb99ef16a1efbN0

private def H1 : Prop := ∀ m ∈ [580, 1092, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [772, 770, 648, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [704, 776, 1096, 1160, 1282, 1284, 1288, 1296, 1312, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [584, 832, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([580, 584, 648, 704, 770, 772, 776, 832, 1092, 1096, 1104, 1160, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat).all (fun m => (([580, 1092, 1216] : List Nat).contains m || (([772, 770, 648, 1184] : List Nat).contains m || (([704, 776, 1096, 1160, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat).contains m || ([584, 832, 1104] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([560] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 146, 560] [580, 584, 648, 704, 770, 772, 776, 832, 1092, 1096, 1104, 1160, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344] [112, 0, 0, 33, 0, 0, 0, 0, 0, 0, 8, 8, 8, 120, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb99ef16a1efbN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb99ef16a1efbN1

private def H1 : Prop := ∀ m ∈ [580], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [1092], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([580, 1092, 1216] : List Nat).all (fun m => (([580] : List Nat).contains m || (([1092] : List Nat).contains m || ([1216] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19StarGroupb99ef16a1efbN0.H1 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([580, 1092, 1216] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19StarGroupb99ef16a1efbN1

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb99ef16a1efbN2

private def H1 : Prop := ∀ m ∈ [3328, 1296, 1104, 648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1288, 1160, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [1344, 1216, 776, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [1284, 1096, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([648, 776, 1096, 1104, 1160, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 3328] : List Nat).all (fun m => (([3328, 1296, 1104, 648] : List Nat).contains m || (([1288, 1160, 1282] : List Nat).contains m || (([1344, 1216, 776, 1184] : List Nat).contains m || ([1284, 1096, 1312] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb99ef16a1efbN1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([580] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 560, 580] [648, 776, 1096, 1104, 1160, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 3328] [0, 263, 0, 8, 8, 8, 120, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 417, 1878, 392, 392, 392, 1746, 425, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb99ef16a1efbN2

namespace E19StarGroupb99ef16a1efbN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91451666775426,[(20,0xd0066802308198203c080602328113404798024a0124043140888834411e204d0a0b82854122a04870140)]),(56853181007365,[(18,0x340058802c0415083284154108a020500a22419110b882544086180d0883828241212048100c3)]),(1146825853574,[(24,0xc4046081b02174204a08250232808940229802ca016411920858a0545016220b108c8842c3022180b08858282c091e029700cc)]),(35465082766600,[(14,0x310018207a2055041a804d300290454481e22150a008441c1086048f00c3)]),(9930338935820,[(18,0x3400d8804c20060812900b4106a0435009a411320238a004441a210d10268502c2116048f00c9)]),(73724115425806,[(16,0xd001e101e8803420aa0435010a6001120a88824411e2059088584214141208570142)]),(54856162902931,[(8,0xc082d1002840f280a9010c481221170c0a)]),(28611962901269,[(9,0x1a009a4004c026410712068845c412e0845014c)]),(109700944244886,[(9,0x18104c045d201e500d202584444211a0a070423)]),(71580202846621,[(3,0x6022a880f208c)]),(3720281297311,[(2,0x21085048b)]),(81573192040874,[(2,0x29007048c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(6740462031361,[(21,0x1900cc2056080f020f480ca2035010a804d280190404502a240710848814c302a140b084582154090a029700c0)]),(65063396103554,[(18,0x38013a00cd004610330407808ca2055022680913004940248092281110268505c090e028100c7)]),(109406400849413,[(18,0x340059001c0415201a84154048a0144a01a2095102186034281a1107084a8285c122a029500c0)]),(97037733922056,[(16,0xe00362023040f4401a0134c00a41151207884544092110705018241c1086048f00c3)]),(9414808641804,[(12,0xd0036201304094805a043482264047140288414411e108b0147)]),(96799070990605,[(19,0x7002310038403c0845201a88114206a044501226005202c890444126108b050a82844120e08510148)]),(63883579218706,[(12,0xc0856041701094206a042482164051140b8902c420e110b0425)]),(54787443426195,[(5,0x19004a0464c02e40430c0a)]),(98721479566487,[(2,0x340050424)]),(39823209204250,[(4,0xd000e1002240b0884)]),(38906767315359,[(2,0x380170c03)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(77109205682689,[(21,0x1900cc2056080f020f5004a40650202808540269400c8202280910808814c2816108b048a8214c090a029700c0)]),(57916570615170,[(21,0x1c009d006680230407808ca804d202e84134089a0244c012500920248a044411a204d0c0b8505c120a04870140)]),(48602121542532,[(18,0x3080d8403c104604268411402c9803ca00e4117202389044441e18010a0384214122a08410243)]),(47850921174533,[(18,0x3400b9001c4016100b01054806a1055020e809140289041c442e2095102186034220e091500c0)]),(17883634369800,[(13,0x1c006c4046081e8115300290454480a221508838210c091e029300c3)]),(44599180730636,[(9,0x1c004d00362012a00520238a014420a108b00c9)]),(70689156543501,[(6,0x340054801a1034482221130c03)]),(20938969455118,[(3,0x6800e208f042b)]),(90006175253395,[(4,0xc802604164043104b)]),(55148351361813,[(4,0xc041c481a108f0422)]),(97585328567190,[(4,0xc082480aa280d0888)]),(31513403064473,[(2,0x2a009088c)]),(4552954513946,[(2,0x280931205)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree648 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(66712705586562,[(19,0x700274019a008c101e0232a013440aa104d0226809130049010c501a220d104688134282e04870140)]),(47626360295939,[(18,0x31001820bc08060202a00b4402a102d0412808b40259014450322083102a86014108a049700ca)]),(21673911812741,[(17,0x1a00ac800e0832900d420aa08450122805130018885c4086180d0504824240902029500c3)]),(53057268811016,[(17,0x1c006c80162022a005440aa0835009a600520248903c442a18030a008282c120e084300c3)]),(70410793496845,[(19,0x7002f40178801c201e022e900d4206a0844c00a405912088884c4126140f084582854120e0851014a)]),(38531155499534,[(15,0x6800f20198803c203e080e880340428846440b2181708428282410ae04950142)]),(32453076051089,[(9,0x1900bc0815201e810f300c8600c282e0a0d0424)]),(63637223539603,[(8,0xc40260416840f408c89024422e14090484)]),(59424665501844,[(7,0x7003308015001a043c808e210900c4)]),(40854700036885,[(6,0x2900f4106a0404500a21070847)]),(68055301370774,[(5,0x18403c0825009a10910846)]),(22663067742361,[(2,0x2a009084b)]),(57312316056090,[(2,0x280931205)]),(30108526809503,[(2,0x280551080)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified648 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 648] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 648]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 648]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 648] tree648 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN2.H1 := by
  intro m hm
  change m ∈ ([3328, 1296, 1104, 648] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified1296
  · exact verified1104
  · exact verified648

end E19StarGroupb99ef16a1efbN3

namespace E19StarGroupb99ef16a1efbN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65060192277634,[(19,0x680334011880bc101e023290134409a104d0426809120218a044480e220110268501c212e04870140)]),(74887856720772,[(21,0x1c006d0036401b100d8403c104604268087402ca011cc01e411711078810c300211050842824541082048b00c3)]),(70649454855432,[(18,0x3800d9002c4046081e88154106a0134c00a41151207881242802110705058241c1086048f00c3)]),(17634232742157,[(19,0x7002f10038403c0445201a840d41089804ca00a405912078884c4126140f050a8241c10a2029500c5)]),(3355371248142,[(12,0xd001e4033080f8203a200d010a281710478442c210a0a090142)]),(28467883312019,[(13,0x19004c10260416840f40469405480862409104688124302a14090142)]),(103104461675414,[(14,0x302094807a203d081e804d280690434809628071042844340906028500c6)]),(110864207315097,[(4,0xc041d008250030c0a)]),(66108407506330,[(2,0x320014808)]),(36395830757789,[(2,0x30115042b)]),(109273364009375,[(2,0x282130c03)]),(26650280799014,[(2,0x380011407)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(109178767424642,[(18,0x34019a008c405e080ea00d4409a024480862811120388834409a1407084b82854122a04870140)]),(12463460946435,[(19,0x6200304178100c0405100a840b4104a022d0096601328039014450322083102a82114092e028300ca)]),(101276137329540,[(19,0x7001b400d8403c10460426a00f5003a104500b2600f12088883c300214050842824541082048b00c3)]),(42047894651525,[(20,0xd001640071005820cc0415400684154108a024500a2600b28059042c500622170504824540902029500c3)]),(79445547877640,[(11,0x7001b2005440aa0834822a240f1024850041416084300c3)]),(17634235363597,[(13,0x1c00bc201e022282112808901644126140f084582854120e029500c8)]),(28452852663187,[(15,0x7001710098405c10260416840f280a9040c48122117104b8811c28120a050142)]),(112428041943572,[(12,0xc20051002808f40279040c80ae2109104288144302a10850142)]),(41404455850773,[(7,0x680130107410689034420e180d0422)]),(103102310003606,[(3,0x6402e404b0846)]),(28351846196375,[(2,0x22117024c)]),(36413010626973,[(2,0x2820f0c0b)]),(56497208529311,[(2,0x320190c03)]),(72107451226401,[(2,0x340171048)]),(84904000891686,[(2,0x380011407)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(45269812258176,[(18,0x38013820aa405d102e8413410998044a02e411120208881c421e180d0a0b8420c142e04830143)]),(6738963616257,[(20,0xc8066102b04078107a4065101a821740429402c82022815110b88424302a140b084582154090a029700c0)]),(66712705580418,[(21,0x1c009d0066802320198203c0465102a84134082a0244c012500920218a034441a208d0a0b82854122a04870140)]),(109622628229765,[(20,0xd001640071005820cc0415201a84154108a0244c016410b110b88204301a1107050b824540932028100c3)]),(108347011773830,[(7,0x6800302138089a1024c00209150422)]),(97037423838088,[(17,0x1c006d0056202301154800a2055041a4115202a8a014480a209308838282c120e084300c3)]),(4975068842379,[(14,0x340038407c0815080e810730019400c80862405108c8601422221097014a)]),(42047746317,[(5,0x18403c04444126108b0483)]),(56124918606350,[(5,0x18803c081d021e208f042b)]),(37263993635731,[(5,0x18804c082c482e21170c0a)]),(39823209026970,[(2,0x280931205)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN2.H2 := by
  intro m hm
  change m ∈ ([1288, 1160, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1288
  · exact verified1160
  · exact verified1282

end E19StarGroupb99ef16a1efbN4

namespace E19StarGroupb99ef16a1efbN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(24332606165505,[(19,0x6403308158203c083d2032821740269400c820621011029860542816108b048082154090a029700c0)]),(66710692183426,[(22,0x38013a00cd004610330407808ca404d042680913004940248086220d108888234409a18170a0b82854122a04870140)]),(109629730752005,[(21,0x1a005c800e200b08058082a4035082a82114083a024500a24107110b882544086180d0883828241212048100c3)]),(97037759087496,[(15,0x7001b1011840ac0455081e820d402698014481e221508838282c120e084300c3)]),(13779166535948,[(11,0x70013400d8804a402cc00a4047120288834420a108b0506)]),(35604351791373,[(12,0xe005e200701114206940148212241110498600c21160851014a)]),(54474074102286,[(5,0x18203a0214221608570142)]),(63652255925139,[(14,0x320098204c082d0222808d300b9405480862409108b882342812028500c8)]),(46352526709525,[(5,0x14200a0404420e108f0422)]),(31700720615577,[(3,0x6041e840b2020)]),(39721203491354,[(2,0x2404f0884)]),(106764574935453,[(2,0x3020b0881)]),(110007554244773,[(2,0x340170429)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(110693170298242,[(21,0x1c009d006680230407808ca804d08268113404898024a0124043140688834411a204d0a0b82854122a04870140)]),(21668808918533,[(16,0xd001640070105420aa084501228051110b88254408611070840828241212048100c3)]),(17677475775752,[(22,0x3800da008c80162023040f8108a0835022a8093402690454481e2215102285004220e109305058241c1086048f00c3)]),(20938969356814,[(15,0x640331007840bc203d40326001140c890644412208f102c8442c10ae04950142)]),(72441906496403,[(15,0x7001720098804c1025081e6017280a9010c481221170a0484234140a028500c8)]),(59651484858900,[(14,0x308015001a0425011e804f280a9042482064057140088424282611090142)]),(32460194878229,[(11,0x6100b01074201a0834820e404b140289034420e108f0422)]),(98790232597911,[(8,0xd0015041e600128018a024422e084900c2)]),(66883652530329,[(8,0xc083d4012840b28018a024420e109500c3)]),(89198153093658,[(4,0xa013cc00641031102)]),(27599737735581,[(4,0xc082c808221070246)]),(1659100681630,[(3,0x6040e410f1044)]),(21140635160991,[(2,0x302133005)]),(94146489194788,[(2,0x3080700c9)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5140054424962,[(22,0x38013a00cd0046080f01195009a2055082681134048940248086280d110688234409a1417088b82854122a04870140)]),(74013697741315,[(18,0x31001820bc0806020288054104a022ca00e4053140c8905c41062059102a8441c108a049700ca)]),(71588786637700,[(18,0x3400d8403c10360426a00f5003a104500b2220f102186004220e1087048a821040922018b00c3)]),(83241460073989,[(18,0x340059001c4016020a900d420aa084501228051110b882544086180d0883828241212048100c3)]),(35465081718024,[(13,0x1c006c80162022a005440aa0835009a240f0a008282c120e084300c3)]),(11807589211018,[(13,0x1c005d001e041b01054102a0445008a5007202b8a024482a14030840)]),(97444455231756,[(6,0x3041948059011c500a24050426)]),(26430325764365,[(11,0x6200708074806a0844a00a405912088824c281e0851014a)]),(47327248521742,[(7,0x64033080f4401a0214210a0a090142)]),(13059840580114,[(2,0x3020b4809)]),(46060069356435,[(8,0xc802620128119280a9010c481218150142)]),(23812536154901,[(6,0x380098402a0404301a110d0422)]),(32733428233110,[(2,0x2804d0142)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(94701349294593,[(18,0x32019840ac101e041e880d410ca0215009a500320818a0544202108b048082154090a029700c0)]),(40317984062850,[(21,0x1c009d0066802310198203c0465402688154109a044d0122805330049010c501a240d104682854122a04870140)]),(66114850702212,[(18,0x3400d8403c10360426a007402c9803ca02e4117208389044441e18010842824541082048700c3)]),(92033258128901,[(16,0xd0016400710058082a202501222215104a8810c301211070504824240902029500c3)]),(79445371749256,[(18,0x3800d9002c4045041a8107402694054822e4057140289014442a20490883842541416084300c3)]),(79817912557836,[(6,0x3400d8804a803480a2210500c9)]),(42045125645,[(4,0xc201ca02240451049)]),(73715527588366,[(8,0xc203e080ea01930008823c40b2110b042b)]),(19665348363155,[(6,0x3800b408c9010c422e18010502)]),(41853140384276,[(2,0x30119280a)]),(72637721262869,[(7,0x6100b0107408090434412e108f0422)]),(85338254488470,[(5,0x18104a0404809620850888)]),(14107094429849,[(2,0x2820f0c08)]),(9174488143262,[(2,0x302071024)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN2.H3 := by
  intro m hm
  change m ∈ ([1344, 1216, 776, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1344
  · exact verified1216
  · exact verified776
  · exact verified1184

end E19StarGroupb99ef16a1efbN5

namespace E19StarGroupb99ef16a1efbN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(85905257320961,[(20,0xc803e102b04078107a4065101a821740269400c820628151080860542816108b048082154090a029700c0)]),(49120519536002,[(22,0x38013a00cd0046080f01194808a205508268211408998024a0124043140688834409a1417084882854122a04870140)]),(100833646118405,[(17,0x1a002c800e200b01054806a1055042280511404890644086180d0883828241212048100c3)]),(29182174546694,[(12,0xd0006401702174204a046500926001208c884643022084500cc)]),(97037733922056,[(15,0x7001b10118207a2055009a6005208a8903c442a204908838282c1086028b00c3)]),(63819914550670,[(8,0xc401e101f0209300088824421a20590885)]),(57772322478352,[(5,0x18809a040c80aa180500c1)]),(19815796478741,[(12,0xe0026100b01074080904348096240d110c8841c301a108f0422)]),(37148828411031,[(2,0x3200b2021)]),(58081217740953,[(5,0x1810790104420e11190507)]),(38723697399194,[(4,0xc2005082650171205)]),(82885084942751,[(2,0x302131204)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(41924791679489,[(18,0x3800f900cc2056080e90194042a0134a006410310808814c2816108b050a82154090a029700c0)]),(66091765240708,[(21,0x1c006d0036100f04118109a801d08228213402c9803c822e2411110786004280a110708428284c1082048b00c3)]),(21668808918533,[(19,0x6800b20038802a800d201a84154108a024500a22815110b8840c412a20430c068441c1412048100c3)]),(61853386998664,[(14,0x31011840ac0455400a820d402698014481e20490a008441c141608430249)]),(5813516481549,[(17,0x1c00bc400e100e900d4206a0844a0224109202c89044442a211310498600c2806108b042c)]),(47327248521742,[(7,0x6800f10078203a0214c002208f0142)]),(29734776119568,[(14,0x3040d8086a405508328217404b98024a012405514058601428320a0f00c1)]),(107480299387412,[(7,0x540064103202b8a004302a11090142)]),(85384920961813,[(8,0xe0026020e8401140289034442e108f014c)]),(54739856827543,[(2,0x24043024c)]),(29453289276568,[(2,0x301171043)]),(86125195657369,[(8,0xc083d4012500320208a02448122107104b)]),(22232096728474,[(2,0x280931205)]),(20557056420255,[(5,0x1900cc084d012a40431025)]),(72195367836321,[(2,0x30217480a)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(77109164298753,[(22,0x32019840ac101e041e90194406a085d010a804d28019040c502a21011029860542816108b048082154090a029700c0)]),(40324425465218,[(18,0x38013a008c101e023288154089a023ca0124043140688834411a204d0a0382854122a04870140)]),(30941216021380,[(14,0x3400d8403c10360426805930079045c808e220f0c0084214122a08410245)]),(92037553096197,[(17,0x1a002c800e200b01054806a084501228051110b8841c4086180d0883828241212048100c3)]),(53429633523980,[(13,0x18804a402d042a6005208990144500a21050a058422c141a084d00c9)]),(38539743009294,[(14,0x320198803c203e080e88034086a0214c002281910428442c210a08570142)]),(37263993537427,[(8,0xc802e1017020b4102a04648086208d0c0a)]),(50052372501269,[(7,0x70013010720868841c301a108f0422)]),(45944896267415,[(2,0x301053000)]),(5311099437209,[(7,0x70017020f402590104412e111900c3)]),(70473066698142,[(2,0x2410f1044)]),(37762158532900,[(2,0x290191048)]),(21655300969128,[(2,0x380153001)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 580, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 580, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 580, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN2.H4 := by
  intro m hm
  change m ∈ ([1284, 1096, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1284
  · exact verified1096
  · exact verified1312

end E19StarGroupb99ef16a1efbN6

private theorem E19StarGroupb99ef16a1efbN2.checked : E19StarGroupb99ef16a1efbN1.H1 := E19StarGroupb99ef16a1efbN2.main E19StarGroupb99ef16a1efbN3.checked E19StarGroupb99ef16a1efbN4.checked E19StarGroupb99ef16a1efbN5.checked E19StarGroupb99ef16a1efbN6.checked

namespace E19StarGroupb99ef16a1efbN7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
finish [(82569172157827,[(23,0x7000340158800c08250416804b300994054821a409320288a06448322083102c88154300e1107050282414108a028900ca)]),(702691841028,[(21,0x1a006c803e100f040d8109a801d04268059300b9405ca00e411720438903c411e180508428284c122a08410143)]),(94232272995845,[(18,0x3400b9001c4016100b010540839041c81022215104a8810c301211070504824240902029500c3)]),(48982057659142,[(16,0xd0006082702178089a0825008a501124058a05442321811084782114091e029700cc)]),(81919323265928,[(19,0x7001b20058808c2056082302115002a041d009a4817204a9015c480a22151024844042102084300c3)]),(5760257428362,[(10,0x3800b8809c04150222500520409015c5012220d1084)]),(35837447446796,[(6,0x30809500690144420a048f014b)]),(44022510236685,[(2,0x248051049)]),(48808848851859,[(2,0x28119300b)]),(39654117128724,[(6,0x30119500198044482221090500)]),(85337717617046,[(2,0x3800f0241)]),(17787637735708,[(2,0x260050244)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 270,
finish [(71039079582596,[(20,0xc8036201b08078206c084e021a8213402ca011cc01e411711078810c300210850509824541082049100c3)]),(13747271081483,[(21,0x1c003d000e101f02054804a101d042a50092401904445002240b120288864300a140908888425c1082048b00c2)]),(44565391450380,[(18,0x38009a006c402610130409420ca08349022409120238a034480a220d0a058422c141a0901014b)]),(17631279657997,[(18,0x38017a002c400e100f04174801a103504226013280890214412620530c018503c140e0911014a)]),(3355371248142,[(13,0x1a003c8066080e900b402990434502e2415104788164221608570142)]),(31216662315923,[(8,0xc802e4013020b42079020c8086208d0a04)]),(23114603968789,[(9,0x18083a400500824805140b890344096140f014c)]),(32735046414742,[(10,0x32017808ba403c900e408d20258821422220a070241)]),(109214939840665,[(7,0x6020e840b40209400c8082181500c3)]),(19929992609178,[(5,0x19000a013ca02e40830483)]),(2310970296733,[(2,0x24085042b)]),(19418043790904,[(2,0x26009088b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(111811574138373,[(20,0xd002e400708058082a4035082a810740289041c81022095102186034220e10950504824240902029500c3)]),(92953932843782,[(18,0x340019005c085d0812804530009404490162119104786044281a091504228123c051e019900c5)]),(76129018383242,[(17,0x1c005d001e041b01054805a0114c012500520839020480ae2809108488214409214030840)]),(53361585135884,[(15,0x70013400d8804c20260812900b240090244808e240510828823c2816108b0147)]),(96799068369933,[(14,0x310038403a103502226013280892014808a240f0c018503c21160a110483)]),(82520208448014,[(13,0x18803c101d2016600120868905440b2180b088584214142e0857024a)]),(71681898077329,[(9,0x1900bc08149022409120248442c109a048700c3)]),(83993238274963,[(11,0x7001310158205c10260416811940248905c422e0a050484)]),(4699534538900,[(9,0x1c00cc40560212280312018600c2212028500c4)]),(19805602363669,[(8,0xe003608130107408092014502e204b0482)]),(94307729551766,[(8,0xe003e081b0117408094054501a0a070241)]),(30051352547481,[(4,0xc10150816280900c3)]),(26477722722593,[(3,0x70016810f042c)]),(76831656024871,[(2,0x301150427)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(94236566914565,[(20,0xd002e400710058402c0415201a82114083a0144c016500b208390204442e20430c06828241212048100c3)]),(22585188666118,[(20,0xd0006401702174104a042d0092600128089202c502a21190c0885034122a084502478122c052e019900c5)]),(58536782007178,[(21,0x1c005d001e041b01054805a082d040a8111402298024a00a410720439015c50122109104288124280610810240)]),(53429633523980,[(19,0x7001310098404c1025201682154023980449002409120288885c420a140b084582834121a084d014b)]),(9110065591309,[(12,0xe005e20070807820b9400c5022209310298600c140e0911014a)]),(38539743009294,[(15,0x6800f20198407c101d00a6600120868a064410a205908858421410ae04950142)]),(52824520107152,[(8,0xc1066022a8103240490154300a084500c1)]),(13624476763027,[(2,0x320092021)]),(621496646164,[(7,0x700330119202388844412211090500)]),(46204350314773,[(6,0x3200d808392014411a204d014c)]),(24039944368534,[(5,0x18104a0824900e408d0888)]),(109214850199705,[(2,0x3800b00c3)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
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
skip 424,
skip 1885]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN1.H2 := by
  intro m hm
  change m ∈ ([1092] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1092

end E19StarGroupb99ef16a1efbN7

namespace E19StarGroupb99ef16a1efbN8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(2204959810817,[(14,0x30407410b9800ca006481520819010c502a24090a0382854122a0485014b)]),(106873843917445,[(17,0x1a002c800e0832841541089802ca016410b110b88854220e0a17048a822040932028100c3)]),(58525539703690,[(7,0x70016840b40858a02442120a0d024a)]),(11030387466508,[(7,0x502264801140689014420a140b0889)]),(53925895252494,[(13,0x18803c203d081e810f3000904344832220908868225c10ae04950142)]),(55184604584464,[(8,0xc4036100a8215202a8a02c2826084500c1)]),(1325486727441,[(6,0x2840f280b920448122084d00c5)]),(40006373704595,[(9,0x1c005a103c482e21170a0482424111a028900c8)]),(50342121055383,[(2,0x221170424)]),(30599768813721,[(2,0x3020f00c3)])] [(0,[(19,0x0)]),(0,[(21,0x28f000000000180000000000000000000000000000000000000000000)]),(0,[(21,0x28f28f000180180000000000000000000000000000000000000000000)]),(0,[(22,0x18018018018018018018000000000010f00000000000000000000010f00000010f)]),(0,[(19,0x28f00028f28f18018018000000000000000000010f000000000000000)]),(0,[(18,0x18018018018018018000000010f00000010f10f00000010f00010f)]),(0,[(20,0x18018018018018018000000010f10f00000010f10f00000010f00000010f)]),(271,[]),(0,[(17,0x18018018018018018000000010f10f00010f10f00000000010f)]),(0,[(18,0x18018018018018018000000010f10f00000010f10f00010f00010f)]),(271,[]),(0,[(13,0x10f10f10f18018018000010f10f10f00010f10f)]),(271,[]),(0,[(14,0x18018018018018018010f00010f10f00000010f10f)]),(0,[(14,0x18018018018018018000010f10f10f10f00010f10f)]),(271,[]),(271,[]),(271,[]),(0,[(10,0x10f10f10f18018018000010f10f10f)]),(271,[]),(271,[]),(271,[]),(271,[]),(271,[]),(0,[(6,0x10f10f10f180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(271,[]),(271,[]),(271,[]),(271,[])],
finish [(45308308391429,[(19,0x6800b20038082a1055042280512805902044832221710218441c21020a090484822040902029700c3)]),(26433479363334,[(20,0xe004e8003200b8409c085d08128209402298004a022480b140a88464281a108f048a82114091e029700c5)]),(32150343135369,[(19,0x7001f20018407c043d022260012405904548116404914018810422220a0304818125c092a029900c8)]),(21153420217226,[(16,0xe002e800f020d8082a10550416811128029041c81024057110688424409214030840)]),(98991317688588,[(16,0xc402e0812820d40899200481224047140689014441a210510238502c2226108b0506)]),(62720402823694,[(14,0x310078407c101d00a660012807890644412210d08858225c10ae04950142)]),(26985996854416,[(6,0x3040d808aa045c8112084500c1)]),(48802423735187,[(11,0x7001310158205a102502324043120b850541212088100c8)]),(3576392202772,[(7,0x6202b0403402790424820624030441)]),(19266049184533,[(2,0x241070422)]),(102105266794902,[(3,0x6041224130888)]),(30050012999833,[(2,0x3020f044a)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(90422669544330,[(19,0x7001740074105a081500ae8045300494014820e4081202b8a03c441a208510248500c21020a0d024a)]),(11030286803212,[(13,0x1420ca08349022409120238a034480a220d0a058442c21160a0d0480)]),(1156347894286,[(17,0x1a003c8066200f080f820390434502e241511048823c40b2110b048b8225c10ae04950142)]),(30110708237203,[(17,0x1c005c80262013080b8204a103cc02e4043120488234409214150a04844441212028900c8)]),(102004950047638,[(13,0x14207a0825009a480720468904c410a1403088884244108e04830142)]),(85526132434071,[(15,0x6800a84054103a0264c002500320829010c501228050a0a82124050e019900c2)]),(109723803832473,[(14,0x3800b8107a102d012e804b28019205448122209104a881542832089500c3)]),(67207918966170,[(5,0x14048a0144a02e0a050483)]),(89136437567772,[(4,0xa0234221e0a1700c3)]),(36942364363165,[(2,0x2840d208c)]),(55357981918371,[(4,0xc800c80821091044b)]),(100743558994212,[(2,0x282050444)]),(11354494435630,[(2,0x260170443)]),(100618673994061,[(2,0x248051027)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(103546302774658,[(18,0x38013a008c101d08268113404798024a012408920248a044411a204d0a0b82854122a088f0140)]),(106674801645061,[(15,0x6800b2003420aa0144a01a408b104a8810c281a11070840828241212088100c0)]),(73929978350474,[(15,0x700174007420aa0114a00a410720409015c5012210910428812428061081024a)]),(55010852577548,[(12,0xc402d0226480120489011c480a210510478502c2226108b0147)]),(53932907698702,[(13,0x1900cc401e101e6001208689054411e110b050b8225c10a604950142)]),(71694229854481,[(19,0x6202b04134207a043d010e8049300c9405c9022410b2048901244232110b044b821340926028700c5)]),(63093296601874,[(11,0x50116805328058a05c480e210b0a078442c142e09090425)]),(82893710394259,[(5,0x1c005c202e0416240900c8)]),(47303597265685,[(2,0x2108f0422)]),(30601108361369,[(4,0x9800c5012109500c3)]),(36535945433503,[(2,0x209170242)]),(90596036412579,[(2,0x24817102c)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(90440742774017,[(16,0xc8026080e82174042a0134a006481520818840440921407084582854122a0485014b)]),(89323157882373,[(18,0x340059001a0845020e805130059402c820e4081110b8810c281a10810504824241102048100c3)]),(55238247123850,[(16,0xe002e800e820b4102a0445008a500520839015c501e210910428500c21020a0d0240)]),(55078900965644,[(15,0x5042a81134023980449002409120288885c420a140b08898422c141a090d0426)]),(41829677701646,[(14,0x340078803c203d010a6001280788434411e205908858221410ae04850142)]),(48802408006547,[(11,0x62013080b8204a0465011a4043104b82424111a028900c8)]),(3370233641492,[(4,0xe000d010a22110440)]),(45654334542613,[(5,0x140489041c500a0845014c)]),(22840196739990,[(2,0x2280d0888)]),(50342943007895,[(3,0x45012084900c2)]),(109764606013593,[(6,0x3800b81079025c5012029700c3)]),(106727820402972,[(2,0x2481100c3)]),(94022249158953,[(3,0x50086480f104c)]),(74460155773866,[(2,0x250071046)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN1.H3 := by
  intro m hm
  change m ∈ ([1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1216

end E19StarGroupb99ef16a1efbN8

private theorem E19StarGroupb99ef16a1efbN1.checked : E19StarGroupb99ef16a1efbN0.H1 := E19StarGroupb99ef16a1efbN1.main E19StarGroupb99ef16a1efbN2.checked E19StarGroupb99ef16a1efbN7.checked E19StarGroupb99ef16a1efbN8.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb99ef16a1efbN9

private def H1 : Prop := ∀ m ∈ [772], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([772, 770, 648, 1184] : List Nat).all (fun m => (([772] : List Nat).contains m || (([770] : List Nat).contains m || (([648] : List Nat).contains m || ([1184] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb99ef16a1efbN0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([772, 770, 648, 1184] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb99ef16a1efbN9

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb99ef16a1efbN10

private def H1 : Prop := ∀ m ∈ [3136, 1288, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 772] ++ [m])

private def H2 : Prop := ∀ m ∈ [1096, 1092], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 772] ++ [m])

private def H3 : Prop := ∀ m ∈ [1216, 1104, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 772] ++ [m])

private def H4 : Prop := ∀ m ∈ [1344, 1160, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 772] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1092, 1096, 1104, 1160, 1184, 1216, 1288, 1296, 1312, 1344, 3136] : List Nat).all (fun m => (([3136, 1288, 1312] : List Nat).contains m || (([1096, 1092] : List Nat).contains m || (([1216, 1104, 1184] : List Nat).contains m || ([1344, 1160, 1296] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb99ef16a1efbN9.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([772] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 560, 772] [1092, 1096, 1104, 1160, 1184, 1216, 1288, 1296, 1312, 1344, 3136] [8, 8, 8, 120, 0, 0, 0, 41, 0, 0, 0, 169, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 392, 392, 392, 0, 425, 1796] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb99ef16a1efbN10

namespace E19StarGroupb99ef16a1efbN11

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(45821934845314,[(23,0x6803340118203c08060232a00d480ba104d0226809120829010c5022220d108288134302e1407050a82454111e08430140)]),(106365588147082,[(27,0x6800f10038106c04154016a0054805a1055041682054088a0215008a500520839015c5012220d110288424409220450c018500c210204950142)]),(72053282808076,[(18,0x340099004c4026081302175006a402d042a4801208990144480a221710828502c21160a0d00c9)]),(67118439471630,[(14,0x34007900cc401e080e841540428882440b2180b088584214110a08570142)]),(97135951352597,[(9,0x18083a08350202480512018815c301a0845014c)]),(38334199772054,[(17,0x18808c1036022e840f402694044a01a480714068904c2222108d050382404108e04830142)]),(3071259803801,[(11,0x6082b020f5004a102d0096500320208a024302a111900c3)]),(62810947675546,[(8,0xc804d040a809140289405c48161109044a)]),(68239683704222,[(2,0x2808d2409)]),(101954739802527,[(3,0x6403281150242)]),(56162290768161,[(4,0xa082c121e085900c7)]),(5334518596899,[(2,0x320030482)]),(29151029565737,[(2,0x2204300cc)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 772, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 772, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64463841055233,[(20,0xc8066102b04078107a4065101a82174042a0134a006481520818a05440a61815044a82154090a029700cc)]),(61761657392514,[(22,0x38013a00cd0046080f01194809a20550826809140299041480862811120388834409a1407050a82454111e04870147)]),(73788345062276,[(18,0x3800d8806c201e04268087402394014822e220f102186004280a09150440821040916029300c3)]),(10585855197452,[(21,0x1a006c402e083301094805a2005042a820d24009044c80a2280d1202888343002140b08858422c141a084100c9)]),(5752491645454,[(13,0x1900cc203d010a804f28058906440b21415088584214110a028500c7)]),(31216662315923,[(9,0x19005c80262013080b8105a103c808624090484)]),(99805918698390,[(10,0x30209420194034900e110d084682404108e048300c6)]),(108665184059545,[(8,0xe002e020e840b280192044302a10970507)]),(62809872623002,[(5,0x19000a404504220a130483)]),(40793877268893,[(2,0x380050881)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 772, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 772, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(76009652670977,[(20,0xc803e102b04078107a4065101a82174042a0134a006481920818840440a618150a058422c10aa0485014b)]),(89872914744837,[(19,0x6800b20038802c0415042281074048a014480a62809110b8810c301a140d088382824121208890240)]),(53588979682186,[(18,0x3800ba003c0836020a900b4407a0444a00a4107202b8a024440a210910228500c210204810142)]),(55078900965644,[(18,0x3400d8804c10252016821540239200482264051110b88414408e140b084582834121a084d00c9)]),(40730168465934,[(12,0xd001e200f080f8203a200ca016281910868442c112e08570142)]),(3346824077584,[(11,0x7001b040d808aa040ca0124805140a8883c300a0a0f00c1)]),(40012772705171,[(6,0x3020b408c82424110208470146)]),(1721041697300,[(8,0xe000e1002810920819015c441611090440)]),(50602122253077,[(3,0x7001301070422)]),(20641081504662,[(8,0xe005e0413011728069201c222209010142)]),(108665094418585,[(2,0x3020f00c3)]),(62809872612762,[(3,0x64027080100ca)]),(2585773016227,[(2,0x29015044b)]),(110295981468454,[(2,0x2880900ca)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 772, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 772, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN10.H1 := by
  intro m hm
  change m ∈ ([3136, 1288, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3136
  · exact verified1288
  · exact verified1312

end E19StarGroupb99ef16a1efbN11

namespace E19StarGroupb99ef16a1efbN12

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(36971215001868,[(20,0xd003620170419500aa803520168419410a920448226405112028885c420a140b08458223c108e048f00c9)]),(31010236040083,[(17,0x19005c8026202b10098404c082d081e821920218a004482e21170c04850541102028900c6)]),(94582587298581,[(20,0xe0026801308058204c041d201e820d4040a0104900a411320869014c500a2403108386034211e0a190422)]),(99803779838870,[(23,0x6802b0807820bc10360412900f4207a0825009a500d2403904045026280d1209884042806111108468281c108e04830142)]),(31997784244637,[(9,0x1c002c04548082220b088182244110a048d0142)]),(49178181458335,[(19,0x7002f4019900cc403e083302138080a105504268085402a8882c4096180708428284c10a2028500c2)]),(20977918679329,[(6,0x3800b4045a0124282a1115044c)]),(49066512455972,[(7,0x6042aa009280788854142a0889014a)]),(110295467658022,[(4,0xc80261006220f088a)]),(20756529470247,[(7,0x6101f01155004a020d009250150885)]),(27145806594345,[(9,0x18080a4014a022480f208588124280a089900c5)]),(63430713312042,[(7,0x6401f0811500692064409e18190886)]),(41996366794162,[(4,0xe00364012500f0249)]),(57976066708275,[(3,0x4409e18050245)]),(28897438867637,[(2,0x3200d2081)]),(3902410003001,[(2,0x32017480a)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 772, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 772, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(110546035002118,[(20,0xe004e8003200b8409c085d0812820940249404490164119140a884643022140d048a82114091e029700c5)]),(88773402102666,[(23,0x7001740078106c04154016a0054805a082d040a8111402294014820e4057140488834440a2109102488114280610810142)]),(10480631652620,[(20,0xe0026801320098804c20260812a00d4805a085490024113202889014442e21050a058422c141a029700c9)]),(2069269361677,[(11,0x6200704175006a400d081a50032022890444426108b0483)]),(41806297676053,[(14,0x3100d8406c1026020e900f4080a0104900a2805120186034211e0a050426)]),(99906246685078,[(17,0x1c007d0056081b0209808ba403d04128101402694034900e280d120984444140e04830142)]),(55888536252569,[(7,0x6020ea009420588824302a11190507)]),(21028432339482,[(13,0x19009c405e1002a00b42099013c440a204b08848284c1212049300ca)]),(6667082868126,[(5,0x150029204c4092110f0425)]),(86011820988831,[(7,0x6201f041920218882c409618070428)]),(68533050086816,[(2,0x320154085)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 772, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 772, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN10.H2 := by
  intro m hm
  change m ∈ ([1096, 1092] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1096
  · exact verified1092

end E19StarGroupb99ef16a1efbN12

namespace E19StarGroupb99ef16a1efbN13

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91558296694921,[(20,0xc8006101f040f8107c043d022280972405904548092280312098810428260a0304818125c092a029900c8)]),(53589013236618,[(25,0x1c005d001e041b01055005a8015082a820b4102a0445010a804528029041c80ae28091106888144212204910228500c210204950142)]),(36868885553420,[(16,0xd00264013100b8204a803508328215240090144480a221710828444c21160a0d00c9)]),(23137974262286,[(19,0x6800f20198803c205e101f0407500ca083d011e410d140c89064441220590a0a8442c112e08570142)]),(81244442952595,[(14,0x3800b880ac40261017020b4207a0444808624091088842341212088100c8)]),(33009919365909,[(11,0x7001308058204c041d0202804124028900c420e108f0422)]),(103102169265046,[(14,0x340158403c08254026840f4104a0134a01a1111050382404108e04830142)]),(64684629274777,[(10,0x3800b8802c041d00965003120484464112a085500c3)]),(89198153094554,[(4,0xc804d0122804f280b)]),(85831869748638,[(2,0x222090487)]),(22789902602655,[(2,0x3100f0242)]),(6943261005216,[(2,0x380150509)]),(49719960144586,[(2,0x304072806)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 772, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 772, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(18404658219914,[(21,0x1c005d001e041b01055005a402d082a811128029041c80ae28091202888344212204910228500c210204950242)]),(45665003741452,[(16,0xe0026801320098804c20260812a00524009044c80a224051102884142816108b00c9)]),(23137974360590,[(17,0x1a003c8066200f08178407c101d011e410d11048816430161415088584214112e08570147)]),(59398215209749,[(19,0x7001340098402c1026020e900f4080a02050082480520869014c500a240310838423c112208450148)]),(99784310174614,[(18,0x340158403c10360412900f4207a012ca02a500d240390154501a1111084682404108e04830142)]),(76731305862295,[(13,0x18105c04152026840540879010c501224150c09822641092049500c2)]),(29486178500761,[(13,0x1c005c04154012840b40209400c441221070c0a850642232029700c3)]),(3547932167578,[(12,0xc804e2002a00b4808a0245009e501712058812c112a049500ca)]),(31964498250141,[(5,0x1c00a8901c441611030482)]),(75566460524959,[(8,0xc8066201f0213420aa0455010a48031025)]),(33348677997984,[(2,0x31005140b)]),(64958383790369,[(6,0x310095002a022c282a0919042c)]),(11906481019815,[(2,0x3200d0485)]),(29148882084137,[(2,0x220430485)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 772, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 772, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(93601837666817,[(17,0x19007c2056080f020f5006a20350432808540269400c9032410310808422c10aa0485014b)]),(65015341695876,[(17,0x18806c201e081b02135003a0164a00a410712088883c30020915044082104090e029300c3)]),(80819811638152,[(24,0xe0036802b20058808c10460422a005440aa0835020e804d280a9205c80ae280312028885440921101084a8282c1106084300c9)]),(100341504815241,[(19,0x64003080f8087a200d042a8111402a9202c822a404914018904c4082181505018240c092a029700c8)]),(812455103370,[(15,0x7001740078809c04154016808520839015c5012220d110288424409204950142)]),(81467179999500,[(5,0x1a0068885c420a108b0447)]),(19671791797139,[(4,0xe002c422218010484)]),(76971325635349,[(7,0x68013010740408900c301a108f0482)]),(82039719605142,[(5,0x18403a0214222204830142)]),(15157495741591,[(4,0xc041501320a090428)]),(11908069601433,[(4,0xa083c420e18150507)]),(62809871039898,[(2,0x30109280b)]),(42144812963232,[(2,0x3010b0443)]),(98615085400874,[(2,0x2880d1107)]),(96982981949773,[(2,0x340174406)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 772, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 772, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN10.H3 := by
  intro m hm
  change m ∈ ([1216, 1104, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1216
  · exact verified1104
  · exact verified1184

end E19StarGroupb99ef16a1efbN13

namespace E19StarGroupb99ef16a1efbN14

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23233094537729,[(18,0x3200f840ac101e041e9019410ba0134a006481920818840440a618150a058422c10aa0485014b)]),(36868910719244,[(16,0xd0026201304094805a083490024113202889014441a21050a058422c141a091300c9)]),(45677971118606,[(17,0x1900cc401e100f04074107a0214a016241511048843440b2141508858221410ae04950142)]),(29734775970064,[(19,0x7001b40098809c1036022a84194081a025ca0124805208490154483222150c028504c141e049500c1)]),(63652273161107,[(19,0x7001340099005c40561017020b4204a04450092411120218905c42220911048482204051a028900c8)]),(68194308231957,[(10,0x38009a004c041d041a810140209014c4096108f0422)]),(99906848342934,[(13,0x1808ba403d081e804d280884244140e090104468211c0906028500c6)]),(107036536513943,[(2,0x24043024a)]),(27852331888793,[(5,0x18107c04150116804b1104)]),(21028430757274,[(3,0x440960a1300ca)]),(111162621446557,[(6,0x38005810592014808211030502)]),(86011821232543,[(4,0xa1025010a204b048b)]),(45443305903520,[(3,0x5080a804d0887)]),(3385732634913,[(2,0x34017088a)]),(84800640358692,[(2,0x32009050a)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 772, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 772, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108629011611010,[(21,0x1c009d0066802304075006a20550122805320829010c50222407110688414409a1407050a82454111e04870140)]),(10801310700035,[(19,0x6200304178100c0405401688054205a08250116410d20288a064482e20550a0b82114092e028300ca)]),(100131530130308,[(21,0x1c006c4036100f04118109a803d400e8411402c9041c4822220f0c0085044122a088104208122c090e029300c3)]),(3563031900297,[(17,0x1c007c8006101f010f404b9202c82224049120988104302a141305018240c092a029900c8)]),(35996843969418,[(22,0x3800ba003c0836020aa00b5002a082d040a8057402294014820e4057140488834440a204910228603c2102090f024a)]),(10497514733836,[(17,0x1a004c402e083302095006a200508328215240089014442e21050c008422c111e084100c9)]),(28605506806929,[(14,0x32019900bc40550826821740249405c901a241305068225c109a028500c5)]),(28452852433811,[(2,0x3080b1088)]),(41806012453653,[(3,0x6100a820d0847)]),(11842794566550,[(6,0x320178403940344202108d0503)]),(89198153262490,[(5,0x19009c0425100e8091280b)]),(40811057138077,[(2,0x301150442)]),(55362272429219,[(2,0x2500b044b)]),(84904000170790,[(2,0x304032805)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 772, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 772, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5640950436353,[(20,0xc803e102b04078107a4065101a808540269400c9032410112038842440a618150a058422c10aa0485014b)]),(63414129284482,[(18,0x38013a00cd0046080f0119440aa104d022680912082901245022210510268501c111e028100c7)]),(18404657925002,[(11,0x7001740078106c04152016811128029015c50121081024a)]),(54461096763660,[(11,0x6801320098804a402c90024113202889014420a028f00c9)]),(73749569362192,[(19,0x7001b40098809c1036022a9015420ca025ca0124109202a8a014408e18050a0984244141e049500c1)]),(67731802970898,[(21,0x18807c0856041701094809a10350116805328059204480a2240d1205881642816110b04848215c1096028300c4)]),(81244459205523,[(16,0xe0026401710158405c102e041690154204a04650092404314008905c1212088100c8)]),(41806029230869,[(9,0x1a004a04050082480512018841c301a0a0d0422)]),(50327895454614,[(12,0xe005e802b080782069201c501a111108468281c120208470241)]),(75978249357725,[(3,0x5101e11030442)]),(75566460735903,[(2,0x320190503)]),(64958383790369,[(2,0x2808b088a)]),(93295448818979,[(2,0x2500b044b)]),(23505285028647,[(2,0x310054407)]),(19450248201002,[(2,0x3200f0886)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 772, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 772, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 772, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN10.H4 := by
  intro m hm
  change m ∈ ([1344, 1160, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1344
  · exact verified1160
  · exact verified1296

end E19StarGroupb99ef16a1efbN14

private theorem E19StarGroupb99ef16a1efbN10.checked : E19StarGroupb99ef16a1efbN9.H1 := E19StarGroupb99ef16a1efbN10.main E19StarGroupb99ef16a1efbN11.checked E19StarGroupb99ef16a1efbN12.checked E19StarGroupb99ef16a1efbN13.checked E19StarGroupb99ef16a1efbN14.checked

namespace E19StarGroupb99ef16a1efbN15

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 119,
finish [(103544499616898,[(23,0x6802310178203c0465401a90134209a104504268113408894024820a4089140888834420a208d0a0b828540922028100c8)]),(96985347032581,[(22,0x3400b9001c4016100b01054806a105504228107402892024820e408b110b88254301a11070504824241092048100c3)]),(84157839821574,[(16,0xd0006401702174204a0114a022480b140a884643022140d048a82114091e029700c5)]),(88223646288778,[(18,0x3800ba003c0836020aa00b4805a08150222804528029041c810e2809110688424410a14030840)]),(11030328746252,[(16,0xe0026801b10098404c1025401a8419410a920048122240510828502c21160a0d014b)]),(42036737037,[(11,0x7002f08074801a0425009a50112084890443006108b0483)]),(18359275349137,[(9,0x1900bc08154032501712098600c210e084900c5)]),(73120510687252,[(10,0x38019820cc04254006804f1400890442212028500c4)]),(36308477317909,[(2,0x304090c06)]),(97157467615638,[(4,0xe003e041211110241)]),(3368547984798,[(2,0x2a0050487)]),(93718738310048,[(2,0x304150422)]),(87164197153,[(2,0x3800b0423)]),(37458764071586,[(2,0x304190482)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(62793305854852,[(21,0x1c006d0036100f04118109a801d08228059208b89044441e208b0c0085014220e108705098222c1082048b00c3)]),(17854341252613,[(21,0x19001c40154006900d420aa084500a2500d24049042c81162803110b88454412a11070504822541092048100c3)]),(14846782726539,[(11,0x64033080f5003a4025040e50091202860142812109700c2)]),(41919017326860,[(8,0xa1064902240911202884142816108b0447)]),(17639868844301,[(12,0xe005e200708074801a1034a00a480712088600c281e0851014a)]),(29017673171859,[(8,0xe00264017040b2046884442212028d0144)]),(108304883005460,[(11,0x54006808f40279040c50022211108484424141608470142)]),(89085035451157,[(7,0x680124091140b8841c301a108f014c)]),(97157543113622,[(2,0x2280d0a01)]),(50823153932703,[(5,0x140429205c482e18070a04)]),(17679350241569,[(2,0x28091280a)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(73843507612929,[(17,0x19004c101e041ea0094805a021490062815110488404302a108b048a8214c090a029700cc)]),(50939530460546,[(18,0x38013a008a80352026809128049041481122811110688414411a18170a0b82414111e08550140)]),(111715271082499,[(20,0xe0006200308155005a102d0116501320868a05448322415110a88264300e1107048282114092e028300ca)]),(45303796372356,[(14,0x28411402c9401c822e408712088883c411618010a028421c122a048b0143)]),(44208788899333,[(14,0x3400b8402a1055020e805124049022c442e20950c068441c1092048100c3)]),(17854902406026,[(9,0x1c005d001d082a811128028a024421214030840)]),(101723502021003,[(6,0x2900940839200c480a140900c2)]),(70689157067021,[(6,0x310034206a0134482221130445)]),(46768860830222,[(3,0x64032110b0442)]),(38210983311892,[(2,0x2804f1400)]),(53894220911381,[(3,0x502020891014c)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
skip 160,
finish [(109200085148929,[(15,0x6401304074406a0214a006481920818a054441221010c0a8422c122a0485014b)]),(40318017617282,[(19,0x700274011900cc4065401a82134089a0244820a4089140889034420a208d050a82454111e08550140)]),(41578423484931,[(17,0x1c000c4006082e88054105a022d00965007140c8906441061107050282414108a049700ca)]),(1252447523844,[(14,0x3400d8403a801d00b2501728039045c810e240f08438222c1082048b0143)]),(88176377497093,[(13,0x1a002c800d1012821140289202481162215104a86034220e029500c3)]),(80819811638152,[(9,0x18108a8015020e48171202888542202084300c3)]),(262699289482,[(5,0x14088a0114a00a2109024a)]),(57736597047691,[(7,0x5400e8107120c88864300a1111044b)]),(81467121279244,[(3,0x5401a82150845)]),(44646220548365,[(3,0x6100e029500c8)]),(72023549000469,[(2,0x281010847)]),(79550383403926,[(2,0x380170848)]),(67207917551002,[(2,0x210950509)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(110691324804482,[(20,0xe004e802320198203a8035082682134089a0244a012410520448a044441a210510468505c142a088f0140)]),(93573337580035,[(20,0xe0006200304175005a102d0412808b28099043450322417104c8505c220e0a05048282114092e028300ca)]),(17807633319429,[(17,0x1a002c800d082a821140289202481162215104a8441c21020a170484822040902029500c3)]),(53039257422730,[(10,0x3800b5005a0445008a410714048842428061081024a)]),(13756263664011,[(12,0xc203e040a8107204b89014443210970842821040916019700c2)]),(37418607812876,[(6,0x2a00d408992004480a21050a05)]),(108341511887374,[(5,0x18803a010ca01e24190442)]),(18367908569361,[(2,0x280872408)]),(81794232320915,[(4,0xc202c422208410144)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 160,
skip 160,
skip 160,
finish [(91540254401793,[(17,0x19004c101d2032880d410ba0214a0064815208188404302a140b084582854122a0485014b)]),(41971713195394,[(18,0x38013a008a404d0426808f28049041481122811110688414411a1407050a82454111e08550140)]),(6394051396099,[(15,0x6200304174402a08250116804b28038a06441061107050282414108a049700ca)]),(88223646254597,[(15,0x6800b20034083a0144a016480920839022c442e180d0a06828241092048100c3)]),(4995820899718,[(8,0xd0005008a2815110b88464211608550145)]),(98824180302728,[(11,0x7001b0211440aa041c902e4097204a888544126110700c3)]),(59636293634954,[(5,0x1c005a0444501210810240)]),(5111299803531,[(6,0x3080f48048825c300a048b00cb)]),(37972807326222,[(6,0x320198803a04350086110b044b)]),(11547859761172,[(6,0x31015840ca2004442211090142)]),(45104570405653,[(2,0x28101014c)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(20895243068673,[(15,0x640130407480ca0404a0164803110488404302a140b084582854122a0485014b)]),(66710859955586,[(18,0x38013a008c2065202684134109a044d01225009208290224441a210510468605c282e0a150140)]),(41346527003139,[(20,0xe000620030815820ba102d01165013208689054442a20990c0385054220e0a05048282114092e028300ca)]),(55010793857292,[(9,0x1c004d003508328215240090244480a108b0489)]),(8843775822093,[(16,0xe005e200708074206a0434a00a4805120788854421220930a078422c1122085100c8)]),(49517637802510,[(14,0x340079003a403d041e80432805904344412208f0a0a8442c110a0857024a)]),(18359319683345,[(14,0x34015900ba085d010e804924089042c8122241310858600c210e084d00c5)]),(64202028516243,[(4,0xc082d2012241700c8)]),(62696756384533,[(2,0x28041014c)]),(101556115784598,[(3,0x5009a0a070480)]),(111162621446557,[(3,0x4902e40850881)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN9.H2 := by
  intro m hm
  change m ∈ ([770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified770

end E19StarGroupb99ef16a1efbN15

namespace E19StarGroupb99ef16a1efbN16

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree648 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 32,
skip 32,
finish [(58523493917953,[(16,0xc8026201e900d4086a0215009a4085202c89024420220530a0582854110a0859024c)]),(38282671522307,[(16,0xe0006200304175005a2055081682094045a012c81064051120b824141106049700ca)]),(98089969943173,[(16,0xd00564006a0114806a2045082a821140289020480a620430c06828241212048100c3)]),(92398069298189,[(3,0x44426140f0484)]),(28635550849550,[(8,0xc203d010a220910478605c110a0857024a)]),(48037770658707,[(6,0x3020b408c89024302a140900c6)]),(101040652293014,[(4,0xa203d081e14030423)]),(23404052325527,[(5,0x1a005a083c1132084900c2)]),(72924696090016,[(2,0x2a0050429)]),(66607745603873,[(2,0x2220900c7)]),(79792749910308,[(2,0x3080700c9)])] [(0,[(21,0x0)]),(33,[]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000021)]),(0,[(19,0x1a1180180180000000000000000000000000000000021000)]),(0,[(20,0x180180180180180180000000000000000000000000000000021021000021)]),(0,[(20,0x180180180180180180000000000000000000000000000000021021000021)]),(33,[]),(0,[(18,0x180180021180021180021000021000000000000000021021021021)]),(0,[(19,0x180180180180180180000000000000000000000000000021021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(14,0x180021021180180021180021021000000021000000)]),(0,[(14,0x21021180180021180021021000000021000000)]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(33,[]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
skip 7,
skip 7,
skip 7,
skip 119,
finish [(98089969943173,[(19,0x7000b40159001c20160832900d420aa084500a2600320408885c4086180d0504824240902029500c3)]),(82508572379910,[(17,0x1a000c802e042e84094104a01149016408f140a884643022091504228123c052e018f00c5)]),(4715237651469,[(19,0x7002f40058801c201d2006840d410892014810a40451208888544226209310298503c21160907014a)]),(46008366151823,[(17,0x18080a805d202e8103402b9200c811240451408890344406208d10268500c122208450144)]),(23863141721233,[(15,0x6802b20178102a8065201e810f402798064902220990c018421c1092048700c3)]),(74632339817363,[(15,0x6401710098204c082e0216840f408c9805c48122117104b8812428120a050423)]),(71209249556628,[(9,0x1880ac20060212a00340879011c210a0a0100c4)]),(38507097930005,[(7,0x6201301074106a0104500a24170847)]),(103101664080278,[(13,0x1c007c805e082f040d81049201c8096280d12098500c2122048300c2)]),(55841314177177,[(5,0x18802c041c80821815024a)]),(29275362167835,[(4,0xa0444482622070c01)]),(90385843721632,[(2,0x304155002)]),(1736425201953,[(2,0x3800b042c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(18375376929413,[(20,0xd001640071005820ca800d201a84154108a0144c0164081110b8810c301a0a09044a821540902029500c3)]),(35228233210124,[(14,0x3400d5006a402d042a481120479011c480a221710828502c21160a010420)]),(22032281874701,[(15,0x7002f40178403a400d081a8211300289044412618030a078422c11220851014a)]),(49526268632462,[(14,0x320198407a0214c0024817120a88464411e20590c0b84214110a04950142)]),(30445447840659,[(9,0x18404c082d081e821914048905c422e141500c6)]),(91283656053525,[(10,0x2900140209201480a6280512068841c281e108f014c)]),(42079280444310,[(9,0x1c00ba103c900e408d20258a04c501a048300c2)]),(19380104422810,[(5,0x140489013c440a18170509)]),(32547540058525,[(2,0x240410448)]),(45879646575007,[(2,0x280850428)]),(28704610391456,[(2,0x220510a00)]),(1736425365793,[(5,0x14048a0124500a20910a0a)]),(46249013909796,[(3,0x480962091050a)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(48155854787970,[(20,0xe004e802304075006a404d0226809140299802481124049140888834411a204d0c0b8505c120a088f0140)]),(90818711683587,[(19,0x7000340158800c105d4016840b4045a012cc0264051140c88864413220550c0382414092e028300ca)]),(45313411809925,[(10,0x340159001c2015201a841520408810c0902029500c3)]),(92192196070282,[(15,0x7001740074805a0444c01240811404888344212208510248500c21020857024a)]),(75088280983821,[(14,0x310034801a1035021a480512088844c412620530c038503c11160847014a)]),(19633299040782,[(4,0xc806448321085044b)]),(74597980078995,[(6,0x3020b2046890242812084700c8)]),(56099283964693,[(6,0x2804124029014c481a21070847)]),(103529550197654,[(5,0x142079201c2122048300c2)]),(17709236658460,[(8,0xa02349022240511058841421120917042b)]),(72267925641631,[(3,0x5401648030842)]),(28978548774304,[(2,0x2a0050429)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 32,
finish [(23356573783297,[(15,0x64013100f8203a2035021a8099402692064810a2815110488404142a049900cc)]),(38282671522307,[(14,0x380015005a20550416810d4045a012cc0264051140c88154120a049700ca)]),(45304821875333,[(13,0x1a00aa0855012a8055300190204442e20430c04828241212048100c3)]),(82469079079816,[(14,0x3800d8108a8015041a810724019025480922405110a8600c1416084300c3)]),(85315470696716,[(11,0x6801aa00d410aa011c9002405112028885c420a088f0247)]),(44022514430221,[(9,0x1c00bc201cc00a241110498241c1122085100c8)]),(41898409503246,[(7,0x64033080f40429205c110a0857024a)]),(32659242902673,[(2,0x2810f044b)]),(73736561998613,[(2,0x221070422)])] [(0,[(21,0x0)]),(33,[]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180180000000000000000000000000000000021)]),(0,[(17,0x1a1180180180000000000000000000000000000021)]),(0,[(18,0x180180180180180180000000000000000000000000000021021021)]),(0,[(18,0x180180180180180180000000000000000000000000000021021021)]),(33,[]),(0,[(19,0x180180180180180180000000000000000000000000000021021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(12,0x180180021180021180021000000000000000)]),(0,[(12,0x180021021180180021180021000021000000)]),(0,[(12,0x21021180180021180021000021000000)]),(0,[(11,0x180180180180180180000000000000000)]),(33,[]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
finish [(49116274513282,[(21,0x1c009d0046203308198203a8035082682134048a014cc012408920218a044441a208d10268505c111e028100c7)]),(91059229655555,[(18,0x380018800a802d081682094045a012cc0264051140c8826440aa1417048282144092e028300ca)]),(17825621090949,[(14,0x340059001a10550422805130018900c442e2043050b824540932028100c3)]),(90405489675146,[(16,0xe002e800ea0094105a044481024057140488834410a20490a0184204141a090f024a)]),(24237504240142,[(12,0xc8066101ea019240b890644412208f102c8225c10ae04950142)]),(85435842978961,[(16,0xc805e040a840f4102a043d010e8049300c920448122108705028225c109a028500c3)]),(73532828189587,[(10,0x2840f408c90234481221170a0484234111a08470144)]),(108902680363540,[(4,0xa023c80ae21090505)]),(29711013286677,[(7,0x5041a804124029014c481a21070a01)]),(64637407199385,[(2,0x22107024a)]),(47417650664858,[(2,0x280911205)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 32,
skip 32,
skip 32,
skip 32,
skip 32,
finish [(23336173741313,[(16,0xc8026201f04074806a085d021a804d240c902144812210110248502c142a048500c2)]),(38282671522307,[(13,0x1c000c2055202a840b4105a022d00966013202886054120a049700ca)]),(39899671081229,[(11,0x52006840d3002920144822221510898824c120e08910428)]),(76639699723409,[(16,0xd0056403302054209a0815021e80874027980648122180305028225c1092048700c3)]),(65836129813395,[(6,0x3080b408890124282a090900c6)]),(64895376986901,[(3,0x4481a140f0422)]),(103651958854550,[(2,0x2404b0503)]),(29454354690201,[(7,0x700164095120488824302a049500c3)]),(21028430757274,[(3,0x5012248070a09)]),(46296796435872,[(5,0x1c00a9010c480a14010443)]),(27192532688052,[(2,0x240910487)])] [(0,[(21,0x0)]),(33,[]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000021)]),(0,[(19,0x1a1180180180000000000000000000000000000000021000)]),(0,[(20,0x180180180180180180000000000000000000000000000000021021000021)]),(0,[(20,0x180180180180180180000000000000000000000000000000021021000021)]),(33,[]),(0,[(18,0x180180021180021180021000000000021000000000021021021021)]),(0,[(19,0x180180180180180180000000000000000000000000000021021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(12,0x180021021180180021180021000021000000)]),(0,[(12,0x21021180180021180021000021000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(33,[]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 32,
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
private theorem verified648 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 648] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 648]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 648]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 648] tree648 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN9.H3 := by
  intro m hm
  change m ∈ ([648] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified648

end E19StarGroupb99ef16a1efbN16

namespace E19StarGroupb99ef16a1efbN17

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 268,
finish [(103702527010049,[(15,0x6401304078107a2035009a5003240c9040c502a2209108086054211609150242)]),(70523794002820,[(18,0x3400d8403c10360426804330079405c822e240f11078881c210e0915044582104091602930143)]),(49702059935237,[(19,0x6800b20038802c04151012821728059020448322215102186034220e0a090484822240902029500c3)]),(29190848359174,[(14,0x340019005c104e0226820940229800490162815108c86044211e0845014b)]),(101710532565896,[(22,0x3800d9002c404608230211440aa082d020e804d240b9025480ae28031202888544092110105058220c1086028b00c3)]),(31050821021833,[(13,0x1c007c203e021e880330009022c809220410c0a8280c1206049500c8)]),(17854885333898,[(12,0xe002e800f10134105a0444a00a410720409015c42122049024a)]),(31439400935692,[(6,0x2810d202888414409a108b0447)]),(66087656925710,[(6,0x310078407a080cc002210d0842)]),(108731619351314,[(2,0x260070884)]),(45503888851859,[(5,0x18405a0464c02e18010888)]),(2270721915412,[(3,0x4820621090500)]),(21995761023765,[(2,0x380090847)]),(53689513029785,[(2,0x210990507)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(89413305023745,[(18,0x3800f9004c101d101a8217404ca0134a0064819208189024442e1815088c8422c0932028500cc)]),(70616270017412,[(17,0x1c006d0036100f0213402c9805ca02e411712038821c408609150445821040916048700c3)]),(49040176906508,[(17,0x1a006c402d100282154106a011c90024091202889014441a204d0c008422c111e08410247)]),(17633695871245,[(13,0x18801c201d0422808b3009920144426209310298241c10a2029500c8)]),(6716317018638,[(10,0x320194101a0214821a281708428245c110a04950142)]),(29360699573139,[(8,0xa0234c02e40431046860041212028900c6)]),(102001590940566,[(15,0x6802a8085402698054900e408d20258a04c501a2085088884244140e04830142)]),(81149738620056,[(8,0xe00448102241910238443c142a09110426)]),(106466160803993,[(2,0x20a0f00c3)]),(64012461893018,[(3,0x4a02e41030509)]),(73754472098081,[(2,0x21115044c)]),(57561295684771,[(3,0x4a016281700c2)]),(48790981200963,[(3,0x5100e60111040)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(94734635296001,[(15,0x6401304074406a0215009a5003240a9040c480e21010c0a8422c122a0485014b)]),(63957442121090,[(18,0x38013a008c4066080e88154048a014cc012408920248a044481a208d050a82454111e028100c7)]),(74354904830852,[(12,0xd0036100e808b30079405c822e280110438421c1116048b0145)]),(111274710042117,[(16,0xc800e040a880940299802ca0164081104a8810c301211070504824240902029500c3)]),(66526294692744,[(10,0x28107300b9205c812a24051024844041406084300c3)]),(70629295983498,[(7,0x70016410720409015c42122049024a)]),(9998924194060,[(12,0xc4025021a4801202888414411e204d08898422c111e048f0147)]),(96799070990605,[(12,0xe0046100e81114045940144126108b0508821440916029500c8)]),(59492877249038,[(9,0x1900ca0214821a2819102984434142e0885042b)]),(73331148741777,[(4,0x90124423218030426)]),(45510331302803,[(2,0x281190c00)]),(48516245601045,[(2,0x221070502)]),(22719778272150,[(2,0x281011406)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(20140717024513,[(16,0xc8026080e8217404ca0134a006481920818885c420220490c0a8422c122a0485014b)]),(63957668478338,[(19,0x700274011880cc2065042680913004902248086240d110888444411a20510c0b84444142a09150140)]),(67176009434499,[(22,0x380018800c08250416810d4045a012cc0265013240a9043480a2220910418816440aa1807088382814108a028900ca)]),(35339421913988,[(14,0x3400d8403a084d00b2600f280b9045c481e220708438284c111608410245)]),(101710532565896,[(9,0x19002c205608228107402690254480a084300c3)]),(55010776555788,[(5,0x140899200480a224050845)]),(8838140768525,[(9,0x1c00bc400c900a210908458224410a2048b00c8)]),(45503888851859,[(2,0x3400900c8)]),(102090908119958,[(4,0xa0404809611110241)]),(1738174437665,[(4,0x9011c408e11150448)]),(92745667839139,[(3,0x640068105044b)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN9.H4 := by
  intro m hm
  change m ∈ ([1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1184

end E19StarGroupb99ef16a1efbN17

private theorem E19StarGroupb99ef16a1efbN9.checked : E19StarGroupb99ef16a1efbN0.H2 := E19StarGroupb99ef16a1efbN9.main E19StarGroupb99ef16a1efbN10.checked E19StarGroupb99ef16a1efbN15.checked E19StarGroupb99ef16a1efbN16.checked E19StarGroupb99ef16a1efbN17.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb99ef16a1efbN18

private def H1 : Prop := ∀ m ∈ [704], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [1160, 1282, 1284, 1288, 1296, 1312, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([704, 776, 1096, 1160, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat).all (fun m => (([704] : List Nat).contains m || (([776] : List Nat).contains m || (([1096] : List Nat).contains m || ([1160, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb99ef16a1efbN0.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([704, 776, 1096, 1160, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb99ef16a1efbN18

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb99ef16a1efbN19

private def H1 : Prop := ∀ m ∈ [1284, 1296, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 704] ++ [m])

private def H2 : Prop := ∀ m ∈ [1092, 1282, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 704] ++ [m])

private def H3 : Prop := ∀ m ∈ [772, 1096, 776, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 704] ++ [m])

private def H4 : Prop := ∀ m ∈ [1288, 1344, 1312, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 704] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([770, 772, 776, 1092, 1096, 1104, 1160, 1184, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat).all (fun m => (([1284, 1296, 1160] : List Nat).contains m || (([1092, 1282, 1104] : List Nat).contains m || (([772, 1096, 776, 1184] : List Nat).contains m || ([1288, 1344, 1312, 770] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb99ef16a1efbN18.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([704] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 560, 704] [770, 772, 776, 1092, 1096, 1104, 1160, 1184, 1282, 1284, 1288, 1296, 1312, 1344] [0, 0, 0, 8, 8, 8, 120, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb99ef16a1efbN19

namespace E19StarGroupb99ef16a1efbN20

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(81060532102401,[(20,0xc8026080e90194406a085d009a4103204c8a054481222171080881242816108b050a8245411320485014b)]),(48021007515010,[(22,0x38013a00cd004610330407808ca4045102a84134108a044cc012408920218a034441a204d0a0b84244142a09150140)]),(96985355421189,[(19,0x6800b20038802c0415201a84154108a0144c006408b140489064408611070504824241112048100c3)]),(29180108843782,[(13,0x1a000c802e042701134204a0114502a21190a0682454108a048f014b)]),(26788068307081,[(14,0x3800f9000c083d200a811130059022c80922401102084444092a029900c8)]),(21136273902474,[(7,0x70017020d44079041c80ae21090840)]),(97891806060812,[(5,0x18804a2034808e220d1082)]),(53649151253648,[(13,0x18402c103520268419408198024821240890a0c84244108a049500c1)]),(23097151492885,[(8,0xe0026100a820d402089034442e21070422)]),(101005755167126,[(8,0xc405e102f040d4403a04042222084b0142)]),(39916934897943,[(5,0x18809a043c820a4043044c)]),(58390451191961,[(3,0x44412111900c3)]),(57805113039137,[(3,0x7001702170448)]),(48988954166565,[(2,0x2880d00c3)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1895738942721,[(19,0x64013100f8203a4065101a8085402690404813228151203881242816108b050a8245411320485014b)]),(65613151622530,[(17,0x1c009d004610330407440aa104d022680913004902248092280d104688134282e028100c7)]),(105764268574213,[(16,0xd00164006900d420aa0144c006408b104a8810c220e10950504824240902029500c3)]),(62950675710856,[(13,0x1c006c4046042a881540269025c480a21150a008441c1416049300c3)]),(10136361574668,[(8,0xd00352016810d202389014420a108b0447)]),(101209197031693,[(8,0xe0045081a811140488844c21160a070148)]),(72781401285777,[(14,0x2900f4209a021cc032410b204390144410e141308858225c109a028500c3)]),(62234313644818,[(5,0x1408490144420e09090425)]),(84474274612115,[(2,0x380090446)]),(49502620390165,[(7,0x5101a404b12068845c211e0a0d0422)]),(103072148763542,[(7,0x6100e8101202a8a034222208470241)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(33173306101122,[(21,0x1c009d0046080ea013440aa104d0122805320449010c501a2407110688234409a1417050a82454111e028100c7)]),(22337599144451,[(19,0x700031001440aa102d0412808b40259804c821a4053140c8820c40aa141705028220c108a049700c1)]),(102375716066180,[(15,0x7001b400d8403c084d401ea0074400a0164c01e241111078421c1082048b00c3)]),(35450808107653,[(10,0x320038802a0844c0164107110b824540902029500c3)]),(99201582697354,[(12,0xa80250416410720409015c421220490a0184204141a090f024a)]),(9947787231500,[(8,0xa2005042a4111204789014420a088f0420)]),(22044361404685,[(7,0x6100e840d402c8844c2116029500c8)]),(28811665204369,[(4,0xc8064112e084d0142)]),(40689343828757,[(2,0x228050847)]),(11980208354198,[(2,0x320170848)]),(90236218679580,[(2,0x2808d1082)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN19.H1 := by
  intro m hm
  change m ∈ ([1284, 1296, 1160] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1284
  · exact verified1296
  · exact verified1160

end E19StarGroupb99ef16a1efbN20

namespace E19StarGroupb99ef16a1efbN21

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(101892782314626,[(23,0x680334011880bc2066080f01195009a4045082682134108a044cc012408920218a034441a208d10268505c2122028100c7)]),(96985347032581,[(21,0x1a005c800e200b08058082a4035082a82114083a0144c006410720458885c412a20430883828241212048100c3)]),(91505018080138,[(17,0x1c005d001e041a900b410598024820e4081202b8a024441a2109104288124280610810488)]),(9930875838732,[(15,0x70013400d8804c20260812900b410a9023c808e240510828502c21160a0d014b)]),(4452171166733,[(2,0x2840d1089)]),(10654383758480,[(14,0x340098806c1066022a9013420ca011cc012410320448a02c28260845024a)]),(74097616389011,[(14,0x3200b9004c082d081e811920218905c48122117104b85024121208470142)]),(73958029674644,[(9,0x1c00ca800c820640471400844241402028500c4)]),(40689612273941,[(13,0x18204c041d0082410d120b89034442e2107084784234120a084d014c)]),(99906246685078,[(7,0x7001f040d8104a0134482611110241)]),(58590093246617,[(7,0x6041ea00920208841c120e049500c3)]),(1933013502365,[(6,0x380055003a083c82321103042b)]),(1729986468129,[(3,0x44802085900c7)]),(21277436904611,[(2,0x320030848)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65611180293506,[(20,0xe004e80232019840cc101d202688154109a04150122600920449010c501a220d10468505c142a09150140)]),(74891698684804,[(19,0x6801b200d8806c201e081b0213480ca2005020e808730079045c441e208b048a8222c1082048b00c3)]),(106364890456709,[(17,0x18802a4035082a821130059042c81022403110b88254220e0a17048a822040932028100c3)]),(56320107551626,[(13,0x1c005a400d101e840b41059020480ae2809108488214282a0911024a)]),(1676533959051,[(21,0x1c007d000e4033080f4203a081d020e600320889010c480a21190a0484444220a1097084282414110a084500c2)]),(9930875838732,[(8,0xa2035011e280d120288834420a108b0506)]),(4452173787405,[(2,0x22113014a)]),(983977954066,[(4,0xa022c812211090425)]),(40562528519059,[(3,0x4482e08470144)]),(111075271545621,[(2,0x241071402)]),(45963401863447,[(4,0x8a024500a110500cc)]),(111173351125145,[(2,0x28811088c)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(56817058594178,[(18,0x38013a008c2066080ea013480ba104d0226809130049022480922811104688134282e09050140)]),(49701834494852,[(15,0x6100ea00f5003a406500b2600f208b9021c4822220f0a028421c1082048b0143)]),(44208788899333,[(18,0x3400b9001c4016100a900d420aa041d00a2600320839022c442e209510218441c1212048100c3)]),(91505018080138,[(16,0xe002e800e900b20839020480ae2809110688424410a20490a018420412220857024a)]),(75362081289229,[(16,0xe005e800b10034801a1034822240451209890444426211310298503c2222088b014a)]),(81594674177169,[(15,0x6403320178102a021d009260192085901442826110b08438225c109a028500c3)]),(91655442695059,[(8,0xc1025081e8111140b890241222084700c8)]),(32058610848533,[(4,0xa10050202108f0448)]),(97604655920022,[(4,0xa01345026280d0888)]),(37028124496025,[(4,0xe00150096210700c3)]),(48516222979482,[(3,0x50122240b1102)]),(89893943396765,[(2,0x2a0070881)]),(77215727966623,[(4,0xa802d010a210100c2)]),(26768830043552,[(2,0x2a0050449)]),(29481362012462,[(2,0x280811401)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN19.H2 := by
  intro m hm
  change m ∈ ([1092, 1282, 1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1092
  · exact verified1282
  · exact verified1104

end E19StarGroupb99ef16a1efbN21

namespace E19StarGroupb99ef16a1efbN22

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89753545921025,[(20,0xd003e403308158203c083d401a90194406a0215009a410310808814c2816108b050c8226410aa0485014b)]),(30428821994882,[(20,0xe004e802308198203c0465402688154209a044d0122410520218a034441a210510268501c142a09150140)]),(10726029263752,[(21,0x1c006d0056400b1011808aa2055081e820d40269045480aa2805120288854420e20490a008282c1086049300c3)]),(58021044564105,[(15,0x64003080f8207c083e021e90054088901245006241305018240c092a029700c8)]),(12340180880266,[(9,0x1c005c04152016820b202b8a024441a10810488)]),(27523061883148,[(7,0x6201304095006a0854480a108b00c9)]),(92413101912333,[(7,0x6200708074206a0845011a24110845)]),(27260874807568,[(2,0x310134081)]),(74097616389011,[(12,0xc8026202b10098105a103d02324043120482424110208470144)]),(111058081714965,[(4,0xa04050082108f0483)]),(100903146009494,[(14,0x38017a00ac201e081b02094207a01348096280d08888281c108e04830142)]),(101489644773655,[(5,0x1808ba083c482a1105044c)]),(49600699969689,[(3,0x540122209088c)]),(22127943800218,[(6,0x3201340488882c40961109044a)]),(88072877590941,[(2,0x2880f0881)]),(109197842421152,[(2,0x380150443)]),(109482126514465,[(2,0x290150448)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(67191343977348,[(21,0x1c006d0036100f04118109a801d20328213402c9803c822e2411110785014220e108705098222c1082048b00c3)]),(17854324475397,[(19,0x6800b20038802a4035082a821140289041c8116404b14018885c422a2095088382824112a048100c3)]),(92089889719176,[(13,0x1c006a103d041a40951402890144092140108838282c1086049300c3)]),(106687529949452,[(9,0x150069023c808e240510828502c2116088f0423)]),(22044357211149,[(16,0xe005e800b10038403c105d2006840d3009901144822211310498503c21160859014a)]),(31761855316883,[(7,0x640170809420784444111a028900c6)]),(94730773631765,[(6,0x2900f20838a01440ae108f014c)]),(99803779838870,[(2,0x2804d0142)]),(53109849956631,[(9,0x1404c9041480862805108085054220a0a070424)]),(45415535221912,[(3,0x5400e110f0142)]),(22129017546138,[(5,0x140489800c440a204b044a)]),(50793626032543,[(4,0xc8065010a24170842)]),(71789627218209,[(2,0x2a00500c7)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4040542403970,[(20,0xe004e802308198203a804d102a84134089a024481124043140688834411a204d0a0b8445c142a09150140)]),(71026564923907,[(19,0x7000340158800c105d102a820940459014c5032241710418816440aa1415088382414092e028300ca)]),(61800983332357,[(16,0xd00164006900d420aa084500a2408b20298885c412a20430883828241212048100c3)]),(37114308330376,[(13,0x1440aa103d041a804d204a8a014480a22150a008282c1086049300c3)]),(97891806060812,[(9,0x1a004c8025401a900b410a9011c480a108b0506)]),(30828640645389,[(4,0xc201d201a029500c5)]),(47709336732563,[(6,0x320098105a04644812028d00c8)]),(20898400877333,[(11,0x7001290014080a0104502e2217102b8423c120e0845014c)]),(109699242040214,[(8,0xc201d081e810f104284434212208470241)]),(21206952076440,[(13,0x1a008c804620068813420890104480e221110288500c221e10850442)]),(92507480450458,[(6,0x380015005a084500a20895024a)]),(99032042217756,[(2,0x2808d042b)]),(77215728177567,[(2,0x2a00b0428)]),(110581637617953,[(5,0x15002a40550216089100c7)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89856626173185,[(19,0x64013100f8203a20350432808540269040c813228151204884044092108b050a8245411320485014b)]),(39218472041858,[(18,0x38013a008c2065402688154109a044d012280533004902248086280d120688234142a09150140)]),(5652649907076,[(16,0xd0036100ea00f5003a206500b2600f208b9021c481e220f08438222c1082048b0143)]),(88184967431685,[(15,0x6800b20038802a2024c006408b110a88254408611070504824240902029500c3)]),(2444559453066,[(9,0x1c005a0444820e4057110688424410a2049024a)]),(80367668371724,[(4,0xa085480a2108b0447)]),(4452171166733,[(4,0xe005d011622150845)]),(88940409527058,[(10,0x282014045a014c480e210b104184424112e08570425)]),(21314615804819,[(8,0xe002e081281192021890242222084700c8)]),(75873039596309,[(2,0x281010847)]),(82039719605142,[(2,0x2280d0888)]),(10759449197719,[(7,0x5401e811714028445c1132019900c2)]),(14416327880857,[(4,0xc083d041e804b00c3)]),(66108405759386,[(2,0x3080100ca)]),(57805113039137,[(2,0x3800b0448)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN19.H3 := by
  intro m hm
  change m ∈ ([772, 1096, 776, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified772
  · exact verified1096
  · exact verified776
  · exact verified1184

end E19StarGroupb99ef16a1efbN22

namespace E19StarGroupb99ef16a1efbN23

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65613193565570,[(16,0xe004e802308198203a2055080e80913004902248086280d110088234409a14170140)]),(75986881907588,[(17,0x19006c4036100f040d8109a406510028087402ca011cc01e411711078810c1082049100c3)]),(9930775175436,[(16,0xd00352016880d420ca0855041a408f20238a034480a220d0a058442c21160a0d0480)]),(22044358783245,[(13,0x1c00bc400e100e900d4206a0844c026240f10498503c140e029500c5)]),(30117150688147,[(10,0x3200b40469805c80862409104682424051a028900c8)]),(99805926792086,[(15,0x6802a840f40269023480aa280712098821428061111088684244108e04830142)]),(80599773090968,[(8,0xa0124c0024081088784244142a0911024c)]),(102370916303001,[(6,0x3800b102a84464212e0a0f024a)]),(148472249754,[(18,0x340039009a40450422809140279800c8206404f11028813c28260a13048382254092a029500ca)]),(90235949195548,[(2,0x2808d0882)]),(35293101115805,[(4,0xa083c82321083042b)]),(4193164928414,[(4,0xa1014822e28091046)]),(74297751822625,[(6,0x3800b880490424480211150448)]),(56457515599011,[(6,0x3200342058a05c2122089700c2)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(19487883044097,[(18,0x320098807c101d2032821740269040c813224091080881242816108b050a8245411320485014b)]),(61762889858434,[(18,0x38013a008c20652026821340489802481124043110688444411a204d0a0b8423c142a09150140)]),(105781440054789,[(20,0xd002e400710058402a4035082a82114083a0144c006410720458885c412a20430883828241212048100c3)]),(53911340949772,[(2,0x240471202)]),(13248266809613,[(8,0xe005e082e840d10848824c2116029500c8)]),(57055186158483,[(14,0x3020b4207a0444c02e408d202189024422e20970a0484234108e028900c8)]),(49651065262869,[(8,0xa403d041a410712068885c221e0845014c)]),(98191051170071,[(10,0x290134202a043d01326001202188814420a08990424)]),(111367993491609,[(3,0x700164041024a)]),(22127942221210,[(5,0x1a001a024482062419044a)]),(107487206314397,[(5,0x1404890104220608450246)]),(5028521351457,[(3,0x7001611150448)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72264441177345,[(20,0xc8026201f0407480ca2035042e808540269040c813228151080881242816108b050a8245411320485014b)]),(39224913444226,[(16,0xe004e80230819440aa044d011e408920218a034441a208d10268501c142a09150140)]),(32040794758020,[(14,0x3400d8403a40651002805930079045c810e404711078421c111608410245)]),(88223646254597,[(14,0x340059001c40150422810740289800c442e20430a06828241212048100c3)]),(56320578882442,[(10,0x3800b4805a082d02224107202b88424410a10810240)]),(53979389337868,[(4,0xa0854420a140b0426)]),(40562528519059,[(9,0x18105a0464c0064043104682234108e028900c8)]),(49502620586773,[(2,0x280910422)]),(20643186750358,[(11,0x5101e804d204690154501a220908888281c108e04830142)]),(101249067884823,[(6,0x2820f404c9800440a21105044c)]),(5613893058713,[(5,0x1c005a012c412e111900c3)]),(61856425360794,[(5,0x1c000a405d1022089500ca)]),(107827306799388,[(3,0x6102e280b00c3)]),(31416800418081,[(2,0x3041700c7)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(54670773855489,[(18,0x320098807c101d2032880d404290464813228151204884042816108b050a82454090a029700cc)]),(83203500555650,[(18,0x38013a008c2065202688154209a084d02268091208290224501a220d108288234282e0a150140)]),(88619019403779,[(16,0xe0005102a840b4104a022d0096410d140c8905c41061415088382414092e028300ca)]),(812447892997,[(19,0x6800b20038802a4035082a821140289022c48062217104a8441c21020a090484822041092048100c3)]),(45910132622216,[(5,0x140269045c420e14010421)]),(3544087858058,[(7,0x70016a00b20838500c21020911024a)]),(80841371158923,[(14,0x3080f5003a041c82224097120288464281211050842822141082048b00c2)]),(45128225167886,[(5,0x15001a0214141208570142)]),(91689802433427,[(2,0x3020b00c8)]),(65217377310112,[(2,0x380150443)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 704, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 704, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 704, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN19.H4 := by
  intro m hm
  change m ∈ ([1288, 1344, 1312, 770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1288
  · exact verified1344
  · exact verified1312
  · exact verified770

end E19StarGroupb99ef16a1efbN23

private theorem E19StarGroupb99ef16a1efbN19.checked : E19StarGroupb99ef16a1efbN18.H1 := E19StarGroupb99ef16a1efbN19.main E19StarGroupb99ef16a1efbN20.checked E19StarGroupb99ef16a1efbN21.checked E19StarGroupb99ef16a1efbN22.checked E19StarGroupb99ef16a1efbN23.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb99ef16a1efbN24

private def H1 : Prop := ∀ m ∈ [1092, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 776] ++ [m])

private def H2 : Prop := ∀ m ∈ [1284, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 776] ++ [m])

private def H3 : Prop := ∀ m ∈ [1216, 1096, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 776] ++ [m])

private def H4 : Prop := ∀ m ∈ [1344, 1104, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 776] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1092, 1096, 1104, 1160, 1184, 1216, 1284, 1296, 1312, 1344] : List Nat).all (fun m => (([1092, 1184] : List Nat).contains m || (([1284, 1160] : List Nat).contains m || (([1216, 1096, 1296] : List Nat).contains m || ([1344, 1104, 1312] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb99ef16a1efbN18.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([776] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 560, 776] [1092, 1096, 1104, 1160, 1184, 1216, 1284, 1296, 1312, 1344] [8, 8, 8, 120, 0, 0, 0, 41, 0, 0, 0, 169, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb99ef16a1efbN24

namespace E19StarGroupb99ef16a1efbN25

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(100833637729797,[(21,0x1a005c800e200b08058082a4035082a82114083a014481024053110b882544086180d0883828241212048100c3)]),(84157839819526,[(18,0x340019005c084d081282094022940449016408f140a86044281a091504228123c052e018f00c5)]),(14878678163724,[(18,0x38009a004c8026201308098204a803520168215240090244808e24050a058442c21160a0d014b)]),(1966458582029,[(14,0x380178403a1034a0064805120888854411620530a078422c1222029500c5)]),(73547859985299,[(12,0xc102e0813020b408c9010c482e2409104b8811c281209090142)]),(36308743731477,[(17,0x18204c041d20028101402094034901a2403110c86034281e108f084682814109a029900c6)]),(98703622287766,[(11,0x7001f04178104c045d201e810120258a034222210910241)]),(70013101470,[(8,0xc081e020ea005280988234221e090b0425)]),(6692821641505,[(3,0x5400a048900c7)]),(22584449368227,[(7,0x70027101550058a00c302e0a170425)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 776, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 776, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(93553653490945,[(17,0x19004c101e041ea00d4406a0465010a804d280192064481220490842828540932029700c2)]),(39928887607811,[(17,0x1c000c4005100a820b40459401c80a62819120b8820c40aa1107050282414108a049700ca)]),(1252447652868,[(14,0x3400d8403a801d00b2408b20438903c411e20430843824541082028700c5)]),(48053600944773,[(17,0x1a002c401510128215404aa015481024053110b8810c301211070504824240902029500c3)]),(81369567452040,[(10,0x3800d5002a0835020e4817204a9015c442a11010421)]),(3001277811594,[(8,0xa0445008a500520408a024441a2085024a)]),(85315470696716,[(13,0x1a004c80262012a00d410aa011c9002405112028442c2116088f0247)]),(1690777268493,[(9,0x1c00bc201ca00a480511098824c40a60891014a)]),(73372508658190,[(8,0xc203d021e2817110484214110a04950142)]),(46952885617555,[(4,0xa0464481220970c00)]),(71473784797973,[(2,0x380090847)]),(14616105189529,[(2,0x2a0090c0a)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 776, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 776, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN24.H1 := by
  intro m hm
  change m ∈ ([1092, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1092
  · exact verified1184

end E19StarGroupb99ef16a1efbN25

namespace E19StarGroupb99ef16a1efbN26

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(84740381664513,[(16,0xc8026080f020f480ca2035042e804d280192064481218150842828540932029700c2)]),(81160556873091,[(16,0xe0006200302094402a082ca0264051140c8905c40a21087050282414108a028900ca)]),(100833646118405,[(20,0xd0016400710058082a4035082a821140289020480a62809120c8810c301a11070504824241112048100c3)]),(31381281686278,[(16,0xd0006401702134204a0825008a501124059023c502a140d048a82114091e029700c5)]),(50063050252556,[(15,0x6801310098204a20349002409120238a034441a20470a058442c211a0a0d014b)]),(64576365304334,[(13,0x1840bc203e080e820340298906444122059088784214110a04950142)]),(57222568762512,[(20,0xd0026100b040d808aa404d0832810328049022480aa280b1023860142826111308488283c108a049500c1)]),(98705735987606,[(11,0x7001f040d8104c045d100e408d0a0184444120204830142)]),(67225172393370,[(10,0x380019009c080602028109280b8902c440a029500c9)]),(79276784241053,[(7,0x7000b01154407a0464902e220b042b)]),(70438761995678,[(4,0xc401d022e22090485)]),(83812797944223,[(4,0xe005d0812220b0c03)]),(59460820936993,[(4,0xe002e042e1415044c)]),(93295448753315,[(2,0x2500b044b)]),(84800640358692,[(2,0x281050444)]),(40180143169718,[(2,0x290172404)]),(17717084701112,[(2,0x290071107)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 776, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 776, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23167727877377,[(19,0x7001f20098203a203508328219404ca0134a006481912048814c302a14190845828540932029700cc)]),(4744557466115,[(14,0x310078100a20150412808328039014c5032241710418505c108a049700c1)]),(40398627209861,[(15,0x6800b10055001a105504228051280590204500622170504824540902029500c3)]),(14895586410764,[(15,0x68013100b5006a2005042a480120489011c480a18010a058422c111e08410247)]),(19283500183821,[(14,0x38017a00bc201d081a805924028884c4126140f04888224410a2029500c5)]),(64576415635982,[(9,0x1900cc203d010a2817110488164210a0885024a)]),(31559773217937,[(4,0xa103c8092090d0142)]),(29552362488723,[(5,0x1c00590234482e20470484)]),(36308726954773,[(4,0x88864301a108f0486)]),(10743282938774,[(2,0x2404b0503)]),(1435145608344,[(3,0x5102640411108)]),(84984850940057,[(2,0x280972408)]),(57425055748511,[(2,0x280950483)]),(77054582462753,[(5,0x1280a8824430320a19044c)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 776, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 776, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN24.H2 := by
  intro m hm
  change m ∈ ([1284, 1160] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1284
  · exact verified1160

end E19StarGroupb99ef16a1efbN26

namespace E19StarGroupb99ef16a1efbN27

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92464969679363,[(20,0xe0006802b1001820ba08250116501320298a064482e2083102c88154282e1107050282414108a049700ca)]),(21668808918533,[(17,0x1a002c800d082a821140289020480a62217104a8810c220e10810504824241102048100c3)]),(41266957230348,[(11,0x5401a82154089920048122404712028502c2216108b0506)]),(20389213542926,[(15,0x6800f20198803c203e080ea019140b8906444122059048b8225c10ae04950142)]),(73541417534355,[(14,0x3800b8405a103d0232408d20218825c408e14150a0484234111a028900c8)]),(27512633932565,[(12,0xa04050082500d24068900c4432140308868423c108a029900c8)]),(81111973114774,[(7,0x5081e810120468a034212208470241)]),(67401196089497,[(11,0x6041ea0094205a012ca0064811204b8a024112a049500c3)]),(49633908843930,[(2,0x280911102)]),(23715495715100,[(2,0x2808d2408)]),(26501304029597,[(2,0x248171022)]),(22240146788767,[(2,0x2a00b050b)]),(13624199645991,[(2,0x2480f1041)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 776, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 776, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21668808918533,[(20,0xd0016400710055001a4035082a821140289020480a62815110b882544086180d088382824112a048100c3)]),(41369261512972,[(15,0x6801aa00d4805a1065042a481120489011c480a140b08858422c111e08470247)]),(19283500183821,[(17,0x1c00bd005e200708074801a10350422500512088884c412618030a078224410a2029500c5)]),(29360968074131,[(8,0xc082d081e404314048811c282a028900c6)]),(94582591492885,[(12,0xe002608128041280692014500a240308868423c1432029900c8)]),(37131482837910,[(9,0x1c00bc201d009a481520468821428060a070241)]),(5653443732890,[(12,0xc804d4016809128098902c440a204b0c0b8442414260495014a)]),(31993756729757,[(3,0x4902e220b0841)]),(48628425644447,[(7,0x64032808524039010c409610850428)]),(38744908704550,[(3,0x50126280f0a04)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 776, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 776, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49483011892481,[(17,0x19004c101e041e90194406a0405009a5003240c8901c40921815084582854090a029700c2)]),(67808954043778,[(19,0x7002740114809a20550826809140299402481124049140888234409a1417050a82454111e028100c7)]),(83242263806597,[(13,0x1a002a105500a24081202989064412a20430c068441c141209090240)]),(58859143274764,[(10,0x340098804a402c9002404710478502c2216108b0147)]),(98448337383693,[(16,0xc400e100e900d4206a04450122500524028903c4126140f044882144052a029100c5)]),(99625452227086,[(9,0x1900cc401e101e810d40428a064210a0885024a)]),(82893574603667,[(2,0x281192021)]),(45218653387541,[(7,0x700128401408084434211e090d0422)]),(12782093559194,[(4,0xa0425012240830889)]),(70480691212701,[(6,0x38005440790214220608570246)]),(5581353723294,[(2,0x2808d0425)]),(72267925852575,[(2,0x280950c03)]),(63858833893665,[(3,0x450321115044c)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 776, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 776, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN24.H3 := by
  intro m hm
  change m ∈ ([1216, 1096, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1216
  · exact verified1096
  · exact verified1296

end E19StarGroupb99ef16a1efbN27

namespace E19StarGroupb99ef16a1efbN28

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23167730509057,[(16,0xc8026080f020f480ca085d009a5003240c8902440a618150842828540932029700c2)]),(63877659099651,[(18,0x380018800c20550412808b280990144482e208310288601c282a1107050282414108a049700ca)]),(93171448613770,[(15,0x7001740074805a08150222804528029020480ae220d10428812428061081024a)]),(41266957230348,[(10,0x2900b240090244480a220d0a058442c21160a0d0489)]),(37150857408781,[(18,0x38017a00bc400e100e900342069400c900a240f110a8824c40a6140f04888224410a2029500c5)]),(45680663046670,[(7,0x64032810d404289054441208850142)]),(65301388559251,[(2,0x240430144)]),(62697022798613,[(11,0x502028041240688864301a110d084782814121a0845014c)]),(1947136209814,[(10,0x2840f402690234809620850c068444421220a070423)]),(5653445805466,[(2,0x28205044a)]),(105665063307677,[(3,0x5012248170246)]),(5584717621537,[(3,0x5008e4047044c)]),(93261089080483,[(4,0x90244302e1115044b)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 776, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 776, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(110074325139971,[(20,0xe000620030815820bc10554016900b40458905c41322059102a8601c282a1107048282114092e028300ca)]),(48057079596549,[(17,0x1a005c800e100a900d420aa041d00a2408120298885c412a20430c068441c1212048100c3)]),(41266685618444,[(13,0x1a004c402d400a900b240090244808e240511028502c2116088f0247)]),(72335204331789,[(13,0x1c00bd005d081a5003240289044442a209310298503c1116028b00c5)]),(20389213641230,[(10,0x3201948058a05c4412205908428245c112e0857024a)]),(53900663374613,[(12,0xe00250202804128069014c502e240308868423c11220845014c)]),(98581752591254,[(11,0x5081e8101402594044811a2813140685044212208470241)]),(40874670133401,[(8,0xe0016041e8107402592044812e281100c3)]),(5652504415642,[(7,0x64026a00b40489404c80a62205014a)]),(8908115560861,[(2,0x248170881)]),(75188503394719,[(4,0xa0214a01e48030483)]),(31145661792558,[(2,0x280811401)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 776, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 776, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90990498587905,[(20,0xc8026080f020f480ca2035042e808540269400c902a40851024860542816108b050a82454090a029700c2)]),(4744515518979,[(15,0x6200288054104a022ca00e4053140c8820c40aa1107050282414108a049700ca)]),(49191788774021,[(15,0x6800a8107404aa0144a0164081110b882544086180d0a06828241212048100c3)]),(50062974755084,[(8,0xd00249002409120288a034441a110b0845)]),(45671780200717,[(11,0x7002f40178801c201d201a48051109882442116029500c5)]),(38188082043406,[(15,0x6800f20198803c203d201e82034087a013c502e20590a0a8443c110a04850142)]),(55955137069971,[(4,0xa0464808614090144)]),(47303591564053,[(12,0xe00252002810124029014c4432180d0a068423c108a0491014c)]),(23938542640022,[(5,0x1c00ba0134811a11110423)]),(6913357845656,[(2,0x288131108)]),(5231439316131,[(4,0x9402c80822203044b)]),(79406037818150,[(2,0x380010448)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 776, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 776, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 776, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN24.H4 := by
  intro m hm
  change m ∈ ([1344, 1104, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1344
  · exact verified1104
  · exact verified1312

end E19StarGroupb99ef16a1efbN28

private theorem E19StarGroupb99ef16a1efbN24.checked : E19StarGroupb99ef16a1efbN18.H2 := E19StarGroupb99ef16a1efbN24.main E19StarGroupb99ef16a1efbN25.checked E19StarGroupb99ef16a1efbN26.checked E19StarGroupb99ef16a1efbN27.checked E19StarGroupb99ef16a1efbN28.checked

namespace E19StarGroupb99ef16a1efbN29

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
finish [(20145011997953,[(16,0xe003e40130407410ca0265009a5003240c9040c502a240910808605421160a170142)]),(94114044315011,[(22,0x38001a00ac4006102b02094105a020d00966013280992054821a405110418816440aa1807088382814108a028900c1)]),(4095842751364,[(18,0x3200d8806c201e081aa0074109a0164c02e5017208b9041c810e0a130445821040916048700c3)]),(49735877722757,[(12,0xd00554006500d208390204500622170c048441c0902029500c3)]),(83018834893704,[(12,0xe0035400a804d240b9025480ae2405110a881242202084300c3)]),(99218762501002,[(10,0x3800ba003a0204c012405711068812421020845024a)]),(80849006735628,[(6,0x2a00d20489011c420a108b0426)]),(6913028109325,[(3,0x4900a21130245)]),(73165771774478,[(4,0xd001c441220590442)]),(19458921497491,[(2,0x240431404)]),(38554874067476,[(5,0x1c00c9015c421211150440)]),(67758746844570,[(2,0x2240b044a)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(6052176772353,[(19,0x7001f20098203a4065010a600328019205482064043140488824302a140b084582854090a029700cc)]),(92155396620803,[(16,0xe0006200308154205a08250106601328099043480a220830c0382814108a049700c1)]),(106873983697541,[(21,0x1a002c800e200a900d420aa0844c016500b20859020450062217104086034220e0a09044a821540902029500c3)]),(553131565451,[(16,0xd000e040a90094203a081ca0124111120c89014300a140908888425c109a019700c2)]),(12129529993484,[(13,0x1c004a402d08328215404792044812240471202884142816108b0423)]),(1141559374093,[(7,0x7002f080742068904411220851014a)]),(37263993602963,[(7,0x4a0124043108b88234282a11090144)]),(94582593590037,[(2,0x221070c06)]),(76258768602006,[(4,0x9201c482620850503)]),(45741679591837,[(5,0x140489205c808211030448)]),(38178770213279,[(2,0x221010509)]),(71557697003809,[(4,0x89004421e08990240)]),(89623285551650,[(2,0x2140b0446)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(11,0x180180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(74338151207812,[(18,0x3200d8806c201e082302134109a010cc01e4117110786004280a0a130445821040916029300c3)]),(98118690080261,[(20,0xd0016400710054806a1065082a82114028940348216408120258a00c483221150883828241112048100c3)]),(100090460215564,[(19,0x70013400d8804c2026083302094805a1065042a481120489011c480a220d10828811c2816108b0423)]),(64369670363662,[(16,0xd001e403308178203a014cc002500f208088824421a205908428221410ae04950142)]),(29734373270672,[(22,0x340099006c2016081b01154809a1065042e60092804920248112405514058902c4216204b0c028504c141e049500c1)]),(23114331493141,[(15,0x7001301074807a0104900a410d20298a05c481a22190c068423c14320845014c)]),(102554034778518,[(11,0x7001f08178206c0826022e480714068812c222204830142)]),(38796888253591,[(2,0x284050143)]),(30050102640793,[(6,0x3800b81079400c4412111900cb)]),(80926051680669,[(5,0x1c002c045422060891042b)]),(33007531166502,[(2,0x380013007)]),(71883820161831,[(2,0x260150885)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(100797524614530,[(17,0x1c009d0046080e84074048920248212408920248a044480e208d10268605c280e0a150140)]),(74320971338628,[(17,0x19006c4036100f04118109a021d00b2804730079045c5002140505098222c0916028b00c3)]),(106674263368325,[(15,0x6800a900d420aa0144c016500b20858a00c422a209508838285c112a049900c0)]),(55019442503948,[(13,0x1a006a402c90024091202389014420a208f0c008502c211608410147)]),(97898582618381,[(16,0xe0046100e840d4048a0144c00a500512088600c21160a1104488216410a2029100c8)]),(81244458714003,[(11,0x7001290154207a0124808624171084881242212028d00c8)]),(49616433484565,[(6,0x3200920868a01440ae108f0422)]),(100369539409047,[(4,0xa026500a240851080)]),(72129958660509,[(10,0x38005240b902148082240d08818224410ae048d00c8)]),(62759322280225,[(4,0xa0244303211150240)]),(73255768267044,[(3,0x4a01e20490248)]),(59395810233126,[(2,0x221150448)]),(19448689893673,[(5,0x140219203c4092110b044c)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(94287959735553,[(20,0xe003e40130407480ca0215009a5003240a9040c5012220910808814c302a140b084582854090a029700cc)]),(30381311038340,[(17,0x19006c4036100f02134109a0164c01e410720438883c3002140505098222c1082048b00c3)]),(49740169020037,[(13,0x1a00ac2015201a821140289402c820e40811401882541412048100c3)]),(100611289373576,[(14,0x3800d4106a0134902e4095202b888544092140f08808282c1086049300c3)]),(53039316142986,[(10,0x3800ba003a402d040a6009204088424410a14030840)]),(54460727669004,[(5,0x148059011c420a108b0426)]),(10212396085517,[(14,0x380178801c201d201a808b30029400c4226209110298600c11220859014a)]),(2805615106574,[(3,0x6800e08970142)]),(54855894467475,[(5,0x120218a024412e18090144)]),(49502616851221,[(2,0x280912029)]),(23389868667798,[(3,0x4501a11110142)]),(47592955978903,[(2,0x24043044c)]),(913044504729,[(2,0x22097088c)]),(36945586569629,[(5,0x140489205c412211030448)]),(10254940864814,[(2,0x260170889)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN18.H3 := by
  intro m hm
  change m ∈ ([1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1096

end E19StarGroupb99ef16a1efbN29

namespace E19StarGroupb99ef16a1efbN30

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
skip 40,
skip 40,
skip 40,
skip 40,
skip 383,
skip 383,
skip 383,
skip 383,
skip 40,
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
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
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
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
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
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1284] tree1284 (by decide +kernel)))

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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1288] tree1288 (by decide +kernel)))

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
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1296] tree1296 (by decide +kernel)))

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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1312] tree1312 (by decide +kernel)))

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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN18.H4 := by
  intro m hm
  change m ∈ ([1160, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1160
  · exact verified1282
  · exact verified1284
  · exact verified1288
  · exact verified1296
  · exact verified1312
  · exact verified1344

end E19StarGroupb99ef16a1efbN30

private theorem E19StarGroupb99ef16a1efbN18.checked : E19StarGroupb99ef16a1efbN0.H3 := E19StarGroupb99ef16a1efbN18.main E19StarGroupb99ef16a1efbN19.checked E19StarGroupb99ef16a1efbN24.checked E19StarGroupb99ef16a1efbN29.checked E19StarGroupb99ef16a1efbN30.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb99ef16a1efbN31

private def H1 : Prop := ∀ m ∈ [584], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [832], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([584, 832, 1104] : List Nat).all (fun m => (([584] : List Nat).contains m || (([832] : List Nat).contains m || ([1104] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19StarGroupb99ef16a1efbN0.H4 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([584, 832, 1104] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19StarGroupb99ef16a1efbN31

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb99ef16a1efbN32

private def H1 : Prop := ∀ m ∈ [1284, 1296, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 584] ++ [m])

private def H2 : Prop := ∀ m ∈ [1092, 1288, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 584] ++ [m])

private def H3 : Prop := ∀ m ∈ [772, 1282, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 584] ++ [m])

private def H4 : Prop := ∀ m ∈ [1344, 1216, 1312, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 584] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([770, 772, 1092, 1104, 1160, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat).all (fun m => (([1284, 1296, 1184] : List Nat).contains m || (([1092, 1288, 1160] : List Nat).contains m || (([772, 1282, 1104] : List Nat).contains m || ([1344, 1216, 1312, 770] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb99ef16a1efbN31.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([584] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 560, 584] [770, 772, 1092, 1104, 1160, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344] [33, 0, 0, 8, 8, 8, 120, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb99ef16a1efbN32

namespace E19StarGroupb99ef16a1efbN33

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(81160557168003,[(17,0x1c000c40060412880541059404c81064051102c88154280e108705028220c108a028900ca)]),(103032669373957,[(20,0xd0016400710058082a4035083284154108a014481022809120c884544086180d0883828241112048100c3)]),(29182258432774,[(19,0x68003200b810ba2025081282094084a0114c002501120478a054423218110a0682114091e029700c7)]),(17854902111114,[(19,0x7001740078106c044e020a900b4407a0444c012500520439015c5012220d10848812428061081024a)]),(97891537590540,[(16,0xc4026083302094805a0835021a804d20489011c480a220d10868811c2116088f0423)]),(67187168553486,[(19,0x640331007840bc203e020e8203402998004a01e241911048843440b2108505048221410ae04950142)]),(27110643742863,[(9,0x14408a105c808a241511018442c211608450144)]),(56947655255184,[(13,0x18402c106520268419408b98024a0124089202a8a02c300a141900c1)]),(112256413651730,[(5,0x1840ac082c4402110900c1)]),(1927107983892,[(10,0x380199001c100d0212405712018605422120a010142)]),(20915308106517,[(2,0x2900f014c)]),(56947346374809,[(2,0x222090c0a)]),(67757674937754,[(2,0x260030889)]),(50638221509925,[(2,0x304054406)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3968886942596,[(18,0x3400d9006c4036100f040d8109a041d010e805940239805c811624110c008222c1082048b00c3)]),(111605424104965,[(20,0xd00164006900d420aa0144a01a408b140a88454412a20430c0685034220e1095050a8225410aa029500c0)]),(65426783032200,[(11,0x7001a8803300290254809220490a07844041406049300c3)]),(70631460244362,[(11,0x70016900b440798024a00a4057140488424410a1081024a)]),(53911072479500,[(10,0x31009820ca402c808e240510478422c111e08470147)]),(102846384976141,[(18,0x380118403a2045081a8111404898014a00a241110498422c142a0a11044882144052a029100c8)]),(58393902492174,[(5,0x140428a06440a6110d0142)]),(81725495083923,[(9,0x14204a046480862117102486054281208470144)]),(1950059215380,[(8,0xe00650212808f202b8a04442120a0b0440)]),(47417410097941,[(2,0x284011402)]),(97072212190359,[(2,0x280990a0a)]),(14981116804506,[(3,0x51022240b0889)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(24559164626177,[(15,0x6401304074406a0265009a500320428a054441221010c0a8422c142e0499014b)]),(112335995420034,[(19,0x7002740115009a2055042681134048a014cc012500920449010c501a240d10468445c142a088f0140)]),(37180108833283,[(18,0x380018800c105d100a820b40459804ca026408320288820c40b2205505028220c108a049700ca)]),(2903870837636,[(12,0xd0036100ea00f50039803c481e220f10878421c1082048b0143)]),(50252489982597,[(13,0x1a002c800e200a821530058885c408618090883822540902029500c3)]),(83293662446472,[(10,0x28107402690124500a2405110a88124220e084300c3)]),(262699289482,[(5,0x14102a044480ae2109024a)]),(80300215574796,[(3,0x5042a40510845)]),(6089359111181,[(4,0xe005e100e108b014a)]),(75983269964302,[(4,0x8846440b210850442)]),(20564876559251,[(8,0xc20260416811920218905c412e180100c6)]),(39654117259796,[(2,0x2a0030c0a)]),(73737232890645,[(2,0x281010847)]),(9110181493911,[(2,0x2a00f00c2)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN32.H1 := by
  intro m hm
  change m ∈ ([1284, 1296, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1284
  · exact verified1296
  · exact verified1184

end E19StarGroupb99ef16a1efbN33

namespace E19StarGroupb99ef16a1efbN34

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(101895332838530,[(23,0x680334011880bc101e0232a0134809a104d08228213408898024a012408920218a034441a208d1026828540922028100c8)]),(98084867048965,[(19,0x7000b400b9001c4015201a84154108a014481022815110b88454412a20430c068441c1412048100c3)]),(81958816566022,[(17,0x1a000c802e042e84094104a0425008a501120478a054423218110a0682114091e029700c7)]),(88223646288778,[(19,0x7001740078106c044e020a900b4102a0445008a600928029015c5012220d108488214409214030840)]),(9930598979852,[(19,0x70013400d8804c2026083302095006a402d0832821520489011c480a22170a058422c108e048f014b)]),(6089359111181,[(11,0x6100f0417300994044808a241110498600c281e108b050a)]),(44668470798479,[(3,0x60202208d0422)]),(73341433873299,[(11,0x6401308098205a0464c02e501520218905c422e084700c6)]),(38656213825813,[(2,0x301071206)]),(100903182414230,[(8,0xc10360412804f40269012c482611110142)]),(3065010308248,[(6,0x30811808b980043006110f0426)]),(56988047880345,[(3,0x540121815088c)]),(22376948761763,[(2,0x320030848)]),(82051861289252,[(2,0x308074025)]),(22086066873132,[(2,0x308151022)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(63568345956867,[(17,0x1c000c4006082e88054104a022cc026501320288820c40a2140705028220c108a049700c1)]),(74337614465924,[(16,0xc8036100f02134400a021d00b28047300b9022c441e20430c00821040922018b00c3)]),(9930506705164,[(16,0xd0035201684194106a013481224047120288834409a140b08858422c111e08470247)]),(23681546727693,[(16,0xe005e20070807820ba4035081a601328028903c442620930a078285410a2029500c5)]),(5617208044046,[(13,0x1900ca080d010a6019140b8905440b21415084282824110a04950142)]),(29360968008595,[(11,0x5081e8219280a9010c501224171046860543012028900c6)]),(10723276503572,[(11,0x7003340034400a023d009e601720428a00422120a010142)]),(100905438419862,[(6,0x340154807a0134500e20850886)]),(109764695687321,[(4,0xe002d00825003084b)]),(67757674947994,[(4,0xd000d100e240b00ca)]),(35293096919453,[(2,0x2880f0841)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29458159779202,[(20,0xe004e802310198203a804d102a809140299405c8112404314068901c441a208d10268505c142a088f0140)]),(1995694805507,[(18,0x31007820bc0805100a84174104a022cc0265013202888464410620550a038220c108a049700c1)]),(99626936996740,[(17,0x1c006d0036100ea00f5003a200500b2600f140789044441e210f0c008421c1082048b00c3)]),(41498138837637,[(13,0x19001a10550422600b20408a00c442e0a09044a821540902029500c3)]),(35447088155530,[(6,0x28205202b882144092180f0840)]),(9930506705164,[(4,0xa1065042a24050845)]),(23131793502477,[(5,0x18403a103410a2029500c8)]),(107869107169806,[(2,0x320190842)]),(59479889068818,[(5,0x14209a022c810621070c0b)]),(29345937195923,[(3,0x4422e18150144)]),(111328530676244,[(3,0x4421210850500)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN32.H2 := by
  intro m hm
  change m ∈ ([1092, 1288, 1160] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1092
  · exact verified1288
  · exact verified1160

end E19StarGroupb99ef16a1efbN34

namespace E19StarGroupb99ef16a1efbN35

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(32782011699715,[(18,0x31001820bc0806020288054104a022ca0264051140c8905c40b2205508838220c108a049700ca)]),(9058809088906,[(24,0xe002e800f020d8089c04154016a0054805a08150222808540229401480ae28091106888144212204910228500c210204950142)]),(27625466829068,[(12,0xd0036201704195006a402c480a22170a058422c111e084700c9)]),(94047336739853,[(20,0xe005e800b10038403c105d401a900d4206a0845011a5011202c890444426211310298503c21160a07042c)]),(40730178755982,[(16,0xd001e403310078407c101d1006808528058883c4232110b084282824110a04950142)]),(106209091670546,[(10,0x3100f840ac10360416841340299403c481a1109044b)]),(73341433873299,[(18,0x3200b9004c40261013040b8105a103d0432811920218a004482e21170c0482204108e028900c6)]),(108876238328597,[(4,0xc041d02028041050c)]),(48229871268758,[(6,0x38017808ba103d009a11110142)]),(92675207881880,[(11,0x64023011744098884440a218030a01828540932028500c7)]),(48191954890905,[(7,0x7001740055004a012c302a111900c3)]),(23777211409818,[(3,0x6402690114027)]),(89173462630813,[(2,0x380050448)]),(82163530502559,[(2,0x280950c03)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(30357570229124,[(19,0x6801b08078206c084d10028115300b9022c4822220f104586004280a110708438222c1082049100c3)]),(111821651485317,[(20,0xd001640071005820ca4035082a821130059402c81022217104086034220e0a15044a821540932028100c3)]),(100885714535304,[(17,0x1c006a4005102a840f410694004812a4049140289014442a20930a008441c1416084300c3)]),(9058807516042,[(11,0x70016900b4407a081502225005202b8a02442121403024a)]),(3875557214603,[(10,0x3800f900ca101d040e4043108c86014212e08970426)]),(9930607368460,[(8,0xa023c81224047120288834421a140b0423)]),(6089361731853,[(7,0x7002f080712088422c142a029500c8)]),(58522717956622,[(8,0xa043d010a6001140c84434210a0a090142)]),(37813749449619,[(4,0x9010c422e14150144)]),(29711415808789,[(2,0x22117050c)]),(109764606046361,[(2,0x28811014b)]),(41369397454234,[(2,0x280912809)]),(14449135062171,[(2,0x280810c01)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(59016082242946,[(18,0x38013a008c101d402690174209a044d0122600928049022480922811104688134282e088f0140)]),(107566013908355,[(19,0x700031001840ac08254016900b40459804c81064051120c8826440b218150a038220c108a028300ca)]),(66194349529988,[(21,0x18406c201e0822a0074208a0164c01e500720439011c4822210f0c008501c210e088b04208122c090e028b00c5)]),(45308308915717,[(18,0x38005a005c800e200a900d420aa014481022815110b88454412a20430c068441c112a048100c3)]),(17854902406026,[(11,0x70017400740889401480ae280911068812428061081024a)]),(36318886402316,[(4,0xa8014440a108b0423)]),(23137992710670,[(5,0x1900c9800422161085042b)]),(94232154637203,[(6,0x3200b40888905c301208470144)]),(59546397872917,[(4,0x9014c482e110d0148)]),(47529450881439,[(2,0x280851080)]),(31184014480800,[(2,0x2a0050887)]),(99644047333668,[(4,0xa02445002220d0884)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN32.H3 := by
  intro m hm
  change m ∈ ([772, 1282, 1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified772
  · exact verified1282
  · exact verified1104

end E19StarGroupb99ef16a1efbN35

namespace E19StarGroupb99ef16a1efbN36

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(67810203811202,[(18,0x38013a008c2066080e90134109a0244c012500920449010c441a2111104688134282e0a150140)]),(63877659099651,[(22,0x380018800c2056082e820940459804ca026408320288882441062059102a8601c282a110705028220c108a049700ca)]),(111828754007557,[(18,0x3400b9001c2015201a84154083a014481022217108a882544086180d088382824112a048100c3)]),(53911072512268,[(11,0x70013400d4805a08548122404712028885c4226108b0423)]),(14885454754061,[(12,0xc400d081a60052802890444212209308458285411220851014a)]),(64545340851091,[(14,0x3200b8105a10650222808d300b9405480862417108b86024108e028900c6)]),(47452038337301,[(6,0x2810112068815c221e108f014c)]),(92107089392534,[(7,0x50202804d120986034280610910142)]),(30601208987801,[(4,0xc801500825003084b)]),(23777209826714,[(4,0xa013cc006141300ca)]),(92711333266595,[(2,0x2240b044b)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111792681926018,[(19,0x7002740118203a804d08268113404898024a012408920218a034441a208d10268505c142a088f0140)]),(89956650059139,[(21,0x1c000c4006041284174105a022cc02650132041901445032241910418816440aa140705028220c108a028900ca)]),(23867832174085,[(17,0x1a002c800d082a8211402890204502a2217108a88254408611070840828241102048100c3)]),(35447088155530,[(11,0x7001684154088a0114c0125005202b8842428061081024a)]),(36318886435084,[(10,0x3100b5006a044c808e2405110b8444c211608470247)]),(111654554874893,[(3,0x6100e2113014a)]),(23137992612366,[(8,0xc8066101e6001108c8442c10ae04950142)]),(24295514362642,[(8,0xc20550116805328058902c420e110900c1)]),(73541149721491,[(2,0x3040b00c6)]),(83310996370326,[(2,0x2804d0142)]),(68532919971993,[(2,0x2a00900c3)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1995736744451,[(18,0x31001820ba20150412808b30099404c8106405110418816440aa140705028220c108a049700ca)]),(29292015688580,[(15,0x6801b08074400a0164c01e500720439011c501e220f108786004210e08410245)]),(94270960207365,[(16,0xd0016400682114083a0144c016500b20408885c4086180d0a0682824112a048100c3)]),(55238314167178,[(17,0x1c005d001e041a900b4102a02048102405714078821440921403084082814108a049500c0)]),(53910997020940,[(3,0x520166011110b)]),(40798885292558,[(16,0xc8066200f080f4807a080d010a600128078a064421a20590a0a82824110a08570142)]),(6703296860946,[(10,0x38015840aa014c8106405110418442c112e085700c1)]),(55955406259091,[(9,0x18205a046480862809104b86024108e028d0144)]),(1720949422612,[(7,0x5010a601111088811c302a11090500)]),(47303593661205,[(6,0x38009a004a04050082108f014c)]),(21739611370390,[(6,0x32017140684444212204830142)]),(67757674872218,[(2,0x282110889)]),(84353840143142,[(2,0x28809088a)]),(84191376061864,[(2,0x2880d0141)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(58828318975233,[(18,0x320098203c083d2032880d40809402c81322815120488404302a140b084582854090a029700c2)]),(94183166150019,[(18,0x380018800a20150216808b40259401c81062819120b8820c282a110705028220c108a028900ca)]),(21561477206916,[(17,0x1a006c201d401ea0074400a01648116220f104586004280a110708438222c1082049100c3)]),(6275646129669,[(18,0x320038802a4035082a821140289022c502a2217108a88254301a11070504822541092048100c3)]),(48109155353480,[(8,0xa103d041a5001140289014442a20930a00)]),(2461739322250,[(8,0xe002d40168205408894014441a1081024a)]),(83040394414475,[(4,0xa101c42321097044b)]),(6094996785421,[(4,0xc201d081a029500c8)]),(45632720222228,[(8,0xd000d4006808f110888424302a0a0b0142)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 584, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 584, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 584, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN32.H4 := by
  intro m hm
  change m ∈ ([1344, 1216, 1312, 770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1344
  · exact verified1216
  · exact verified1312
  · exact verified770

end E19StarGroupb99ef16a1efbN36

private theorem E19StarGroupb99ef16a1efbN32.checked : E19StarGroupb99ef16a1efbN31.H1 := E19StarGroupb99ef16a1efbN32.main E19StarGroupb99ef16a1efbN33.checked E19StarGroupb99ef16a1efbN34.checked E19StarGroupb99ef16a1efbN35.checked E19StarGroupb99ef16a1efbN36.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb99ef16a1efbN37

private def H1 : Prop := ∀ m ∈ [1092, 1104, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 832] ++ [m])

private def H2 : Prop := ∀ m ∈ [1284, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 832] ++ [m])

private def H3 : Prop := ∀ m ∈ [1096, 1216, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 832] ++ [m])

private def H4 : Prop := ∀ m ∈ [1160, 1288, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 560, 832] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1092, 1096, 1104, 1160, 1184, 1216, 1282, 1284, 1288, 1296, 1312] : List Nat).all (fun m => (([1092, 1104, 1312] : List Nat).contains m || (([1284, 1184] : List Nat).contains m || (([1096, 1216, 1282] : List Nat).contains m || ([1160, 1288, 1296] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb99ef16a1efbN31.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([832] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 560, 832] [1092, 1096, 1104, 1160, 1184, 1216, 1282, 1284, 1288, 1296, 1312] [8, 8, 8, 120, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb99ef16a1efbN37

namespace E19StarGroupb99ef16a1efbN38

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(75508798602626,[(20,0xe004e80230407808ca405d0826811328049041481124043110688414411a204d0c0b8505c142a09150140)]),(82508572379910,[(18,0x340019009c802e042e84094104a0114a022410b2045884643022140d048582114091e029700c5)]),(90972425358218,[(22,0x3800ba003c804e1027020d8082a402d041682054088a0114a00a410720409015c441a2109104288124280610810488)]),(11030387466508,[(17,0x1c004d0036201304095006a402d042a4091202389014442e21050a058422c141a0913014b)]),(2241059992589,[(9,0x18801c201d081a810912088824c3006108b014a)]),(97158138933654,[(18,0x3800fa00ac1036041301174807a08250202804f40269023480962413104284444140e04830142)]),(2857510193565,[(12,0xe0016802b20158105c0465400e8119208c8440c210608570246)]),(6117327054238,[(7,0x6100ea0052809882344092110f0425)]),(64684759389600,[(8,0xc403e200b081540268905c40a208450240)]),(5584722336033,[(14,0x3800b880ac4025400a9015420590424808e24011104844541432084700c7)]),(21277437133987,[(4,0xc203d4016181700c5)]),(73326929173287,[(2,0x2204700c5)]),(2442148348842,[(6,0x3201182069401c48020a0d00c5)]),(19887043617580,[(2,0x22213024c)]),(98583807410616,[(2,0x304010425)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 832, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 832, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21072721267969,[(18,0x320098203a80252016804d28019040c8132240910808814c302a108b048a8226410a60485014b)]),(54066266520962,[(17,0x1c009d00461032a0134809a0244a0124089202488444411a204d0c0b8505c122a088f0140)]),(46403299611524,[(12,0xc201d00b25005208b9021c441e18010a028421c122a08410245)]),(46248448172300,[(8,0xe0026801b100920238885c2116088f0247)]),(76186715205901,[(15,0x7002f10038403c105d2006840d280188424412620530a07824241116029500c8)]),(19289685236238,[(9,0x14807904344412208f102c8442c112e0857024a)]),(66332315517843,[(15,0x64013020b420ca0444811a404312048885c412e20490c0a85024108e028900c8)]),(97035573048214,[(11,0x5081e8101402694054811a4055104284444212204830142)]),(71646064518295,[(2,0x2810f044c)]),(11656894630301,[(2,0x2a0070881)]),(22240146801055,[(8,0xd00654016809540288905c4416210100c2)]),(29500387300768,[(2,0x224170887)]),(67157373491489,[(2,0x284012084)]),(101856533748004,[(3,0x5012211090420)]),(26814575762612,[(2,0x2808f2085)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 832, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 832, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21171510224129,[(18,0x320098203a4065102a821740269400c82064099108088124302a140b084582854122a0885014b)]),(28673808833412,[(16,0xd0036100e8801402c9401c822e408720238883c30021105084382454111608410245)]),(94820716021253,[(17,0x1a002c800e200a88114108a041d00a2500b20409014c442e20430c06850341412048100c3)]),(30104971969416,[(12,0xe0036082302114106902544092140108838282c1086049300c3)]),(36890475567630,[(15,0x6200f080f4401a0435010a500b20868821440b2110b084282824112e08570142)]),(64346292327189,[(11,0x7001340094800a0244420e180d0a068423c108a0491014c)]),(23937466817430,[(7,0x5201e408d202588824420210910142)]),(98171723818135,[(7,0x7000a820f40429010c41321415044c)]),(67207919058330,[(5,0x18400a40450122220500ca)]),(22353603663264,[(2,0x280870485)]),(31973001402657,[(5,0x1a00ba4055009220910487)]),(88047543859265,[(2,0x220910c0b)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 832, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 832, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN37.H1 := by
  intro m hm
  change m ∈ ([1092, 1104, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1092
  · exact verified1104
  · exact verified1312

end E19StarGroupb99ef16a1efbN38

namespace E19StarGroupb99ef16a1efbN39

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(103582425187845,[(19,0x6800b20038802c0415201a8811420aa084500a2408120298810c301a11070504824241112048100c3)]),(29732014246662,[(19,0x6800320139005c085d081282094022940448216408b108c86044281a090b044582114091e029700c5)]),(31927884951821,[(17,0x1c00bc400e100f01114806a10350422500512088884c4212108b04838224410a2029500c8)]),(63270158735886,[(16,0xc8066101f04074401a014ca01622091086881642216108505048221410ae04950142)]),(64346286045461,[(22,0x38009a004c4036101b04098083a2015041a8101402090434480622190c068503c2122108d050282414111a084d014c)]),(97158094439318,[(14,0x308078206c0825201e880f408094044811a404b10258500c212204830142)]),(36599072662679,[(8,0xc802e0816810f204c9010c482a211700c2)]),(59738169094297,[(5,0x1c005c083c812e24091104)]),(65008895868314,[(6,0x3080148089040c809e22051025)]),(82026642280861,[(6,0x38005810590104480a11030246)]),(72088029437342,[(2,0x310072087)]),(83812797944223,[(2,0x380171025)]),(84800640358692,[(2,0x241130444)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 832, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 832, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91265476109569,[(18,0x320098203a0405010a804d28019040c481221011042881243032108b050a82454110a0485014b)]),(2457194238852,[(15,0x6801b08075007a801d00b25005208b9021c48221087048a8222c1082048b0143)]),(82743905846152,[(19,0x7001b20058808a2055041a8107402694004820e4097204a9015c480a220b10248282c120e084300c3)]),(5536650703885,[(13,0x1c00bd0016200708074108a022c810a221310848824c2116048b014a)]),(72066260146702,[(15,0x6200ea0194401a0825010a22091047881642216108505048221410ae04950142)]),(38004849916436,[(9,0x1c00ca800d10028085202b88844421218150440)]),(102930505319318,[(9,0x120469012c420220850c0384244108e04830142)]),(15707251260567,[(6,0x3400b8402c102d401e019900c2)]),(31036239810975,[(4,0xa0154808624170880)]),(39945789707680,[(4,0xa0834810a180f0885)]),(23417023895841,[(2,0x3021700c7)]),(74053970101411,[(2,0x2181700c2)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 832, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 832, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN37.H2 := by
  intro m hm
  change m ∈ ([1284, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1284
  · exact verified1184

end E19StarGroupb99ef16a1efbN39

namespace E19StarGroupb99ef16a1efbN40

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(63892809094020,[(21,0x1c006d0036100f04118109a801d0426805928029045c4822220f0c0085014220e108705098222c1082048b00c3)]),(23131789308941,[(19,0x7002f40058801c201d2006840d410894044810a404512088884c421220930c018503c21160859014a)]),(45677981080078,[(15,0x6403310078203a0214a016410111048823c40b2108505048221410ae04950142)]),(31010236040083,[(6,0x320098804c2025081e404300c6)]),(97158077662102,[(10,0x2900f4207a0134822a408d202588214140e04830142)]),(54191317427351,[(6,0x2901342029010c4202089900c2)]),(46515046849688,[(13,0x15003a10448102404110888811c30061403088784244142a04990142)]),(22240146794911,[(8,0xa084d012a805520218905c4202204b0c03)]),(23176908380449,[(4,0xa024441221415088a)]),(49066512455972,[(2,0x2a00500c9)]),(20550371040039,[(3,0x52032204700c5)]),(64014799504298,[(2,0x280492045)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 832, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 832, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38745639816074,[(20,0xe002e800f20138409a802d082a820b4102a0114a00a410720409015c4212208510248500c21020911024a)]),(81399131644172,[(9,0x1410a90244808e2405110b884142816108b0506)]),(19289685137934,[(18,0x320198803c203e080ea01941079403c821a241911048823c40b2110b05048225c10ae04950142)]),(22766451024145,[(18,0x38015a00ac805e202b04134209a085d010e501720859021c80a2220508858421c112e084900c3)]),(83986778588051,[(20,0xe002d081e8111280a902348086240f12048845c412e20490a0a85024211a090904468211c051a028900c8)]),(55803194522132,[(11,0x50212808f402794054421220510a0984424140208810142)]),(85510117841814,[(9,0x1a00aa103d021e804d120988214140e04830142)]),(49616808142234,[(4,0xa0245009e240b1102)]),(22240146788767,[(4,0xa0455012a220b048b)]),(93046977567012,[(5,0x18403c0855400a804b00c9)]),(55734743128871,[(2,0x20a1500c5)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 832, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 832, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3302989833473,[(23,0x6401304078107a4065042e80852805904648132405912048885c410a18150a058422c142a0915044c821640932029700cc)]),(68359926070658,[(16,0xe004e80229013440aa084d0122500920449010c441a210510468505c142a088f0140)]),(36080303605123,[(15,0x7000310014402a102ca026410d20288905c41321807050282414108a028900ca)]),(50798756144645,[(14,0x340054806a2045082a821120859020480a6221710408441c142e028100c3)]),(100335957672840,[(3,0x5200240950421)]),(6074580470155,[(20,0xe003e8007080f4804a201d080e810728019044480862405110a88464300a140908888425c142a048b00c2)]),(5539605885197,[(7,0x62007080742068842411220851014a)]),(55025436862990,[(7,0x620168085208684434110a0857024a)]),(58499025437587,[(3,0x5023220970144)]),(64346292196117,[(2,0x281010422)]),(59123988476822,[(2,0x2810f2046)]),(45394318435479,[(2,0x2810f044c)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 832, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 832, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN37.H3 := by
  intro m hm
  change m ∈ ([1096, 1216, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1096
  · exact verified1216
  · exact verified1282

end E19StarGroupb99ef16a1efbN40

namespace E19StarGroupb99ef16a1efbN41

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2546389848579,[(19,0x6200f04178100a2015081682094045a012ca00e410d20288905c410620550a0b8220c108a049700c1)]),(99077181182852,[(18,0x3800da006c201d401ea0074400a0164a00a2411110786004280a1087048a8222c1082048b00c3)]),(82469212205960,[(18,0x3800d9002a8015102a840f40269041c812e409512078882c4092140f05058241c1086049300c3)]),(108579751606804,[(20,0xc4056100304035001a2005011e804f280a9040c810a405710848821440a21815084282804120208810142)]),(15141239559062,[(8,0xe005e802a840f108088214210a08470241)]),(27802098836631,[(7,0x68016840541078845c282a08490143)]),(81698951830680,[(5,0x1900bc8044480e10910142)]),(88604131107100,[(6,0x308174206a02344416180f00c3)]),(38062278068637,[(7,0x7000a820f20428605c210609170148)]),(57390696010143,[(2,0x240431105)]),(92722347840928,[(2,0x320150443)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 832, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 832, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72688883766148,[(20,0xc8036201b08078208c084d10028087402ca011ca00a411711078810c30021405048a8222c1082048b00c3)]),(23131790881037,[(16,0xe005e200708074806a10350422500512078884c4126140f04838224410a2029500c5)]),(2315978844686,[(12,0xc8065201e820340428905440b21085048b8221410ae04950142)]),(64346290098965,[(12,0xe0026801304094800a0104821a2403110c86034211e029900c8)]),(97054998436758,[(16,0xd0055201e880f4207a0134811a404b10428500c22221091050682434108e04830142)]),(106966592398487,[(7,0x70016820f204c9010c22260a0700c2)]),(81699284718744,[(12,0xa102500924081202089064440e208510288600c221e0a150488)]),(103717287375001,[(2,0x250030507)]),(38046177169821,[(11,0x7000a880f4107a024482264041120288244300a11030246)]),(110201077010847,[(2,0x28095050b)]),(22353603661216,[(3,0x48086110f0443)]),(75953461799201,[(5,0x1a00ba102c82120a19044c)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 832, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 832, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(85973059274245,[(19,0x6800b20034806a20450832841540289020480a62095102186034220e10950504824240902029500c3)]),(64877026169736,[(16,0xe0036202304118108a200d009a4107204a88124281e110105018241c1086049300c3)]),(83825599777674,[(16,0xe002e1026900b4407a0445008a500520839020480ae210910428812428061081024a)]),(102296629129485,[(20,0xe0046200708074806a1035022280914028940144822210910498422c14220907044882144052a029100c8)]),(55101135301134,[(11,0x640328817404290434482a205308868285c110a08570142)]),(72231631345937,[(12,0xd0055082e808740249042c812240491209884643006089700c3)]),(62234313939730,[(7,0x50212808b12068503c112e084b0141)]),(58085978309523,[(2,0x281190c0a)]),(64460108829461,[(2,0x281010506)]),(100800067322774,[(2,0x3040d0142)]),(31149695112608,[(2,0x380150443)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 560, 832, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 560, 832, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 560, 832, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN37.H4 := by
  intro m hm
  change m ∈ ([1160, 1288, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1160
  · exact verified1288
  · exact verified1296

end E19StarGroupb99ef16a1efbN41

private theorem E19StarGroupb99ef16a1efbN37.checked : E19StarGroupb99ef16a1efbN31.H2 := E19StarGroupb99ef16a1efbN37.main E19StarGroupb99ef16a1efbN38.checked E19StarGroupb99ef16a1efbN39.checked E19StarGroupb99ef16a1efbN40.checked E19StarGroupb99ef16a1efbN41.checked

namespace E19StarGroupb99ef16a1efbN42

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
skip 40,
finish [(39760127632641,[(16,0xc8026080e808540269400c902a41031404884044092181508458245410a60485014b)]),(38256357817730,[(17,0x1c009d00462032a00d4089a024500a660092044901245022240d10468605c120a088f0140)]),(94672387868035,[(21,0x1c000c4006102b02095005a043501166013280992054821a4051120c8826440b220550c038441c108a028300ca)]),(2901714965508,[(9,0x1a006c201d400e601720438903c210e08410245)]),(90933738112517,[(15,0x6801720038802c2015020e8053208390204442a20430c048441c1212048100c3)]),(5758109944714,[(8,0xe002ca00a4081202b8883442120857024a)]),(20444284657932,[(10,0x380095006a044c900240511102884142226108b0447)]),(4718433842189,[(2,0x2808b110a)]),(71516504332814,[(4,0xc8064821a2059044b)]),(22379767694227,[(4,0xc1024502e111100c8)]),(10080318857500,[(2,0x2481100c3)]),(79892906598946,[(2,0x2500f0446)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(2203886079233,[(19,0x6401304078107a402d010a600328019205482064043140a860542816108b048a8214c090a029700cc)]),(62864372940162,[(19,0x700274011900ca405d08268113404898024a012408920248a044441a208d0c0b8505c122a088f0140)]),(94912763429379,[(16,0xe0006200308154205a022ca026410d20288906441321807048282114092e028300ca)]),(49701792551812,[(9,0x142089045c4822220f11038421c111608410245)]),(108523108213381,[(12,0xd0056100a841540839802c8102221710408441c0932028100c3)]),(10158319438730,[(8,0xa402d082a500520409015c42121403024a)]),(568563882379,[(6,0x3800fa001a4025020e2405084b)]),(12129899028748,[(9,0x18804a023c90024091120288814420a108b0447)]),(4718461497613,[(6,0x2840d24028844c41261807014a)]),(53925895350798,[(4,0xa043c221a0897042b)]),(29711415939861,[(4,0xa0404900a21170422)]),(76694607115158,[(7,0x4900e408d202a8a034482611110423)]),(80380860487964,[(2,0x2808d0882)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(11,0x180180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(81540496805121,[(17,0x19004c101e041e900b40269400c902a4103140a88404302a108b048a8214c090a029700cc)]),(48020965971330,[(21,0x1c009d006680230407808ca40450826811330049402481124049140888834409a18170a0b84244120a028100c7)]),(71142269424516,[(11,0x6101b08078109a0164c01e4117110385014210e08410143)]),(99734126102021,[(20,0xd002e400710058402c0415201a84154083a0144820e40811404890644086180d0883824241112048100c3)]),(31381281690374,[(11,0x68003200b810bc044d08126001240588464281a08450247)]),(100090829250828,[(14,0x380098804c20260812480120489011c480a220510828811c2116088f0247)]),(62720402921998,[(9,0x18803c205e080e600128078882422160897042b)]),(33033310807184,[(7,0x7001b200d408192024811240550422)]),(20915308237589,[(5,0x1c00490434481a08450148)]),(50202737127830,[(10,0x3800f880bc082502024807204690154482611110142)]),(28780042227865,[(2,0x250031204)]),(13882678644122,[(2,0x21413044a)]),(79964507029919,[(2,0x302131025)]),(63619607500192,[(2,0x302150449)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(46356124712193,[(18,0x3800f9004c101d2032808540269400c902a4103140a8814c302a108b048a8214c090a029700cc)]),(30425559223682,[(17,0x1c009d0045202684134048a014c81124049140888804411a204d0c0b8501c120a028100c7)]),(73341292548996,[(15,0x6101b0807402c9803c822e220f11038821c300214050843824541082048b0143)]),(47289893824005,[(14,0x310058402a105500a2500d20839022c50062419110b8441c122a029500c0)]),(94270960241546,[(6,0x3400748059802480ae1081024a)]),(11030018337036,[(15,0x6801b10094805a1065009a4811202389014440a204d0c058502c2116088f0247)]),(22310647542029,[(5,0x1c00b9400c900a208b0445)]),(1225067112974,[(5,0x1900c90434482a0897042b)]),(97606937090966,[(8,0xa103c900e408d202a88214221a08470241)]),(83876864992407,[(5,0x18105a10150132600100c2)]),(99133351383193,[(3,0x4c02a2055088c)]),(9045503432090,[(2,0x280911205)]),(35846167218589,[(2,0x280910881)]),(19639142387104,[(3,0x4c006110f0449)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(72744403782913,[(19,0x6401304078107a402d010a804d2801920548206281510808814c302a108b048a8214c090a029700cc)]),(39224872949122,[(17,0x1c009d0045202e811340489402481124049140888834411a20430c0b8505c120a028100c7)]),(29350257792004,[(14,0x3080d8403a0164c02e410720438883c411e18010a02824541082048b00c3)]),(90938032031237,[(7,0x6801710054806a041cc016048100c3)]),(54138735790986,[(9,0x1c005d001d02226009202b88424280610810240)]),(55628656779532,[(6,0x24801204888814420a140b0845)]),(13510930772237,[(7,0x620070807404598014900a20910145)]),(37989987195406,[(15,0x6800f20198803a0435010a600120868a064410a205908858225c10ae04950142)]),(47303593562901,[(2,0x281012402)]),(23918048981910,[(6,0x2804d24039023480aa22090888)]),(101470233601175,[(5,0x1c005a404c80861415044c)]),(17842673847706,[(5,0x140279405c44162109044a)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 560, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 560, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 560, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb99ef16a1efbN31.H3 := by
  intro m hm
  change m ∈ ([1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1104

end E19StarGroupb99ef16a1efbN42

private theorem E19StarGroupb99ef16a1efbN31.checked : E19StarGroupb99ef16a1efbN0.H4 := E19StarGroupb99ef16a1efbN31.main E19StarGroupb99ef16a1efbN32.checked E19StarGroupb99ef16a1efbN37.checked E19StarGroupb99ef16a1efbN42.checked

private theorem E19StarGroupb99ef16a1efbN0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := E19StarGroupb99ef16a1efbN0.main E19StarGroupb99ef16a1efbN1.checked E19StarGroupb99ef16a1efbN9.checked E19StarGroupb99ef16a1efbN18.checked E19StarGroupb99ef16a1efbN31.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := E19StarGroupb99ef16a1efbN0.checked
