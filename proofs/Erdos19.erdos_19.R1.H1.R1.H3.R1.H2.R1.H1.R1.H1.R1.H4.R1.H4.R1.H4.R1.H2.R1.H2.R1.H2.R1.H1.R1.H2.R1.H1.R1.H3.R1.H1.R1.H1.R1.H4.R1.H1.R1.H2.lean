import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupc780dc7adf61N0

private def H1 : Prop := ∀ m ∈ [560], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 322] ++ [m])

private def H2 : Prop := ∀ m ∈ [580], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 322] ++ [m])

private def H3 : Prop := ∀ m ∈ [704], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 322] ++ [m])

private def H4 : Prop := ∀ m ∈ [800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 322] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([560, 580, 704, 800] : List Nat).all (fun m => (([560] : List Nat).contains m || (([580] : List Nat).contains m || (([704] : List Nat).contains m || ([800] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([560, 580, 704, 800] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupc780dc7adf61N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupc780dc7adf61N1

private def H1 : Prop := ∀ m ∈ [3088, 1104, 1092, 2816, 1312, 776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [3136, 1168, 1284, 3104, 580, 772], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [3200, 1216, 2624, 704, 1184, 1154], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [3328, 1296, 2688, 1096, 1288, 584, 642], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([580, 584, 642, 704, 772, 776, 1092, 1096, 1104, 1154, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 2624, 2688, 2816, 3088, 3104, 3136, 3200, 3328] : List Nat).all (fun m => (([3088, 1104, 1092, 2816, 1312, 776] : List Nat).contains m || (([3136, 1168, 1284, 3104, 580, 772] : List Nat).contains m || (([3200, 1216, 2624, 704, 1184, 1154] : List Nat).contains m || ([3328, 1296, 2688, 1096, 1288, 584, 642] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupc780dc7adf61N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([560] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 322, 560] [580, 584, 642, 704, 772, 776, 1092, 1096, 1104, 1154, 1168, 1184, 1216, 1284, 1288, 1296, 1312, 2624, 2688, 2816, 3088, 3104, 3136, 3200, 3328] [0, 0, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 1568, 480, 582, 388, 1568, 484, 400, 0, 0, 0, 408, 0, 0, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupc780dc7adf61N1

namespace E19InsideTwelveTwoGroupc780dc7adf61N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49034178607106,[(25,0x1a004c8066202f08198203c0465401a88154089a024500a660092044888444222208d0c0a8505c24221057082882854122a088f0121)]),(19385665250308,[(22,0x3400d9007c201e081aa0074400a104501168059300b9205c822e405712088822c24261043048a8222c0916028b0121)]),(29981024495109,[(17,0x1a002c800e200b01054806a1054c016410720458885c4102180d0a0c8285c120e02810129)]),(24416958524806,[(13,0x18808c044d0812811940449202c48062217108186044281a1217050a)]),(17803909017992,[(11,0x6081f011548069205c812a4057120288854282a0a030247)]),(41487565851657,[(7,0x610069005408890124302a0493014c)]),(109530977471370,[(14,0x320138409c04150222500728029015c441a210910428243c092a02810122)]),(5107153744909,[(10,0x310035009a40351022840d280190114482221130508)]),(98412928576782,[(3,0x5010650010442)]),(91458411299731,[(3,0x6081280592801)]),(112003663282710,[(2,0x290110442)]),(100629205524895,[(2,0x3100f0244)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49034178608514,[(25,0x1c009d006680232019840cc101e0232a00d480ba044d0122805330049022444222111104686054282e1211082882414111e02810120)]),(107356502131971,[(23,0x7000310018400c105e0412a0154205a04550116804b30099404c902a410d202889054422a20830c0384854120a04970141)]),(47425493439492,[(17,0x19007c084d400e8411408ca0264a00e4817208b9021c80ae24110a028481c2086048b0121)]),(47573227316741,[(10,0x3400b8802c0415201a8415208390204442e104d0129)]),(54169402943751,[(5,0x1a00b9202c422a12030244)]),(41350126898185,[(6,0x3020f48029202c809224130249)]),(83142698404746,[(8,0xc0414a00e5005202b8883442121057024a)]),(75475897594893,[(9,0x1a002c400d081a5003240290114482222150445)]),(72024652655118,[(4,0xa020c821a22090442)]),(106393497624080,[(2,0x301152404)]),(38174880534681,[(4,0xc083e020e2409044b)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89764047750531,[(20,0xe0006802b20158800c20060412840b4105a012cc026501320869024c80a2211910418601c242a09050141)]),(29981041272325,[(21,0x1a005c800e200b08058082a4035082a821130059041c810222171040860342832104d050b8245405020257012a)]),(85981002968454,[(21,0x1a000c802e081b02138089a10250412811940229800ca022480b12018885c420620830c088485c208a0a17048a)]),(91919598291594,[(11,0x6101f020d8082a042c810240571106884242806028d0122)]),(101726737708045,[(12,0xc400e100f041748019400c900a40852022890444212140f012c)]),(46194927964303,[(11,0x60202a017402b9200c808a140309058412c142609110129)]),(45945516165906,[(14,0x320158807c082e021290134100920448216404b11008242409060281012c)]),(73842602935187,[(5,0x18804c1025023224090142)]),(89799446476192,[(13,0x18807c1055400a810b40269805c82162417108b84824140a04810144)]),(1347864877345,[(10,0x3800ba00bc205d400a5003204188824302a04890123)]),(81439828447780,[(6,0x380058103a802420b20a010248)]),(92928434441643,[(2,0x3800d0a08)]),(83650096632241,[(2,0x380152404)]),(3352939072584,[(2,0x380031202)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89764047750531,[(19,0x7000310018400c0825100a840b4105a022d00965013208690144482e211910418601c242a09050141)]),(36121139647492,[(22,0x308078206c084e022aa0074400a104502328099402c94014822e40871208884544116140509098481c208609150143)]),(91560142742277,[(17,0x18802c1066020a900d420aa08448216408120298885c4102180d050b8241c05020257012a)]),(94264123984905,[(21,0x1c002c200e081f020f4802a08550222805524059044481164049120988444302a1413090c8244409260299012a)]),(47958326315914,[(10,0x308138082a0444a00e500511068500c20ae04950122)]),(12421280539404,[(18,0x310098400a8055401a8815408aa025500aa4801202389014442e210510428603428160a010123)]),(13903246767117,[(4,0xe005d081a4805110a)]),(45636373588494,[(12,0xa800d100682032800904348102405311048482420960885024a)]),(833943132304,[(6,0x31013500b8414c141e04950147)]),(1930693348114,[(12,0xc403e041701094206a014c902e240d10858503420960897012c)]),(21494195655573,[(5,0x1c004c1025201e104d0446)]),(24042220818966,[(2,0x281010442)]),(91869622906266,[(2,0x250170509)]),(5379821078955,[(2,0x3800d0505)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(63238346506755,[(22,0x38001a00ac8056200304014402a08250116804b30099404c812a405111048846441061807090a82824120a04970141)]),(37015699100676,[(22,0x3400d9006c4036100f040d8109a2005020e80994043a011cc02e4817208b9015c411e140509098410c122a048b0121)]),(44275527624197,[(19,0x6800b20038082a405504228107404a9041c81162217104086034282a120d050b8241c092a0257012a)]),(67807150607369,[(12,0xc200e041e900540889800481164049110c8605428260493014c)]),(56949523155722,[(14,0x3800b8407c0415101e810b402598024a00a4807202b88424280610570122)]),(36840278141454,[(12,0xc801e201708074101a0434a002410d2040850542412104b044b)]),(833940512272,[(7,0x6081b0115480a8885420a60a0f0147)]),(63537702112018,[(14,0x38015820ac082e0212901341009202c8216404b110088424112e0281012c)]),(24042225537558,[(3,0x6802a804d0442)]),(39082327879066,[(2,0x30109280b)]),(37022930285984,[(2,0x260170443)]),(27729702164769,[(3,0x6042e50150126)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73271641474307,[(17,0x1c000c4006100304178104a20150216808b40259401c80a6241510418481c120a04970141)]),(37218772096004,[(21,0x1a006c803e100f040d8109a801d10028411408ca026500b250052045890444116140509098410c122a088b0121)]),(61867692172805,[(18,0x340059001c4016020a900d420aa0844a01a408b20298885c4102180d0a0c84834142e0907012a)]),(29430527590663,[(19,0x700134017900cc10460232a0134101a044d01268053240b9202481024057104085014240604890124)]),(32691472829449,[(14,0x320018401c103e041e9005410aa0444901624130c0a8504c09260299012a)]),(83142698404746,[(13,0x1c005d001e102701055005a0444482a220d0c078415c092a028d0122)]),(5109305422093,[(7,0x7002f10034806a1034900a0891014a)]),(45672075102734,[(4,0xa020c808222090442)]),(91869622906266,[(9,0x18800a802d0422809140278902c440a10530509)]),(20704454269212,[(4,0xc0405100a808d0c07)]),(74240926458271,[(6,0x30419408aa0154300e0a170244)]),(89790898441632,[(8,0xe0056082b010b41068882420a20a050443)]),(106894539364641,[(2,0x248090823)]),(32045456392494,[(2,0x248171107)]),(22223473156529,[(2,0x288151105)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N1.H1 := by
  intro m hm
  change m ∈ ([3088, 1104, 1092, 2816, 1312, 776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified1104
  · exact verified1092
  · exact verified2816
  · exact verified1312
  · exact verified776

end E19InsideTwelveTwoGroupc780dc7adf61N2

namespace E19InsideTwelveTwoGroupc780dc7adf61N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46835683835266,[(25,0x1a00cd0046403304078100c0465401a90174109a0244c01240892021888444222208d0c0a8505c24221051050a82454111e02810120)]),(89764047750531,[(17,0x18800c08250816820b4045a012cc026501320869025480a2211910418601c242a09050141)]),(109530977471370,[(23,0x6800f20138801c0836020a8415408898024a00e500520839020480ae220d10848821430061403082b8243c092a028d0122)]),(13903246767117,[(17,0x1a002c804e202ea0134806a103504225003240290214808a2411110a8844c41261403012c)]),(45636370443534,[(15,0x6081f02098087a800d082a8203404194004821a241508258283c121e08850144)]),(90177541411727,[(13,0x18080a402d0112805724019043c481a22030a018482c20960a130444)]),(62516113810960,[(11,0x6801310138206a085d0206804724048484c142a0891024a)]),(21080136993553,[(4,0xa803c902204930142)]),(65482417319322,[(2,0x320134028)]),(100630279262623,[(2,0x224170c03)]),(28228003238432,[(2,0x20a090240)]),(6116742073507,[(2,0x281051201)]),(11071126307748,[(2,0x302072400)]),(30044416121129,[(2,0x290050243)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1168 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(13787702082688,[(21,0x1c00ac4056082b0217808aa803d0812805730089202c8222408320208881c422e180d04858222c090602870120)]),(90816157334914,[(21,0x1c009d006680232019880cc2066080f01195006a0244c0124089110888444411a1407082882454111e02810120)]),(102408699610371,[(20,0xe000620030801820bc0825403288054205a022d0096601328039043480a22219108a8820c120a04970141)]),(39327703795205,[(16,0xd0016400710058082a105500a6600b28069042c810220810c0685064142e04810129)]),(88719094951302,[(13,0x18206c084d0812808928089202c442e21190c0885034208a0a17044a)]),(72823647243273,[(19,0x6400308038207c083d022a80974024980049016411520459012c482618150a098244409260297012a)]),(110660270011405,[(15,0x7002f40058801a204502225003240290214808a2411110a8824c300e14030503)]),(19248094521870,[(7,0x6400ea00344019043420960a17024a)]),(73951431777808,[(2,0x288150127)]),(47477946188691,[(2,0x2240f0824)]),(101554007847446,[(6,0x3011740808904c20a208850125)]),(47841909973407,[(3,0x602028815120b)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1168 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1168] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1168]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 1168]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 1168] tree1168 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(48984959067264,[(18,0x38015900ac10552026805730089202c8222408320208881c421e180d090b8242c090602870120)]),(80967954728323,[(20,0xe0006802b20158800c2006041288054205a082d00966015280990434812a4051108c8601c242a09050141)]),(47573235705349,[(20,0xd0016400710058082a40350832841541089042c81022419110b860342832104d050b8241c11120281012a)]),(33204444835206,[(20,0xd00064017040d8109c044d08128209408ca0114c002501124058900c442e21030c088485c208a0a17044a)]),(32627073497225,[(14,0x3800fa007c403e101f01114802a04448116404912098280c092a0299012a)]),(21765468260746,[(17,0x1c005c203e041b01054407a0444c00e500728029201c80ae220d10848500c20ae04950122)]),(65427574204942,[(4,0xa200d04062419024a)]),(1827555642130,[(8,0xc403e0416900f40299204480a2140b044b)]),(68344524932371,[(4,0xe0026081288190440)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49034572479874,[(24,0xd0066802320198100c0465401a9013440aa044d012280533004902248086208d0c0a8505c142a0a11048a8223c091e02810120)]),(72171861706115,[(22,0x34015900ac4006100302094402a082d021a808b40259804ca026410d204a90144423220830c0384854120a04830141)]),(19420293403652,[(20,0xd0036401f08078109a801d10028119404ca0164c02e4817208b9015c4822208f09098410c122a048b0121)]),(47573210539525,[(19,0x6800b10058404c0415201a82114083a0254820e408b110b860342832104d050b8241c092a0281012a)]),(15099286785033,[(10,0x3100d4802a08549016408b120986054281a1219014c)]),(56960260574090,[(12,0xc04150096500524039015c4812220d10848500c20ae024d0122)]),(36842424380686,[(12,0xc402e100f01075001a200d040650012086890544412104b0442)]),(4467590417044,[(7,0x60212501710888485424060a010441)]),(94249436651673,[(2,0x2900b1083)]),(14651280907200,[(2,0x2240d0504)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 3104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 3104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 3104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 3104] tree3104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree580 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29552651058562,[(23,0x700274019a008c101e0232a0134809a2055042681134049a024500a6600920218901c411a18150a0b82844122a02810120)]),(1803117528451,[(20,0xe0006802b20158800c0825100a840b4105a022d0096601328099043480a2211910418601c242a09050141)]),(65165421749765,[(20,0xd0016400710058082a4035082a821140489802c821622171040860342832104d050b8241c05020257012a)]),(50788007390598,[(15,0x68003200b8206c084e0226811940249404448062217108185034242e104b050b)]),(70580466955528,[(15,0x7001b20058207a8015201a881530029045480ae240f110286004141609070247)]),(41487565851657,[(17,0x18401c083d200a82154088a021500aa6001280690454809624130a098486409260299012a)]),(35516712853899,[(9,0x1a001c203e040aa0074403a101c442a10490245)]),(5107153744909,[(7,0x62007080748068904442262093012c)]),(10452001499662,[(5,0x18805a800ca0021209024a)]),(62398000324112,[(2,0x310134081)]),(37149423143698,[(2,0x301090241)]),(10811055810844,[(2,0x221050249)]),(71661959493024,[(2,0x380150828)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified580 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 580] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 580]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 580]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 580] tree580 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(40188866045056,[(19,0x7002b4017900ac1055401e9013402b9202c8222404111038843c301a121704858222c090602870120)]),(89764047750531,[(19,0x7000340018800c2006041288054205a082d0116804b28099043480a22417108c8601c242a09050141)]),(74064593987077,[(18,0x340059001c4016020a900d4408a10550422805120859014c301a141908268241c11120281012a)]),(85972379479430,[(21,0x1a000c802e081b02138089a1025041281194044a0124a022480b12018885c420618110a068485c20960a17044a)]),(26600002041096,[(12,0xe0036081ea0054806a2054822a4057120288814282a0a0b0247)]),(59084055263369,[(10,0x3100f8088a04549016404912098280c092a0299012a)]),(12773954227082,[(16,0xe002e1027020d8082a802d400a811140429401ca00a220d0a018415c092a024d0122)]),(70735444681099,[(5,0x18407c0815201282070245)]),(15552516311309,[(2,0x31003110a)]),(107518117153298,[(2,0x28413012c)]),(50053013357078,[(2,0x248070828)]),(21487993826714,[(2,0x310015005)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N1.H2 := by
  intro m hm
  change m ∈ ([3136, 1168, 1284, 3104, 580, 772] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3136
  · exact verified1168
  · exact verified1284
  · exact verified3104
  · exact verified580
  · exact verified772

end E19InsideTwelveTwoGroupc780dc7adf61N3

namespace E19InsideTwelveTwoGroupc780dc7adf61N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46835784497154,[(24,0xd0046403308198203c0415401a88154100a0244c01240892021888444222208d0c0a8505c24221057082882854122a088f0128)]),(68397423635846,[(21,0x1a000c802e081b02138089a1025041281194044a0114c006480b12018885c420620830c0885034242e1045050b)]),(109657311939593,[(15,0x6400308034088a025cc002480b204590124482618150a098244409260297012a)]),(74541741181706,[(17,0x1a003c203e020a840b4106a042d0096500728029020480ae220d10848821420ae04950122)]),(109408068151822,[(19,0x6400f080f820ac081d100682034087a020ca002410d2040890544412208f0a0a8482420960885024a)]),(106387058350992,[(3,0x5402e0a0f024a)]),(107518159096594,[(11,0x6042b020b8084a10348216404b0c0b82424112e0281012c)]),(6136507404822,[(4,0xa804ca02a48070486)]),(91858882866586,[(10,0x34003820cc08154016804f280b9040c20a60a13014a)]),(91064608512284,[(3,0x5100a21050144)]),(83026282062239,[(3,0x500aa0917044b)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(66632979364992,[(22,0x38015880ac205e082b01155009a1025040e805730089202c8222408320208845c4106121708208242c111602870120)]),(46835649494402,[(25,0x1c009d004640331019840cc101e0232a00d4209a084d022680914029980248112404310468505c24020a15050882454111e02810120)]),(1803385832707,[(23,0x6200f04178104a80550816820b408aa022d00966013280992054821a4051120a8845441061417090a84144120a04970141)]),(29981036029445,[(14,0x3400b9001c4016100b0105420a9041c810222170a0c84134142e09150440)]),(73228471288071,[(12,0xe0026802e8113404994014902e409712088480c092204890124)]),(94264123984905,[(7,0x64003080381079202c811624130249)]),(56949555137290,[(13,0x1c005d001e101f01054085a012ca00e500524039015c441a2109024a)]),(9145616277899,[(5,0x1900cc0814a01224050440)]),(107209024645646,[(2,0x280831104)]),(9636477511184,[(3,0x4a0120a0f024a)]),(41320879493654,[(4,0xc045c4826210d0908)]),(91890023850138,[(2,0x224190509)]),(28226795845024,[(2,0x221170502)]),(88530385950123,[(2,0x304151109)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(11651362078082,[(28,0xe004e403320118808c101e042301198088a205504268091300494044822240892028888444222208d0c0a8505c24221051050a82454111e02810120)]),(107356504098051,[(23,0x700031001820bc08254016900b4402a082d0116804b300a9043481064051120a8845441061807090a82414110604970141)]),(27084528456708,[(18,0x3200f8206c084d400e8411408ca026500b26017208b9015c4822208b0a028481c208609150143)]),(55375117199878,[(14,0x320038109c044d401290094205a0114a02221030c088485c208a088f0247)]),(41487565851657,[(8,0xa40150222408b120986054112e0493012a)]),(36840277421454,[(8,0xc043d40068083280089054141e04950124)]),(80101857451536,[(8,0xa405508328103404b8885420a60a0f0127)]),(65060593624209,[(2,0x2810f280b)]),(91458411299731,[(2,0x310094207)]),(89302353320225,[(7,0x5202a840b40249020c808622090506)]),(90407761937956,[(2,0x310094082)]),(71598659745843,[(4,0xc404d00b24101110b)]),(66837082736181,[(2,0x25011110b)]),(12721739467717,[(2,0x2220b0242)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 2624] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 2624]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 2624]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 2624] tree2624 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree704 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5023820784768,[(17,0x1c00ac4056082b01155007a404d00ae601120829020c440e210f090b8242c110604830120)]),(64427785207170,[(27,0x700274019a008c806610330407808ca804d202688154209a084d022680914029980248112404310468505c24020a15050882454112a02810120)]),(72171844928899,[(19,0x6802b20158800c2006041288154205a08250116804b30099043481064053108c8820c120a08830141)]),(109145881617925,[(16,0xd0016400710058082a105504226003208590204442e209508268285c120e08810140)]),(85468030962697,[(20,0xc80061007040f8107a4015102a82154088a0154822a408b20248904c242a1055050a8244409260299012a)]),(56949588691722,[(10,0x3800ba003c203d0216405711068842428061057024a)]),(26737799700875,[(8,0xd000e040aa007208189014281210490440)]),(66675514126605,[(5,0x1c00bc400c48222113050a)]),(36840280467982,[(5,0x14401a020c483222090825)]),(89817028829337,[(2,0x301051204)]),(73852392805792,[(2,0x310054085)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified704 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 704] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 704]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 704]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 704] tree704 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92952539282560,[(18,0x301155007a041500ae60112405904448106404111038845c301a121704858222c090602870120)]),(55631877520770,[(24,0xe004e80232019880cc2066080f0119440aa084d0122600920449010c4422211110468605424221051050a82454111e02810120)]),(36987506394499,[(20,0xe0006802b20158800c2006041288054105a022d0096601328099025480a2211910418601c242a09050141)]),(91656778982917,[(8,0xd0016400710054404a0844821620810826)]),(67880030845961,[(19,0x6801f20018401a200d020a809740229402c9016408b20248904c302a1219050182444092a0299012a)]),(4172998576906,[(14,0x3800ba003c404e0826820d4085a012ca00a480711068842441021057024a)]),(110659867358221,[(5,0x1c00bc400d01162411110a)]),(36875579427342,[(9,0x18805c201d403280832800904344832104b0442)]),(833942085136,[(4,0xd0026081aa0170507)]),(21089667122067,[(7,0x7001704098105a0864820624090824)]),(36364171264532,[(5,0x1808c9405c820624110500)]),(30249723928991,[(5,0x18109a802d022a08970244)]),(90407762166052,[(2,0x302072400)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1154 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(66564260215936,[(21,0x1c00ac4056082b01155009a1024c02250112405904448106404111038845c301a121704858222c090602870120)]),(46835781877122,[(25,0x1c009d004640331019840cc101e0232a00d440aa084d020a809120449010c44222111104686054282e1211050a82454111e02810120)]),(1803115431299,[(20,0xd0056402b08018104a802d100a840b4105a022cc026501320869025480a22119104a8601c282e12150482)]),(26683345248901,[(12,0xd001640068809420aa0844c016500b20838885c241a0a17024c)]),(68386627499398,[(18,0x340018109c044d0412811940449404490162403110b8820c3022140d090b8285c122a08950125)]),(83269032872969,[(11,0x7001f20018401a0444c002480b20459012448260493014b)]),(39162233293706,[(2,0x3020d024a)]),(9707537015052,[(2,0x310091202)]),(65530623306254,[(3,0x51006410d120a)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1154 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1154] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1154]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 1154]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 1154] tree1154 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N1.H3 := by
  intro m hm
  change m ∈ ([3200, 1216, 2624, 704, 1184, 1154] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3200
  · exact verified1216
  · exact verified2624
  · exact verified704
  · exact verified1184
  · exact verified1154

end E19InsideTwelveTwoGroupc780dc7adf61N4

namespace E19InsideTwelveTwoGroupc780dc7adf61N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90816148946306,[(23,0x680334011840cc101e040301194109a023cc01240892021888444222208d0c0a8505c24221051050a82454111e02810120)]),(19395303572867,[(20,0xd0056200308018104a20550816820b4045a012cc026501320869025480a2211910418601c242a09050141)]),(47573210538757,[(21,0x1a002c4016083301054806a1065082a821140839041c81162419110b88204301a1419050b8241c09320281012a)]),(6824772480390,[(19,0x62023040d8109c044d08128209408ca0225008a600324058900c442e2103104185034242e1045050b)]),(94195404508169,[(9,0x18401c083d200a8111300090124482612190249)]),(74223664082190,[(12,0xd001e20168803420aa043ca0024081120a85054209608850124)]),(10726786370322,[(14,0x301094807a204d00a6500b240b9042c4402210b08258225c09060281012c)]),(59812555162515,[(6,0x3040944009400c820612050824)]),(39093064773018,[(2,0x250170509)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64427878274434,[(21,0x1c009d006680232019840cc101e0232881540489802481122111104686054282e1217090884144111e02810120)]),(109145882666501,[(18,0x340059001c0816020a900d420aa014cc016410b204088204301a141908268285c120e02810129)]),(41412402875401,[(20,0xc8006201f08038207c083e021e8111402a98004822a408b20248904c302a1413090c8244409260299012a)]),(74346605382538,[(18,0x3800ba003c804e1027020d8082a203ca00e500520839015c42122085082b8243c092a028d0122)]),(101864179609869,[(21,0x1c008c400e100f02118088a40351022840d4088a024500a25003240289044422620930a0182844112202910128)]),(68368147252115,[(11,0x7001340098204a405510328409280190124482e12050823)]),(91112430647830,[(14,0x340158206c085d081e81014047a012c900e4055120984824121a08850241)]),(39057628107167,[(7,0x7002f0419404a9010c482e0a070242)]),(63017421904161,[(4,0xa4054821208990244)]),(30503063847458,[(2,0x320112409)]),(72609419198756,[(4,0xa041490021059050a)]),(18254981628197,[(2,0x280990820)]),(101724493909419,[(2,0x28083208c)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(48969926681728,[(19,0x7002b200f820ac0455401e9013402b9803c8222408320208881c421e180d090b8242c111604830120)]),(54579658884483,[(19,0x700032019900ac2006041288154205a08250116804b30099025480a22119104186014242a09050141)]),(12388863616517,[(17,0x1810bc0415201a841541089802c82164081110b882042832104d050b8241c05020257012a)]),(99355582507526,[(14,0x3200b8206c084e0226a0094804a01149016240310818820c30221045014b)]),(53007608459528,[(14,0x380118207a8015102a480320499015c480a2205108285054141609070247)]),(15099286785033,[(18,0x320018207c083d042a8111402a9800490164115204590124482618150a098486409260299012a)]),(98412927003150,[(13,0x1c001c201d10068203404190434482a22090a0a8482420960885024a)]),(107380630391570,[(7,0x6040301094206a022c90220897012c)]),(21087519638419,[(4,0xc1025023280990824)]),(45836563718297,[(2,0x320050507)]),(2636096998683,[(2,0x30107440b)]),(21462220841375,[(4,0xa205500aa0a170129)]),(27729702164769,[(4,0xc2025400a90150126)]),(36531424002340,[(3,0x5020a20910440)]),(79736439261611,[(3,0x61006810d0505)]),(17681344403511,[(4,0xa042d01062203050c)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1803385900419,[(21,0x1c00ad0056402b10018100c0455402a840b4105a020d00966013280990434812a4051108a8820c300e12150144)]),(80958853256196,[(22,0x3800da006c803e100f02135003a104501328059300b9205c822e405712088843c4116140509098410c1116048b0121)]),(17886556136965,[(19,0x6800b20038802a800d201a841541089802ca01a410b20458885c41021419090684134142e0895012a)]),(91003042388231,[(17,0x1c004c104540268203404998024a00a4817204b9015c482a18090a028480c091202810124)]),(88194128032008,[(13,0x1c006c103d201a4817208b9025480ae240511028841441260a0b0247)]),(59079751896073,[(12,0xc200e081f020f5000a4015042a805520458605414320493014c)]),(22699314623501,[(7,0x620070807280889044442a1803012c)]),(45670593858062,[(5,0x18805a020c90022209024a)]),(27228660522512,[(14,0x3010d500ba4055012e8057240490224442a141309098414c141e04950127)]),(72368157002514,[(4,0xc0424209608970140)]),(33149398188947,[(4,0xc10260212240f082a)]),(47853721129375,[(2,0x304190442)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10599210550659,[(22,0x38001a00ac8056200308018104a20150816820b4045a012cc026501320869025480a22099104a8601c242a09050141)]),(72164361014276,[(17,0x19006c4036100f040d8109c04351002808740239803c902e4117202b8822c240a1043048a)]),(44274835203589,[(19,0x6800b20038802c0415201a8419420aa0844a01a408b120c8885c41021419090684134142e0907012a)]),(20634432493831,[(21,0x1c004d005e40330411808ca080d01268053300a98024a00a4817204b9015c3012140509018242c091202810124)]),(70601941987592,[(13,0x1c006c103d201a8815300b9205c822e4057120288814282a0a0b0247)]),(65612422319113,[(9,0x18807c200d200a24130c0a8125c092a0297012a)]),(56949613857546,[(11,0x70017080f4407a102d00964807120a8500c20ae04950122)]),(5107156365581,[(12,0xe005e200708074806a1034c00a500320828885428060891012c)]),(1691607894542,[(8,0xc801d01064041120a888242412104b0442)]),(33183757337491,[(5,0x1810589024281210470144)]),(30296971750810,[(4,0xa0245009e22050509)]),(39057628107167,[(4,0xc084c300e04850129)]),(19431280938400,[(6,0x304158085a08344412180f0443)]),(71710167275809,[(5,0x1a00bc085d202a8047044c)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree584 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108408385322370,[(22,0x38013a008c8066080e88154109a0244c012501720449010c44222111104686054282e1211082882854111e02810120)]),(29290908222851,[(19,0x6802b20158800c2006041288054085a022d0096601328099020c80a2211910418501c240e08830141)]),(72162626016260,[(22,0x3400d9007c201e081b02135003a200508228119404ca0164c02e408b202b89044421e208b0a028484c2086088b0121)]),(97052064261637,[(17,0x1a002c800e200b01054806a10550422600b28069022c442e20810c0685064241a0895012a)]),(41487565851657,[(17,0x19000c200e081f020f4802a08550222805530009012c48261815090c8286409260299012a)]),(4173030558474,[(12,0xe002e800f080f8082a042d00965005202b8883442121057024a)]),(93070235644173,[(9,0x1c00bc400e0222900d42069400c48222113014a)]),(37198906272270,[(9,0x18805c201e020ea0034401a020ca00224191104)]),(53616939687440,[(6,0x31013808aa805d08320a0f024a)]),(45979875969810,[(2,0x2a0130140)]),(35735417479320,[(3,0x5401280490c01)]),(56649814151583,[(2,0x288150242)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified584 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 584] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 584]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 584]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 584] tree584 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree642 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92950391792768,[(18,0x38015820ac0455401e9013402b980449016411120418881c421e180d090b8242c111604830120)]),(64427951144322,[(23,0x700274019a008c806610330407808ca80352026821340489022444222111104686054282e1211050a82454111e02810120)]),(63386487227779,[(20,0xd0056402b10018400c08254016900b440aa102d0412808b40259804c821a4095104a86014242a09050141)]),(37013150536708,[(21,0x1a006c803e100f040d8109a200508228119404ca0164c02e4817208a89044411e18010a028484c122a048b0121)]),(12388863615621,[(12,0xc4016020a841541089802c9012410b110b8285c09320281012a)]),(73516158599431,[(4,0xe0024812e24110140)]),(9007824483208,[(7,0x6022a900d440a9025c480a22050505)]),(6303193762825,[(5,0x1410aa044481162413014c)]),(109726364961546,[(2,0x281111106)]),(57879421104397,[(4,0xc400d081a24111089)]),(89651956550158,[(6,0x3100b4201a020c482a22090442)]),(62475311668752,[(5,0x18809a040d00ae0a0f0448)]),(100107535246481,[(4,0xc0815010e210b0446)]),(39054406885791,[(2,0x30101440a)]),(30044416121129,[(2,0x2880d1084)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified642 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 642] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 560, 642]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 560, 642]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 560, 642] tree642 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N1.H4 := by
  intro m hm
  change m ∈ ([3328, 1296, 2688, 1096, 1288, 584, 642] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified1296
  · exact verified2688
  · exact verified1096
  · exact verified1288
  · exact verified584
  · exact verified642

end E19InsideTwelveTwoGroupc780dc7adf61N5

private theorem E19InsideTwelveTwoGroupc780dc7adf61N1.checked : E19InsideTwelveTwoGroupc780dc7adf61N0.H1 := E19InsideTwelveTwoGroupc780dc7adf61N1.main E19InsideTwelveTwoGroupc780dc7adf61N2.checked E19InsideTwelveTwoGroupc780dc7adf61N3.checked E19InsideTwelveTwoGroupc780dc7adf61N4.checked E19InsideTwelveTwoGroupc780dc7adf61N5.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupc780dc7adf61N6

private def H1 : Prop := ∀ m ∈ [3088, 784, 2688, 3080], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1168, 3328, 2816, 1216, 1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [1296, 656, 1104, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [2576, 3200, 1184, 2568, 776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([656, 776, 784, 1096, 1104, 1168, 1184, 1216, 1288, 1296, 2568, 2576, 2688, 2816, 3080, 3088, 3200, 3328] : List Nat).all (fun m => (([3088, 784, 2688, 3080] : List Nat).contains m || (([1168, 3328, 2816, 1216, 1096] : List Nat).contains m || (([1296, 656, 1104, 1288] : List Nat).contains m || ([2576, 3200, 1184, 2568, 776] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupc780dc7adf61N0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([580] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 322, 580] [656, 776, 784, 1096, 1104, 1168, 1184, 1216, 1288, 1296, 2568, 2576, 2688, 2816, 3080, 3088, 3200, 3328] [294, 0, 294, 0, 0, 294, 8, 8, 8, 8, 0, 0, 294, 0, 0, 0, 294, 0, 0, 294, 384, 384, 384, 1568, 480, 582, 388, 1568, 484, 0, 0, 1746, 0, 0, 0, 0, 1746, 1746, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupc780dc7adf61N6

namespace E19InsideTwelveTwoGroupc780dc7adf61N7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47384910673922,[(24,0xd002640331017840cc101e0232a00d4809a2055022680934048a014cc0124407210086054282e1057050a824440c0204870121)]),(22136533196292,[(20,0xd0036401f08078206a801d0822811940459803c880e4117202b890444116180509098410c122a06130145)]),(28332562359813,[(16,0xd0016200b01054806a10550122805322059042c442e20810c0685064142e09150129)]),(20551487958406,[(21,0x1a000c4046081b0113440aa10250232808940249085c82324045110b8840c410618110a068485c20960a15030b)]),(61784332272008,[(12,0xc2046022a900d4401a0124842e4115202a8903c442a0a030247)]),(40388079389705,[(16,0xc80061007040f4802a20150222808528068904c2826121904888184c092a0299012a)]),(159393362957,[(12,0xc400e100e900d420694044880a2411110a8844c41260a15012c)]),(97453006526478,[(2,0x2a0032800)]),(37561649834770,[(4,0xc402d00a6500b0140)]),(1848263979923,[(3,0x4422e048d0142)]),(4005132611736,[(2,0x3010f2801)]),(10085029623200,[(2,0x3010b0144)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92380586547713,[(24,0xc8066102b04078107a8035201a880d4086a0215009a4407208c90164480e210910428485c20960a19048c81864090e0297012c)]),(81229294910850,[(24,0xe004e80230407808ca404d102a81134049a024500a6410520218901c420a208d0c0a8505c242e0a15048a824440c0202810120)]),(8950211249411,[(18,0x380018800c105e041288054045a012ca00e4413208690144482e210d104c824140c2e04970144)]),(36670702525444,[(13,0x1a006c803e100f02135003a1044822e208b09028410c140209150309)]),(74065399289349,[(7,0x640071005420a9014c28320a09012a)]),(82124088782214,[(18,0x340019005c1036022684094104a0464a022440d208c8840c410618110a068412c142e09150147)]),(63433598317832,[(3,0x6102250010a0a)]),(66594493434889,[(10,0x3100f8401a1015040a811128069012c48260495012a)]),(73247093758858,[(9,0x1c005d001e041b010550059400c301e1057024a)]),(108646601476244,[(2,0x310155001)]),(73691976481302,[(3,0x6042ea00f0a01)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(50103797425280,[(17,0x1c00ac803e082b01155007a404d00ae600f210390414440e210f0c068485c121604890123)]),(46044922822018,[(24,0xe004e102304078082a804d202688154089a024d0122805330049080482224043120388234302a1417050a824440c0202810120)]),(52930659583235,[(19,0x700032019820bc0825102a82094045a012cc026441320288845441061805090a824140c2e04970141)]),(13592259765765,[(15,0x6042f01055008a4035082a821130059102c821620810c0685064242e0907012a)]),(99888074566150,[(15,0x64017040d8109c044d401284094104a04648232210310418412c122a0617014b)]),(17823236457736,[(10,0x30811440aa0434822a4057110a8841428020a0b0247)]),(10151509625865,[(6,0x3200140889104c48261413090c)]),(97313415375374,[(14,0x380039003c201e040e82034042910048412241511048482420960a09024a)]),(108067825050386,[(4,0xa10348422404b1100)]),(98593987690771,[(5,0x1440ca1064240a10490502)]),(74561741015188,[(2,0x288011108)]),(22039895040538,[(2,0x2600b0829)]),(105908610980124,[(2,0x308174206)]),(21080145900704,[(2,0x2840d0124)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 2688] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 2688]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 2688]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 2688] tree2688 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(56181020473346,[(23,0x680232019880bc2066080ea0134809a2055040280934048a014cc0124201202186054282e1057050a82454122206010243)]),(35338062497027,[(21,0x1a009c4006082e88054045a012cc0265013220a90824821a4051120c88464422a2083090a824140c2e04970141)]),(74913628199172,[(19,0x6401f08018109a803d400e9005404ca0164c01e4407208b9015c4822208b0c0285014240a10430480)]),(10843455529989,[(16,0xd0016200b04195008a40351022841541089802c8816410b10408603428320499012a)]),(29347530648966,[(22,0x340019005c4046081b02134808a102504128089402494044842e4119110b8840c410618110a068485c20960a17048a)]),(17824310199560,[(6,0x30803202b8903c442a0a0b0247)]),(5203707300489,[(15,0x6402b0803810ca4015100a8219404294034482618150a0982444092a0299012a)]),(17751579407373,[(9,0x19009c201d081a440520228885442260a15012c)]),(11310899905298,[(2,0x2840d0140)]),(84841469445011,[(2,0x210550142)]),(50922290989588,[(5,0x15001a2004a02e22110145)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N6.H1 := by
  intro m hm
  change m ∈ ([3088, 784, 2688, 3080] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified784
  · exact verified2688
  · exact verified3080

end E19InsideTwelveTwoGroupc780dc7adf61N7

namespace E19InsideTwelveTwoGroupc780dc7adf61N8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1168 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(9939411287168,[(25,0x1c00ad005e202b0817820ac085e022aa00f4204a015cc0225017220b9084482222207108b86034282e0a17048581824092e02870123)]),(47694148319618,[(22,0x38013a008c405e0232a00d440aa044d01268091402998024880e4201120386054280e1057050a824440c0202810120)]),(96911141471491,[(18,0x380018800c105e0412a0194402a022d0096501322099043480a22215108a8820c120a04970141)]),(90918034320774,[(19,0x68003200b8206c084d081281194044a0124a0224217208c8880c423218110a0684114142e0915030b)]),(70580425295112,[(16,0xc8016102288034207a04350126440f210b9045480ae240f1049850041406060f0247)]),(75572451478537,[(9,0x19000c200d0092500d20258904c302a02990124)]),(18148582894094,[(4,0xc201c411e104b024a)]),(74492631211536,[(2,0x34009024a)]),(37699170591506,[(6,0x3020b80849012c480e20830c0b)]),(103698790402580,[(2,0x308011084)]),(83151864475800,[(2,0x220870128)]),(92419378711066,[(2,0x340031045)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1168 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1168] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1168]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 1168]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 1168] tree1168 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91502806350210,[(22,0x34011880bc2066040301194809a044d011e805330049101c808624070c0a8505c20ae0a15048a824440c0202810120)]),(17746304271619,[(18,0x31001820bc0825102a808b40259804ca0264413208690144422a2083090a824140c2e04970141)]),(45924748404229,[(19,0x6800b10058082a4035083284154108a041d0122440b208589064442e20810c0685064142e0915012a)]),(2959251582342,[(22,0x310118206c084e022690114204a082502328089402494044842e4119110b8840c410618110a068485c20960a17048a)]),(35396053206280,[(15,0x61022900d440aa103d021a6017210b9045480ae240f110a8824c28020a0b0247)]),(71064724970766,[(7,0x6100e8203300094004808224150905)]),(64053008065298,[(8,0xd0046021288134206888044216104b0140)]),(37032065565587,[(6,0x3080144009400c422e12050122)]),(108945164210326,[(4,0xd0056081a12090124)]),(27098060499228,[(5,0x18080a0854301e0493012a)]),(30878015273760,[(3,0x6800610510240)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72433202937218,[(26,0x38013840ac101e0232a0134809a2055022680934048a014c8402410520218901c420a208d0c088505c20a20a15048a824440c0202810120)]),(96911141471491,[(18,0x380018800c2016041288054045a012ca0264413208690144422a2083090a824140c2e04970141)]),(50238254721542,[(19,0x6081b02138089a8025201284094104a0464a0224119110b8840c410618110a068485c20960915012b)]),(61681253057800,[(14,0x3800d8800c2045401a900d4406a103d021a804d210b9015c442a0a0b0247)]),(93193210693897,[(10,0x308038088a1015042a500d20258904c24320495014c)]),(55654924491658,[(8,0xc04154016820d22038603c20ae04950122)]),(44536861960718,[(5,0x1404294004880222090504)]),(4123888081040,[(5,0x18809a4055020644190127)]),(55291264361490,[(3,0x6201f02011203)]),(38906862543255,[(2,0x310134107)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(67698130959488,[(20,0xe0056202b0415808aa804d08128207402b980448422410511038845c242e104105038242c0c1202870123)]),(72044017078785,[(19,0x6403308158203c083d401281014042a0134c0122409108488214280e12170825828640c320297012c)]),(44395655379330,[(21,0x1c009d0046202f01195009a044d0126809140299101c8086240710468505c24021057050a82454122206010120)]),(3452653110531,[(21,0x1a000c401e082f0209500aa105d022a808b40259804ca0264413202888454410612150828824140c2e04970141)]),(85908207606788,[(13,0x19007c201e04268411280b91044880e4117202b89044411609150309)]),(31184432178693,[(9,0x1a005c800e100a821122059041c412a1419012a)]),(20568701382022,[(14,0x38013a000c802e102701134104a0224a002421720228885c4106140d050b)]),(93164603968521,[(9,0x1c007c80061006811140429082c822a2413024a)]),(38601891060362,[(8,0xc0415041a810b28019101c441a04950122)]),(14608814678411,[(4,0xa081c820624050245)]),(106109513017870,[(2,0x20a09024a)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91398517394691,[(17,0x18803c2006082f02014104a020d0096601328099104c841240511041848540c2e04970144)]),(74361724900356,[(25,0x1c006d0036401f08078109a803d400e8213404ca0164c02e441122039045c80ae241110878822c300a140509098410c142606130123)]),(54720187442693,[(19,0x6801720038802c2016020aa003420aa08450122600b22059042c442e20810a06841340c320257012a)]),(82330248162694,[(20,0xd00064017040d8109a80252012840b402494044842e4119110b8840c41061811090b8412c142e06170247)]),(21673699457288,[(15,0x7001b0811808aa4035081e600528009105c842e4057120788854282a12010505)]),(57980265434121,[(13,0x1c007c8006081ea001480294034482621010c0a8504c092a0299012a)]),(47319861299726,[(3,0x6201624150504)]),(72917912834834,[(9,0x18807c0425081a805320858842c301e104b0140)]),(54770531715220,[(2,0x340190145)]),(18508173981980,[(2,0x301010249)]),(52887383220894,[(2,0x2048d0121)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N6.H2 := by
  intro m hm
  change m ∈ ([1168, 3328, 2816, 1216, 1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified1168
  · exact verified3328
  · exact verified2816
  · exact verified1216
  · exact verified1096

end E19InsideTwelveTwoGroupc780dc7adf61N8

namespace E19InsideTwelveTwoGroupc780dc7adf61N9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65286334370178,[(22,0x38013a008c405e02329013440aa044d01268091402998024880e4201120386054282e1217082b824440c0202810120)]),(110349283005957,[(16,0xd0016400710054806a105500a2600b22059042c4102180d0a0c82824120e06170129)]),(90920181804422,[(23,0x68003200b8206c084e02268409408ca02250092600128089085c82322103104186044281a121708258285c122a06170147)]),(61784332272904,[(18,0x3800d9002c2046081e900d4401a0434c02a440f210a9045480ae2115104985004140609070247)]),(40312916413449,[(13,0x1c007c403e1007040f8087a2015010a500d120984864092a0299012a)]),(96916399830029,[(8,0xc400e100e840d20228903c42260a11012c)]),(63420344632211,[(4,0xc802482062417082a)]),(91662211627542,[(14,0x340158403c085d2022880f4047a012c88064055120984824090602850125)]),(109558248878232,[(4,0xc204c30060615024c)]),(38507872305567,[(3,0x6020240430c03)]),(74857406248352,[(5,0x1840a9010c20a206010240)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree656 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(97898194019456,[(17,0x1c00ac4056102f0415808aa803d2026805730089044480822207108786034121604890120)]),(39604028432897,[(20,0xd003e4033100f840ac101e041e900d4406a0435010a804d2203901644812210910428412c142a0487014b)]),(45907481247106,[(23,0x700274011900cc2066080f01195009a404d102a82134089a024500a66009202188234302a1417050a824540c0202810120)]),(3452636353923,[(11,0x7000310078104c04050412601322098601420aa0905030b)]),(109146692167173,[(17,0x1a002c800e200b0105420aa08450122600322059042c442e2081050b8241c0c2e0257012a)]),(55735809707398,[(10,0x302134204a082502324119110b884643022104b030b)]),(52988239250696,[(13,0x1c006c20460422881542079045c822a4057120788854300614010483)]),(31702781895051,[(8,0xc0815400e8807410a89014443210490245)]),(88656908262798,[(4,0xa800c8802410d0142)]),(107390080779539,[(4,0x8903c422e14150122)]),(56720484733462,[(2,0x301171209)]),(30513109260577,[(2,0x2840b0148)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified656 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 656] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 656]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 656]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 656] tree656 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47694148319618,[(21,0x1c009d0046202f01195006a404d022680934048a014cc012440721008901c302a1417082b824140c0202810120)]),(105707234493699,[(21,0x1c000c4006082f0209500aa04550116804b30099404c88264213208690144422a2083090a824140c2e04970141)]),(47425300765700,[(22,0x3200f8403c1036041aa00f5003a104502328099402c9803c88224407208b9015c4822208b0c0284814208609150245)]),(45924765181445,[(19,0x6801720038802c2016020a900d420aa041d0122805322059042c442e20810c0685064122a06170129)]),(29347530648966,[(16,0xe004e8003200b8409c103604270113420494044842e2217108186044281a12170825)]),(59667112039815,[(5,0x18208a1044a02e02810124)]),(40244166003721,[(9,0x19000c200e081f010f48029012c28260495014c)]),(70925141027342,[(4,0xc081d20162209024a)]),(109677000121872,[(3,0x6801204950127)]),(63420378219411,[(5,0x148049400c481e21170122)]),(71657638835616,[(2,0x240431104)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(28280266997122,[(22,0x38013a008c806610330407808ca404d102a808f40299802484024043110088234302a1417050a82454122206110140)]),(8950211249411,[(18,0x380018800c105e041288054045a012cc026501322099043480a22099090a824140c2e04970141)]),(48776631854597,[(17,0x1a002c800e200b01054806a1065082a821140289102c483220810c0685064120e0617012a)]),(99716274826630,[(20,0xd00064017040d8109c044d08128209404498004a0224217208c8820c3022140d090b8412c142e0915030b)]),(70601942073608,[(14,0x3800da00ac2046022a900d440a9085c822e4115202a8903c442a0a0b0247)]),(66701199150089,[(12,0xc8006201f08038207a2015010a600128069082c24320495012a)]),(142200615949,[(11,0x7002f10038403a10350422501120228903c142a0295012c)]),(3340875336206,[(12,0xc801e201708078103a100d01065001120a888242412104b024a)]),(2515477971730,[(2,0x3020b4807)]),(67249282352019,[(8,0xe002488124103082a84124140a02850122)]),(94628235462804,[(2,0x28801082a)]),(108876616475039,[(4,0xa084c300e04890129)]),(30877344173472,[(2,0x308152200)]),(1905665841700,[(2,0x244031104)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N6.H3 := by
  intro m hm
  change m ∈ ([1296, 656, 1104, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified656
  · exact verified1104
  · exact verified1288

end E19InsideTwelveTwoGroupc780dc7adf61N9

namespace E19InsideTwelveTwoGroupc780dc7adf61N10

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92380586553857,[(22,0x3800d900cc101d201a880d4042a0134c0124407208c9014c4812210910428485c20960a19048c81864090e0297012c)]),(46044922822018,[(25,0x1c009c2046080f01198088a804d202688154109a044d0126809140299802482224043120388234302a1417050a824440c0202810120)]),(26542397293827,[(18,0x38001900cc4006082e88054045a012cc026501322099043480a221151041824140c2e04970141)]),(39728719240708,[(16,0xc803e100ea00f5003a10450432811930079101c822e4043104586014240a1043048a)]),(110349308174725,[(13,0x19001c4016020aa011420aa0845020e440b0c0685064241a0499012a)]),(55907609455110,[(11,0x60226a0094204a082502325011108186044209602970122)]),(52988239249800,[(15,0x7002320058408c103d201a840f40869103c822e4057110a85004141609070247)]),(80520228637705,[(3,0x61006500d1209)]),(46502385522706,[(5,0x18807c0425011624071100)]),(20693184261013,[(2,0x308091083)]),(21293442288150,[(2,0x2210d0a01)]),(27677215667360,[(3,0x5101a804d1104)]),(32684215206177,[(3,0x444121815082a)]),(82483063589291,[(2,0x310150505)]),(47432177778862,[(3,0x4a026220f0501)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4424051970561,[(22,0x34003900cc2056080f020f4406a0435010a804d30049101c48122109104286054242e104b050c81864090e0297012c)]),(47694139931010,[(22,0x340118100c0415401a88154089a024d0122805330049101c808624070c0a8505c20ae0a15048a824440c0202810120)]),(96911141470979,[(16,0xc8056041301154402a022d00965013208690144422a2083090a824140c2e04970141)]),(64531902737798,[(22,0x340019005c1036042701134204a082502328089402494044842e4119110b8840c410618110a068485c20960a17048a)]),(17823236457736,[(10,0x308118207a2054842e4115202b8903c442a14010247)]),(110756823567369,[(5,0x19000c200ca01a2413012a)]),(35343765451789,[(7,0x6100e840d410891014808a2215012c)]),(106249094438158,[(4,0xa105504066001120a)]),(65696538189328,[(7,0x6100aa017280490824821204950127)]),(108067830883090,[(4,0xa205d081a22010140)]),(42126139247252,[(4,0xc1065401ea0030901)]),(92408638693914,[(2,0x28211024c)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(94086376471680,[(16,0xc105e022aa00f402b98044a01a421120888881c422e180d090b8242c0c1202870123)]),(92384982192641,[(20,0xc8066102b04078107a203502028085402698024880e2409108488214242e104b050c81864090e0297012c)]),(90025387933058,[(22,0x38013a008c4066080f01195009a044d012680914029980248812420120218901c411a0a15048a824440c0202810120)]),(35338507093251,[(13,0x1c000c40060412880540459404c84124051108a8820c242a0905024b)]),(92757095917061,[(14,0x340059001c4016020a880941089802c8816410b104086024120e0617012a)]),(68380193377670,[(17,0x1a000c802e2027040d4104a042d01125011210b9042c442e21030c088485c20960a17048a)]),(79394008301832,[(8,0xe0036802b081150029085c80aa22150247)]),(66769918626825,[(7,0x64003080380879402c80961815024a)]),(102255090021389,[(6,0x30807410894014808a24110245)]),(35751506352654,[(7,0x6100ea0032200904344412104b024a)]),(4132476968464,[(4,0xc045430261053024a)]),(42125736822932,[(6,0x3801944009040c80ae22110823)]),(74355234588824,[(2,0x224070c01)]),(13985087824025,[(6,0x3800b8107a8025041e24090c08)]),(8906853786270,[(2,0x302072087)]),(30055284089247,[(2,0x24101120b)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(33002680472065,[(19,0x6403308158107a4035101a810140269802480a62409108488214302a1217082581864090e0297012c)]),(72433201888642,[(23,0x70027200d8203a804d202688154089a024500a66009280b9080480862407108688234302a1417050a824540c0202810120)]),(105706831840515,[(20,0xe0006200304178104a20150216808b40259804ca0264415202889064422a2083090a824140c2e04970141)]),(64703702477318,[(15,0x64017040d8109a80250812820928089085c420620830c088485c20960915014b)]),(79375444575496,[(15,0x7001b20058401c103d201a840f40869103c842e4049110a85004141609070247)]),(22796027562633,[(6,0x308034202a0214c002500d012a)]),(57854216182410,[(13,0x1c002c203d1016820d30049400c880e220d10848603c20ae04950122)]),(109527455111179,[(7,0x5042a8087202689014442a1049050a)]),(67094331864077,[(6,0x310034206a0844840a140f012c)]),(82505848850958,[(3,0x6201622090504)]),(64087357383442,[(4,0xc080500b222010a06)]),(47864471898520,[(5,0x18801c204d40124419024c)]),(20914478293407,[(2,0x244090907)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(57196231254529,[(17,0x1900cc2056080f020f4806a20350202804d22039016448122085090b8412c142a0487014b)]),(2064457710978,[(23,0x7002740118203c046540269013440aa044d0126809140299405c80862407104686054282e0a15048a824440c0202810120)]),(70522862404867,[(17,0x1c000c4006041288054085a022d0096501322099014c482e2083090a824140c2e04970141)]),(45226274757636,[(16,0xd0036401b100d8403c084d401ea0074208a0264880e4057104784814208e09150309)]),(4796166743557,[(16,0xd0016400710058082a8045201a84154108a01448816421720298603428320907012a)]),(73327995760006,[(18,0x340018206c084e022684094104a046501128049210b8885c410618110a068485c20960a17048a)]),(35396052157704,[(12,0xe0036102301114806a2054881e4217202b8903c441614010247)]),(31591986367497,[(4,0xc80061006500d012a)]),(13862862658186,[(8,0xd001d4016840b280288834092a028d0122)]),(100937654706571,[(4,0xa081c480a18010245)]),(5659119662093,[(3,0x6100e82112802)]),(38525249522190,[(2,0x3100b0504)]),(109711361990160,[(2,0x31013110a)]),(22781180846233,[(2,0x3800b082c)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 580, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 580, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 580, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N6.H4 := by
  intro m hm
  change m ∈ ([2576, 3200, 1184, 2568, 776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified2576
  · exact verified3200
  · exact verified1184
  · exact verified2568
  · exact verified776

end E19InsideTwelveTwoGroupc780dc7adf61N10

private theorem E19InsideTwelveTwoGroupc780dc7adf61N6.checked : E19InsideTwelveTwoGroupc780dc7adf61N0.H2 := E19InsideTwelveTwoGroupc780dc7adf61N6.main E19InsideTwelveTwoGroupc780dc7adf61N7.checked E19InsideTwelveTwoGroupc780dc7adf61N8.checked E19InsideTwelveTwoGroupc780dc7adf61N9.checked E19InsideTwelveTwoGroupc780dc7adf61N10.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupc780dc7adf61N11

private def H1 : Prop := ∀ m ∈ [3088, 3080, 1288, 776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 704] ++ [m])

private def H2 : Prop := ∀ m ∈ [1296, 2592, 3136], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 704] ++ [m])

private def H3 : Prop := ∀ m ∈ [2576, 784, 3200], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 704] ++ [m])

private def H4 : Prop := ∀ m ∈ [3104, 1312, 800, 2568], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 704] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 784, 800, 1288, 1296, 1312, 2568, 2576, 2592, 3080, 3088, 3104, 3136, 3200] : List Nat).all (fun m => (([3088, 3080, 1288, 776] : List Nat).contains m || (([1296, 2592, 3136] : List Nat).contains m || (([2576, 784, 3200] : List Nat).contains m || ([3104, 1312, 800, 2568] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupc780dc7adf61N0.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([704] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 322, 704] [776, 784, 800, 1288, 1296, 1312, 2568, 2576, 2592, 3080, 3088, 3104, 3136, 3200] [326, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 334, 0, 0, 0, 384, 384, 384, 1568, 480, 388, 615, 484, 0, 0, 0, 710, 0, 0, 0, 0, 0, 718] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupc780dc7adf61N11

namespace E19InsideTwelveTwoGroupc780dc7adf61N12

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(71509918720256,[(20,0xc4056082b01155007a020d00a6601122089081c82224097110388414242e104104858222c091202830123)]),(46835154566530,[(25,0x1a004c806610330407808ca8035202688154209a044d012280533004908048112208d0a0b84804142a091504888223c0c2202810120)]),(23236103543812,[(21,0x1a006c803e100f040d5003a406510028411408ca022d00b2441122039045c80ae241110458484c208606130145)]),(28057684452869,[(11,0x6800b10054806a2045082a440b20858885c28320a17030b)]),(23867202710918,[(12,0xd0006202288154204a0464442e2103104185034208a0a15030b)]),(40388079389705,[(12,0xc80061006900540889082c8116404b12098285412220493012a)]),(108970501020426,[(6,0x340078407a4014441a2109024a)]),(98208118841611,[(3,0x6022224050440)]),(4005540475917,[(3,0x6200640451208)]),(98962687437326,[(2,0x28803024a)]),(38248840047378,[(3,0x480a2140d0441)]),(3437263073432,[(2,0x3010f2020)]),(13379269508512,[(3,0x480862209108b)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(71503473124480,[(17,0x1880ac1055401e901340209804488224207204b8883c420a121704858222c091202870123)]),(29243010465154,[(26,0x340119006c20660402a0134809a2055082682014048a014cc012420120449010c421a208d0a0b84804142a091504888223c0c2202810120)]),(39736109008131,[(18,0x340138800c2006082e88054045a012c882a42092086890644106121504828220c0c2e04970141)]),(5642306884612,[(20,0xd0036401f10058403c084d400e9005440ca10450132601722039045c80ae2411104585014208606130123)]),(1943615514117,[(13,0x1a002c4015082a821122059042c810222170a0c84134142e09150440)]),(32663295733126,[(6,0x3040d4104a0224442e21030822)]),(5203707300489,[(11,0x6402b040f810ca086484164097120984154142a0493014c)]),(21009570798346,[(2,0x3080f1106)]),(21597726520333,[(2,0x3040f2022)]),(21741839635344,[(2,0x24047024a)]),(11854886748946,[(2,0x240511100)]),(48173512280596,[(2,0x288011108)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(45115194057856,[(18,0x38015900bc4056082b01154809a0104c0224411210390444812e220f090b8222c091202870123)]),(29378301934978,[(25,0x1c009d0046403308198203c0465202688154209a023d00a660092100902248086220110468505c20860a15048a82444112a06110120)]),(13348240983299,[(20,0xc4006100304178104a20550412808b40259804c8826410d20419014c4132121504828220c0c2e04970141)]),(32032722424836,[(18,0x3200d8806c201e042690194400a10450132805922039045c80ae24110a028481c208a02870123)]),(45924080625157,[(14,0x340059001c4016020a82112205902044832141908268285c122a0881030b)]),(71701453472008,[(7,0x7001a4217208b8903c20920a0b0247)]),(56193942887178,[(2,0x34007024a)]),(81163608498571,[(2,0x34003090a)]),(5102888136973,[(2,0x34011014a)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92571729388801,[(18,0x3400f9004c403e080f020f4806a0404880e4099202c89024410a1217082582854110a0499014b)]),(2854731398530,[(25,0x1c009d0046403308198203c046540269013440aa104d022680914029902248086208d0a0b84804142a091504888223c0c2202810120)]),(48532615169283,[(20,0xe000620030801820bc0825201688154104a022d0096441321049020c80a6241710418241411060617024b)]),(49624379988996,[(10,0x3400d8806c084d400e88014208a0264882210470309)]),(103649128785413,[(7,0x6800b20038802c04150422440b012a)]),(76644733693318,[(14,0x340018206c084e022684094104a0225008a408b20208885c281a10450445)]),(31591986367497,[(10,0x3800f9000c200d0222420b12098415412220493012a)]),(82582221953802,[(11,0x70017080f8082a802d200a4407120a8883420ae0911024a)]),(4005557253133,[(3,0x6022e840d2102)]),(46187471473166,[(3,0x6201688031104)]),(110276147994128,[(5,0x1500ba040c841222150a0c)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N11.H1 := by
  intro m hm
  change m ∈ ([3088, 3080, 1288, 776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified3080
  · exact verified1288
  · exact verified776

end E19InsideTwelveTwoGroupc780dc7adf61N12

namespace E19InsideTwelveTwoGroupc780dc7adf61N13

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64446709894530,[(26,0x38013a008c806610330407808ca404d102a84134089a0245008660092100902248086208d0a0b8480420860a1504888223c0c2202810120)]),(5643917499396,[(25,0x1a006c803e100f040d8109a4065200e88194208a046501168087402ca011cc02e441122039045c80ae2411104384814208606130145)]),(112445221803525,[(14,0x340058802a105500a6600322059042c8102209505048241c110206170129)]),(94235978345862,[(14,0x340018206c084d201284094044a0114811621030a0684114111606170147)]),(40312916413449,[(17,0x1c007c8006201f08038087a0444c002420b20458904c242a1055050a8244409260299012a)]),(82582221953802,[(10,0x3800ba003c203e020a900544079101c421204950122)]),(101859918197005,[(5,0x1880190814422612150508)]),(65619367887763,[(6,0x380098804a2064820624170446)]),(108990379339928,[(4,0xc4045009a4041024c)]),(40154858078623,[(3,0x6042609170244)]),(73753624819104,[(5,0x18802a021c8086210b0485)]),(65697481414945,[(2,0x241090248)]),(21175472382255,[(2,0x241110a02)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(30312588223616,[(19,0x7002b200f880ac0455401e9013402b980448422410520418881c421e121708208242c110604830123)]),(64427382553986,[(28,0xe004e403308198408c04660222a0134809a2055082681134048a014cc01242012088902248086208d0a0b84804142a091504888223c0c2202810120)]),(13347972547971,[(22,0x38001900ac400610030209440aa08250116804b300990824821a409520298906442322083090a82414110606170141)]),(68464756696581,[(7,0x6200b08098082a105504222217050b)]),(41459422309766,[(13,0x1840ac084e0226840b4104a02244806221710818820c281a1045030b)]),(40388079389705,[(11,0x6201b08034802a044480962413082a8285409260299012a)]),(38601756842762,[(4,0xa083480ae220d024a)]),(54982222129678,[(6,0x302075001a200c4412104b024a)]),(99506478965522,[(2,0x302014809)]),(91447137010707,[(2,0x30205408c)]),(29186720621210,[(3,0x4421610570509)]),(2563117981851,[(2,0x2810f1103)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 2592] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 2592]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 2592]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 2592] tree2592 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44086417799170,[(22,0x34011900cc405e080f01195009a404d082682014089a024500a6600920449010c411a1057050a824541222088f0300)]),(92513078183299,[(18,0x310018104a08250116804b30099104c8412410d20419014c422a2083090a82414110606170141)]),(84808754699268,[(18,0x3400d9007c4016081aa0074802a104502328099402c91044880e4117202b89044240a10430443)]),(1944294827525,[(19,0x6801720038802c0415201a84154108a041cc006440b208590204442e20950a0c8285c122a0257012a)]),(76643794398598,[(11,0x68003040d8109a102501128045110b8840c281a10450445)]),(108970501020426,[(13,0x1a003c804e200701054802a0834c012220d10848415c122204950122)]),(10794881098123,[(10,0x302058088a801d2012820740839040c480a12150245)]),(12799486308621,[(11,0x6802320134806a10350212420512088844c142a0295012c)]),(46186129304078,[(4,0xc081c810224190487)]),(63615625373200,[(10,0x30115404ba011c841e40550a0c8414c112204950127)]),(19980616977169,[(10,0x304138085a803c80ae1413082b82834092602850122)]),(20650887504658,[(2,0x240511100)]),(48173461949844,[(2,0x221090901)]),(12284010934816,[(3,0x6082aa0052101)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N11.H2 := by
  intro m hm
  change m ∈ ([1296, 2592, 3136] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified2592
  · exact verified3136

end E19InsideTwelveTwoGroupc780dc7adf61N13

namespace E19InsideTwelveTwoGroupc780dc7adf61N14

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1141174542592,[(20,0xe004e401f1015820ac0455401e809340299803c88224111204b8881c420a121708208242c111604890123)]),(82019568598402,[(27,0x6403308198408c101e023301115009a404d102a84134089a024500a660092088902248086208d0a0b84804142a091504888223c0c2202810120)]),(30940427027715,[(20,0xe0006403310018400c105d102a820940459804c8826410d20419014c422a208304828220c0c2e04970141)]),(35880487263236,[(18,0x380198403a406510028411410ca04650132805922039045480ae2411104584814208e09150309)]),(107497444647301,[(10,0x310058082a10550422810722058885c28320a17024c)]),(41459422303622,[(6,0x28409108185034208a0a0b0145)]),(13999775173641,[(8,0xe0015200a408b12098285409260299012a)]),(3417384753930,[(5,0x18407a4014441a2109082b)]),(4003351343373,[(2,0x310031208)]),(59561325200659,[(4,0xe0024481e14150446)]),(23212182580117,[(2,0x301071206)]),(55585737095834,[(4,0xa2044809e22051085)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(35260390554752,[(16,0xe0056202b0415808aa803d20268057220890414812e2117090b8242c110604890120)]),(30999061456129,[(21,0x1a007c8026201f04078107a4035021a8085220c9026480b22409108088214242e104b050a82454110a0499014b)]),(82019568598402,[(26,0x38013a008c806610330407808ca404d102a84134089a024500a6410520449010c420a208d0a0b84804142a091504888223c0c2202810120)]),(13348240983299,[(19,0x7000310018400c105e041288154104a022d0096441320869014c482e210d104c8241411060617024b)]),(23236103543812,[(11,0x6801b08078109a801d10028411208b9015c20860a010309)]),(24484291585541,[(7,0x6801720038802c0415082a82112040)]),(85439887420806,[(4,0xc044d0412140d0822)]),(74002974489354,[(5,0x1c005c203d40161405082b)]),(11001757215246,[(2,0x224190129)]),(81485622404241,[(4,0xc0815401e14130142)]),(99815816960786,[(2,0x301091203)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2854731398530,[(24,0xd0046403308198203c0415402688154209a044d012280533004908048112404310468505c142a091504888223c0c2202810120)]),(101309171205379,[(21,0x18400c0826021a88154104a022d00966013220990824821a40832029884544106121504828220c0c2e04970141)]),(6617232877061,[(18,0x340059001c085e020aa0114404a10550422805122059042c81022217090b8285c120e0617012a)]),(67847667821958,[(18,0x340019005c1036042701134204a082502328089208c9022c442e2103104185034208a088b030b)]),(36514933899528,[(17,0x1a00bc2046022aa005440aa043501264417210b9025480ae240f110a88414141609070247)]),(110756823567369,[(13,0x19000c200e081e811130009082c48261215082a8244409260299012a)]),(73786095377162,[(4,0x9101c421210570122)]),(39187765375245,[(4,0xa016448221059050a)]),(106249094208782,[(7,0x60412a003410190434482a104b0442)]),(109685593136016,[(2,0x288150823)]),(38739324273939,[(2,0x221170902)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N11.H3 := by
  intro m hm
  change m ∈ ([2576, 784, 3200] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified2576
  · exact verified784
  · exact verified3200

end E19InsideTwelveTwoGroupc780dc7adf61N14

namespace E19InsideTwelveTwoGroupc780dc7adf61N15

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44086954545154,[(21,0x1a008c8066202f0819808ca804d202688154100a0244c012440920449010c411a1417082b82444112a06010147)]),(74920892073219,[(22,0x310018400c0825102a82094086a022d00966013220990824821a408320298845441061407090a824140c2e04970141)]),(23474742662148,[(17,0x1a006c803e100f02135003a406510028119404ca01648822411712088822c242610430123)]),(50872570652165,[(22,0x340059001c401610130105500aa40350422808130019042c81022415110b88254282a0a17048382204092a0257012a)]),(13999800323081,[(10,0x320014802a04448416404b120984154142a0493014c)]),(56204546087818,[(6,0x301054085a012c880e220d082b)]),(72367532253579,[(7,0x6040aa0074083a0134242a08810245)]),(37390036282766,[(2,0x288031104)]),(364086337691,[(2,0x301070901)]),(48950951092639,[(3,0x500aa4403050b)]),(29876641611168,[(10,0x340038085a80148406404311048845c241208870124)]),(40828190720930,[(5,0x1480788444421610570505)]),(72032285038889,[(2,0x288171084)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 3104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 3104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 3104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 3104] tree3104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(18733347480704,[(18,0x38015880ac1056022a900d402b980448822420720889025c440e210f090b8242c111604890123)]),(38039103487362,[(24,0xe004e80232019840cc101e02329013440aa044d011e80532100902248086208d0a0b84804142a091504888223c0c2202810120)]),(65987360162307,[(22,0x320158800c1006022a88154104a0435011660132209904348106405311048845441060a0904828220c0c2e04970141)]),(41068002448388,[(18,0x3400d9007c201e081b0213480ca2005040e8099402391044880e411711038822c280a10430309)]),(50700771960325,[(4,0xd0014c0061415024a)]),(23867234168198,[(10,0x340018109c044d1016408b108185034208a088b0245)]),(66707638979593,[(9,0x18401a0444c002420b110c8415412220493014c)]),(56193942887178,[(4,0xe002e101e2109082b)]),(54775194919307,[(5,0x18407c0815040e8107300c)]),(64631424967442,[(3,0x6041640510484)]),(65157071724698,[(2,0x2104f0509)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(11650824420738,[(28,0xe004e80334011900cc2066080f01195009a404d102a84134089a024500a64201208290224420a208d0a0b84804142a091504888223c0c2202810120)]),(92375639228931,[(21,0x1c000c400608030115440aa08250116804b2104904348106405311048820c242a0a0904828220c0c2e04970141)]),(23236237759492,[(20,0xd0036401f08078206c084d400e90194400a104502328099402c9081c822e4087202b8822c208606130143)]),(85885144049157,[(9,0x1a002c800e200aa0114806a105504222217012a)]),(72823675030537,[(10,0x3800f9000c200d200a8111110c8415412220493012a)]),(47408855718666,[(9,0x1a003c203e020a820d202b8842420ae088f024a)]),(32510101561739,[(9,0x18102a081c442a21190a0484124142a08810245)]),(28593943030286,[(2,0x2a003024a)]),(91457873085331,[(2,0x310091088)]),(92931416236447,[(2,0x240430a07)]),(18458472980772,[(4,0xc4026040e81050480)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(109477425423488,[(19,0x7002b200f880ac1055401e9013402b9804488224207204b8881c421e121708208242c110604890123)]),(73223475576194,[(25,0x1c009c8036103304075009a404d102a84134089a024500a660092100902248086210d10468505c24020a15048a8223c0c2202810120)]),(39736117396739,[(22,0x38001900cc400610030417440aa08250216808b40259804c882a4083120c884544106121504828220c0c2e04970141)]),(67848103800198,[(15,0x6042684094104a0225008a408b20208885c420620830a0684114111606170247)]),(22796027562633,[(10,0x308034802a044484162413082a8285409260299012a)]),(21009570798346,[(2,0x3080f1106)]),(107551770155019,[(6,0x302055003a4024809a24050480)]),(66127964222477,[(4,0xc400d081a4045050a)]),(81406337223182,[(2,0x302073000)]),(82651069383955,[(6,0x30205440ca04648812240f0823)]),(47417728196760,[(2,0x244190509)]),(47328662472090,[(2,0x288111102)]),(58420318994850,[(2,0x2104f0505)]),(11634030450743,[(2,0x2810b1101)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 704, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 322, 704, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 322, 704, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N11.H4 := by
  intro m hm
  change m ∈ ([3104, 1312, 800, 2568] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3104
  · exact verified1312
  · exact verified800
  · exact verified2568

end E19InsideTwelveTwoGroupc780dc7adf61N15

private theorem E19InsideTwelveTwoGroupc780dc7adf61N11.checked : E19InsideTwelveTwoGroupc780dc7adf61N0.H3 := E19InsideTwelveTwoGroupc780dc7adf61N11.main E19InsideTwelveTwoGroupc780dc7adf61N12.checked E19InsideTwelveTwoGroupc780dc7adf61N13.checked E19InsideTwelveTwoGroupc780dc7adf61N14.checked E19InsideTwelveTwoGroupc780dc7adf61N15.checked

namespace E19InsideTwelveTwoGroupc780dc7adf61N16

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup15fbf47fd6bdN0

private def H1 : Prop := ∀ m ∈ [3088, 2568], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 800] ++ [m])

private def H2 : Prop := ∀ m ∈ [2576, 3104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 800] ++ [m])

private def H3 : Prop := ∀ m ∈ [3200, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 800] ++ [m])

private def H4 : Prop := ∀ m ∈ [2688, 3080], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 322, 800] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([2568, 2576, 2688, 3080, 3088, 3104, 3200, 3328] : List Nat).all (fun m => (([3088, 2568] : List Nat).contains m || (([2576, 3104] : List Nat).contains m || (([3200, 3328] : List Nat).contains m || ([2688, 3080] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupc780dc7adf61N0.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([800] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 322, 800] [2568, 2576, 2688, 3080, 3088, 3104, 3200, 3328] [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 384, 384, 384, 1568, 480, 582, 388, 615, 0, 0, 678, 0, 0, 0, 0, 686, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup15fbf47fd6bdN0

namespace E19StarGroup15fbf47fd6bdN1

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44636123315586,[(48,0xc80640c0301190300a80340c0290130300a20540c0281130300a02440c0280430300904140c0240890300884140c02208d0300860540c02091103008223c0c0340090140c8064050304070140c04640502a00d0140a404c050288150140a104c050281130140a010c050241050140884140502181501408505c050209110140d0024048320190120c101c048301190120a8034048290130120a2054048284130120a044c04828091012090414048240890120884140482208d012086054048214170120824440482088f0120),(48,0xa0244282e80430a0b90824282e41050a0b90224282e21050a0b88234282f4009050ac8064142b0407050ac0464142aa00d050aa404c142a8413050aa044c142a8091050aa010c142a4105050a90224142a2105050a88234142a1417050ad0024122320190488c101c1222a00d0488a404c122284130488a0244122a804304889082412224089048888234122214170488d0024111f20190447c101c111f01190447a8034111e90130447a104c111e81130447a010c111e4209044790414111e210504478505c111f40090300),(48,0xc8064811304072044c04648112a00d2044a404c811288152044a104c811281132044a010c811340091082c101c420a90131082a2054420a84131082a0244420a8043108290824420a40891082d0024411b04071046c0464411a90131046a2054411a84131046a044c411a8043104690824411a41051046d0024302b20190c0ac101c302b01190c0aa8034302a84130c0aa044c302a80910c0aa010c302a42090c0a90414302a40890c0a88414302a208d0c0ad0024282f20190a0bc0464282ea00d0a0ba2054282e81130a0b),(43,0x340095006c101d401b01195006d0025202720194809c101d202701194809d0025102b2019440ac101d102b0119440ad0025082720194209c0465082740094089c8065022704074089d0025012320194048c101d012301194048d0025008720194021c101d008701194021c8064841304072104c04648412a00d2104a404c841288152104a104c841281132104a0244841280432104c8064820b04072082a8034820a90132082a2054820a84132082a0244820a80432082)]),(24335615171588,[(48,0xa1044242681190909a022c2426805909099205c2426411709099021c2426404709098822c2427400d0821c803c208708070821c10342086a0070821a2004208684110821a04642086808b08219205c2086411708219021c2086208b082194014122a4047048a8484c122a1043048ac201c0c26500503099205c0c26404703098410c0c27400d0243c803c090e88010243a0464090e8059024394014090e481702439045c090e405702438484c090e1043024382454090f08070145940140516481701459011c051610430145),(41,0x308074208c201d023308074045c201d00b3200f2802c201ca00b040d2802a801ca00a88012802a1044a00a81192802a022ca00a80592802c803c902f040d240ba801c902e8411240ba0464902e808b240ba0164902f0807208bc803c808f0807202bc1034808ea007202ba2004808e84112023a0464808e808b2023c201c4116500510459205c4116404710459205c280e40570a03d00342427200f0909c201c2427040d0909a801c242688010909)]),(31631093573125,[(20,0xc4015082b10054029c4014820f10052045d0014442f1005110bc0414442e900d110ba1054442e8053110b9041c442e408b110bc4014410222170c068885c28331005050bc4014120e22170483c40140c2f10050129)]),(23867202547078,[(20,0xc4045102b1011408cc4045011310112405c044c9017101110819202c42070113090b8840c242f011308228840c208a1045050ac4044111e1217044784114111f10110247c044c091e2103024786044091e0a150247)]),(68381452370312,[(24,0xc2045400b08114806c0454a0030811210bc2044812b0115202ba403480af0811110ac1044442a8803110aa0434442a5001110a9015c442b0811108394004420e40571083c20442802500105019015c140708110247a8014091e900d02479085c091e22150247)]),(37632860490761,[(9,0x290052405c403c8417100f20259202c4432404b0c0ac403c05330803012a9202c04aa0493012a)]),(108431600065418,[(2,0x8883420ae50070122)]),(709149176845,[(1,0x310035008)]),(98412931394062,[(4,0xa020c44124201082594004112e2209044b)]),(14483076134304,[(1,0x240430443)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 800, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 322, 800, 3088] tree3088 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(31009815651585,[(48,0x9014c142a2101050a88214142a140b050a8412c142b2009048ac083c122a900d048a9402c122a4053048a88214122a140b048a8485c122a104b048ac8024110b020f0442a4034110a810104429402c110a4053044288404110a140b04428485c110a104b0442c8024090f020f0243a4034090e810102439402c090e480302439014c090e2101024386054090e121702438412c090e0a15024382454090f2009014ba4034052e8101014b9402c052e4803014b9014c052e2101014b86054052e140b014b8412c052e0915014b),(48,0xc80249007020f2401a4034900681012401c802480a7020f2029a403480a681012029c083c4202900d10809402c4202480310809014c4203020f1042a4034410a810110429402c410a480310429014c410b20090c0ac083c302a81010c0a9014c302a21010c0a88214302b20090a05c083c281681010a059200c281640530a0588404281620850a05c8024242e8101090b9200c242e4053090b88404242e2085090bc80242097020f0825a040420964803082588404209620850825c8024142a900d050aa0404142a500b050a),(7,0x320094806c083d201b20094080c083d020320092805c083ca01681012805)]),(111066951025923,[(48,0xa20144106804b1041e0004242b0401090aa2014242a808b090aa012c242b80010504c4004141304010504a022c1412804b0504e0004120b10010482c1004120a808b0482a012c120a22090482e00040c2f1001030ba20140c2e810b030ba022c0c2e804b030b9404c0c2e4051030b8820c0c2e0905030be0004092f1001024ba2014092e804b024b88824092f80010141c4004050704010141a20140506804b0141e0004049310010124c1004049288050124a042c0492808b01249404c04922083012482414049204970124),(33,0x310014402c1005100b02094402c4005021704014085c4005011704014045c0825011710014025c1005009702094025e0004a02704012809a2014a026808b2809a012ca02780012028c400480a304012028a201480a2808b2028e0004441310011104c1004441288051104a042c4412808b1104a012c44125013110490144441380011041c4004410704011041)]),(63999409629702,[(48,0xa0824901680452405c802c842f040d210ba4024842e840b210ba0114842e9009110ba102c442e480b110bc10344206840b1081a08244206804510819085c4206840b1041a0824410642171041c10343022840b0c08a0824302280450c089085c302222170c08a0824281a80450a069085c281a22170a06a102c242f040d0825a08242096421708258885c2096840b050bc802c0c2e9009030b9202c0c2e2103030b860440c2e104b030ba102c052f200b012ba402404ae840b012b9202c04ae2103012b8604404ae140d012b),(9,0x3040d4804c804d081702134205c802d0413040d4104c802d008a840b2808a0824a023040d2405)]),(37089527728777,[(40,0xc200d200b0803410ac200d022b0803402ae0014901780052105c200c841681152105e0014812f2001204bc200c812f040f204ba4014812e8215204ba0454812e8055204bc200c80ab0803110c9025c443380051088c200c422240971088e0014302a40970c0ae0014282708030a099025c28270803090c9025c2432821504889082c122240970488c200c0c324097030cc200c0926821502499082c09270803014cc200c04aa4097012a)]),(62283968688397,[(11,0x310034206c201d081b10034108c201ca00b10032402a1034900b10032102c400c8116840d2045c400c422308071048)]),(45672204143118,[(13,0x320194041c201d010680832400c081c810284032020a020c282b08070825a100c2096808308259020420968403044b88824112e08970307)]),(61889055449106,[(9,0x2808b2108a080480a2808b1084a104c122f8013044bc1034112e8201044ba0164112e4211044b)]),(12148346825621,[(2,0xe0024209b10090446)]),(46180776272024,[(6,0xc801d10128809210aa202481228809108790244142608930128)]),(5129713595552,[(11,0x3100f5002c1055400aa0052101a80148086a0050c07a021c301ea0050a07a2034281ea0050907a80140902a0050124)]),(59519829508514,[(9,0x308195008c08254022a0112807a80449026a0110827a80441416a0110482a8044111aa0110303)]),(3353649099176,[(1,0x2880d0825)]),(1668969335211,[(1,0x2a00d2041)]),(79874213249198,[(1,0x2a001014b)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 800, 2568] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 322, 800, 2568] tree2568 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup15fbf47fd6bdN0.H1 := by
  intro m hm
  change m ∈ ([3088, 2568] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified3088
  · exact verified2568

end E19StarGroup15fbf47fd6bdN1

namespace E19StarGroup15fbf47fd6bdN2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(31902516479235,[(48,0x90144120a220904828820c120a12150482e00040c2f2019030bc40040c2e8805030ba022c0c2e804b030b9404c0c2e410d030b901440c2e2083030b824140c2f8001024bc8064092f1001024ba2014092e804b024b9404c092e410d024b90144092e2209024b84854092e0a09024b82414092f80010141c8064050710010141c1004050688050141a012c0506501301419043405064051014182414050780010124c8064049310010124c1004049288050124a022c0492501301249043404922083012482414049204970124),(48,0xc806480a310012028c100480a288052028a022c80a380011104c4004441304011104a20144412808b1104a012c44125013110490434441240511104e0004410710011041c1004410688051041a012c41065013104190434410640511041e0004242b2019090ac1004242a8805090aa022c242a804b090a90434242a4051090a8820c242b80010504c8064141310010504c10041412808b0504a012c141250130504904341412405105048820c141380010482c8064120b10010482c1004120a808b0482a012c120a50130482),(23,0x320194402c4005100b04014402c8065011710014045c1005011720194025c4005009704014025e0004a02720192809c1004a02688052809a022ca026804b2809e0004821b20192086c4004821b04012086a2014821a808b2086a012c821b80012028)]),(36429437768708,[(48,0xc103504330807404ce0064902f200f240bc1034902ea007240ba1044902e8219240ba0264902f0807208ba801c822e8411208ba0864822f08072021a801c808684112021a0864808708071045a10444116821910459205c411708070909a801c2426841109099205c242780190821c803c208708070821c10342086a0070821a2004208684110821a08642086809908219205c2086411708218822c2086a007048aa1044122a8219048a8410c122b08070309a80640c0e481703038410c0c0ea0190123a1044048e48170123),(6,0xc201d4033040d5003c803d082308074208c803d04330807410c)]),(31631143904773,[(48,0xc800c810310052040c0414810284152040a0844810281072040c0414442e8415110ba041c442e4081110bc0414410281071040c800c301b01050c06a1054301a82110c06a041c301a410b0c0690204301a22170c0688204301b20030a0cc0414283282110a0ca041c2832410b0a0c90204283222170a0c88204283301050906a041c241a40810906c0414142e8415050ba041c142e4081050b85064142e4081048385064120f0105030ba041c0c2e4081030b860340c2f0105012aa041c04aa4081012a8603404aa1419012a),(9,0x31005420ac0415082b10054108c0415042320034083c4015020f0105280aa0844a02a8107280a)]),(55203316607494,[(40,0xc802d201301134804c044d008a840b2808c044c901690092405a011490169009110b9202c442e90091081a102c420682091081a01144206501110819202c420690091041a0114302221030c08a0114281a480b0a068840c281a2103090bc044c2096221708258840c20969009050b8840c142e104b050ba40240c2e2103030bc044c052e9009014ba102c052e480b014b8840c052e1811014b85034052e104b014ba4024048a21030122)]),(59585350861192,[(31,0x301155002c103d201b040f4086a8014a002810d240ba4034820f80112049c103c8126a0052049a4034812688152049c045480ae900d202ba043480af80111083c103c420e881510839024c420e40571083e00442802a0050a00a2054280240570a00a80141416900d0483c0454091ea0050247a4034091e810d02479205c091e21070247)]),(2878483798922,[(15,0x308134085c204d009708132802c204c441b08131084e002c301f04150c079015c301e810b082bc204c092a180f024a8415c092b08130146a042c051b08130122)]),(709107233805,[(5,0x308074806c400c900b08072042c400c422308070a07)]),(45638520741262,[(3,0x3100750019020420968203024a)]),(44131513309202,[(14,0xc0425011680532048a022c281f2015044bc403c112f040d044bc0424112ea013044ba404c112e8201044ba014c112e4051044b8503c112e0897012c)]),(56685251345050,[(2,0xa02444216a00b014a)]),(68194552062367,[(2,0xa802c300e80950c03)]),(76657969600801,[(7,0x3800b044ca102c11325015044c9042411322209044c8411c113208990300)]),(77112015552930,[(1,0x2210b0446)]),(31996445208873,[(2,0xa042c11321213044c)]),(29811590703463,[(1,0x3010d4402)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 800, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 322, 800, 2576] tree2576 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44636660186498,[(48,0xa20540c0280910300904140c0240890300884140c02208d0300860540c02091103008223c0c0340110247c8064091f02010247c0464091ea00d0247a404c091e8815024790414091e2105024786054091e0a15024782444091f40110140c8064050301190140a8034050290130140a2054050241050140884140502181501408505c050209110140d0044048320190120c04640482a00d0120a404c048288150120a024404824105012090224048221050120882340482181501208505c0482091101208223c0482048f0120),(48,0x90224302a21050c0a88234302b40110a0bc8064282f02010a0bc0464282ea00d0a0ba2054282e80910a0b90414282e40890a0b88414282e208d0a0bd0044142b2019050ac0464142aa00d050aa404c142a8091050a90414142a4089050a88414142a208d050a8505c142b40190488c8064122302010488a8034122290130488a0244122a4089048888234122214170488d0044111f20190447c0804111f01190447a8034111e9013044790414111e210504478505c111f40110300c80640c0301190300a80340c0290130300),(46,0xd0045401b02015006c0465401b40114809c8065202702014809c046520274011440ac8065102b0201440ac0465102b40194048c8065012302014048c0465012320192082c0804820aa00d2082a404c820a88152082a0244820b20192044c0804811301192044a8034811290132044a2054811340111082c0804420a90131082a2054420a8091108290224420b40111046c0804411b01191046a404c411a8815104690414411b40110c0ac8064302b02010c0ac0464302aa00d0c0aa0244302a41050c0a)]),(75882981590275,[(48,0xa022c4412804b11049404c4412410d110490144441310011041a04344106804b10419404c410640511041a2014242a810d090aa022c242a804b090a90434242a4051090a8820c242b10010504a04341412804b05049404c141240510504c4004120a804b04829404c120a4051048288824120a12150482c40040c2e810d030ba012c0c2e5013030b901440c2f10010241a04340906804b02419404c09064051024188824090612150241c40040506810d0141a012c05065013014190144050710010124a0434049250130124),(21,0x310014402c4005021b02094086c4005011710014025c0825009702092809a2014a026810d2809a022ca026804b2809c4004821a804b2086c400480a302092028a201480a2810d2028a022c80a310011104a20144412810d1104)]),(36429303550980,[(48,0xc201d0133400d402cc803d00b30807402cc803c902f1005240bc084c902ea007240ba4014902e8119240ba0264902e8059240bc803c840f10052103a8064840e90052103a2004840e81192103a0264840e80592103c803c808ea0192023a4014808f080710459205c411642071045d00342427200f0909c201c2426a00709099205c2427400d0821c803c208708070821c084c2086a0070821a2004208681190821a02642086481708219081c2086208b08219081c122a1043048ac201c0c26481703038410c0c0e48170123),(6,0xc4015400f0807500cc201d200b400d408cc803d02330807408c)]),(49223279617541,[(28,0xd0015042320034108c4015042308094108c0415042308092083a0844820f10052045c2024811682112045a041c81174005110bc2024442f0105110ba4034442e408b110ba0844410282110c06a041c301a22170c06c2024282a82110a0aa041c282a22170a0aa0844120f0809024aa0844092b0809012a)]),(11244581424137,[(22,0xc043c901682192405c043c8417010f2025a08648096480b110cc40344222821910889202c4222420b10889012c4222420b0c0a9012c302a480b0a069082c281a404b0a06c043c2432408b090c884442432480b02499082c0926480b014c)]),(108431331629962,[(13,0x301054025c8024a00b08132802c0414a00e804b2040c204c80ae804b0c07c041420ae4081082b8883420ae10570240c204c051a10570146)]),(49804602488076,[(3,0x221050826a0454111a22170446)]),(36840277093646,[(8,0xa800ca00282032800a080c2096410d0825c402c112e8203044b94004112e104b044b)]),(66761581414552,[(3,0x30813210a90854112640410449)]),(9037369385369,[(4,0xa0104420e50031083a010428328041044b)]),(111876701411617,[(1,0x308171087)]),(44097515755817,[(2,0x8410c141e1213044c)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 800, 3104] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 322, 800, 3104] tree3104 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup15fbf47fd6bdN0.H2 := by
  intro m hm
  change m ∈ ([2576, 3104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2576
  · exact verified3104

end E19StarGroup15fbf47fd6bdN2

namespace E19StarGroup15fbf47fd6bdN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44636120169858,[(48,0xd00440c0320190300c04140c02a00d0300a20540c0281130300a02440c0280530300904140c0240890300884440c02208d0300860440c0210510300824440c02088f0300d0044050320190140c101c050301050140a8034050288150140a104c050281130140a014c050241050140884440502181101408505c05021051014082444050340110120c8064048304070120c04140482a00d0120a2054048284130120a044c04828091012090414048240890120884440482208d012086044048214170120824440482088f0120),(48,0xc041420a2a00d0828a205420a284130828a044c20a2410508289022420a2208d0828d0044142b2019050ac101c142b0105050aa8034142a8413050aa044c142a8091050aa014c142a4105050a90224142a2111050a88234142a1417050a84144142b40190488c8064122304070488c08041222a00d0488a104c12228091048aa014c1222408904888823412221417048884144122b40110447c8064111f04070447c0804111f01050447a8034111e84130447a044c111e8053044790414111e211104478505c111e10510447),(48,0xa014c811340191088c101c422302011088a2054422284131088a014c422240891088d0044411b04071046c0804411b01051046a2054411a84131046a044c411a8053104690414411b40190c08c8064302304070c08c0804302301050c08a8034302284130c08a044c302280910c0aa014c302241050c0890224302221110c0a88234302340110a0bc8064282f02010a0bc0414282ea00d0a0ba2054282e81130a0ba0244282e80530a0b90414282e40890a0b88444282e208d0a0bd006420a320190828c101c20a302010828),(43,0x340115006c101d401b02015006c0415401b4011440ac8065102b0407440ac0805102b0105440ad0045082720194209c0805082701054209d0045022720194089c101d022702014089d0065012320194048c101d012302014048c0415012340114029c806500a704074029c080500a701054029c8064820b04072082c0804820aa00d2082a2054820a84132082a0244820a80532082c8064811304072044c0804811301052044a8034811288152044a104c811281132044)]),(102271294210563,[(48,0xc043480a688052029a082480a6808b2029c10044413010d1104a20144412808b1104a012c44125013110490434441240531104a082441065013104190824410640531041c1004242b010d090aa2014242a808b090aa012c242a410d090a9014c242a2083090a9404c141240530504a0824120a5013048290824120a4053048288824120a121504829404c0c2e4053030bc0434092e8805024ba0824092e804b024b9404c092e4209024b90434092e4053024b88824092e1215024b82824092e0905024b9404c050640530141),(15,0x304014104c0435041304012809c0434a02688052809a0824a026808b2809a012ca02704012104c0434841288052104a022c8412804b2104a0824821b04012029)]),(67847667658118,[(38,0xd00050413200b4104c804c9017040d2405c084c901701132405a1024901682092405a0464901680892405a0114901682091081a02244206480b10819202c410682090c08a0824281a480b0a06d0004242f200b090ba1024242e8119090b9202c242e2103090ba0824208a808908229202c208a21030822a0824111e12170447d0004091f200b0247c084c091e811902479202c091e2103024786044091e10450247)]),(110207067753481,[(28,0xc200d02230803404bc8004841708032105a0444841708032045c8004809308032024a044480930803110ca04444432480b110c9022c4432420b0c0a90124302a22190c0ac200c2826420b0a0990124282622190a09c200c0c32480b030cc200c09270803014c9202c05330803012a9202c04aa0493012a)]),(73786095377162,[(14,0xc203d4017080f4106c804ca00b080f2802a802ca00a820d2040a802c80af080f108494014421240571084c203c410b080f082ba802c092a50070122)]),(35893521265677,[(10,0xc201d081b0807402ca1034a022840d2102a1034808b4005110aa1034442a420510889081420b22215082c)]),(107211167177998,[(6,0xc0824a00308072086c201c24164081090594004112e2209044b)]),(109685593234320,[(2,0xa805c8412a0170907)]),(66761594521752,[(1,0x240410449)]),(32075262703008,[(1,0x242030443)]),(29801860735020,[(1,0x3020d2025)]),(67779584295214,[(1,0x281192809)]),(31425248139319,[(1,0x2a0172408)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 800, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 322, 800, 3200] tree3200 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(88616588426626,[(48,0xc0464111e90130447a104c111e81130447a014c111e4105044788414111e14170447d00440c0301190300a404c0c0281130300a023c0c0280530300904140c0240890300884140c02208d0300860540c02091103008223c0c0340110140c101c050301190140a404c050284130140a044c050280530140904140502210501408605405021417014082444050340110120c101c048301190120a404c048284130120a044c0482808f012090414048240890120884140482208d012086054048214170120824440482088f0120),(48,0xd0044302b04070c0ac0804302b01190c0aa104c302a81130c0aa023c302a80530c0a90414302a40890c0a88414302a208d0c0ad0044282f02010a0bc0464282e81130a0ba023c282e80530a0b90414282e40890a0b88414282e208d0a0bd0044142b0407050ac0464142a9013050aa104c142a8113050aa023c142a8053050a90414142a4089050a88414142a208d050a8505c142b40190488c101c122302010488a404c122284130488a023c122280530488902241222208d04888505c122340110447c101c111f02010447),(48,0xd0045202704074809c0805202701194809d0045082702014209c0465082740114089c101d022702014089d0045011f04074047c0805011f01194047d004500a704074029c080500a701194029c101c820b02012082a404c820a84132082a023c820a80532082c101c811302012044c0464811290132044a104c811281132044a014c811340111082c101c420b02011082a404c420a84131082a023c420a8053108290224420b40111046c101c411b02011046c0464411a90131046a104c411a81131046a014c411a41051046)]),(23106423457027,[(48,0xc1004441288151104a022c4412804b11049404c4412410d110490144441310011041a20544106501310419014441070401090aa022c242a804b090a90434242a4051090a8820c242b100105049404c141240510504c4004120a5013048290144120a2209048284854120b1001030ba20540c2e5013030b901440c2f1001024bc0824092e8815024ba012c092e5013024b90434092e4051024b88824092e1215024b82824092e0905024bc40040506881501419404c050640510141c40040492881501249404c049204970124),(18,0xc4005102b0401440ac0825102b10014045c4005009704012809c0824a02688152809a022ca026804b2809c4004821a88152086c400480a304012028c082480a288152028a022c80a310011104)]),(21037212931076,[(48,0xc4034422b0807108aa2004422a8207108a94014422a4817108a9081c422a4057108ac201c4116820710459205c411642071045c201c280a88010a02a081c280a48170a029081c280a40570a02c201c242701150909a2004242684110909a04642426481709099021c242621150909c201c208702130821c0454208688010821a1044208682070821a04642086808708219205c2086420708219045c208640870821884542086208b0821a081c122a4207048a8410c122b080703099205c0c26104303099205c050e10430143),(38,0xc04551003100d4208c201d0823100d4103c0455040f100d408cc201d02330807404cc201d00b308072802c0454a00a84112802a081ca00a81192802c4034902f0213240bc0454902e8411240ba081c902e8119240ba021c902e8059240bc4034840f01152103a2004840e84112103a0464840e80992103a0164840f0807208ba081c822f100d2043a2004810f0807202bc045480ae8411202ba081c80ae8119202b)]),(49223279617541,[(11,0x340054108a084481174005110bc0414442e900d110ba1054442e8107110b9022c442e82110c068885c301a22170a0c)]),(6275016502662,[(18,0xc10350413040d2405d004c242f40130822c1034208a1045050bc4044111e820904478485c111e10450447d004c091f01130247a0824091e811902479202c091e2103024786044091e10450247)]),(107932884143113,[(12,0xc200d200b08032105c103c841690052105c200c81170803110a9082c302b08030249a40140926420b0249c200c05330803012a)]),(111730000731018,[(2,0xd001d101e220d082b)]),(72026797710606,[(3,0x30807410194004112e2209044b)]),(33002936679055,[(3,0x2421304449013c111248030129)]),(65161815892112,[(2,0xa405490124809110a)]),(94032942633110,[(1,0x290112025)]),(31973257100064,[(1,0x240430c07)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 800, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 322, 800, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup15fbf47fd6bdN0.H3 := by
  intro m hm
  change m ∈ ([3200, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified3200
  · exact verified3328

end E19StarGroup15fbf47fd6bdN3

namespace E19StarGroup15fbf47fd6bdN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(58290778767875,[(48,0xc04541412808b0504a012c1412405105048820c141380010482c8064120b04010482a0824120a808b0482a012c120a4209048290144120a220904828820c120a12150482e00040c2f2019030bc04540c2e8815030ba022c0c2e804b030b901440c2e2083030b860140c2e0905030be0004092f2019024bc0454092e8815024ba0824092e804b024b90824092e4051024b88824092e1805024b84854092e0a09024b82414092f80010141c8064050704010141c0454050688150141a012c05064051014186014050609050141),(48,0xc1004841301152104a20548412808b2104a012c841380012028c806480a304012028c045480a288152028a082480a2808b2028e0004441304011104c0454441288151104a022c4412804b110490144441380011041c1004410701151041a2054410682091041a012c41064209104190144410780010c02c8064300b04010c02c0454300a82090c02a022c300a804b0c0290824300a40510c0288824300a20830c02e0004242b2019090ac1004242a808b090aa012c242a4051090a8820c242b80010504c8064141304010504),(13,0x32019440ac1005102b20194104c1005041301154104c8065011704014045c0455011720194025c1005009701154025e0004841320192104)]),(10042098226180,[(48,0xa104480ae8119202bc201c411702131045a10444116811910459205c411641151045c201c2426a0190903a2004240e84110903a0464240e4817090390454240e40870909c803c208b08070822c1034208b02130822a801c208a88010822a1044208a81190822a0264208a481708229081c208a411508229021c208a208b0822c084c122aa007048aa1044122a4087048a84114122b08070309a801c0c26811903099205c0c26411503099021c0c2610450309a8064050e84110143a0464050e4817014390454050e10450143),(46,0xc201d4033040d5003c084d400f02134400c803d082308074208c084d0823200f408cc201d0233040d408cc084d02330807404cc084d01330807402cc084d00b3200f240bc1034902f0213240ba801c902e8411240ba0464902e8099240ba0164902ea0192103a1044840e81192103c803c822b0807208ac1034822b0213208aa801c822a8801208aa1044822a8099208aa0164822b200f2043c1034810f02132043a8064810e88012043a1044810e81192043a0164810f0807202bc084c80aea007202b)]),(13867137672709,[(48,0xc041510230105420aa4034821682112085c04148102900d2040a08448102900d110ba1054442e410b110b90204442e900d1040c085c301aa0110c06a1054301a410b0c0690204301b02170a0cc04142832a0110a0ca2044283282110a0ca01442832410b0a0c90204283222170a0c8820428330105090ba8044142e900d050ba1054142e410b050b90204142e1419050ba4034122a1419048aa40340c2f0105012aa804404aa900d012aa204404aa8415012b9042c04aa4081012a8820404aa180d012a8506404aa0915012b),(3,0x301055008c085d201b01054806)]),(99183781718534,[(31,0x3200b4804c1035201301132405a40249016820924059202c442f040d1081c084c420690091081a102c420682091081a01144206480b10818840c3023200b0a069202c281a21030a06c044c2096820908258885c2096210308258840c142e104b050b8840c0c2e9009014b8840c052e140d014bc802c04af040d012b9202c04ae2103012b)]),(11244581424137,[(20,0xe0014901690052105e0014822380052045a401480968111110ce00144222420b10889022c4222404b1088a0444302a2111090ca40140926811102499202c0926411102498844409278005012aa044404aa0493012a)]),(98412926675470,[(22,0xc201d040708072040c201c441380030a0ac201c282a80830a0a9014c282b80030825e000c112f2019044bc081c112e8203044b90434112e4053044b88824112e1415044b84824112e104b044b8225c0c1f0807024ac081c092a104b024a)]),(105869520560146,[(9,0x2808b108490844281b040d044bc0424112e9013044ba104c112e8059044b90844112e2109044b)]),(19978905027859,[(3,0x288191088a0464282a80990122)]),(6484387695899,[(3,0x308171087c205c050308170124)]),(23112427872671,[(1,0x2a00b0244)]),(76657969617185,[(3,0x30809480aa8014113208990126)]),(36531692445988,[(1,0x281050440)]),(26505329711401,[(2,0xc20048422810b0507)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 800, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 322, 800, 2688] tree2688 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(27043937271170,[(48,0xa8034111e90130447a104c111e8053044790414111e210504478505c111f40110300c80340c02a00d0300a404c0c0288150300a02440c0280530300904140c0240890300884140c02208d0300860540c02091103008223c0c0340110140c80340502a00d0140a404c050288150140a104c050280530140904140502210501408605405021417014082444050340110120c80340482a00d0120a404c048288150120a104c04828091012090414048240890120884140482208d012086054048214170120824440482088f0120),(48,0xd0044302b200d0c0ac0804302aa00d0c0aa104c302a80910c0aa014c302a41050c0a90224302a21050c0a88234302b40110a0bc8034282f02010a0ba8034282e88150a0ba0244282e80530a0b90414282e40890a0b88414282e208d0a0bd0044142b200d050aa8034142a9013050aa104c142a8091050aa014c142a4105050a90224142a2105050a88234142a1417050ad00641223200d0488c08041222a00d0488a404c122284130488a0244122a80530488902241222208d04888505c122340110447c8034111f02010447),(47,0x340115006c0805401b40114809c8035202702014809d0045102b200d440ac0805102b40114209c8035082702014209d00650123200d4048c0805012340114029c803500a702014029c8034820b02012082a8034820a90132082a2054820a84132082a0244820a80532082c8034811302012044a8034811290132044a2054811284132044a014c811340111082c0804420a90131082a2054420a84131082a0244420a8053108290224420b40111046c0804411a90131046a2054411a84131046a014c411a41051046)]),(40698240402691,[(48,0x9404c4412410d1104c400442330401108c9404c42324209108cc40044107040110419404c410642091041d004c242b0401090aa2014242a8083090aa012c242a410d090a88464242a2083090ac40041413040105049404c141310010482c1004120a5013048290824120a2209048284854120b1001030b9404c0c2f4013024bc4004092e8805024ba012c092e5013024b90824092e410d024b88824092e2119024b84854092e0a09024b82414092f10010141c1004050650130141c40040493040101249404c049204970124),(23,0x310014402c1005100b10014041c1005010710014025c1005009704012809a2014a02680832809a012ca02710012104c1004841288052104a020c8412804b2104c4004821b04012086d004c441310011104c1004441288051104a020c4412804b1104)]),(1244260373508,[(48,0xc803c902f1005240bc084c902ea007240ba4014902e8411240ba0264902e8059240bc803c840ea0192103a4014840e84112103c201c822f200f2023c4014808f0807202bc084c808ea0192023a4014808e84112023a0264808f080710459205c411640471045c803c242708070909a801c2426841109099205c242640470909d00342087200f0821c201c208702130821a801c208684110821a02642086481708219081c2086411708218822c20864047048a8410c122b080703099205c0c0e405703038410c0c0e48170123),(7,0x310055003c201d403308074802c4015082308074208c201d01330807402c)]),(49222608692741,[(17,0x340054108c800d042310054108a0844820f10052045a08448116900d110ba1054442e408b110ba0844410282110a0c8885c2832821108269022c209a2217082684134142e82110483)]),(32663295569286,[(21,0x3040d4104c1034901682092405a08244206480b1081c1034302282090c089202c281b040d08228840c208b10110447c1034111e820904478485c111e10450447c802c091f02130247a0824091e480b024786044091e10450247)]),(2448471624329,[(22,0xc103d200b0803410ac200c84170803204bc103c812f040f202aa086480ab0803110c9202c44324055110cc200c4222405510889082c302a22190c0a9025c243308030249a4014092640550249c200c0532480b014c9015405330803012a)]),(21009595964170,[(5,0x320132802c203ca00aa00b2802a0834a00aa00b024a)]),(18301335221261,[(4,0xa1034a02308070a0790814281e40450a07)]),(19282314463758,[(3,0x3020728059402c112e2209044b)]),(21724664058768,[(2,0xc1035402e40550507)]),(89782845063700,[(4,0xa200480ae8801082a9015c110610550145)]),(32076067878304,[(2,0x9010c301e42030449)])] [(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 322, 800, 3080] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 322, 800, 3080] tree3080 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup15fbf47fd6bdN0.H4 := by
  intro m hm
  change m ∈ ([2688, 3080] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2688
  · exact verified3080

end E19StarGroup15fbf47fd6bdN4

private theorem E19StarGroup15fbf47fd6bdN0.checked : E19InsideTwelveTwoGroupc780dc7adf61N0.H4 := E19StarGroup15fbf47fd6bdN0.main E19StarGroup15fbf47fd6bdN1.checked E19StarGroup15fbf47fd6bdN2.checked E19StarGroup15fbf47fd6bdN3.checked E19StarGroup15fbf47fd6bdN4.checked

private theorem checked : E19InsideTwelveTwoGroupc780dc7adf61N0.H4 := E19StarGroup15fbf47fd6bdN0.checked

end E19InsideTwelveTwoGroupc780dc7adf61N16

private theorem E19InsideTwelveTwoGroupc780dc7adf61N0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := E19InsideTwelveTwoGroupc780dc7adf61N0.main E19InsideTwelveTwoGroupc780dc7adf61N1.checked E19InsideTwelveTwoGroupc780dc7adf61N6.checked E19InsideTwelveTwoGroupc780dc7adf61N11.checked E19InsideTwelveTwoGroupc780dc7adf61N16.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := E19InsideTwelveTwoGroupc780dc7adf61N0.checked
