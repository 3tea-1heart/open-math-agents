import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N0

private def H1 : Prop := ∀ m ∈ [580], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 146] ++ [m])

private def H2 : Prop := ∀ m ∈ [324], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 146] ++ [m])

private def H3 : Prop := ∀ m ∈ [322], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 146] ++ [m])

private def H4 : Prop := ∀ m ∈ [672, 704], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 146] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([580, 324, 322, 672, 704] : List Nat).all (fun m => (([580] : List Nat).contains m || (([324] : List Nat).contains m || (([322] : List Nat).contains m || ([672, 704] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([580, 324, 322, 672, 704] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb101603c49a3N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N1

private def H1 : Prop := ∀ m ∈ [672, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [776, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [784, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [800, 1096, 1284, 1288, 1296, 1312, 1344, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 776, 784, 800, 1096, 1104, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 3328] : List Nat).all (fun m => (([672, 1104] : List Nat).contains m || (([776, 1184] : List Nat).contains m || (([784, 1216] : List Nat).contains m || ([800, 1096, 1284, 1288, 1296, 1312, 1344, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb101603c49a3N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([580] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 146, 580] [672, 776, 784, 800, 1096, 1104, 1184, 1216, 1284, 1288, 1296, 1312, 1344, 3328] [33, 0, 33, 0, 0, 0, 8, 8, 8, 8, 8, 0, 0, 41, 41, 0, 0, 41, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 417, 1878, 392, 392, 392, 1746, 425, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb101603c49a3N1

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N2

private def H1 : Prop := ∀ m ∈ [672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 1104] : List Nat).all (fun m => (([672] : List Nat).contains m || ([1104] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19StarGroupb101603c49a3N1.H1 := by
  intro h1 h2
  intro m hm
  change m ∈ ([672, 1104] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19StarGroupb101603c49a3N2

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N3

private def H1 : Prop := ∀ m ∈ [3328, 776, 784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 672] ++ [m])

private def H2 : Prop := ∀ m ∈ [1288, 1096, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 672] ++ [m])

private def H3 : Prop := ∀ m ∈ [1296, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 672] ++ [m])

private def H4 : Prop := ∀ m ∈ [1344, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 672] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 784, 1096, 1104, 1216, 1288, 1296, 1312, 1344, 3328] : List Nat).all (fun m => (([3328, 776, 784] : List Nat).contains m || (([1288, 1096, 1216] : List Nat).contains m || (([1296, 1104] : List Nat).contains m || ([1344, 1312] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb101603c49a3N2.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([672] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 580, 672] [776, 784, 1096, 1104, 1216, 1288, 1296, 1312, 1344, 3328] [33, 0, 0, 8, 8, 8, 8, 8, 0, 0, 41, 41, 0, 41, 1110, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 1878, 392, 392, 392, 1746, 425, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb101603c49a3N3

namespace E19StarGroupb101603c49a3N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23298623243651,[(21,0x1a000c4006041288154045a012cc0264051140c8906441062059102a86014220e0a050482821140c2e028900ca)]),(70659085615364,[(22,0x3400d8403c1036042701154802a200500b2600f208a8903c440e211510478821c300a1105084382454108206130143)]),(53584685901317,[(20,0xd0016200b01054208a041d01224107140189064442e2215104a8810c220e1095050b824540c2e029500c0)]),(72238192695822,[(22,0x3100b8407c1055082a82034086a0214c0024209140c890644412210d104788164302e110b08428282410ae04950142)]),(32779330009743,[(7,0x6800701014408a085d00ae42130488)]),(37504511968147,[(8,0xc20051002840f408c9080c8086211700c8)]),(3727529525396,[(13,0x18105c0425200684034105a080d021e410320238a0444406205100c4)]),(32023638100757,[(5,0x18204a403c8432404b0847)]),(107467561250966,[(2,0x2900f0503)]),(80587764924569,[(9,0x1820ac083e020a901940209041c8082049500c3)]),(19320116089245,[(2,0x2880f0246)]),(31594638860577,[(2,0x340170240)]),(102478726175655,[(2,0x2090b024b)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 672, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 672, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90594437784065,[(15,0x6801f20198807c2056080f020f5006a4065101a8101402688824210a029700c0)]),(76075164599683,[(24,0xe0006800310018104a20550412810b4045a012c84124053140c8905c41062059102a86014220e0a050482821140c2e028900ca)]),(72104180095876,[(18,0x3400d9006c4036100f040d8109a801d0822805912078883c30021115048a821040c26049100c5)]),(83444131472005,[(14,0x32003820cc0415201a841140489085c442e20430c068285c122a0619014a)]),(35853734266120,[(13,0x1c006c103d102a840f210b8a014481e220b102284204141608430247)]),(13920713120650,[(13,0x18089c041504168111202b8a024482a220d1042842041222060d024a)]),(36321973481740,[(8,0xc1065401a900b410a90844808e28050420)]),(26737742787597,[(8,0xc201d201a840d410890164482220931029)]),(45849913629198,[(5,0x1900cc203d040680852104)]),(109801243456406,[(9,0x1900bc1036022e90114407a0134809620850241)]),(92687811883161,[(3,0x6020ea0090507)]),(2234248072219,[(2,0x30107042b)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 672, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 672, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(102463443666307,[(22,0x38001a000c4006041288154104a022d00964051140c89064421a2083102c88154300a1107050282414108a028900ca)]),(21715760530308,[(18,0x3400d8403c10360426a00f5003a104500b24115140089044220a1085048a8210c0c26048b0143)]),(18400338978309,[(18,0x3400b9001c4016020a900d4208a024480a62803104a8810c220e1095050b824540c2e029500c0)]),(76592875903882,[(16,0xe002e800f10138209c0836020a820b40888a02442122085102484204141e060d024a)]),(62706759741708,[(11,0x6201704198084a80352016821520899011c420a084d00c9)]),(9144423232525,[(16,0xe005e402f0807820bc085d201a840d41089044480b2241110898824c40a618110503)]),(45849913629198,[(8,0xc8066101e80850c0b8215c0c1e04950142)]),(86147280790673,[(3,0x5010e410b0c01)]),(21319720812692,[(13,0x18400c04254006880140879040c808e24110c0a8600c210a060300c4)]),(41575578225429,[(3,0x50202084b014c)]),(63622899839894,[(5,0x18206a403d101e404b0241)]),(101483904905369,[(4,0xc041d4012804b0507)]),(90435100686874,[(2,0x320134027)]),(92360222121374,[(2,0x32007408b)]),(111266270271903,[(2,0x30419404a)]),(59522033156907,[(2,0x320134406)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 672, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 672, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N3.H1 := by
  intro m hm
  change m ∈ ([3328, 776, 784] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified776
  · exact verified784

end E19StarGroupb101603c49a3N4

namespace E19StarGroupb101603c49a3N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(14502513444227,[(23,0x7000340018800c0825102a82094045a012cc026420920288a06448322099102886014220e0a050482821140c2e028900ca)]),(72310875298692,[(23,0x7001b400d9006c4036100f04118109a021d00b28047300790454481e220f10438811c30021105084282454108206130245)]),(48258400592517,[(18,0x340059001c4016083301054806a104501224107140189064442e1107050b824540c2e029500c0)]),(17940542469133,[(12,0xc201e082e900d4206a0844c0264059110a8824c40a6180700c5)]),(1869448518158,[(10,0x320198407a080d010a4209140b84214141204950142)]),(28708418421651,[(4,0xc8025081e42032021)]),(101005158527894,[(7,0x6081b02094808a203c8096108d0241)]),(98186443763865,[(10,0x3020f8082a40650816804b300a90854412a1811084b)]),(36912302133661,[(9,0x1808ca203d041e411320208881c408208570246)]),(111266261940639,[(2,0x304192109)]),(31594638846241,[(3,0x5202a840b042c)]),(28952383171366,[(3,0x64012880100c9)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 672, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 672, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(14502513444227,[(23,0x7000340018800c2056041282094045a012cc026420920288a06448322083102c88154300a11070502821140c2e028900ca)]),(65703070831492,[(22,0x3800da006c201e082302135003a104504268059300b90454820e2411110786004222a10850509821040c22048700c3)]),(21870121525893,[(17,0x1a002c800e200b04194806a10450122600b20838a00c442e1107050a821540c2e029500c0)]),(36321302386956,[(17,0x1a006c40260832a00d4805a08548422404714028885c420a18010845828341082061700c9)]),(350318081037,[(12,0xe005e100e900d4206908148222405912088844c412620530845)]),(45849913629198,[(10,0x320198805c203d04064209140c88164302e1085024a)]),(27707551406352,[(12,0xc0435202e9015420ba025cc012420920238a02c30260a0f024a)]),(107871141544084,[(10,0x30801820cc04254006808f12088842440a2060300c4)]),(93836740283157,[(7,0x6020e820d110b8841c211e084b014c)]),(31514873578648,[(3,0x6082f01171043)]),(80697632096409,[(7,0x6041f01055004a0104420e0495014a)]),(23271013853599,[(3,0x6403280552021)]),(22807135764769,[(2,0x30217480a)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 672, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 672, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92567839016323,[(25,0x1c000d0006200304158104a105d0412808b40259804c84124053140c8906441062059102a8441c140a090504228185c0c2a028900ca)]),(18400338978309,[(17,0x1a002c800e020a841140488a00c442e2215104a8810c220e1081050b824540c2e029500c0)]),(18158512112904,[(22,0x3800da008c80162023040f8108a04550126804d30029085c822a240f110a88114220e109305058241c1086048f00c3)]),(19461634562574,[(19,0x64033100b840bc203d403282033000908245032241911048823c40b2110b05048214c0c1e04950142)]),(55403762335892,[(18,0x38019880ac2006083301095001a0425011e601120819015c5002241110848280c0c26060300c4)]),(32779493624597,[(13,0x18402c041d0802820d408090864820e404b110b8841c412e108f014c)]),(67399071170713,[(9,0x1a002c083e020ea00940208841c212e0907042a)]),(46455709065754,[(2,0x308014027)]),(30864988180893,[(4,0xc0464808221070246)]),(17807782435231,[(2,0x320192021)]),(109000056406827,[(2,0x2a003208c)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 672, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 672, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N3.H2 := by
  intro m hm
  change m ∈ ([1288, 1096, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1288
  · exact verified1096
  · exact verified1216

end E19StarGroupb101603c49a3N5

namespace E19StarGroupb101603c49a3N6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(30511853552516,[(18,0x3400d8403c1036042684114045a0164c02e4115140089044220a1085048a8210c0c26048b0145)]),(106361269196293,[(17,0x1a002c800e200a900d4208a024500a62803104a8810c220e10950504824240c2e029500c0)]),(65974198698888,[(21,0x1c006c8016202b0211440aa0134c00a4217210a9045c80ae2805104a88114220e109505058241c0926029500c3)]),(97118274302221,[(17,0x18801c201e0222900d4206a0424c00a4205202c890444226209310298601c21160a0700c8)]),(54656744069646,[(9,0x18805a205d010a4209120c8823c210a060f0142)]),(81484977079187,[(11,0x700132009408ca012480862417108b860040c1e028500c8)]),(12523085678740,[(14,0x30419810cc04251002810f40479085c82064047140088424302a180300c4)]),(40819664014101,[(11,0x6081301074807a40350096410d12068825c40960a0d014c)]),(100991237108630,[(6,0x340158104a4045101e81010241)]),(37658545687066,[(2,0x340030c03)]),(72096674222493,[(8,0xe00160232811921058841c10ae060b0246)]),(40899673571743,[(5,0x1900cc403c4116085100c2)]),(65132461941025,[(2,0x218190240)]),(90752828114083,[(2,0x290130425)]),(62955815710280,[(2,0x340031083)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 672, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 672, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(93669496030595,[(22,0x38001a000c40060412a00b4805a022d0096601321049014450322419110c8826440b220550883824140c2e028300ca)]),(45853342735236,[(17,0x18403c1036041aa00f5003a104500b2600f208a8903c441e1801088a84214122a08410245)]),(44788609656325,[(21,0x1a005c800e200b08058082a4035082281074048a014c820e2803110a8825440861107084a824540c2e029500c0)]),(70723491443725,[(16,0xe005e800b10038403a4035081a81093009908148222404512088844c412620530c01)]),(19461634562574,[(12,0xc80662016900b21048a064411e20590c058421410ae060f024a)]),(58411850058517,[(15,0x7001304098083a403d02026017210c9012c502e240d10838825c40ae108f0148)]),(98444322026390,[(5,0x1a00ac0825020208470142)]),(36401057534105,[(9,0x1c002c083e020e810740258845430220495014a)]),(2491367084570,[(4,0xd000501261807024a)]),(28116209111453,[(7,0x7000b011920208841c10ae060b0246)]),(76075455535519,[(6,0x32019820ca021480ae180700c2)]),(76979145227680,[(7,0x60216a00540438845c10a6084500c2)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 672, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 672, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N3.H3 := by
  intro m hm
  change m ∈ ([1296, 1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1296
  · exact verified1104

end E19StarGroupb101603c49a3N6

namespace E19StarGroupb101603c49a3N7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(67210351576451,[(23,0x7000340018800c20560412900b4104a022d0096601320869014448322083102c88154300a1107050282414108a061700c6)]),(106361260811781,[(21,0x1a005c800e200b08058082a40350822810740489041c442e2215104a8810c220e1095050b824540c2e029500c0)]),(35532679230477,[(21,0x1c00bd001620070807820ba4035081a821130029044480b22411110a8844c412620530c018444421160a070488)]),(58940973947406,[(22,0x320078803c203e080e900b4101a0214c00242092086890644412208f102c8602c2216108505048215c092a028500c6)]),(63892791034771,[(15,0x70013200b9004a106502228049300b9080c80862417108b860041212060f0142)]),(15649553432724,[(5,0x1808498044808e24110c0a)]),(67207943080725,[(8,0xc1026020e820d4080a012c843222170847)]),(110582817751193,[(10,0x3800b8107c041d0816804120208841c212e0907024a)]),(107281046311325,[(4,0xc046501222107042b)]),(58825252314526,[(4,0xd001d022e084b0246)]),(46742550298016,[(2,0x284010422)]),(90752828179619,[(2,0x3020b4082)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 672, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 672, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(35954439902594,[(20,0xe004e803340118203c0465202688134049a02448402404914088823c40861111084781804090e028100c7)]),(61781513438595,[(25,0x1c000d005640031007820ac0825102a82094086a022d0096601321049014450322083102a86014220e0a050482821140c2a028900ca)]),(30529167629188,[(16,0xd0036100f040d8109a0164c02e411520238883c30021105084282454108206130245)]),(88769083155973,[(14,0x340059001c4016020a900d40488885c420e1095050b824540c2e029500c0)]),(37053816412686,[(16,0xc8066201708178407a080d021a8085210488434411e20590c0b8282410ae04850142)]),(12523622547604,[(14,0x38019880ac20060212880140429804482064047140088424408e180300c4)]),(50371671247637,[(12,0xe0026100b01074807a08350202410d110b8825c211e084b014c)]),(21860809978774,[(4,0xc08252022880f1104)]),(48490545210519,[(2,0x290053000)]),(1422944501913,[(6,0x3020f8082a012c820e21150507)]),(64046821630490,[(3,0x6402682112081)]),(74372107371434,[(2,0x3040d1087)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 672, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 672, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 672, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N3.H4 := by
  intro m hm
  change m ∈ ([1344, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1344
  · exact verified1312

end E19StarGroupb101603c49a3N7

private theorem E19StarGroupb101603c49a3N3.checked : E19StarGroupb101603c49a3N2.H1 := E19StarGroupb101603c49a3N3.main E19StarGroupb101603c49a3N4.checked E19StarGroupb101603c49a3N5.checked E19StarGroupb101603c49a3N6.checked E19StarGroupb101603c49a3N7.checked

namespace E19StarGroupb101603c49a3N8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
skip 40,
finish [(66190013799300,[(20,0xc8036100f040d8109a801d0116805930079405c88224407208b8883c30021085048a821040c2604910145)]),(92925260825864,[(20,0xe0036400b10118207c0845020e804d22079085c822a2805120788854408a11070849824541086048f00c3)]),(560997774349,[(20,0xe005e800b10038403c105d0212808b300994044880a4205202289044442a211310498814c300e0911014a)]),(106872808970766,[(9,0x18803c203cc0022819104788164221608570304)]),(108167703869972,[(18,0x310158400c046540068085402798044a02a4417210b9015c500222111084860542212060b0242)]),(74045531015957,[(8,0xc041c8096240d10838815c221e108f0148)]),(13374892663959,[(11,0x7000b020b40879800480862805108b8604c0c2a028700cb)]),(11309876936857,[(7,0x6041f01054020940644812209700c3)]),(61864994984474,[(6,0x34001500584424212a0619024a)]),(27015706235293,[(3,0x6023221070420)]),(10445798458782,[(5,0x1a0039043c502e20890425)]),(30995478796703,[(2,0x32019202b)]),(39602192334240,[(3,0x6102aa01700c2)]),(45089947880620,[(2,0x3400b4021)]),(27223835297352,[(2,0x3400300c5)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 40,
skip 40,
finish [(48801068367105,[(19,0x7001f20098203a4065010a804d28019100c8206280912048822440a6181508428245410a6029700c0)]),(57393917107076,[(24,0xc201e081b02134803a022d010e805940239803c88224407208b89044441e208710238600428221085048a821040c2604910145)]),(76432586605832,[(21,0x1c006c80162023040f8108a103d009a6017220790454500a240f110a881142802110704838210c091e029300c3)]),(18146700899341,[(19,0x7002f40058801c201e082e900d420694044842a4059120788854412620530c038503c1222028b00c5)]),(1388806445582,[(14,0x320198803c203d009e500f21049013c502e208f0885842140c1e049500c6)]),(32281830982547,[(4,0xe0024a02a40430307)]),(97728844675220,[(15,0x6202b01094047a013cc0224417210b9011c50022403110886054280611150309)]),(81012089959576,[(10,0x30211808ba1065082242152020882142122084d024c)]),(99270807158937,[(6,0x3020f8082a4064a0062055014a)]),(9088436326938,[(7,0x680028093402784424212e0619024a)]),(4399289816478,[(3,0x6800e28170425)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(73003259415041,[(20,0xc8066102b04078107a402d02028085402698024a006440320818a0544202205308428245410a6029700c0)]),(70929700008973,[(21,0x1c00bd001620070807820ba40350212808b300994044880a42052022888544226209310298601c281e0911014a)]),(35881869392020,[(19,0x6202b08018084a0215009e6011280a9105c842e410320238a00444222111102386054280606130242)]),(57554069801749,[(19,0x7001308058083a403d0202804b220990864821a404b14028885c4096110f084782414108a0491014c)]),(2513783914649,[(16,0xe002e080b020f8082a4065020e804b20208825c302a1419088c8425c120e060d00c3)]),(19861274888730,[(13,0x1a001c804e202e809140279800c8226141708848425c10a606190309)]),(72061323282845,[(2,0x3020b0246)]),(45630170547614,[(5,0x1a0039043c502e20890425)]),(72959993780516,[(4,0xd001e400e421500c9)]),(67844109900711,[(6,0x3200d202388804302a049700c5)]),(85461276210600,[(4,0xd00262006048700c2)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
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
skip 416,
skip 1877,
skip 391,
skip 391,
skip 424,
skip 424]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 580, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 580, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N2.H2 := by
  intro m hm
  change m ∈ ([1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1104

end E19StarGroupb101603c49a3N8

private theorem E19StarGroupb101603c49a3N2.checked : E19StarGroupb101603c49a3N1.H1 := E19StarGroupb101603c49a3N2.main E19StarGroupb101603c49a3N3.checked E19StarGroupb101603c49a3N8.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N9

private def H1 : Prop := ∀ m ∈ [776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 1184] : List Nat).all (fun m => (([776] : List Nat).contains m || ([1184] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19StarGroupb101603c49a3N1.H2 := by
  intro h1 h2
  intro m hm
  change m ∈ ([776, 1184] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19StarGroupb101603c49a3N9

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N10

private def H1 : Prop := ∀ m ∈ [3328, 1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 776] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 776] ++ [m])

private def H3 : Prop := ∀ m ∈ [1184, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 776] ++ [m])

private def H4 : Prop := ∀ m ∈ [1216, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 776] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1096, 1104, 1184, 1216, 1296, 1312, 1344, 3328] : List Nat).all (fun m => (([3328, 1096] : List Nat).contains m || (([1104, 1296] : List Nat).contains m || (([1184, 1312] : List Nat).contains m || ([1216, 1344] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb101603c49a3N9.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([776] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 580, 776] [1096, 1104, 1184, 1216, 1296, 1312, 1344, 3328] [8, 8, 8, 8, 8, 0, 0, 41, 41, 0, 0, 41, 1110, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 417, 392, 392, 392, 1746, 425, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb101603c49a3N10

namespace E19StarGroupb101603c49a3N11

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(22076401032068,[(22,0x3400d8806c201e081b0213808aa401d08228087402ca011c880e220f10438811c30021087048a821040c26049100c5)]),(35303978452232,[(18,0x310018207a2055081e804d22079085c8092280512078882c408a141508408282c1086048f00c9)]),(53520328366986,[(19,0x6800f01138082a203d0416820540229401ca00a440721068a024482a20851024842041222060d024a)]),(11066352579596,[(20,0xd003620130801820ca402d101a840d410aa013484224047140689034442e204d0a058442c2116084100c9)]),(73338106976782,[(20,0xc401e102f080f820aa1055021a8085220090824502e241911048823c40b2110f0842828240c1e04950142)]),(29481198008975,[(19,0x680070803820ac0405102284154044a020d00ae500f20218880c4112140304888240c108606150144)]),(38054267257747,[(5,0x1408c9405480860a0500c8)]),(965336939028,[(10,0x3020b808ca0424a02a404714088605422120a0b0309)]),(111865515776150,[(8,0xc0825201e44031201882142806110d0142)]),(86090743697561,[(5,0x1a002a4064841e18150507)]),(70473091851678,[(4,0xd004d022e14190425)]),(4613634570655,[(5,0x18109a205d042624090c03)]),(13557485473184,[(2,0x2180f0144)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 776, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 776, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64957354515332,[(20,0xe0036201b08078206c084d400e84114109a01648822440712088883c300210870509821040c26049100c5)]),(63891280774408,[(19,0x7001b20058808c103d009a500122079085c500a240f110588114282a110108408282c1086048f00c9)]),(88704683678602,[(21,0x1c005d001e041b01138082a082d040a805740229401ca00a4407140489054441a20851024842040c1a049500c0)]),(14983901714700,[(20,0xe0026801b100b820cc0425402aa00d4805a0854842240471402890143002140b08858422c141a084100c9)]),(19249467633933,[(18,0x310038403c04452006840d280291014840a4059120888854412620530c018503c142a0851014a)]),(37023491654547,[(7,0x64012840f40239010c302a060f0142)]),(94937463048981,[(7,0x70013080542008a014221a108f014c)]),(37234562053014,[(11,0x6802b040d8104a403d081e20850a0184444140e04830142)]),(5789901480474,[(14,0x34001880bc080540168093280b9404c80a6220510258605c22120a050142)]),(22171427318175,[(10,0x32019820cc04050426809522019084c808624170428)]),(58077924590755,[(3,0x6400690150303)]),(14590560993445,[(2,0x211110302)]),(82519240551206,[(5,0x18408a0204501e14090306)]),(11184925971367,[(2,0x24053024b)]),(73989809654093,[(2,0x3080d500c)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 776, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 776, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N10.H1 := by
  intro m hm
  change m ∈ ([3328, 1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified3328
  · exact verified1096

end E19StarGroupb101603c49a3N11

namespace E19StarGroupb101603c49a3N12

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(48460385164164,[(19,0x6801b200d8403c10460426a00f5003a104500b2440711078600428221087048a821040c22048b00c5)]),(23779994741004,[(15,0x70013400d8805c10660212a00d480590844808e24050c008502c2116084100c9)]),(10451226801165,[(20,0xd0016200708074806a10350212501122079085480b22411110a8824c40a618070a0782444108e028b00c5)]),(20561548843534,[(15,0x640331007840bc203d2016440121048a05c48322209102c8443c210a060f024a)]),(91105719845779,[(16,0xe0026401310155004a04650092501521019010c482e22171023824441212060f0142)]),(98444313637782,[(19,0x6802b040d8104a403d081e8101402594054a01a405514098a034482620850a0884444211a08470142)]),(5789901425178,[(16,0xd0006202f01015005a024d009e501728099014c440a204b0884824240c3204950142)]),(27527871531421,[(6,0x38005808ca0464881a11190246)]),(74982345193887,[(14,0x38017900cc106604270101420aa02148806420320218905c4116204b0c03)]),(74786564410784,[(8,0xe0056102b010b40438a05c2802084500c2)]),(93777826972963,[(2,0x220830303)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 776, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 776, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(110936212939397,[(20,0xd0016400704198102c0415201a84154048a0144a016440b210b882544086180d0a068441c142e091500c0)]),(99075652863240,[(20,0xe0036400b10118207a200d081e804d28009103c842a2805120788114282a110108408280c1086048f00c9)]),(71112497634186,[(15,0x7001740078106c0415101e804528028a024482a20851024842041222060d024a)]),(98412123468813,[(20,0xd0016200708074806a2045081a810928089085480b2240f10498814c300e140f050382444108e029500c5)]),(99726386043406,[(14,0x320198803c205e101e810d404291004503224190887842140c1e04950142)]),(64571512347410,[(11,0x6042b020b8084a404d01164051140b8215c1096060100c1)]),(82034732368787,[(6,0x380099004c202d009240430142)]),(97746376997012,[(7,0x700330419202386054300611090301)]),(40957080570394,[(4,0xc040480a610970142)]),(72233566124447,[(3,0x608330213408a)]),(71831625338272,[(5,0x1820a9010c301e04810144)]),(88761229947560,[(2,0x290190243)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 776, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 776, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N10.H2 := by
  intro m hm
  change m ∈ ([1104, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1104
  · exact verified1296

end E19StarGroupb101603c49a3N12

namespace E19StarGroupb101603c49a3N13

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(62964758027140,[(19,0x6801b200d8806c201e081b02135003a0164a02e440712088883c30021085048a821040c26048b00c5)]),(49359271010949,[(20,0xd001640071005820cc0415101282154048a0154842e2217102186024220e0a17048a81854092a029500c0)]),(81380388734216,[(21,0x1c006c80162023040f8108c0445102a8107402694054881e421714028903c442a204508838282c1086048f00c3)]),(743736679306,[(22,0x3800ba003c404e0827020d8089c04150416820540889401ca00a440721068a024482a208510248420c1222060d024a)]),(1656484638989,[(15,0x7002f08074108a0425011650052202908144822209310298285412220851014a)]),(73338106976782,[(11,0x6102f080f500ca021488024209140b8443c210a0a090142)]),(15505196733591,[(16,0xe0016200b040b808ba083d021e808520218a014222610850484821440c0e029900cb)]),(67362628633114,[(5,0x19000c2005401640531102)]),(8899610236318,[(5,0x18103a023480a620890887)]),(31001921501599,[(8,0xe005d0202805520218905c4116180f050b)]),(48741874339232,[(6,0x3010b5002a0134808604810144)]),(100746252009901,[(4,0xa201ca022404b1049)]),(38749626515675,[(2,0x288110843)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 776, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 776, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(28706909734152,[(19,0x7001b20058808c103d102a804d28009103c842e2805110a88114282a110108408282c1086048f00c9)]),(53520261258122,[(20,0xe002e800f020d8089c0415101e820b4102a0445008a500728029101c841a2809104288124210209110240)]),(45637747618061,[(18,0x320118801c201e0222900d4108a0424a00a4405210290164442a209110288422c142a029500c5)]),(38153730693646,[(18,0x320198803c205e101e82034086a021488024209140b8823c40b214150887828240c1e04850142)]),(20462081737619,[(12,0xe0026202b080b4804a0124a02a40431046824240c1e028500c8)]),(74046744218389,[(19,0x7001301074807a08350202804b22019086480962805110b8812c301a140d088782414108a029900c8)]),(19643575350166,[(16,0xd0056402f040d8104a403d101e810f202a8882428061111050382404108e04830142)]),(67362628133402,[(6,0x340018100c0405012622050484)]),(2749217068446,[(8,0xd001d011a5013202988224221e084b0301)]),(89423804566944,[(7,0x6042b010b4106a0214301e06050240)]),(5301366457507,[(7,0x64007020b10418605c2122060700c2)]),(13993020535464,[(5,0x1a004c10550432208500c2)]),(71058575262634,[(2,0x3400d0c0c)]),(12785405938093,[(2,0x288070307)]),(39455226370103,[(3,0x6082a80830c06)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 776, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 776, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N10.H3 := by
  intro m hm
  change m ∈ ([1184, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1184
  · exact verified1312

end E19StarGroupb101603c49a3N13

namespace E19StarGroupb101603c49a3N14

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(19807778505992,[(20,0xe0036400b10118207c0846022281154049a0134842e240f1105881142802109305058241c1086048f00c3)]),(35928125545354,[(22,0x3800ba003c083602270105420aa082d040a811140229401ca00a4407120a88834410a20490840828341222060d024a)]),(20561548843534,[(19,0x640331007840bc203d40328203220090824502e241911048823c40b2110f05048214c0c1e04950142)]),(46850377057171,[(20,0xe0026401310095004a103d02328049280a9102484064043120b8825c211a0a050488824240c1e028500c8)]),(81215052329878,[(17,0x1c00bd0056100f040d8104a103d0202804d28068a034410a1403088884244211a08470142)]),(45356066361882,[(9,0x1a001c20060202809540499404c221206190142)]),(79269159720350,[(7,0x6040f01075002a080d011a28090a0b)]),(22205787060639,[(11,0x6103304198109c040540168213404a9100c8086220b00c2)]),(4761417616800,[(6,0x3041528019010c281e110f0240)]),(40479270995107,[(4,0x9402c8082280300c2)]),(13383681497895,[(2,0x280551406)]),(67210251109290,[(2,0x3040d140c)]),(19268653196460,[(3,0x68012a01300c7)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 776, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 776, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(110797961864709,[(22,0x3400b9001c4016100b01054806a105504228107402891064842e2217104a8810c301a140d08838285c122a061700c0)]),(99075652863240,[(21,0x1c006c80162023040f4207a0455009a500122079085c481e220b102285054220210810505824541086048f00c9)]),(88704683678602,[(19,0x7001740078409c0836022701054105a081502228045280394014880e20851024842041222060d024a)]),(10451193246733,[(21,0x1c00bd0016200708074806a103504228109280890164481e221510498814c300e140f050382424108e029500c5)]),(55677335674254,[(15,0x6400f10078403c0825201680852200888243016110f048b8183c092a028500c6)]),(64614344786835,[(5,0x19004a01248086060f0142)]),(3699482860438,[(8,0xc10360412900f420788214280608470142)]),(33073665290393,[(4,0xc083e020e240d014a)]),(36559973339674,[(6,0x340038080a024ca02e24191025)]),(89080215571872,[(14,0x30415810ac042d041a80874042908248086180f0a008443c10a208450302)]),(22893557220515,[(2,0x240410848)]),(11184901331879,[(2,0x24047024b)]),(35984663425704,[(2,0x280850500)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 776, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 776, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 776, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N10.H4 := by
  intro m hm
  change m ∈ ([1216, 1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1216
  · exact verified1344

end E19StarGroupb101603c49a3N14

private theorem E19StarGroupb101603c49a3N10.checked : E19StarGroupb101603c49a3N9.H1 := E19StarGroupb101603c49a3N10.main E19StarGroupb101603c49a3N11.checked E19StarGroupb101603c49a3N12.checked E19StarGroupb101603c49a3N13.checked E19StarGroupb101603c49a3N14.checked

namespace E19StarGroupb101603c49a3N15

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
skip 40,
finish [(73959874304900,[(24,0xd0036401b08078208c084e021a8087402ca011cc01e501722039045c481e220f10438811c30021105084282454108206130245)]),(75333074781448,[(21,0x1c006c80162023040f8108a2055009a6017280a9103c842e411514028903c442a204508838282c1086048f00c3)]),(17599361298701,[(21,0x1c00bc400e100f01114108a022d00b26013280291014840a405912078885441262053050a8241c10a2029500c8)]),(6817250843150,[(13,0x1900cc401d0406808521048a05c2216108505048215c0c1204950142)]),(19362570371987,[(8,0xe0026401642032021860040c1e028500c8)]),(102104670155670,[(9,0x1a00ac1035101e500d140688214211a0a070142)]),(97635716432025,[(10,0x3800ba002c083e020e820f2020860442232109700c3)]),(4123530191386,[(5,0x14403a0844820622050142)]),(550193812894,[(2,0x24053140b)]),(107417971243423,[(3,0x6083282132021)]),(2972948519847,[(2,0x24053024b)]),(35607787897643,[(3,0x6022a880d2027)]),(32817048336813,[(2,0x301091402)]),(80520068923694,[(2,0x288030304)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(74492452871044,[(22,0x3400d8403c10360426808b4043a0165008e600f280b9101c822e280110438811c220a1085048a8210c0c26048b0145)]),(66543424209800,[(25,0x1c006d0056400b1011820ac0846022a88034083a0134c02e601522079085c822a2805120a88454412a204508838280c1086049500c3)]),(96761825276941,[(21,0x1a002c400e100f04174408a04250116600528089103c842a241110898824c40a6180708458281c1222048b014a)]),(80385465451411,[(19,0x7001780099005c80262013080b408ca0124a02a4043120b8845c411a18010502824240c1e028500c8)]),(11434303076500,[(12,0xc8066083301094400a0214a02a4109202b8a004300606130242)]),(39960670554901,[(8,0xc041c821a404b120b89034221e108f014c)]),(14059058626713,[(7,0x70017020f808290104412e1811084b)]),(36009278245402,[(2,0x32013084a)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(39324992314244,[(22,0x3400d8403c1036042682134043a0165008e600f280b9101c822e241111078821c408e180108428284c122a08410309)]),(111343422711301,[(18,0x3400b9001c4016100b0105408391064820e2215104a8810c30121107050b824540c2e029500c0)]),(101721353848072,[(21,0x1c006c80162023040f8108a041d009a501522079085c822a240f110a88114302a11070505824541086048f00c3)]),(8800895054861,[(22,0x38017a002c400e100f04174108a04250116600528089103c842a241110848824c40a6180708458281c1212048b014a)]),(42001622931982,[(10,0x320074101a0214c002210d08858421410ae06090142)]),(45201093362579,[(16,0xe0026401310094088a0124c02e404312078845c411a18010502824240c1e028500c8)]),(11410680756756,[(10,0x308018201c0465010a804f30089405480ae22110241)]),(66348949621525,[(7,0x6020e820d210c9012c481a110f0847)]),(27268314366105,[(5,0x18107a083c8082211500c3)]),(46199236935072,[(2,0x3010b0422)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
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
skip 416,
skip 1877,
skip 391,
skip 391,
skip 391,
skip 424]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 580, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 580, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N9.H2 := by
  intro m hm
  change m ∈ ([1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1184

end E19StarGroupb101603c49a3N15

private theorem E19StarGroupb101603c49a3N9.checked : E19StarGroupb101603c49a3N1.H2 := E19StarGroupb101603c49a3N9.main E19StarGroupb101603c49a3N10.checked E19StarGroupb101603c49a3N15.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N16

private def H1 : Prop := ∀ m ∈ [784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([784, 1216] : List Nat).all (fun m => (([784] : List Nat).contains m || ([1216] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19StarGroupb101603c49a3N1.H3 := by
  intro h1 h2
  intro m hm
  change m ∈ ([784, 1216] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19StarGroupb101603c49a3N16

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N17

private def H1 : Prop := ∀ m ∈ [3328, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 784] ++ [m])

private def H2 : Prop := ∀ m ∈ [1096, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 784] ++ [m])

private def H3 : Prop := ∀ m ∈ [1184, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 784] ++ [m])

private def H4 : Prop := ∀ m ∈ [1216, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 784] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1096, 1104, 1184, 1216, 1288, 1312, 1344, 3328] : List Nat).all (fun m => (([3328, 1104] : List Nat).contains m || (([1096, 1288] : List Nat).contains m || (([1184, 1312] : List Nat).contains m || ([1216, 1344] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb101603c49a3N16.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([784] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 580, 784] [1096, 1104, 1184, 1216, 1288, 1312, 1344, 3328] [8, 8, 8, 8, 8, 0, 0, 41, 41, 0, 0, 41, 1151, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 417, 392, 392, 392, 1746, 425, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb101603c49a3N17

namespace E19StarGroupb101603c49a3N18

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(22059223784324,[(22,0x3400d8403c1036042701154803a1045010e805940239101c822e2801108a8821c408e1411084382454108606130248)]),(2830453033606,[(20,0xd004e2023040d810ba1025041281194044a0114881a4119140a88464411e180b08858242c091e028f00cc)]),(56818863250314,[(17,0x1a003c0415101e820b4102a0114a0064407140488424410a20490881842041222060d024a)]),(14362742076428,[(19,0x68013100b8400c10660212900b4406a103482264047140089034411e204d0a058422c109a028f00c9)]),(40253291037587,[(18,0x310158400a2005081e8219408c940548812411120218905c4222208d0502824240c1e028500c8)]),(1515097995796,[(13,0x1820cc082e023281094041a013ca02a40470c0a84424210a0a0b0309)]),(94271180681366,[(12,0xc201e041290114107a0134a01a440312018500c22220a070423)]),(103463121364119,[(3,0x5021e14150424)]),(85534643454361,[(5,0x1a001a0254481a18150507)]),(40957081632154,[(4,0xc20050126204b0509)]),(74218281311646,[(2,0x2810f1024)]),(6812657834399,[(4,0xc084d102e204b0c03)]),(31457605327137,[(2,0x20a090240)]),(31913019155628,[(2,0x2404b024c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 784, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 784, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(71674685987716,[(20,0xc201e081b020d5007a801d0116805922089101c822e280112088601428221085048a8210c0c2604910145)]),(10456535512077,[(20,0xe005e800b20178801c201e042e900d4206a0444a02244052022890444226209310298601c281e0911014a)]),(93304744149907,[(17,0x1c004c802e202b080b4207a04650092501522049010c482e21111023850541212060f00c8)]),(36663348874005,[(17,0x19004c2016020e900f4806a10050202440320869012c480621070c068443c211e08450148)]),(100643370447766,[(17,0x1a00ac10360412900f4207a04050096501528069040480aa280d1080882142222108d0423)]),(77074894726295,[(17,0x1a005d00160817020b808bc04152026809920218a024500a21170c09850541092060700c2)]),(41546446700697,[(8,0xe002e020a804128018a044223210970306)]),(5789905095194,[(13,0x1a000c804e2002a00b40499405c8226404f102584424212e049500ca)]),(77181368457631,[(7,0x6201f04198080a802c500e208b1025)]),(72037783780768,[(6,0x38015900ac403d010e41050422)]),(97080530639140,[(3,0x5020a210d0248)]),(35481290313893,[(2,0x301170242)]),(20172665661869,[(2,0x220930307)]),(20760289839421,[(2,0x380010243)]),(99211808695363,[(2,0x2900b024b)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 784, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 784, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N17.H1 := by
  intro m hm
  change m ∈ ([3328, 1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified3328
  · exact verified1104

end E19StarGroupb101603c49a3N18

namespace E19StarGroupb101603c49a3N19

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(66039688895364,[(19,0x7001b400d8403c10360427010d5003a10450426805922039045c5002141108438284c108606130248)]),(14434145894668,[(20,0xe0026801b100b820cc0425401a900b20899011c500a240510828823c3002140b0845828341082028f00c9)]),(13751303693457,[(19,0x6802b2019900bc0815201e84134102a0124a02e410b20248821c22160a05042681814090e028500c3)]),(40425065087891,[(15,0x6401710158405a103d0432501522049010c482e2111104b8811c140a060f0142)]),(54006078912660,[(21,0x1c00cd0066403310158400c04254006808f40279105c8206405714008605430061403088a842141406060300c4)]),(89439907007253,[(9,0x18402c0825201e840122018900c420e180d0887)]),(59481500722327,[(7,0x608168207404c8840430260849024c)]),(85644067080601,[(8,0xe002e041ea009404ba012ca00628111083)]),(24370450573727,[(10,0x38017820cc084e02028095402a8905c409618070842)]),(9085220182181,[(2,0x304050880)]),(40682612667430,[(2,0x310030246)]),(28085907554601,[(8,0xc101d200a50111024850142216049900cc)]),(9700764308655,[(2,0x241111020)]),(35914702671282,[(2,0x3010d2807)]),(66645589826747,[(2,0x340171027)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 784, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 784, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(71743939615620,[(23,0x7001b400d9006c4036100f04118109a401d010e805940239101c822e280110438811c28221105084282454108606110245)]),(19246187361293,[(22,0x38017a002c805e20070807820bc085d201a840d410894044881e405912078824c40a618070a07828541222029500c5)]),(2977950636558,[(12,0xc203d0406808522008a05c482a2053088584214141204950142)]),(31457197491091,[(12,0xa103d04328049280a90444808624170502824240c1e028500c8)]),(107092277213332,[(23,0x6202b04198084a400d100284034101a023d009e410920819011c5002240310288605430061403088a842141406060300c4)]),(111929266950297,[(6,0x30107404b9400c882a2811104a)]),(67345358087578,[(6,0x340039000c0405100e50170142)]),(70486891124126,[(5,0x18083a085ca026084b0141)]),(107969841510815,[(4,0xa1024482e085100c2)]),(19604823018912,[(7,0x6042b010b4409910048086180f0240)]),(65283864437547,[(2,0x2880d1049)]),(111077857338540,[(2,0x2500b0247)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 784, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 784, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N17.H2 := by
  intro m hm
  change m ∈ ([1096, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1096
  · exact verified1288

end E19StarGroupb101603c49a3N19

namespace E19StarGroupb101603c49a3N20

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(62947580779396,[(17,0x1a006c201e081b02135003a0164a02e4407208b8a00448221105084282454108606110245)]),(83036098626440,[(23,0x7001b40159002c4046082b0211808aa2055041a8107402691054820e2805120a8841c412a204508838282c1086049500c3)]),(4592027376522,[(17,0x1c005d001e202704138082a081502225003220388424410a204908418283c1222060d024a)]),(108522076412430,[(16,0xc8066200f08178407a080d010a4401140c8823c40a6110b08428282410ae06090142)]),(19130885519508,[(22,0x38019900cc4056100304198084a800d100281094047a013ca02a441720849040c80ae28010c0a8600c1406060300c4)]),(72396246797077,[(15,0x7001308058104c041d041a810120869012c48062117102b86034221e108f014c)]),(83399076754326,[(13,0x1a00ac10360412880f4042a0134a01a4055108088214211a04830142)]),(24296189108503,[(3,0x68016820f0c04)]),(15172244746393,[(3,0x540120a0f014a)]),(67345356503578,[(5,0x19009a024c809e09090142)]),(10446605768094,[(2,0x301071044)]),(33200944765343,[(4,0xa0254482e208b0c07)]),(37197009075616,[(2,0x2180f0240)]),(18877524237492,[(2,0x2880d1207)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 784, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 784, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4467363320836,[(21,0x1a006c8036201b08078206c084d040e81074043a0165008e4407208b8823c409e1405048a8210c0c26028700c3)]),(56818796141450,[(20,0xe002e800f020d8082a203d041682054088a0114a006440720888a0244212208510248440c210209110240)]),(98411025609741,[(20,0xd001620070807810ba40350422808b28089103c80b2281110888824c40a618070845828541222048b014a)]),(21841457984406,[(21,0x1c00bc201e081a900f4407a0405009a500d20808a04c501a21010a01844442122108d05038211c0c1204830142)]),(50686540162199,[(11,0x6080b01054107a043d013240431404850541092060700c2)]),(6376251326617,[(12,0xe002e020e804b28019100c80821815088c8283c0c1a029500c3)]),(67345360173594,[(9,0x19009c2005202e8093280b9013c2212109700ca)]),(54427070879134,[(2,0x301071044)]),(33200903346591,[(3,0x6083281150c03)]),(89954219408800,[(2,0x2410b0c07)]),(107512427287076,[(2,0x288092025)]),(20891942333222,[(5,0x19004c400d10120a1900ca)]),(5524203218092,[(2,0x30105480b)]),(12235650116013,[(2,0x320094403)]),(97487907474866,[(2,0x320090243)]),(66568419826108,[(2,0x304192808)]),(74290614210109,[(2,0x320010c06)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 784, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 784, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N17.H3 := by
  intro m hm
  change m ∈ ([1184, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1184
  · exact verified1312

end E19StarGroupb101603c49a3N20

namespace E19StarGroupb101603c49a3N21

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74835781917572,[(18,0x3400d8403c10360426a00f5003a084d00b2501722039045c50021087050982454108606130248)]),(23106313389320,[(19,0x7001b20058808c103e0422820d408aa024d009a41071207881142802109305058241c1086048f00c3)]),(57368585509770,[(21,0x1c005d001e041b0105420aa082d040a811140229400c880e28091084882144092110308408283c1222060d024a)]),(49049400837011,[(23,0x70013200b9004c40562012a0094207a086502328049280a910248086241710888825c4092108d0502824240c1e028500c8)]),(54291639351828,[(18,0x310158400c1066043301195001a0425011e804f280a9105c80ae280110848504c221210850309)]),(28416726438677,[(13,0x19004c2016020e840120868a01448062117102b8500c221e0845014c)]),(83414109139862,[(9,0x1a00ac201e081a4101120988214280608470142)]),(50304004471322,[(2,0x340034049)]),(83014371202462,[(2,0x301071044)]),(24404810324383,[(3,0x61032280700c2)]),(28040138800544,[(2,0x3401500c2)]),(11618451951165,[(2,0x240430243)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 784, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 784, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72636758662020,[(21,0x1a006c201e081b02134803a084d010e8059402391044880e411710438811c28221087050982454108606110248)]),(24486307468805,[(19,0x6800b20038802a4035083284154108a0144a01a4053104a8810c301a140d0883828241212061700c0)]),(74411032517514,[(20,0xe002e800f20138409c0836020a84154105a0815008a50032203904444212208510248440c2102060d024a)]),(10999874270221,[(22,0x38017a002c805e20070807820bc085d201a840d4108a0424a022405912078844c412620530a078422c140e0909014a)]),(66813369090963,[(10,0x38009880aa044500924409120b88444302a060f0142)]),(38312347865877,[(14,0x302098083a403d08028101402590434480621070c0786034221e0845014c)]),(4077473543062,[(6,0x380178206a043c222208470241)]),(32765872504985,[(8,0xe002e041f0105220a9010448120a0f00c3)]),(40958154072602,[(9,0x1880bc20050126501720819013c4832204b0884)]),(45649479548320,[(13,0x1900ac403e102b04158085a021c420a20850c078503c10a2084500c2)]),(40709112177836,[(4,0xc402480961805024c)]),(111261607675192,[(2,0x250170425)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 784, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 784, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 784, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N17.H4 := by
  intro m hm
  change m ∈ ([1216, 1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1216
  · exact verified1344

end E19StarGroupb101603c49a3N21

private theorem E19StarGroupb101603c49a3N17.checked : E19StarGroupb101603c49a3N16.H1 := E19StarGroupb101603c49a3N17.main E19StarGroupb101603c49a3N18.checked E19StarGroupb101603c49a3N19.checked E19StarGroupb101603c49a3N20.checked E19StarGroupb101603c49a3N21.checked

namespace E19StarGroupb101603c49a3N22

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
skip 40,
finish [(71484826060040,[(21,0x1c006c80162023040f8108a024d009a6005210b90454481e2215102285004220e109305058241c1086048f00c3)]),(1320095357454,[(18,0x320198803c205e101e8203220090824502e241911048823c40b2110b05048214c0c1e04950142)]),(29258174235539,[(20,0xe0026401310094207a0124c02e501522049080c80862417104688124211a0a050488824240c1e028500c8)]),(100934152761497,[(18,0x3800ba002c083e020e840b40259400c882a240d11048503422321097050a8241c10aa029500c3)]),(20067433144858,[(16,0xd000e100301014108a024d009e6003280b908148206280b10258504c212a09070142)]),(75325171783070,[(14,0x340078403c081e020e820340469104c821e4053140488224282e110f0301)]),(106868182399391,[(8,0xc20660832840941099010c4416208b00c2)]),(19261226171808,[(4,0xc1055080241030144)]),(30978175779105,[(2,0x340170240)]),(55082294248611,[(3,0x50816280300c2)]),(30051894962982,[(4,0xe00048212280f1107)]),(773925788583,[(4,0xc0454a0264053024b)]),(40931752719784,[(2,0x30415140b)]),(91949262734250,[(2,0x3040d2803)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(89077012104456,[(20,0xe0036400b10118207c08450126804d30029085c822a240f102285004220e109305018241c1086048f00c3)]),(82034732893075,[(24,0xe002640172009880ac4025081e811140249805ca02a440921019010c482e2117104688124211a0a050488824240c1e028500c8)]),(109267215497748,[(22,0x38003880ac2006083301194084a020d009e6011280a9105c842e410920819015c5002210910418504c22120a0b0309)]),(38868546126613,[(13,0x18402c041d0802410d140289034420e204b0a018443c211e0845014c)]),(38209374980634,[(11,0x68006809340278812c28261109084a8284c121206190142)]),(36501585707423,[(11,0x610330213420aa0454880640431403884044116085100c2)]),(72020578745760,[(4,0xc1054108a06010144)]),(88622524335267,[(3,0x6041e500b042b)]),(98145671446693,[(6,0x30815808b94004809228030242)]),(1111663748268,[(7,0x68012810322028a04c482620510247)]),(62230496565313,[(4,0xd0045080220830427)]),(21142953623893,[(2,0x2210d0243)]),(93261627490786,[(2,0x3400b00cc)]),(39401560882408,[(2,0x340011089)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(38898471320084,[(25,0x1c00ce000e400710158400c1066023280854041a013cc0225015220b9042482064057140088844410620470a0984424141606130242)]),(4177228071065,[(23,0x7001740058802c083e020e810740259400c8806404111048841c412e1419088c8425c212a0a150483821540c1a029500c3)]),(19861274911258,[(15,0x680072013880bc20050422809130019405c8206280b10848812c28261095014a)]),(75316984501662,[(19,0x7000f08078103a080d022e808d22099085c821e4053140488424411220490a0c8443c121e084b0141)]),(661594113187,[(8,0xc800e041681053001824141096049100c2)]),(77056011538597,[(12,0xc405e102b0405808ba082d009a4209140184204122a085100c3)]),(84911520592552,[(8,0xd0026082a821940818815c090e028300c2)]),(74357076689834,[(4,0xc1035022642151087)]),(89082791961772,[(2,0x2420d024c)]),(101885920431538,[(4,0xc8024842221090243)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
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
skip 416,
skip 1877,
skip 391,
skip 391,
skip 391,
skip 424]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 580, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 580, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N16.H2 := by
  intro m hm
  change m ∈ ([1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1216

end E19StarGroupb101603c49a3N22

private theorem E19StarGroupb101603c49a3N16.checked : E19StarGroupb101603c49a3N1.H3 := E19StarGroupb101603c49a3N16.main E19StarGroupb101603c49a3N17.checked E19StarGroupb101603c49a3N22.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N23

private def H1 : Prop := ∀ m ∈ [800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1096], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [1284, 1296, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [1288, 1312, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([800, 1096, 1284, 1288, 1296, 1312, 1344, 3328] : List Nat).all (fun m => (([800] : List Nat).contains m || (([1096] : List Nat).contains m || (([1284, 1296, 1344] : List Nat).contains m || ([1288, 1312, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb101603c49a3N1.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([800, 1096, 1284, 1288, 1296, 1312, 1344, 3328] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb101603c49a3N23

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N24

private def H1 : Prop := ∀ m ∈ [3328, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 800] ++ [m])

private def H2 : Prop := ∀ m ∈ [1096, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 800] ++ [m])

private def H3 : Prop := ∀ m ∈ [1104, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 800] ++ [m])

private def H4 : Prop := ∀ m ∈ [1216, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 580, 800] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1096, 1104, 1184, 1216, 1288, 1296, 1344, 3328] : List Nat).all (fun m => (([3328, 1184] : List Nat).contains m || (([1096, 1288] : List Nat).contains m || (([1104, 1296] : List Nat).contains m || ([1216, 1344] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb101603c49a3N23.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([800] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 580, 800] [1096, 1104, 1184, 1216, 1288, 1296, 1344, 3328] [8, 8, 8, 8, 8, 0, 0, 41, 41, 0, 0, 41, 1110, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 417, 392, 392, 392, 1746, 425, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb101603c49a3N24

namespace E19StarGroupb101603c49a3N25

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(19327624584068,[(19,0x6801b08078206c084e022a90074208a021d00b28047208b8883c422a1801084382454108206130248)]),(49190933145093,[(21,0x1a002c4016020a900d420ca1055042281074048a0144a0164107110b882544086180d0a068285c122a061700c0)]),(111794427861898,[(19,0x6800f020d8082a203d040a811140229400c82222809110688424410a20490881842041222060d024a)]),(2064580131348,[(17,0x1880ac1066041701194084a020ca02a405714088882c4212208310288605422120a0b0309)]),(111865515782294,[(20,0xd0056100f040d8104c045d201e804d2806908548096280d1080882142806111108468281c120208470142)]),(79493757796505,[(11,0x6200b04158107a102c50221819088c8283c092a029500c3)]),(40957080393114,[(11,0x6202708018209a10450422809321029040c4096028500c4)]),(75867570775454,[(4,0xc201d022e084b0141)]),(3549019560351,[(11,0x6201f0419440ba105d0426421320218601c281e085100c2)]),(89653316486307,[(2,0x288170143)]),(92725270259750,[(2,0x240490246)]),(31912482120876,[(3,0x5020242050247)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 800, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 800, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(68462318787460,[(18,0x3400d8403c10360426a007402c94014822e4047110786004220a1085048a821040c26048b0243)]),(93167129503237,[(17,0x1a002c800e200b01054404a0244442a2107104a8810c30121107050b824540c2e029500c0)]),(76982342223112,[(22,0x3800da008c8016081f0211440aa041d0126804d280a9085c820e2805110a8841c408a110708498282c1086048f00c3)]),(3492515748746,[(21,0x1c005d001e202704138106c0415041682054088a0114a0064111202b8a0244212208510248440c21060911024a)]),(554555749389,[(15,0x7002f10038403c105d04228109404594044842a281110888824c40a60911014a)]),(107972316404238,[(8,0xc8066200e8203140c8823c10ae060f0142)]),(108167435434516,[(14,0x310158400c0465400688014084a0215009e501521059015c302a0a0b0305)]),(15505196606615,[(5,0x1c002a083c8086060700cb)]),(13522978877593,[(7,0x70016a0094107a012c3022029500c3)]),(67345356314010,[(4,0xc20048206028500c4)]),(14294089160094,[(2,0x240530141)]),(26603875457439,[(6,0x320198080a01548086208b0428)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 800, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 800, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N24.H1 := by
  intro m hm
  change m ∈ ([3328, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified3328
  · exact verified1184

end E19StarGroupb101603c49a3N25

namespace E19StarGroupb101603c49a3N26

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(68245691470724,[(20,0xe0036801b08078208c084d400e84114109a0164822e4107110786004280a0a130420818440922048700c3)]),(14006577997317,[(20,0xd002e400710058402c0415201a84154108a024500a2500b20838a054442e2115104a8810c142e061700c0)]),(9486343575820,[(20,0xe0026801b100b820cc0425401a900b410a908448226404714028885c420a18010a058422c141a084100c9)]),(1999585522701,[(14,0x380178403a1034a0224205202c8a0444222209310298600c2806108b042c)]),(30456330475792,[(11,0x62027040d8086a025ca0124209202a8a02c300a1419024a)]),(37504528745363,[(11,0x6401710098405a103d008e501521019010c4222060f0142)]),(55081966811668,[(15,0x7003340198400c10654006808f40279082c80ae280111058811c22120a0b0309)]),(31514871481496,[(12,0xc805e4023041720208821c40a218030a0c84244109a0615024c)]),(19071000928794,[(11,0x6800720135005a404504224103104a8812c282611090142)]),(31963424506269,[(7,0x60416840f20208440c210608570246)]),(76505501786785,[(11,0x6042ea005480a940545032210510228606410b204810148)]),(14590560993445,[(2,0x2804d0840)]),(110008243824678,[(6,0x380038206c040d012608490144)]),(100795125732263,[(3,0x6040280831046)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 800, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 800, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72310875298692,[(22,0x3800da006c8036201b08078208c084d200e84194043a0165008e5005208b8883c30021105084282454108206130245)]),(49190497100421,[(20,0xd001640071005820cc0415201a84154108a024500a2500b20838a00c442e2095050b824540c2e049900c0)]),(110070769141000,[(20,0xe0036400b10118207a2055081e804d28009085c822a2805110588114282a110108408282c1086048f00c9)]),(18149519765773,[(19,0x7002f20118801c201d201a840d410894014840a4059140388854412220530a0782854120e029500c5)]),(28708418421651,[(5,0x14024904448086060f0142)]),(97085960618137,[(17,0x1a002c083e020e4215208a9015450222095102a86064302a1419088c8425c0c1a029500c3)]),(64046825300506,[(14,0x340038400c0405100e82114049908148206209510258504c221210970142)]),(5498801444254,[(7,0x6020e8217404688224282e084b0141)]),(109616961468831,[(5,0x1820ca084d012a40430c03)]),(31151406426918,[(4,0xa20048092060d0249)]),(82162741457576,[(2,0x304150141)]),(30295626256838,[(2,0x3020b4407)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 800, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 800, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N24.H2 := by
  intro m hm
  change m ∈ ([1096, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1096
  · exact verified1288

end E19StarGroupb101603c49a3N26

namespace E19StarGroupb101603c49a3N27

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(50663706106756,[(20,0xd0036101b08078206c0835401ea0074208a0164a00e411720238883c300214070843824541082048b0243)]),(49190949922309,[(20,0xd002e400710058402c0415201a84154083a024500a2500b20838885c412a20430c0685034122a061700c0)]),(21084735642506,[(15,0x7001740078106c0415082a5003202b8a0244212208510248440c21020911024a)]),(90281086911379,[(19,0x70013200b8804c202d2012840f408ca0124a02a420320218885c422220970a0a824240c1e028500c8)]),(96795054715798,[(17,0x1a00ac201e081b02094807a0405009a421514098a034441220850a0884444211a08470142)]),(57903150554264,[(15,0x6402f20118801c105e0422421521089043c500e20510c01842440c2a049900c7)]),(35499132747929,[(12,0xe002e080b0105408390854420e18190c0a844640c1a0495014a)]),(5789905095194,[(10,0x320138800a802d012641091025844240c32028500ca)]),(31963424510365,[(7,0x7000b011950079082c82262107042b)]),(75886076050848,[(8,0xc403e042a808721019010c502621170422)]),(99754927501992,[(5,0x1900ba40641086048700c2)]),(49487454735532,[(2,0x20855030c)]),(19079646300589,[(2,0x3040f4041)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 800, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 800, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(33260632621956,[(18,0x3400d8403c1036042684114045a0164a00a4117140085044220a1085048a8210c0c26048b0145)]),(110746430645765,[(19,0x6800b20038082a4035082a809140288841c412a20430c0685034220e1095050b824540c2e029500c0)]),(70923257984013,[(21,0x1c00bd0016402f10038403c105e042e900d4206a0424a0224215202c8844c412620530a078422c140e0911014a)]),(81484977079187,[(16,0xe0026401710158804c202d2012811940249405484064111202188234140a060f00c8)]),(10884287314068,[(20,0xe006640331015820cc04251002808f280a9082c8206405714008842440a218150c018500c2212061300c4)]),(38312616282901,[(12,0xd0026020e900d4406a040484322805108386034211e0845014c)]),(6925925888153,[(13,0x1c005c4016040b0107480c9080c808221070c0c86054141e049500c3)]),(101195265870875,[(2,0x288111043)]),(75943889621405,[(6,0x380058105a203d023208570246)]),(49479268638110,[(4,0xc801e200e20890425)]),(6640054373539,[(2,0x2084b00c2)]),(66160482720679,[(2,0x3200d024b)]),(90958834479784,[(2,0x220530243)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 800, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 800, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N24.H3 := by
  intro m hm
  change m ∈ ([1104, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1104
  · exact verified1296

end E19StarGroupb101603c49a3N27

namespace E19StarGroupb101603c49a3N28

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73742715372420,[(19,0x6201b08078208c084d401ea007420ca084d00b2411720838883c1426091504208184c0922048700c3)]),(22802680292869,[(18,0x340059001c0415082a82114048a0144442e2107104a8810c281a110708408285c122a061700c0)]),(24205825017096,[(20,0xe0036802320058808c103e042281154049a0134842e41071105881142802109305058241c1086048f00c3)]),(56269073881994,[(19,0x7001740078106c0415082a82054088a0114a0064111202b8a0244212208510248440c21020911024a)]),(81107004228499,[(20,0xe002e401310098405c1025081e8111280a9080c80862111104b881242812108d050282424108e060f0142)]),(55390877301268,[(14,0x310158400c10660232a0034047940548416405714008882c282611090309)]),(49547015115290,[(3,0x68006a011084a)]),(27841333825949,[(6,0x3011950079044c220608450148)]),(84663638644126,[(3,0x6800e28090141)]),(31888434216352,[(5,0x1840aa013480a2028900c2)]),(23386729513125,[(3,0x4a002280300c3)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 800, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 800, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73753582801796,[(20,0xc4036100f04118109a1065042682074043a0164840e4117110786004280a0a13048a821040c2604910143)]),(110763601077765,[(22,0x3400b9001c4016100b01054806a1055042281074048a0144a0164107110b882544086180d0a068285c122a061700c0)]),(36841168154893,[(20,0xe005e402310038403a4035081a821128029081480b2221510898824440a618030a018422c142a0907014a)]),(63892791034771,[(10,0x380094088a0124840641112021884440c1e028500c8)]),(64700895349525,[(17,0x1c004d0026100b01074200a08350202804b210c9043480a6221710838443c211e0845014c)]),(26718558552217,[(13,0x1c005d0016400b020f80829400c80aa2115104b8425c0c1a049500c3)]),(40750922093082,[(6,0x3201340488812c22120a13030c)]),(49497771818400,[(9,0x1810aa021c8406404310828821440a2085100c2)]),(110067686080677,[(7,0x6080a5001108384444210208510242)]),(30426354817959,[(5,0x181009011c411a110b024b)]),(82162741523112,[(9,0x1900bc10552032405310428815c1086048700c2)]),(31337197803817,[(2,0x302174802)]),(40708575143084,[(3,0x6041a81010247)]),(26574124539060,[(2,0x304154085)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 580, 800, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 580, 800, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 580, 800, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N24.H4 := by
  intro m hm
  change m ∈ ([1216, 1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1216
  · exact verified1344

end E19StarGroupb101603c49a3N28

private theorem E19StarGroupb101603c49a3N24.checked : E19StarGroupb101603c49a3N23.H1 := E19StarGroupb101603c49a3N24.main E19StarGroupb101603c49a3N25.checked E19StarGroupb101603c49a3N26.checked E19StarGroupb101603c49a3N27.checked E19StarGroupb101603c49a3N28.checked

namespace E19StarGroupb101603c49a3N29

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
finish [(56906710422404,[(21,0x1a006c8036100f04118109c0435400e8213402c9803ca02e4407208b8903c441e180108428284c1082061100c3)]),(49907676422789,[(19,0x6802b20038802c2016083301055001a0244c016410714018885c30121107050b81854092a029500c0)]),(83029656175880,[(20,0xe0036400b10118207c0845009a501522079085c822a2805120788854408a181508838282c1086048f00c3)]),(44330875466765,[(14,0x38017a002c400e100e8211300994044881e420510898824c40a61803042c)]),(108522076412430,[(15,0x50406808522009082482022819104788164221e108505048215c0c1204950142)]),(38589292395028,[(19,0x700334019880ac2006083301195001a0215008e4417202b8a004442221090c0a844541416060b0242)]),(76244554271509,[(10,0x380098083a08348432404b12068841c40ae108f014c)]),(21002888732951,[(4,0xa0264a006404300cb)]),(30984579325080,[(7,0x608230211808ba0124808220870887)]),(14175813906585,[(7,0x6800b020f404ba012c481a2107014a)]),(67896185807386,[(4,0xa802ca02e42050142)]),(27668985457055,[(2,0x320192021)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 40,
skip 40,
finish [(74492184533892,[(24,0xe0036801b08078206c084e021a90074045a021d00b2804730079101c822e280110438811c300a141108428284c108606130145)]),(107086580228741,[(19,0x6800b2003820cc0815201a84154048a0144c016500b22059042c50062115104a8441c142e061700c0)]),(9146461434893,[(21,0x1c00bd0016402f10038403c085d201a840d300994044840a405912078844c412620530c018503c21160a11042c)]),(70925916691601,[(18,0x34015900cc805e040a900f4209a021ca02e410b20288846422160a05042481814092e028500c3)]),(81484977079187,[(11,0x6202b10098405a011c88124203120b881240c1e028500c8)]),(12224585676948,[(14,0x38019880ac20060212808f280a9085c8206405714008600c2806110900c4)]),(41061395385109,[(6,0x3010742009104c481a204b0887)]),(47476985316504,[(13,0x18801c2046082f0117402498004842a410f20208a01c48321803024c)]),(72095599186333,[(2,0x380050246)]),(36467225969055,[(2,0x28095120b)]),(63309078094497,[(2,0x220450240)]),(71625233751107,[(2,0x25011024b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(73003259410945,[(20,0xe003e403308158203a4065042e8085402698024a006440320818a05444122101102984214142e029700c0)]),(56917445219204,[(21,0x1a006c4036100f04118109c0435040e808740239803c880e4117110786004280a10850509821040c26028700c3)]),(49911967720069,[(17,0x1a00ac800e200b0805820cc0415201a821140289402c820e2803110b88254142e0617024a)]),(109417935242504,[(18,0x3800d9002c4046081f021140269805c881e4217140288854408a140108838282c1086048f00c3)]),(28708419208083,[(14,0x3200b880ac202d040a440321019010c422e208d0c0a850540c1e028500c8)]),(38589292395028,[(17,0x1c00ce000e80330801820cc046501064057140088844410620470c0a84424141606130242)]),(49915202208533,[(12,0xc041d2002820d40489084c80962107104b8443c211e08450248)]),(23490666705814,[(6,0x30209480794034222208470142)]),(878693187737,[(5,0x1a002c083c80822107104b)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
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
skip 416,
skip 1877,
skip 391,
skip 391,
skip 424,
skip 424]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 580, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 580, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N23.H2 := by
  intro m hm
  change m ∈ ([1096] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1096

end E19StarGroupb101603c49a3N29

namespace E19StarGroupb101603c49a3N30

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 40,
skip 383,
skip 383,
skip 40,
skip 40,
skip 40,
skip 383,
skip 383,
skip 383,
skip 383,
skip 416,
skip 1109,
skip 40,
skip 40,
skip 40,
skip 40,
skip 40]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 580, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 580, 1284] tree1284 (by decide +kernel)))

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
skip 416,
skip 416,
skip 391,
skip 391,
skip 391,
skip 424]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 580, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 580, 1296] tree1296 (by decide +kernel)))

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
skip 416,
skip 1877,
skip 391,
skip 391,
skip 391,
skip 424]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 580, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 580, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N23.H3 := by
  intro m hm
  change m ∈ ([1284, 1296, 1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1284
  · exact verified1296
  · exact verified1344

end E19StarGroupb101603c49a3N30

namespace E19StarGroupb101603c49a3N31

/- Check the two-block extensions of these low-mask prefixes. -/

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
skip 416,
skip 416,
skip 391,
skip 391,
skip 391,
skip 424]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 580, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 580, 1288] tree1288 (by decide +kernel)))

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
skip 416,
skip 416,
skip 391,
skip 391,
skip 391,
skip 424]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 580, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 580, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 580, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 580, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 580, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N23.H4 := by
  intro m hm
  change m ∈ ([1288, 1312, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1288
  · exact verified1312
  · exact verified3328

end E19StarGroupb101603c49a3N31

private theorem E19StarGroupb101603c49a3N23.checked : E19StarGroupb101603c49a3N1.H4 := E19StarGroupb101603c49a3N23.main E19StarGroupb101603c49a3N24.checked E19StarGroupb101603c49a3N29.checked E19StarGroupb101603c49a3N30.checked E19StarGroupb101603c49a3N31.checked

private theorem E19StarGroupb101603c49a3N1.checked : E19StarGroupb101603c49a3N0.H1 := E19StarGroupb101603c49a3N1.main E19StarGroupb101603c49a3N2.checked E19StarGroupb101603c49a3N9.checked E19StarGroupb101603c49a3N16.checked E19StarGroupb101603c49a3N23.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N32

private def H1 : Prop := ∀ m ∈ [560], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 324] ++ [m])

private def H2 : Prop := ∀ m ∈ [584], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 324] ++ [m])

private def H3 : Prop := ∀ m ∈ [592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 324] ++ [m])

private def H4 : Prop := ∀ m ∈ [704, 672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 324] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([560, 584, 592, 672, 704] : List Nat).all (fun m => (([560] : List Nat).contains m || (([584] : List Nat).contains m || (([592] : List Nat).contains m || ([704, 672] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb101603c49a3N0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([324] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 146, 324] [560, 584, 592, 672, 704] [16, 33, 112, 0, 310, 0, 0, 33, 33, 0, 0, 33, 33, 33, 33, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 384, 384, 384, 33, 384, 384, 33, 33, 33, 400, 33, 496, 1830, 33, 33, 8, 8, 8, 8, 8, 8] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb101603c49a3N32

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N33

private def H1 : Prop := ∀ m ∈ [1096, 776, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 324, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [1216, 1104, 648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 324, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [1288, 1184, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 324, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [584, 704, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 324, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([584, 648, 704, 776, 1096, 1104, 1160, 1184, 1216, 1288, 1296, 1312] : List Nat).all (fun m => (([1096, 776, 1312] : List Nat).contains m || (([1216, 1104, 648] : List Nat).contains m || (([1288, 1184, 1160] : List Nat).contains m || ([584, 704, 1296] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb101603c49a3N32.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([560] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 324, 560] [584, 648, 704, 776, 1096, 1104, 1160, 1184, 1216, 1288, 1296, 1312] [112, 0, 33, 0, 0, 358, 0, 8, 8, 8, 318, 0, 0, 41, 0, 0, 0, 366, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 400, 1830, 545, 1862, 408, 457, 504, 1838, 553, 1870] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb101603c49a3N33

namespace E19StarGroupb101603c49a3N34

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1096 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21805711164933,[(17,0x1a002c800e200aa0034806a10550422805128069042c8102404b110b8441c1412048100c3)]),(9449470368012,[(19,0x70013400d8804c2026083302095006a402d08328215240890244808e2405110b884142816108b0247)]),(5023244608525,[(18,0x38017a002c400e100e840d4106a0234a00a4109120888854421220530c018500c21160859014a)]),(44647188929038,[(13,0x1900cc401e101f04074042980048202205908428215c092a028500c6)]),(79429942514453,[(17,0x1c004c2016020e900f4106a020500824805202989034443221070c068424414320845014c)]),(103239751058326,[(13,0x1900bc10360412900f402694044900e411520468812c28060a070423)]),(84786508005529,[(13,0x1c005c8016041f01055004a102d01165003240189024302a029700cb)]),(21647981176218,[(16,0xc2006021290114108a0245009e600320418902c409618170a09844241426029500c4)]),(28183853285789,[(9,0x1c002c10560417011530099205c220608570246)]),(48147389307295,[(5,0x1820ca805500aa18070428)]),(18712153626913,[(2,0x218190244)]),(29687890370857,[(2,0x284173008)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1096 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1096] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1096]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 1096]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 1096] tree1096 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89069703980289,[(18,0x320098203c083d401a90194406a0215009a5003240c8902440a618150845828540932029700c2)]),(32026131006851,[(15,0x7000310018104a20150416808b280990144482e2051084382814120a084500c6)]),(82726063998469,[(19,0x6800b20038802c04154022900d4408a10550422805120408885c4086180d0883828241212048100c3)]),(83207124487050,[(22,0x3800ba003c204e041b01055002a402d040a81114042a0114a00a4081202b89054441a220510228500c210204950142)]),(97342050246924,[(13,0x19004c40260812900b410a920048122404712028502c22160a0d0489)]),(27012293833741,[(17,0x1c00bd001620070807808ba8035201a840d404694044442618070a0782424108e029500c5)]),(44647188929038,[(5,0x1900cc101c44120857024a)]),(50664274822035,[(9,0x19004c40260813020b4207a0464811a40430423)]),(17857559804693,[(12,0xe0026100b01074080a0204901a22190c0684434140a0845014c)]),(32836639048598,[(2,0x2840f0848)]),(90383619285530,[(2,0x302010884)]),(1796653191581,[(4,0xa203c902e14050246)]),(74466949108127,[(4,0xa1054900e40430c03)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21996143944961,[(17,0x19004c101e041e90194406a085d009a5003240a9040c409218150a058422c142a0915014b)]),(56956234042250,[(24,0xe002e800f020d8082a402d1016820b4102a044501168085402298024a00a4107202b888144212204910228500c210204810142)]),(54460425675020,[(19,0x6801b10098204a402d042a804730089200481224051110b88414408e140b0845828341226090d0426)]),(35851085617678,[(21,0x1a003c8066200f08178407c101d1006820f404298004811e210d102c850542216108504868215c092a028500c6)]),(41971277693843,[(8,0xc40260817020b408c940248086084700c8)]),(44245570425621,[(17,0x1c004d0026100b01074807a04050102804124029043480a62219108386034108a0491014c)]),(24074975196054,[(15,0x7002f40158104c045d0202804d300a9201c811a404b11048603422220a070241)]),(63978105813530,[(13,0x19009c405e100290174084a024500a2501720819013c440a0a1300ca)]),(72165397369245,[(4,0xe001481261805048c)]),(86114900349343,[(2,0x301012807)]),(4544244548771,[(3,0x4902e181700c2)]),(57489347885875,[(2,0x3801900c0)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N33.H1 := by
  intro m hm
  change m ∈ ([1096, 776, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1096
  · exact verified776
  · exact verified1312

end E19StarGroupb101603c49a3N34

namespace E19StarGroupb101603c49a3N35

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91970647634057,[(19,0x7001f20018407c043d0222808530009202c822a408b20248810422220a0304818125c092a029900c8)]),(56956267596682,[(25,0x1c005d001e041b01055002a1055041682054088a022d010a804528029041c810240571106888144212204910228500c210204950142)]),(35769398567180,[(18,0x3400d8805c1025402aa00d410aa044c90024091202389014442e210510238502c21160a0d0489)]),(18258909764110,[(17,0x1a003c8066200f08178407c101d403260012086890644412110b08478215c092a028500c6)]),(21047927496977,[(17,0x1c00ac8066402f10158209a103d042e810f4043a013cc03250172408902442216084d00c5)]),(57418101864980,[(10,0x380198400c04654006804f12098842428260a010142)]),(26653392933653,[(9,0x18402c041d0806820d404089034420e14030422)]),(85613263467414,[(8,0xd00560412840f24038904c22220a070423)]),(67192885489817,[(6,0x308058083a8024a006240d014b)]),(90366384198170,[(6,0x2804f30019405c28260a050484)]),(28184932258205,[(4,0xc082d081a6013048c)]),(14989604783267,[(4,0xc800e0416141500c2)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(20351166762241,[(18,0x320098203c083d4012900b40269400c902a410312048842440a6181508458245410a60485014b)]),(83104045566858,[(22,0x3800ba003c804e041b01054805a1055080a81114045a0114c012500520839020480ae220d10848812428061081024a)]),(44565492113676,[(16,0xe0026801b10098404c1025400a480120489011c480a220510828811c2816108b0489)]),(70992759462925,[(17,0x1c00bd0016200708074801a1035021a808d300994044482222130c018503c121208470145)]),(18258909862414,[(16,0xd001e403310078407c101d2016600120868882440b2180b08858215c092a028f00c6)]),(68359540278163,[(10,0x304098105a0444811a4043120485024108e028500c8)]),(53041663447829,[(9,0x18402c041d02028081402092014481a08450148)]),(101571058217878,[(9,0x18104a103d009a48072046901544826180d0888)]),(40805950722201,[(9,0x18802c1016020ea00b4045a012ca00640970c0a)]),(107348690487709,[(3,0x7000aa0070881)]),(74535668373919,[(6,0x380175005a105500aa480300c2)]),(62699195406625,[(2,0x2501500c7)]),(99039035200036,[(2,0x280910884)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree648 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91818080396545,[(16,0xc8026201f04074806a2035021a8085402692064810a240910848814c28160a15024c)]),(49621385184643,[(14,0x380018800c0825401688154205a08250116804b30099014440aa090500c6)]),(70992759462925,[(17,0x1c00bd001620070807808ba1035041a810d40469804c4822221310848601c281e09090423)]),(27055002888718,[(12,0xc8066101f0407810398004902e22090c0b8243410ae049500c6)]),(21045780007185,[(15,0x6802b20178209a203d081e82174087a013c90224091202b8600c109a049300c5)]),(53583509979284,[(14,0x380198400c042540068801300890214808e24130c008282c1206049300c4)]),(35449477403413,[(8,0xe0026100b01074807a0104900a090d0422)]),(110352166556566,[(7,0x6802b02094207a0404809614030503)]),(55182012277274,[(5,0x15005a4044900e141300ca)]),(33303982477727,[(2,0x2a00b0428)])] [(0,[(23,0x0)]),(33,[]),(0,[(23,0x0)]),(0,[(20,0x21)]),(0,[(20,0x21000021)]),(0,[(20,0x21000021)]),(33,[]),(0,[(19,0x21000021000021000021000000000021000000000021021021)]),(0,[(19,0x21021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(14,0x21021000000021000021021000000021000000)]),(0,[(14,0x21021000000021000021021000000021000000)]),(0,[(13,0x0)]),(33,[]),(0,[(7,0x21021000000021000)]),(0,[(7,0x21021000000021000)]),(0,[(6,0x0)]),(33,[]),(0,[(6,0x0)]),(0,[(6,0x0)]),(33,[]),(33,[]),(0,[]),(33,[]),(0,[]),(0,[]),(33,[]),(33,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified648 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 648] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 648]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 648]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 648] tree648 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N33.H2 := by
  intro m hm
  change m ∈ ([1216, 1104, 648] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1216
  · exact verified1104
  · exact verified648

end E19StarGroupb101603c49a3N35

namespace E19StarGroupb101603c49a3N36

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44565391450380,[(18,0x3400d8804c1025101a8419410aa083490224091202389014442e220d10238502c21160a0d0480)]),(666713856526,[(21,0x1a003c8066200f08178407c101d1006820f40429023c482a2209102c850542216108504868215c092a028500c6)]),(33175167402899,[(16,0xc8026201304098105a103d011a601720469010c481220490a04828141212028500c8)]),(101590483606422,[(23,0x6802b10178403c105e081b02094807a103d009a60152403902348096241310258500c22221091050682434108e04830142)]),(65567273084314,[(22,0x380019009c2006040301014808a201d0422809140289800ca02e410320418902c440a204b0a098284c120e029500ca)]),(80961490391453,[(18,0x380058105c0465041e8091240b9046481264041110588104300a110308418215c108a048d0148)]),(109651321196959,[(8,0xe005e803304198080a102500aa24090c03)]),(71727213979937,[(6,0x31015420594054821208470240)]),(58970070123683,[(4,0xc800cc006181700c2)]),(30670370188070,[(3,0x60806500b2084)]),(108868833909033,[(2,0x2480f00c5)]),(92017982079914,[(2,0x32011240b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111055511020801,[(15,0x6401304078107a2035010a804d280192064820622090c0a8422c122a0485014b)]),(38119145225602,[(22,0x38013a008c406610330407808ca8035102682134049a0244c012408920218903444222111102884444142a09150140)]),(74365568299145,[(15,0x7001f20018407c043d1006600124059022c809220410c0a8425c1406049500c8)]),(4179709463434,[(20,0xe002e800f10138209c0835400a820b4102a0445008a500520839020480ae2205108488124408a04950142)]),(79749788705036,[(8,0xd00362012a00d410a92004480a21050845)]),(624015285261,[(18,0x38017a002c400e100e820d4086a022d00b26013280889044442621090c038422c108e048b014a)]),(71035467995662,[(14,0x34007900cc401e101f0407500ca0824821a2209102c8442c10ae049500c6)]),(50767353938835,[(8,0xc802604168119300b902344812084700c8)]),(36527380937236,[(5,0x1808ca013c820624110500)]),(70614790585109,[(2,0x281012402)]),(81215108432790,[(3,0x5020250110506)]),(13817465945239,[(2,0x301050428)]),(63978102143514,[(6,0x2a00b40289405c4816110900ca)]),(89324608200988,[(3,0x6042a48110882)]),(33304057450911,[(2,0x301012801)]),(76562231002275,[(2,0x2a00b0c0b)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1160 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(31525834079362,[(16,0xd0046202f08198203c0465401a881340489022480862407110688444282e0a15048a)]),(5638791468419,[(16,0xc401e040288054205a082d0106804b30099401c821a4051102a8505c121a084500c1)]),(4009709023369,[(17,0x1c007c8006101f010f4402a0214c002480b2045901244082181505018240c092e049500c8)]),(39364098329482,[(12,0xe002e800f020d5002a0815008a5005208390204440a180f024a)]),(9398030893324,[(15,0x6801b1009820cc0825401a4801208890244480a2217108286004281608410247)]),(18218350916621,[(2,0x308072808)]),(29842409900305,[(15,0x7002b4015900cc805e08268413300c9405c9022410b2048888143006084d00c5)]),(110194658949652,[(4,0xc2005009e41030500)]),(35449477403413,[(2,0x301070422)]),(13595143312278,[(2,0x2840f0503)]),(90366384366106,[(2,0x250170509)]),(59692664197535,[(2,0x301012807)]),(58970044957859,[(2,0x2a00b00c2)]),(91276647864617,[(2,0x2240700c5)])] [(0,[(23,0x0)]),(41,[]),(0,[(23,0x0)]),(0,[(20,0x29)]),(0,[(20,0x29000029)]),(0,[(20,0x29000029)]),(41,[]),(0,[(19,0x29000029000029000029029029029029000000000000000029029029)]),(0,[(19,0x29029029)]),(41,[]),(41,[]),(41,[]),(41,[]),(0,[(12,0x0)]),(0,[(12,0x29)]),(0,[(12,0x29029)]),(0,[(11,0x29029029)]),(0,[(12,0x29000000029029029)]),(0,[(11,0x29029029029)]),(41,[]),(41,[]),(41,[]),(41,[]),(41,[]),(41,[]),(0,[]),(41,[]),(0,[]),(0,[]),(41,[]),(41,[]),(0,[]),(41,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1160 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1160] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1160]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 1160]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 1160] tree1160 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N33.H3 := by
  intro m hm
  change m ∈ ([1288, 1184, 1160] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1288
  · exact verified1184
  · exact verified1160

end E19StarGroupb101603c49a3N36

namespace E19StarGroupb101603c49a3N37

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree584 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82069763669122,[(20,0xd006680231017840cc101e0232a0134809a2055082682134048940248086220d108888134212e0a150140)]),(32026131301763,[(16,0xe0006200302094402a082d0116601328099020c80a220550a038421c140a084500c6)]),(100421329257989,[(18,0x340059001c4016020aa0114806a2045082a8211402890204442e20430c068441c1412048100c3)]),(4179726240650,[(19,0x7001740078106c0415400a900b4088a0215008a600928029015c440a210910228500c210204950142)]),(18176944576780,[(15,0x6801b1009820cc0825401a900b410a90244808e2405110b8844c211608470247)]),(901309155597,[(14,0x380178801c201e0222840d4086a0234c00a5005120989044281e085100c8)]),(107559865854478,[(9,0x1900cc041d010a24190a0a84214141208570142)]),(10860867932946,[(13,0x1840ac082d081a808b40299403c8122405110838603c2212084b0241)]),(53041663447829,[(5,0x14080a0104481a0a19014c)]),(66373983163286,[(8,0xc105e081a8101402690234482611110142)]),(99162477388314,[(6,0x3201344089800c809e240b0884)]),(59692798415263,[(5,0x1c00bc8064a01e24170c03)]),(36551434508577,[(2,0x3800b088a)]),(76562256168099,[(5,0x19001a044cc00618170148)]),(106220197904549,[(2,0x304050c0a)]),(101018380012326,[(2,0x3040300c9)]),(19999970460586,[(2,0x3040d3007)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified584 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 584] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 584]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 584]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 584] tree584 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree704 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(30242479056129,[(16,0xc8026080e90194406a0215009a4103204c890244092140b084582854122a0485014b)]),(82101573014658,[(22,0x34019a008c405e10330407808ca804d102a84134109a044d0122600920449010c441a204d0a0b8425c1422028100c7)]),(6206585024649,[(19,0x7001f400f9000c083e021e90054402a0445010a408b2024890044082111105018240c092a029900c8)]),(56939121281930,[(18,0x3800ba003c0835400a900b4405a082d010a600520839020480ae220d10848500c21020911024a)]),(18177213047052,[(7,0x620130409410a89014420a0a0d0489)]),(71281862292493,[(6,0x308074806a1034482221090484)]),(27089362525582,[(8,0xc402e101f0407300090434441e110b024a)]),(100213301305617,[(16,0xd0056403320178209a104d042e8087300c9042c810e220508858421c109a049300c3)]),(59563447223187,[(9,0x18804c082d081e811912048845c281208470142)]),(88208855667477,[(9,0x1c004d0026100b01074807a0104442e21070422)]),(68570699019158,[(4,0xc405e0412804d0888)]),(72774198153754,[(4,0xa802d009e60030884)]),(92230933844383,[(2,0x2a00b0428)]),(20135612750116,[(2,0x2804b00c9)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified704 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 704] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 704]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 704]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 704] tree704 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64513640289666,[(20,0xe004e80334011840cc101e023288154089a024d012260092804902248092204d0c088505c1422028100c7)]),(21771912285066,[(18,0x3800ba003c0836020a900b4405a04450116600928029041c8102405710848812428061081024a)]),(53361585135884,[(14,0x3400d8804c10252016480120489011c480a210510238502c211609130147)]),(97381038529549,[(18,0x340058801c201d1022840d4086a0234c0265011120788424300e140f08458284412120847014a)]),(63441953401358,[(15,0x64033100b8403c041d102e808528079023c482a141508428285c10ae04950142)]),(73812137593105,[(21,0x1a00ac8066402f04134407a104d022e8087402b980649022410b20489014442321803088582134090e029700c3)]),(63643061050130,[(17,0x18807c0856041701094809a103500a6500b24089042c4816140b08858423c1212084b0141)]),(68359557317523,[(10,0x38009880ac082d202a840940248905c408e0a0500c8)]),(4665174800532,[(12,0xe0066403308014801a013c8206241312018814422120a0b0501)]),(46340575040277,[(3,0x7001248050422)]),(50463254262678,[(2,0x302090c06)]),(39239093651994,[(2,0x320130484)]),(72164318398877,[(3,0x7000a09190246)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 560, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 560, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 560, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N33.H4 := by
  intro m hm
  change m ∈ ([584, 704, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified584
  · exact verified704
  · exact verified1296

end E19StarGroupb101603c49a3N37

private theorem E19StarGroupb101603c49a3N33.checked : E19StarGroupb101603c49a3N32.H1 := E19StarGroupb101603c49a3N33.main E19StarGroupb101603c49a3N34.checked E19StarGroupb101603c49a3N35.checked E19StarGroupb101603c49a3N36.checked E19StarGroupb101603c49a3N37.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupb101603c49a3N38

private def H1 : Prop := ∀ m ∈ [1184, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 324, 584] ++ [m])

private def H2 : Prop := ∀ m ∈ [1312, 784, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 324, 584] ++ [m])

private def H3 : Prop := ∀ m ∈ [672, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 324, 584] ++ [m])

private def H4 : Prop := ∀ m ∈ [800, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 324, 584] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 784, 800, 1104, 1184, 1216, 1288, 1296, 1312] : List Nat).all (fun m => (([1184, 1288] : List Nat).contains m || (([1312, 784, 1296] : List Nat).contains m || (([672, 1104] : List Nat).contains m || ([800, 1216] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupb101603c49a3N32.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([584] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 324, 584] [672, 784, 800, 1104, 1184, 1216, 1288, 1296, 1312] [33, 0, 33, 0, 0, 8, 8, 8, 8, 8, 0, 41, 41, 0, 0, 41, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 449, 496, 545, 1862, 408, 457, 504, 1838, 553, 1870] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupb101603c49a3N38

namespace E19StarGroupb101603c49a3N39

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4130218349444,[(20,0xd0036100f040d8109a803d400e8059300b9405c880e408b12078883c300a10850420818440526018b00c3)]),(94369720346117,[(14,0x340059001c4016020aa01144049106481022217102186024220e061700c0)]),(80703298442,[(21,0x1c005d001e1027020d8082a0835040a810b4045a0114c00e500728029101c841a220d10848812422060605024a)]),(80302438553868,[(17,0x18804c10660212a00d410aa011c84224091202389014442e2113102386004211608410247)]),(349464239117,[(9,0x18801a042501166005204289044300e108b0423)]),(112267287894542,[(16,0xc8066200e82034042980048802420910878813c2216108505048215c092a028500c6)]),(35977893689876,[(14,0x380198400c100d1002808530089405480ae2413108486054108e06130241)]),(73908092062485,[(9,0x1c004c041d40028101202589034221e0a19014c)]),(83399099306902,[(8,0xd0056081b020940809405480aa11110506)]),(67826392850970,[(9,0x19009a204500a240832029842541426029500ca)]),(30040344275359,[(7,0x7002f2019820c9010c210a0a1700c2)]),(48810593828256,[(2,0x380152042)]),(74907753940131,[(3,0x6400681132805)]),(103082714218925,[(2,0x302094403)]),(22072822619316,[(2,0x2880d2107)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 584, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 584, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29419234739076,[(20,0xc8036201b08078208c084d10028411402c9803c88224407110786004282211050842821040c26048b0149)]),(45117395409164,[(19,0x6801b1009820cc0425100282154106908448122404712028885c441a20470c008502c21160a0d0420)]),(17943764021517,[(18,0x38017a00bc400e100f01114806a10350422808d300994014880a420512078814c281e085100c5)]),(6714564319758,[(18,0x32019840ba080d010a804f220090824811e404f120a8882440b2110b05048183c092a028500c6)]),(29223815316371,[(13,0x1c004c802e021288094207a0124a02a40430c0a8183c051a028900c8)]),(10689184840212,[(11,0x700334003808ca013cc0224083110884424141606130249)]),(65307150568213,[(4,0xe00250102180f0847)]),(92210140814230,[(11,0x6802b040d8104a403d081e408d12098812c141a04830142)]),(101038672642201,[(6,0x3020f40459400c8082220900c3)]),(67826394424730,[(4,0xc8005202240531102)]),(109102102260127,[(3,0x60832809500c2)]),(57322010346659,[(2,0x290150303)]),(50694864371877,[(4,0xc1014a0020a0b0242)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 584, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 584, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N38.H1 := by
  intro m hm
  change m ∈ ([1184, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1184
  · exact verified1288

end E19StarGroupb101603c49a3N39

namespace E19StarGroupb101603c49a3N40

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(39325059423108,[(20,0xd0036100f040d8109a401d10028087402ca011cc02e440720458883c408e18010842821040c26029300c5)]),(27525209364748,[(20,0xd0036201304198084a402d101a82154106980448822421120489011c441a21130c008502c21160a0d0420)]),(36871230339604,[(19,0x7003310158400c100e020688014042a013cc0225015220b9015c442220470c0a84424141606130242)]),(47544380261141,[(16,0xe0026100b01074800a08350102804121099012c420e140d088784244108a0491014c)]),(21842690585494,[(20,0xd0056100f040d8104a403d0202440321049023480aa22091025860342806111108488281c108e04830142)]),(4273862640025,[(6,0x3800b81079400c81062107014a)]),(67826396520986,[(20,0xc804e202e90174408a08450212809140289800ca026408320298812c282e141308848425c1426029500ca)]),(82816902474143,[(9,0x1c00bc80648806421320218601c1426085100c2)]),(697161744547,[(6,0x3200f408994054a016084b0303)]),(6790900187301,[(2,0x221070302)]),(27119139689906,[(2,0x320090249)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 584, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 584, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(39118897847172,[(19,0x6801b200d8806c201e081b02135007a801d1002805928029101c811624110500821040c26049100c5)]),(24005271135749,[(19,0x6801720038802c04154022900d4408a105504228051220c9020480a620430c0685034220e061700c0)]),(74290540589193,[(17,0x1c007c8006081f020f8088a1015020a441320459012c4082181508888280c1092049500c8)]),(70700180773770,[(11,0x7001740078089a081502228085220388424141e060d024a)]),(89095709890828,[(5,0x148058844c28160a0d0423)]),(96830475842573,[(8,0xe005e100e840d4108a0234880a140f042c)]),(80958963179793,[(5,0x18209a021c80a218030243)]),(21051807550229,[(4,0xc2014809624030c07)]),(101040585491350,[(2,0x2900f0241)]),(88035659654295,[(2,0x2810f0a0a)]),(31139319032223,[(2,0x3100f408a)]),(92506382435491,[(2,0x3080f4089)])] [(0,[(23,0x0)]),(33,[]),(0,[(21,0x0)]),(0,[(21,0x21000)]),(0,[(21,0x21021)]),(0,[(22,0x21000021021)]),(33,[]),(33,[]),(0,[(16,0x21000021000021000021000000000000000021021)]),(0,[(18,0x21021)]),(33,[]),(33,[]),(33,[]),(0,[(14,0x21021000000021000021021000000021000000)]),(0,[(14,0x21021000000021000021021000000021000000)]),(0,[(13,0x0)]),(33,[]),(0,[(7,0x21021000000021000)]),(0,[(7,0x21021000000021000)]),(0,[(6,0x0)]),(33,[]),(0,[(6,0x0)]),(0,[(6,0x0)]),(33,[]),(33,[]),(0,[]),(33,[]),(0,[]),(0,[]),(33,[]),(33,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 584, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 584, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4140687334276,[(15,0x6801b08078206c084d200e808740239805c880e408b1023860041082061300c5)]),(111966199784965,[(16,0xd0016400702058082a40351022841530059402c883240810c0685034220e061700c0)]),(17923621604234,[(16,0xe002e800f020d8082a402d10168111300494014880e42071084881242206060d024a)]),(53913488431372,[(12,0xc4026083301094805908448122404712028844c3002140b0420)]),(97108601749773,[(10,0x310038403a103502126005280291014840a140f0428)]),(72162870151441,[(19,0x6802b20178209a203d082681174043a015ca02e4205204890144423218030506821340c0a048700c5)]),(106352979366674,[(12,0xc403e102b020b8084a404cc016440b20288901c28160a170300)]),(9613245560980,[(10,0x38019880ac2004808e24130c0a8282c108e049300c4)]),(75198879710624,[(2,0x380152042)])] [(0,[(23,0x0)]),(41,[]),(0,[(21,0x0)]),(0,[(21,0x29000)]),(0,[(21,0x29029)]),(0,[(22,0x29000029029)]),(41,[]),(41,[]),(0,[(16,0x29000029000029000029029029029000000000000029029)]),(0,[(18,0x29029)]),(41,[]),(41,[]),(41,[]),(0,[(12,0x0)]),(0,[(12,0x29)]),(0,[(12,0x29029)]),(0,[(11,0x29029029)]),(0,[(11,0x29029029)]),(0,[(12,0x29000029029029029)]),(41,[]),(41,[]),(41,[]),(41,[]),(41,[]),(41,[]),(0,[]),(41,[]),(0,[]),(0,[]),(41,[]),(41,[]),(0,[]),(41,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 584, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 584, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N38.H2 := by
  intro m hm
  change m ∈ ([1312, 784, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1312
  · exact verified784
  · exact verified1296

end E19StarGroupb101603c49a3N40

namespace E19StarGroupb101603c49a3N41

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(30528966400900,[(19,0x6801b08078206c084d401ea0074400a0164c02e408b12078883c300211150842821040c26029300c5)]),(15204883310085,[(14,0x340059001c4016020aa0114806a204508224081110b8810c220e061700c0)]),(97078257818506,[(28,0xe002e800f10138106c0415100a84054102a042d0116808540229801c840a408520228883442122049088184204140a0845030681814092a04850142)]),(97893953542412,[(15,0x6201304198084a80352016821521089023c808e240510898811c30020a0d0420)]),(4747510750221,[(11,0x6100e840d4106a0425011a421512088842440a618070423)]),(33102450694670,[(12,0xc8066101e8203404290824302e108505048215c092a028500c6)]),(44960758649618,[(5,0x1840ac082e021290134029)]),(10701751107732,[(11,0x700330801820ca800d1002810f202b89044302a049300c4)]),(91500278074133,[(7,0x6020ea0014807a100480960a19014c)]),(68555692331926,[(5,0x14808a203d009a42090241)]),(41438113784346,[(3,0x64026804f0509)]),(40888953736219,[(3,0x6402681112022)]),(5816267286943,[(2,0x30419404a)]),(40566648461350,[(2,0x290013007)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 584, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 584, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64613826993028,[(17,0x1a006c2036100f040d8106a801d0116805930079101c4426210f0c00842141082048b0145)]),(50393541813765,[(19,0x6801720038802c2016020aa0114806a1055020e8051220c90204442e20430c0685034220e061700c0)]),(45117395409164,[(18,0x38009a006c4026101304198084a801484224091202389014440a21131023860042816108b0420)]),(9152000039181,[(20,0xe0046200708078108c0445081a81094046a0144c00a50052202908144822210910298503c108e029100c8)]),(67809835058067,[(9,0x1c004c04250832810940249010c481e028500c8)]),(59637793737493,[(12,0xe0025201e808128069012c482e240d110c8841c221a08450148)]),(101021294015382,[(14,0x3040d8104a403d081e8101280a90854811a405512098812c222210910241)]),(39156683280537,[(9,0x1c002c80154016808b280188454212e060d014a)]),(47632530325919,[(7,0x64033041981099080c8086085100c2)]),(92791025384864,[(6,0x3100580859805c808606050240)]),(66118103368867,[(4,0xa4054c006084b0303)]),(98489279386148,[(2,0x380050248)]),(22351841483687,[(4,0xc8034c01a110b024b)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 584, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 584, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N38.H3 := by
  intro m hm
  change m ∈ ([672, 1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified672
  · exact verified1104

end E19StarGroupb101603c49a3N41

namespace E19StarGroupb101603c49a3N42

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(109487779386244,[(22,0x3400d8403c10360426a00f5003a200500b2500521039022c810e220f0c0085014210e08410309812440526028700c5)]),(85577922291205,[(19,0x6800b20038802c04154022900d4408a10550422805120408885c420e20430c0685034220e061700c0)]),(53108011506570,[(22,0x3800ba003c0836022701055002a202d041682054045a0214a00e5005202b888144212204910228440c210204950142)]),(10001739651340,[(16,0xd0026201704198084a805520168215210890244808e21130c008502c21160a0d0420)]),(9147704959245,[(14,0x320118801c201d081a820d4084a0234a00a4205108488144281e108b042c)]),(59637793704725,[(9,0x1c004c2015201e8081202586034221a0845014c)]),(48230875583382,[(15,0x7002f040d8104a403d081e804d280a90824811a40550a0184444140e04830142)]),(83569875215512,[(9,0x19008c400e082e404110288284c0c2a0499014a)]),(94214674993690,[(3,0x501220a13030c)]),(83915877099935,[(11,0x7002f04198109a0454808622170c038284c0c2e029300c2)]),(110314533895584,[(4,0xe0056082a80870302)]),(94704063530147,[(2,0x281132048)]),(66160512078759,[(2,0x28109024a)]),(82614451190204,[(2,0x340194080)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 584, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 584, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(17957957182981,[(18,0x340059001c0415402284154108a01448832421720458885c4086140d088384204142e061700c3)]),(35515825986442,[(27,0x7001740078106c044e020aa005420aa082d040a808b4042a0114c00e500728029101c841a2205108488124408a11030840828340c1a04950142)]),(36321301862668,[(17,0x1a006c402e083301095006a08550226421120489011c480a221710238502c21160a0d0420)]),(105902580505613,[(17,0x18801c201d081a820d4084a0234c00a5011220790854810a241110848814c281e108b0423)]),(53570079963668,[(18,0x38019880ac20060806a0034084a013cc0225015202b8904c442221090a0984424108e06130241)]),(83414072439702,[(12,0xe005e202f08078206c08250202804d20468904c280608470142)]),(85887730909337,[(7,0x6400b020f4205a041d011650032020)]),(50235149210138,[(2,0x32013024a)]),(21244251253151,[(12,0xe005e4033100f840cc10660426a00b20218905c10a2029300c2)]),(4812957236640,[(2,0x304154043)]),(19803209326881,[(2,0x2600500c7)]),(13340337341603,[(2,0x2500b00c2)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 324, 584, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 324, 584, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 324, 584, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N38.H4 := by
  intro m hm
  change m ∈ ([800, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified800
  · exact verified1216

end E19StarGroupb101603c49a3N42

private theorem E19StarGroupb101603c49a3N38.checked : E19StarGroupb101603c49a3N32.H2 := E19StarGroupb101603c49a3N38.main E19StarGroupb101603c49a3N39.checked E19StarGroupb101603c49a3N40.checked E19StarGroupb101603c49a3N41.checked E19StarGroupb101603c49a3N42.checked

namespace E19StarGroupb101603c49a3N43

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree592 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 32,
skip 32,
finish [(65980899314945,[(17,0x19004c101e041e90194406a0215009a4103204c89024421220530c0a8422c122a0853014b)]),(88618614687107,[(20,0xe0006200302095005a402d102a82094045a012cc026410d202889064441220550883824140c2e028900c6)]),(64064205263748,[(19,0x6801b080d8403c1035401ea0074400a0164c02e411520438883c30021115084282454108206130143)]),(12838357902853,[(16,0xd0016400710058082a4035102284114108a01448102221710218441c122a061700c0)]),(3996824285321,[(17,0x1c007c8006081f010f4802a2015022280852045901244082180308888240c092a029900c8)]),(27055137102350,[(17,0x18805c205e101e8403404298004821a220910878813c302e1085042b81854092a028500c6)]),(57321742055572,[(8,0xc20060212a0034807a013c808e24130249)]),(90954547743509,[(11,0x7001340098402c041d04028081202989034420e180d0848)]),(62542715564950,[(7,0x6802b08078104a0404482610910241)]),(63978102110746,[(2,0x28211024a)]),(33132730913181,[(9,0x1c002c0465041e811930098881c10ae08450305)]),(91578098768287,[(4,0xc403e08328213408a)]),(31594672036129,[(2,0x302174205)]),(44676418962595,[(2,0x284132020)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 32,
finish [(92369178381569,[(16,0xc8026080f020f5006a4065101a808540269400c880e408512048814c302a085300c2)]),(80455527087490,[(20,0xe004e802308198203c0465102a80934048940248112404311008813430221417088882454122208510303)]),(36503263288196,[(16,0xd0036100f02135003a200500b2440712088883c30021411048a821040c22049100c5)]),(82726064006661,[(14,0x340059001c4016020a900d4408a105504228051220c90204122a061700c0)]),(28936766565389,[(12,0xd0016200708074206a08350212440f20428601c281e09110423)]),(44647725799950,[(5,0x1900cc401c409e110f024a)]),(20605131146005,[(2,0x380092201)]),(32851606647702,[(9,0x1c00bc10360412900f4207a0404a02a40550241)]),(90784438723735,[(5,0x18082a083d021e0607024a)]),(73917193304479,[(5,0x1c00bc8065022a404300c2)])] [(0,[(23,0x0)]),(33,[]),(0,[(21,0x0)]),(0,[(21,0x21000000)]),(0,[(21,0x21021)]),(0,[(21,0x21000021)]),(33,[]),(33,[]),(0,[(16,0x21000021000021000021000000000000000021021)]),(0,[(18,0x21021)]),(33,[]),(33,[]),(33,[]),(0,[(14,0x21021000000021000021021000000021000000)]),(0,[(14,0x21021000000021000021021000000021000000)]),(0,[(13,0x0)]),(33,[]),(0,[(7,0x21021000000021000)]),(0,[(7,0x21021000000021000)]),(0,[(6,0x0)]),(33,[]),(0,[(6,0x0)]),(0,[(6,0x0)]),(33,[]),(33,[]),(0,[]),(33,[]),(0,[]),(0,[]),(33,[]),(33,[]),(0,[]),(0,[])],
finish [(76976015592705,[(18,0x320098203c083d401a90194406a0215009a500320818842440a618150a058422c122a0853014b)]),(107838511944580,[(21,0x1a006c2036100f040d8106a803d400e8801402c94014822e4087110786004280a1087048a821040c2604910143)]),(83207124461061,[(20,0xd0016400710058082a8045102284154108a041d00a2500b208390204442e20430c0685034122a061700c0)]),(55856790576010,[(21,0x1c005d001e041b01055002a08150116808540229401481024057110288424408a110308408244410ae04950142)]),(32032706279572,[(16,0xe0066202b0801820cc04251002808f20819015c422220510c018500c0c0604930142)]),(2990536790805,[(11,0x6801308058083a403d041a8101110b8443c212208450148)]),(50443792692118,[(16,0xc201e081b02094807a203d081e81012046901544202111108488211c0c1204830142)]),(90366384296474,[(5,0x19009c405c809e11090429)]),(109170284812703,[(5,0x1c00bc084c8086085100c2)]),(107565754826144,[(2,0x304154106)]),(93167695436065,[(4,0xc805d081609190240)]),(28670291022372,[(2,0x3080700c9)]),(3024741931305,[(3,0x6080e900d00c5)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 40,
skip 40,
finish [(92385284508929,[(19,0x6401304078107a20350232808540269400c880e4103204c8882440a6108b048a8214c0932029700cc)]),(2480950907780,[(21,0x1a006c2036100f040d8106a803d400e805930079405c880e411712078883c300a1085048a821040c22029300c3)]),(74365568299145,[(15,0x7001f20018087a200d010a600122059022c40821815084b8240c092a029900c8)]),(108977316208014,[(22,0x320198803c203e041282034087a0215009e600122009043c811e404f120a8882440b2110b084281824092a028500c6)]),(110201370982548,[(18,0x310158400c0425400688014084a0215009e5015220b9021480ae241310848600c0c0604850142)]),(73381958746901,[(10,0x380098083a8005041a410d202989034443221070887)]),(80134901609366,[(11,0x7002f40158206a203d02028085280a90154409611110241)]),(11618442394775,[(4,0xc1016020a21170428)]),(88184596517402,[(4,0xe000620020909030c)]),(90963138271516,[(6,0x38001810a88414220a10890421)]),(14946920506782,[(4,0xc401c80a6090f0425)]),(57991952898337,[(4,0xa082c302a09190423)]),(71064698029219,[(2,0x282132805)]),(22899324551470,[(4,0xd00560812820d1087)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(39608726375681,[(20,0xc8026080f020f420ca0465010a804d28019101c8206409911048814c280e108b048a8214c0932029700cc)]),(72787143859204,[(19,0x6801b200f8403c10360426a0074109a016488224407208b89044441e204f084282454108206110149)]),(23247487361297,[(20,0xe0056402f10158209a104d042e8087300c9405c8216408720288881422161087048b821340c0a049300c3)]),(57424812849300,[(20,0xe0066202b0801820cc042540068109402794054882e4085202b8904c421214130a018180c0926028500c4)]),(85628161635222,[(15,0x6802b08078104a103d0412810140269405488064055120985044222204830142)]),(64444106420377,[(13,0x18402c083e020ea0094205a022c481a2209108a84464212e1095042a)]),(48584942473754,[(8,0xd000e202f08014048a013cc006204b0884)]),(21243714394527,[(8,0xe005e803301014109884044096085100c2)]),(19852683283628,[(4,0xc0836020a600b0142)]),(109679784118701,[(2,0x260150a08)]),(82575041909055,[(2,0x281173004)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 40,
finish [(65980899314945,[(17,0x19004c101e041e90194406a085d010a804d28019101c8206409912048885c302a09150429)]),(72791961967492,[(20,0xc4036100f04118106a401d1002808740239803c88224407208b8883c408e1801088282454108206130245)]),(47530420381189,[(18,0x340059001c4016020a900d4408a1065082a821140289106481022419110b85034122a061700c0)]),(20139566246925,[(10,0x38017a002c201d081a6013280890214300e140f0488)]),(3424627235342,[(6,0x320198407a080c409e049500c6)]),(32625428366227,[(13,0x1c004c8026201290094207a0864a02a40430c0a850541212060f00c8)]),(101889879441561,[(9,0x1c005c2016041f01072801910548082181500c3)]),(66177126946202,[(9,0x1a001c0405100e809130019405c809e049500c4)]),(109101565393311,[(8,0xe005e803304198080a10248086085100c2)]),(31603497740577,[(4,0xe002d081641090240)]),(52901120912166,[(2,0x214090428)]),(18733065275709,[(2,0x2410b0a02)])] [(0,[(23,0x0)]),(41,[]),(0,[(21,0x0)]),(0,[(21,0x29000000)]),(0,[(21,0x29029)]),(0,[(21,0x29000029)]),(41,[]),(41,[]),(0,[(16,0x29000029000029000029029029029000000000000029029)]),(0,[(18,0x29029)]),(41,[]),(41,[]),(41,[]),(0,[(12,0x0)]),(0,[(12,0x29)]),(0,[(12,0x29029)]),(0,[(11,0x29029029)]),(0,[(11,0x29029029)]),(0,[(12,0x29000029029029029)]),(41,[]),(41,[]),(41,[]),(41,[]),(41,[]),(41,[]),(0,[]),(41,[]),(0,[]),(0,[]),(41,[]),(41,[]),(0,[]),(41,[])],
skip 40,
finish [(74776992337153,[(20,0xc8026080f020f480ca2035042e808540269400c880e4103204c8885c421220530c0a8422c122a0853014b)]),(37675791981444,[(20,0xd0036101b08078206c0835200e88014043a011cc01e4407208b8883c408e1801084282454108206130149)]),(94751996552709,[(18,0x340059001c4016020a88114108a041d00a2500b208390204442e20430c0685034122a061700c0)]),(14441325541524,[(19,0x7003310158400c042510028085402798044882e410320429011c4422211110238600c0c2604850142)]),(46993410102037,[(15,0x7001308058083a403d0402808122099014c443221070a068443c212208450148)]),(24055513101206,[(21,0x1a00ac805e202f08078206c0825201e880f4080a01348806408d202a8812c2822111108488211c0c1204830142)]),(46803889726615,[(5,0x14107a043cc0021415024a)]),(5132856197273,[(7,0x70017080581079400c8806404100c3)]),(66177129036314,[(10,0x34003480b9800ca02e404f1084844241212049500ca)]),(108349170604316,[(2,0x2085700c3)]),(82809924409759,[(2,0x3041900c2)]),(31603631888673,[(2,0x3800b048c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 399,
skip 495,
skip 544,
skip 1861,
skip 407,
skip 456,
skip 503,
skip 1837,
skip 552,
skip 1869]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified592 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 324, 592] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 324, 592]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 324, 592]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 324, 592] tree592 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N32.H3 := by
  intro m hm
  change m ∈ ([592] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified592

end E19StarGroupb101603c49a3N43

namespace E19StarGroupb101603c49a3N44

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree704 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 32,
skip 32,
skip 32,
finish [(8984184378754,[(22,0x38013a00cd0046080f01195009a404d1026809340489041481124049110688414409a141708888244410a2060100c7)]),(111137046827908,[(16,0xd0036100f040d8109a801d20328801402c9081c822e4087110785014108206130248)]),(75475818918025,[(19,0x7001f20018407c103e021e90054402a0445010a420b2045901244082111105018240c0c32049500c8)]),(5762941879061,[(8,0xc041d041a810740209041c281a09050422)]),(4249294254998,[(15,0x6802b10178403c0825081e810140269023480961403050382404108e06090241)]),(90366384296474,[(5,0x19009c405d401641030509)]),(66178333674523,[(9,0x19009c4066020e88074208a084442260a150240)]),(85084108216735,[(6,0x3100f8109a10550426805500c2)]),(93161250742561,[(4,0xc805d08164109042c)])] [(0,[(21,0x0)]),(33,[]),(0,[(23,0x0)]),(0,[(21,0x21000000)]),(0,[(21,0x21021)]),(0,[(19,0x21000021)]),(0,[(20,0x21000021021)]),(33,[]),(33,[]),(0,[(19,0x21000021000021000021000000000021000000000021021021)]),(33,[]),(33,[]),(33,[]),(0,[(14,0x21021000000021000021021000000021000000)]),(0,[(14,0x21021000000021000021021000000021000000)]),(0,[(13,0x0)]),(33,[]),(0,[(7,0x21021000000021000)]),(0,[(7,0x21021000000021000)]),(0,[(6,0x0)]),(33,[]),(0,[(6,0x0)]),(0,[(6,0x0)]),(33,[]),(33,[]),(0,[]),(33,[]),(0,[]),(0,[]),(33,[]),(33,[]),(0,[]),(0,[])],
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
skip 40,
skip 40,
skip 40,
finish [(40974326864772,[(16,0xd0036100f040d8109a4065200e88014043a011cc01e4407208b8883c408e08410309)]),(13903167762569,[(20,0xe003e4003080f8207c043d200a88054088a0214c002420b20459012c4082111105018240c0c32049500c8)]),(49726223647509,[(14,0x380098402c041d041a804121099043480962217108385034120a08450248)]),(21841480004502,[(14,0x34015880bc201e041281014026980548806408d0a018281c108e06090241)]),(5374314348697,[(15,0x7001720058802c083e020a804b22019041c80822209108a85064141e085500c3)]),(66177126983066,[(6,0x3400341089040c8106090900c4)]),(74320548406686,[(2,0x31007210b)]),(110721183525926,[(3,0x62006440b048a)]),(112151306115369,[(2,0x221090309)]),(72791559537578,[(2,0x3020d048c)])] [(0,[(21,0x0)]),(41,[]),(0,[(23,0x0)]),(0,[(21,0x29000000)]),(0,[(21,0x29029)]),(0,[(19,0x29000029)]),(0,[(20,0x29000029029)]),(41,[]),(41,[]),(0,[(19,0x29000029000029000029029029029029000000000000000029029029)]),(41,[]),(41,[]),(41,[]),(0,[(12,0x0)]),(0,[(12,0x29)]),(0,[(11,0x29029)]),(0,[(11,0x29029)]),(0,[(12,0x29029029029)]),(0,[(12,0x29000029029029029)]),(41,[]),(41,[]),(41,[]),(41,[]),(41,[]),(41,[]),(0,[]),(41,[]),(0,[]),(0,[]),(41,[]),(41,[]),(0,[]),(41,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 399,
skip 448,
skip 495,
skip 1861,
skip 407,
skip 456,
skip 503,
skip 1837,
skip 552,
skip 1869]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified704 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 324, 704] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 324, 704]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 324, 704]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 324, 704] tree704 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 32,
skip 32,
skip 32,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(39688201897347,[(23,0x7000340158800c0825082e82154045a012cc026420920869014c48322209102c88154220e0a050482821140c2e028900c6)]),(88109472198793,[(20,0xe003e4003080f8207c043d02228085240190854822a408b2024881042222109705018240c092a029900c8)]),(94322484648842,[(20,0xe002e800f10138209c0836020aa0054105a0445010a600730029083481022109088184204141a060d024a)]),(19358555347470,[(19,0x64033100b840bc203d4032820330009205c821a241911048843c211e090d04298183c092a028500c6)]),(55231963644052,[(6,0x301095001a042480ae24111084)]),(26652722889493,[(8,0xc2016081301074201a0104443221070848)]),(81215107904406,[(8,0xc1035081e8101402690234482608470241)]),(66636712378521,[(8,0xc083e020e840b402092054812a2209042a)]),(46386989589018,[(2,0x320134027)]),(23408377846175,[(2,0x281151105)]),(11691069899939,[(2,0x320034209)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 32,
skip 32,
skip 32,
skip 32,
skip 383,
skip 383,
skip 383,
skip 32,
skip 383,
skip 32,
skip 32,
skip 32,
skip 399,
skip 32,
skip 1829,
skip 32,
skip 407,
skip 32,
skip 503,
skip 1837,
skip 32,
skip 32]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 324, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 324, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 324, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 324, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N32.H4 := by
  intro m hm
  change m ∈ ([704, 672] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified704
  · exact verified672

end E19StarGroupb101603c49a3N44

private theorem E19StarGroupb101603c49a3N32.checked : E19StarGroupb101603c49a3N0.H2 := E19StarGroupb101603c49a3N32.main E19StarGroupb101603c49a3N33.checked E19StarGroupb101603c49a3N38.checked E19StarGroupb101603c49a3N43.checked E19StarGroupb101603c49a3N44.checked

namespace E19StarGroupb101603c49a3N45

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree322 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 15,
skip 32,
skip 99,
branch [skip 99,
finish [(108447040028034,[(17,0x1c009d0046403288154109a0244a012408920218901c441a21110a0b8445c22220a150140)]),(32026131301763,[(13,0x1c000c4006100302094402a082cc026501320288501c140a028900ca)]),(63377278800772,[(16,0xd0036081aa00f5003a200500b2601720459015c4822220f0c0085014220e108700c3)]),(100352609781253,[(9,0x19001a4035082a8211204086034220e0a0900c3)]),(44747219776902,[(9,0x14204a04250112804528089023c3022140d050b)]),(4168718814090,[(2,0x2810b202b)]),(61943514794379,[(10,0x320195003a4025080e820740839400c80862119084b)]),(97451903431693,[(6,0x380174806a103421160a15014a)]),(50732994462611,[(3,0x5023280590144)]),(67295964704921,[(3,0x540121815014b)])] [(0,[(21,0x0)]),(0,[(21,0x1e4180000000000000000000000000000000000000000000)]),(100,[]),(100,[]),(0,[(22,0x180180064180064180064000064000000000064000000000064064064000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000064)]),(0,[(18,0x180180180180180180000000000000000000000000000000000064)]),(0,[(19,0x180180180180180180000000000000000000000000000064000064064)]),(100,[]),(100,[]),(100,[]),(100,[]),(0,[(14,0x180064180064064180180064000064064000000000)]),(0,[(14,0x64180064064180180064000064064000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(100,[]),(0,[(7,0x180064180064064180180)]),(0,[(7,0x180064180064064180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(100,[]),(100,[]),(0,[(6,0x180180180180180180)]),(100,[]),(384,[]),(384,[]),(100,[]),(100,[]),(384,[]),(100,[]),(384,[]),(384,[])],
skip 32,
finish [(89144328692993,[(15,0x6801f20098203a4035101a810d4042a01349006240910808502c142a049900c2)]),(49619241895299,[(15,0x7000310018400c0825401688154205a08250116804b202886014140a090500ca)]),(21192875475589,[(11,0x5201a841541089800c810222170c0682824120e048100c3)]),(53543312805254,[(5,0x14204a0825008a480b2047)]),(41474683581449,[(6,0x3080340889022c80961815024a)]),(62988564401034,[(6,0x3800b44029020480ae1403024a)]),(26759142705547,[(14,0x34003900ca801d2012840741039800c80862419120288464300a08970245)]),(71063628525837,[(6,0x3801712088884c281e09070448)]),(26951923378702,[(6,0x3100b5001a010c902e0885024a)]),(35500258832930,[(2,0x281010446)])] [(0,[(21,0x0)]),(33,[]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(19,0x1a1180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000021000021)]),(0,[(20,0x180180180180180180000000000000000000000000000000000021000021)]),(33,[]),(0,[(19,0x180180021180021180021000021000000000021000000000021021021)]),(0,[(19,0x180180180180180180000000000000000000000000000000021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(14,0x180021021180180021180021021000000021000000)]),(0,[(14,0x21021180180021180021021000000021000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(33,[]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(33,[]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
finish [(33069235676417,[(15,0x6801f20098203a4065101a80854026890244202140b050a82454090a028500cc)]),(3168799047042,[(13,0x1c009a804d102a82134048902248086220d108884444142a09150140)]),(12940761834117,[(14,0x310054806a10550422600b208590204442e1107050b8241c0932028100c3)]),(97523777910150,[(8,0xc084d0812808940229042c8116211900c5)]),(70580425087880,[(4,0xe0035081e405700c3)]),(94251241714697,[(8,0xc200d0222805520459012422220495014c)]),(56938851273610,[(2,0x3800b024a)]),(26759142705547,[(5,0x18407a801c8222048b00c2)]),(26951923571214,[(4,0xa200d010a410d0885)]),(50669301023638,[(2,0x281010503)])] [(0,[(19,0x0)]),(0,[(21,0x267000000000180000000000000000000000000000000000000000000)]),(0,[(21,0x267267000180180000000000000000000000000000000000000000000)]),(231,[]),(0,[(20,0x1801801801801801800000000000000000000000000000000000e70000e7)]),(0,[(22,0x1801801801801801800000000000000000000000000000000e70000e70000000e7)]),(231,[]),(0,[(18,0x1801801801801801800000000000000000000000000000e70000e7)]),(231,[]),(231,[]),(0,[(14,0x1801800e70e71801800e70e7000000000000000000)]),(231,[]),(231,[]),(0,[(14,0x1800e70e70e71801801800e70e70e7000000000000)]),(0,[(14,0xe70e70e71801801800e70e70e7000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(231,[]),(0,[(7,0x1800e70e70e7180180180)]),(0,[(7,0x1800e70e70e7180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(231,[]),(231,[]),(231,[]),(384,[]),(384,[]),(384,[]),(231,[]),(231,[]),(231,[]),(384,[]),(384,[])],
skip 130,
finish [(45157421147393,[(18,0x320098203c083d401a90194406a0215009a480312048605428161085050a824540932029700c2)]),(76006596117891,[(15,0x7000310018400a20150416808b28039014c482e2083088382814120a028900ca)]),(65168237692421,[(15,0x6800b10054806a10550422408120298885c4102180d088382824120e048100c3)]),(71135498843526,[(8,0xa10250412808940229202c811e22170a06)]),(48149183925130,[(14,0x3800b4205a0445008a500728029201c81024057120a88834410a1403024a)]),(97104398789003,[(17,0x1a001c8066101ea0074804a201d080e8207408394024480a22190c0284444212e08970245)]),(97616928153868,[(8,0xa8035102a8055240090244808e110b0845)]),(694881726733,[(7,0x7002f40178801a1034281e0891014a)]),(44578469059086,[(2,0x240410442)]),(17651405798165,[(5,0x1c004a0404211e0a05014c)]),(101178158652310,[(3,0x5009a20850442)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 7,
skip 7,
skip 7,
skip 107,
finish [(21736991688197,[(15,0x6800b20038802a800d201a84154108940348216408120258885c220e0a0900c3)]),(79931591865734,[(13,0x18206c084d081282094044a011490162217108c86044281a0a1700c5)]),(9143065928075,[(15,0x6800720198407a801d2012840741039800c822224191202860142222109700c2)]),(36052866924812,[(12,0xa803520168055240090244808e22171082860042816108b0506)]),(18183986983949,[(15,0x7002f40058801c201d2006840d300994044810a4045120888424281e108b014a)]),(2006749587982,[(9,0x1900ca800d010a8043208690104301614150142)]),(72364531176210,[(5,0x14045a014c9016110900c1)]),(33140808254355,[(2,0x211090146)]),(88226310492949,[(2,0x24805014c)]),(102480336760985,[(2,0x3800b00c3)]),(18976538278172,[(2,0x2600b050a)])] [(0,[(21,0x0)]),(0,[(21,0x1ec180000000000000000000000000000000000000000000)]),(108,[]),(108,[]),(0,[(22,0x6c18006c18006c18006c06c06c06c06c00000000000000006c06c06c000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(18,0x18018018018018018000000000000000000000000000000000006c)]),(0,[(18,0x18018018018018018000000000000000000000000000000000006c)]),(0,[(19,0x18018018018018018000000000000000000000000000006c00006c06c)]),(108,[]),(108,[]),(108,[]),(108,[]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x18018018018018018000000000000006c)]),(0,[(12,0x18018018018018018000000000000006c06c)]),(0,[(12,0x18018018018018018000000006c00006c06c)]),(0,[(11,0x18018018018018018000006c06c06c06c)]),(0,[(11,0x18018018018018018000006c06c06c06c)]),(108,[]),(108,[]),(108,[]),(108,[]),(108,[]),(108,[]),(384,[]),(384,[]),(108,[]),(108,[]),(384,[]),(108,[]),(384,[]),(108,[])],
finish [(73194967551233,[(16,0xc8026101f04078107a80252016808540269200c42021815084282454090a028500cc)]),(49050147896706,[(18,0x38013a008c8065401a90134089a024500a640892024888344222208d0c0b8501c120a088f0140)]),(47575372178949,[(15,0x6801710054806a105500a6410720409012c442e20810c068441c120e028100c3)]),(27155033732486,[(11,0x7002684094044a0114a022480b110b88464281a091500c5)]),(92129649036170,[(14,0x3800ba003a102d0216804530039401ca00a4807202b88834410a1403024a)]),(9158498343307,[(15,0x68006a0074804a101d020e809728049040c80862405110c8425c122208970245)]),(44840370020620,[(6,0x38009402a92004812224050845)]),(75465160176653,[(6,0x31003280189044300e088b014a)]),(18190189992462,[(9,0x18803a402cc00224190c058442c210a0897024a)]),(68359540278163,[(5,0x1300b890241212028900c8)]),(101227460834198,[(2,0x248070888)]),(11065181921434,[(4,0xa802d012260030884)]),(32626989284768,[(2,0x2410b0a00)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
finish [(29258628218242,[(15,0x700274011900ca8035102a82134048902248086220d10888505c142a09150447)]),(5647383498115,[(13,0x18803c20060402a00b4402a102ca00e410d20288505c140a090500ca)]),(39333475320453,[(16,0xd001640071005820ca800d082a821130059402c82164081110b82824120e048100c3)]),(18358940710278,[(10,0x284094104a02250092480b0c0885034142e091500c5)]),(4112785607689,[(12,0xe003e1006600124059022c809224130c0a8504c12220497024a)]),(39353090902922,[(2,0x28045024a)]),(88331525425547,[(13,0x15003a201d080e600328019044448322405108c86014112e048b00c2)]),(9707268538636,[(2,0x2a00d2400)]),(18287070392589,[(5,0x1c00ba0164900a089100c8)]),(101246886220694,[(2,0x224130503)])] [(0,[(21,0x0)]),(41,[]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(19,0x1a9180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000029000029)]),(0,[(20,0x180180180180180180000000000000000000000000000000000029000029)]),(41,[]),(0,[(19,0x29180029180029180029029029029029000000000000000029029029)]),(0,[(19,0x180180180180180180000000000000000000000000000000029029029)]),(41,[]),(41,[]),(41,[]),(41,[]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000029)]),(0,[(12,0x180180180180180180000000000000029029)]),(0,[(11,0x180180180180180180000000029029029)]),(0,[(12,0x180180180180180180029000000029029029)]),(0,[(11,0x180180180180180180000029029029029)]),(41,[]),(41,[]),(41,[]),(41,[]),(41,[]),(41,[]),(384,[]),(41,[]),(384,[]),(384,[]),(41,[]),(41,[]),(384,[]),(41,[])],
finish [(23184368444673,[(17,0x19004c101e041e880d408ca0265009a500b240189024420218150845824540932028500cc)]),(55646907284866,[(18,0x38013a008c8066203308195009a20550426809120449010c441a2111104682854122a088f0140)]),(2351959151620,[(18,0x3400d8403a801d00b26017280b9401c902e411720439015c481e208b0843824541116048b0143)]),(47678461354629,[(17,0x1a002c4015402a88094108a025500a2600b208590204482a20810c048441c092a028100c3)]),(44755809709446,[(8,0xa0825008a501124058885c3022108f050b)]),(17816802155400,[(13,0x1c006c2045020e4817204a9015c481e220510498440421260a0b00c3)]),(74468513297417,[(7,0x7001e8105300090124302a0a03024a)]),(4168703609738,[(2,0x2220d024a)]),(80024666611980,[(2,0x2a00d0845)]),(70966748125710,[(4,0x904344412110b0442)]),(29404909160721,[(2,0x2810b044b)]),(36527381068308,[(2,0x241030500)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(29983183512197,[(17,0x1a00ac800e200b0805820ca10550422600b28059041c81022217050b824540932028100c3)]),(74445025184777,[(10,0x3800f404b980049016408b202484434122a0495014b)]),(92026553043850,[(11,0x5081682054085a0114c00e500524039020480ae2109024a)]),(9166956661131,[(11,0x5400e8407410390444808624190a0584414120a048b00c2)]),(36078636212492,[(7,0x5401a811320489011c420a140b0506)]),(18155830549006,[(6,0x2a0034021890644412110b0142)]),(21151055765777,[(3,0x50092481100c5)]),(24501406931730,[(4,0xc082d00b2090900c1)]),(57418102225428,[(8,0xa800d0212808f10848504c22120a010142)]),(85303492096918,[(2,0x2804d0503)]),(66748356341913,[(2,0x3800b00c3)])] [(0,[(19,0x0)]),(0,[(21,0x26f000000000180000000000000000000000000000000000000000000)]),(0,[(21,0x26f26f000180180000000000000000000000000000000000000000000)]),(239,[]),(0,[(20,0x1801801801801801800000000000000000000000000000000000ef0000ef)]),(0,[(22,0x1801801801801801800000000000000000000000000000000ef0000ef0000000ef)]),(239,[]),(0,[(18,0x1801801801801801800000000000000000000000000000ef0000ef)]),(239,[]),(239,[]),(0,[(14,0xef1800ef0ef1801800ef0ef0ef0ef000000000000)]),(239,[]),(239,[]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x1801801801801801800000000000000ef)]),(0,[(11,0x1801801801801801800000000000ef0ef)]),(0,[(12,0x1801801801801801800ef0000000000ef0ef)]),(0,[(12,0x1801801801801801800ef0ef0000000ef0ef)]),(0,[(11,0x1801801801801801800ef0ef0000ef0ef)]),(239,[]),(239,[]),(239,[]),(239,[]),(239,[]),(239,[]),(384,[]),(384,[]),(384,[]),(239,[]),(239,[]),(239,[]),(384,[]),(239,[])],
skip 138,
finish [(72172950948740,[(19,0x6401b100d8403c1036042688014043a0165008e600f240b9045c80ae220f104586004122a049100c3)]),(97523777910150,[(14,0x340014204a082501128045300094044901618110a0684444142e091500c5)]),(29516380822535,[(14,0x38009a00ba1045040680934029890444102180b0a02844241412090b0244)]),(84483483773323,[(20,0xd000e4033080f4804a201d080e82074022940248206408520218902c480a1111084b82804112e048b00c2)]),(9655897268492,[(13,0x14805a203508328055240890244808e240511068502c2216108b0480)]),(694881726733,[(17,0x1c00bc400e100e900d420698014a00a480520828903c442620930a078241c1122029500c5)]),(597991893518,[(5,0x1a003c8066080e40410142)]),(12380680742033,[(6,0x2804f300c90244300610870142)]),(33175167402899,[(2,0x288190144)]),(61941108413205,[(2,0x380090847)]),(74858472938390,[(3,0x7002e408d0241)]),(57815003436183,[(2,0x211130143)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(64443310689666,[(20,0xe004e80232019840cc101d202688154209a024500a64089202488444411a1407050a82454111e028100c7)]),(109148030149253,[(18,0x340059001c0815201a841540299802ca016410b204088204301a1107050b8241c0932028100c3)]),(88727684887942,[(11,0x508128089402298004a022480b108c8823c3022140d0147)]),(61784382624648,[(12,0xc404510066017208b9025480ae24050a07844041406090700c3)]),(63948796201993,[(7,0x61006810530009022c302a0495014b)]),(74537462991754,[(10,0x3800b4407a042ca00a4807202b88424410a1403024a)]),(5318665963915,[(21,0x1a001c803d201288074203a041d012e600328019200482224043120c890144232180508888425c112e029700c2)]),(53636463042828,[(5,0x18804a0154480a108b0147)]),(97451906019597,[(6,0x3801188018422c142209070448)]),(54448300272142,[(2,0x3100b024a)]),(46524325401365,[(2,0x281010506)])] [(0,[(19,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 205,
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
skip 383],
skip 99,
skip 99,
branch [skip 32,
skip 32,
finish [(66048142232833,[(17,0x19004c203e080f020f480ca2035010a804d208c9026480b22409108086054122a029700cc)]),(89649408411011,[(18,0x380018800a802d201688154104a022d0096601320869020c80a222150883824140c2e028300ca)]),(65026277938052,[(13,0x18403a801d10028059300b9045480ae220f0c0084454122a06130248)]),(65267021948421,[(8,0xd001508224081110a8441c120e029500c0)]),(13406843415942,[(5,0x14204a0824809621190306)]),(12422407259016,[(5,0x1c006d0045081e41170249)]),(3962464504841,[(6,0x2900540889022c80920495014c)]),(97981810645898,[(5,0x14105a04444212060d024a)])] [(0,[(19,0x0)]),(0,[(21,0x267000000000180000000000000000000000000000000000000000000)]),(0,[(21,0x267267000180180000000000000000000000000000000000000000000)]),(0,[(23,0x1801801801801801800000000000000000000000000000000000e70000000e70000e7)]),(231,[]),(0,[(19,0x1801801801801801800000000000000000000000000000000000e70e7)]),(231,[]),(0,[(18,0x1801801801801801800000000000000000000000000000e70000e7)]),(231,[]),(231,[]),(0,[(14,0x1801800e70e71801800e70e7000000000000000000)]),(231,[]),(231,[]),(0,[(14,0x1800e70e70e71801801800e70e70e7000000000000)]),(0,[(14,0xe70e70e71801801800e70e70e7000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(231,[]),(0,[(7,0x1800e70e70e7180180180)]),(0,[(7,0x1800e70e70e7180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(231,[]),(231,[]),(231,[]),(384,[]),(384,[]),(384,[]),(231,[]),(231,[]),(231,[]),(384,[]),(384,[])],
skip 32,
skip 99,
skip 99,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 40,
skip 40,
finish [(92436421135617,[(22,0x320098203c083d101a8219408ca0215009a50192203904648132405912048840430321119048a818640932029700cc)]),(2480950907780,[(14,0x3400d8406c201d401ea00730079405c822e40571107824540c22049100c3)]),(91655301015045,[(10,0x340058802a8044810222150c048441c0c2e029500c0)]),(66187696452998,[(6,0x2820940859042c8116061700c5)]),(82791151272840,[(9,0x1c006c2045020e5001204a9015c220e029300c3)]),(74331208551433,[(5,0x1c00798004221a0495014c)]),(106254308482446,[(3,0x5021e6001024a)]),(37646951368977,[(4,0xa085c80a218030249)]),(73381958746901,[(2,0x2820d0887)]),(11770627502233,[(2,0x2820f280c)])] [(0,[(19,0x0)]),(0,[(21,0x26f000000000180000000000000000000000000000000000000000000)]),(0,[(21,0x26f26f000180180000000000000000000000000000000000000000000)]),(0,[(23,0x1801801801801801800000000000000000000000000000000000ef0000000ef0000ef)]),(239,[]),(0,[(19,0x1801801801801801800000000000000000000000000000000000ef0ef)]),(239,[]),(0,[(18,0x1801801801801801800000000000000000000000000000ef0000ef)]),(239,[]),(239,[]),(0,[(14,0xef1800ef0ef1801800ef0ef0ef0ef000000000000)]),(239,[]),(239,[]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x1801801801801801800000000000000ef)]),(0,[(11,0x1801801801801801800000000000ef0ef)]),(0,[(12,0x1801801801801801800ef0000000000ef0ef)]),(0,[(12,0x1801801801801801800ef0ef0000000ef0ef)]),(0,[(11,0x1801801801801801800ef0ef0000ef0ef)]),(239,[]),(239,[]),(239,[]),(239,[]),(239,[]),(239,[]),(384,[]),(384,[]),(384,[]),(239,[]),(239,[]),(239,[]),(384,[]),(239,[])],
skip 205,
skip 40,
skip 99,
skip 40,
skip 99,
skip 383,
skip 99,
skip 383,
skip 383,
skip 383,
skip 99,
skip 99,
skip 99,
skip 383,
skip 99,
skip 383,
skip 99,
skip 383,
skip 383,
skip 99,
skip 99,
skip 383,
skip 99],
skip 32,
skip 32,
skip 197,
skip 130,
skip 32,
skip 32,
skip 32,
skip 32,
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
skip 7,
skip 7,
skip 7,
skip 383,
skip 99,
skip 383,
skip 32,
skip 197,
skip 130,
skip 32,
skip 32,
skip 32,
skip 383,
skip 32,
skip 99,
skip 99,
skip 32,
skip 32,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified322 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 146, 322] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 146, 322]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 2 0 [42, 146, 322]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 2 0 [42, 146, 322] tree322 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N0.H3 := by
  intro m hm
  change m ∈ ([322] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified322

end E19StarGroupb101603c49a3N45

namespace E19StarGroupb101603c49a3N46

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 32,
skip 32,
skip 32,
skip 32,
branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(36011709662595,[(27,0x7000340158800c2056082b0209420ba1055042a808b402590824821a4053120b8882441322059102a8441c140a090504228185c0c2a028900ca)]),(91642424531850,[(17,0x1c005d001e402710138409a082d02224111204088424410a20490881842041222060d024a)]),(19908294384142,[(16,0xc801e2016a0194101a043d009e410d20278906440b2110b044b8214c0c1e04950142)]),(83168621855635,[(17,0x1c004c80261016a0094207a04650092420320469010c482e2111084682444111a028900c8)]),(55665755437588,[(5,0x14084a023c442221090440)]),(63516393484441,[(9,0x15004a041c812a2209084b84254142a0855024a)]),(49616804996506,[(2,0x240830509)]),(108414920298909,[(3,0x4812221070422)]),(22343226022303,[(3,0x60832821300c2)]),(4606840716704,[(3,0x442160a130240)]),(81606983451562,[(2,0x3401100c5)]),(45635524774707,[(2,0x340030442)]),(70408114124865,[(2,0x242110242)])] [(0,[(19,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 32,
skip 32,
skip 32,
skip 32,
skip 32,
skip 383,
skip 383,
skip 383,
skip 32,
skip 383,
skip 32,
skip 32,
skip 32,
skip 383,
skip 32,
skip 383,
skip 32,
skip 383,
skip 383,
skip 32,
skip 32],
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
branch [skip 32,
skip 32,
skip 32,
skip 32,
finish [(39081217637762,[(12,0xe004d012242012044901245022208d102184444142a09150303)]),(5775139898755,[(19,0x6200302094104a04350116804b300990824821a4053140c8820c40b20a050482821140c2e061500ca)]),(89112680539653,[(9,0x1a002c800c442e2107050b824541102061700c0)]),(64154600807306,[(12,0xe002e800f10134105a0444c00e420d10848812422060a0d0240)]),(41898531133966,[(15,0x64033080f4101a043d010a804f30009205c821e404f10868221410a6060f0242)]),(21044023443988,[(2,0x380030440)]),(45653658206997,[(3,0x4501a22190248)]),(22719803437974,[(4,0xa0404811a22090425)]),(4211512311961,[(2,0x3800b00c3)]),(64460211971482,[(2,0x280512041)]),(1452538648991,[(3,0x61033041900c2)]),(918142720807,[(2,0x2480f00c5)]),(94249882425641,[(2,0x24211044c)]),(99012594214322,[(2,0x209190248)])] [(0,[(19,0x0)]),(33,[]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000021000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000021021)]),(0,[(18,0x1a1180180180000000000000000000000000000021021)]),(0,[(17,0x180180180180180180000000000000000000000000021021021)]),(0,[(18,0x180180180180180180000000000000000000000000021021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(14,0x180180021180021180021000000000021000000000)]),(0,[(10,0x180021021180180021180021000000)]),(0,[(10,0x21021180180021180021000000)]),(0,[(9,0x180180180180180180000000000)]),(33,[]),(0,[(10,0x180180180180180180000000000000)]),(33,[]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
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
skip 383],
skip 32,
skip 32,
skip 32,
skip 32,
skip 32,
branch [skip 383,
skip 383,
skip 383,
skip 32,
skip 383,
skip 32,
skip 32,
skip 32,
skip 383,
skip 32,
skip 383,
skip 32,
skip 383,
skip 32,
skip 383,
skip 32],
skip 383,
skip 383,
skip 383,
skip 32,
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
skip 32,
skip 383,
skip 383,
skip 32,
skip 32]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 146, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 146, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 2 0 [42, 146, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 2 0 [42, 146, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree704 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 32,
skip 32,
skip 32,
skip 32,
branch [skip 7,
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
skip 32,
skip 32,
skip 32,
skip 32,
finish [(62138699634050,[(18,0x38013a008c101d202680912082902248092220d108288234409a141708888244410a2060100c7)]),(71829464191876,[(12,0xd0036100e9019420ca084d00b2411711038284c108206130248)]),(110523082909189,[(13,0x19001c4016100a84154108a041d00a2408b0a068285c122a061700c0)]),(37150456328461,[(10,0x380174801a1034840a221510898503c142a09070448)]),(64098967585683,[(11,0x640168419408ca023500924203202182424111a060f00c8)]),(64672978207509,[(2,0x242130422)]),(105917679992985,[(9,0x1c005c8016200b020f10838441c120e049500c3)]),(23098640061850,[(6,0x340034108a024482060a13044a)]),(110064187740573,[(7,0x50122420b202088114141608450246)]),(31888434216352,[(3,0x5020a08510240)])] [(0,[(19,0x0)]),(33,[]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000021000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000021021)]),(0,[(20,0x1a1180180180000000000000000000000000000000021000021)]),(0,[(19,0x180180180180180180000000000000000000000000000021021000021)]),(0,[(20,0x180180180180180180000000000000000000000000000021021000021021)]),(33,[]),(33,[]),(0,[(18,0x180180021180021180021000000000021000000000021021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(12,0x180021021180180021180021000021000000)]),(0,[(12,0x21021180180021180021000021000000)]),(0,[(11,0x180180180180180180000000000000000)]),(33,[]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 383,
skip 32,
skip 383,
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
skip 32],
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
skip 40,
skip 40,
skip 40,
skip 40,
branch [skip 383,
skip 383,
skip 383,
skip 40,
skip 383,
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
skip 40],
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
skip 383],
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
skip 383,
skip 383]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified704 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 146, 704] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 146, 704]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 2 0 [42, 146, 704]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 2 0 [42, 146, 704] tree704 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupb101603c49a3N0.H4 := by
  intro m hm
  change m ∈ ([672, 704] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified672
  · exact verified704

end E19StarGroupb101603c49a3N46

private theorem E19StarGroupb101603c49a3N0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := E19StarGroupb101603c49a3N0.main E19StarGroupb101603c49a3N1.checked E19StarGroupb101603c49a3N32.checked E19StarGroupb101603c49a3N45.checked E19StarGroupb101603c49a3N46.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := E19StarGroupb101603c49a3N0.checked
