import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN0

private def H1 : Prop := ∀ m ∈ [200], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 146] ++ [m])

private def H2 : Prop := ∀ m ∈ [592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 146] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([200, 592] : List Nat).all (fun m => (([200] : List Nat).contains m || ([592] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2
  intro m hm
  change m ∈ ([200, 592] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19StarGroup77d7cbbf061cN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN1

private def H1 : Prop := ∀ m ∈ [580, 772, 784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H2 : Prop := ∀ m ∈ [560, 336, 776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H3 : Prop := ∀ m ∈ [592, 324, 304, 800, 832], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H4 : Prop := ∀ m ∈ [578, 672, 770, 322], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([304, 322, 324, 336, 560, 578, 580, 592, 672, 770, 772, 776, 784, 800, 832] : List Nat).all (fun m => (([580, 772, 784] : List Nat).contains m || (([560, 336, 776] : List Nat).contains m || (([592, 324, 304, 800, 832] : List Nat).contains m || ([578, 672, 770, 322] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup77d7cbbf061cN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([200] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 146, 200] [304, 322, 324, 336, 560, 578, 580, 592, 672, 770, 772, 776, 784, 800, 832] [4, 33, 33, 0, 0, 0, 0, 16, 65, 112, 0, 0, 0, 0, 161, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 8, 8, 8, 8, 8, 8] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup77d7cbbf061cN1

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN2

private def H1 : Prop := ∀ m ∈ [580], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H2 : Prop := ∀ m ∈ [772], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H3 : Prop := ∀ m ∈ [784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([580, 772, 784] : List Nat).all (fun m => (([580] : List Nat).contains m || (([772] : List Nat).contains m || ([784] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19StarGroup77d7cbbf061cN1.H1 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([580, 772, 784] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19StarGroup77d7cbbf061cN2

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN3

private def H1 : Prop := ∀ m ∈ [3328, 1344, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [1296, 800, 776, 672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [1312, 1288, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [1284, 784, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 776, 784, 800, 1104, 1184, 1282, 1284, 1288, 1296, 1312, 1344, 3328] : List Nat).all (fun m => (([3328, 1344, 1184] : List Nat).contains m || (([1296, 800, 776, 672] : List Nat).contains m || (([1312, 1288, 1104] : List Nat).contains m || ([1284, 784, 1282] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup77d7cbbf061cN2.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([580] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 200, 580] [672, 776, 784, 800, 1104, 1184, 1282, 1284, 1288, 1296, 1312, 1344, 3328] [0, 374, 0, 0, 0, 8, 8, 8, 8, 8, 0, 169, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 545, 1878, 392, 392, 392, 1746, 553, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup77d7cbbf061cN3

namespace E19StarGroup77d7cbbf061cN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(10172999343116,[(22,0x3400d8804c2006083301094805a0855041a810d40269084482264047110b88834421a204d0a058422c1082048f00c9)]),(36974083507091,[(17,0x1880ac20051002840f408c9805ca02a440920818905c422e208d0846828140c1e028500c8)]),(10757920045588,[(22,0x310158400c1066041701194400a082d0212808f402798044a02a441720819015c50222211108488214210a0a0b0309)]),(33130536928021,[(16,0xd004d200284014106a0104c026421320258a014482e240d110b8845c412e204b0422)]),(92209685737622,[(13,0x18206c0825201e804d28069100c501a24030a018281c108e028500c2)]),(84166698991769,[(15,0x6800b020f8083a402d102a840b4085a0254808220970a0c8283c10aa060d014a)]),(39788849489306,[(8,0xa024cc006501721028812c28260a130142)]),(70507427831198,[(8,0xa043d011a601328098a05c4092084b0246)]),(3067446438303,[(9,0x18109c045d102e809522019084c4812204b0309)]),(29217773445409,[(3,0x6042e88190240)]),(31019598849196,[(2,0x20a05024c)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74532986731524,[(22,0x3400d9007c201e081b0213480ca084d020e8087402c9805c88224407208b8841c410e204f0a08842141082061100c3)]),(109973328143877,[(20,0xd002e400710058402c0415201a84154108a041d00a2441920838885c422a2095102185034142e061700c3)]),(61795337897224,[(18,0x3800d9002c4046081f0211408aa0134c02e440f210b90454442a20450a008282c1086048f00c3)]),(13815673755916,[(20,0xe0026801b10098404c10660212900b410698014a022421120889011c480a220d10898502c21160a0d0420)]),(9110092329997,[(20,0xe005e800b10038403c105d201a840d408498014a0224215202c8903c4212209310298503c21160859014a)]),(17715561120017,[(10,0x34015900ba085d009250112024884640c0a048700c5)]),(63362362573715,[(9,0x1c004c80250092440920818905c0c1e028500c8)]),(10655377930772,[(9,0x1880ac2005011e5015202b8884442120a0b0241)]),(91523029930902,[(5,0x18104a4045081e24130241)]),(31390543446169,[(4,0xc083e020a4041014a)]),(39789922968090,[(3,0x501264205120c)]),(71581013709213,[(2,0x301150246)]),(52915240228254,[(2,0x302072809)]),(44326631194016,[(2,0x3010b4043)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44406926884226,[(18,0x38013a008c101d402688134049a0244c01250092203904248086280d120688234142a06010243)]),(38864624914947,[(20,0xc4006082f02018080a2015021a808b40259804ca026441321049014450322083102a821140c2e049700ca)]),(65702802396164,[(21,0x1a006c803e100f040d8109a801d10328059300b9405c88224407208b89044441e210f1027842141082061100c3)]),(50596087374469,[(15,0x6800b20038802c1066020a8809410aa0244c016410b110b8810c142a029500c3)]),(79353163646216,[(11,0x7001b20058808a041c842e240f1105881141086048f00c3)]),(314041250829,[(16,0xe005e800b08074108a0425011650112207908544822209308458281c10b2048b014a)]),(109003112749582,[(4,0xa080c503210850142)]),(24295581465108,[(11,0x7003310158400c04654006808f40279015c442221090505)]),(76560234349333,[(10,0x301074106a01048426404b120b89034420e108f014c)]),(19250810511639,[(4,0xa083ca0062117024c)]),(84168748445849,[(2,0x2a00900c3)]),(66177125437978,[(3,0x5401642050142)]),(52914434921886,[(2,0x3080700c6)]),(29353149507999,[(2,0x320192021)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN3.H1 := by
  intro m hm
  change m ∈ ([3328, 1344, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified1344
  · exact verified1184

end E19StarGroup77d7cbbf061cN4

namespace E19StarGroup77d7cbbf061cN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65020580353410,[(20,0xe004e802308198203c0465202688134049a0244c01244072100901245022204d0a0b8181c090e028100c7)]),(74492184534020,[(23,0x6801b200f8403c1036042690194803a2065010e805940239805c88224407208b8a004421e2087102384214108606130145)]),(97071022552077,[(20,0xd001620070807820ba40351022840d408498014a0224215202c8903c412620530a078422c140e0859014a)]),(70651030428817,[(16,0xc8066402f02054209a025d00925017208590124423214130506821340c0a048700c3)]),(80954548618131,[(15,0x700132009880aa04650092501522049040c482e2117104684234140a060f00c8)]),(10781475616916,[(13,0x1900cc4056021288014047a013ca02a4217140888424410a10850505)]),(50963169837845,[(7,0x7001302098083a1004500a240d0422)]),(13400570419738,[(2,0x281091405)]),(38253932462495,[(4,0xc084d022a8095120b)]),(64402145534241,[(2,0x310090240)]),(91819380880040,[(2,0x281190243)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(8945529666946,[(20,0xe004e803340118203c0465402690134409a0244820a4049140688834420a208d10268505c142a06010243)]),(106934220012548,[(20,0xd0036401f08078206c084d401ea007480ca206508228059208b9041c501e208f1027821040c22048700c3)]),(83035301651973,[(17,0x1a002c800e200b0105420aa084501228051140a8885c420e2095102185034142e061700c3)]),(105741442221320,[(20,0xe0036802320058808c103e0422900d440aa103d021a804d210b9041c500a220b1022850041086048f00c3)]),(55547552930698,[(15,0x7001740078106c0415040a804528019015c5012210910428812421060a0d024a)]),(65009342263568,[(12,0xc4036081b0115420ca085d0206809728099082480aa0a0f00c1)]),(37145930676756,[(16,0xc4056100304195001a20050212808f280a9082c82064057110588444410a10850309)]),(94214674993690,[(13,0x1a001c804e202f08015005a40450422804f20818a02c409614130142)]),(89412907057565,[(6,0x301194207a083c420e1083042b)]),(88099613875614,[(9,0x19003c201d022e808d28098212c091a028300c6)]),(99586517623073,[(4,0xe002d0816210f0148)]),(82511703287846,[(6,0x320098206a2004809610930144)]),(73204390058791,[(2,0x301150140)]),(57407877751980,[(2,0x3020d4042)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(100334196855299,[(20,0xc4006082f02018080a20150412810b4045a012ca0264413210490144503220831028821140c2e049700ca)]),(71520067165060,[(19,0x6801b08078206c084d401ea007480ca20650822805922038a03c441e20430843821040c26049100c5)]),(85789183615621,[(21,0x1a002c800e200b04198082a4035082a82114048a0144a016440b210b8885c4086140d050b8285410aa029500c3)]),(35372698043656,[(19,0x7001b20058808c08460222900d440aa0435009a440f210b8a014481e220b1022850041086048f00c3)]),(11567071042442,[(13,0x1c005d001e020a8205408894014880e241510428420c141a060d024a)]),(26705530859789,[(16,0xc201d201a840d4108a0424a00a44052102901644822221510498503c142a0851014a)]),(47430864247310,[(9,0x1900cc203d010a4209140b89064210a060f0142)]),(17713414680849,[(2,0x320172024)]),(111745549107989,[(4,0xe00248096108f014c)]),(92565407621658,[(9,0x1880bc04054016501321029014c28260a130142)]),(71249288309542,[(2,0x288010144)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44132049239426,[(18,0x38013a00cd0046080f01195009a404d1026809130049010c501a240d10468423c142a06010243)]),(74082299774339,[(22,0x38001a000c4006082b0209440aa08250116804b30099082480a6241910418816440aa0a0504228185c0c2a028900ca)]),(31044295367556,[(17,0x1a006c201e081b02135007a801d203288194208a0164c01e411512078883c210a08410309)]),(12662262670853,[(19,0x6800b20038802c0415201a841140488a00c442a2115104a8810c212a0a17050a821540c2e029500c3)]),(62208546642188,[(10,0x31009820cc0425401a821520889011c442e108b00c9)]),(29838275549710,[(15,0x64033100b840bc203d0406808521048a0644412208f102c8421410a604950142)]),(20904321014032,[(16,0xd00262027040d8086a4055082e8103404b908248212404714058824421220a0f024a)]),(107527492780180,[(13,0x1c00cc20051002810f30089040c80ae2411108488144210a060300c4)]),(5882252493589,[(10,0x380098083a08350082421320868885c420e084b014c)]),(50826065228694,[(11,0x6402f02094080a0134822a405514098a034109604830142)]),(48982224679065,[(7,0x6041ea00940859085444122115014a)]),(27841062769053,[(3,0x6082a21070246)]),(38539827062822,[(2,0x320094400)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN3.H2 := by
  intro m hm
  change m ∈ ([1296, 800, 776, 672] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified800
  · exact verified776
  · exact verified672

end E19StarGroup77d7cbbf061cN5

namespace E19StarGroup77d7cbbf061cN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(50604677309061,[(20,0xd001640071005820cc0415201a88154108a024500a2500b20858885c420e20430a06828540c2e029500c3)]),(20113921187214,[(23,0x6403310078407c0825201e82034087a013cc002500f22009043c809e281910868823c40b2141508428183c092a028500c6)]),(19554013067796,[(22,0x380038400c1066023288014084a020d009e6011280a9105c82124103202b8a0444422210910418811c210a0a0b0309)]),(50722656060181,[(20,0xe0026100b01074800a083501228041300b9084c821a404b14028885c420e2097102b85034211e08450248)]),(5001861791897,[(12,0xe002e800b10058107a042c88062097084a821540c1a029500c3)]),(66177129107994,[(8,0xd000e4027101740849081450160a13024a)]),(71820721242525,[(6,0x304158105a205c841608410246)]),(52914434921886,[(5,0x128099085c1096028300c6)]),(29217773609249,[(2,0x320170423)]),(44641924943011,[(2,0x3020b4048)]),(82520292272166,[(2,0x288010144)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65020600276354,[(19,0x700274011840cc101e023288134049a0244c012420120218a044480e220110268501c0c0e04870140)]),(12373266633219,[(20,0xc4006082f02018080a20150412808b40259804ca0264413210490144503220991028821140c2e049700ca)]),(74819138820996,[(22,0x3800da006c201e08230213480ca401d10328087402ca011cc01e4407208b8a03c441e2087102184214108206130245)]),(50603469513349,[(21,0x1a002c800e200b04198082a4035083284154108a024500a2500b22058a00c48322217050a821540c2e029500c3)]),(61760979731720,[(12,0xe0036400b02114806a2055009a4217208a850041086048f00c3)]),(17906182730765,[(16,0xe005e100e900d4206a0844c0265011210a90164412620530a078281c10b2029500c5)]),(3450399136270,[(7,0x64033080f410191004841224190842)]),(8919468618001,[(5,0x1900ba104d042e410b2024)]),(36905364030355,[(6,0x3100942079040c482e108d0142)]),(1961811294740,[(2,0x241030505)]),(94271723019158,[(3,0x60412840f1209)]),(101758786482329,[(3,0x6020e10970507)]),(36292751868317,[(2,0x20a0b0246)]),(109032845916575,[(2,0x240430842)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65197875305348,[(19,0x6100f040d8106a801d203284114045a0164c01e441122039045c4822210f0842821040c2604910145)]),(79286062177425,[(19,0x6802b2019900bc2056040a900f420ba025d0092501720859012442321413042681814090e028500c5)]),(72158489183123,[(21,0x1c004c802e401310158405a8025081e811940249805c88124103110b8845c412e20490a0a842340c1e028500c8)]),(37043119897108,[(20,0xc405610030419808ca800d011e804f300894054882e421720819015c50222211108488214282610850309)]),(58968993071893,[(12,0xe0026020e900142009084c8096280512068885c40ae08450148)]),(44774456308630,[(15,0x6802b2017880bc10360412840f408094034842a405514068904c211a084700c2)]),(55909745280152,[(8,0xc400e042e8109210a8a04c410e0851024c)]),(40178482843801,[(5,0x1c002d0014a0324415104b)]),(4621673990682,[(7,0x68002a00b40499405c440a204b024a)]),(1865258943902,[(2,0x301070246)]),(73195638794655,[(4,0xc1066042644031025)]),(64402145534241,[(4,0xe002d202a20910240)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN3.H3 := by
  intro m hm
  change m ∈ ([1312, 1288, 1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1312
  · exact verified1288
  · exact verified1104

end E19StarGroup77d7cbbf061cN6

namespace E19StarGroup77d7cbbf061cN7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(30518161882116,[(20,0xd0036401f08078206c084d203288194208a010cc02e441122039045c48222213102784214108206110149)]),(29214384466694,[(18,0x340019005c084e0226840b408494044842e4119140a8880c4232140d050b8185c091e029700cc)]),(10517138872588,[(23,0x6801b1009820cc04252016880d410aa0834c00a501121089044480a2280d120288834408e140b0845828341082029700c9)]),(57931234072848,[(15,0x6202704198106c04552026841940819102480aa280b102384244141e049500c1)]),(70492117909777,[(14,0x32019900bc104d201e8217402494044809221190506821240c0a048700c5)]),(10757886491156,[(19,0x7003310158400c046510028109402794054882e4103202b8a04448262211108484214141606130249)]),(23783406750485,[(9,0x1c004c20150402804b22099086440960845014c)]),(57771976949913,[(6,0x3800b4085a01042832085500c3)]),(66177126983066,[(6,0x3080140849800c2826049300c4)]),(29217773445409,[(2,0x3800b3002)])] [(0,[(25,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(31485520788866,[(19,0x700274011840cc101e023288154109a0244820a4043140688414411a204d0a03828540c2204870140)]),(71743405464452,[(18,0x3400d8403c10360426a00f5003a406510328411402c9101c822e280110878421c108606130248)]),(61758829626248,[(20,0xe0036802b20058808c0846022a88154207a0434820e4055140288454412a20450a008210c0926029500c3)]),(73139722197898,[(16,0xe002e041b01054102a0445008a500322038a0244212208510248420c141a060d024a)]),(26702253208589,[(20,0xe005e800b20178801c201e082f02174806a1035042250112207901644822209310298422c142a0859014a)]),(18144806711568,[(12,0xd0026201b080d820cc0455042e8103404b9402488324109120c)]),(79491692880145,[(12,0xc805e0826900f410ba021d009e50170506821240c0a028700c5)]),(19577568639124,[(13,0x1880ac20060212a0034400a013ca02a4417202b8500c1416060300c4)]),(24574890771221,[(5,0x18083a400500822403104b)]),(67883507389334,[(2,0x2241300c6)]),(103685077207449,[(2,0x2a0090a0c)]),(92565407619610,[(2,0x2a00b0142)]),(98551334076700,[(2,0x302154046)]),(91307796408358,[(2,0x288011206)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(6824862966273,[(17,0x1900cc2056080f020f480ca085d010a6009140a89024441221090a0384214142e029700c0)]),(2820201786758,[(21,0x1a000c802e081b02138089a202508168209408ca0224a002421720808a054442e21190a068285c0c2e048f00cc)]),(96945081517320,[(20,0xe0036400b10118207c0845200288154207a0434881e4217208a8a014481e220b1049850041086048f00c3)]),(314022900749,[(20,0xe005e800b10038403c105d201a840d4108a0424c00a50112207901644822221510498422c140e0859014a)]),(123374027025,[(9,0x1900ba403cc0224049108c821340c0a048700c5)]),(36974796407699,[(9,0x1880ac202d011a4409208188234211a060f0142)]),(10878179129876,[(11,0x6200702034400a023cc0224417202b8a044421210830141)]),(112312499143445,[(11,0x7001308058083a4004c02e421312068845c412e108f0422)]),(94262772388758,[(7,0x6100f0117280a9100c482604830142)]),(39788849489306,[(2,0x280930423)]),(38253932468639,[(5,0x1c00bc0404808614090304)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 580, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 580, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 580, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN3.H4 := by
  intro m hm
  change m ∈ ([1284, 784, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1284
  · exact verified784
  · exact verified1282

end E19StarGroup77d7cbbf061cN7

private theorem E19StarGroup77d7cbbf061cN3.checked : E19StarGroup77d7cbbf061cN2.H1 := E19StarGroup77d7cbbf061cN3.main E19StarGroup77d7cbbf061cN4.checked E19StarGroup77d7cbbf061cN5.checked E19StarGroup77d7cbbf061cN6.checked E19StarGroup77d7cbbf061cN7.checked

namespace E19StarGroup77d7cbbf061cN8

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
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
finish [(44129879342466,[(18,0x38013a008c2066080f0119440aa023c820a404314088901c441a204d0a0382854111e06070243)]),(15122045702659,[(19,0x6200304178100c0405100a82094045a012ca026441321049043480a2281910288421c108a061700ca)]),(73719091993476,[(23,0x7001b100d8403c10360427010d480ca401d10328059402394014880e411714078883c408610870440821040c2604910149)]),(62144605920138,[(11,0x6800f020d4102a0114a00a4407140489054141a04950142)]),(10723294157068,[(13,0x1a004c402d2016820d210890144480a220d0a058422c141a084100c9)]),(4171945253390,[(13,0x1900cc203d201e82034042a013ca01644010842822140c1e04950142)]),(30926768800659,[(13,0x19004c40561016840f40249040c808e2801102485054211a08810144)]),(99559763226777,[(17,0x1c005d0016200b020f8083a402d0816804b2408890344412140d084b8283c10aa029500c3)]),(62878592099738,[(5,0x19000c2005100e0a1300ca)]),(36293829726621,[(5,0x14107a0244902e20410246)]),(89492531396000,[(6,0x3041524019080c110e06050240)]),(58007997220131,[(5,0x1c009c800d081642070425)]),(40313410558244,[(2,0x284052807)]),(2835509566375,[(2,0x320052407)]),(19450248332074,[(2,0x308112106)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(64470824539522,[(21,0x1c009d004610330407808ca404d102a8091220390804820a4049140888414409a141704478181c090e028100c7)]),(47713128292489,[(20,0xe003e4003080f8207c043d102a811540249202c822a404b14018904c422220410a098280c092a029900c8)]),(18164140809098,[(15,0x7001740078106c0415101e8111280394014880e2809108488124141a060d024a)]),(54703759268108,[(15,0x68013100b820cc042520164211208990144480a21050a058422c1082028f00c9)]),(35511269480721,[(22,0x34015900cc805e0826900f4207a043d010e804f280b9204482164049120988464141a08970426818140926028700c5)]),(80954551010195,[(14,0x380099005c8026202b080b4207a046500924409140088124211a08810307)]),(50996319724309,[(11,0x7001320098804a20350102440321098a014211e0a0d0422)]),(36490314583450,[(2,0x30801280b)]),(75497741277599,[(11,0x6042701014204a025500aa4403202189024210a085100c2)]),(70781482253728,[(10,0x31005810aa042d009a500324019080c8216140f0443)]),(68250436296993,[(4,0xc4026042e90150240)]),(93192369308963,[(2,0x2840b2103)]),(75497782647076,[(2,0x2480f0848)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(12528776130697,[(19,0x7001f20018407c103e021e900540889202c8416411120258886440821413050181864092a029900c8)]),(53348462566282,[(22,0x3800ba003c0836020a880f4105a08150222808540229401ca00a440721068a024440a2109102488114141a04810142)]),(55391149076748,[(17,0x1a006c4026083301094805a08549022441921089044c442e210510238502c2116084100c9)]),(21763188628878,[(19,0x6403310078407c0825201e82034087a013ca0164401140c8843440b214150842822140c1e04950142)]),(10757920111124,[(17,0x1880ac2006083301194400a0215009e420b20819015c5022220b108484214141608810309)]),(50996319734549,[(8,0xe002504028081202985034211e08450248)]),(108355856773273,[(10,0x3800ba002c083d0216804b24088a044112a085500c3)]),(62878592099738,[(4,0xc804d0122501700ca)]),(76218767753629,[(4,0xc082c822608410142)]),(89475352575392,[(5,0x1a00aa021c900608530302)]),(33066064208161,[(2,0x32017042c)]),(2482693571747,[(4,0xc082ca0164041042b)]),(84719316577062,[(3,0x51012140500c9)]),(63910549067957,[(2,0x304132808)]),(40831494953015,[(2,0x320074400)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(98629019370760,[(20,0xe0036400b10118207c0845022a804d280092054842e4115120788854408a140105058220c1086048f00c9)]),(47713129345161,[(20,0xe003e4003080f8207c043d200a8115240a9082c822a404b12098844440821413050182124092a029900c8)]),(54703759268108,[(18,0x38009a004c402e101304198084a402d042a4211208990144480a221710828502c2116084100c9)]),(63362380694419,[(20,0xe002640172009880ac202d083281194046a012488124103120b884444092141504408183c051a028900c8)]),(68588505717525,[(11,0x7001301074100a02050096440321099014c4096108f0422)]),(91488669668246,[(15,0x6802b20178104a403d081e82094080a0134900e4403108084214140e08470241)]),(27542151573657,[(9,0x18107c04152032808b24089105444120a0f044a)]),(21097150244250,[(8,0xd000e100301094108a0244a02e204b0142)]),(45495788617120,[(9,0x1a00ac042d081a820d24018421c112608530302)]),(94569997459745,[(2,0x284011104)]),(93158009570595,[(7,0x60416840b40829081c808222030448)]),(84843631483172,[(4,0xa1014a01e2109030a)]),(111107595643686,[(3,0x5200240490306)]),(29172504402217,[(2,0x30407404c)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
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
skip 391,
skip 391,
skip 391,
skip 391,
skip 391,
skip 1795]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 200, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 200, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN2.H2 := by
  intro m hm
  change m ∈ ([772] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified772

end E19StarGroup77d7cbbf061cN8

namespace E19StarGroup77d7cbbf061cN9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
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
skip 7,
finish [(45107140665989,[(26,0x340159001c401608329015440aa0845020e809540289402c820e408120298a054412a20430a0684254142e0a15044a8185c0932029500c3)]),(56646997449610,[(14,0x3800ba003a203d040a8111402294014880e280910848821440920a0d0240)]),(58687609870604,[(13,0x1a004a402d008e5011240090244808e210510478502c211608470147)]),(98720263255053,[(11,0x6100e900d4108a022c881e281110888422c10b2048b014a)]),(20663677001102,[(5,0x1480791004421a08850307)]),(31652747305233,[(9,0x1a00aa085c90224111044b821340c0a049300c3)]),(45499971633941,[(3,0x70012108f014c)]),(50583461176471,[(4,0xa043c8806084900c2)]),(67276638600602,[(2,0x3080100ca)]),(6467176530204,[(6,0x302154402a02349022108900c3)]),(33303982614943,[(2,0x3801700c2)]),(88375827316128,[(3,0x5020a48031028)]),(32516308375841,[(2,0x3800b0448)]),(105734352935204,[(2,0x380092047)]),(52995003552563,[(2,0x288050148)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(58549902481676,[(16,0xe00268013100b8404c10652016480120489011c480a210510478502c211608470147)]),(10759333032973,[(13,0x1900ba4035081a821128089103c810a210910498814c21160859014a)]),(22866843918609,[(21,0x1a00ac8066402f04134807a104d042e810f4043a013ca02e4811208590244141a08970424818140926028700c5)]),(66660915577747,[(17,0x1c004c405610168219408ca02350092440920818905c42222097102385054111a060f00c8)]),(63092426048277,[(7,0x50802820d40209100c821a40530847)]),(94237355197334,[(14,0x38017880bc201e04128209408794044880621010a0184244140e048300c2)]),(103359105082519,[(6,0x2810f404c9010c110a060700c2)]),(32489549738137,[(2,0x2240d0507)]),(23296173489562,[(5,0x1280b9013c4832204b0509)]),(24059362574620,[(4,0x92044408610890309)]),(46044683648416,[(2,0x220510240)]),(94638715345185,[(4,0x9011c41220a090240)]),(79346073868580,[(2,0x2500f0444)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 200, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 200, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN2.H3 := by
  intro m hm
  change m ∈ ([784] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified784

end E19StarGroup77d7cbbf061cN9

private theorem E19StarGroup77d7cbbf061cN2.checked : E19StarGroup77d7cbbf061cN1.H1 := E19StarGroup77d7cbbf061cN2.main E19StarGroup77d7cbbf061cN3.checked E19StarGroup77d7cbbf061cN8.checked E19StarGroup77d7cbbf061cN9.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN10

private def H1 : Prop := ∀ m ∈ [560], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H2 : Prop := ∀ m ∈ [336], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H3 : Prop := ∀ m ∈ [776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([560, 336, 776] : List Nat).all (fun m => (([560] : List Nat).contains m || (([336] : List Nat).contains m || ([776] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19StarGroup77d7cbbf061cN1.H2 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([560, 336, 776] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19StarGroup77d7cbbf061cN10

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN11

private def H1 : Prop := ∀ m ∈ [1284, 1288, 776, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 560] ++ [m])

private def H2 : Prop := ∀ m ∈ [772, 832, 1296, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 560] ++ [m])

private def H3 : Prop := ∀ m ∈ [1092, 1282, 1312, 578], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 560] ++ [m])

private def H4 : Prop := ∀ m ∈ [580, 1344, 770, 1090], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([578, 580, 770, 772, 776, 832, 1090, 1092, 1104, 1184, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat).all (fun m => (([1284, 1288, 776, 1104] : List Nat).contains m || (([772, 832, 1296, 1184] : List Nat).contains m || (([1092, 1282, 1312, 578] : List Nat).contains m || ([580, 1344, 770, 1090] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup77d7cbbf061cN10.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([560] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 200, 560] [578, 580, 770, 772, 776, 832, 1090, 1092, 1104, 1184, 1282, 1284, 1288, 1296, 1312, 1344] [0, 0, 161, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 169, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup77d7cbbf061cN11

namespace E19StarGroup77d7cbbf061cN12

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(96779196999173,[(19,0x6800b20038802c0415201a8419420aa084500a2500d20458a02448322115102185034142e088900c3)]),(27015445097222,[(17,0x1a000c802e042701134206a102d02128045280892004502a21190a068422c142e048f014b)]),(97003382649736,[(24,0xe0036400b10118208c0846022a900d440aa103d0416804d240b9025450062405110a88124282a0a0b04418210c0926028b00c3)]),(32869716603017,[(18,0x320018407c103e041f010f4802a205502226001208a9022c8092280310208280c092a029900c8)]),(21462674639754,[(15,0x7001740078082a203d04168111300494014820e4081202b8883442121403024a)]),(97582299945228,[(13,0x1a006c40260832820d40869011c480a220d10828811c2116088f0423)]),(62445525015054,[(14,0x320198803c205e101f04074401a014cc002500f110488434210a0885042b)]),(28931307288719,[(2,0x284172022)]),(56281966632080,[(6,0x30805420c9040c282610910422)]),(18011507757845,[(9,0x1c004c4026100a820d40209044c821a240d0847)]),(40156513804567,[(4,0xa1014c0024105044c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(14572323440003,[(19,0x7000310018104a20150816820b4045a012cc026500720869014450322099102882814108a028900ca)]),(72070408606596,[(17,0x19006c4036100f0411480ca2005010e804730079045c501e220f1021850141082049100c3)]),(44006399746693,[(18,0x340059001c40160832900d420ca105504228051280589064442e0a15044a821540932029500c3)]),(65443139750794,[(16,0xe002e800e900b4102a0114820e4081202b8a024482a220d10428812428060a0d024a)]),(9621269059852,[(13,0x1a006a1065041a804d20489011c480a220d10268502c2116088f0423)]),(18455913378829,[(4,0xc201c281e029500c5)]),(881470085646,[(8,0xc80651006808520868a05c482a10850442)]),(56180891354003,[(3,0x4c02e108d0446)]),(92760028748694,[(11,0x7002e900f4207a0134900e24130a01842440906028500c2)]),(110548437586073,[(7,0x700168097240a88824212a0a0f044a)]),(63782682547610,[(2,0x288072041)]),(72113046440349,[(3,0x5041e48171022)]),(6683129174823,[(2,0x2480f104a)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(89447663199489,[(18,0x320098203c083d2032880d4086a0215009a5003240c8902440a614070842828540932029700c2)]),(102532314137987,[(15,0x7000310014402a082d0116500720288a06448322083102882814108a028900ca)]),(61599927804549,[(18,0x340059001c4015201a84154108a0144a0164053110b8810c281a0a17044a821540932029500c3)]),(35362010968968,[(15,0x7001aa0054806a2055081e804d240b9025c812a240511058503c1086049300c3)]),(99231161587980,[(10,0x3400d5006a0854900240912023890142116088f0423)]),(27255227953421,[(11,0x7002f40178403a4035081a480510498503c1122029500c5)]),(44853347359246,[(6,0x3080f40428a05c44121085024a)]),(47487877481363,[(5,0x14207a0464501220970a0a)]),(17805353532181,[(6,0x3800940809014c442e108f0422)]),(31187369374614,[(9,0x14807a103d021e804d20468a04c501a10910503)]),(92964841468057,[(5,0x15004a042c141e0895014b)]),(90377176671642,[(4,0xa802ca02640831027)]),(106733343250721,[(2,0x280491048)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49083567324546,[(19,0x700274011840cc101d401a90134089a024500a660092044901245022220d104688134282e088f0140)]),(44002630477317,[(19,0x6801720038802c2015201a84154083a0144a01a410720458a054442e2115104a8810c281a089500c3)]),(61750290723720,[(17,0x1c006c8016202304118108a8015201a811540269205c812a240511058503c1086029300c3)]),(21462674934666,[(15,0x7001740074805a10550222600928029041c80ae2809110688424410a2049024a)]),(36009648757004,[(12,0xd00362012a00524009011c480a220510828422c111e08470247)]),(75636938223885,[(12,0xa1034c00a50052402904244822209310298222c10b2029500c8)]),(18465068292622,[(7,0x64033080f30009043440b21085024a)]),(19456437277458,[(5,0x1404592044420e08570141)]),(26824790545173,[(4,0xa0405008228050847)]),(99853091746710,[(6,0x2840f4025901542122048300c2)]),(73142835716375,[(4,0xa0264a00a41051402)]),(31940198666393,[(2,0x38005084a)]),(46385919200666,[(2,0x280911205)]),(89722144702877,[(2,0x2a0072089)]),(62752878139681,[(2,0x2a005280a)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN11.H1 := by
  intro m hm
  change m ∈ ([1284, 1288, 776, 1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1284
  · exact verified1288
  · exact verified776
  · exact verified1104

end E19StarGroup77d7cbbf061cN12

namespace E19StarGroup77d7cbbf061cN13

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90543819379201,[(19,0x6401f08158203c083d2032880d4086a0215009a5003240c9040c420220530a038422c10aa0485014b)]),(26634638472072,[(25,0x1c006d0056400b10118208c0846022aa0054806a2055081e804d240b9045480aa28031202888544092141505058220c1086049300c9)]),(57608727703689,[(11,0x6101f010f440aa04448092280312098504c1406029700c8)]),(12666581617546,[(20,0xe002e800f01055005a082d040a8111404294014820e4057140488834440a210910228500c141a04950142)]),(28862417410316,[(15,0x6801b100b820cc0425401a8215240090144480a221710828422c111e084700c9)]),(89933320596878,[(12,0xc8066200f080f8083a080d010a500b140c89064210a08850142)]),(73876157137811,[(7,0x6201308094207a0464422e08810144)]),(105972437979925,[(4,0xe0026100a22170847)]),(48779555419030,[(5,0x1420794034211a0a0700c2)]),(19997640021402,[(2,0x308015005)]),(89480304435484,[(2,0x288051105)]),(68466286345049,[(2,0x340054400)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree832 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(57352193180552,[(20,0xe0036400b10114806a2055081e820d4086a0134a0024107204b90254480a220b1024850041086049300c3)]),(56647063505802,[(16,0xe002e800f08135005a402d04168205402294014820e4081202b88424410a1403024a)]),(88824656507917,[(20,0xe005e800b10038403c105d201a840d410894044810a2411110988424412620530a078422c140e0859014a)]),(88662010014222,[(16,0xd001e4033100b4401a0214a016410d120c88824411e20590a0a84214110a08570142)]),(82758554214673,[(10,0x340158209a203d08268087202888814210e089700c3)]),(108680424690453,[(5,0x140809014c4806108f014c)]),(101418542470038,[(7,0x5009a4115202588214210a0a070241)]),(22564386218263,[(5,0x14107a043c422e2099044c)]),(90366384199066,[(3,0x5401680910509)]),(10315467235612,[(9,0x1840bc0855201a808d402688414142e088900c3)]),(45708397789597,[(4,0xe0015101e21070448)]),(74398229631391,[(4,0xa802d022a1085050b)]),(76281213031840,[(5,0x15002a0134110e08530143)]),(89141157206305,[(2,0x2a00500c7)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified832 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 832] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 832]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 832]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 832] tree832 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64479280256386,[(18,0x38013a008c2066080e88154209a044d012260092044901245022208d10268505c111e028100c7)]),(105558110152197,[(19,0x6800b20034806a105500a2500d20458a054422a2095102185034212a0a17050a8225410aa029500c3)]),(61819010560904,[(18,0x3800d9002c40460422900d4401a0134c02e4817204a89014422a20490a0a8280c1086049300c3)]),(74239232773002,[(14,0x340074805a203d008a500520839015c5012210910428812428060a0d024a)]),(53601834834188,[(10,0x3100924009011c480a210510478422c111e08470147)]),(97620751627277,[(9,0x14408a10350222600528088904c21160a07042c)]),(53658027171214,[(9,0x18407a0214821a241508428285c110a04950142)]),(82672250160019,[(6,0x2840f40469040c501221170423)]),(44402346922773,[(4,0xa0404900a28050847)]),(101556155331478,[(4,0xa103d020248070241)]),(11201545420186,[(3,0x502128091280b)]),(80684194562332,[(2,0x2808d2408)]),(72370476829085,[(2,0x380050841)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111261669451009,[(15,0x640130407440aa0215009a5003240c9040c502a220910808422c142e0485014b)]),(38119010745730,[(21,0x1c009d0046203308195006a2055042681134048a014cc012480920849022480862811120688234142a088f0140)]),(41063698498051,[(17,0x1c000c4006082e88054105a022d0096601328039014450322083102a82814108a049700ca)]),(43999017607813,[(10,0x34005900194034821622171021822540932029500c3)]),(79342342353800,[(11,0x60422a00540839205c822e4095202b890144416084300c3)]),(56646996396938,[(8,0xa8025040a811128029015c421220490240)]),(80127477367052,[(11,0x6801aa00d410a94044812240511202884142116088f0423)]),(981841785101,[(8,0xe005e100e60050845821440916029500c8)]),(36057254337038,[(2,0x220590842)]),(35603426425621,[(4,0xa0404900a20570847)]),(63978101980570,[(2,0x240831025)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180000000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN11.H2 := by
  intro m hm
  change m ∈ ([772, 832, 1296, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified772
  · exact verified832
  · exact verified1296
  · exact verified1184

end E19StarGroup77d7cbbf061cN13

namespace E19StarGroup77d7cbbf061cN14

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1092 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(100146442962437,[(19,0x6801720034806a10550422810740289041c81022815110b88454412a20430a0c842041412048100c3)]),(79794689559302,[(19,0x68003200b810ba1035081682094022940049016410120208a0544232140d050b8123c052e019900c5)]),(44226824516488,[(23,0x7001b20058808c205608230211808aa8015201a840f408aa0134902e4097204a89014442a20490a0a842041086049300c3)]),(91831418817418,[(19,0x70017020d8082a402d041682054088a0114c012500520839015c5012220d108488214409214030506)]),(9621369723148,[(16,0xe0026801b10098404c1065401a900b410a9011c480a221710828502c21160847014b)]),(5261751301133,[(15,0x620070807820ba1035021260052808904244822209310298422c140e0859014a)]),(80072076041614,[(3,0x4c002049500c6)]),(46386055067791,[(6,0x30101500b9403c9006240d1046)]),(12097490640016,[(3,0x6201b04191405)]),(21217576084625,[(3,0x6802aa0192085)]),(35569340299541,[(2,0x30107014c)]),(58328077676697,[(2,0x2a0090507)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1092 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1092] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1092]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 1092]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 1092] tree1092 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(212094985473,[(17,0x19004c101d2032821740429800ca006481520819010c502a24090a038422c142a0485014b)]),(109210306126469,[(20,0xd001640071005820ca4035082a821130059402c82164081110b88854412a1419050b822040932028100c3)]),(6668484095366,[(17,0x1a000a202508168209408ca0224a002480b20808a05448062217108c8503421160a170247)]),(101399885656968,[(15,0x7001a900d440aa103c902e4117204b90254480a22151049850541086049300c3)]),(12666581617546,[(10,0x2900b4407a0444c0124081202b8a024441a21091040)]),(9621369723148,[(9,0x14106a0435011e40471202884142116088f0423)]),(863728382989,[(8,0xe005e100e840d30029404421160859014a)]),(53651017443854,[(5,0x18407a200d021e04950142)]),(56213249251856,[(5,0x18402a106480aa280b00c1)]),(41921885668243,[(4,0xc082c422e028900c8)]),(57748656857367,[(2,0x3800b044c)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92571046552833,[(16,0xc8026080e9019410ba0215009a5003240a9040c420220490a038422c142a0485014b)]),(44007629038213,[(25,0x1a002c800e200b0419480aa205504228107404aa0144a0164107140a8885c442a2095102185034212a0a17050a822540932029500c3)]),(56646996396938,[(14,0x3800b4805a203d040a811140229802480ae280910848821428060a0d0240)]),(53739734147340,[(10,0x2900b410a920048122221710828502c21160a0d0423)]),(37156753025550,[(12,0xc203d201e808530009403c5032210d10478221410ae04850142)]),(59524120150931,[(7,0x61017020b408c9805c811a204700c6)]),(13506346859028,[(8,0xe00651002808f20238a044210a08810142)]),(44416976655125,[(6,0x2810124029041c80a622190422)]),(97880874164503,[(5,0x130009010c2126084900cc)]),(111104635842713,[(4,0xe002d0096409700c3)]),(89479230693660,[(2,0x2481100c3)]),(72370476827037,[(2,0x2880f2042)]),(19657303725472,[(2,0x240851409)]),(57386268998451,[(2,0x248051049)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree578 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49633901952386,[(15,0x700274011840ca804d202688154109a0244c012280d110688234409a14170140)]),(14706941728131,[(19,0x7000310078400c08254016900b4402a102d0416804b30099401c821a2419104c8816440aa028300ca)]),(57059339437573,[(15,0x6800b20034806a105504228051140a8885c422a209510218503421020a0900c3)]),(48624820683656,[(7,0x5021a5001140289014442a20490a00)]),(6481462922249,[(3,0x640028111014c)]),(39043854830474,[(8,0xa102d02165005208888424410a14030506)]),(88579989772556,[(5,0x1500698014822224050845)]),(62444971352333,[(6,0x380174086980144822108b0503)]),(85902334002067,[(6,0x30409440c8845c211a028900c8)]),(17904411359252,[(2,0x2a0030505)])] [(0,[(21,0x0)]),(0,[(21,0x1f0180000000000000000000000000000000000000000000)]),(112,[]),(112,[]),(0,[(22,0x70070180180070180000070070070070070000000070070000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000070000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000070070)]),(0,[(15,0x1f0180180180180180000000000000000070000070)]),(0,[(14,0x180180180180180180000000000000070070000070)]),(0,[(15,0x180180180180180180000000070000070070000070070)]),(0,[(15,0x180180180180180180000070000000070070000070070)]),(0,[(15,0x180180180180180180000070000070070070000070070)]),(112,[]),(112,[]),(0,[(13,0x70180070070180180000070070070070070070)]),(0,[(13,0x180180180180180180000070070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(6,0x70180070070180180)]),(384,[]),(384,[]),(112,[]),(112,[]),(384,[]),(384,[]),(112,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified578 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 578] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 578]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 578]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 578] tree578 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN11.H3 := by
  intro m hm
  change m ∈ ([1092, 1282, 1312, 578] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1092
  · exact verified1282
  · exact verified1312
  · exact verified578

end E19StarGroup77d7cbbf061cN14

namespace E19StarGroup77d7cbbf061cN15

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree580 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5103144549506,[(20,0xd0066802310178203c0465402690134409a044d0122600920218a034441a208d10268505c212e0a150243)]),(65305676645893,[(18,0x340059001c4016020a900d420aa084501228051140a8885c422a20951021842041412048100c3)]),(4644355572616,[(22,0x3800da00ac8016202301154806a2055081e820d4086a0134822a4055140289014442a20490a008282c1086049300c3)]),(913118114829,[(20,0xe005e800b10038403c105d201a840d41089804ca0224045120888854422620930a078422c140e0859014a)]),(53477641591310,[(10,0x320198407a200d010a2819120c8816410ae04950142)]),(57727223116048,[(6,0x3040d404b9040c4122109100c1)]),(3419759862929,[(14,0x320198102a403d08268049300c9405c821640490a0982134090e028500c5)]),(29895692026771,[(12,0xc202604168219408c9405482062809120b8845c412e028500c8)]),(31098616723988,[(13,0x18400c10660232a0034400a023d009e501520849040c421220510142)]),(111738843992853,[(2,0x24107110c)]),(84716356776089,[(5,0x18107a8024212a085500c3)]),(27907712000284,[(3,0x6042a88054046)]),(109033248493983,[(2,0x302131025)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified580 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 580] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 580]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 580]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 580] tree580 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(97003382649736,[(20,0xe0036400b1011840ac10460422900d4207a0455009a4097204a89014442a20490a0a8282c1086049300c3)]),(53601834866956,[(13,0x1c004d003520168215240090244808e2405110b884142816108b0423)]),(40446121817101,[(20,0xe005e800b10038403c105d201a840d410898014a0224109120888854412620530a018422c140e0859014a)]),(73994136544401,[(17,0x1a00ac8066402e840f4102a043d010e804f300c9405c8216220508438225c1092028500c5)]),(65080064115603,[(8,0xa10650222808d120b8845c411a14150144)]),(62009162634005,[(7,0x50202804124029014c422e204b014c)]),(94409357005718,[(10,0x340154207a0825009a4807208a9012c410a0a070241)]),(101729164992791,[(5,0x1404c9201480860a0500cc)]),(31939793924249,[(7,0x70016900b120688454281a0a0f044a)]),(19997638442394,[(8,0xa0244c006501720278906440960895024a)]),(72129958658461,[(2,0x221190246)]),(46045540849056,[(3,0x6200a21170443)]),(89141157206305,[(2,0x250151087)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82069662743938,[(21,0x1c009d0046403308198203a8035202684134109a044d0122410520448a044441a210510468505c142a088f0140)]),(90025637971331,[(17,0x1c000c4006041288054205a082d0116804b280990434482e20830a0a82814108a028900ca)]),(3320708638213,[(20,0xd0016400710054806a10550422805124049022c502a2217108a8825428320a17044a821240902028100c3)]),(79794689553798,[(11,0x6081a880940449400490164101140a8885c4232048f00c5)]),(44157835555720,[(9,0x15002a4035102a4817204b90254480a084300c3)]),(3870488595338,[(5,0x1c005a802d02225005024a)]),(108027195889932,[(11,0x6801aa00d420ca085490022405110b884142116088f0423)]),(872316526861,[(11,0x7002f0807408694014900a241108458281c1122085100c8)]),(44844715481614,[(2,0x3080f024a)]),(12421526348049,[(4,0xc805d0092410b0843)]),(6447887823766,[(2,0x2280d0848)]),(98276397457692,[(2,0x288050844)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1090 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(5912453186051,[(19,0x7002b1001840ac105d202a840b4104a022cc026501320869014448322083102c88154140a049700ca)]),(26404001981957,[(23,0x6801720038802c2015201a8415410894034820e408b140a8885c442a2115104a8810c281a1095050b82854112a029500c3)]),(74942886818696,[(13,0x1c006c8015400a8115208b9025c812a405712028882c281e049300c3)]),(59257995660297,[(10,0x3040f4802a104d0222600124059012440820495014c)]),(91820412963722,[(15,0x6800e840b4102a042cc012500524039015c5012220d10848821428060a0d024a)]),(62397927856396,[(7,0x70012a00d24009011c480a21050845)]),(102018774545421,[(6,0x2840d4084980144822108b014a)]),(44852776544782,[(12,0xa103d021e80853000901045032241911048503c210a08850142)]),(73808377185171,[(5,0x18105a805c111a028900c6)]),(26824790545173,[(2,0x22117014c)]),(6448424858518,[(5,0x1c00b9201c110a028500c2)]),(84134789488919,[(3,0x501322117044c)]),(31939798642841,[(2,0x2a0090507)]),(46385919254682,[(2,0x280912401)]),(2535164611739,[(2,0x2a0132801)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1090 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1090] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 560, 1090]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 560, 1090]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 560, 1090] tree1090 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN11.H4 := by
  intro m hm
  change m ∈ ([580, 1344, 770, 1090] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified580
  · exact verified1344
  · exact verified770
  · exact verified1090

end E19StarGroup77d7cbbf061cN15

private theorem E19StarGroup77d7cbbf061cN11.checked : E19StarGroup77d7cbbf061cN10.H1 := E19StarGroup77d7cbbf061cN11.main E19StarGroup77d7cbbf061cN12.checked E19StarGroup77d7cbbf061cN13.checked E19StarGroup77d7cbbf061cN14.checked E19StarGroup77d7cbbf061cN15.checked

namespace E19StarGroup77d7cbbf061cN16

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 15,
skip 64,
skip 111,
finish [(4403040396805,[(17,0x1a002c800d201a84154028940349016408b108a882544086140d084a8225410aa029500c3)]),(4060290370440,[(21,0x1c006c8016202304118108a8015102a840f4106a0134902e4097204a89014422a20490a078224c1086049300c3)]),(12919904573708,[(11,0x6801aa00d4805a0854808e2405108285064211608470247)]),(10216021537037,[(16,0xe005e200708074806a103504226013280289044421220930a078222c10a2029500c8)]),(14616773929486,[(14,0x308078203a200d010a600120868823c40a6141508428221410ae04950142)]),(53103413682449,[(16,0xa803d201e8413410ba043d010e804f300c9405c9022410b20488225c109204930143)]),(56833726907283,[(5,0x1408c9040c482e20970a0a)]),(37212832109333,[(5,0x1c004a1005020220570847)]),(100402986488726,[(4,0xa103d0202404b1042)]),(88600346765465,[(3,0x5101650031083)]),(41438116763034,[(4,0xa0244809e2419044a)]),(33337814040989,[(2,0x2880f2020)]),(68350915678623,[(2,0x280951080)]),(19871924656417,[(3,0x4808e029100c7)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(54575298002306,[(15,0x700274011840cc101d401a90134048980248402408910468501c111e06110140)]),(14157185914243,[(20,0xe0006200f08018104a802d201688054045a012ca0264413208689064421a2099102c881540c2e028300ca)]),(109134246744964,[(15,0x6801b100d8403c1035400e901944009803c8426411712088843c280a049100c3)]),(48053590033288,[(17,0x1c006c8015102a840f402694004881e4217204b90254422a20450a008224c0926029300c3)]),(107361650871305,[(11,0x5040a811130009104c8416408b12098810428260495014c)]),(39604634852234,[(7,0x50416820540229801ca00a21091042)]),(91880999262476,[(9,0x1a006a8035042a6005210890444480a21130845)]),(72431832320789,[(6,0x380094200a04048826410d0847)]),(85456386536342,[(10,0x310174107a0405009a5015208a8904c2122088500c2)]),(44621626484889,[(7,0x6400a840b30048825c409210970306)]),(30374865978782,[(4,0xa2015022e208d0846)]),(97625418574239,[(2,0x281150309)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(22,0x180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(75871296202245,[(15,0x6800b20038082a8045201a84154108a01448832420b102185034212a061700c3)]),(83084906240268,[(18,0x3400d8804c10660212a00d4805a0854c00a5011210890444808e2405108985064211608410247)]),(33304820856980,[(22,0x38019a00cc4056100301095001a2005011e804f300894054882e4103202b88424410a20510a01842140c26060300c4)]),(98820111387413,[(16,0xe0026100b02098083a403d0802820d40809104c8432410d202589034211e08450148)]),(15087642358678,[(19,0x6802b10178206c0825401e90114207a083d0202804d300694034842a2413104685044108e028500c2)]),(44542665007383,[(10,0x3040b4202a043d01324205108b88414109206150143)]),(106435198396569,[(7,0x6400b020f44059400c820624091083)]),(76622488982042,[(8,0xc804e10028093402789064409604950142)]),(8947578820892,[(6,0x302154402a041d011a2043014a)]),(3986974350750,[(5,0x19003a045d011a084b0246)]),(44848860440991,[(3,0x6083280551025)]),(46260203675937,[(3,0x7001702170240)]),(14542928184483,[(4,0xc800d102642072020)]),(30327321165989,[(3,0x6080a880d0242)]),(64331518882472,[(2,0x304151042)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 160,
finish [(75459908436483,[(22,0x38001a00ac4006082f04155005a402d102a82094045a012c8412410d20298843441322055042881824092e028300ca)]),(14311530108421,[(13,0x1a002c800d4022900d4408a10449016420b20408810c212a061700c3)]),(12873563243400,[(19,0x7001b20058808c0845400a840f40269205c842e4097204a89054422a204504498210c0926029300c3)]),(65850678876428,[(10,0x2900b410a9204482224091202389014420a108b0420)]),(28395166018062,[(14,0x3080f4101a0214c0024817208689054411e108504428214c0c1e04950142)]),(57967598470035,[(12,0xc2025081e8119300b9040c481e209704468211c0c1e028900c6)]),(2070469247765,[(7,0x7001340094807a010480a6108f0448)]),(32782907618198,[(7,0x5081e8101210a90234809610910241)]),(44613034977433,[(2,0x2880b1206)]),(27840257474973,[(2,0x28119240b)]),(868470827423,[(2,0x281011025)]),(55056330318113,[(2,0x280493002)]),(49727300273315,[(3,0x5202688133001)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(21,0x180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(58139800601987,[(15,0x7000320158800c0825100a808b40259404c882624171041821140c2e028900ca)]),(4403040396805,[(17,0x1a002c800d201a84154028920248416408b108a88254281a1095044a821240c2e029500c3)]),(81443958050182,[(18,0x340019005c10352012840b4044a0114a002480b210b904044232208f042a8185c091e028f00c5)]),(98493820832139,[(16,0xc203d20128407410aa041ca0064801220590444480a1097044b821040c16048b00cb)]),(39310599559436,[(12,0xc4025401a821528059084481222405108285064211608410247)]),(14003148036369,[(11,0x5401e82174043920448216211910438504c112e060500c5)]),(46492518987796,[(8,0xe0066202aa00344009105c820621110441)]),(100436737840022,[(8,0xe005e100ea00f408790234212204830142)]),(59386080436503,[(3,0x5021e42030a0a)]),(67758261323166,[(2,0x281171046)]),(92224666850720,[(4,0xa2034810a10870240)]),(66219974689955,[(2,0x288130a0a)]),(71649491949860,[(2,0x28801210a)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(75871296202245,[(17,0x1a002c800e020a900d4408a10550422805124059082c80a620430a06842541112061700c3)]),(54585075970185,[(19,0x7001f20018407c103e021e88154102a04549016420b208a9012c4826211110208504c092a029900c8)]),(30514503391500,[(17,0x1a004c402e083301095006a402d042a4211208990144480a21050a0c8422c1082048f00c9)]),(2526952004753,[(25,0x1a00ac8066402f08158102a803d201e8413410ba043d010e804f280b920448826410b120988464210e0897042681814090e028500c5)]),(107638348423957,[(11,0x7001310098083a02048806421320298423c112208450148)]),(59171186684822,[(10,0x310178104a103d0202804d24039100c80aa204b0a08)]),(103366545547543,[(2,0x310130303)]),(20947769305241,[(6,0x310058107a202d011644150a06)]),(23845930849690,[(6,0x301094108a0244a02e204b044a)]),(80033232529823,[(6,0x38017820ca025500aa50030309)]),(4261053945248,[(2,0x304150443)]),(84911672362275,[(3,0x51026500b0244)]),(64004889088819,[(2,0x288052080)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(89689137663233,[(16,0xc8026080e90194406a0405009a5003240c9101c4812208510298501c21160853014b)]),(101983497848195,[(16,0xe0006200302094402a042d0116804b28099104c80a220831028821140c2e028900ca)]),(81936593756805,[(20,0xd0016400704195008a4035102284154108a0144a016440b210b90204412a20430a06822540c32049900c3)]),(99783736006924,[(12,0xd0025401a900b410a908448122404712028502c211608410147)]),(27805045106957,[(11,0x6200708074206a04244822208b08458222c10a2029500c8)]),(49286421192078,[(7,0x6200f0807404289054210a060f024a)]),(22798166274321,[(12,0xa803d081e821740439204480921413044b821340c0a049300c5)]),(107432192099093,[(3,0x70012108f0448)]),(32782907618198,[(6,0x281012104902344826048300c2)]),(103362955367834,[(2,0x280912109)]),(89069315174813,[(2,0x380050246)]),(92241309928864,[(2,0x380152042)]),(110031878136097,[(2,0x290152401)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(83567877596677,[(18,0x340059001a4035082a805124059082c81022107104a8810c281a1095044a821540c2e029500c3)]),(12922317347084,[(13,0x1a004c402d401a900b410a9084481224047108285064211608410247)]),(6394628715414,[(20,0xc405e100f040d8104a803d081e820f4080a0134900e421520469012c282210910423818240906028500c2)]),(94214675027354,[(11,0x5401690114208a08450122804f280b9040c40960895030c)]),(92162496663965,[(11,0x7000a8119208990104408a1405084182244108a048d0148)]),(92224130078112,[(11,0x7002b10054106a021c9006408510858821c281e08870422)]),(90240668852513,[(6,0x3800b900b904244122048100c7)]),(110750061399203,[(5,0x140899402c10ae029100c2)]),(73724334943014,[(9,0x14404a024ca016404b20248845440ae140d030c)]),(72313184326439,[(2,0x28417104a)]),(30789330967466,[(5,0x14089a020c842e40571046)]),(55208871431340,[(5,0x144018423c0932028f00c0)]),(36052099410349,[(2,0x28807208a)]),(12756766313906,[(3,0x4a01e20870249)]),(31377230681656,[(2,0x288151048)]),(102100243469118,[(2,0x288012102)]),(88124139582143,[(2,0x288192048)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 200, 336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 200, 336] tree336 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN10.H2 := by
  intro m hm
  change m ∈ ([336] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified336

end E19StarGroup77d7cbbf061cN16

namespace E19StarGroup77d7cbbf061cN17

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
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
finish [(61722045470082,[(18,0x38013a008c2066080e9013440aa0244a02e408920248a044411a204d0a0b8223c0c0e028100c7)]),(80270150640261,[(21,0x1a00ac800d201a8419420aa0144a016440b210b9020480a62419102185034142a0895042a818640932029500c3)]),(59101805779212,[(9,0x1a004c402c8422404712028823c211608410147)]),(98723508924685,[(21,0x18801c0845201a88114206a042501228051280292014880a420512078824c40a6140f05088224410a2029100c5)]),(99863816083982,[(13,0x1900cc401e101e810f4042a013c88022819102c8421410a6060f024a)]),(71762940932369,[(6,0x2840f4087902448092280d0302)]),(82054059492243,[(3,0x70012840f0846)]),(50791371342613,[(4,0x90834500a108f050c)]),(81988879201432,[(4,0x9200421220619024c)]),(40888361094554,[(2,0x280910509)]),(73677225071005,[(4,0xe0015101e10830246)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(64600116662787,[(20,0xe0006200f04018100a402d100a82094045a012ca0264413210490144503220831028821140c2e049700ca)]),(48955409867397,[(22,0x340059001c40160832900d440aa0845012a805128059085c81022217102185034142e0a15044a8185c0932029500c3)]),(46595056054540,[(14,0x3400d480aa2035042a804d2408910648422409114068885c409a108b0420)]),(45946985263373,[(14,0x320118403a0424a00a4805220290814442a209110288422c10b2029500c5)]),(38256801520142,[(10,0x3080f408791004809e2817104785054110a04850142)]),(20491474142099,[(4,0xe00250232088d0307)]),(19553920858644,[(8,0xe006502124417202b8882c210a0a0b0309)]),(50791373439765,[(2,0x38009014c)]),(98806260872086,[(7,0x5021e8085240a90234280608470241)]),(75391809438872,[(5,0x1a00892004410a0a13030c)]),(80102567196072,[(2,0x2880d0141)]),(83336371395764,[(2,0x380052048)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(67898637387139,[(20,0xe0006200308158104a4055042a810b4045a012ca0264413202888824410620510502821140c2e028900ca)]),(92930931497866,[(14,0x3800ba003c204d040a81114022940148102220d104288124141a060d024a)]),(59101805779212,[(11,0x7001340094805a0854842240912023890142816108b0420)]),(10762578702605,[(21,0x1c00bd005e200708074806a103504228109280292014880a4205120788854412620530a078224410a2029500c5)]),(71795155284241,[(18,0x32019900bc104d081e82054087a021d0092409120248904c210e0a05044b821340c0a049300c5)]),(64461873447827,[(7,0x64012804922048811c282a108d0146)]),(68383827854101,[(4,0xa0104842622170847)]),(89839346652054,[(4,0xa403c28060a070241)]),(5023071028376,[(6,0x31003402492044842a0619024c)]),(23296173499802,[(2,0x280910a09)]),(75979053928861,[(2,0x248170841)]),(49910071889312,[(5,0x1820aa021c900642090144)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 200, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 200, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN10.H3 := by
  intro m hm
  change m ∈ ([776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified776

end E19StarGroup77d7cbbf061cN17

private theorem E19StarGroup77d7cbbf061cN10.checked : E19StarGroup77d7cbbf061cN1.H2 := E19StarGroup77d7cbbf061cN10.main E19StarGroup77d7cbbf061cN11.checked E19StarGroup77d7cbbf061cN16.checked E19StarGroup77d7cbbf061cN17.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN18

private def H1 : Prop := ∀ m ∈ [592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H2 : Prop := ∀ m ∈ [324], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H3 : Prop := ∀ m ∈ [304], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H4 : Prop := ∀ m ∈ [800, 832], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([592, 324, 304, 800, 832] : List Nat).all (fun m => (([592] : List Nat).contains m || (([324] : List Nat).contains m || (([304] : List Nat).contains m || ([800, 832] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup77d7cbbf061cN1.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([592, 324, 304, 800, 832] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup77d7cbbf061cN18

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN19

private def H1 : Prop := ∀ m ∈ [1284, 1344, 672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 592] ++ [m])

private def H2 : Prop := ∀ m ∈ [772, 1296, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 592] ++ [m])

private def H3 : Prop := ∀ m ∈ [1312, 1288, 776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 592] ++ [m])

private def H4 : Prop := ∀ m ∈ [800, 1282, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 592] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 770, 772, 776, 800, 1184, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat).all (fun m => (([1284, 1344, 672] : List Nat).contains m || (([772, 1296, 1184] : List Nat).contains m || (([1312, 1288, 776] : List Nat).contains m || ([800, 1282, 770] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup77d7cbbf061cN18.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([592] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 200, 592] [672, 770, 772, 776, 800, 1184, 1282, 1284, 1288, 1296, 1312, 1344] [161, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 169, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup77d7cbbf061cN19

namespace E19StarGroup77d7cbbf061cN20

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83779248508161,[(18,0x320098203c083d2032821740269400c880e4103204c8a054481221010a038421411320853014b)]),(46886733495682,[(23,0x700274011840cc101e02329011440aa104d0226811140289802481124043140688834409a141708488223c0c0e028100c8)]),(30524673006468,[(16,0xd0036401b080d8403c084d2032880140219805c880e411712088843c108206110248)]),(100077731882501,[(18,0x340059001c4016020a900d420ca105504228051220c9020450122419108a8810c1112061700c3)]),(30863735794438,[(17,0x1a000c802e042701134206a102d0212500b22069012c502a2203108c8422c1096060d0247)]),(48014934967176,[(13,0x1c006c40460422881540869805ca002240f110a881141086029300c3)]),(30670718513289,[(6,0x3800f90009104c80962041024a)]),(98475921555724,[(6,0x3100941069801480a224050247)]),(27591680080015,[(2,0x284172081)]),(53533189758096,[(4,0xc2014a01241091023)]),(40805305835793,[(2,0x2410b1102)]),(2511550691860,[(5,0x1c00ce000e202a41031084)]),(20759749956373,[(2,0x308054100)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(101371429833985,[(17,0x19004c101d2032808540269400c880e4103204c89024420220530a038422c110a0853014b)]),(64478919540098,[(18,0x38013a008c2065202e84134089a0244c01240892021888344222208d10268505c10a206070140)]),(108873816516101,[(20,0xd002e400710058402a4035082a82114083a01448832410720408885c422a2095102185034112a061700c3)]),(100791493100424,[(11,0x7001b10118108a103d021a500112078882c1086029300c3)]),(54495456444684,[(15,0x70013400d8804c20252016821530029404480a22405110b8844c2116088f0247)]),(11315558330637,[(8,0xa10350422600528028824c1116085900c8)]),(23417138569489,[(10,0x320178209a104ca02e410b0843821240c0a049300c3)]),(67760409084819,[(2,0x281110846)]),(94218099364758,[(3,0x50202804d0241)]),(1483926226072,[(2,0x280493008)]),(29191520190617,[(2,0x2404100c3)]),(22196661829018,[(2,0x2204b024a)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(22,0x180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82064663133570,[(20,0xe004e802308198203a804d102a82134089a024500a6600920449010c501a240d10468423c111e06070140)]),(71335666091395,[(21,0x1c000c40060412a00b4805a20550412808b40259804c821a4053120c8826440b2205504288185c0c2a028900ca)]),(29944850848644,[(10,0x308075003a406510028059300790454441e08410248)]),(64889064826373,[(19,0x6800b20038802a40350822600320408a054442e2215108a8825440861095044a821540c2e029500c3)]),(12830428660616,[(11,0x6082288154207a0434822e405714028882c408a084300c3)]),(67625001491338,[(8,0xe002e800f101341058a02442122049024a)]),(19516571693324,[(6,0x2405110828422c111e084d0247)]),(27089496742414,[(7,0x640328085208688824210a0885024a)]),(44778726110102,[(4,0xc201d0202048300c2)]),(49525538039961,[(4,0xa202d00962115014b)]),(11689856817436,[(2,0x2808d1082)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(21,0x180180180180000000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN19.H1 := by
  intro m hm
  change m ∈ ([1284, 1344, 672] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1284
  · exact verified1344
  · exact verified672

end E19StarGroup77d7cbbf061cN20

namespace E19StarGroup77d7cbbf061cN21

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92760022501889,[(21,0x19007c2056080f020f480ca2035021a808540269400c880e4103120488824420220530a038421411320853014b)]),(45237466054018,[(21,0x1c009d004610330407808ca804d102a84134089a0244880e4043140688834420a204d0a0b8223c0c0e04870140)]),(56912884964228,[(13,0x18109a803d400e90194208a0164a00a4117084382204108206110248)]),(30422748922760,[(21,0x1c006d0056400b10118108c0455102a840f408694004822a405514018903c441620450a008220c1086029300c9)]),(57058997055625,[(9,0x19000c103e021e900522099012c5006049500c8)]),(36903270400268,[(17,0x1a006c4026083301095006a402d042a5011208990144480a20470a0c8422c111e048f00c9)]),(94878413205773,[(6,0x310038403a0845011a440500c8)]),(2526458011921,[(9,0x1a00ac8066402e82174043a0124109a060500c3)]),(112019214865173,[(6,0x380098804a0804500a21070847)]),(97570318193558,[(3,0x6202e804d1409)]),(99510872810647,[(2,0x3100b030a)]),(22196663408026,[(2,0x301094027)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64478877603202,[(19,0x700274011840cc101d102a84134089a0244c012408920248a034411a204d0a0b8223c0c0e028100c7)]),(73942487440388,[(21,0x19007a4065200e88014045a021d00b28047300b91044880e411714008843c410e204f10238421c108606130145)]),(108856645035525,[(12,0xd00164006900d402891064810221150a0684254112a085500c3)]),(100791493100424,[(14,0x310118108a200d081e810d280090254500a240f108a881141086029300c3)]),(10171393939724,[(12,0xd00362012900b44069011c501a240510828422c111e08470247)]),(76148596923537,[(8,0xa104d010e501720858821c282608970302)]),(85352595129235,[(10,0x380094207a04650092501522049040c482e108d0446)]),(94252459103126,[(7,0x7002f08074080a012ca02a41150241)]),(80648757130392,[(3,0x6402e6011024c)]),(13400568806810,[(2,0x2204b024a)]),(82058584097052,[(2,0x2808d1205)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46880827915650,[(19,0x700274011880cc2066080ea013440aa084d012260092204902248086280d120688234111e06070140)]),(37215407964675,[(19,0x700031001820ba20150116804b30099404c8826408320288a064410620550441821140c2e049700ca)]),(3546102797188,[(15,0x6100f02135007a801d10328059280b9101c822e240f1107821040c22049100c3)]),(47297552491141,[(12,0xd001640068215404a9042c810222171021822540932029500c3)]),(30422614705032,[(16,0xe0036400a8815408694004882e4117204a9015c500a240f110588114212608430149)]),(80883735511308,[(8,0xd0035401a8215402398014a022108b030b)]),(111202136005134,[(4,0xa080c821a208f0429)]),(37715090457745,[(13,0x1840aa085d010e501120439014442321087044b821340c0a028500c3)]),(37489712740884,[(6,0x2880140239105c421204850142)]),(79963098198934,[(2,0x281010241)]),(11549858702487,[(4,0xa043cc0020899030a)]),(80986709434660,[(2,0x281051048)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(21,0x180180180180000000000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN19.H2 := by
  intro m hm
  change m ∈ ([772, 1296, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified772
  · exact verified1296
  · exact verified1184

end E19StarGroup77d7cbbf061cN21

namespace E19StarGroup77d7cbbf061cN22

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74983155485953,[(19,0x640130407480ca2055042e808540269400c880e4103204c8a054420220530a038421411320853014b)]),(38090639424898,[(16,0xe004e80230819440aa044d011e408920218a034441a208d10268501c111e06070140)]),(47306214253189,[(24,0xd001640071005820ca4035102a82114083a0144a016410720408a054442e2215104a8810c281a1095044a8185c0932029500c3)]),(54495723827468,[(10,0x2900b410aa011cc00a22170a0c8422c111e084d0247)]),(23412456070542,[(12,0xc203d0406810f300091004809e210d1047842140c1e04950142)]),(11307592038932,[(8,0xe00651002808f30089105c442210850242)]),(47113675477781,[(2,0x290012029)]),(23883714401174,[(3,0x5020208470304)]),(46735170315415,[(5,0x130009100c8086084900c2)]),(2802838536345,[(5,0x1c005c083c412e085500c3)]),(66177126940058,[(2,0x3080100ca)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64478919546242,[(18,0x38013a008c2066080e88154203a0244c012408920218a0344402208d10268505c111e06070140)]),(63277227573763,[(20,0xe0006200304174402a08250116804b30099104c821a4051140c8820c40a2140704228185c092e028300ca)]),(74440692636548,[(16,0xc8036100e90194803a200500b2601722089101c822e208710238421c108206130248)]),(50599175594629,[(17,0x1a002c800e200a900d420aa084500a2500b22059020450062217104a822540c2e049900c3)]),(65607122944904,[(10,0x320058108a2054a00240951105881141086029300c3)]),(10517138800908,[(14,0x3400d4805a2005041a501120889024480a2280d1202888342116088f0420)]),(710208166414,[(7,0x50806808520868905440b210850142)]),(14417026756881,[(2,0x284130426)]),(32576036242323,[(6,0x380098405a0124482e108d00c8)]),(94252395666326,[(2,0x290110142)]),(66177126946202,[(2,0x28091280b)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92747137600769,[(19,0x6401304078107a4065101a810d4042a0134a006440720428902440a6140708428226410a6029700c2)]),(1257000942978,[(19,0x700274011840ca804d102a84134089a0244a02e408920218a034441a208d10268505c111e06070140)]),(50306453439875,[(13,0x1c000c40052016804b2209901445032241710418220c108a028900ca)]),(82490648732293,[(17,0x1a002c800e200a900d420aa084500a2500b220590204442e20430a068225410aa049900c3)]),(39218841256840,[(7,0x7001a88154207a0434500a08430249)]),(98475918469388,[(6,0x340095006a085480a224050845)]),(44682085440014,[(7,0x6101e8403140b88824210a060f024a)]),(22661217005841,[(10,0x308154807a085d009240491406821340c0a048700c5)]),(108514525942549,[(2,0x380090847)]),(88176006063514,[(2,0x2a00b024a)]),(99650787035420,[(4,0xa8034880a085700c3)]),(10631428383012,[(2,0x282051048)])] [(0,[(23,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN19.H3 := by
  intro m hm
  change m ∈ ([1312, 1288, 776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1312
  · exact verified1288
  · exact verified776

end E19StarGroup77d7cbbf061cN22

namespace E19StarGroup77d7cbbf061cN23

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(77353974811905,[(16,0xc8026080e90194406a0435010a804d28019040c502a210110298501c210a0853014b)]),(80421837094274,[(17,0x1c009d0046103288154089a024481124043140688834420a208d10268501c111e06070140)]),(21728715772804,[(17,0x1a006c8036100ea00f5003a20050832805928039045c810e210f0843821040c2204910143)]),(85784104838661,[(18,0x340059001c4015082a821140289402c820e4081140a8885c422a2095102185034112a061700c3)]),(109587585434504,[(15,0x7001b10118208c0845102a840f40868a0144416204504498210c0926029300c3)]),(58846087814026,[(2,0x28205024a)]),(10515256619276,[(10,0x2a00d4805a0854812222170a0c8422c111e084d0247)]),(93029961195793,[(8,0xc2055201e8413410b901240c0a048700c5)]),(6291524334486,[(3,0x7002e404b0848)]),(92565407585690,[(2,0x2a00b2027)]),(109170284931487,[(2,0x2a00b00c2)]),(101785540925729,[(3,0x5202a2091042c)]),(29353224444196,[(2,0x284051048)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4614436474113,[(18,0x320098203a4065042e808530019400c8202409920218a054481221090a038421411320853014b)]),(64478919540098,[(17,0x1c009d0046103288154209a04150122600920449010c501a220d10468505c111e06070140)]),(2820285674886,[(19,0x68003200b8206c084d1012840b4104a0224a002440d20808a054442e21190a068422c0c2e048f00c5)]),(100789999950728,[(14,0x3800d9002c4045102a840f408698014882e240f11058824c1086029300c3)]),(6684465695115,[(13,0x1c007c203d2012840740839800ca0064043084b8225c109a060b0245)]),(10514991333644,[(6,0x31009480590244441a088f0247)]),(5824951476497,[(2,0x2900f00c3)]),(41372130018195,[(8,0xc202d0432501522049040c411a088d00c8)]),(107638366769941,[(2,0x290012209)]),(55530305987735,[(2,0x2404300c2)]),(82058600995100,[(2,0x2900d1044)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(57389488164097,[(16,0xc8026080f020f480ca0214880e4119204c8a054481221010a038421410a6029700cc)]),(80413919296898,[(19,0x700274011900cc2065202688154209a084d0226809120448a034441a210510468505c111e06070140)]),(10877980640643,[(16,0xe00062002880540259104c821a2417110a88264280e10830441821140c2e028300ca)]),(21173319668612,[(16,0xc201d401ea007480ca200500b24407208b8a03c441e210f0a02821040c22049100c3)]),(3320708638213,[(8,0xd0015082a82114028910648116084900c3)]),(83642980251014,[(17,0x1a000c802d1012840b4104a0225008a500120808a054440621190445821540c2e048f00c5)]),(48014665843592,[(7,0x5021a5001220b8903c412608430149)]),(6619268717450,[(3,0x700168111024a)]),(85849302894987,[(10,0x340035003a101d040e810728019025c480a1097044b)]),(49791053871124,[(4,0xc20654006028500c4)]),(812890731414,[(2,0x310170241)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 592, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 592, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 592, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN19.H4 := by
  intro m hm
  change m ∈ ([800, 1282, 770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified800
  · exact verified1282
  · exact verified770

end E19StarGroup77d7cbbf061cN23

private theorem E19StarGroup77d7cbbf061cN19.checked : E19StarGroup77d7cbbf061cN18.H1 := E19StarGroup77d7cbbf061cN19.main E19StarGroup77d7cbbf061cN20.checked E19StarGroup77d7cbbf061cN21.checked E19StarGroup77d7cbbf061cN22.checked E19StarGroup77d7cbbf061cN23.checked

namespace E19StarGroup77d7cbbf061cN24

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree324 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 15,
skip 64,
skip 111,
finish [(5519731893765,[(17,0x1a002c800e200b01055008a4035102284154108a0144a01a408b110b8810c281a0a1700c3)]),(99390170083465,[(19,0x64003080f8207c083e021e90054402a0445010a60012405904548116404910208280c092a029900c8)]),(66542651378570,[(23,0x7001740078106a80152016880b4102a044501168085402298024a00a410720409015c440a210910228500c141a04950142)]),(9621369723148,[(18,0x3400d8804c10660412a00d4805a085490024091202389014442e210510238502c211608470247)]),(10209579086861,[(18,0x380178801c201d401a840d4108a0234c0265011120989044442621090a078422c140e0859014a)]),(32208959613454,[(8,0xc806620170107208689064210a085700c6)]),(55302439166225,[(10,0x304134407a103d021e804f280b92044821610870426)]),(4233655096085,[(8,0xe0026201308054080a0104900a240d014c)]),(103033650811798,[(3,0x60412840f2025)]),(36422128734756,[(2,0x3800500c9)]),(57210065936681,[(2,0x2880d1203)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 309,
finish [(70585104256257,[(17,0x19004c101e041e90194042a0134a00644072081902644812210910298501c21160853014b)]),(49085756751234,[(19,0x700274011840cc101e023288154209a044d0122600920449010c441a211110268505c10a206070140)]),(38771010214788,[(20,0xd0036100f040d8109a803d400e90194400a0164c01e4407208b89044441e210f0842821040c2204910149)]),(58296290027013,[(17,0x1a002c800e200b01055008a4035102284154108a014488324081110b8810c281a061700c3)]),(64205823160457,[(12,0xe003e4003040f8087a40150222600122099012c4082049500c8)]),(27007665750284,[(13,0x18804c10660212a00d410a98014a022405112028885c4226108b0247)]),(90487347863825,[(9,0x14407a104d042e501720858421c109a060500c3)]),(90479425501332,[(10,0x38019880ac2005011e441720818904c210a08470142)]),(47972662743829,[(2,0x308054100)]),(99750014620566,[(10,0x38017880bc201e0412840f40809405480aa24130842)]),(81961130535065,[(4,0xc2016041e240d00c3)]),(59692261648799,[(2,0x34019404a)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 160,
finish [(89751414374915,[(19,0x700031001820bc0855102a82094045a012cc0264209208690144441220550502821140c12049700c6)]),(14311530112517,[(14,0x340059001c4016020aa0114806a204508224081110b8810c142e061700c3)]),(2553715273865,[(17,0x1c007c8006101f040f8087a4015100a811140429200c8116404910208280c092a029900c8)]),(97861791062666,[(18,0x340078407c104e041b01054805a202d0816820b40859801c841a408111068842440920615024a)]),(62552144025868,[(18,0x3400d8804c10660212a00d4805a08549022411120489011c480a221710828811c21160841030b)]),(28360806799886,[(13,0x1900cc402e101e8203404298004821a241910878421410ae028500c6)]),(55783605767059,[(8,0xc4025081e811920218903c422e0a010142)]),(56950763208852,[(11,0x7003308015001a2005021e2411108484214140608470249)]),(4232985051925,[(11,0x6801308058083a800501028041210989034420e1091014c)]),(47080853746582,[(8,0xc805e0412840f40269201c842a24130848)]),(93777122011551,[(2,0x302135005)]),(112496377281952,[(2,0x2804d2042)]),(56705597694241,[(3,0x508164109042c)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 357,
finish [(99234718778755,[(16,0xe0006200302094402a042d0116804b28099104c80a22051084382814108a061700c6)]),(83040404546181,[(24,0xd001640071005820cc04154022900d4408a10550422805128059102c842e4081110b8810c281a0a17050a821540932029500c3)]),(29021450547337,[(20,0xe003e4003080f8207c043d200a88054088a02149016420b20459012c482620410a098280c092a029900c8)]),(97584712751372,[(11,0x68013100b820cc0425401a821521089011c480a108b0420)]),(27802895004685,[(12,0xd0016100ea00d4206a08450212808d280891014442a0847014a)]),(45953395497486,[(6,0x32019840bc203c441210850307)]),(20118067065105,[(10,0x340154207a085d009e5017240890244482610870302)]),(109546526049045,[(6,0x380098402a80050082480d110b)]),(32664797582230,[(9,0x1880bc0825201e840f240a90234482614030241)]),(49535071629465,[(2,0x3020f5004)]),(91276917432858,[(2,0x240531102)]),(74398229641631,[(2,0x284152021)]),(94612133461408,[(2,0x3010b0302)]),(13925131491620,[(2,0x2a005030a)]),(108864991431594,[(2,0x290030300)])] [(0,[(25,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(23111917938181,[(18,0x3400b9001c4016020aa0114806a2045082a821140289403481024053102185034142e061700c3)]),(71627501482121,[(18,0x320018407c103e041f010f4802a2055040a81112405904548116404b10208280c092a029900c8)]),(88786472245516,[(17,0x1a004c402e083301095006a402c90024091202389014420a20470a058422c141a08470147)]),(27801765131277,[(20,0xe005e800b20178801c201e042ea00d4806a10350422808d2808910144822210910298503c21160859014a)]),(81690716004625,[(16,0xd00560826a00f4209a043d010e804f280b9204482160a0d0426818140926028700c5)]),(21776591894676,[(16,0xe0066202b08018084a2005009e441720819011c4826210908428280c0c06049300c4)]),(3992203924245,[(7,0x7001301074106a0204900a40531201)]),(103583272407958,[(11,0x7002f10178104a0405009a4403208090234482614030842)]),(97532938619289,[(2,0x250031204)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(84684569093637,[(18,0x340059001c4016020aa0114806a2045082a8211402890204442e2107102185034142e061700c3)]),(41940695920777,[(20,0xe003e4003080f8207c043d200a8805408aa02149016420b208a9022c8096211110208280c0c32049500c8)]),(10723294157068,[(16,0xd0026201704198084a803520168215210890244808e221710828502c21160a0d0420)]),(93169058693393,[(18,0x320178209a803d081e82174043a0124a022480d208590124440a21190843828341092060500c5)]),(4233929818901,[(18,0x38009a004c4026100b01074800a083501028041210990434442e2107102b8503421220845014c)]),(6276518810518,[(17,0x1a00ac405e100f02094807a103d0202804d240390454811a404b11048500c210a08470241)]),(90513229222301,[(13,0x18105a803d101e840f4107a0464902e40411083881142106048d0148)]),(84981028989343,[(12,0xe005e40330819820cc084e0202a00b408a9403c4096029300c2)]),(94904191237536,[(2,0x302154043)]),(93089968560420,[(3,0x51002500f0248)]),(4433491204393,[(2,0x284072108)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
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
skip 383,
skip 383,
skip 383,
skip 383,
skip 383,
skip 399,
skip 448,
skip 495,
skip 1829,
skip 544,
skip 1861,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified324 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 324] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 324]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 200, 324]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 200, 324] tree324 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN18.H2 := by
  intro m hm
  change m ∈ ([324] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified324

end E19StarGroup77d7cbbf061cN24

namespace E19StarGroup77d7cbbf061cN25

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree304 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(38347649160579,[(10,0x308018100a20150116601328099104c821a405100ca)]),(26393272952325,[(6,0x34005900190204281a0a1500c3)]),(68384571141510,[(2,0x25001050b)]),(54551101115274,[(4,0xe002d022240812023)]),(83428234172684,[(3,0x5401a82152088)]),(92229215814421,[(2,0x284012086)]),(21841077867414,[(2,0x241150503)]),(52830922158233,[(2,0x2420300c3)]),(109753872466333,[(2,0x240530502)]),(66051413041441,[(2,0x3041700c7)]),(83840877597479,[(2,0x2480f00c5)])] [(0,[(21,0x8000000203000000000008008008008008008000000000000000000000000)]),(33,[]),(100,[]),(100,[]),(0,[(22,0x8180064180064180008008008008008008064000064000000000064021000021)]),(33,[]),(198,[]),(33,[]),(33,[]),(0,[(14,0x180021021064064021180021021064064021000000)]),(0,[(14,0x21021064064021180021021064064021000008)]),(0,[(13,0x18018018018018018000008b000000000008008)]),(33,[]),(100,[]),(100,[]),(33,[]),(33,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(384,[]),(33,[]),(100,[]),(100,[]),(33,[]),(33,[]),(384,[]),(8,[])],
finish [(85784373299850,[(21,0x1a003c203e041b01055002a402d1016840b4102a042cc012500522039081c820e408110848811428060a0d024a)]),(13059489995020,[(14,0x3400d8804c10660412a00d2408910448422411120489011c420a140b0420)]),(27845275982350,[(10,0x320198803c203cc002440120868816410a6049500c6)]),(35444655767825,[(12,0xd0056402b04134207a021ca0224811202882834109a049300c5)]),(61908767062164,[(11,0x7003310158400c04251002441720819011c28060a0300c4)]),(35570011317013,[(2,0x301070422)]),(40484639850909,[(4,0xe0016023248172049)]),(94189438931359,[(2,0x281152021)]),(40793634030755,[(3,0x60416420100c2)])] [(0,[(23,0x8000000000000000000008008008008008008000000000000000000000000000000)]),(33,[]),(0,[(23,0x8000000000000000000008008008008008008000000000000000000000000000000)]),(0,[(22,0x8000000000000000000008008008008008008000000000000000000000000021)]),(0,[(22,0x8000000000000000008008008008008008000000000000000000000021000021)]),(33,[]),(0,[(20,0x8000021000021000008008008008008008021000021000000000021021)]),(33,[]),(33,[]),(0,[(14,0x21021000000021000021021000000021000000)]),(0,[(14,0x21021000000021000021021000000021000008)]),(0,[(13,0x8008)]),(33,[]),(0,[(13,0x8008008008)]),(0,[(13,0x29008008008008008)]),(33,[]),(33,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(8,[]),(0,[]),(33,[]),(0,[]),(0,[]),(33,[]),(33,[]),(0,[]),(8,[])],
skip 15,
skip 32,
skip 111,
finish [(50172785081730,[(20,0xe004e802308198203a804d202688154209a044d012280533004908048112280d104688134142a088f0140)]),(8807804147075,[(18,0x380018803c0825401688054205a022cc02650132209904345032210d104c8816440aa028300ca)]),(105835714876292,[(16,0xd0036100f040d5003a40651002600f22039084c822e280f1087850141116048b00c3)]),(50823843939208,[(15,0x7001b20058808c2045021a804d28009103c812e4095108a881242802049300c3)]),(41792633899914,[(10,0x282054022940148222408110848821428060a0d024a)]),(91880671090956,[(11,0x6801b10095006a1065042a60052208908448222108b0447)]),(18843024497166,[(10,0x320194401a080d010a2819104788164282a1085044b)]),(9112747361425,[(7,0x6402a8217280882834112e028500c3)]),(70681774635028,[(2,0x244170505)]),(83276690633622,[(6,0x2810140268500c21220a070142)]),(92916665795736,[(2,0x2210f0842)]),(105607077703833,[(2,0x3800b084a)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(6202655030658,[(21,0x1c009d004610330407808ca804d202688154089a024d0122805330049101c8086280d104688134280e0a150243)]),(61854243142660,[(20,0xd0036401f08078206c084d401ea007480ca206508228059300b91044880e41171027842141082048b00c3)]),(6843378828168,[(26,0x3800d9002c4046042301154806a2055081e810d402698054881e4217210a9045480aa2805108a882544092140105058210c0926029500c3)]),(54027396618766,[(15,0x6403310078407a080d010a60012200908245032208f102c85054210a0853024a)]),(327392009361,[(17,0x1a00ac8056082b02054209a085d010e5017208588464410e1087050682124090e028500c5)]),(105889232173204,[(13,0x1c00cc4056100301095001a2005009e501520238a0444212204700c4)]),(26962424504599,[(7,0x6022e820f40879800480861093014c)]),(79218798637209,[(7,0x70016a00940859406484061095014a)]),(74973221409306,[(2,0x308010142)]),(21792942213533,[(4,0xc1055101e420b0148)]),(66352966841000,[(2,0x282192804)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(26599270960385,[(19,0x6401304078107a4065010a804d28019106482064099202c8a05440a6108b044c8214c090a029700cc)]),(49083608219010,[(17,0x1c009d004610329013440aa044d012280533004902248086280d104688134280e088f0140)]),(65146405821316,[(16,0xd0036201b08075007a801d10028419402c9805c880e411714008843c210e088b0245)]),(68347310146440,[(17,0x1c006c4045201a88154207a0835021a5001204b90254500a2115102a850041086029300c3)]),(76988011842442,[(12,0xe002d2016820b4102a0444c012440720838821428060857024a)]),(30306199576844,[(7,0x5401a82152048901442832108b0447)]),(85567728917517,[(5,0x1420694044808a21111049)]),(26715134714129,[(3,0x6802a601900c5)]),(100849524159382,[(7,0x7002f080740809100c80aa109100c2)]),(44034426548377,[(5,0x150049406410aa029500c3)]),(59005066842527,[(2,0x280951080)])] [(0,[(21,0x0)]),(0,[(23,0x180000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 32,
finish [(73534689346947,[(19,0x7000320018800c10060412900b440aa08250116804b300990824821a405310868826440b2085100ca)]),(15639387964296,[(20,0xe0036400b10115002a4035102a840f4086a0134902e4217208b9025c812a405710248282c1086049300c3)]),(103359111039882,[(10,0x340074105a0444c012410720408a02442120a0d024a)]),(66254405835020,[(7,0x6801aa00d4805a0854808e21050447)]),(31659203271182,[(10,0x320198407a080d010a6001240b90434503208850242)]),(55680124421011,[(6,0x3080b4207a04648406088d00c6)]),(2618077578005,[(3,0x5008240531406)]),(48180365374358,[(3,0x6802a280d00c2)]),(44034422354073,[(3,0x70016804b044a)]),(39788846175642,[(2,0x280910509)]),(88627363587506,[(2,0x28405140a)])] [(0,[(21,0x0)]),(33,[]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180180000000000000000000000000000000000000021)]),(0,[(19,0x1a1180180180000000000000000000000000000000000021)]),(0,[(20,0x180180180180180180000000000000000000000000000000000021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(16,0x180180021180021180021000021000000000021000000000)]),(0,[(14,0x180021021180180021180021021000000021000000)]),(0,[(14,0x21021180180021180021021000000021000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(33,[]),(0,[(13,0x180180180180180180000000000000000000000)]),(33,[]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(33,[]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
skip 32,
skip 32,
skip 32,
finish [(33197298156424,[(20,0xe0036400b10118108a8035102a840f402694004881e4217204b90254422a20490a008282c1086049300c3)]),(76988011842442,[(13,0x1a003c204d4016900b4102a0445008a440720839020428060a0d024a)]),(36641369004558,[(9,0x19003a080d010a500b220090434411e08850429)]),(26715715410193,[(13,0x1a00ac104d101e82174043a012482164049108c82834112e048700c5)]),(109787041923861,[(6,0x290014200904348096140d0422)]),(92565407454618,[(2,0x280910a09)]),(46528469223837,[(6,0x380055007a103d023208910420)]),(76597252886943,[(2,0x281152021)]),(58523259079843,[(4,0xa40548402089100c2)]),(27669026806052,[(2,0x214030444)]),(48656505508647,[(2,0x3080500c5)])] [(0,[(21,0x0)]),(33,[]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180180000000000000000000000000000000000000000000021)]),(0,[(21,0x1a1180180180000000000000000000000000000000000000021000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000021021000021)]),(33,[]),(0,[(19,0x180180021180021180021000021000000000021000000000021021021)]),(33,[]),(33,[]),(33,[]),(0,[(14,0x180021021180180021180021021000000021000000)]),(0,[(14,0x21021180180021180021021000000021000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(33,[]),(0,[(13,0x180180180180180180000000000000000000000)]),(33,[]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(33,[]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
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
skip 383,
skip 32,
skip 383,
skip 383,
skip 32,
skip 383,
skip 383,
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
private theorem verified304 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 304] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 304]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 200, 304]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 200, 304] tree304 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN18.H3 := by
  intro m hm
  change m ∈ ([304] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified304

end E19StarGroup77d7cbbf061cN25

namespace E19StarGroup77d7cbbf061cN26

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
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
skip 7,
skip 7,
finish [(53466743675148,[(15,0x6801b20094805a1065042a481121089044481224047110b884142816108b0420)]),(37150405800205,[(19,0x7002f20118801c201d201a840d410894014900a4205110a8824c412220530a018422c11220859014a)]),(63922183439251,[(18,0x380099005c4056101684194088a012484064111108888234408e141504468183c091a028900c6)]),(19997640189338,[(16,0xd000d202284114108a04250122804f280b9040c8106209510258504c1426029500ca)]),(75979059892637,[(9,0x14107a0464902e404111038420c108a048d0148)]),(49892892032416,[(14,0x380154106a021d009a480320428841428020a1304438214c108a06050240)]),(94020241645857,[(10,0x302174023940549032220910828424410b2048100c7)]),(81545096599844,[(9,0x1a007c101ca01e408f0848828541112061500c9)]),(26423725332777,[(13,0x18203a401501324211202b8884c41320a0f044c8184c0932029900cc)]),(38716197020844,[(2,0x34009024c)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 200, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 200, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree832 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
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
skip 7,
skip 7,
skip 7,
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
private theorem verified832 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 832] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 832]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 200, 832]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 200, 832] tree832 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN18.H4 := by
  intro m hm
  change m ∈ ([800, 832] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified800
  · exact verified832

end E19StarGroup77d7cbbf061cN26

private theorem E19StarGroup77d7cbbf061cN18.checked : E19StarGroup77d7cbbf061cN1.H3 := E19StarGroup77d7cbbf061cN18.main E19StarGroup77d7cbbf061cN19.checked E19StarGroup77d7cbbf061cN24.checked E19StarGroup77d7cbbf061cN25.checked E19StarGroup77d7cbbf061cN26.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN27

private def H1 : Prop := ∀ m ∈ [578], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H2 : Prop := ∀ m ∈ [672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H3 : Prop := ∀ m ∈ [770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

private def H4 : Prop := ∀ m ∈ [322], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 200] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([578, 672, 770, 322] : List Nat).all (fun m => (([578] : List Nat).contains m || (([672] : List Nat).contains m || (([770] : List Nat).contains m || ([322] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup77d7cbbf061cN1.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([578, 672, 770, 322] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup77d7cbbf061cN27

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN28

private def H1 : Prop := ∀ m ∈ [1284, 776, 672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 578] ++ [m])

private def H2 : Prop := ∀ m ∈ [1296, 1288, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 578] ++ [m])

private def H3 : Prop := ∀ m ∈ [1312, 1344, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 578] ++ [m])

private def H4 : Prop := ∀ m ∈ [784, 800, 1104], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 578] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 776, 784, 800, 1104, 1184, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat).all (fun m => (([1284, 776, 672] : List Nat).contains m || (([1296, 1288, 1184] : List Nat).contains m || (([1312, 1344, 1282] : List Nat).contains m || ([784, 800, 1104] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup77d7cbbf061cN27.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([578] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 200, 578] [672, 776, 784, 800, 1104, 1184, 1282, 1284, 1288, 1296, 1312, 1344] [161, 0, 342, 0, 0, 0, 8, 8, 8, 8, 210, 0, 169, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup77d7cbbf061cN28

namespace E19StarGroup77d7cbbf061cN29

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46874388610434,[(23,0x700274011840cc101e02329011440aa044500a26009210090224501a2407110688134282e1091050a8223c0c22028100c8)]),(80127883580803,[(17,0x1c000c401e100302098080a402d100a804b28099104c821a2419102a8421c0c2e028300ca)]),(33267947574148,[(18,0x3400d8403c1036042690194400a010cc01e440721099045c501e220f1087850140c2204910149)]),(29214468352774,[(20,0xd0006401702138089a103508168109402294044842e2815110188464281a108b050b8223c0c2e048f014b)]),(99764996277128,[(19,0x7001b20058408c0455201a88154207a082d021a50012207902545006240f1022850041106049300c3)]),(26749413601417,[(2,0x244130501)]),(19813693991306,[(10,0x3800b8106a102d041a600720839020442120a0d0447)]),(102326301071628,[(14,0x3400d8804c106508328215410698014a022421120488a034441a108b0506)]),(56831722445968,[(2,0x3400900c1)]),(35857500358161,[(2,0x320172085)]),(19678644503317,[(3,0x620128107108b)]),(101951142900630,[(3,0x6202e08850241)]),(36849390592279,[(2,0x3200b0849)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2893923499394,[(18,0x38013a008c2066080e881540489405c8112280d120388834411a204d0a0b82854111e06110140)]),(100883986220419,[(19,0x7000310018400c0825100a810b4045a012ca026441320418a0644106205105028220c0c2e028900ca)]),(24242073803652,[(18,0x3400d8403c1035401ea007480ca2004880e421320458a03c4822220f102185014210e049100c5)]),(85234324907525,[(15,0x64006900d420aa084500a2441920408a054442e2095102185034112a061700c3)]),(28869841355783,[(9,0x1c004c8066200a841140499105c842e10810244)]),(37024112968584,[(11,0x7001a840f4086a0134a002420b14028903c441614010249)]),(26822428036105,[(5,0x19000a401484162097014c)]),(46190680429450,[(6,0x2840b410289054410a0a0d024a)]),(102326163675404,[(7,0x5401a8419410a940448422108b0447)]),(92132915157261,[(2,0x2840d014a)]),(3061675472916,[(2,0x2a0030309)]),(106316710445845,[(4,0xa40050082108f050c)]),(31599644128150,[(2,0x281010848)]),(67086019305751,[(2,0x21093030a)]),(92367839125658,[(3,0x540160a13014a)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47980339543426,[(18,0x38013a008c2066080ea0134809a205501226009210090224501a240d10468423c142a06070140)]),(36151696654851,[(23,0x7000340158800c2006082ea00b4805a20550412808b40259804c842a410d120c8826440b22055030b81854092e028300ca)]),(86020078080900,[(7,0x520328801208a9021c441e10870248)]),(62140285920773,[(20,0xd0016400710054806a10448102281512018885c442a2115104a88154212a0a17050a822540c2e029500c3)]),(110783594439687,[(8,0xa104502266009210b89044210204890140)]),(11803931444104,[(14,0x32005440aa103d021a804d210b9045c812a28051105881140c1e049300c3)]),(35539064097801,[(3,0x502220a19024a)]),(98961082882954,[(5,0x141059083481022109024a)]),(67156290246924,[(6,0x2a00d410a980148222108b0447)]),(27639252261390,[(8,0xa080d010a4209140c8882440b21085044b)]),(3439767389075,[(4,0xa2064422e108d0144)]),(57487635167252,[(5,0x1c00ca023d009e21090441)]),(89988458007317,[(2,0x2410d050c)]),(49176797787030,[(6,0x302094080a01342122088500c2)]),(50625083408537,[(4,0xa042d008220970507)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN28.H1 := by
  intro m hm
  change m ∈ ([1284, 776, 672] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1284
  · exact verified776
  · exact verified672

end E19StarGroup77d7cbbf061cN29

namespace E19StarGroup77d7cbbf061cN30

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65015751660930,[(20,0xe004e802308198203a2055082681134048a014cc012420120448a044480e208d0a0b8223c0c22028100c7)]),(33261505123204,[(19,0x6801b08078109a40651002808b30079101c84264117140089044421e14050843818440922028b00c3)]),(64580624188296,[(19,0x7001b20054806a200d021a804d300b94004881e4217204b90254500a21151022850041406049300c3)]),(44414610410505,[(2,0x32001014c)]),(72589696904074,[(9,0x14805a102d008a5005208888424410a0a0d0306)]),(58345835960588,[(8,0xc402508325011220c89014411e108b0147)]),(102061770662925,[(4,0xa0424481e108b0503)]),(71200794598545,[(12,0xc8065201e841340439405c82162119102c82834112e06050142)]),(84253083501459,[(10,0x380099004c405500925015220488124211a088d00c8)]),(74632883453344,[(2,0x310050240)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29282202566018,[(18,0x38013a008c2066080e881540479802484024089140688804411a204d0a0b82854111e06110140)]),(65456923316739,[(20,0xe0006200f0801820ba20150412808b40259804ca02644132104904345032208310288185c092e028300ca)]),(33267525522308,[(14,0x3200d480ca20050822600f22039084c822e280f12088883c280a06110248)]),(45655742685829,[(18,0x340059001c4015201a84154108a0144a016440b204089064442e0a17050a822540932029500c3)]),(28322237242375,[(12,0xe0026802e90054409a104501266009220b8904440aa10810140)]),(73376717210504,[(3,0x5009a140100c3)]),(63793603881866,[(5,0x14805a102c822220850506)]),(14365236599052,[(9,0x1420ca0835009a42112088888342832108b0447)]),(1251367459342,[(4,0xc8064502e10850307)]),(93172211391382,[(2,0x3020900c2)]),(5582800559256,[(2,0x210910509)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47148592807298,[(19,0x7002740118203a804d102a81134048a014c8402408914068901c441a208d102682854111e06110140)]),(36113075507715,[(22,0x380018803c2006082ea00b4402a022d0096601328099104c84122819120c8846441322059102a8185c092e028300ca)]),(6844637680516,[(11,0x6801b021350039405c880e411712078883c0c22049100c3)]),(50596087374469,[(14,0x320038802a2025042a809530059042c81022043050a822540932029500c3)]),(82172675457928,[(6,0x28107402694004881e41171402)]),(70723436186633,[(8,0xe003e4002880322099086448021097050c)]),(3458156534666,[(10,0x2820b4102a0444c00e5005220390444410a0881024a)]),(84734115027212,[(12,0xd0035401a8215402398014a022411112028885c21160a0d030b)]),(106804089461262,[(4,0xa080c503220590842)]),(39689282304020,[(2,0x221090441)]),(103051642811286,[(2,0x281010848)]),(85818015887513,[(4,0xa083c420e10990507)]),(100957779313053,[(2,0x240851083)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180000000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN28.H2 := by
  intro m hm
  change m ∈ ([1296, 1288, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified1288
  · exact verified1184

end E19StarGroup77d7cbbf061cN30

namespace E19StarGroup77d7cbbf061cN31

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38078291393922,[(18,0x38013a008c2066080e9013440aa023c84024089140688834411a204d0a0b82854111e06110140)]),(963063157251,[(19,0x6200f0801820ba402d100a82094045a012cc026501322099082441322059102a8185c092e028300ca)]),(45656946811525,[(26,0x340059001c4015201a88154108a041d012a805128059042c81022815110b88854412a20430a0684254142e0a15044a8185c0932029500c3)]),(63793823554442,[(13,0x1c005a402d040a811140229801ca00a4407210688424141a060d0240)]),(58346103347468,[(6,0x26005220c90844442e140b0845)]),(19014409526670,[(6,0x28803140c88434282a10850142)]),(13507169990676,[(7,0x700328085220b8a0044212088300c4)]),(46066948735765,[(2,0x380090847)]),(22786375431062,[(2,0x3020900c2)]),(5505491387544,[(4,0x980448102210f0442)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64466574130562,[(17,0x1c009d0046103304074809a0244c012420120448901c441a208d10268505c142a06110140)]),(62535697536387,[(21,0x1c000c401e100302094805a08550116804b30099404c8826410d120c8882441322059102a828240c2e028300ca)]),(77292578708356,[(15,0x6801b08074803a021d008e600f22089101c822e220f10878811c210e06130248)]),(107224549074437,[(19,0x6801720038802a4035082a82114083a014488324081110b88454412a20430a068285c112a061700c3)]),(64546264449928,[(9,0x1c006c8015022a804d300b94004842e049300c3)]),(50736805710857,[(3,0x640028111014c)]),(54997527636874,[(7,0x50816820528029081c42122085024a)]),(58345835960588,[(9,0x1c004a1065042a6005210890444480a140b0845)]),(14100840440845,[(7,0x5081a810912078842421160a07014a)]),(18265316933905,[(10,0x30413420998044a022410b108c82834112e048700c5)]),(66660897457043,[(7,0x70013200940248905c4092108d0446)]),(93172295283606,[(2,0x310170241)]),(94020191314209,[(2,0x2420d0448)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(22,0x180180180000000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4612955038977,[(18,0x320098203a4065042e8085220c9085c8132281512048885c4212140708428285411320499014b)]),(64466574654850,[(18,0x38013a008c2065102a81054048980248402408914068901c441a208d0a0b82854111e06110140)]),(62556635661699,[(17,0x1c000c4006100302094803a20150116601328099104c821a2419104c828140c2e028300ca)]),(2820285672838,[(16,0xd00051012840b410494004842e4101140a8885c4232140d08458285c111e06170247)]),(24471792755719,[(7,0x700331005420898054c01204890140)]),(99764727841672,[(13,0x19002a4005081e810d28009103c842e40951402888544126140100c3)]),(49362416176137,[(4,0xc200d200a8111024a)]),(11017332530058,[(3,0x5040a60071040)]),(111122394093836,[(2,0x260050845)]),(4170903838989,[(7,0x7002f10034206a0424880a108b0448)]),(56763005055504,[(5,0x1820ca4055042e089100c1)]),(673129840913,[(2,0x3401500c5)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN28.H3 := by
  intro m hm
  change m ∈ ([1312, 1344, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1312
  · exact verified1344
  · exact verified1282

end E19StarGroup77d7cbbf061cN31

namespace E19StarGroup77d7cbbf061cN32

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(82612841889154,[(17,0x1c009d0046103304075006a404d0122410520448a044420a208d0a0b82854111e06070140)]),(53739604514179,[(18,0x380018803c20060412a00b4805a20150116804b28039104c482e2099102c881540c2e028300ca)]),(24464472578948,[(14,0x3400d8403a803d400e901944009101c822e280112088843c210e06110248)]),(20912894682629,[(16,0xd002e40071005420aa084500a2441920408a054422a2095102185034142e089500c3)]),(72850440764423,[(10,0x380098802a104502268053220b8813c210204890140)]),(63408097067912,[(12,0xe0036400a88154207a0434a0024097204a8a014422a14010249)]),(70802889477129,[(7,0x64002820540889022c48020495014c)]),(72589966384010,[(7,0x504168111280288214141a060d024a)]),(89336228059788,[(4,0xc8014480a108d0506)]),(30559134146829,[(8,0xa10350422810d28028824c21160a150448)]),(80031247352977,[(6,0x28413410ba021c82162819102c)]),(20654000977940,[(4,0xc100d009e410300c4)]),(66783991051158,[(2,0x224130442)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(11690016521602,[(19,0x700274011840cc101d102a80912100904148112280d110688414411a204d0a0b82854111e06110140)]),(24471854551940,[(20,0xd0036100f040d8109a803d400e90194400a10648426411720839021c501e220f1087818440922048700c3)]),(107392857146248,[(18,0x3800d9002c2045201a88154207a0435009a5001210590254500a220b1022850040c1e049300c3)]),(70802893147145,[(4,0xc8005200a8111014c)]),(107774338472842,[(12,0xa082d040a811140229401ca00a4111204088424410a0a0d024a)]),(14365367703820,[(13,0x1a004a8055401a9015420ca0854a022421120888885c2816108b0506)]),(29449283450900,[(9,0x1880aa800d011e804f280a822141106061300c4)]),(5211365225366,[(14,0x32017880ba4045081e810140268a03421220a070442818240906028500c2)]),(83569877435544,[(3,0x51026210f0842)]),(6651062321305,[(7,0x70016900b4205a0104412e2049084a)]),(94214674993306,[(4,0xa08445016204b044a)]),(89267860186526,[(3,0x5400a50130141)]),(100374728812959,[(2,0x2821300c2)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55670439689602,[(17,0x1c009d004610330407480ba0244c012420120448a044480e208d10268505c111e06110140)]),(88530987095427,[(20,0xe0006200f02015005a402d0116804b30099104c821a2819120c8886442322099102c881540c2e028300ca)]),(65153784779652,[(12,0xc201e081aa007480ca0164c01e4213208b8843c280a049100c3)]),(45651897918981,[(18,0x3400b9001c4016100a84154083a014488324081140a8885c422a2095102185034112a061700c3)]),(53210707102729,[(7,0x7001f200140889082c48020495014c)]),(19813155679114,[(9,0x1a003a102d0096500521038883442122085024a)]),(23230242003212,[(15,0x70013400d8805a8034c00a500b21089044481222405110b884142116088f0247)]),(79835817991313,[(9,0x1420b9405c82162819102c81814090e028500c5)]),(35945353597714,[(3,0x5081a600b044b)]),(75457024066451,[(9,0x19004a103d02328049300b910244092108d0307)]),(57560243798805,[(2,0x228050847)]),(49172502819734,[(2,0x28101280a)]),(13400570384538,[(2,0x28091280b)]),(102298378574116,[(2,0x2500f1048)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(22,0x180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 578, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 578, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 578, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN28.H4 := by
  intro m hm
  change m ∈ ([784, 800, 1104] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified784
  · exact verified800
  · exact verified1104

end E19StarGroup77d7cbbf061cN32

private theorem E19StarGroup77d7cbbf061cN28.checked : E19StarGroup77d7cbbf061cN27.H1 := E19StarGroup77d7cbbf061cN28.main E19StarGroup77d7cbbf061cN29.checked E19StarGroup77d7cbbf061cN30.checked E19StarGroup77d7cbbf061cN31.checked E19StarGroup77d7cbbf061cN32.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN33

private def H1 : Prop := ∀ m ∈ [1284, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 672] ++ [m])

private def H2 : Prop := ∀ m ∈ [772, 1282, 776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 672] ++ [m])

private def H3 : Prop := ∀ m ∈ [1296, 784, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 672] ++ [m])

private def H4 : Prop := ∀ m ∈ [1344, 832, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 146, 200, 672] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([770, 772, 776, 784, 832, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat).all (fun m => (([1284, 1288] : List Nat).contains m || (([772, 1282, 776] : List Nat).contains m || (([1296, 784, 1312] : List Nat).contains m || ([1344, 832, 770] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup77d7cbbf061cN27.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([672] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 146, 200, 672] [770, 772, 776, 784, 832, 1282, 1284, 1288, 1296, 1312, 1344] [0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup77d7cbbf061cN33

namespace E19StarGroup77d7cbbf061cN34

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(46880836310402,[(22,0x38013a00cd004610330407808ca404d202288154088a0144c012420120449010c5022240d08478223c0c0e028100c7)]),(83980049810819,[(20,0xe0006802b1001820ac0825201688154104a012c8412410d20298906440b220550843821440c2a028300ca)]),(73925409805188,[(15,0x6401b08078208c084d2032880140219803c822a220f11038421c108206130143)]),(97324658009605,[(20,0xd0016400710058082a403508224081140189064442a2115102184254142e0a150444821540c2e029500c3)]),(27015445097222,[(19,0x68003200b8809c104e042701134205a0425008a4801210b8a0544406211908458285c0c2e048f014b)]),(29021448974473,[(13,0x1c007c8006101e90054088980049006404b1209881041406049500c8)]),(101035050998028,[(11,0x60212820d40869204482224091202388834420a088f0420)]),(63545170500110,[(10,0x320198805c203d0406600120878a064421a0857024a)]),(56213246620816,[(4,0xc2015082e60092023)]),(2511282027028,[(3,0x7000622111084)]),(99857344770966,[(3,0x60412408d0443)]),(55579294445721,[(2,0x241070507)]),(63978102154650,[(2,0x284132081)]),(81167376716189,[(3,0x5101e21070246)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 672, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 672, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29391730005378,[(18,0x38013a008c2066080e9013440aa02449012420120849022480862811120688804411a06070140)]),(11273771778563,[(21,0x1c000d005620030417440aa08250116804b300990854821a4051140c8826440a20a0504228185c0c2a049700ca)]),(56333219566468,[(16,0xc201d203288014208a0164c01e411512078883c440e20870843821040c2604910143)]),(47846083732101,[(17,0x1a002c800e200a900d42089041c81022803120c8885c142a0895042a8185c0932029500c3)]),(67624986811274,[(5,0x14805a082d00ae40811024)]),(48258492864780,[(9,0x1a006a0835009a4811202389014409a108b0447)]),(17871822992397,[(5,0x18403a103440a6029500c5)]),(1972519344654,[(5,0x1900c9205c502e1085024a)]),(91109553869718,[(5,0x1c00ba103c900e10850503)]),(99559759556761,[(7,0x70017020f240a90854212e089500c3)]),(21324957994400,[(3,0x4c02e42030443)]),(55637175501987,[(2,0x284132020)]),(36465119861028,[(2,0x2880100c9)]),(83030998070696,[(2,0x284032104)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 672, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 672, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN33.H1 := by
  intro m hm
  change m ∈ ([1284, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1284
  · exact verified1288

end E19StarGroup77d7cbbf061cN34

namespace E19StarGroup77d7cbbf061cN35

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree772 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(54683796937604,[(18,0x3100d8403c10360426a00f5003a406510328411402c90454481e220f0440821040c2604910149)]),(30974692427016,[(19,0x7001b20058207c0845400a900d440aa0435009a4803210b90454481e220b10228220c1086048f00c9)]),(53131249627273,[(17,0x1c007c8006101f040f8087a4015022248032088901245002241310208280c092a029900c8)]),(14848426056586,[(17,0x1c005d001e202704138106c0415400a820b4088a02145012220d108488124141a060d024a)]),(30666303674636,[(17,0x1a004c402e083301095006a402d042a4811208889014442e210508458223c1082061700c9)]),(27625946919184,[(13,0x1a004c4036101b0115420ba085d012e4209202a8a02c48320a0f00c1)]),(2618077578005,[(12,0xe0026100b01074200a010484264053110b8841c40ae108f014c)]),(99857319900054,[(11,0x6802b02094207a043d009a4807202a8a0342122108d0142)]),(30840283869337,[(9,0x15004a022d00964815202a8a044212a0a0f042a)]),(19997637043610,[(4,0xc804d042280912081)]),(89413713924509,[(7,0x60232880f20208841c210608850305)]),(84981029153183,[(3,0x6403210850309)]),(109267504971168,[(2,0x340154406)]),(82197253031203,[(2,0x320034209)])] [(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified772 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 772] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 772]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 672, 772]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 672, 772] tree772 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(28295600184196,[(13,0x1a006c201d2032880142089803c822e240f11078822c108206130248)]),(1720681770374,[(19,0x68003200b8809a202508168209408ca02249016421720808a05448062217108c8422c142e06170247)]),(1745253271947,[(19,0x7001f4003900cc403d201288074103a041cc006480120889010c480a2119084b8225c109a060b0245)]),(57054585886988,[(11,0x520168215404790244808e2405110b88414111e0841030b)]),(279639569421,[(19,0x7002f40058801c201e082e900d4206a08450212600520428a04c481e211310498422c140e0859014a)]),(59140656376334,[(7,0x640328085300090434809e28190142)]),(54563981799952,[(14,0x3400d8806c2016081a9015420ba085cc0124209202a8a02c141e084500c1)]),(91060916204438,[(7,0x6402f020942079201c4826028500c2)]),(46738645596439,[(2,0x2060700cc)]),(108355852578969,[(10,0x3800b440892054842a4095202a88824412e029500c3)]),(90821547590819,[(2,0x284130448)]),(1280739907876,[(2,0x242150444)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 672, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 672, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92196459046145,[(15,0x6401304078107a4065101a8101402692064481220530842828540932029700c2)]),(99234702000643,[(19,0x7000340158800a20550412810b4045a012c842a4051140c8820c40a20a0504228185c0c2a049700ca)]),(83031814611589,[(16,0xd0016400710054806a1044842e4081110b8810c142a0895042a818640932029500c3)]),(50033337637770,[(10,0x3800b4805a102d041681114025902045012220d1042)]),(39462399842572,[(14,0x3400d5006a402d042a4811210b90244808e2405110b8422c111e0841030b)]),(26671171121421,[(8,0xc201d081a480520288a04c4126029500c5)]),(45952992844302,[(10,0x3080f40429205c502e241911048421410ae04950142)]),(105766012158741,[(3,0x70012108f014c)]),(108701731820438,[(2,0x2840f0842)]),(90763666534553,[(9,0x1c005a80250216804b050782254092a029500c3)]),(2002539516317,[(3,0x5101e40851103)]),(91691555720608,[(2,0x2880d2104)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 672, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 672, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN33.H2 := by
  intro m hm
  change m ∈ ([772, 1282, 776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified772
  · exact verified1282
  · exact verified776

end E19StarGroup77d7cbbf061cN35

namespace E19StarGroup77d7cbbf061cN36

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64472972023170,[(19,0x700274011840cc101d202688154048980248402408920248a044481a208d08478223c0c0e028100c7)]),(73908260344836,[(16,0xc8035203288014043a0164c02e4207208a9021c5002240f10478813c108606130143)]),(106120749458949,[(19,0x6400702054806a104500a6600b20408a00c422a2095102184254142e0a15044a821540c2e029500c3)]),(66214716638088,[(17,0x1c006c8016202a900d440aa0435009a6017240b9085c822e4095202b881141416049300c3)]),(13074120775948,[(13,0x18804a043490224111202389014420a208f08458223c108206170147)]),(97083914563853,[(5,0x1420692014840a24110503)]),(54794182498830,[(6,0x3080f40429205c50320853024a)]),(35603426411285,[(3,0x5101a42131083)]),(91061318857622,[(6,0x340154207a040480aa280d0241)]),(82126810137752,[(2,0x284112080)]),(37589826211226,[(2,0x280910509)]),(80677752133916,[(2,0x2808d1082)]),(72371283693981,[(2,0x221070246)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 672, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 672, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(57589625357699,[(20,0xe0006802b1001820ac0825102a82094045a012c80a6241710418816440aa0a0504228185c0c2a028900ca)]),(19482302127108,[(12,0xa801d203288014208a0164822a280112078823c409e08430308)]),(18159820809733,[(18,0x3400b9001c4015201a841120409014c50062115102184254142e0a15044a821540c2e029500c3)]),(62308501554056,[(17,0x1c006c8016202304115002a2055081e810d240b9041c812e4095202b881141086049300c3)]),(12919498807564,[(13,0x15006a402d042a4801204889014420a208f08458223c108e06170147)]),(9075703755789,[(6,0x380178403a08445026108b014a)]),(45987352058382,[(10,0x3080f4101a0214902e410d140c84214110a04950142)]),(35603426411285,[(6,0x28041240290434420e108f0502)]),(99857386714006,[(12,0xd0056100e900f4080a0134501a24131080842440906028500c2)]),(99559759556761,[(9,0x1c005a80250216804b204a8283c112a0615024a)]),(18561804435740,[(2,0x288050844)]),(91124601666976,[(2,0x2810b1043)]),(64476121635362,[(2,0x2808b1088)]),(1280748296484,[(2,0x288011089)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 672, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 672, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(35885183161730,[(20,0xe004e802308198203a404d102a81134048a014c8402408920248a044411a204308478223c0c0e028100c7)]),(4813067224451,[(18,0x310018104a20550412810d4045a012cc026420920869014c410620550502821140c2a028900ca)]),(33232908358660,[(8,0xc803d1002805920839021c441e084100c3)]),(44548773585541,[(18,0x340059001c4015201a8815410aa02548216408114018885c420e2043050a822540c2e0499014a)]),(67624934382474,[(7,0x70016900b40889801c841a21090240)]),(57054510461196,[(9,0x14805a0854c0224111110b884142116088f0420)]),(37156887239182,[(15,0x6101e900f4101a043d010a804f240b9013c421a208f102c8215c0c1e04850142)]),(44399519433493,[(2,0x24053110b)]),(108355852578969,[(7,0x50216481511048425c212a0a0f00c3)]),(5816225474975,[(2,0x320190842)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 672, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 672, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN33.H3 := by
  intro m hm
  change m ∈ ([1296, 784, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified784
  · exact verified1312

end E19StarGroup77d7cbbf061cN36

namespace E19StarGroup77d7cbbf061cN37

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(66111914213891,[(23,0x7000340158800c2056082e9015420aa08250116804b3009920548412410d202988824410620550502821140c12049700ca)]),(53481844218124,[(14,0x38009a006a402d042a481120889023c808e2405110b8841421160841030b)]),(35463959753741,[(16,0xe005e800b10038403c105d201a840d3002902144822211310298422c140e0859014a)]),(61957345674005,[(8,0xa01048426410d202989034420e108f014c)]),(90923879912342,[(18,0x34015900bc201e0412900f4207a0404900e408d202a8904c441a109105048212c0906028500c2)]),(29191014854809,[(12,0xe002d2032810b402590854820e4095120688824412e0895030a)]),(19997637043610,[(7,0x5021280912403890644212204b00ca)]),(72371283693981,[(2,0x221070246)]),(47144112962976,[(8,0xc4015041a8105300b8841440a208870302)]),(3379285385505,[(2,0x340170448)]),(90958986314915,[(4,0xc800d082640410448)]),(30272049387817,[(2,0x24211044b)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 672, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 672, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree832 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(13335356080643,[(20,0xe0006802b1001820ba20550412808b402590824821a4053120b88824413220550502821140c12049700ca)]),(58828907944842,[(9,0x1c005c804e1026820b2040884244092060d024a)]),(32587054619150,[(15,0x6403310078407c101d040642092086890644412205908428221410a6060f0142)]),(85335526228241,[(15,0x6802b20174407a104d0092410b20489012448322205108c82834112e084d00c5)]),(105937810653973,[(13,0x1c004d0025201e804121099043480962403110b8841c40ae108f014c)]),(100956831396758,[(13,0x18403c08252022880f408790854811a404b1209842440906028500c2)]),(73330132665496,[(11,0x5401284114084908548102404d08428284c110a0615024c)]),(45983008297373,[(7,0x7000a880f408c8881c408a08910422)]),(76184936130975,[(5,0x15005a02544202204b00c2)]),(74083132882336,[(3,0x5400a08530144)]),(66600766202145,[(6,0x2a005480a9042441220891042c)]),(55774614226083,[(2,0x284130148)]),(80445584972068,[(2,0x281051048)]),(55032502528806,[(5,0x14800a100440ae0a190306)]),(27544103575096,[(2,0x284151048)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified832 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 832] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 832]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 672, 832]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 672, 832] tree832 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(108453512625538,[(20,0xe004e802308198203a80352026809121009041481122811120688414411a108f050a8223c10aa06070140)]),(90575376843267,[(15,0x700031001820ba20550412804b20868905c41060a0504228185c0c2a049700ca)]),(567634765317,[(19,0x6800b20038802a40350822480920458a00c442e2215108a88254212a0a15044a821240c2e029500c3)]),(88599372508550,[(14,0x340019005a2025081682094044a01149016421720808880c4232108b0247)]),(6052333034378,[(8,0xa082d02222809110688214141a060d024a)]),(39462341122316,[(6,0x2a00d410a92044812224050447)]),(10759988877838,[(10,0x3080f4807a043d009e4817140c89064110a0857024a)]),(47591493646356,[(6,0x308195001a2005011e280100c4)]),(88379984544533,[(3,0x500824091014c)]),(99856917246870,[(7,0x60412810f210a902342122028500c2)]),(89963469738397,[(3,0x5101e40850148)]),(92566395069854,[(2,0x2a0050246)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 146, 200, 672, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 146, 200, 672, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 146, 200, 672, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN33.H4 := by
  intro m hm
  change m ∈ ([1344, 832, 770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1344
  · exact verified832
  · exact verified770

end E19StarGroup77d7cbbf061cN37

private theorem E19StarGroup77d7cbbf061cN33.checked : E19StarGroup77d7cbbf061cN27.H2 := E19StarGroup77d7cbbf061cN33.main E19StarGroup77d7cbbf061cN34.checked E19StarGroup77d7cbbf061cN35.checked E19StarGroup77d7cbbf061cN36.checked E19StarGroup77d7cbbf061cN37.checked

namespace E19StarGroup77d7cbbf061cN38

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 259,
finish [(61722124098946,[(19,0x700274011900cc2066080e840740489041481122811120388834411a1407050a8223c10aa06110140)]),(12923055998339,[(18,0x380018800c0825100a808b40259404c8826410d140c8905c442a20990502821140c2e028900ca)]),(71520652792708,[(21,0x19006c4036100f0411480ca2005040e808740239101c8426411714078883c4116140504208184c0922028700c3)]),(44006399746693,[(17,0x1a002c4015201a84154108a0144a0164809220589064442e0a15044a8185c0932029500c3)]),(4478143055238,[(5,0x14205a0224901642170a06)]),(61594850106250,[(2,0x3800b024a)]),(81986097359243,[(17,0x1a001c8066101e90094403a101d040e804520819025c810a2801120288864212e084100cb)]),(11272860145932,[(5,0x1220c90844480a108b0447)]),(17914771923213,[(5,0x1c00b920144116108b0503)]),(75643377824017,[(2,0x210870302)])] [(0,[(23,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(79169831085573,[(18,0x340059001a403508328415402892024502a2419108a85034142e0a15044a821240c2e029500c3)]),(92988829093254,[(17,0x1a000c10351012808940229400490164217208088464281a0a17042a8185c091e028f00c5)]),(70390943128458,[(7,0x70016880f22038a02442120a0d024a)]),(55253459507468,[(4,0xc4024883208410147)]),(97079609114893,[(12,0xe0046100e8811408491014840a240f0a078281c11220851014a)]),(71213723031825,[(8,0xa403d022e410b120988464112e06050243)]),(93049178915731,[(6,0x38009880ac202c8812088d00c8)]),(88329317004182,[(7,0x6100f020940808a0340906028500c2)])] [(0,[(21,0x0)]),(0,[(21,0x285000000000180000000000000000000000000000000000000000000)]),(0,[(19,0x285285000180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000105000000105105000000)]),(0,[(21,0x180180180180180180180000000000000105000000000105000000105000105)]),(0,[(18,0x285285285180180180000000000105105000000000000000000)]),(0,[(20,0x180180180180180180000000000105105105000000105000000105000105)]),(261,[]),(0,[(17,0x180180180180180180000000105105000000000105000000105)]),(261,[]),(0,[(16,0x105105105180180180105000105105105105000000105105)]),(0,[(16,0x180180180180180180105000000105105105000105000105)]),(0,[(16,0x180180180180180180105000000105105105000105105105)]),(261,[]),(261,[]),(261,[]),(0,[(11,0x105105105180180180105000105105105)]),(0,[(11,0x180180180180180180105000105105105)]),(261,[]),(261,[]),(261,[]),(261,[]),(261,[]),(0,[(6,0x105105105180180180)]),(261,[]),(384,[]),(384,[]),(384,[]),(384,[]),(261,[]),(261,[]),(261,[]),(261,[])],
finish [(6462770872835,[(17,0x1900ac4006082e88054104a022d00965013220990824442a20830502821140c2e049700ca)]),(44007607542405,[(22,0x340059001c40160832900d440aa0845012a805128059202482162217108385034142a089504248185c0932029500c3)]),(22617398586758,[(17,0x1a000a402d0212808940259404490024217140a8880c4232140b08458285c10aa06170245)]),(64893334657930,[(9,0x1c005d001d040a811122038a024421220810240)]),(59056070166923,[(19,0x64033080f8102a4025100e88054103a041c8816411120428a004423210970442821040c16048b00cb)]),(55391165847820,[(6,0x2804720488885c2816108b0506)]),(18456063810958,[(7,0x6101e810f22008a064411e14150144)]),(11857365678100,[(3,0x70032088300c4)]),(108867402604823,[(2,0x24205044c)]),(74569500311965,[(2,0x380050841)]),(39448516083104,[(6,0x3801544069200c810a20870144)]),(8876809969953,[(3,0x5202a41091048)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(21105696466177,[(13,0x19004c101d2032810124019101c442e21010a0384214142a0499014b)]),(84742491884934,[(18,0x340018206a102d0412808940229400490164217208089034440621190a068285c0c2e048f00c5)]),(55116020553996,[(16,0xe0026801a8419410a940449022441921089044481222405110b884142816108b0420)]),(9118678901005,[(21,0x1c00bc400e100e840d4108a0424a00a4805220290814481e221510848824c281e0a0704488216410a2029500c8)]),(18402268299537,[(14,0x34015900cc805d010e8049208590244210e0a0d044b821340c0a049300c5)]),(94408751231894,[(14,0x38017a00ac201e0412900f4087a01348806411520468211c0906028500c2)]),(59389379485975,[(6,0x290134087a0264880642050303)]),(23296173499802,[(2,0x29011120c)]),(75979060220317,[(2,0x310150246)]),(48244564540832,[(7,0x6802a820d40269042c410e08930302)]),(17777453793573,[(3,0x520222099044c)])] [(0,[(21,0x0)]),(0,[(19,0x180000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 200, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 200, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN27.H3 := by
  intro m hm
  change m ∈ ([770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified770

end E19StarGroup77d7cbbf061cN38

namespace E19StarGroup77d7cbbf061cN39

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree322 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 15,
skip 64,
skip 111,
finish [(90163747853699,[(16,0xe0006402b10078100a20150816820b4045a012cc02650072086901444106028900ca)]),(57543997039237,[(19,0x6800b20038802c1065201a841541089802ca016410b20408885c442a2095050b822040932028100c3)]),(12174724445574,[(16,0xa2025081682094044a0114a002480b208090104442e21190a068285c111e048f00c5)]),(3544625853320,[(16,0xe00361022a0054806a2055081e4817208b9025c812a405712028824c282a0a0b00c3)]),(101039434894345,[(10,0x308034088980049016408b20248904c28260495014c)]),(64996461579146,[(10,0x3800b4805a0445008a5005204088424410a0881024a)]),(5593543870859,[(16,0xd000e4032a0074403a101d040e810730019400c82224043120288464212e08970245)]),(14019416234252,[(5,0x1402a92004480a22170845)]),(11309090419725,[(3,0x7002e108b0503)]),(9668971211278,[(2,0x28085120a)]),(55185533207443,[(2,0x221170144)]),(5934069551893,[(2,0x28101110c)]),(98257110832022,[(2,0x281010503)]),(82519476285593,[(2,0x2a009014b)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(21,0x180180180000000000000000000000000000000000000000000)]),(0,[(22,0x180180180180180180000000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 197,
finish [(71683139161345,[(19,0x6401304078107a4065010a804d22039046481324059120488404280e1085044c818640932029700cc)]),(50722141912450,[(20,0xe004e8022a0134809a2055082682134089a024500a6600920449010c480e220d10468505c111e06110140)]),(11016088425859,[(17,0x1c000c401d4016900b4402a022d0096601328039104c821a4051110a882640c2e028900ca)]),(57609092638213,[(10,0x340058802a10550422500b220c8885c422a088100c0)]),(73747375601030,[(11,0x6800288094205a0824a002410120208880c4232088b0247)]),(65061391795080,[(6,0x30811408694004481e029300c3)]),(63656064715785,[(7,0x7001f08034802a0444c0024413024a)]),(111138070333835,[(9,0x1a001a801d100e84074103a041cc00610970245)]),(92978363406604,[(4,0xc4024442e108b0247)]),(10158741656470,[(2,0x380170842)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(22,0x180180180000000000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 130,
skip 197,
skip 130,
skip 130,
skip 130,
skip 130,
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
skip 383,
skip 197,
skip 130,
skip 130,
skip 130,
skip 383,
skip 383,
skip 197,
skip 197,
skip 130,
skip 130,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified322 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 322] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 200, 322]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 200, 322]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 200, 322] tree322 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN27.H4 := by
  intro m hm
  change m ∈ ([322] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified322

end E19StarGroup77d7cbbf061cN39

private theorem E19StarGroup77d7cbbf061cN27.checked : E19StarGroup77d7cbbf061cN1.H4 := E19StarGroup77d7cbbf061cN27.main E19StarGroup77d7cbbf061cN28.checked E19StarGroup77d7cbbf061cN33.checked E19StarGroup77d7cbbf061cN38.checked E19StarGroup77d7cbbf061cN39.checked

private theorem E19StarGroup77d7cbbf061cN1.checked : E19StarGroup77d7cbbf061cN0.H1 := E19StarGroup77d7cbbf061cN1.main E19StarGroup77d7cbbf061cN2.checked E19StarGroup77d7cbbf061cN10.checked E19StarGroup77d7cbbf061cN18.checked E19StarGroup77d7cbbf061cN27.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup77d7cbbf061cN40

private def H1 : Prop := ∀ m ∈ [672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 592] ++ [m])

private def H2 : Prop := ∀ m ∈ [800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 592] ++ [m])

private def H3 : Prop := ∀ m ∈ [776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 592] ++ [m])

private def H4 : Prop := ∀ m ∈ [1184, 1216, 1288, 1312, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 146, 592] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 776, 800, 1184, 1216, 1288, 1312, 1344] : List Nat).all (fun m => (([672] : List Nat).contains m || (([800] : List Nat).contains m || (([776] : List Nat).contains m || ([1184, 1216, 1288, 1312, 1344] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup77d7cbbf061cN0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([592] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 146, 592] [672, 776, 800, 1184, 1216, 1288, 1312, 1344] [33, 33, 0, 33, 33, 0, 0, 8, 8, 8, 8, 8, 8, 8, 41, 41, 0, 0, 41, 41, 0, 41, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup77d7cbbf061cN40

namespace E19StarGroup77d7cbbf061cN41

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 32,
skip 32,
finish [(92093364626689,[(16,0xc8026080f020f5006a4065101a808540269021480b224090c0a8226410a6049900c2)]),(49517232227715,[(16,0xe00062002900b440aa08250116804b20288a064482e209910288441c120a061700ca)]),(74026370896900,[(9,0x18403a801d082240871047860041082061100c5)]),(83237973041797,[(11,0x6800b10054806a10448102221710218441c122a049900c0)]),(45678115297806,[(8,0xc203d0806281711048221410ae060f024a)]),(49152646716178,[(4,0xd0055040208830425)]),(17769517384469,[(3,0x70012900f0448)]),(100661553050518,[(6,0x380174087902348096280d0241)]),(92550372929689,[(2,0x240971408)]),(64046821594522,[(2,0x24053044a)]),(1693662581149,[(3,0x5041e18050246)]),(76075489081759,[(6,0x2a00b40808601c120e08510304)]),(91027706021027,[(4,0xa104d02264041044b)])] [(0,[(21,0x0)]),(33,[]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000021000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000021021)]),(0,[(18,0x1a1180180180000000000000000000000000000021021)]),(0,[(19,0x180180180180180180000000000000000000000000000000021021021)]),(33,[]),(33,[]),(0,[(18,0x180180180180180180000000000000000000000000000021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(14,0x180180021180021180021000021000000000000000)]),(0,[(14,0x180021021180180021180021021000000021000000)]),(0,[(14,0x21021180180021180021021000000021000000)]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(33,[]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 40,
skip 40,
finish [(92398185710979,[(25,0x1c000d0056200304158104a802d082e82094045a012cc026410d20298a06448322099102c88154220e090504288185c0c2a028900ca)]),(74026376139780,[(12,0xc8036101a8213402c9045c810e240f088a8421c108206110143)]),(21664513959429,[(14,0x340059001a1044c0064081110b88854408611070840824541102061700c0)]),(19289836132878,[(14,0x320198805c203d4032600120868a06448322209102c8442c112e0857024a)]),(85372089525393,[(7,0x6102a8205402490144210e089700c3)]),(55253438478868,[(14,0x380195001a0425011e804f20429015c50022411108488144110206130142)]),(26584003412757,[(8,0xa100d041a804120298a05c443221070847)]),(81955967742870,[(10,0x38017a00aa08250202804d202a882142122084b0241)]),(67261632217241,[(4,0xa8024420e1097042a)]),(46454635543962,[(2,0x280911102)]),(30830720717213,[(2,0x221070246)]),(23305298696607,[(4,0xc1065022a220b00c2)]),(99611433450912,[(2,0x2810b300b)]),(10280569637181,[(2,0x2090d0243)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(20,0x180180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(13,0x180180180180180180180000000000000000000)]),(0,[(13,0x180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
skip 40,
finish [(31520826019202,[(20,0xe004e802308198203a205501228053300690224808628111100882342222108f04828223c0c0e028100c7)]),(14332862236035,[(19,0x620030209440aa08250116804b30099043480a22819120c8826440a211070841824140c2e028900ca)]),(73948893721476,[(17,0x1c006c8036101a8801402c9803c822a240711078821c30021115048a821040c26048700c3)]),(48258400592517,[(16,0xd0016400710054806a1044820e4081140189064442e1107048a8185c0932029500c0)]),(1697641798158,[(15,0x64033100b4807a100d010a410f20278823c40b2181708428221410ae04950142)]),(28983296099219,[(2,0x282190c00)]),(100985831175062,[(4,0xa4044c02a404b1042)]),(101889879965849,[(6,0x2840b300a9025c812a20550c08)]),(36878001115549,[(5,0x141079021410ae08450246)]),(24305666297248,[(2,0x224170449)]),(73994990266657,[(2,0x2820d044c)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
finish [(74502119148801,[(18,0x320098203a4065101a82174042a013482064099140a8840440a6181508428245411320853014b)]),(35920071769474,[(17,0x1c009d0045202688154109a023c8112404914068823440861111084782414111e06010140)]),(5536767116675,[(20,0xc40060412900b440aa0825021a808b40259804c821a4051140c8826440b220550883824140c2e028900ca)]),(30449777939332,[(15,0x6100f040d4400a0164c02e410720438883c30021115048a821040c22049100c3)]),(92033258137093,[(9,0x1a002c800d201a6003110b8841c212a061700c0)]),(36890609785358,[(14,0x320198805c203d021a6001140c8821440b2181708428225c10ae04950142)]),(38637006406164,[(5,0x1c001a080c808e18150242)]),(49650116872981,[(5,0x14080a024480a622171083)]),(19623106851734,[(5,0x1a00aa403d0202408d0241)]),(45806382234775,[(2,0x221170242)]),(5132856721561,[(2,0x3800b00c3)]),(65979590426010,[(2,0x22205044a)]),(106287561136412,[(2,0x3081700c3)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(25,0x180180180180180180000000000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(21725561015553,[(16,0xc8026080e9019410ba01348206409912048840440a6181508428245411320853014b)]),(40721139205507,[(20,0xe0006200308158104a402d042a808b40259804c821a4051120c8826440b220550883824140c2e028900ca)]),(74372084831108,[(17,0x1a006c201d04268059300b90454441e2207104386004222a1087048a821040c2604910143)]),(106326901138949,[(17,0x1a005c800e100a900d420aa041c820e4081110b88854412a20430883842540c2e029500c0)]),(35229932041229,[(16,0xe005e800b10034801a1034c0264085202288854422620930c03844441222088b014a)]),(64167668941715,[(10,0x28419410ca044480862417108b86004108e060f00c8)]),(61768367112981,[(3,0x7001240530847)]),(100647664890774,[(4,0xc405d0202404b0241)]),(110687243796633,[(6,0x3800b9002a102c420e1099024a)]),(21449369501082,[(8,0xa40450122210910258601c112a0619024a)]),(46845612735904,[(6,0x2810540439805c442e08930422)]),(30443848079657,[(2,0x3040700cc)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 592, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 592, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN40.H1 := by
  intro m hm
  change m ∈ ([672] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified672

end E19StarGroup77d7cbbf061cN41

namespace E19StarGroup77d7cbbf061cN42

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree800 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 40,
skip 40,
finish [(35817042689410,[(19,0x700274011880cc2066080ea00d440aa084d0122408920248a044420a208d088882454111e06010140)]),(1323323003780,[(15,0x6100ea00f5003a0164a02e5007208b9021c441e1087048a821040c2604910143)]),(93132769764869,[(15,0x6800b20038802a202481022215108388254408618090883824540c2e029500c0)]),(3698674178954,[(17,0x1c005d001e2026820b4102a0445008a50072802904448102280910848821440921103024a)]),(107800521939470,[(14,0x34007900ca0825010a500b20868a064410a2059088584214112e0857024a)]),(40841826657425,[(11,0x7002b08158102a085d010e501720288600c210e084d00c3)]),(108029988747796,[(17,0x15001a20050212808f40239405482064047110588444410a18150842822040c2604850142)]),(71663702872853,[(2,0x221070422)]),(15569812307095,[(7,0x60816a00f408b8a01410a2019900c2)]),(13385539924121,[(2,0x2804b00c3)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(23,0x180180000000000000000000000000000000000000000000000000)]),(0,[(25,0x180180180180180180000000000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
finish [(49156590183941,[(19,0x6801720038802c2015082a82114083a0144820e4081110b882544086140d0840824541102061700c0)]),(56475232312202,[(19,0x700174007420aa082d040a811140229401ca00a411120408a0244212208510248440c21020911024a)]),(23421434585361,[(19,0x7002b2017840ac104d0826821740439405c8216408720288881422161087044b821240c0a049300c3)]),(46403700982675,[(15,0x6401710154207a0464a02a4043140b88444412e091104848211c0c1e028900c8)]),(37729972009492,[(16,0xe0066100304035001a023d009e410320429015c5002211110238504c110206130142)]),(79546491220886,[(5,0x1a00a85044222208470142)]),(92984443427992,[(2,0x31003024c)]),(48103906655642,[(2,0x25017044a)]),(24404810324383,[(6,0x3021350059403c212e085100c2)]),(102360212520352,[(3,0x5400a410b0240)]),(12868553694119,[(3,0x54012110b0485)]),(64638089429294,[(2,0x28081048c)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
skip 40,
finish [(62210506118530,[(18,0x38013a008c101d102a840740489402481124049140688804411a204d0a0b84444111e06070140)]),(54099836572548,[(16,0xc4036100e88014208a0164822e220f11038821c30021087048a821040c2604910143)]),(48262733996677,[(20,0xd001640071005820ca10550422805128059041c8102405314018885c412a20530c0685034122a049900c0)]),(28983296099219,[(11,0x70013200b8405a40248222404310468183c051a028900c8)]),(110677444011159,[(11,0x70017200b410790414810a14150889822641092049900c2)]),(105744606298265,[(7,0x70017020f202a8a04440aa109700c3)]),(5506454017434,[(13,0x18800a40450122804f280b9040c8106220510258604c120e08950429)]),(109616961468831,[(3,0x6803282130842)]),(23212597120416,[(3,0x5010e804d0887)]),(76743735781665,[(3,0x5202a28190240)]),(90510063807010,[(2,0x3200b084a)]),(26650954466086,[(2,0x2880900c9)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000000000)]),(0,[(18,0x180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(16,0x180180180180180180000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 40,
finish [(22412755782913,[(15,0x640130407480ca085d009a500320818840440a618150a0584214122a0853014b)]),(71623305761668,[(17,0x1a006c2036100e84194109a0164822e220f11038821c30021087048a821040c2604910143)]),(49156590183941,[(18,0x3400b9001c4016100a900d420aa0845020e8051280590204442e2095102185034122a061700c0)]),(64167668941715,[(15,0x7001310154804a106504328111202188444411a090904238183c051a028900c8)]),(35566025749398,[(18,0x38017900bc405d201e840f4080a0134811a404b1042860342822111108488211c0c1204830142)]),(26581119598745,[(9,0x181079400c812e4055110488454302a049500c3)]),(21715625491866,[(13,0x1a001c804d202284114084a0245009e501720818812c112a0619024a)]),(49600834256288,[(12,0xe0056200a820d40439010c442e21050c0785004112608450240)]),(1976949807393,[(6,0x30417410588824222a089900c7)]),(31028065151782,[(4,0xa024c40ae11150484)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(16,0x180180180180000000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(18,0x180180180180180180000000000000000000000000000000000000)]),(0,[(15,0x180180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 592, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 592, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN40.H2 := by
  intro m hm
  change m ∈ ([800] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified800

end E19StarGroup77d7cbbf061cN42

namespace E19StarGroup77d7cbbf061cN43

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 32,
skip 32,
finish [(1323454602116,[(18,0x3200d8806c201e081b02135007a801d00b2501722039022c481e220f048a821040c26049100c5)]),(49153112580741,[(15,0x6800a8809410aa025500aa441920408810c30121107030c818540932049500c0)]),(73166308645390,[(11,0x64032a0194104a02148802281711048823c110a0609024a)]),(40291399742609,[(15,0x7002b4015410ba043d010e804f204390144501a24190c018225c109a061300c3)]),(71644375532309,[(5,0x141009403480a6090d0448)]),(102860576306070,[(4,0xa043d010a09010241)]),(15569812307095,[(4,0xa045c882a40430242)]),(94203693779228,[(2,0x288052021)]),(48501356170656,[(4,0xe0055400a180f0240)]),(57398505691943,[(2,0x220950427)])] [(0,[(21,0x0)]),(33,[]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000021000000000)]),(0,[(19,0x180180180180180180180000000000000000000000000000000021021)]),(0,[(18,0x1a1180180180000000000000000000000000000021021)]),(0,[(19,0x180180180180180180000000000000000000000000000000021021021)]),(33,[]),(33,[]),(0,[(18,0x180180180180180180000000000000000000000000000021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(14,0x180180021180021180021000000000021000000000)]),(0,[(12,0x180021021180180021180021000021000000)]),(0,[(12,0x21021180180021180021000021000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(33,[]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
finish [(22768320554501,[(17,0x1a002c800d082a821140289106481022217104a8810c281a11070840824541102061700c0)]),(20389750413838,[(16,0xc8066200f080f500ca100c88022817120c88824411e205908878225c0c1e04950142)]),(19023388061969,[(19,0x7002b4015840ac104d0826821740439405c810e405114068886422161087044b821240c0a049300c3)]),(46953456042899,[(22,0x380098804a8025081e8219408ca0124a02a440920218a05c482e2217104b8811c282a108d0488824240c1e028900c8)]),(27683226698517,[(8,0xe0024a01a240310488500c11220845014c)]),(81195724977046,[(10,0x340158206a0405009a440320468904c108e04830142)]),(49487879955866,[(2,0x280911025)]),(23818575038748,[(6,0x302154046910144816090700c3)]),(22205787060639,[(2,0x2a00b0428)]),(4520899448224,[(4,0xa805d010e40850a07)]),(41544422884515,[(2,0x28105044b)]),(72783230023745,[(2,0x209070242)])] [(0,[(21,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(12,0x180180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000)]),(0,[(11,0x180180180180180180000000000000000)]),(0,[(12,0x180180180180180180000000000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
skip 32,
skip 32,
skip 32,
skip 32,
finish [(23374828457217,[(15,0x6401304078107a4065042e804d28019101c810a24091029860541132085300c2)]),(110729242387973,[(18,0x3400b8802c2015201a84154108a041d00a2441920408885c412a20430a068441c122a061700c0)]),(10588666801165,[(10,0x340054806a10350212221510458601c1222088b0423)]),(64717424001939,[(11,0x700128419408894054808624170c0a850541212060f00c8)]),(62867615564565,[(3,0x7001240530448)]),(2030887547798,[(16,0xe005e802b2017880bc201d201e810f402694044811a40550c0685044222208470241)]),(80682616988823,[(7,0x501324403202185054110a0849030a)]),(21715625498010,[(2,0x2204b024a)]),(48501322616224,[(5,0x14106a021c442e180f0240)]),(6924747417889,[(2,0x209090240)]),(42131554347554,[(2,0x2808b0482)])] [(0,[(21,0x0)]),(33,[]),(0,[(19,0x180180000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180000000000000000000000000000000000021000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000021021)]),(0,[(20,0x1a1180180180000000000000000000000000000000021000021)]),(0,[(21,0x180180180180180180000000000000000000000000000000000021021000021)]),(33,[]),(33,[]),(0,[(15,0x180180021180021180021000000000000000021021021)]),(0,[(18,0x180180180180180180000000000000000000000000000021021021)]),(33,[]),(33,[]),(33,[]),(33,[]),(0,[(12,0x180021021180180021180021000021000000)]),(0,[(12,0x21021180180021180021000021000000)]),(0,[(11,0x180180180180180180000000000000000)]),(33,[]),(0,[(7,0x180021021180180021180)]),(0,[(7,0x180021021180180021180)]),(0,[(6,0x180180180180180180)]),(33,[]),(0,[(6,0x180180180180180180)]),(33,[]),(384,[]),(33,[]),(384,[]),(384,[]),(33,[]),(33,[]),(384,[]),(384,[])],
skip 383,
skip 383,
skip 32,
skip 383,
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
skip 32]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 592, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 592, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN40.H3 := by
  intro m hm
  change m ∈ ([776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified776

end E19StarGroup77d7cbbf061cN43

namespace E19StarGroup77d7cbbf061cN44

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
skip 40,
skip 40,
skip 40,
finish [(23390934584577,[(21,0x19004c101e041e8217408ca0265009a500322039040c8132220910808814c210a0915044c8214c0932029700cc)]),(35397580264324,[(16,0xc201d042681074043a0164c01e5017208b8903c420e2087048a821040c22049100c3)]),(111274703234565,[(15,0x6801710058402a041c88324107204088854412a20430c048441c0c2e029500c0)]),(8944731993101,[(15,0x7002e82114084a022d00b26013204290114481e221510848824c300e0911014a)]),(71628154849553,[(15,0x7002b4015410ba021d009260192028890643006110b08438225c109a049300c3)]),(45475971564435,[(2,0x240430307)]),(42059567381012,[(4,0xc4054110206130242)]),(27130875412633,[(2,0x210970306)]),(21715623919002,[(2,0x28109044a)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(20,0x180180180180180180000000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 592, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 592, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 40,
skip 40,
skip 40,
skip 40,
finish [(72868957834497,[(23,0x6401304078107a085d0232808540269400c880e4103204c8a0544412210110298501c210a0915044c8214c0932029700cc)]),(90938032039429,[(16,0xd002e200b08054108a041d00a2600b2083902044086140d0840824541102061700c0)]),(20155120869649,[(12,0xe0055042e808730089021c8092110b08438225c109a049300c3)]),(12235851446804,[(19,0x7003310158400a0425010a804f300894054882e4057140088844421220470a09844240c2604850142)]),(48556784522005,[(2,0x240530483)]),(22921641735062,[(5,0x1a00a8211c0c1204830142)]),(4039789117593,[(12,0xe002d020e804b28019100c808220970a0c84464120e08550306)]),(74322716951466,[(2,0x282151046)]),(70994224187709,[(2,0x2410b1044)]),(72827824593987,[(2,0x340191040)])] [(0,[(19,0x0)]),(0,[(21,0x180000000000000000000000000000000000000000000)]),(0,[(21,0x180180000000000000000000000000000000000000000000)]),(0,[(23,0x180180180180180180000000000000000000000000000000000000000000000000000)]),(0,[(21,0x180180180180180180180000000000000000000000000000000000000000000)]),(0,[(20,0x180180180000000000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(18,0x180180180180000000000000000000000000000000000)]),(0,[(17,0x180180180180180180000000000000000000000000000000000)]),(0,[(19,0x180180180180180180000000000000000000000000000000000000000)]),(0,[(14,0x180180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180000000000000000000000)]),(0,[(13,0x180180180180180180000000000000000000000)]),(0,[(14,0x180180180180180180000000000000000000000000)]),(0,[(15,0x180180180180180180000000000000000000000000000)]),(0,[(10,0x180180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000)]),(0,[(9,0x180180180180180180000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(10,0x180180180180180180000000000000)]),(0,[(7,0x180180180180180180180)]),(0,[(7,0x180180180180180180180)]),(0,[(6,0x180180180180180180)]),(0,[(6,0x180180180180180180)]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[]),(384,[])],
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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 592, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 592, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 40,
skip 383,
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
skip 40]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 592, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 592, 1288] tree1288 (by decide +kernel)))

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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 592, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 592, 1312] tree1312 (by decide +kernel)))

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
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 146, 592, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 146, 592, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 146, 592, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup77d7cbbf061cN40.H4 := by
  intro m hm
  change m ∈ ([1184, 1216, 1288, 1312, 1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified1184
  · exact verified1216
  · exact verified1288
  · exact verified1312
  · exact verified1344

end E19StarGroup77d7cbbf061cN44

private theorem E19StarGroup77d7cbbf061cN40.checked : E19StarGroup77d7cbbf061cN0.H2 := E19StarGroup77d7cbbf061cN40.main E19StarGroup77d7cbbf061cN41.checked E19StarGroup77d7cbbf061cN42.checked E19StarGroup77d7cbbf061cN43.checked E19StarGroup77d7cbbf061cN44.checked

private theorem E19StarGroup77d7cbbf061cN0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := E19StarGroup77d7cbbf061cN0.main E19StarGroup77d7cbbf061cN1.checked E19StarGroup77d7cbbf061cN40.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := E19StarGroup77d7cbbf061cN0.checked
