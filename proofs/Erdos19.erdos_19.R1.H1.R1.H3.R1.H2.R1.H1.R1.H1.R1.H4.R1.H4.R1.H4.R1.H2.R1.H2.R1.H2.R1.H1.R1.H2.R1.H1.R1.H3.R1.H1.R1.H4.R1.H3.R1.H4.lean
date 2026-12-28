import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupf0134260cd4dN0

private def H1 : Prop := ∀ m ∈ [584], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 148] ++ [m])

private def H2 : Prop := ∀ m ∈ [592], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 148] ++ [m])

private def H3 : Prop := ∀ m ∈ [580], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 148] ++ [m])

private def H4 : Prop := ∀ m ∈ [672, 704, 832, 2368, 2624], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 ([42, 148] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([584, 592, 580, 672, 704, 832, 2368, 2624] : List Nat).all (fun m => (([584] : List Nat).contains m || (([592] : List Nat).contains m || (([580] : List Nat).contains m || ([672, 704, 832, 2368, 2624] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([584, 592, 580, 672, 704, 832, 2368, 2624] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupf0134260cd4dN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupf0134260cd4dN1

private def H1 : Prop := ∀ m ∈ [672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 584] ++ [m])

private def H2 : Prop := ∀ m ∈ [800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 584] ++ [m])

private def H3 : Prop := ∀ m ∈ [1104, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 584] ++ [m])

private def H4 : Prop := ∀ m ∈ [784, 1184, 1312, 1288, 1296, 1344, 2816, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 584] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 784, 800, 1104, 1184, 1216, 1288, 1296, 1312, 1344, 2816, 3328] : List Nat).all (fun m => (([672] : List Nat).contains m || (([800] : List Nat).contains m || (([1104, 1216] : List Nat).contains m || ([784, 1184, 1312, 1288, 1296, 1344, 2816, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupf0134260cd4dN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([584] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 148, 584] [672, 784, 800, 1104, 1184, 1216, 1288, 1296, 1312, 1344, 2816, 3328] [257, 0, 801, 801, 0, 0, 8, 8, 8, 8, 8, 8, 0, 265, 809, 0, 0, 809, 809, 0, 0, 0, 0, 384, 384, 384, 480, 480, 388, 1569, 484, 484, 400, 496, 1697, 0, 408, 408, 504, 504, 1705, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupf0134260cd4dN1

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupf0134260cd4dN2

private def H1 : Prop := ∀ m ∈ [3328, 784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 584, 672] ++ [m])

private def H2 : Prop := ∀ m ∈ [1296, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 584, 672] ++ [m])

private def H3 : Prop := ∀ m ∈ [1344, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 584, 672] ++ [m])

private def H4 : Prop := ∀ m ∈ [1104, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 584, 672] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([784, 1104, 1216, 1288, 1296, 1312, 1344, 3328] : List Nat).all (fun m => (([3328, 784] : List Nat).contains m || (([1296, 1312] : List Nat).contains m || (([1344, 1216] : List Nat).contains m || ([1104, 1288] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupf0134260cd4dN1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([672] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 148, 584, 672] [784, 1104, 1216, 1288, 1296, 1312, 1344, 3328] [261, 801, 0, 8, 8, 8, 8, 8, 8, 0, 265, 809, 0, 809, 809, 0, 0, 0, 0, 384, 384, 384, 480, 388, 1569, 484, 484, 400, 2181, 408, 408, 504, 504, 1705, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupf0134260cd4dN2

namespace E19StarGroupf0134260cd4dN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(57750870107018,[(19,0x6800f01138082a402d200a880f410598024840e4057140488224410a204908818415c0c1a04950122)]),(76835941558798,[(25,0x1a003c402e102f080f8203c041d082a82034087a021484124081120a88824421a2099104788164221a104b05048221410ae060f024a)]),(10695185937296,[(20,0xd0026201b08058206c0455202a84174107a045d012e60092048901545016220b10458604c20a6049500c1)]),(55163282883091,[(17,0x1880ac2006081e8801420ca04250132601720468905c441221091023860041412024500c8)]),(2315131208212,[(15,0x60406900f4084a023cc0224097202b8a04448222109102886054110206130125)]),(107468098121878,[(11,0x6802b08078104a103d009a420914098900c410a111100c0)]),(98406872005015,[(6,0x2900f20218281c10a2061500c2)]),(84372033765529,[(10,0x304058107c041500822209108a860542082060d024a)]),(37768064230810,[(5,0x18800a013cc02640830509)]),(88949075925404,[(5,0x181029802c840a180f042b)]),(19532716971421,[(2,0x3020b4407)]),(33271413161376,[(2,0x2804d0443)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 672, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 672, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(19525251800068,[(20,0xd0036401f08078206c084d400e88014208a01648116280112078843c411e11150821828041086061100c5)]),(62304109080582,[(18,0x340139005c10360426a0094205a0425008a2815108c8604420960a17044a821140c2e048f00c7)]),(33313180550535,[(11,0x700131005840ca104d0406809340298813c221a084f0244)]),(48954760307594,[(11,0x70017020d8082a401502224057140488124141e060d024a)]),(97047371690253,[(6,0x31003808ba4035081a0a07042c)]),(50378951412238,[(9,0x18805c041d04068085120a8814c141208850307)]),(85915246625299,[(13,0x1880ac202e021690094104a04650132408d12048811c3002024500c8)]),(101396797599897,[(6,0x3800b8082a012c302a089100c3)]),(90544622353818,[(11,0x6402710018400c0425401688114108a0244809e049900ca)]),(1945037380256,[(5,0x1820aa40348086180f0443)]),(108589827294371,[(2,0x284132020)])] [(0,[(23,0x0)]),(801,[]),(0,[(22,0x0)]),(0,[(23,0x321000000)]),(0,[(18,0x321)]),(0,[(19,0x321321)]),(0,[(20,0x321321321321)]),(801,[]),(801,[]),(0,[(18,0x321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(14,0x321000321000321000321000321000321000)]),(0,[(14,0x0)]),(801,[]),(0,[(7,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[(6,0x0)]),(0,[(6,0x0)]),(801,[]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[]),(801,[]),(801,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 672, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 672, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN2.H1 := by
  intro m hm
  change m ∈ ([3328, 784] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified3328
  · exact verified784

end E19StarGroupf0134260cd4dN3

namespace E19StarGroupf0134260cd4dN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4130042188804,[(20,0xd0036401f08078206c084d0822808b402c9805c842e408b140789044421e208f088a8410c1086061100c5)]),(731458451462,[(19,0x6401710138206c084d102a840b4084a0114842e408f108c8823c3022104b050a82254108a06170247)]),(76436108551050,[(19,0x7001740078209c0836022701054805a4015101e600921038a0244112208510248440c0c1a04950122)]),(97152634073357,[(15,0x6200708078088a4035081a8109300289044422620530c038281c10a2048f012c)]),(29800992488593,[(17,0x1a00ac805e040a840f40479804481224049120c88464300611170506822340c2604870124)]),(37571083960851,[(7,0x640171015480aa02643002024500c8)]),(107868247474708,[(14,0x310038400c10660232900f4400a0425011e4097202b8a004482220510440)]),(84330220627096,[(7,0x60222804920208811c209a0a1500c8)]),(37768067354010,[(2,0x2881100ca)]),(231157311903,[(8,0xe005e0202404312048601c140e085100c0)]),(77251875650976,[(5,0x1c00a90214420a10510443)]),(71578617162020,[(2,0x3400f4082)]),(23303444126631,[(2,0x240531046)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 672, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 672, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(742195798022,[(22,0x3200b8206c085d201288094105a0225008a420120478880c423220450c088412c142e0895030b8182c091e048b00c7)]),(9132463818119,[(20,0xe002680331005840cc104520268081402998054c0124217110a88254221a110908228213c092204890124)]),(66546946352010,[(21,0x1c005d001e041b01138082a401504168111404098024840e4057140488834410a204908818415c0c1a04810122)]),(24059383425550,[(19,0x6800f20198805c205e101f04078083a080d021e408110868823c40b2110d082582824110a08570304)]),(19507167900182,[(11,0x7001f4015900bc201e081a804d20469012c5026280d00c0)]),(5207213342873,[(10,0x3800b8082a012c80822115104b86064302a025500c3)]),(88673899698460,[(10,0x31001810aa2015020e600b300290144301e085700c3)]),(52900241384094,[(7,0x7000f4017880b8a02c3016088d012b)]),(1856802433439,[(10,0x320198080a201c80862117104b8445c142e08970129)]),(29432777751200,[(2,0x260170443)]),(36394312182052,[(4,0xd00251002408f0124)]),(81688812823590,[(3,0x70002600f050c)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(24,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 672, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 672, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN2.H2 := by
  intro m hm
  change m ∈ ([1296, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1296
  · exact verified1312

end E19StarGroupf0134260cd4dN4

namespace E19StarGroupf0134260cd4dN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74395707282436,[(17,0x1a006c803e100f040d8109a084d00b26017210b9025c421e208f088a8410c108606110245)]),(109473779721733,[(23,0x7000b400b9001c4015201a84114108a0144c006421720408885c422a2095102186034220e104d050b822540c32025500c0)]),(9086466110477,[(22,0x38017a002c400e100f01174806a103504228109300990814810a40451207888544212209310298601c140e0859012c)]),(73748247067793,[(15,0x6802b20178102a103d010e2419108c8600c20920a0d0446821240c0a024500c3)]),(37573233312275,[(13,0x19005c4056081e90194088a0264c02e20470c008411c0c1e048f0122)]),(89772830773782,[(12,0xe003e402f08078206a023d009a404b120984444141a048300c0)]),(110760255619225,[(8,0xc083e020a80412020888242082060d024a)]),(20175878186394,[(2,0x301094048)]),(52900241384094,[(3,0x6040e81171024)]),(47024930142880,[(2,0x280872101)]),(90997641315491,[(5,0x18105a404d020a4041044b)]),(23303444108199,[(2,0x301150441)]),(30306409126185,[(3,0x6080e0a0f044c)]),(97994151564722,[(2,0x280851104)]),(109176069315390,[(2,0x304171106)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 672, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 672, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72213763234820,[(18,0x3400d9007c201e081b02135003a084d00b2601714078903c421e208f088a8410c108606110245)]),(21444131071493,[(18,0x340059001c04150822821140289800c842e408b110b8810c220e104d050b822540c32025500c3)]),(79895582853126,[(14,0x3200b8206c085d4012840b408c9080444062119082582254108a048f00c7)]),(68280538826119,[(24,0xe0026200b08198208c0865402684114101a024cc012421720408a054482a2215108a8825440aa110d088484114092204890124)]),(40158667285386,[(18,0x3800ba003c083602270105420aa082d02226009202b88834410a20490881828340c1a04950122)]),(105843439023117,[(10,0x310038403c045d0212408520228a04c482221130503)]),(19680672651790,[(8,0xc402d40324081120a82824112e08530307)]),(82544340090001,[(12,0xe0056802b2017880aa021c48320a0d0446821240c0a024500c3)]),(72755465257491,[(4,0xc103c50120a0900c8)]),(67500942426265,[(6,0x304058082a80248082089500c3)]),(46565230732698,[(4,0xc4006021280914027)]),(17823385397663,[(5,0x1900cc0405012a40430428)]),(14507352302503,[(2,0x3080500c5)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 672, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 672, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN2.H3 := by
  intro m hm
  change m ∈ ([1344, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1344
  · exact verified1216

end E19StarGroupf0134260cd4dN5

namespace E19StarGroupf0134260cd4dN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47679650282882,[(19,0x700274019a008c101e043301195006a404d01226009210090224501a208d08888410c111e06010120)]),(44619774763141,[(19,0x7000b400b8802c1065201a841140289802c842e408114018880c220e104d044a818640932025500c0)]),(27131948419078,[(18,0x380139005c404e1027040d810ba102d0112804521009023c440621190c088412c108a048f00c7)]),(92933077934986,[(18,0x3800ba003c0836020a9005408898024840e4057140488834410a204908818215c0c1a04950122)]),(70762146182157,[(20,0xe005e800b10038403c105d201a840d40849804c840a40852022890444226209310298600c2222088b012c)]),(19678525168142,[(9,0x1900cc205d201624150c058442c209608570307)]),(37464422071441,[(10,0x320178102a103d010e2419108c822340c0a024500c3)]),(37571092349459,[(4,0xc802d022280990888)]),(1790378226198,[(6,0x2808f4026901544826208500c0)]),(40374304936089,[(4,0xc041d009624090c08)]),(73515212159648,[(11,0x6402f100f5002a042d010e404310288603c20a208530240)]),(64943483019553,[(2,0x2a00500c7)]),(39142735359014,[(2,0x301034200)]),(39356179058088,[(2,0x3080d500b)]),(47898586978601,[(2,0x2204900cc)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 672, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 672, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(101020470912257,[(17,0x1c007c8026080f020f8087a4065101a804d140a8902440921815050a818640932025900c2)]),(56322482148356,[(16,0xc803e100f02134400a104500b26017210b9022c481e208f088a841141086061100c5)]),(48209008469509,[(19,0x6800b20038802c0415201a84114108a014481022803120c8885c220e104d044a8185c04ae025500c0)]),(834529273862,[(12,0xc404e081b02134205908048116220308258285c111608450247)]),(31775531402631,[(20,0xe0026403310058208a204d04068093300a98024842e4081110a88254221a110908228213c092204890124)]),(17871857595405,[(22,0x340058801c201e082f01174806a103504226013210a901144822221510458814c300e0a07042c8183c091e025900c5)]),(6467208915470,[(12,0xd001e101f010740429082481022817120a88164141208850307)]),(28774990184979,[(4,0xa0264300211110504)]),(9462703374868,[(12,0xe006604068801404798044812e4057140088144302a11090440)]),(64167080697242,[(2,0x340034403)]),(55813269161123,[(2,0x320032020)])] [(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 672, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 672, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 672, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN2.H4 := by
  intro m hm
  change m ∈ ([1104, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1104
  · exact verified1288

end E19StarGroupf0134260cd4dN6

private theorem E19StarGroupf0134260cd4dN2.checked : E19StarGroupf0134260cd4dN1.H1 := E19StarGroupf0134260cd4dN2.main E19StarGroupf0134260cd4dN3.checked E19StarGroupf0134260cd4dN4.checked E19StarGroupf0134260cd4dN5.checked E19StarGroupf0134260cd4dN6.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupf0134260cd4dN7

private def H1 : Prop := ∀ m ∈ [3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 584, 800] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104, 1344], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 584, 800] ++ [m])

private def H3 : Prop := ∀ m ∈ [1216, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 584, 800] ++ [m])

private def H4 : Prop := ∀ m ∈ [1296, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 148, 584, 800] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1104, 1184, 1216, 1288, 1296, 1344, 3328] : List Nat).all (fun m => (([3328] : List Nat).contains m || (([1104, 1344] : List Nat).contains m || (([1216, 1184] : List Nat).contains m || ([1296, 1288] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupf0134260cd4dN1.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([800] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 148, 584, 800] [1104, 1184, 1216, 1288, 1296, 1344, 3328] [8, 8, 8, 8, 8, 8, 0, 265, 809, 0, 0, 269, 809, 0, 0, 0, 384, 384, 384, 480, 480, 388, 388, 484, 400, 1697, 408, 408, 504, 504, 1705, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupf0134260cd4dN7

namespace E19StarGroupf0134260cd4dN8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(24436647564292,[(18,0x3400d8403c1036042701154400a104500b25005210b9022c422a208f0a028410c1086061100c5)]),(111626924137354,[(20,0xd001e041b01138082a203d0416811128039401450122209108488224410a204908818415c0c1a04950122)]),(65121011511440,[(24,0xd0026201b0805820cc0455202a8419410ba040d012e50132048901545016220b10818822c3026141908298183c092a024f00c8)]),(2315164467732,[(21,0x1a001c4056040701194101a0425011e501521019025c80ae2811110588214408e181508848282c110206130125)]),(94272923938966,[(10,0x308078206c0826022e90114207a01348412404b0888)]),(98407947182487,[(13,0x18809c102d080a820f4087a026440a2141308228281c1132084900c2)]),(79406653124761,[(9,0x1480ca01045022220910838605414220891024a)]),(40527583794586,[(4,0xc40061002804f1025)]),(27652690991388,[(6,0x2880520218882c220a08570249)]),(32180491468192,[(2,0x242030240)]),(92683929115174,[(4,0xc400d200288090428)]),(68285975202225,[(2,0x290071028)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 800, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 800, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN7.H1 := by
  intro m hm
  change m ∈ ([3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified3328

end E19StarGroupf0134260cd4dN8

namespace E19StarGroupf0134260cd4dN9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44930913156482,[(21,0x1c009d006680230407810cc0465402690134048a010c84024089140688414411a141708888410c111e06010120)]),(71715664466948,[(18,0x3400d9007c2036100f040d8106a801d08328059210b9025c411e141108218222c1086048b00c5)]),(49017821274245,[(19,0x7000b400b8802c1065201a841540289085c8102280311018841c220e104d044a818640932025500c0)]),(91283827270538,[(18,0x3800ba003c0836022701055005a402ca00a4207202b8a0244112208510248440c10ae04950126)]),(37573248221715,[(18,0x3200b880ac103d202a840f408ca0264a02a408d140b8885c4222209708848211c0c1e048f0122)]),(99200194621974,[(13,0x18403c10352022840f4047a012ca02a404b1080850442222024b00c0)]),(18856530860316,[(14,0x30817810ac0405081a81074046901444416180f0a09818540926024300c3)]),(76263991229088,[(18,0x38015900bc403e200aa0054085a021d009a420320429010c412e20510c078503c20a208870302)]),(67692499587361,[(2,0x25015044c)]),(63815983843757,[(4,0xc2026081e204500c0)]),(76521991274798,[(5,0x18204a1004421e204f0c09)]),(40564399577143,[(3,0x6802a81170c06)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 800, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 800, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(62523099200898,[(20,0xe004e803340118203c086602329013404890804811221051046881443022141708888410c10a206010120)]),(71715647558660,[(17,0x1a006c803e100f040d8109a106504268059210b9022c411e141108218284c1086061100c5)]),(36127580631309,[(22,0x380179008c400e100f04178088a400d081a8211280290814442a211310888824440a620510c018281c10b2025900c8)]),(75947270323345,[(14,0x320178102a103d040a8087280b8846430061049050682234109206050122)]),(63961510511123,[(19,0x6401710158207a4025083282094088a0425013250151088882343012110905048211c0c1e048f0122)]),(99221668934166,[(19,0x7001f40158403c10352022840f4104a023d009a4215202588404410a180d0a01844441412048300c0)]),(33227080806553,[(15,0x70017020f8082a406500965003204a88824408218150a068446420b20891024a)]),(20186618680730,[(11,0x6800710018400a04250126804f20418812c283210530443)]),(106817528191260,[(8,0xc0856020282054082a02348086220b030a)]),(49773709212320,[(5,0x1900bc4015020a42032021)]),(5593710219553,[(2,0x340171104)]),(23377540943011,[(3,0x484024059044b)]),(83956555555878,[(2,0x3040d0444)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 800, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 800, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN7.H2 := by
  intro m hm
  change m ∈ ([1104, 1344] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1104
  · exact verified1344

end E19StarGroupf0134260cd4dN9

namespace E19StarGroupf0134260cd4dN10

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(106503563918722,[(19,0x700274019a008c101e043301195009a024484024089140688414411a141708888410c111e06070120)]),(77161565559812,[(20,0xd0036401f08078206c084d400e8213402c94014810e404714078843c411e140708218210c0c22048b0243)]),(56084390288266,[(20,0xe002e800f020d8089c0415082a820b40889401ca00a4057140488424410a204908818415c0c2a04950122)]),(106427638886669,[(18,0x320118801c201e082f01114206a08450212500521028885442222091102988144140e025900c8)]),(19013187516689,[(16,0xe0056802b2015880aa103d042e8087280b9021c20920a0d0446821240c26049300c3)]),(37573249040915,[(6,0x28119404c90234408e14150446)]),(49873432630682,[(16,0xd000e402710018400c04254022809340279020c440a141908848414c140a0887024c)]),(32180449524384,[(10,0x310055002a042d009a420320218a04c281e08450240)]),(23804374077729,[(7,0x70017021740248a0644412141500c7)]),(23377540648099,[(6,0x2a003202c84454112e084b00c2)]),(45980653988132,[(2,0x308072024)]),(13519175787558,[(5,0x18081a024c80920a190424)]),(62313988391850,[(3,0x48092220f0424)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 800, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 800, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(106537923788162,[(19,0x7002740118203c08654026881540489405c84024089140688414411a111708888410c111e06010120)]),(42080272555012,[(20,0xd0036401f08078206c084d400e8801402c940148116408720238a03c421e208f08218210c0c22048700c5)]),(66701484967942,[(22,0x3200b8809c1036042ea0094404a082d01168045280890804811e2203108c881143022104b050b822540c16048b00c7)]),(2775808811914,[(23,0x7001740078809c0836020aa0094105a042d0096500521039015c5012220d10448821440921103082b81834092a024d0122)]),(20230428465678,[(12,0xd001e403310078407a806504062085102c8442c14120857024a)]),(27603131054353,[(10,0x38015a00ac805d011e40490c0182834111a084d0124)]),(38221745883668,[(15,0x610030403808ca2005021e808528019025c808622110c0a8282c110208470125)]),(9226859708569,[(5,0x1c0058825c302a025500c3)]),(26595856066975,[(2,0x320194080)]),(49773742766752,[(2,0x242030422)]),(108139769776557,[(2,0x30809210a)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(24,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 800, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 800, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN7.H3 := by
  intro m hm
  change m ∈ ([1216, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1216
  · exact verified1184

end E19StarGroupf0134260cd4dN10

namespace E19StarGroupf0134260cd4dN11

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1346903380996,[(16,0xd0036401f08078206c084d0822808b402c9085c8116208f0a088410c1086061100c5)]),(4042203936774,[(19,0x68027200b8206c084e022688094205a0225008a5011210b8a054423220450c088503420960a17030b)]),(73693798144906,[(19,0x7001740078106c044e020a880f28039401480ae2809108488224410a204908818415c0c2a04950122)]),(71311952720141,[(19,0x7002f20178801c201e082f02178088a4035081a81092802908144226209310298281c10b2025900c8)]),(81553696555539,[(17,0x19005c4056081e90094404a103d02328109404c882343012110905048211c0c1e048f0122)]),(107868247704084,[(20,0xc800e200708018101c04651002810940479405484164097202b8a004408e181508848282c110206130125)]),(2464687338006,[(16,0xe003e802b08078206a4045081e804d210a9023480aa280d0a01844440906024b00c0)]),(14689058968986,[(7,0x6800710014084a013c2832104f0443)]),(76160953957792,[(7,0x7002a4085108b88414301e088700c5)]),(6884867509411,[(3,0x5202a840b044b)]),(72918688704804,[(2,0x2880100c9)]),(27523266847017,[(2,0x30401044c)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 800, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 800, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(54123458892804,[(17,0x1a006c803e201b08078206c084d10028411402c9085c8116208f0a08841141086061100c5)]),(18535394586893,[(19,0x7002f20118801c201e082f01114806a1035042250052102888544116205310288281c10b2025900c5)]),(10010305378577,[(17,0x1a00ac80560826840f410ba021d00925017204890124300610490506822340c2604870124)]),(28777137668627,[(17,0x19005c4056081e90094404a103d04128099280a88234301214150884828240c1e048f0122)]),(11111971045908,[(27,0x700334003880ac400e100304038101c04651002808f280b9400c84064097202b9010c5002220b1023860542806110908218282c110206030121)]),(111292406444185,[(7,0x6020a840b40258a0444412181500c3)]),(67465617087898,[(5,0x18400c0404440a204b024c)]),(2872487486110,[(5,0x18103a0144502e11150246)]),(109632530721183,[(8,0xc04050426809520218a02c221e085100c0)]),(23384395812256,[(4,0xe0054841208450240)]),(76512210211105,[(4,0xc085d202a4083140c)]),(58549029178531,[(3,0x5202a4059044b)]),(30835768271910,[(2,0x240491049)]),(39376664597049,[(2,0x34017480a)])] [(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 148, 584, 800, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 148, 584, 800, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 148, 584, 800, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN7.H4 := by
  intro m hm
  change m ∈ ([1296, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1296
  · exact verified1288

end E19StarGroupf0134260cd4dN11

private theorem E19StarGroupf0134260cd4dN7.checked : E19StarGroupf0134260cd4dN1.H2 := E19StarGroupf0134260cd4dN7.main E19StarGroupf0134260cd4dN8.checked E19StarGroupf0134260cd4dN9.checked E19StarGroupf0134260cd4dN10.checked E19StarGroupf0134260cd4dN11.checked

namespace E19StarGroupf0134260cd4dN12

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 264,
skip 808,
finish [(55925987229058,[(19,0x700274011880cc2066080f0219808ca804d01226009210090224501a208d08888410c111e06010120)]),(39846872914948,[(18,0x3400d9007c2036100f040d8106a803d400e8059300b9101c481e208f08218222c1086048b00c5)]),(81007976237062,[(19,0x6401708138206c085d0232808940229404488024201140a8880c423218110825821140c16048b00c7)]),(84809147239306,[(21,0x1c005d001e041b01055004a04450102500522039081c8102220d10428812422060857030681254049a024500c0)]),(107072494546318,[(16,0xc80662017080f8083a043c88024081120a88824411e20590c05844340c1204950124)]),(40762906623121,[(16,0xd0056402f10158102a021ca02e4087202489064423218030446821240c0a024500c3)]),(20187195441683,[(3,0x602165015104b)]),(99243969923604,[(17,0x1c00cc2006083301195001a043c8406405714008904444222109102886054221208810242)]),(11425882996889,[(4,0xc041500824041104b)]),(67466689072538,[(4,0xc400500a240830884)]),(31017524046239,[(2,0x281013001)]),(41524148255392,[(2,0x260170c07)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 808,
skip 808,
finish [(46594512174337,[(15,0x7001f20098203a4065009a4407140a8814c302a104b0429818640932025300c2)]),(31033605794820,[(19,0x6401b100d8406c201e081b020d8086a022d00b2601722039085c81162411104785044111608430245)]),(44619774730373,[(22,0x38005a005c40160832900d420ca105500a24419210590204480622170c0685034220e104d044a818640932025500c0)]),(1946260187142,[(13,0x18409c084e0226840b404490804811628151101850342096084500c7)]),(27927173629319,[(19,0x7001320198802c10450822809330049405c842e4081140a89054442a2095102a84424208a04890124)]),(94034737046410,[(14,0x3800ba003c083602270105480598024a00a28091042881242206060d0122)]),(1519809243662,[(11,0x6102f080f8083a402ca002208f102c8602c282a08970307)]),(28777137668627,[(4,0xa0264c02e18150307)]),(99072154552852,[(16,0xe0066400710038400c106604070119480aa023c80ae2801110186054221208810125)]),(88102007452182,[(9,0x1a00aa023d00965015202a8904c410a141100c0)]),(108533019097503,[(3,0x5081240430304)]),(22387921455776,[(4,0x9010c221e08450240)]),(91535854341283,[(4,0x9800ca02a084b00c2)]),(46502972132776,[(2,0x340090421)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(2614047067393,[(15,0x6401304078107a402d009a4407140a8814c302a104b0429818640932025900c2)]),(11945564061058,[(20,0xe004e802308198203c0866023290134047980248402408920218a034411a141708888410c111e06010120)]),(90799334957189,[(21,0x1c002d002e200b04194806a041d00a2600b22059085c81022803110186054222a104d044a818640932025500c0)]),(1843180685318,[(20,0xe004e401708138206c085d01128045280890804811e2815110188464408a18110a068412c0c16048b00c7)]),(58298478437258,[(16,0xe002e800f01138082a0204c012500522039081c4112208510248440c10ae04810126)]),(73510975583245,[(15,0x6800b10038403a400d02125011220290114442a211310498814c3006048b012c)]),(38609752572436,[(13,0x19001c400e040701194087a0214a02a405711018811c302a11090440)]),(17733346636310,[(4,0xa043c80aa141100c0)]),(107993868963993,[(5,0x18083a012c420e20970448)]),(89223663900956,[(4,0xa041c44162105042b)]),(81139057108006,[(3,0x6200614050424)]),(81687410118056,[(2,0x240850421)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 479,
skip 479,
skip 387,
skip 1568,
skip 483,
skip 483,
skip 399,
skip 495,
skip 1696,
finish [(81778883743233,[(16,0xc2056080f020f5006a402d0202804d2203890644432210108258225410a6061900c2)]),(45961085036550,[(20,0xe0026081b02134205a0225008a5011220090804811e28151101884643022140d08258222c108a048f00c7)]),(49502368637834,[(21,0x1c009c1056041b01138082a402d0222500522039081c5012220d10448821440921103042b81834092a024d0122)]),(6846895206544,[(23,0x6201b0805820cc0455202a81034048a011ca02644092048901545016241911058840c411618130a0c8414c092a024f00c8)]),(17754816754198,[(12,0xe003e100e90114047a012c842a408d202a8904c222206030241)]),(39584133718423,[(12,0xc404e041701178082a1014840a4043104c8604c113208490303)]),(81571230159001,[(3,0x422320891012a)]),(57268289448351,[(10,0x3100f8080a802d010a420320218812c300e025300c0)]),(74289569354017,[(5,0x15002a1004208e04810126)]),(55025714682406,[(3,0x610228401088a)]),(71681940020135,[(2,0x2a0090a0c)]),(63785986592168,[(3,0x5402e50092041)]),(29172525898025,[(6,0x2a00d420388124280a1105044c)]),(13300072677678,[(2,0x240971027)]),(58390370552241,[(2,0x308031028)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 407,
skip 503,
skip 1704,
finish [(50667063517317,[(21,0x1a00ac40160832900d420aa041d00a2441921059022c50062403110186034281a11070826822540932025500c0)]),(58298478437258,[(19,0x6800f02138089c04152016600928029101c840e280910448821440921103042b81834092a024d0122)]),(13576873522189,[(23,0x6800b10178403c105d201a840d408498014a022440f210a901144822221510898824c40a618030445821640c1e048f012c)]),(12344452301712,[(21,0x1a004c404e100b04198086a10650122804730049404c88124091202a8a02c4416208b0c098506420a6061900c1)]),(55165455532563,[(10,0x30801404c90234482e2109102385054221210470122)]),(2315131437588,[(13,0x18101c0465021e808f280a9085c812e4057120888424302a11090440)]),(111316330098838,[(5,0x18104a103d0096140300c0)]),(101156768096663,[(6,0x3020b404c85054208a084900c2)]),(28829031764121,[(2,0x2804b108a)]),(71586645562781,[(2,0x240850420)]),(4629203823007,[(2,0x2204b00c0)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 584, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 584, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 270,
skip 808,
finish [(68570412770690,[(18,0x38013a008c101d080e809130049080481124043140688804411a141708888410c111e06070120)]),(101419529706500,[(22,0x3200d8806c201e081b02138086a084d010e8059402391044880e408b12088823c410e204708238284c1086061100c5)]),(30656759629191,[(21,0x1c004c8066200b0411810ca104504068093402998024a02e4417210b8a054442a2095088484114092204890124)]),(90186464697226,[(17,0x1c005d001e022701054105a015cc00e500521068a03c441220490881828340c1a04950122)]),(24503287100429,[(16,0xd001620070807808ba103504225011210a901144822221510298281c091e025900c5)]),(1539136592398,[(17,0x1900cc401e101e820328009100484122415110488164282a110b082582824112e0853024a)]),(13824865450257,[(7,0x7002b40154207a021cc022084900c3)]),(28777137668627,[(2,0x3800b120b)]),(10734685014548,[(10,0x308018101c0465011e6017202388144282614030440)]),(101018844147865,[(4,0xa012c281a089100c3)]),(71041000612510,[(2,0x2280900cb)]),(19536065792672,[(2,0x320172021)])] [(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 808,
finish [(42182132645250,[(17,0x1c009d0046080f0219808ca023c8402408920218a034411a1407088884144111e06070120)]),(17773175883782,[(22,0x380139005c204e081b02174105a04650116600128089100484022203108c850342096089504228182c091e048b00c7)]),(12755335939463,[(20,0xd0066200b08198208c086502268081402998024a02e4417210b90204502a2215104a84424208a04810124)]),(61719421459338,[(20,0xe002e800f020d8089c04150416600728029101c841a4081104288124220610570506818340902024500c0)]),(22620960569617,[(14,0x34015900cc805e082682174085a021c810e2119082482834109206130124)]),(37121546406420,[(14,0x320038801c20060232810f40429011c440620470a0984424141608810242)]),(22702623568406,[(10,0x320174104a013480aa280d0a01844441096060900c0)]),(106344604119193,[(7,0x6080b010540258841c40820a110448)]),(64716838032794,[(3,0x620028205030c)]),(106815917512988,[(2,0x240431082)]),(27652664774945,[(3,0x62012210500c7)]),(45367773203619,[(2,0x310150425)]),(80039629366310,[(2,0x301030424)]),(71728556704682,[(2,0x2208d0424)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 1568,
skip 483,
skip 483,
skip 399,
skip 495,
skip 1696,
finish [(47939708028295,[(25,0x1c004c401610330411810cc0435402684114101a044d01268053280b9105c842e4081140a8a024442a2095088484114092204890124)]),(56084390288266,[(17,0x1c005c1056020a84154105a0444a00a4407140488424410a204908818415c0c1a04950122)]),(45416653560334,[(20,0xc401e102f080f500ca080c8802420920408a064482a22091047850542216104b05048225c10ae060f024a)]),(799581253776,[(23,0x6201b0805820cc045508328217410aa045d012e8047280991024812240551405890644416210310458506420a6024f00c8)]),(28247073653653,[(11,0x70012840140209403c8426404b12018845c221e0a190422)]),(22702526804502,[(10,0x3800f8201a043d011e4215202a850441096048300c0)]),(57038379561113,[(15,0x7001704058107c04154012840b4083a012ca00621070a06828441122025500c3)]),(82310099199386,[(8,0xc40061002809320418812c28320a070443)]),(55619022006687,[(10,0x302138080a021484264043120b8812c10a2060900c0)]),(80552256143651,[(5,0x15005a014c808208970303)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 407,
skip 407,
skip 503,
skip 2190]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 584, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 584, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN1.H3 := by
  intro m hm
  change m ∈ ([1104, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1104
  · exact verified1216

end E19StarGroupf0134260cd4dN12

namespace E19StarGroupf0134260cd4dN13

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
finish [(71717677734916,[(20,0xd0036401f080d8403c1036041aa00f5003a0164880e4097140089044411e141108218222c1086048b00c5)]),(30430458130438,[(20,0xc804e401708138206c084e0226840b408ca0225008a501122008a054423218110a068412c108a048f00c7)]),(73141868635018,[(20,0xe002e800f020d8089c04152016841528029101c5012211110448821440921103042b81834092a024d0122)]),(72411443507469,[(17,0x1c00bc400e100f04178088a400d081a50052202890444226209310298600c1116025900c8)]),(23269654710798,[(16,0xc8066201708178407c041d20164081140c8814c282a110d08258225c10ae060f024a)]),(40322027291155,[(13,0x19005c4056081e840f408ca0264811a241710848825c2212060f0122)]),(100746382782998,[(18,0x3800fa00ac201e081a90114087a023d0096408d202a8a034482621011042850442222024b00c0)]),(39824148041881,[(11,0x7000b01074083a012c812e24090c0a841641122060d00c3)]),(72249135376799,[(13,0x1a00cc8066201f02138080a802d010a404310258601c110a06090129)]),(26783887604384,[(7,0x6200a84014085a0134808620510240)]),(63844208875809,[(4,0xa8015080211150823)]),(44091405197604,[(2,0x2a0092807)])] [(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(20,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 264,
skip 800,
finish [(36582714416132,[(19,0x6801b200f8403c10360426a0074400a0164880e408b14008903c421e208f0821828041086061100c5)]),(65602643963910,[(21,0x1a009c802e081b02135004a082d0212808b40229404488022815108c86044142e089504228185c0c16048b00c7)]),(2775271941002,[(12,0xe002e2027010540889101c5012204908818415c141e060d024a)]),(2042699329805,[(15,0x7002f10038403c04450422805922028904440a618070448821440916025900c8)]),(108653042519438,[(5,0x1900cc041c482a0885024a)]),(49045793552657,[(12,0xc805e202b0413410ba021c812240490c018225c0c0a048700c5)]),(18979622898196,[(12,0xe0066200708018101c04654006880140849015c50020a0b0423)]),(67465615588762,[(2,0x28811024c)])] [(0,[(23,0x0)]),(801,[]),(0,[(22,0x0)]),(0,[(23,0x321000000)]),(0,[(18,0x321)]),(0,[(19,0x321321)]),(0,[(20,0x321321321321)]),(801,[]),(801,[]),(0,[(18,0x321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(14,0x321000321000321000321000321000321000)]),(0,[(12,0x0)]),(801,[]),(0,[(12,0x0)]),(801,[]),(0,[(7,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[]),(801,[]),(801,[]),(0,[]),(0,[])],
finish [(110901610429826,[(17,0x1c009d0046080f0219808ca024481124043140688414411a141708888410c111e06070120)]),(71648975035396,[(21,0x1a006c803e100f040d8109a801d04268059280b91044880e4097140089044421e208f082182804108606110245)]),(28399602894215,[(21,0x1c004d0066200b0411810ca804d0406809340279405c882e4081140489044412a205508848213c0912024f0124)]),(57183901916042,[(20,0xe002e800f020d8089c0415082a820b408894014880e280910848821440921103082b8283c0c1a04950122)]),(111925138403597,[(14,0x380178801c201e022e840d2802910144822205305038224410a2025900c8)]),(23288982051342,[(13,0x1900cc401e101ea01941018814c282a110d05048225c10a6060f0129)]),(19562943330577,[(14,0x34015900bc40560826840f410ba021c812221190824828341092060500c3)]),(40322028110355,[(7,0x6202b040f408c90234482e14150446)]),(66384228397209,[(8,0xc083e020aa009402589034281a089100c3)]),(49874506179994,[(8,0xc804e200308014102a024c809e0a07024c)]),(19472577243551,[(5,0x150059010c5016241700c0)]),(26684049005216,[(5,0x1900aa1005021640430422)]),(74999970534447,[(2,0x3080b408a)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 268,
skip 800,
skip 800,
skip 800,
finish [(71614615165956,[(22,0x3400d9007c201e081b02134803a084d010e8059402391044880e408b10878821c408e14110821828041086061100c5)]),(83228517312518,[(19,0x68027200b8206c084e0226840b4022940448802408b108c86044209608950445821140c1a048f00c7)]),(74243528792970,[(10,0x3800b9009c204d082a820b2203881242206060d024a)]),(10838792352013,[(16,0xe005e200701114806a10350422500522028903c40a61807050a8224410a2025900c8)]),(75396441432337,[(12,0xd0056402f04134102a043d010e180305068221c109206050249)]),(40330602840595,[(6,0x31015408891024282a060f0247)]),(88123538160150,[(13,0x1c007c805e100f040d4207a08250202808f202a8500c141a048300c0)]),(31028057551001,[(3,0x6020a140d0448)]),(23485152050586,[(6,0x310018084a013c809e0887030c)]),(29432744188576,[(2,0x240430c07)]),(2295175336225,[(4,0xc085d202a40470240)]),(85872234801444,[(2,0x302094082)])] [(0,[(23,0x0)]),(801,[]),(0,[(20,0x0)]),(0,[(21,0x321000000)]),(0,[(20,0x321)]),(0,[(21,0x321321)]),(0,[(22,0x321321000321321)]),(801,[]),(801,[]),(0,[(15,0x321000321000321000321000321000321321321)]),(0,[(18,0x321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(12,0x0)]),(801,[]),(0,[(11,0x0)]),(801,[]),(0,[(7,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[]),(801,[]),(801,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 479,
skip 479,
skip 387,
skip 483,
skip 483,
skip 495,
skip 800,
skip 407,
skip 407,
skip 503,
skip 503,
skip 800,
skip 800]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 584, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 584, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 268,
skip 808,
finish [(102669604142337,[(17,0x1c007c8026080e880d410ca0265009a4407140a888242216104b050a818640932025900c2)]),(30484118279172,[(20,0xc8036201b08078206c084e021a8801402c9805ca02e441122039085c811624111047841141086061100c5)]),(4143135959046,[(19,0x64017040d810bc044d041280894022910048402408b140a8880c302a104b044a8222c108a048b00c7)]),(30675868800391,[(19,0x7001310058208a204d04068093300a98024a02e4417210b89054412a205508848213c0902024900c0)]),(44373783223309,[(19,0x7002f40058801c201d041a8059300994044810a240f110a8824c40a61807082c82854108e048b012c)]),(4837671475726,[(11,0x6200f080f40429400481022817120a88164221608850304)]),(10560698726673,[(17,0x1c00ad0056402f10158209a085d011e6011202489064440a18030506822340c0a04930124)]),(11352698702356,[(9,0x1a001c20060407011944009015c808628010121)]),(93174359405078,[(5,0x1a00a90154410a111100c0)]),(97737545744537,[(2,0x301050507)]),(70492452594334,[(4,0xc081e022e2049088a)])] [(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 808,
finish [(102350786792705,[(15,0x6401304078107a0405010a804d28019100c810622091080882144092104b050a)]),(67475196231042,[(22,0x38013a008c2066080f0119404898024840240892021890344222208d10288604422221043050a8225410a206010120)]),(72763519048708,[(20,0xd0036401f08078206c084d04268087402ca011cc02e441122038903c421e208710238410c108606110245)]),(9189545358349,[(23,0x7002f40058801c201d042281094045a0164c0265011220290814810a40451207888544212209310298601c140e048b012c)]),(42201325283854,[(16,0xc801e201701074101a043d010a440121048886440b2180b08868221410ae0609024a)]),(72648743828625,[(16,0xe0056802b2017880ac0815040a501720248906430060a0d0446821240c0a024500c3)]),(93071365657110,[(7,0x6802b08078206a01348806111100c0)]),(27368801501337,[(5,0x18082a01044412104100c3)]),(21835883046298,[(4,0xa01444096088700ca)]),(23253029148956,[(4,0xc0854c016110500c3)]),(46475174328992,[(2,0x2420300c3)]),(94602082273709,[(2,0x301052808)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 1568,
skip 483,
skip 483,
skip 399,
skip 495,
skip 1696,
finish [(94973828048385,[(17,0x18203c083d401a880d4080a0134880e4053120488864420220490c0a8412c142a089500c2)]),(39213694568454,[(26,0x3800b8809c1036081702178105a802d1012820b4045a0114a022440121009023c48162203108c8822c3022104b044a821140c16048b00c7)]),(52785855404938,[(20,0xe002e202704138089c041504168111280394014880e280910848821440921103082b81834092a024d0122)]),(26770982122509,[(16,0xe005e20068211408494044842a404512088824c40a618070503821640c1e048b012c)]),(50997401529742,[(20,0xc203e041301074101a043d010a440120409014c482a2209104c88164221a104b0504822140c1204950124)]),(30994909528981,[(10,0x308054083a0104a01e421320499012c502e21170887)]),(22805698064918,[(4,0xc201d010a280d00c0)]),(79939201269913,[(10,0x3020f8082a8025008228110c0a844640c1a025500c3)]),(83408534201754,[(6,0x308018084a802d10221109024c)]),(54702046488991,[(2,0x301012109)]),(92646887194915,[(2,0x211050425)]),(49588451715364,[(2,0x288010124)]),(57840612116913,[(2,0x301150424)])] [(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 407,
skip 407,
skip 503,
skip 2188]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 584, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 584, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 479,
skip 387,
skip 387,
skip 483,
skip 399,
skip 495,
skip 1696,
finish [(79580665783809,[(15,0x6102b04078107a4065101a821740269101c442e2049082582854112a061900c2)]),(35365403576326,[(22,0x3800b8205c085d1012820b4045a0114a0224201110188464408a18110a068412c142e0895030b8182c091e048b00c7)]),(56788798413706,[(19,0x7001704158089c0415100a820b40409401c880e408111048812422061057030681254049a024500c0)]),(105802941214864,[(15,0x6201b0805808aa40550206405514058840c3026141908298183c092a024f00c8)]),(55958221030293,[(16,0xe0026100b01074800a08350122804122019012c500a21070887821140c06048300c6)]),(24041618649238,[(5,0x182069082480aa28130888)]),(37934866375063,[(11,0x6080b010540829081480862207102885054140e08990424)]),(59615359938713,[(6,0x244030c0a8446414220891012a)]),(98569580370204,[(4,0xc0855100a4043042b)])] [(0,[(23,0x0)]),(0,[(20,0x885000000000000000)]),(0,[(22,0x885000000000000000000000000000000000000000000000000000000000000)]),(0,[(21,0x885000000000000000000000000885000000000885000000000000000000)]),(0,[(18,0x885000000000000000000000885000000885000000885000000)]),(0,[(19,0x885885000000000000000000000885000000000000000000000000000)]),(0,[(18,0x885885000000000000885000885000885000000885000000000000)]),(0,[(16,0x885000000000000000000000885000000885000000000885)]),(0,[(16,0x885000000885000000885000000000885000000000885000)]),(0,[(17,0x885000885000000000000885000000885000000885000885000)]),(0,[(16,0x885000885000000000885000000885885000885000885000)]),(0,[(15,0x885885000000885000885000885000885885000885885)]),(2181,[]),(0,[(15,0x885885885885885885000885885000885000885885000)]),(2181,[]),(0,[(15,0x885885000885885885885000885000885000885885000)]),(0,[(11,0x885885000000885885885000885885885)]),(2181,[]),(2181,[]),(0,[(11,0x885885885885885885000885885885000)]),(2181,[]),(0,[(5,0x885000885885885)]),(2181,[]),(2181,[]),(2181,[]),(0,[(4,0x885885885885)]),(2181,[]),(2181,[]),(2181,[]),(2181,[]),(2181,[]),(2181,[]),(2181,[])],
skip 407,
skip 407,
skip 503,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 584, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 584, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 479,
skip 387,
skip 483,
skip 483,
skip 399,
skip 495,
skip 1696,
skip 1696,
skip 407,
skip 503,
skip 503,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 584, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 584, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 479,
skip 387,
skip 483,
skip 483,
skip 399,
skip 495,
skip 1696,
skip 1696,
skip 407,
skip 503,
skip 503,
skip 808]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 584, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 584, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 479,
skip 387,
skip 387,
skip 483,
skip 399,
skip 495,
skip 1696,
skip 2182,
skip 407,
skip 407,
skip 503,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 584, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 584, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 407,
skip 407,
skip 503,
skip 503,
skip 1411]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 584, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 584, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 584, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 584, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 584, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN1.H4 := by
  intro m hm
  change m ∈ ([784, 1184, 1312, 1288, 1296, 1344, 2816, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified784
  · exact verified1184
  · exact verified1312
  · exact verified1288
  · exact verified1296
  · exact verified1344
  · exact verified2816
  · exact verified3328

end E19StarGroupf0134260cd4dN13

private theorem E19StarGroupf0134260cd4dN1.checked : E19StarGroupf0134260cd4dN0.H1 := E19StarGroupf0134260cd4dN1.main E19StarGroupf0134260cd4dN2.checked E19StarGroupf0134260cd4dN7.checked E19StarGroupf0134260cd4dN12.checked E19StarGroupf0134260cd4dN13.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupf0134260cd4dN14

private def H1 : Prop := ∀ m ∈ [672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 592] ++ [m])

private def H2 : Prop := ∀ m ∈ [800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 592] ++ [m])

private def H3 : Prop := ∀ m ∈ [1184, 1288, 1312, 1344, 2368, 2816, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 592] ++ [m])

private def H4 : Prop := ∀ m ∈ [776, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 592] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 776, 800, 1184, 1216, 1288, 1312, 1344, 2368, 2816, 3328] : List Nat).all (fun m => (([672] : List Nat).contains m || (([800] : List Nat).contains m || (([1184, 1288, 1312, 1344, 2368, 2816, 3328] : List Nat).contains m || ([776, 1216] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupf0134260cd4dN0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([592] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 148, 592] [672, 776, 800, 1184, 1216, 1288, 1312, 1344, 2368, 2816, 3328] [257, 801, 0, 801, 801, 0, 0, 8, 8, 8, 8, 8, 8, 8, 265, 809, 0, 0, 809, 809, 0, 809, 0, 0, 384, 384, 384, 480, 1667, 388, 1569, 484, 0, 400, 496, 1697, 0, 408, 408, 504, 504, 1705, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupf0134260cd4dN14

namespace E19StarGroupf0134260cd4dN15

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 260,
skip 800,
finish [(92224361112833,[(16,0xc8026080f020f5006a4065101a8085402690214481220490c0a8214c0932025300c2)]),(72233087835140,[(17,0x19006c4036100f040d8109a801d10028411402c9022c481e208f088a824541086061100c5)]),(83222940657157,[(12,0xd0016020a900d4208a084500a22217102184134122a061900c0)]),(71031482853382,[(18,0x340139005c10360426a0094204a0114502a22030c088412c122a08950445821140c1a048f00c7)]),(33072528164231,[(11,0x700131005840cc04651026820340498a024221a090b0244)]),(50192247772042,[(11,0x7001740078809c0836020a90054105a044410ae060d024a)]),(46064656751118,[(8,0xc402d04068085120a88164302e08850307)]),(46573343048211,[(4,0xc202e081e81190c00)]),(107583970718230,[(10,0x3800f8403c10352022810f40479012c500e090100c0)]),(92531985100953,[(4,0xe002e020a18150448)]),(64053264045466,[(2,0x29011044a)]),(73240418126496,[(9,0x1900ac4015400a820d40859010c301e06050240)]),(107514628413729,[(2,0x2810b044c)]),(103533075202594,[(4,0xc0465080240530446)]),(91032000988323,[(2,0x3020b2020)]),(2446666310694,[(2,0x28809202b)]),(29421609171373,[(2,0x340094403)])] [(0,[(23,0x0)]),(801,[]),(0,[(22,0x0)]),(0,[(23,0x321000000000)]),(0,[(18,0x321)]),(0,[(19,0x321321)]),(0,[(19,0x321321321)]),(801,[]),(801,[]),(0,[(18,0x321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(14,0x321000321000321000321000321000321000)]),(0,[(14,0x0)]),(801,[]),(0,[(7,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[(6,0x0)]),(0,[(6,0x0)]),(801,[]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[]),(801,[]),(801,[]),(0,[]),(0,[])],
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 7,
skip 264,
skip 808,
finish [(39448742503681,[(14,0x320098203c083d010a804d20818a0544812210110248412c122a08530129)]),(72233090456580,[(17,0x19007c201e081b02135003a084d00b26017208a9025c481e208f088a8410c122a08430308)]),(79827576399878,[(18,0x3200b8206c084d401284094047a01148202408b11018846420960915044a8222c108a060d0247)]),(33072528184711,[(19,0x700131005840ca805504068093402798054c012281512088825440aa110d088484114121604890124)]),(38887373742986,[(20,0xe002e800f10138082a105504166009208390204441a208910428812422061057048881854092a024d0122)]),(19298420824590,[(12,0xc402e101e840320408a064482a2209102c8442c112e08570307)]),(82819217996945,[(16,0xe0056402f10158102a103d040a6019120c88864423210490446821240c0a024500c3)]),(46401545110035,[(13,0x19005c4056081ea00940889805c502e241711048825c108e024500c8)]),(37215293420054,[(18,0x3800fa00ac201e081aa0134207a0405011e804d20469012c501a24131042844442096084b00c0)]),(67260424257689,[(10,0x3020f8082a80250082404111048841c120e08950306)]),(46461077994906,[(11,0x6800720138800c0425040a809120278812c112a049500ca)]),(21304386312607,[(3,0x6020224170428)]),(99628613319328,[(4,0xa042c40a206050240)]),(89167015227684,[(5,0x18104c041d020a28010444)]),(30443848472873,[(2,0x340011084)]),(83120957326250,[(2,0x3080d1087)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 808,
skip 808,
finish [(66713779326338,[(22,0x38013a00cd0046080f0219808ca2055080e8091402998024811240431406890344402208d08888410c120a088f0303)]),(73948893721604,[(17,0x1c006c8036101b08078109a200500b2600f208a9025c480e208f102384454122a08430309)]),(48037209744901,[(20,0xd0016400710058082a40350822821140289041c81022803120c8885c220e104d048a8185c04ae025500c0)]),(673473472518,[(19,0x64017040d810ba10250412808940229022c502a22030c088444420960915044a8222c108a060d0247)]),(33072528184711,[(17,0x18802c206608230219808ca401510268203404998054c0124117104a88154208a04890124)]),(1706238024206,[(11,0x62017080f420190434482a2209104788164302e0885042b)]),(15198583896337,[(8,0xc104cc02218030446821240926024900c3)]),(28981148615187,[(2,0x3080b00c8)]),(101895517110425,[(8,0xe002e041f0105202086054092a025500c3)]),(2480638049690,[(10,0x340019009c40061002901120278812c112a049500ca)]),(121535931038,[(5,0x1a00bc041d202e180b0428)]),(73980092113185,[(2,0x2820d2023)]),(55755287102627,[(2,0x2881300c2)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 808,
finish [(74633114592513,[(18,0x320098203c083d2032880d410ba0215009a4103140a8885c420220490c0a8412c122a08530129)]),(35928661704066,[(20,0xe004e803340118203c086602329013440aa084d011e408914068823440861111082882414111e06010120)]),(28800233692164,[(17,0x19007c201e081b02134400a0164c02e411520839025c808e208f088a8410c122a08430308)]),(673473177606,[(19,0x6401702174405a0825008a410120458a0544406211910228604420960915044a8222c0c1a048f0245)]),(24276430968199,[(16,0xe0026200b08194809a204d04068081300a98024412a205508848242c0c0604810124)]),(61977101149066,[(18,0x3800ba003c404e0827020d8082a0444c0124107140488834410a204908818415c0c1a04950122)]),(19298412273038,[(10,0x320198805c203d021e4081110488434411e18170442)]),(42175288902163,[(12,0xc802e202b080b8207a0815023260030c008211c0c0a024500c8)]),(19623106851350,[(12,0xe003e802b10178403a203d0202808f40269012c501a220900c0)]),(5138493866137,[(10,0x3800b8107c041500964041108a860542082049500c3)]),(64053264039322,[(7,0x6800690112027884244096089500ca)]),(88708259469596,[(6,0x2820d300290144111208570249)]),(29999628851489,[(4,0xe002e802e1819042c)]),(54851313312177,[(2,0x301150424)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(25,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(21856556459265,[(16,0xc8026080f020f480ca085d009a410312048885c420220490c0a8412c122a08530129)]),(74019929494532,[(17,0x19006c2036100f020d4109a081d010e8059300b9045c810e240f104784454208608430308)]),(8949027157005,[(22,0x38017a002c400e100e900d4206a084502126013208890214808a240f110a88424412620530c03844441222088b012c)]),(74023124974737,[(16,0xc805e040a840f4102a021cc0322419110c88464300610490446821240c0a024500c3)]),(64165521457683,[(12,0xc802e202b080b8207a4065022280991046844441212084700c8)]),(98465821504022,[(13,0x1c007d0056100f040d4104a0405011e804d2025860342222048300c0)]),(110691536142489,[(18,0x3800b9002c083e020a840b4020902548082240911048841c412e181508208241c0c1a0495012a)]),(20072798928282,[(14,0x340038800c0425202281094048a013c8206204b0827822540c32049500ca)]),(53207470217886,[(6,0x34007820b9024c10a2048d012b)]),(46852055186080,[(5,0x1c00ac1054c02e08450240)]),(90939659256995,[(2,0x3020b4082)]),(26635922121766,[(2,0x3040d0444)]),(89310900668845,[(2,0x301054106)]),(82260336050478,[(2,0x301170421)]),(19667947852209,[(2,0x301153008)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 1568,
skip 483,
finish [(21856556458625,[(15,0x6080f020f480ca2035010a804d208189024420220490c0582454112a08530129)]),(37048718377348,[(17,0x18109c0455400e88014208a0164c02e4115204b88454222a1043048a8241c108606130248)]),(50140760025094,[(7,0x444061811082582454108a060d0247)]),(15007341943690,[(19,0x7001740078082a4015041681113003904448102220d10848812422060911042b81834092a024d0122)]),(72074979056142,[(6,0x284034042881642216104b0307)]),(64165534335507,[(14,0x38019a001c4055401284194104a0464482e2209102386004208e024500c8)]),(38767483342228,[(8,0xe00654006900f4400a043d011e40470301)]),(10827014353430,[(7,0x6081a880f4207a01348096111100c0)]),(81611090388378,[(3,0x52022061300ca)]),(107253221298973,[(3,0x4808221070248)]),(33176907102880,[(2,0x2820d2021)]),(89922442369313,[(4,0xc0834c00a085900c7)]),(76286161738663,[(2,0x240530485)])] [(0,[(21,0x0)]),(0,[(22,0x867000000000000000)]),(0,[(22,0x867000000000000000000000000000000000000000000000000000000000)]),(0,[(23,0x867000000000000000000000000000000000000867000000000000000867000)]),(0,[(20,0x867000000000000000000000000000000000000000000000867000)]),(2151,[]),(0,[(19,0x867867000000000000000000000000000000000000867000000)]),(0,[(18,0x867000000000000000000000000000000000867000000867)]),(0,[(17,0x867867000000000000000000000000000867000867000)]),(2151,[]),(0,[(14,0x867867867000000000000000000000000000)]),(2151,[]),(0,[(13,0x867867867867867867867000000000000000000)]),(2151,[]),(2151,[]),(0,[(12,0x867867867867000000000000000000000)]),(0,[(12,0x867867867867867867867867000000000000)]),(0,[(11,0x867867867000000000000000000000)]),(2151,[]),(0,[(5,0x867867867867867)]),(0,[(5,0x867867867867867)]),(0,[(4,0x867867867867)]),(0,[(4,0x867867867867)]),(0,[(4,0x867867867867)]),(2151,[]),(2151,[]),(2151,[]),(2151,[]),(2151,[]),(2151,[]),(2151,[]),(2151,[]),(2151,[])],
skip 399,
skip 2180,
skip 407,
skip 407,
skip 503,
skip 503,
skip 1704,
finish [(91453948575106,[(19,0x6803340118203c0806023290134109a023cc012408920218a034411a1111082182414111e06010120)]),(24276435162503,[(20,0xc202e10130411810ca204d10128203404998054c012280b12088825440aa110d088484114121604890124)]),(72074970667534,[(21,0x18805c205e101f04154201a043d010a410f2040890544412210d104c8823c40b2181708858412c110a08570307)]),(10626474859408,[(19,0x68013100d8402c1036041b0115480ba4055082e820f30049040c80aa28150c098414c0c32049500c1)]),(55369441313299,[(14,0x310154400a10650412811920468905c441221171023860041212024500c8)]),(107261914525846,[(13,0x1a00ac201e0412880f4080a01348096281314068900c410a111100c0)]),(84303314288793,[(15,0x6080b020f8082a406500824107204b90104481a2209108a860540c1a0495012a)]),(37664984972698,[(7,0x6800710014808a013c440a204b044a)]),(88708557789596,[(13,0x1a000c0816020288054106a041cc022410710838215c0c2a049300c4)]),(19292257523101,[(2,0x290030422)]),(70490271720094,[(2,0x301071024)]),(33099614469536,[(2,0x2804d300b)]),(28349791213857,[(3,0x5009222090487)]),(10002176454948,[(2,0x204910124)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 592, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 592, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN14.H1 := by
  intro m hm
  change m ∈ ([672] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified672

end E19StarGroupf0134260cd4dN15

namespace E19StarGroupf0134260cd4dN16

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
skip 264,
skip 808,
finish [(92775056450817,[(16,0xc8026080f020f5006a2035010a804d28059040c502a210110248412c122a08530129)]),(88606485724546,[(18,0x38013a008c2066080f01195006a084d01224089140888414411a1111082182454111e06010120)]),(42011553078276,[(16,0xc803e100f040d8109a200500b25005208b9021c808e208f082182454108606110243)]),(3685789277066,[(22,0x3800ba003c404e0827020d8082a082d022250072802904448102280910848821440921103082b824440c2a04950122)]),(107809106631182,[(16,0xd001e403310078407c101d0412808528059043481022219102c8442c20960897042b)]),(40831626099857,[(17,0x1c00ac805e202b08158102a085d010e5017204388864423218030446821340c0a024500c3)]),(38084299080212,[(20,0xe0066202b10038400c100e0232a0034400a043d011e804720819011c50022109104288144302a08810242)]),(79546491318806,[(12,0xd0056081a810140269012c501a22090c03844441202048500c0)]),(13367152095385,[(6,0x301055004888244082105900c3)]),(41079646927520,[(5,0x1900ba0835021640430422)]),(5098270164131,[(3,0x51026220300c2)]),(106806451915181,[(2,0x288070880)]),(23973065359662,[(2,0x301170421)]),(11895339983684,[(2,0x3400f4400)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(25,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(106194326273410,[(20,0xe004e803340118203c08660232a0134109a02448112280d108288234282e1111082182454111e06070120)]),(77180892781572,[(19,0x6401f08078206c084d400e8213402c94014822e409720439011c411e1407082182454108606110243)]),(56462347410314,[(21,0x1c005d001e041b0105420aa082d022250072802904448102280910848821440921103082b824440c2a04950122)]),(23411234027793,[(21,0x1c00ac805e202b08158209c0855081e821740439405c821640871102884642092088d0424818140926024900c3)]),(46403700982291,[(9,0x19005c4056081e8119140b8885c412e09090423)]),(37740709560852,[(15,0x7003310158801c2006080701195001a043d011e405714008882c408e14030440)]),(35566026142230,[(13,0x1a00ac201d4026840f4047a0134809628131406888242822111100c0)]),(48118939047322,[(6,0x320138800c0425009e11090443)]),(102377392388768,[(5,0x15002a0134808621170240)]),(32769158381870,[(4,0xd0056022e11130421)]),(79307286119858,[(2,0x2204900c3)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 268,
skip 808,
finish [(62212653600130,[(21,0x1c009d006680230407810cc0465202688154203a024500a64089140688804411a141708888410c122a088f0303)]),(54089099154436,[(16,0xc803e201b08078206c084d10028411402c9045c812e208f0a0884114122a08430308)]),(33072658310535,[(20,0xe0026200b08198208a40150406809340299405c822e2809110a88254280a110908228242c0c0604890124)]),(14442711595281,[(19,0x640332017840ac104e042a840f410ba021d0092501720859021c440a18030824822340c0a049300c3)]),(28983296098835,[(7,0x640169009420788234302a048f0122)]),(111223686967449,[(15,0x7001704058107c04150816809728019025c502220410c0a850341122025500c3)]),(5787797986714,[(13,0x1a000c4006100301094808a201ca02e410310258221c0c32049900ca)]),(70492452758174,[(9,0x18083a0234a02a2049088a8243c10a2025100cb)]),(23487460870816,[(17,0x1c00ac805e200a881341069010c50262087102b8603c281e110f04898221c108a06050240)]),(76729106059553,[(6,0x30217480aa102c808e220900c7)]),(59146028518563,[(2,0x290150425)]),(4130710641575,[(4,0xc0455041280892029)]),(27640809671085,[(2,0x3040f2025)]),(82225170972974,[(3,0x6802a220f0428)]),(39376664070713,[(4,0xd005d100e18070127)]),(61870221624256,[(2,0x340174102)]),(57939277126756,[(2,0x308092020)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 808,
finish [(22406313321729,[(16,0xc8026080f020f480ca085d009a500b208188404409218150a058412c122a08530129)]),(62213861555586,[(23,0x700274019a008c101e043301194809a084d0122408910828823440a218170c088505c22221043048a8244410a206010120)]),(71683467285508,[(18,0x3200d8806c201e042684194109a081d010e8059208b9025c810e208f0a088410c122a08430308)]),(76014907810961,[(17,0x1900bc2056040a84134102a043d011e8049280b9042c8122180308248221c109a06050122)]),(64167668941331,[(16,0xc802e202b080b8207a40250832820940889405482222111104682424108e048f0122)]),(35566025683478,[(17,0x1c007d0056402f10178403c10350202808f40269012c410a180d0a08844441202060900c0)]),(33158361329817,[(20,0xe002e041f0105480ca102d00965003204a88824422a20410c0c86054281a1119082c82244092a025500c3)]),(21730657883546,[(9,0x1a001c4006100284114084a024440960887024a)]),(49600834255520,[(11,0x7002b10054106a0415010e410b20218885c420a08450240)]),(5810606068001,[(9,0x1a00bc105e042e901542059011c4412090f044c)]),(26561164286249,[(4,0xc2005041a221300cc)]),(2449483254189,[(2,0x301052025)]),(85558602465582,[(2,0x211130421)]),(96998256420274,[(2,0x2084100c3)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 479,
skip 479,
skip 387,
skip 387,
skip 483,
skip 399,
skip 1696,
skip 407,
skip 407,
skip 503,
skip 503,
skip 1704,
skip 2188]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified800 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 800] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 800]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 592, 800]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 592, 800] tree800 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN14.H2 := by
  intro m hm
  change m ∈ ([800] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified800

end E19StarGroupf0134260cd4dN16

namespace E19StarGroupf0134260cd4dN17

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 268,
skip 808,
skip 808,
skip 808,
finish [(20207289017601,[(16,0xc8026080f020f410ba0265009a440720818885c420220490c0a8412c122a08530129)]),(72729159179268,[(21,0x1a006c803e101b08078206c083504268087402ca011cc02e441122039045c481e208710238410c122a08430308)]),(8949026960397,[(23,0x7002f40058801c201e082e82114084a022d00b26013280891014810a40451207888544212209310298601c20b20911012c)]),(72717463305361,[(20,0xe0056802b2019900bc4056102b0205410298064a02e4087120c88864423218030446821340c0a024500c3)]),(63068158132755,[(15,0x7001710158405a08250222501511048845c408e18010823824240c1e048f0122)]),(36572746140180,[(23,0x700338003880ac200608070203808ca080d021e808f402194054882e410320429015c410a181508848411c110206030121)]),(101764356387350,[(7,0x6802b040d4026901542222048300c0)]),(27128325275801,[(9,0x19002c0414882a40411204888242232104100c3)]),(23379923752346,[(8,0xc804e0212810920818812c22120887024c)]),(23287338588444,[(5,0x1810a98044220a08430249)]),(46302299372192,[(2,0x281050428)]),(32093115914537,[(2,0x2204900cc)]),(27821356056878,[(2,0x301170421)]),(42133975731514,[(2,0x301013002)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 1568,
skip 483,
finish [(23505823900289,[(18,0x38019880cc101e041ea0194406a0215009a4407208189024420220490c0582454112a08530129)]),(72729159188868,[(18,0x3400d8106c0455400e8801402c9805c88224407208b88454300e110708218241c108606130248)]),(48044816312326,[(10,0x2a00940229404481162203108c8412c122a08450245)]),(8957880507274,[(21,0x1c005d001e020aa0094105a0444c00e500728029101c8222408111068812422060911042b81834092a024d0122)]),(77022781119886,[(6,0x282094042902042216104b0307)]),(37672258293140,[(15,0x7003310038201c080d40068801408794054882e40850c0a8410c0c06024300c4)]),(14125549236758,[(10,0x3800fa00aa203d020280854026901542222048500c0)]),(18314296703383,[(8,0xa803cc002404311038845c10a2060500c2)]),(83271095248282,[(3,0x44832204b00ca)]),(88380122276510,[(3,0x5040640530487)]),(54564607547807,[(2,0x2821300c2)])] [(0,[(21,0x0)]),(0,[(22,0x86f000000000000000)]),(0,[(22,0x86f000000000000000000000000000000000000000000000000000000000)]),(0,[(23,0x86f00000000000000000000000000000000000086f00000000000000086f000)]),(0,[(20,0x86f00000000000000000000000000000000000000000000086f000)]),(2159,[]),(0,[(19,0x86f86f00000000000000000000000000000000000086f000000)]),(0,[(18,0x86f00000000000000000000000000000000086f00000086f)]),(0,[(17,0x86f86f00000000000000000000000000086f00086f000)]),(2159,[]),(0,[(14,0x86f86f86f000000000000000000000000000)]),(2159,[]),(0,[(13,0x86f86f86f86f86f86f86f86f000000000000000)]),(2159,[]),(2159,[]),(0,[(10,0x86f86f86f86f000000000000000)]),(0,[(10,0x86f86f86f86f86f000000000000000)]),(0,[(9,0x86f86f86f86f00000000086f000)]),(0,[(10,0x86f86f86f86f86f00000000086f000)]),(0,[(10,0x86f86f86f86f86f86f00000086f000)]),(0,[(10,0x86f86f86f86f86f86f86f00086f000)]),(0,[(5,0x86f86f86f86f)]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[]),(2159,[])],
skip 399,
skip 495,
skip 1696,
finish [(111363674907905,[(16,0xc101e041ea00d4406a0865009a440720818a0544812210110248606420960915044c)]),(39214365126662,[(24,0xe002e081b040b8109c042d4016810b4045a0114a022440120808a05448162203108c8842c3022104b048a82254108a048b00c5)]),(52938360298378,[(19,0x7001710138209c04154012820b280394014880e408110848812422060911042b81834092a024d0122)]),(26575553016077,[(13,0x1c00bc400e102282114045a0164482220530c03822440916025900c8)]),(41838409031054,[(13,0x18407a0825010a410d20298a064482a221908858412c110a060f0124)]),(22164460635029,[(9,0x18083a041d0082405312018841c300a110f0826)]),(22599514468886,[(8,0xc201e0806880f4080901542222048300c0)]),(36148075995543,[(6,0x2820f4087860240c0e060500c2)]),(53499324936345,[(3,0x54012105900c3)]),(93748667930010,[(5,0x18400a013c20a60619024c)]),(82742104594721,[(4,0x9011c4802090f00c7)]),(32058722425129,[(2,0x2810b1021)]),(40789763949482,[(2,0x281130126)]),(59795886328237,[(2,0x288070307)]),(49036138268216,[(2,0x2880b0126)])] [(0,[(21,0x0)]),(0,[(22,0x885000000000000000)]),(0,[(22,0x885000000000000000000000000000000000000000000000000000000000000)]),(0,[(23,0x885000000000000000000000000000885000000000885000000000000000000000)]),(0,[(18,0x885000000000000000000000885000000885000000000885000)]),(0,[(19,0x885885000000000000000000000885000000000000000000000000000)]),(0,[(17,0x885885000000000000885000885000885000000000885000000)]),(0,[(18,0x885000000000000885000000000885000000885000000000000885)]),(0,[(17,0x885000000885885000000885000000885000000000000885000)]),(0,[(18,0x885000885000885000000885000000000885000000885000885000)]),(0,[(14,0x885885000000885000000885000885885000000885)]),(2181,[]),(0,[(13,0x885885885885885000885885000885000885000)]),(2181,[]),(0,[(14,0x885885000885885000885000885000885000885000)]),(0,[(14,0x885885000885885885000885000885000885885000)]),(0,[(11,0x885885000000885885885000885885885)]),(2181,[]),(2181,[]),(0,[(11,0x885885885885885885000885885885000)]),(2181,[]),(0,[(5,0x885000885885885)]),(2181,[]),(2181,[]),(2181,[]),(0,[(4,0x885885885885)]),(2181,[]),(2181,[]),(2181,[]),(2181,[]),(2181,[]),(2181,[]),(2181,[])],
skip 407,
skip 407,
skip 503,
skip 2188]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 592, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 592, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 483,
skip 483,
skip 399,
skip 495,
skip 1696,
skip 1696,
skip 407,
skip 503,
skip 503,
skip 808]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 592, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 592, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 479,
skip 387,
skip 387,
skip 483,
skip 399,
skip 495,
skip 1696,
skip 2180,
skip 407,
skip 407,
skip 503,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 592, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 592, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 479,
skip 479,
skip 387,
skip 387,
skip 483,
skip 399,
skip 495,
skip 1696,
skip 2182,
skip 407,
skip 407,
skip 503,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 592, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 592, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 399,
skip 483,
skip 483,
skip 407,
skip 407,
skip 483,
skip 483]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 592, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 592, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 407,
skip 407,
skip 503,
skip 503,
skip 1411]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 592, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 592, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 592, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 592, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN14.H3 := by
  intro m hm
  change m ∈ ([1184, 1288, 1312, 1344, 2368, 2816, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified1184
  · exact verified1288
  · exact verified1312
  · exact verified1344
  · exact verified2368
  · exact verified2816
  · exact verified3328

end E19StarGroupf0134260cd4dN17

namespace E19StarGroupf0134260cd4dN18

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
skip 264,
skip 800,
finish [(93874568078593,[(15,0x6401304078107a8035101a808540269101c810a240910248412c10a6025300c2)]),(39812527201284,[(17,0x19006c4036100f040d8109a801d1002805928029101c8116240f1047824541086061100c5)]),(66152400007174,[(18,0x340139005c10360426a0094085a022d008a440120478a05444061811048a82254108a048b00c5)]),(2080045729159,[(16,0xe0026200b01194409a080d009e5017220b8a024482220550c0284434208a090b0244)]),(2911100294026,[(11,0x7001740078809c04150416811110248440c10ae060d024a)]),(108358862511502,[(10,0x310078407a0825010a4401140b8905440b208850307)]),(36433581685009,[(10,0x38015900bc2055042e50170c01822340c0a049300c3)]),(81195758531094,[(12,0xe003e802b08078206a203d02028085202a8a034300e048500c0)]),(92099400488346,[(2,0x301010443)]),(48501356169888,[(6,0x320158802a8015041a40430302)]),(75467014341795,[(4,0xc082c80820917044b)]),(55258001333159,[(4,0xc8016022a810b2029)])] [(0,[(23,0x0)]),(801,[]),(0,[(22,0x0)]),(0,[(23,0x321000000000)]),(0,[(18,0x321)]),(0,[(19,0x321321)]),(0,[(19,0x321321321)]),(801,[]),(801,[]),(0,[(18,0x321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(14,0x321000321000321000321000321000321000)]),(0,[(12,0x0)]),(801,[]),(0,[(12,0x0)]),(801,[]),(0,[(7,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[]),(801,[]),(801,[]),(0,[]),(0,[])],
finish [(105644570459522,[(21,0x1c009d0046080f0219808ca804d04268091280b902248086280d10468505c222e1111082182454111e06070120)]),(74981866904580,[(17,0x19006c4036100f040d8109a801d0426805928029101c8116208f0823824541086061100c5)]),(28399739635079,[(23,0x7001340198802c206608230219808ca804d040681134049a013ca02e441720408a02448222095088484114121604890124)]),(20398335105550,[(15,0x6403310078407a100c88024081140b890544412208f102c84434209608970307)]),(19013185943825,[(17,0x1c00ad0056402f08158209c0855081e8087280b8904c443214130486821240926024900c3)]),(46953456042515,[(12,0xc103d04128119404c94054502e22091023850541212060f0247)]),(37215226540566,[(10,0x308074087a013480aa280d1209850442222084b00c0)]),(49768261019034,[(9,0x1c000d00060202805111028812c22120887024a)]),(22427520252319,[(8,0xc403e0427010120218882c4096085100c0)]),(101277879712416,[(4,0xc8055021640430240)]),(22690460697763,[(2,0x284092020)]),(55258001333159,[(2,0x30115420b)]),(28209631150505,[(2,0x2810b044b)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 268,
skip 800,
skip 800,
skip 800,
finish [(23505824949505,[(15,0x6401304078107a4065042e804d220390214481220490c0a8412c10a6025300c2)]),(72782843649028,[(21,0x19006c4036100f040d8109a401d04268087402ca011ca00a441122039022c410e20470a08824541086061100c5)]),(19603646612871,[(16,0xe002680331005840cc1046043301194101a044d00a65017220b89044208a090b0244)]),(93070517934986,[(11,0x7001740078082a0444441a204908818244410ae060d024a)]),(10588666801165,[(19,0x6800b10038403a4035081a820d408494044881e404512088885440a6180704888222c108e060f0247)]),(71823021717777,[(9,0x1900bc104d081e808f402490124300608870249)]),(64717424001555,[(2,0x281110a0a)]),(98409987158550,[(7,0x7001f4015810b90154301a141100c0)]),(33158361329817,[(9,0x1c005c083e020a840b110486054281a089100c3)]),(21730657883546,[(2,0x320014084)]),(11277536746407,[(2,0x301152029)])] [(0,[(23,0x0)]),(801,[]),(0,[(20,0x0)]),(0,[(21,0x321000000000)]),(0,[(20,0x321)]),(0,[(21,0x321321)]),(0,[(21,0x321321000321)]),(801,[]),(801,[]),(0,[(15,0x321000321000321000321000321000321321321)]),(0,[(18,0x321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(12,0x0)]),(801,[]),(0,[(11,0x0)]),(801,[]),(0,[(7,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[]),(801,[]),(801,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 483,
skip 483,
skip 495,
skip 800,
skip 407,
skip 407,
skip 503,
skip 503,
skip 800,
skip 800]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 592, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 592, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 270,
skip 808,
skip 808,
skip 808,
finish [(72983848199425,[(16,0xc8026080f020f410ba0215009a440720818a054420220490a038412c122a08530129)]),(41975974215042,[(18,0x38013a008c101e043301194109a023c81124043140688234280e1111082882414111e06070120)]),(22895838476561,[(20,0xe0056403320178209a085d0216808730089405c82164087110c884642092088d04248184c0926024900c3)]),(28876156586516,[(23,0x7000710158400c080e023282034087a023d00865015220b9040c812e4047140088424410a14130823822040c0604850121)]),(20172862665238,[(16,0xd0056402f10178403a0405009a4403202a8a0344412141108888412c1096060900c0)]),(109574419525785,[(12,0xe002e041f010540839400c812e2209102084464120e089100c3)]),(64611611366810,[(10,0x340038800c20060212805130018812c282e0619024a)]),(89238713096476,[(4,0xc0854c02209070249)]),(32559480388256,[(2,0x220970422)]),(27274707638561,[(7,0x6802f100930028843c222a090f0240)]),(109792461448519,[(2,0x30113042c)])] [(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 1568,
skip 483,
skip 1357,
skip 399,
skip 495,
skip 1696,
skip 2182,
skip 407,
skip 407,
skip 503,
skip 2190]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 592, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 592, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 592, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN14.H4 := by
  intro m hm
  change m ∈ ([776, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified776
  · exact verified1216

end E19StarGroupf0134260cd4dN18

private theorem E19StarGroupf0134260cd4dN14.checked : E19StarGroupf0134260cd4dN0.H2 := E19StarGroupf0134260cd4dN14.main E19StarGroupf0134260cd4dN15.checked E19StarGroupf0134260cd4dN16.checked E19StarGroupf0134260cd4dN17.checked E19StarGroupf0134260cd4dN18.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroupf0134260cd4dN19

private def H1 : Prop := ∀ m ∈ [776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 580] ++ [m])

private def H2 : Prop := ∀ m ∈ [784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 580] ++ [m])

private def H3 : Prop := ∀ m ∈ [1282, 1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 580] ++ [m])

private def H4 : Prop := ∀ m ∈ [1288, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 148, 580] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 784, 1282, 1288, 1296, 3328] : List Nat).all (fun m => (([776] : List Nat).contains m || (([784] : List Nat).contains m || (([1282, 1296] : List Nat).contains m || ([1288, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroupf0134260cd4dN0.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([580] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 148, 580] [776, 784, 1282, 1288, 1296, 3328] [257, 801, 112, 263, 0, 0, 982, 8, 8, 8, 8, 8, 112, 112, 112, 112, 112, 112, 0, 809, 0, 0, 112, 112, 384, 112, 384, 384, 480, 1667, 388, 1569, 484, 1846, 112, 112, 112, 1697, 1878, 112, 112, 112, 112, 112, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroupf0134260cd4dN19

namespace E19StarGroupf0134260cd4dN20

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
skip 111,
skip 111,
skip 111,
skip 808,
finish [(93760768182785,[(17,0x1900cc2056080f020f5006a20350202804d28019100c4812220908858412c142a085500c0)]),(39675029527556,[(14,0x3400d9006c4036100f040d8109a801d00b2240f10478411c122a061100c5)]),(66152316119046,[(13,0x1a009c802e081b02135004a046500924201140a8880c3022104b00c7)]),(81382536217864,[(18,0x3800d9002c103e02228815408394054881e421714028903c442a204508838282c0c1e024900c3)]),(714224509578,[(17,0x1a003c404e101f020d8082a80251016820b408589054441a208510248415c1222024d0122)]),(73350986635790,[(10,0x310074101a0214502e208f102c8443420960a090304)]),(57224062110747,[(7,0x6020e821140408904c410218170124)]),(8899610233502,[(8,0xe001e802e501310448812430161115082a)]),(31004605856159,[(5,0x141099010c301e060900c0)])] [(0,[(25,0x0)]),(0,[(20,0x70)]),(112,[]),(0,[(21,0x70)]),(112,[]),(112,[]),(0,[(18,0x70070000000070000000070070070000070070000000000000000)]),(0,[(18,0x0)]),(0,[(19,0x70000000000000000)]),(0,[(18,0x70000070000000000000)]),(0,[(14,0x70070)]),(0,[(15,0x70000070070070)]),(0,[(13,0x70070000070070)]),(0,[(14,0x70000000070070000070070)]),(0,[(14,0x70070070000070070070)]),(112,[]),(112,[]),(112,[]),(0,[(12,0x70000070070000000000070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(6,0x70000070070000000)]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[])],
finish [(105954076540034,[(19,0x6802310178203c08660232a0134209a044d0122440720218a034411a11110821824540c0e04870120)]),(74859401616388,[(18,0x3400d9006c4036100f040d8109a803d400e8213402c9101c411e10470509824541086061100c5)]),(22968844624005,[(18,0x34005820cc0415082a82114048a01448816421714018900c4406110708268285c122a025500c0)]),(10865390978439,[(22,0x38009900cc401608230219808ca804d08228093280b9105c842e2809110a8825440aa110908228242c092204890124)]),(19801336055048,[(19,0x7001b20058808c0846022281154049a0134842e240f11058811428020a0b04838210c0c1e048f00c3)]),(53475230163850,[(7,0x7001740072802890544092060d0122)]),(20574428502542,[(15,0x6101ea01941019100484122817120a88824411e20590a0a8443420960853024a)]),(19012103846161,[(14,0x38015a00ac805d081e821740249405c809224130a0982834109a024900cb)]),(46850377056787,[(3,0x504128119280a)]),(49564195054106,[(3,0x610028093280b)]),(22208471415199,[(3,0x6103240430129)]),(30806140205728,[(3,0x6102a84014085)]),(14101888729251,[(7,0x70026500120208a05c4406111500c2)])] [(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 268,
skip 808,
finish [(49776009153025,[(19,0x6403308158203c083d2032880d4080a0134a0064403210c8901c40a6110b08258286410aa060700c0)]),(67847608657282,[(21,0x1c009d0046103304074809a2055022680934048a014c880e420114088505c22221043048a8181c090e024300c7)]),(4473536306180,[(18,0x3400d9006c4036100f040d8109a1045020e808b40239101c411e20470a08824541086061100c5)]),(107081483624581,[(18,0x3400b8802c1066040a900d420aa0244842e405314018900c412a110708268285c122a025300c0)]),(67191963133192,[(15,0x7001b20058088a200d009a500122079085c80922805102285054140608430247)]),(71067399431050,[(14,0x3800b8106c044e020a880b280289054410a1057048881834092a024d0122)]),(99926088403470,[(4,0xc402e020e8085024a)]),(38054267257363,[(4,0xa103d013250151046)]),(97733492099220,[(20,0xe0066403310158400c1066043301094801a20050806810f40479082c808e20510c0a8600c0c06024b00c4)]),(4448308956187,[(5,0x1a0029102c482620870c0b)]),(1867539855775,[(2,0x280510c03)]),(71762949376672,[(2,0x2180f0240)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(76164288219649,[(19,0x6403308158203c083d2032880d410ba0405009a50032201908644412205308858412c1432085500c0)]),(49357123690629,[(19,0x6800b1005820cc0415201a82114048a0144842e280311018441c209a0a17048a81864092a025500c0)]),(53475163054986,[(19,0x7001740078106c044e020a880b408894014880e4207140788214409210570488818540902024d0122)]),(45635599938573,[(22,0x340058801c201d201a8211408494044881e421520228a044442a209310298601c140e091104238183c091e025900c5)]),(20761251209742,[(17,0x1900cc203e020e8203408790824502e2209104788164282a110d0504824340c12049500c6)]),(20462081737235,[(6,0x3080b8207a0264a02a44031046)]),(18568659617940,[(15,0x700331015820cc04251002808f20238882c408e18030a01844241406024b00c4)]),(19507075920406,[(6,0x34015900ba4045009a40550a01)]),(67353950119322,[(2,0x320014049)]),(4448308757531,[(2,0x320130124)]),(73220637805214,[(5,0x18103a023480a6180b0a0b)]),(92722322672288,[(7,0x6402e8087402688214301e140f0422)]),(10150427495080,[(2,0x380150421)]),(55779960656305,[(2,0x301150424)])] [(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(24,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(5781585792257,[(18,0x320098203c083d2032821740269400c88064219202c8821440a6181508858412c142a025900c0)]),(110792327504005,[(22,0x3400b8802c2016083301054806a10550422810740289102c842e240311018441c209a0a17048a818640932025500c0)]),(88659585475466,[(19,0x7001740079009c204e041b01138082a0444a00a4407210388834410a2049082b824440c1a04950122)]),(10451227849741,[(22,0x340058801c201d201a840d4108a0424a022440f210a901144822221510458814c300e090904238183c091e025900c5)]),(55945631687182,[(19,0x6400f100b8403c041d04068085220090824482a22091047881643016141508868412c1412060f00c6)]),(75396298192017,[(10,0x34015900bc0815081e808f280b90124122e084d0124)]),(64442546323987,[(4,0xc103d01325015120b)]),(98637553316374,[(11,0x7001f40154087a013480aa24130a01844441412090100c0)]),(27798242144409,[(6,0x3800b810789024302a140d012a)]),(13553635429403,[(3,0x6020e14070424)]),(45374586423968,[(4,0xe0056082a110f0422)]),(10590316864423,[(2,0x301152029)])] [(0,[(25,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 1188,
skip 483,
skip 1845,
skip 1204,
skip 495,
skip 1696,
skip 407,
skip 1608,
skip 503,
skip 1745,
skip 1704,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 580, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 580, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN19.H1 := by
  intro m hm
  change m ∈ ([776] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified776

end E19StarGroupf0134260cd4dN20

namespace E19StarGroupf0134260cd4dN21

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
skip 111,
skip 111,
skip 111,
skip 808,
skip 111,
finish [(35482437683713,[(20,0xc8066102b04078107a80350202808540269400c8806281512048842440a6104b050c8245410aa060700c0)]),(107534359215490,[(18,0x38013a008c101e043301194109a0244820a4043140688414411a140708888410c122a06110120)]),(74844371852292,[(7,0x6801b200f84039405c411e0a010309)]),(10807416870279,[(13,0x1c004d0066200aa0134049a013ca02e441714048904440aa11090124)]),(23099870938376,[(12,0xe0036400b10114106a0455009a240f1022850041416060f00c3)]),(57355700607882,[(12,0xc0415082a8111280188424410a204908818415c141e060d0122)]),(19562943330577,[(7,0x6802b2017880aa103c4232024900c3)]),(49049400836627,[(2,0x31015104b)]),(35439324445206,[(6,0x308075007901542806111100c0)]),(66281149182105,[(3,0x6020aa0091206)]),(50329774275098,[(4,0xc804e100211090122)])] [(0,[(23,0x0)]),(0,[(22,0x70)]),(112,[]),(0,[(21,0x70)]),(112,[]),(112,[]),(0,[(22,0x70070000000070000000070070070070000070070070000000000000000000000)]),(0,[(18,0x0)]),(0,[(17,0x70000000000000)]),(0,[(17,0x70000000000000)]),(0,[(14,0x70070)]),(0,[(15,0x70000070070070)]),(0,[(13,0x70070000070070)]),(0,[(13,0x70070000070070)]),(0,[(15,0x70000070070070000070070070)]),(112,[]),(112,[]),(112,[]),(0,[(12,0x70000070070000000000070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(6,0x70000070070000000)]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[])],
skip 268,
skip 808,
finish [(70446373051396,[(22,0x3200d8806c201e081b02138086a401d10028087402ca011c88224407208b8823c410e20470a088411c122a08430308)]),(21464537215245,[(21,0x1c00bc805e200708078088a4035081a821128029101480b2241110458814c281e0a07048882144091e025900c5)]),(5711697324558,[(16,0xc402e101f01074101a0214a0024401140b8906440a614150825828240c1e04950129)]),(31457197490707,[(12,0xc103d081e8219410494054822224170823828141212048f0122)]),(107079392315540,[(23,0x610030419810cc0425200688014201a080d011e501720849040c808e2801120188144302a1803088a8280c0c06024b00c4)]),(110384110502041,[(14,0x3800ba002a102d00825003104b88254302a141908208283c0c1a025500c3)]),(67360390454682,[(9,0x1a001a4045100e82114049a014440960909024c)]),(74320149432990,[(6,0x38017a00b9104c4112180b088a)]),(105771388680607,[(7,0x7002f401941098a01c481211170428)]),(17886879615648,[(6,0x3201540268905c301e110f0240)]),(59031541866659,[(4,0xe004d00a641011401)]),(4577387240359,[(2,0x30201024b)])] [(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(72296384487937,[(20,0xc8066102b04078107a4065101a82174042a013488324103202c8840440a6104b050a8240410b2049900c0)]),(4475953255428,[(21,0x1a006c8036201b08078206c084d040e81074043a011c880e411710478501420860a01048a8210c0c26024700c3)]),(56788731370378,[(21,0x1c005d001e041b01054405a082d0222808b28019101c82222109104288124220610570488818540902024d0122)]),(100629374316813,[(17,0x19008c400e100f0111480694014880a405910888824c412220510a078281c0916025900c8)]),(17847137876502,[(19,0x7001f4015900bc405e100f040d810ba0405009a44032086901545026280d0a01844440c12048300c0)]),(50682245195159,[(9,0x18082a083d01322809140284114109204850123)]),(13504591048857,[(17,0x1c005d0016080b020f8082a406500965003220a8841c408218190c0a84464141e025500c3)]),(74320552086174,[(8,0xa045d011a501320298a02c4112180b0301)]),(28805541190047,[(6,0x38017900ca084c300e0851024b)]),(26683981896352,[(4,0x9042c301e110f0422)]),(47337015938211,[(5,0x1480a9402c10ae084b0303)]),(23105458971686,[(4,0xc400d200288091407)]),(5502728381612,[(2,0x288050a0b)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(24,0x0)]),(0,[(23,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(19520095310337,[(17,0x1900cc2056080f020f480ca085d009a410312048840440a618150825828641202085500c0)]),(70446384061444,[(22,0x3400d9007c201e081b02134803a084d010e8059402391044880e411710478821c408e141108218284c122a08430308)]),(74380967746442,[(21,0x1c005d001e402708138106c0415082a820b40459400c880e411110848821440921103082b81834092a024d0122)]),(12668444193037,[(22,0x38017900bc400e100f01114806a1035042250052202901644822210910498814c281e0a07048482144091e025900c8)]),(66821961122323,[(19,0x6401710158405c103d08328111280a91024808e241710468811c302a14150823828140c1e048f0122)]),(97011975076374,[(13,0x1a00ac405e081b02174080a0134821a40551209844441412048300c0)]),(106757363377559,[(6,0x3010540878604c1092060700c2)]),(30875684307097,[(5,0x1c005c0415008250030c0a)]),(40768104643098,[(3,0x6200280932027)]),(26683981896352,[(4,0xd0054301e110f0422)]),(30965641665447,[(3,0x6022a80831206)]),(19495137354161,[(2,0x280950c0b)])] [(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 483,
skip 1666,
skip 399,
skip 495,
skip 1696,
skip 407,
skip 1608,
skip 503,
skip 1745,
skip 1704,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 580, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 580, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN19.H2 := by
  intro m hm
  change m ∈ ([784] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified784

end E19StarGroupf0134260cd4dN21

namespace E19StarGroupf0134260cd4dN22

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 111,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 270,
skip 483,
skip 382,
skip 111,
skip 111,
skip 111,
skip 270,
skip 270,
skip 111,
skip 111,
skip 111,
skip 111,
skip 111]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 580, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 580, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 383,
skip 479,
skip 1666,
skip 387,
skip 483,
skip 1674,
skip 399,
skip 1600,
skip 495,
skip 1696,
skip 1696,
skip 407,
skip 503,
skip 1745,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 580, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 580, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN19.H3 := by
  intro m hm
  change m ∈ ([1282, 1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1282
  · exact verified1296

end E19StarGroupf0134260cd4dN22

namespace E19StarGroupf0134260cd4dN23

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
skip 479,
skip 1666,
skip 1196,
skip 483,
skip 1845,
skip 399,
skip 1600,
skip 495,
skip 1696,
skip 1696,
skip 1212,
skip 503,
skip 1745,
skip 1704]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 580, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 580, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 148, 580, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 148, 580, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 148, 580, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN19.H4 := by
  intro m hm
  change m ∈ ([1288, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified1288
  · exact verified3328

end E19StarGroupf0134260cd4dN23

private theorem E19StarGroupf0134260cd4dN19.checked : E19StarGroupf0134260cd4dN0.H3 := E19StarGroupf0134260cd4dN19.main E19StarGroupf0134260cd4dN20.checked E19StarGroupf0134260cd4dN21.checked E19StarGroupf0134260cd4dN22.checked E19StarGroupf0134260cd4dN23.checked

namespace E19StarGroupf0134260cd4dN24

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree672 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 260,
skip 800,
skip 800,
skip 800,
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
finish [(73935283162369,[(16,0xc8026080f020f5004a0405010a804d2041888244202208510248412c142a09150442)]),(36095461524867,[(22,0x380018800c205604128417410aa022d00964209208690144482e2209104c8816440aa1107050a8241410a2061700ca)]),(38887374789514,[(22,0x3800ba003c804e202708138209c0836020a84154105902044412210910448821440921103048881834092a024d0122)]),(102259289043981,[(17,0x1a002c400e100f04174206a08450212805920889011448222109082c8281c0c1e048f012c)]),(19921174043150,[(14,0x320078805c201d403282034087904348102241508858225c10a6060f024a)]),(40350631705745,[(12,0xc805d401e840f4102a021c80922119050282234109a024500c3)]),(48531848888851,[(3,0x6081e084700c8)]),(63566728212633,[(9,0x1c005c04154012804b1204841641422089100c3)]),(49623247447450,[(3,0x6800701094048)]),(22197734005151,[(10,0x32019840cc10660202a00b21099010c4202089700c2)]),(48776200534688,[(7,0x6802aa005210184144110e08450240)]),(11758573083559,[(2,0x301150423)]),(89177716920753,[(4,0xd0055020e420b00c7)])] [(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 268,
skip 800,
skip 800,
skip 800,
skip 800,
skip 383,
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 800,
skip 483,
skip 399,
skip 800,
skip 407,
skip 800,
skip 503,
skip 1369,
skip 800,
skip 800],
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
branch [skip 268,
skip 800,
skip 800,
skip 800,
finish [(41838544708994,[(17,0x1c009d0066802304074048908048112281110468810c22221051048a8223c0c0e024100c7)]),(4209624319363,[(19,0x7002b1001840ac08250412810d4045a012cc026420920869014450322083050a8241410a2061700ca)]),(4992065939462,[(18,0x3200b8206c084d0116804524009080482022203108c8811420960a17048a822540c2e048f0245)]),(64176075643786,[(12,0xe002e800f10138209c04150416811130038440c141a060d0240)]),(36413856848398,[(12,0xc80662017080f4101a043c902e4081140c88434112e08530242)]),(22757334202641,[(13,0x1c00ad0056402f041340249804490224091202482814111a084d0249)]),(19919484760598,[(5,0x1900bc201c4412084b00c0)]),(109419823235225,[(5,0x18082a0104902a089500c3)]),(40757943896356,[(3,0x6020e40491400)]),(900895759271,[(2,0x20a1500c5)]),(70410566740046,[(2,0x30107042b)])] [(0,[(21,0x0)]),(801,[]),(0,[(24,0x0)]),(0,[(23,0x321000000000)]),(0,[(18,0x321)]),(0,[(19,0x321321)]),(0,[(17,0x321321321)]),(0,[(18,0x321321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(14,0x321000321000321000321000321000321000)]),(0,[(10,0x0)]),(801,[]),(0,[(9,0x0)]),(801,[]),(0,[(10,0x0)]),(801,[]),(0,[(7,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[]),(801,[]),(801,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 387,
skip 1568,
skip 483,
skip 1349,
skip 399,
skip 399,
skip 495,
skip 1696,
skip 407,
skip 1608,
skip 503,
skip 1706],
skip 268,
skip 800,
skip 800,
skip 800,
skip 800,
branch [skip 383,
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 800,
skip 483,
skip 399,
skip 800,
skip 495,
skip 800,
skip 407,
skip 800,
skip 503,
skip 800],
skip 383,
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 800,
skip 483,
skip 1349,
skip 399,
skip 800,
skip 495,
skip 800,
skip 407,
skip 800,
skip 503,
skip 1369,
skip 800,
skip 800]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified672 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 148, 672] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 148, 672]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 2 0 [42, 148, 672]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 2 0 [42, 148, 672] tree672 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree704 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 262,
skip 800,
skip 800,
skip 800,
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
skip 268,
skip 800,
skip 800,
skip 800,
finish [(62145142078850,[(19,0x700274019a008c101e043301194809a0244820a408910828823440a21417088882454122208510300)]),(71818726773764,[(16,0xd0036401f08078206c084d203284194109a0164842e4117204b85044142608430308)]),(37159046256909,[(16,0xe005e802310038403c105d2006840d4106a0434840a221510898814c142a08910423)]),(76187788491921,[(13,0x1900bc0815081e820540439042c20920a050446821240c0a024500c3)]),(72789824176659,[(10,0x3200b880ac202e081e9009420ca04648222090900c8)]),(35381367255574,[(17,0x1c007d0056402f08078206a40450202808f40269085480aa14030888824040c12048300c0)]),(105897952620697,[(13,0x18107c04150816804111048841c281a105905078241c1122049500c3)]),(23096492578202,[(6,0x3400341089040c40960895024c)]),(49704989735584,[(9,0x18807c4015081a820d40269010c108a06050240)]),(90915902426275,[(6,0x3020b4082901644086089700c2)]),(83784756864038,[(4,0xa086480920a19048a)]),(2449483254189,[(2,0x301052025)])] [(0,[(21,0x0)]),(801,[]),(0,[(22,0x0)]),(0,[(21,0x321000000000)]),(0,[(20,0x321)]),(0,[(21,0x321321)]),(0,[(19,0x321321000321)]),(0,[(20,0x321321000321321)]),(801,[]),(801,[]),(0,[(18,0x321000321000321000321000321000321000321321321321)]),(801,[]),(801,[]),(801,[]),(801,[]),(0,[(12,0x0)]),(801,[]),(0,[(11,0x0)]),(801,[]),(0,[(7,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[(6,0x0)]),(801,[]),(0,[]),(801,[]),(0,[]),(0,[]),(801,[]),(801,[]),(0,[]),(0,[])],
skip 383,
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 387,
skip 483,
skip 399,
skip 403,
skip 407,
skip 800,
skip 503,
skip 1369,
skip 800,
skip 800],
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
skip 270,
skip 808,
skip 808,
skip 808,
branch [skip 383,
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 395,
skip 491,
skip 399,
skip 1600,
skip 495,
skip 1698,
skip 407,
skip 411,
skip 507,
skip 808],
branch [skip 383,
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 1568,
skip 483,
skip 399,
skip 1600,
skip 495,
skip 1698,
skip 407,
skip 1608,
skip 503,
skip 1704],
skip 383,
skip 383,
skip 383,
skip 383,
skip 479,
skip 387,
skip 1568,
skip 483,
skip 1349,
skip 399,
skip 1600,
skip 495,
skip 1698,
skip 407,
skip 1608,
skip 503,
skip 1369,
skip 1704,
skip 2190]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified704 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 148, 704] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 148, 704]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 2 0 [42, 148, 704]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 2 0 [42, 148, 704] tree704 (by decide +kernel)))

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
skip 7,
skip 7,
skip 7,
skip 383,
skip 383,
skip 383,
skip 383,
skip 479,
skip 479,
skip 387,
skip 387,
skip 483,
skip 399,
skip 403,
skip 495,
skip 800,
skip 407,
skip 800,
skip 503,
skip 507,
skip 800,
skip 800]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified832 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 148, 832] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 148, 832]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 2 0 [42, 148, 832]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 2 0 [42, 148, 832] tree832 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 399,
skip 399,
skip 483,
skip 483,
skip 7,
skip 7,
skip 7,
skip 7]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 148, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 148, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 2 0 [42, 148, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 2 0 [42, 148, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2624 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 7,
skip 495,
skip 495]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2624 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 148, 2624] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 2 [42, 148, 2624]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 2 0 [42, 148, 2624]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 2 0 [42, 148, 2624] tree2624 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroupf0134260cd4dN0.H4 := by
  intro m hm
  change m ∈ ([672, 704, 832, 2368, 2624] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified672
  · exact verified704
  · exact verified832
  · exact verified2368
  · exact verified2624

end E19StarGroupf0134260cd4dN24

private theorem E19StarGroupf0134260cd4dN0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := E19StarGroupf0134260cd4dN0.main E19StarGroupf0134260cd4dN1.checked E19StarGroupf0134260cd4dN14.checked E19StarGroupf0134260cd4dN19.checked E19StarGroupf0134260cd4dN24.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := E19StarGroupf0134260cd4dN0.checked
