import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup33fac1c7bf7bN0

private def H1 : Prop := ∀ m ∈ [672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 584] ++ [m])

private def H2 : Prop := ∀ m ∈ [1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 584] ++ [m])

private def H3 : Prop := ∀ m ∈ [2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 584] ++ [m])

private def H4 : Prop := ∀ m ∈ [2240, 2688, 3088, 3136, 3200, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 584] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([672, 1296, 2368, 2240, 2688, 3088, 3136, 3200, 3328] : List Nat).all (fun m => (([672] : List Nat).contains m || (([1296] : List Nat).contains m || (([2368] : List Nat).contains m || ([2240, 2688, 3088, 3136, 3200, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([672, 1296, 2368, 2240, 2688, 3088, 3136, 3200, 3328] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup33fac1c7bf7bN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup33fac1c7bf7bN1

private def H1 : Prop := ∀ m ∈ [1296, 784, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 672] ++ [m])

private def H2 : Prop := ∀ m ∈ [3088, 2368, 2576, 1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 672] ++ [m])

private def H3 : Prop := ∀ m ∈ [3328, 3136, 2816, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 672] ++ [m])

private def H4 : Prop := ∀ m ∈ [1104, 1344, 3200, 2240], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 672] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([784, 1104, 1216, 1288, 1296, 1312, 1344, 2240, 2368, 2576, 2816, 3088, 3136, 3200, 3328] : List Nat).all (fun m => (([1296, 784, 1312] : List Nat).contains m || (([3088, 2368, 2576, 1216] : List Nat).contains m || (([3328, 3136, 2816, 1288] : List Nat).contains m || ([1104, 1344, 3200, 2240] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup33fac1c7bf7bN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([672] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 584, 672] [784, 1104, 1216, 1288, 1296, 1312, 1344, 2240, 2368, 2576, 2816, 3088, 3136, 3200, 3328] [800, 800, 0, 8, 8, 8, 8, 8, 8, 0, 264, 808, 0, 808, 808, 0, 0, 0, 0, 384, 384, 1568, 0, 1568, 1568, 484, 0, 0, 0, 408, 0, 504, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup33fac1c7bf7bN1

namespace E19InsideTwelveTwoGroup33fac1c7bf7bN2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64584686636418,[(21,0x1c009d006680230407808ca2055012280433004908048112404314068901c411a12170821828540c0202810120)]),(3582465840132,[(22,0x3200d8403c084d082281194045a021d00b2601721039022c810e280f12078843c411e121308218210c0c26028b0143)]),(106536019109381,[(19,0x6800b20038102c0415201a841140289802c842e4081140188454412a20430c0a84134142e08950129)]),(76436135811850,[(18,0x3800ba003c203e082702138082a4015101e600721068a0244212204904478213c0c1a04950122)]),(97118274302221,[(16,0xd005e2006900d4206a0424c00a420512088844c41262053090a8284410a202950128)]),(81562286490515,[(13,0x1c004c802e202a88094084a0124501224171084882343002060f0144)]),(107866098942484,[(15,0x6400710158400c1065201e810940479025c80ae2411108488144302a12030440)]),(81948619322520,[(8,0xc400d0822804d202086044209a0a15024c)]),(12475004970394,[(4,0xc804d02121217024c)]),(71819143717156,[(2,0x302072024)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree784 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92039541726465,[(20,0xc8026080f020f480ca0215009a4085202c8901c420220530c0a8412c142e0899042c81864090e0299012c)]),(99749731390850,[(20,0xe004e803340118203c0465102a82134048902248086280d120388414411a18150828822540c0202810120)]),(11389735895555,[(23,0x7000340158800c1056022a88154104a042d0116804b204a901445032241710868826440aa180509038220c0c2e0497024a)]),(19525251800068,[(21,0x1a006c803e100f040d8109a801d10028411408ca026500b2408b14008903c421e208f09098410c140208430309)]),(18577240040965,[(13,0x1a005c800e200b01054806a10450422405314018810c142e0619012a)]),(31492111794439,[(11,0x7001308195009a204d04068113202b8813c109e04890124)]),(97118242320653,[(8,0xc400e100f01174806a103441260851014a)]),(98462228814610,[(3,0x52026840d044b)]),(82120324179096,[(2,0x284110c01)]),(101396260987033,[(3,0x6020aa0090c0a)]),(92041418456474,[(2,0x310015005)]),(3582449137056,[(3,0x5400a08870143)]),(92098377606568,[(2,0x380150500)]),(99836886191531,[(2,0x2810d0143)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified784 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 784] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 784]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 784]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 784] tree784 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(35928664849794,[(18,0x38013a00cd0046080f0119440aa023c8402408914068823440861051050a8223c0c0202810120)]),(44963372148229,[(22,0x340059001c4016020a900d440aa0845022a809540289085c81022803110b8841c4086104d050b822540c320495012a)]),(9122800665991,[(17,0x1c004d0066200b08198208a020500a6601530049085c422a20550c048480c109e04890124)]),(58981329935114,[(15,0x70017080f8209c0415101e8111300390204410a180504478213c0c2a04950122)]),(41376691587598,[(18,0x320198805c203e040e88034087a020cc0324081140c88434410a205909048412c112e0857024a)]),(1914267411984,[(15,0x6401b10138402c0455202a821740819802480aa210b10488604c0c1e028f0127)]),(66561359106834,[(14,0x38015840ac1056041701094100a022d00a6405111008820c112e084b0140)]),(19905168720404,[(7,0x6083301194807a200480ae28110901)]),(82136963245208,[(2,0x260110509)]),(108543623180441,[(3,0x6041e22090c08)]),(106259643902236,[(2,0x24051050b)]),(1878185058719,[(2,0x240430244)]),(36634771431716,[(3,0x6040e90190425)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup33fac1c7bf7bN1.H1 := by
  intro m hm
  change m ∈ ([1296, 784, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified784
  · exact verified1312

end E19InsideTwelveTwoGroup33fac1c7bf7bN2

namespace E19InsideTwelveTwoGroup33fac1c7bf7bN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(71351001784576,[(18,0x31015820ac0455401e88134041a015cc0224207204b8883c420a180d090b8222c091202830123)]),(46973131104258,[(22,0x34009880bc2066080f01195006a2055012260092100902245022240710468605420ae1051050a822540c02028f0121)]),(19525251800068,[(21,0x1a006c803e100f040d5003a2005082281194045a0164c02e408b14078903c421e208f09098410c108606130145)]),(27371160937989,[(18,0x340059001c4016020a900d4208a0144c016421720458a00c442e204308268285c112a06190129)]),(62368582041992,[(16,0xd0046400b10158208a40351006810d210b90124500a240f110a88114140608430247)]),(110654129767178,[(12,0xc203e020a9005202b88834410a2049082b82204109e060d024a)]),(98835150641419,[(8,0xc8065020a808710268600424120881012a)]),(296832316429,[(7,0x5201a840d20228844c41261211050a)]),(98566336977422,[(2,0x284150c0b)]),(40550945018642,[(3,0x5011640510140)]),(109255650512282,[(3,0x52022204b014a)]),(58945399464606,[(3,0x5401240510c05)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(59690164730368,[(18,0x38013880ac1056022aa00f4809a024d00ae601121039020c440e211710418485c111606090123)]),(21876974342785,[(19,0x6080f020f4806a20350202804d120c8886442022099102c8602c142e0895042a81864090e0299012c)]),(37571858629251,[(21,0x1c000d005620030415808aa802d2016881541049020c80a22083102a86014242a0883030b8125c092a02830124)]),(38766841598980,[(27,0x6800f10078109c081e022aa0074400a104502328099402c9805c840e408b20438903c421e208f0c038484c240e104305038221c108606130143)]),(53724433393157,[(9,0x1a002c04150822821130058885c422a2043012a)]),(14859182349066,[(7,0x70016820d3003908344092084f024a)]),(105914393911565,[(6,0x3800d4106a042480a224111084)]),(37255678827918,[(10,0x28203404190824482a20590c0b8482c209604950124)]),(37098497450128,[(9,0x1c00bd003620270419420b90154442a1053050a)]),(75357452096274,[(4,0xc082d011640511100)]),(57862484681880,[(4,0xa8024808224070509)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(982257606912,[(18,0x380139007c4056082b01155007a204d00ae600f204b8883c420a180d090b8222c091202870123)]),(82157545334146,[(19,0x620230407808cc0445102a80913004902248086280d120388234302a1051050a822540c0202810120)]),(37117437844484,[(21,0x1c00cc803e100f040d5003a104504328119404ca0164c02e408b20218a03c481e210f104784814208608430309)]),(27301820868101,[(16,0xc800e200b01054808a10450422810730059020450062217102186034241a0619012a)]),(54582698152454,[(15,0x60826a0094804a10250412804512018840c4106104505058222c108a048f0145)]),(53572489019784,[(14,0x380119002c4056081e900d440aa043480922805110a88114141608430247)]),(66673664656138,[(6,0x3010511068812420ae08810427)]),(12859372804876,[(4,0xc402d022a80950447)]),(6408533061901,[(5,0x18403a403440a60295012c)]),(32651025210896,[(3,0x6100aa00b024a)]),(48969072530194,[(3,0x6102a808b1100)]),(108543623180441,[(2,0x2810b014b)]),(57028845058714,[(2,0x280911027)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74344294835457,[(17,0x19004c101e041ea009420ca04050132804d204c9016450122101082582854113208590243)]),(50958365638018,[(23,0x700274011840cc101e023284134089a024500a660092100902248086280d12038823424021051050a8223c0c2202810120)]),(99316306379267,[(23,0x700031001820bc1055082a82094085a022d0096601320419014450322083102a8485420a2088304288185c092e04950141)]),(82747307234308,[(12,0xc8036100f021350039081c481e210f10478481c108606130143)]),(18162776221189,[(15,0x6800b20038082a104504228051210b9022c442e204308268285c112a0619012a)]),(41251754810250,[(11,0x7001740078106c0415041a6007210688424409204950122)]),(105879950438669,[(11,0x6802f10038403c045d0422420512088814c142a0851012c)]),(107362429999630,[(11,0x62017080f4101a040d0106241511048846440b212090429)]),(14962236007952,[(4,0xd0026100a8097024a)]),(4988699693842,[(2,0x240511100)]),(55257061313044,[(10,0x38019880ac2006083301195001888442416028b0125)]),(37095054791190,[(3,0x6802aa0132104)]),(91649502438810,[(2,0x22205024c)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup33fac1c7bf7bN1.H2 := by
  intro m hm
  change m ∈ ([3088, 2368, 2576, 1216] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified2368
  · exact verified2576
  · exact verified1216

end E19InsideTwelveTwoGroup33fac1c7bf7bN3

namespace E19InsideTwelveTwoGroup33fac1c7bf7bN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(91125445251074,[(18,0x34011880bc101d040280913004908048112404314088901c411a1815082b84144111e06010147)]),(44963346982405,[(19,0x6800b10058082a4035082282114083a0144842e408b140189064442e204308268285c112a0619012a)]),(66536229903114,[(17,0x1a003c044e020a900541069801c841a40571404888344212208510248213c0c1a04950122)]),(72440042528014,[(23,0x6201708178407c0825082a82034081a020c84124081120a88824421a208f102c8605c2416104b05048221410ae060f0124)]),(32487540669071,[(19,0x6200704158201c0405102284154041a015c842640891406890344406210d10468484c208608450144)]),(10710360957840,[(14,0x340098809c201608330115480aa105cc012405510258604c241e1053024a)]),(13784759161618,[(8,0xd0046102b020b4045a014cc02240510140)]),(37581821379475,[(4,0xa2004c02e060f0122)]),(2302246306324,[(10,0x304198105a403d02126011202b8a04440a2028b0125)]),(32117800414357,[(4,0xc1024c026404b050c)]),(107453065728150,[(2,0x290111042)]),(82155344371865,[(5,0x18107a042d00961811024a)]),(38876165793178,[(5,0x1a001a204440960a13024c)]),(27370790770972,[(2,0x302154402)]),(29971804437280,[(2,0x2880d2021)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(39469160387201,[(17,0x1a001c8066080f020f4806a0405009a281510808602c142e0895042a81864090e0299012c)]),(47144971909122,[(20,0xd0046202f0407480ba0805012260092100902248086280d120388234302a1057082882854111e08430300)]),(90348414665219,[(18,0x31001820ba08250116804b30099020c80a22819104188154300a121504418185c092e04950141)]),(81097902955524,[(20,0xd0036401f10058206a801d08228119404ca0164c02e408b14078903c421e208f09028410c110e08430309)]),(9092925338637,[(19,0x6800b2013880bc045d201a840d4108a0424840a4085202289044442a211310498814c142a0859012c)]),(46051771849998,[(14,0x302098087a105501064081120a88824411e20590c0b8482c209608850124)]),(63615625537040,[(8,0xc0435008e600921078a02c20a604950127)]),(22958758810386,[(8,0xc801e041701094206a014c80a222010140)]),(47392984810900,[(6,0x301095001860541102060b0125)]),(2990533910681,[(4,0xc083d40124041024a)]),(65265518339482,[(7,0x60832a00b11028414c14260499014a)]),(106192030587164,[(2,0x302153005)]),(17771512042269,[(2,0x224050145)]),(29420930446752,[(2,0x2a0052101)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83243465499905,[(19,0x6103304078107a40650202804d204c90164502a241910808826440b21815082582854113208590243)]),(24582818465155,[(23,0x700031001820ac0826022a88054085a022d0096408320288a064482e211910418816440aa180509048220c0c2e04950141)]),(89893995977732,[(17,0x18403c10360426a0074400a10450132408b20218a03c481e210f104784814208608430309)]),(88945984218629,[(16,0xc4016020a900d4208a084500a2421720409014c50062217102184134142e0619012a)]),(45788752095750,[(16,0xc10360226a0094804a10250412421712018840c4106181108228222c108a048f014b)]),(48944043858698,[(11,0x6101f04154802a0834841a220d108488124109e04950122)]),(12859367037708,[(11,0x6201708015006a0455012a4217110b88214111e0841012b)]),(9157370851597,[(4,0xc201c48220295012c)]),(45789778844174,[(2,0x222090c0b)]),(111813169658511,[(3,0x5102242131101)]),(1914318266512,[(2,0x218130127)]),(19492044050582,[(3,0x7001e42090124)]),(73324230108312,[(2,0x288130128)]),(30993158643865,[(4,0xe002d401210590507)]),(82856630903450,[(2,0x280910509)]),(58559106757792,[(2,0x380150422)]),(73737428556065,[(2,0x3800b1104)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29551586137474,[(19,0x7002740118203a2055082680914029980248402408920218a0444402208d0c0a84144111e06110140)]),(63818403774979,[(20,0xe0006802b1001820bc1055102a82094041a012c812a4051140c8820c40a21805090a8185c092e04950141)]),(56324629632004,[(19,0x6401f08078109a200508228099402c9805c8116240f11038823c410e1213090384114108606130143)]),(44963372148229,[(18,0x340059001c4015201a84114108a0144842e4081140189064442e204308268285c112a0619012a)]),(71014393151752,[(13,0x1c006d0046202b040f48069805c842e4049120788854141608430247)]),(57748724718346,[(11,0x70017080f4802a203cc00e420d202b88124111e04950122)]),(17953430286605,[(8,0xc201d201a821130098822c10b20295012c)]),(1811458071054,[(7,0x64033080f11048482420960885024a)]),(54750813038096,[(3,0x5012e0a0f0127)]),(66561359237906,[(3,0x604164051044b)]),(28785727603603,[(4,0xc8024482e18010122)]),(2312983724564,[(4,0xc800e083240570125)]),(89854353871382,[(5,0x1a00ac085d202228070904)]),(82120191534232,[(2,0x220850509)]),(99747530416281,[(3,0x6041e1811024a)]),(6168849719966,[(2,0x302071024)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup33fac1c7bf7bN1.H3 := by
  intro m hm
  change m ∈ ([3328, 3136, 2816, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified3136
  · exact verified2816
  · exact verified1288

end E19InsideTwelveTwoGroup33fac1c7bf7bN4

namespace E19InsideTwelveTwoGroup33fac1c7bf7bN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47110570065282,[(21,0x1c009d0066802308198203c0465401a90174048980248402408914088901c411a181508288223c0c0202810120)]),(108112399401475,[(21,0x1c000c4006082f0415420aa042d0116804b30099084c81064051104188154300a121504418185c092e04950141)]),(45913530997764,[(20,0xd0036401f08078206c0835400e8411408ca026500b2601720458a03c481e210f104784814208608430245)]),(44963363759621,[(18,0x3400b9001c4016100b01054806a1045020e8051210b9020450062217102184134112a06190129)]),(92924504787722,[(13,0x1c005c203e020a900521039015c5012220d10848213c0c1a04950122)]),(70729938088205,[(7,0x62006241110898600c111608590145)]),(45789778844174,[(6,0x3201940418882440b218170904)]),(37470864528529,[(5,0x1900bc08143006088d0142)]),(40173080171282,[(3,0x6041640511203)]),(57913347759256,[(2,0x320172026)]),(76097366565279,[(7,0x6201f02138080a802c8086204b0907)]),(73504474772896,[(2,0x30415110b)]),(38208248626339,[(2,0x3020b4809)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64702797725058,[(20,0xe004e803340118203c04652026809130049080481124043120388234302a0a15044a821440c0202810120)]),(37743655223811,[(20,0xe000620030417820aa10550216808b40259804c81064051104188154300a121504418185c092e04950141)]),(73848130933764,[(20,0xc8036100f02134109a081d023280994043a0164c02e420720438903c421e208f09098410c1086048b0143)]),(106192424871429,[(19,0x7000b400b9001c4015201a84114108a0144842e4081110b884544086181508268285c112a0619012a)]),(35481139917069,[(15,0x620070807808ba4035081a8211210289044442a211310298600c20a20859012c)]),(59073680793104,[(16,0xd0026100b040d8086a106502068097204890154442a120f082382854092a028f0127)]),(5164712486040,[(6,0x308118088a012414260615024c)]),(29378787483801,[(4,0xc083d20321811024a)]),(18299861784860,[(4,0xc0855081a20430902)]),(58945407853214,[(2,0x30207044b)]),(29970688816544,[(4,0xc1054808621050449)]),(23303444126631,[(4,0xc8036040282012029)]),(91095460496301,[(4,0xc1025040a40451109)]),(29296987734318,[(2,0x2220f0244)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(50752693943682,[(21,0x1a008c2066080f02018082a8035102a809130049022480862811120388234302a1051050a8223c0c0202810120)]),(35481204405261,[(19,0x6800b20138403c045d081a8211402c90814810a404512088885442262093102984164142a0859012c)]),(89750916602382,[(20,0xc8066101ea0194101a0214c0324081140c8905444122119104788164302e120908258221410ae060f024a)]),(107467241628560,[(15,0x68013200b8402c0435082e810330049022480aa280b0c098483c20a60499024a)]),(29807426554641,[(17,0x1900bc104e040a880d4207a085d021e80492102890644232180305068225c090e02850124)]),(110919689196306,[(9,0x1a00ac082d102e808b21088880410ae084b0140)]),(6245455594387,[(2,0x220470144)]),(46460968290836,[(8,0xc10651002810911088821440a212030423)]),(1910682702358,[(6,0x2a0134026908245026280d0904)]),(64571831877785,[(3,0x5021680410306)]),(91639839548826,[(4,0xc0815009e60031025)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(866292972032,[(16,0xe004e082b01155007a404d0126805730089081c812e2207108b8485c111606090123)]),(30673062646401,[(16,0xc8026041f01014806a20350202804d140a8814c20a60a17042a81864090e0299012c)]),(11979926814082,[(17,0x1c009d0046080e88154048980248402408920218901c411a12010828828540c2202810120)]),(63505716911108,[(15,0x6801b040d5003a104502328099402c9805c8116240f108784814208608430309)]),(97326942430725,[(8,0xd001508228211210b9022c442e2043012a)]),(106196617527560,[(13,0x1c006d0045400a900d40869085c80922215102484124141608430247)]),(76436126899082,[(6,0x2820d300388424141a04950146)]),(53103476224269,[(4,0xa103480a20a15014a)]),(14988421138958,[(4,0xa020c40b21209024a)]),(37055547614736,[(3,0x5042e40550829)]),(37974054130450,[(2,0x282010425)]),(65260149892506,[(2,0x2a00b014a)])] [(0,[(19,0x0)]),(0,[(19,0x862000000000000000000000000000000000000000000000000)]),(0,[(22,0x862000000000000000000000000000000000000000000000000000000000)]),(0,[(20,0x862000000000000000000000000000000000000862000000862000)]),(0,[(20,0x862000000000000000000000000000000000000000000000862000)]),(2146,[]),(0,[(19,0x862862000000000000000000000000000000000000862000000)]),(0,[(20,0x862862000000000000000000000000000000000862862000000862)]),(0,[(19,0x862862862000000000000000000000000000862862000862000)]),(0,[(13,0x862000862000000000000000000000000)]),(2146,[]),(2146,[]),(0,[(12,0x862862862862862862000000000000000000)]),(2146,[]),(2146,[]),(0,[(12,0x862862862862000000000000000000000)]),(0,[(12,0x862862862862862862862862000000000000)]),(0,[(11,0x862862862000000000000000000000)]),(2146,[]),(0,[(5,0x862862862862862)]),(0,[(5,0x862862862862862)]),(0,[(4,0x862862862862)]),(0,[(4,0x862862862862)]),(0,[(4,0x862862862862)]),(2146,[]),(2146,[]),(2146,[]),(2146,[]),(2146,[]),(2146,[]),(2146,[]),(2146,[]),(2146,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 672, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 672, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 672, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup33fac1c7bf7bN1.H4 := by
  intro m hm
  change m ∈ ([1104, 1344, 3200, 2240] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1104
  · exact verified1344
  · exact verified3200
  · exact verified2240

end E19InsideTwelveTwoGroup33fac1c7bf7bN5

private theorem E19InsideTwelveTwoGroup33fac1c7bf7bN1.checked : E19InsideTwelveTwoGroup33fac1c7bf7bN0.H1 := E19InsideTwelveTwoGroup33fac1c7bf7bN1.main E19InsideTwelveTwoGroup33fac1c7bf7bN2.checked E19InsideTwelveTwoGroup33fac1c7bf7bN3.checked E19InsideTwelveTwoGroup33fac1c7bf7bN4.checked E19InsideTwelveTwoGroup33fac1c7bf7bN5.checked

namespace E19InsideTwelveTwoGroup33fac1c7bf7bN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 1567,
skip 479,
finish [(12838920260994,[(23,0x7002740118203c0415102a8091402198024a02e420120449010c501a240710468505c24021051050a8223c0c2202810120)]),(26672077380612,[(26,0x3400d9007c103604269019440ca10450232808b4043a0165008e601722039022c501e241110878823c410e204709028410c108606130145)]),(103374256117253,[(11,0x64006900d420a9102c842e20430a0c82824112a08530129)]),(74793310821130,[(19,0x7001740078109c0415101e600728029101c841a2809108488124241a105705068223c109e04950122)]),(59187263811853,[(10,0x302118084a10350212500521028503c142208910128)]),(13940174193555,[(4,0xc802e02129015280a)]),(77069037191700,[(5,0x19001a042480ae21090a09)]),(62339572655514,[(5,0x19009a40450212804f024c)]),(72730171720095,[(3,0x6042640430244)]),(31070239307168,[(2,0x2840d2021)]),(36939986313513,[(2,0x2900d202b)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 387,
skip 483,
finish [(53758806833664,[(18,0x38013880ac1056022a900d4409a015cc022500d220890844812e2117090b8220c0c1202870123)]),(26672077380612,[(21,0x1a006c1036042701154803a10450232808b4043a011cc02e4407204589044421e208f09028410c108606130145)]),(59771743938053,[(19,0x6800b02058082a40351022841540289802c88164081108a88254408618150a0c8225410a606170129)]),(13770407090954,[(16,0xe002e800f010544079801ca00e5005210688424410a2049082b8223c109e04950122)]),(111968116752653,[(16,0xe0036200704174408a04250122500521028903c412620530a078224410a20295012c)]),(39231088821139,[(3,0x6202a84192801)]),(58153865917592,[(9,0x18801c105d08228109402490854480e1803024c)]),(10136797120921,[(12,0xe002e041f010548059400c80862409108388224302a14190306)]),(79872512917788,[(13,0x18083a2015081a810740469802c880a404310828822c301e1205050b)]),(110130760520477,[(2,0x218050145)]),(55137985675679,[(11,0x7002f100f8204c084d00a24043120b8812c241e0a070244)]),(48662425875872,[(6,0x2840d20429010c20a20a090443)]),(83083510161697,[(5,0x1a00ba4054a0060a0d0244)]),(107308730491177,[(2,0x214050507)]),(14863073316267,[(2,0x2404f0143)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(35468170402820,[(26,0x380199007c201e081a90074208a046501168087402ca011cc02e440720459010c501e241110878823c410e204709028410c108606130145)]),(33349130298885,[(17,0x19001c4056020a84154083a0144c016440b2040882544086180d0a0c84834142e06170129)]),(91962432094986,[(14,0x3800b8407c044e020a50052203884444092105704408213c0c1a04950122)]),(6414973907213,[(25,0x18801c201e0222900d4408a103502228091402898014a00a44052045890444226209310298485414220891042880a54052202590128)]),(93107158877075,[(14,0x380099005c20260212880928018905c422e18150a0a8411c1092060f0144)]),(94661223139860,[(12,0xc104e023288014084a023ca02e4057140086054141608830123)]),(55957008847765,[(2,0x224170446)]),(44033318400024,[(11,0x6400f10034801a204d0212804930038901c14260893024c)]),(59614820436377,[(3,0x6203240430a0c)]),(31070239831200,[(3,0x48086120f0240)]),(30306952028449,[(2,0x310151404)]),(11819919162531,[(4,0xe003c302e0a170245)]),(19346994962857,[(5,0x140468a024280e0899024c)]),(45239638917294,[(2,0x210530501)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(19,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 495,
skip 1695,
finish [(110865345979141,[(19,0x6202b02058082a40350832841540289102c842e40812029882544086180d0a068285c0c320499012a)]),(45785611993351,[(20,0xe0026103304118086a40151026841140499405c882e421720409015c4822211510278480c0912024f0124)]),(48405031754506,[(19,0x6101f04158109c0415101e500728029101c841a28091084882144092105704478213c0c1a04950122)]),(32803279712525,[(27,0x7002310038408c08460222900d4408a103502128091402894014880a420520458903c4226209310298503c14220891042c82144052a02910128)]),(4647874091152,[(17,0x1c006c404e08329015420ca040d012e4091202a8a0144206181309078414c140a04950147)]),(57922820342675,[(12,0xe0026040a81094046a0124482e20970c0a84814208e08490307)]),(29568759145365,[(3,0x70012404b0446)]),(23890090037398,[(5,0x18403c10350096280d0a01)]),(74287417139489,[(2,0x28047044c)]),(89652116267305,[(2,0x21205044c)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 407,
skip 503,
finish [(50084340152322,[(20,0xd0046202f0407808ca104d0226808f402198024a02e420120448a034480e208d082182854111e06010121)]),(26672077380612,[(25,0x1a006c803e200b040d8109a4015082281194045a0164c02e440720458a03c4822210f10478821c408e120508218284c108606130145)]),(85850760193541,[(21,0x1a005c800e040a900d420aa041d00a2600b22059085c81162815108a882544086180d0a0c8285c112a06170129)]),(109977682909962,[(17,0x1a003c400e04270105300394014880e420d14048842440921803082b8223c109e04950122)]),(15211089474573,[(14,0x320134806a10350212501120228903c422620930a078485414220859014a)]),(40330600743827,[(3,0x4482e18150144)]),(50680758125076,[(12,0xc40560833011940479015c50021815090a8480c110606130145)]),(108490882626712,[(5,0x1900ba042500920a13024c)]),(22168751690525,[(3,0x60232900f0248)]),(99118450786719,[(4,0xc084c8086120f0244)]),(31070197857696,[(3,0x60216808d0a07)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(15,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1703]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 584, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 584, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 584, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 584, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup33fac1c7bf7bN0.H2 := by
  intro m hm
  change m ∈ ([1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1296

end E19InsideTwelveTwoGroup33fac1c7bf7bN6

namespace E19InsideTwelveTwoGroup33fac1c7bf7bN7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [finish [(3731035627776,[(48,0xa803c242e8813090b9803c242e4411090b88414242f80130441c4054110704090441c04541106a00f0441a015c1106600f04419104411062207044188414110612170441e004c091310150244c04540912a00f0244a204c0912805702449803c09122207024488414091212170244e004c050f10150143c1024050f01150143a803c050e88130143a015c050e600f014391044050e21050143e004c048f10150123c1024048f01150123a803c048e881301239803c048e441101239025c048e210501238220c048e04890123),(45,0x310155007c1025401f01155007c4055102704094409c045510271015402bc102500af0115402be004cc01f10153007c1024c01f01153007a204cc01e80573007e004c882310152208c04548822a00f2208a204c882280572208e004c812f1015204bc1024812f0115204ba803c812e8813204be004c440f10151103c1024440f01151103a204c440e8057110391044440e40971103e004c420b10151082c1024420a88131082a015c420a441110829025c420b8013090bc1024242f0115090b)]),(94650883945089,[(48,0x9014c142e2101050b88214142e2053050ba4034112a5003044a9014c112a2053044ae003410ab0407042aa403410aa8085042a9400c10aa4407042a9026410aa2101042a8821410ab800d030ca40340c32880d030ca02140c32804d030c9400c0c324053030c884040c322085030c8814c0c32180b030c822540c320855030ca4034090e500302439014c090e205302438602c090e0a17024382154090e900d014c9400c05324053014c8814c0532180b014c821540532900d012ca021404b25003012c8821404b2180b012c),(48,0xa0134a006900d2203a0214880e900d204ca01348133800d2029c101c80a6900d2029a203480a680852029a40344202808510809400c420240531080e0034410b04071042a4034410a880d1042a0134410a500310429101c410a40531042e003440a704071029a403440a6880d1029a021440a6500310299101c40a640991029e0034301704070c05a02143016804d0c059101c301640990c059014c301621010c0588214301620530c05e0034142f0407050ba4034142e8085050ba0134142e5003050b9101c142e4099050b),(6,0xc101d201b04074042e0034a00704072801a2034a00680852801)]),(28775782384259,[(16,0xc04552016900b300cc400480a301152028a802c80a310011041c045441071001102a9020c242a4051090a8820c242b1001030bc04540c2ea00b030b980640c2e4083030b)]),(108035937836036,[(48,0xc401c482301151208a2004482281191208a02644822805912089022c482240431208a1044421e84111047a0464411f01150c03a1044300e81190c039805c300e24110c03a1044240a81190902a0264240a8059090289044240b040d0821c04542086a0070821a2004208684110821a04642086809908219805c2086440708219022c2086241108218843c2086208f0821a1044110e8119044389044110e10430443c401c108701150421a801c108684110421a046410866017042189044108612050421a04640c2610430309),(14,0xc401d082301154208c401d0233040d408cc401d01330115404ca1044c02e8119300ba0264c02e81192203a1044811681192045a1044808681192021)]),(30050599609861,[(35,0x310054108c0415042282113005a0844881682112040a1054442e8107110bc0414408684151021a0844408681071021c04142832a0110a0ca2044283282110a0ca041c283280510a0c9802c283240810a0c8885c283220430a0c8810c241b1005050bc0414142ea011050ba1054142e8107050b9802c142e1419050ba084410a6221704298506410a68415012ba041c04aa1419012a)]),(55684355166726,[(13,0x301132808a8024a02284092808a0824a02282091081a08244106a0090c08a0824302282090822a0824091e10450247a1024051610450145)]),(62275618145034,[(5,0x30415410694014441b800b082b8883420ae820d0440)]),(6964731293965,[(10,0xe00344822900d1208940144823800d0a0788424281e20930a078503c11222411014a8503c052a2411012c)]),(30827130508050,[(5,0x290131100a022c440240511100a022c281a40510a06)]),(108515852817181,[(2,0xa083c480a81190145)]),(1228935807394,[(2,0x88824301e104f0504)]),(11005068427301,[(2,0xa082c809224030505)]),(54566532094249,[(2,0xa0434a00a810d0243)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[(2,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 495,
skip 1697,
skip 407,
finish [(74099779805440,[(48,0xc1024242f0115090ba803c242e8813090ba020c242e6011090b91044242e2105090bc4054110704090441c04541106a00f0441a015c1106601104419104411062207044188414110612170441c4054091301150244a803c091288130244a015c0912601102448881c0912210502448485c091310150141c1024050701150141a803c050688130141a015c05066011014191044050621050141c4054048f04090123c0454048ea00f0123a204c048e8083012398044048e441101239025c048e210501238220c048e04890123),(44,0xc4055401f04095007c0455401f10154409c1025102701154409c4055010704094041c045501071015402bc102500af0115402bc4054c02304093008c0454c02288133008a020cc02280573008c4054882301152208a803c882288132208a020c882280572208c4054812f0409204bc0454812ea00f204ba204c812f10151103c1024440f01151103a204c440e80831103a015c440e441111039025c440f10151082c1024420a88131082a020c420a8057108291044420a40971082)]),(45516474856961,[(48,0xd000c142b0407050aa4034142a8101050aa0134142a5003050a9101c142a2419050a88404142a2053050a8412c142b4003044aa4034112a8101044a9400c112a2419044a8814c112a104b044ad000c10ab0407042aa403410aa8101042a9400c10aa4407042a8906410aa2219042a8840410ab4003030ca40340c32880d030ca04040c32804d030c9400c0c322101030c8814c0c32180b030c8412c0c320895030c821540c3340030243a4034090e810102439400c090e205302438602c090e104b024382854090e08550243),(48,0xc101d201b40034406d000d020304074080d000d009b04072801a2034a00681012801a0134a006900d2203a0404880f4003120ca40344832880d120ca04044832804d120c9400c48334003110ca403444328101110c9400c443340031080a4034420250031080d000c40a704071029a403440a6880d1029a040440a6500310299101c40a740030c05c101c301681010c05a0134301644070c0589064301622190c0588404301620530c05d000c209704070825a20342096810108259101c20962419082588864209621010825),(1,0x340034806)]),(20075007613956,[(48,0xa1044411e81191047a0164411e44071047c0454300e84110c03a022c300e60170c039022c300e208f0c03d0034242684110909a04642426805909099022c2426241109098823c242701150821a801c208684110821a022c2086601708219022c2086208f0821a1044110f10070421c04541086a0070421a10441086808b04219805c1086408b04218823c108612130421c401c0c2701150309a801c0c26808b03099805c0c26408b03098823c0c27400d0145a1044051681190145890440516180701458410c051608430145),(21,0x3400d5003d0035082310074208c045508231007408cd003501168411300ba0464c02e84112045a0464811680592045c401c482301151208a022c4822408b1208a1044421f400d1047c401c411f040d1047c0454411e88011047)]),(30084909016581,[(23,0x301054806a4034c016900d2045a1054442f10051021c04144086841510219022c408740050a0cc04142832a0110a0ca2044283280510a0c9802c2832408b0a0c8885c283220430a0c85064112a14190429d001404a6900d0129a105404a614190129)]),(106256083256074,[(8,0xc044ca00b010521039081c410a420710249081c20ae420704409081c109e4207024a)]),(6964769043469,[(41,0x2840d2808c400c840a900d2102a2034840a840d2102a0424840b10032022a4034808a880d2022a1034808a810920229081448224045120890114442a42051084901144212900d104994044412640451049a0424281e42050a0790114281e21090a078824c281e4045090a8814c242b10030508a1034142240850508901141422209305088503c1422900d014a94044052a4045014a8814c052a140f014aa042404b25011012c8904404b22093012c)]),(102415164545550,[(1,0x280832100)]),(97427341429521,[(11,0x2a00f280ba021ca02f04132102a803c840a8087102ba803c301a42050c06c042c141aa00f0506a021c141a180d0124)]),(36152898343698,[(8,0xa014c8417040b2028c042c80a2a0132028a022c80a2808b0a0690144112e40510305)]),(65301904175128,[(1,0x260010509)]),(102485705138591,[(2,0x9010c300e40430244)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 503,
skip 1705]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 584, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 584, 2368] tree2368 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup33fac1c7bf7bN0.H3 := by
  intro m hm
  change m ∈ ([2368] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2368

end E19InsideTwelveTwoGroup33fac1c7bf7bN7

namespace E19InsideTwelveTwoGroup33fac1c7bf7bN8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 387,
skip 1567,
skip 483,
skip 1665,
skip 495,
skip 1665,
skip 407,
skip 1673,
skip 503,
skip 1673]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 584, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 584, 2240] tree2240 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 407,
skip 1695,
skip 503,
skip 2177,
skip 1407]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 584, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 584, 2688] tree2688 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 584, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 584, 3088] tree3088 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 584, 3136] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 584, 3136] tree3136 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 584, 3200] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 584, 3200] tree3200 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 584, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 584, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup33fac1c7bf7bN0.H4 := by
  intro m hm
  change m ∈ ([2240, 2688, 3088, 3136, 3200, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified2240
  · exact verified2688
  · exact verified3088
  · exact verified3136
  · exact verified3200
  · exact verified3328

end E19InsideTwelveTwoGroup33fac1c7bf7bN8

private theorem E19InsideTwelveTwoGroup33fac1c7bf7bN0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := E19InsideTwelveTwoGroup33fac1c7bf7bN0.main E19InsideTwelveTwoGroup33fac1c7bf7bN1.checked E19InsideTwelveTwoGroup33fac1c7bf7bN6.checked E19InsideTwelveTwoGroup33fac1c7bf7bN7.checked E19InsideTwelveTwoGroup33fac1c7bf7bN8.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := E19InsideTwelveTwoGroup33fac1c7bf7bN0.checked
