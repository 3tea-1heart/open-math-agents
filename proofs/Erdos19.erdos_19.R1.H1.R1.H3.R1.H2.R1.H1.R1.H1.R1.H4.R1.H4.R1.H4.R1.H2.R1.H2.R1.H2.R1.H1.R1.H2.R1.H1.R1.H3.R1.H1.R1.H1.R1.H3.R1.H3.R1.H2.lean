import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N0

private def H1 : Prop := ∀ m ∈ [800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 584] ++ [m])

private def H2 : Prop := ∀ m ∈ [1216], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 584] ++ [m])

private def H3 : Prop := ∀ m ∈ [2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 584] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([800, 1216, 2576] : List Nat).all (fun m => (([800] : List Nat).contains m || (([1216] : List Nat).contains m || ([2576] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([800, 1216, 2576] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19InsideTwelveTwoGroupe29c9db6e9c7N0

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N1

private def H1 : Prop := ∀ m ∈ [3088, 1344, 2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 800] ++ [m])

private def H2 : Prop := ∀ m ∈ [1104, 3328, 1184, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 800] ++ [m])

private def H3 : Prop := ∀ m ∈ [1296, 1216, 2240], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 800] ++ [m])

private def H4 : Prop := ∀ m ∈ [3136, 3200, 2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 800] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1104, 1184, 1216, 1288, 1296, 1344, 2240, 2368, 2576, 3088, 3136, 3200, 3328] : List Nat).all (fun m => (([3088, 1344, 2576] : List Nat).contains m || (([1104, 3328, 1184, 1288] : List Nat).contains m || (([1296, 1216, 2240] : List Nat).contains m || ([3136, 3200, 2368] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupe29c9db6e9c7N0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([800] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 584, 800] [1104, 1184, 1216, 1288, 1296, 1344, 2240, 2368, 2576, 3088, 3136, 3200, 3328] [8, 8, 8, 8, 8, 8, 0, 808, 808, 0, 0, 808, 808, 0, 0, 0, 384, 384, 1568, 480, 0, 388, 1568, 0, 0, 2176, 408, 0, 504, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupe29c9db6e9c7N1

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44705430511618,[(22,0x34009880bc101e023288154048a010ca02e420120448a034420a208d0c0a8505c20ae1051050a8223c0c02028f0121)]),(24473054125060,[(24,0xd0036401f08078206a801d10028411408ca022d00b2500520459021c808e280f10878823c280e121308218210c0c2604870145)]),(31734172788229,[(18,0x340059001c4016020a900d420aa014481162815110b88454412a20430c0685064112a06170129)]),(109004862325514,[(11,0x6101f0105500594014840e4057102482204109e04950122)]),(917455090701,[(20,0xc804e200708075008a40351022840d408494044840a4045110a8884440a6140f090a8284410b20295012c)]),(66815208009752,[(6,0x31003820b8811c30060a13024c)]),(111282875010458,[(7,0x54016809111028812c302e10530509)]),(14577565384096,[(4,0xa04348086180f0443)]),(83874951191590,[(4,0xc10352002220f0246)]),(66184267062439,[(2,0x284170447)]),(47561010848940,[(2,0x212050447)]),(83142267210161,[(2,0x3010f090b)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(101385407358209,[(19,0x6401304078107a40650202804d28019026480b2210110428814c302a140b082582854110a08590243)]),(62503237598594,[(22,0x38013a00cd0046080f01194809a104d0226809140299080481122105104686054282e0a15044a821440c0202810120)]),(71717795042308,[(20,0xd0036401f08078206c084d08328213408ca026500b2408b11038823c410e121309038410c108606130143)]),(110899026765317,[(20,0xd002e400710058402c0415201a84154108a041d00a24081110b88454412a20430c0685064112a0617012a)]),(37201945407757,[(16,0xe005e402310038403a10350422500521028885442262053090a82244108e0295012c)]),(19402019871246,[(7,0x6200f08074101a020c441212090242)]),(65069325583251,[(4,0xa0234a02a20470307)]),(5136793101464,[(8,0xd004620070117280090854142604990128)]),(33226541310105,[(4,0xe002e020a1059024a)]),(106811085826332,[(8,0xc205e0202840d410aa023480861205030a)]),(49761895560608,[(5,0x1c00ac4014840640430828)]),(83703152499750,[(4,0xa400480ae220f0144)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(79889802601858,[(21,0x18808c101e02330111440aa0244a02e5011204490144501a2105104686054282e1051050a8223c0c0202810120)]),(36566876722180,[(21,0x1c00cc803e100f040d500ca801d10028411410ca02648116404314078843c411e121308218210c0c2606070123)]),(31699863381509,[(17,0x19001c4016020a84154108a041d00a24081110b882544086180d0a0c84834142e0617012a)]),(55168957008390,[(22,0x320139005a40251012840b4104a0425008a501120478a054420620830c0885034242e104b04228123c052e028b0122)]),(65024397214474,[(11,0x7001704158082a802d041a5005202b881241102084f024a)]),(917417242893,[(12,0xe005e20070807820bc0445201a500510288503c10b20295012c)]),(30118498177941,[(7,0x6201308058204a403d020e404b0446)]),(58678115586714,[(13,0x19009c40061002a00b4808a0245009e404f11028414c14260895030c)]),(98014942472476,[(2,0x3800d0c07)]),(68400844677535,[(10,0x380155005a0254442e204b0c038503c142e08510244)]),(31621071877280,[(4,0xc4016082a804d0240)]),(73796703977890,[(8,0xc1065402284012807888242412088d0144)]),(37012493893924,[(4,0xc201d1002204d0248)]),(4710113991718,[(2,0x288091107)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupe29c9db6e9c7N1.H1 := by
  intro m hm
  change m ∈ ([3088, 1344, 2576] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3088
  · exact verified1344
  · exact verified2576

end E19InsideTwelveTwoGroupe29c9db6e9c7N2

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1104 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44911052078466,[(22,0x38013a00cd0046080f0119480ba104d022680914021908048112280d108288234302a141708288223c0c0202810120)]),(45363909399556,[(24,0xd0036401f080d8403c1036041aa0195003a104502328099402c9401c840e408b20438a03c421e208f09038410c1086048b0143)]),(49326375609861,[(20,0xd002e400710058402c0415201a84154083a014481022815110b88454412a20430c0685064112a06170129)]),(91275237346058,[(15,0x70017080f8082a802ca00a4207202b8a0244212208510248213c092a02570122)]),(72386319069453,[(9,0x18801a4034a00a420510298500c111608470145)]),(109623313024528,[(10,0x310138206c04550206809128099015430261419024a)]),(90358395011987,[(9,0x1c004c0424a02a2217102384814208e08490307)]),(57896708103320,[(7,0x640230417420890104408e0891030a)]),(76253253842336,[(9,0x18807a8015010e4043110b88144241e08870240)]),(53571976528810,[(7,0x6042aa00f2024860642802088b0145)]),(63069920464299,[(5,0x15001a405c809e06110241)]),(47561551383212,[(2,0x302091022)]),(76575668928814,[(2,0x304091107)]),(100734453221809,[(2,0x3020b4803)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1104 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1104] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1104]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 1104]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 1104] tree1104 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(88685895628802,[(19,0x680334011880bc101e0232820140479405c84024089140688414411a18150a0b84144142a088f0300)]),(21174651884548,[(24,0xc4036100f0213808aa200508228207408ca0265010e805928029081c8116408714078843c411e140509098410c108606130143)]),(46062858445573,[(22,0x340058802c1066020a900d420ca10550422810740289085c81164053110b8810c301a140d050b822540c320499012a)]),(108878162893578,[(16,0xd001e101e880f41069401ca00a4057140488424410a2049082b8223c109e04950122)]),(33037296417423,[(11,0x6082a88114044a020ca016220310228484c111204890144)]),(65121011521680,[(12,0xd0026100a9015404b9082480aa280b10818604c241e028f0127)]),(12685289345810,[(7,0x6102b020b480790144440208970425)]),(2370965717524,[(3,0x6041620470c0a)]),(94272923930774,[(2,0x290111042)]),(98419933454743,[(2,0x304150424)]),(79406113890457,[(4,0xc083c411204950120)]),(40364375037338,[(2,0x222050829)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92589314336001,[(19,0x6401304078107a20650202809940269400c81324059140a8840440a61819082582854113208590243)]),(88925876665730,[(19,0x700274011880cc101d0226809140299405c84024089140688414411a1051050a8223c0c0202810120)]),(36574258697220,[(23,0x6801b200f8403c10360426a0195003a200502328099402c9405ca00e420720459021c501e121309038410c108606130143)]),(917475963149,[(22,0x320118801c201e082f01114108a022d00b2500521028a01c4226211110498824440a62051082c8216409160295012c)]),(108187063720462,[(10,0x34007900ca080c81022085102c84824110a060f0242)]),(4063756443152,[(14,0x340098809c2016022a8215404b90824812240550c098483c141e028f0127)]),(27609439291665,[(9,0x1c00aa085c809221190c0184814111a084d0249)]),(20146391974803,[(9,0x1c004c405602128809104b8811c3002060f0122)]),(19969610236436,[(19,0x700334003880ac20060232a0034400a0425011e5015204b9015c441620850c0a82204108e060b0125)]),(20052537283094,[(4,0xc085d402620850241)]),(13435332337817,[(2,0x301054107)]),(67302406772122,[(5,0x15005a0144440a10530509)]),(26677326225823,[(3,0x6083222170244)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(24,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(26582811819394,[(19,0x700274019a008c101d2026881540479405c81124043140688234282e1051050a8223c0c2202810120)]),(66361016025603,[(20,0xe0006802b20018800c1005100a8209402590824812a4053140c8820c40aa121504418185c092e04950141)]),(54125606376452,[(20,0xd0036401f100d8403c1036042688014208a026500b2408b11038823c410e1213090384114108606130143)]),(48229023000069,[(17,0x1a002c800e200a900d420ca10550422805120409014c502a221710218603428320617012a)]),(33140253623687,[(10,0x308194208a080d01268053280b9085c40aa04890124)]),(55549969898250,[(4,0xc203c80ae04950122)]),(18509660434701,[(11,0x6402308074806a0844a00a4205110a88144242a0859014a)]),(56949836293648,[(8,0xc404e100a8419410b8506420a60a0f024a)]),(56665754452754,[(8,0xc082d201e8413202888804281a08970425)]),(29884953494419,[(5,0x140468825c302a18090144)]),(1844832389652,[(5,0x1c00cc1064441618010423)]),(90404109685270,[(5,0x1810b94054842a28070a08)]),(102495774187673,[(3,0x6041e20410c0a)]),(67096281372058,[(3,0x500a2204b0509)]),(109632530719135,[(6,0x3021321098885c300e08510244)]),(23373658394016,[(2,0x242090828)]),(76486171973921,[(2,0x290150244)]),(31097719335974,[(2,0x32009050c)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupe29c9db6e9c7N1.H2 := by
  intro m hm
  change m ∈ ([1104, 3328, 1184, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1104
  · exact verified3328
  · exact verified1184
  · exact verified1288

end E19InsideTwelveTwoGroupe29c9db6e9c7N3

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(67795132765570,[(20,0xe004e803340118203c0465102a8091210090224501a210510468810c302a121708288223c0c0202810120)]),(1383442584580,[(23,0x6801b200d8806c201e081b02134208a046501168087402c9081c8116408714078843c411e121308218210c0c26028b0143)]),(110899038819845,[(15,0x6800b20038802a4035082a805120408841c4086180d0a0c82824112a06170129)]),(73693799193354,[(20,0xe002e800f080f8109c044e020a880f28039401480ae28091084882144092105704478213c0c2a04950122)]),(71286186586381,[(18,0x38017900bc201e082f02178088a4035081a8109280290814500e209310298503c10b20295012c)]),(73917104021008,[(15,0x7001b10138086a10650206809728099082480aa18130a0c8414c140a04950147)]),(39073568412434,[(8,0xc0425201e840d40299014441060a17044b)]),(107924081984020,[(8,0xc800e202b04194400a0424808e12030441)]),(110776345441432,[(5,0x19008c105d009a0a13024c)]),(11227316901274,[(5,0x14808a013ca02e1217024a)]),(6872116837539,[(2,0x3020b0c0b)]),(93300968154536,[(2,0x288190a05)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(22,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(74979948422401,[(22,0x320098203c083d401284194080a0265009a5003204c901645012210110298502c242e104b050a8226410b20499014b)]),(44911051685250,[(24,0xe004e80334011880cc2066080f01194209a044d01228053210090224501a210510468505c24021051050a8223c0c2202810120)]),(80548281357316,[(16,0xd0036401f08078109a8065400e8411404c9405ca00e420720438823c208608430309)]),(23661810066949,[(13,0x1a002c800e020a841541089022c80a6281510838810c28320619012a)]),(37959796595594,[(14,0x3800ba003c044e020a820d280394014841a405710428812420ae04950122)]),(107566396190989,[(7,0x7002f10038403c045d042220530423)]),(12866291869200,[(7,0x6202708058206a0855012e4055024a)]),(2789676045074,[(13,0x18807c20560212840d4045a014ca01e4091202888804281a08970425)]),(55153982325268,[(8,0xe006680071015808ca800d0212220b0125)]),(93081080194200,[(2,0x2084d024c)]),(93675656598938,[(3,0x4440a1053024c)]),(112239403182364,[(2,0x282150444)]),(63077243568557,[(2,0x3040f1109)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(31016660030081,[(22,0x320098207c083e0202a00d4806a0405009a5003210c9026480b2281510298502c142e0895042a81864090e0299012c)]),(44945407753602,[(25,0x1c009d0046080f01055009a404d102a84134089a024500a65017210090224501a208d0a0b8480420a20a1504478210c0c2202810120)]),(27771723224068,[(18,0x3400d9007c1036042690194400a10450132805921039021c421e208f09098410c108606130143)]),(101724988679685,[(15,0x6800b20038082a4035082a821140289022c442e2107102185064112a0853012a)]),(73144168684426,[(14,0x3800ba003a0834a00a4057140488424410a2049082b828340c2a04950146)]),(53689739129101,[(2,0x304174108)]),(39254570870288,[(5,0x1440ba1065012e4055024a)]),(72189979542932,[(8,0xe00651002810f404794054441620510901)]),(41111873369504,[(3,0x48086120f0240)]),(41301802408225,[(3,0x4441210470248)]),(57486672124966,[(2,0x240491107)]),(54273863093675,[(2,0x304031103)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupe29c9db6e9c7N1.H3 := by
  intro m hm
  change m ∈ ([1296, 1216, 2240] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified1216
  · exact verified2240

end E19InsideTwelveTwoGroupe29c9db6e9c7N4

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3136 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(39812756198017,[(23,0x6800720198203c083d2032810140269400c84324099202c8a054420220530c058502c142e0895042a81864090e0299012c)]),(44945411782658,[(22,0x34011880bc101d202e84134100a044d01228053280b908048112280d108288234302a1057082882854111e08430300)]),(71581597602180,[(21,0x1a006c803e200b040d8109a8065400e90054109a02648116280f10878823c280e120708218284c108606070248)]),(9713548112909,[(18,0x340059009a4035081a8211408494044840a4085202288854412620530a078485410b20295012c)]),(65642850002448,[(14,0x31013808aa1065042e80974023940248112405514058604c283210530127)]),(20759735030546,[(14,0x3100f8105c04252026840d4045a014c8422405111008820c1106084b0140)]),(37581836878739,[(4,0xc4054408e10470144)]),(45836060214676,[(14,0x301095001a023ca02a420b110588144302a121509018220c0c26028b0125)]),(49203694298264,[(5,0x180879010414260615024c)]),(67302409917850,[(5,0x1820ca802c440a1053044a)]),(112239344539932,[(2,0x2a0052021)]),(32169709516192,[(2,0x2804d0907)]),(23782626713121,[(2,0x222090240)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3136 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 3136] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 3136]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 3136]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 3136] tree3136 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(13424473990401,[(22,0x320098203c083e0202a00d440ca10650202809940269402c81324059140a8814c302a140b082582854113208590243)]),(44705426847746,[(19,0x6803340118203c0415402688154100a0244a02e420120448a034411a18150a0b84144142a088f0300)]),(36101827179533,[(22,0x340059009c201d081a8211402c94044840a408520228a01c442a211310888824c40a6140f090a8416410b20295012c)]),(109616872709008,[(11,0x6801308058206c0455041e8103404b9082480aa120f024a)]),(27609447680273,[(11,0x60826840f40879012442321803090282834111a04870124)]),(108342792311570,[(10,0x3020b8084a020c440220830c0b8225c10960281012c)]),(37738578019219,[(13,0x19005c200510028119404c88444412e20470902821240c1e02890122)]),(2377425240596,[(8,0xa800d021240571105848540c26028b0125)]),(2460438516246,[(6,0x308078206c085d402621010142)]),(66795880866968,[(2,0x288132020)]),(61822517510297,[(5,0x18202a01044412060d024a)]),(101467137236006,[(2,0x288091107)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(53483937315328,[(17,0x1c009c4056082b01155007a204d00ae4211204b8881c422e2041090b8220c0c1202870123)]),(22220570153601,[(24,0xd0066080f020f808ca40650202804d28019086481324059110c88404413220530c058502c142e0895042a81864090e0299012c)]),(36397225513348,[(18,0x3400d8206c084e022aa0195003a20050822809920458843c411e140709038410c108606070248)]),(59155419801093,[(15,0x6800b10058082a8045201a8415410890204420e20430a0c8285c0c320257012a)]),(12110404328202,[(10,0x3800b8082a802d041a5005202b88214109e0615024a)]),(106470592229645,[(14,0x3800d8801c105d201a880d4206a084502125005210288244281e0295012c)]),(36878258609550,[(8,0xc401d04068083280590824209604950124)]),(24241203460751,[(7,0x6801e84174044a015c440612130144)]),(39426562629776,[(12,0xe005e2026a00b410ba040d012e4055110a8812c302610530507)]),(73158428316434,[(10,0x3100f4809a204d081a8201202888804112e084b0140)]),(19255114080663,[(6,0x2810f20218481c208a0899014c)]),(57878988022936,[(2,0x284090c01)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 800, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 584, 800, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 584, 800, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupe29c9db6e9c7N1.H4 := by
  intro m hm
  change m ∈ ([3136, 3200, 2368] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3136
  · exact verified3200
  · exact verified2368

end E19InsideTwelveTwoGroupe29c9db6e9c7N5

private theorem E19InsideTwelveTwoGroupe29c9db6e9c7N1.checked : E19InsideTwelveTwoGroupe29c9db6e9c7N0.H1 := E19InsideTwelveTwoGroupe29c9db6e9c7N1.main E19InsideTwelveTwoGroupe29c9db6e9c7N2.checked E19InsideTwelveTwoGroupe29c9db6e9c7N3.checked E19InsideTwelveTwoGroupe29c9db6e9c7N4.checked E19InsideTwelveTwoGroupe29c9db6e9c7N5.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N6

private def H1 : Prop := ∀ m ∈ [1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 1216] ++ [m])

private def H2 : Prop := ∀ m ∈ [2576, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 1216] ++ [m])

private def H3 : Prop := ∀ m ∈ [2816, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 1216] ++ [m])

private def H4 : Prop := ∀ m ∈ [3088, 2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 584, 1216] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1296, 1312, 2368, 2576, 2816, 3088, 3328] : List Nat).all (fun m => (([1296] : List Nat).contains m || (([2576, 3328] : List Nat).contains m || (([2816, 1312] : List Nat).contains m || ([3088, 2368] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroupe29c9db6e9c7N0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([1216] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 584, 1216] [1296, 1312, 2368, 2576, 2816, 3088, 3328] [808, 808, 808, 0, 0, 384, 384, 1568, 480, 1568, 1568, 484, 0, 0, 496, 2178, 0, 408, 0, 504, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroupe29c9db6e9c7N6

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(99886591131010,[(48,0x98024111e420104478901c111e1417044784804111e10510447e004c0c2310190308c20640c2301190308a044c0c22808f0308a014c0c2260090308902240c22280d0308882340c22088f0308e004c050340110140c4064050308190140c101c050301190140a104c050281130140a014c0502600901408a0340502240701408505c050210510140e004c048340110120c4064048308190120c101c048301190120a104c048281130120a023c048260090120902240482280d01208901c0482208d01208505c0482088f0120),(48,0xc2064240304070900c0464240284130900a044c2402808f0900a014c240260090900902242402280d09008901c2402208d0900e004c20a308190828c101c20a301190828a104c20a281130828a023c20a2600908289080420a2408908288a03420a2240708288823420a38013050ad0044142b1019050ac101c142b0119050aa104c142a8113050aa023c142a8053050a98024142a4089050a8901c142a208d050a8505c142a1051050ae004c111f40110447c4064111f04070447c0464111e84130447a044c111e80530447),(48,0xa104c811281132044a014c811380131406d0044501b10191406c101c501b01191406a104c501a81131406a023c501a8053140690804501a40891406e004c480f40111203c4064480f08191203c0464480e81131203a023c480e8053120390804480e40891203e004c411b40111046c4064411b08191046c101c411b01191046a104c411a81131046a014c411a42011046e004c282f40110a0bc2064282f01190a0ba044c282e808f0a0ba014c282e60090a0b90804282e40890a0b8a034282e208d0a0be004c240340110900),(41,0x340114209c4065082708194209c0465082740114089c4065022708194089c101d022740114047c4065011f08194047c101d011f01194047d004500a710194029c206500a704074029c046500a780133004c4064c01308193004c101cc01301193004a104cc01281133004a023cc01280533004e004c840310192100c2064840304072100c0464840284132100a044c8402808f2100a014c840380132044c4064811308192044c101c811301192044)]),(5231600638980,[(48,0xc084c410e501710439101c411f400d1023c1034408f02131023a1044408e81191023a022c408e501710239022c408f200f09029101c240a210f09028811c240b400d0821c803c2087021308219101c2086210f0821d00341087200f0421c1034108702130421a1044108681190421a021c1086601704219405c1086440704219022c1086241104218843c108620870421848141087400d0309c803c0c26501703098843c0c26204703098410c0c2608430309c803c0516501701459101c0516210f01458811c051608430145),(39,0x3200f4208c084d0823200f408cc084d0233200f4043c084d010f200f4023c084d008f0213300bc803ca02f0807280bc1034a02f0213280ba1044a02e8119280ba021ca02e8047280bc803c880f02132203a0464880e808b2203a0164880f200f2045c084c8117021314079405c501e44071407c084c482250171208d0034421f08071087c1034421f02131087a1044421e80871087a011c421e501710879101c421e408b1087)]),(106672791000581,[(13,0x32003210b9102c408642171021c800c283220430a0cc800c1412440b05048810c14132003044a9102c112a2043044ac800c04a6440b0129)]),(73693757250314,[(32,0xe002ca00b01132802e002c880f080f2203c0414880f800b1084908344213800b1024c203c409301051024c084c111e5005044788424111f800b0427c0414109e420d0427e002c092b4007024ac203c092b0213024ac0414092a6007024a94014092a420d024a8a024092a2109024a88124092a1057024a8213c092a5007012288424048a04950122)]),(103717484736781,[(6,0xc400c880b10031029c0844281e50050508c400c10a2140f0428)]),(31427789965585,[(5,0x221190506c805c0926810f02498481409260a0d0249)]),(98996907823890,[(15,0x3100f2028c205480a3020b2028c042480a2840d2028a022c80a240511203c403c42164051108590144410640510a058842c281a4051050090144112e40510140)]),(108954874429972,[(5,0x32003202ba042480ae405714009015c240640570309)]),(90868045330966,[(5,0x3800f202ac103480ab10170241a0134090640550241)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 1216, 1296] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 584, 1216, 1296] tree1296 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupe29c9db6e9c7N6.H1 := by
  intro m hm
  change m ∈ ([1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1296

end E19InsideTwelveTwoGroupe29c9db6e9c7N7

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(47110074934658,[(48,0x9010c111e240704478505c111e1201044784144111f80130308c40640c2308190308c04640c2281130308a014c0c2260090308902240c22404303088a0340c22208d03088223c0c2380130140c4044050308190140c101c050301110140a104c050281130140a014c050260090140940440502404301408a0340502240701408505c050210510140e004c048310110120c2064048304070120c0444048284130120a044c04828091012098024048250110120902240482280d01208901c0482208d01208505c0482088f0120),(48,0xa104c240281130900a0244240280530900980242402408909009010c2402280d09008901c2402208d0900e004c20a308190828c101c20a301190828a104c20a282130828a044c20a2600908289022420a2280d08288901c20a2208d0828e004c142b1011050ac101c142b0111050aa104c142a8113050aa0244142a8053050a98024142a5011050a90224142a4043050a8901c142a208d050a8505c142a1051050ae004c111f10110447c101c111f01110447a104c111e82130447a044c111e8053044798024111e50110447),(48,0xc101c501b01111406a104c501a82131406a044c501a80911406a014c501a5011140690224501a40431406e004c480f10111203c2064480f01111203a084c480e81131203a0244480e8053120394044480e408912039010c480f80131046c4044411b08191046c101c411b01111046a104c411a82131046a044c411a8053104694044411a40431046e004c282f08190a0bc0444282e82130a0ba044c282e80910a0ba014c282e60090a0b90224282e40430a0b8a034282e208d0a0be004c240308190900c101c240301110900),(48,0xc2065022704074089c4065012308194048c101d012301194048c404500a708194029c101d00a701114029e004cc01310113004c2064c01304073004c0444c01284133004a084cc01281133004a0244c01280533004e004ca02308192808c101ca02301192808a104ca02282132808a044ca02280532808e004c811310112044c2064811304072044c0444811284132044a084c811281132044a014c811380132021c4044808708192021c101c808701112021a104c808682132021a044c808680912021e004c501b10111406),(8,0xc4045082708194209c0445082710114109c2065042704074109c0445042710114089)]),(40415972727812,[(48,0xa801c8117200f2021a801c808644071407e0064421f08071087c1034421e84111087a0864421e80991087a0164421e501710879101c421e408b10879010c421e44071047c803c240aa00709029101c240a210f0902c803c2086a0070821a02642086440708218843c208780190421c803c1087040d0421a801c108684110421a0864108681190421a02641086601704219405c1086440704219022c1086241104218843c1086208f0421848141087200f0309a801c0c26809903099405c0c26210f03098410c0c2608430309),(16,0xc1035400f200f4208c803d0433200f408cc803d0133200f402cc803ca02ea007280ba0264a02f80192203c803c880e82192203a0464880e80992203a0164880f200f2045)]),(27507978970629,[(30,0xc2054881701052205c2054442f0105110ba1054442e8107110ba0144442e440b110b9022c442f08151021c0414408684151021a08444086810710219102c4086408b1021c800c283222170a0c8810c283220430906c800c142e440b050b8810c142f2003044a9102c112a2217044a8810c112a2043030bc800c04aa440b012a)]),(65024397214474,[(22,0xc04154012a0092203e002c441b0415110694014441b800b1024c10544092500510248883420aea0090440c0414109e220d0427e002c092b0105024aa8024092a5005024a88834092a2049024a8415c092a084f024aa8024048a04950122)]),(6960436326669,[(7,0x310032202c400c40a7100304288503c10a24405014a8814c052a0851014a)]),(44038542465810,[(3,0x3100f1100a022c440240511100)]),(91575304995348,[(10,0xc20054006808f1028a800c282621090a09a800c141621090505884241102a003014288424050a21090123)]),(20052624556566,[(9,0x310175009c804c090710170241c201c090681010241a01340906405502418a0340906120d0241)]),(79355037179928,[(3,0x28215024c98004093320070142)]),(58664156751258,[(1,0x20a13024c)]),(28321421440160,[(2,0xc4014422e21170240)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 1216, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 584, 1216, 2576] tree2576 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(88136139782146,[(48,0x90804411a40431046d004420af08190828c101c20a301190828a023c20a2600908289080420a2408908288a03420a2240708288823420a34011050ac405c142b0407050ac0464142a808f050a98024142a5017050a90224142a4043050a8901c142a208d050a84144142b40110447c405c111f04070447c0464111e600904479405c111e420104479010c111e2407044784144111f40110300c405c0c0308190300c04640c02808f0300980240c0250170300902240c02404303008a0340c02208d0300841440c02088f0300),(48,0xc0465011f10173004c2064c01304073004c0464c012808f3004c2064a02f0407280bc0464a02e808f280bc405c840308192100c101c840301192100a023c840310172044c2064811304072044c0464811310172021c2064808704072021c04648086808f2021d0044501b10171406c101c501b01191406a023c501a5017140690804501a408914069010c501b40111203c405c480f08191203c0464480e808f12039405c480e4201120390224480e40431203d0044411b10171046c2064411b04071046c0464411a50171046),(4,0xd0045011f10174047c2065011f04074047)]),(45100810937093,[(48,0xc0414408684151021a08444086808110219102c4086421710219022c408740050a06c0414281a82110a06a0204281a80510a069085c281a408b0a068885c281a20430a06a1054142e8051050b9102c142e2043050b85034142e8419044aa0844112a8051044a9102c112a2217044a8810c112a140d044aa01440c322043030cd001409330105024ca084409328051024c9085c09322217024c8810c09320a17024cd001404ab0419012ac041404aa8419012aa020404aa440b012a9022c04aa2419012a8503404aa0499012a),(29,0x34005420ac0415082b40054108c1065042301054108d001500a304194028c041500a301052205a0844881680812205a014488168415210ba0144842e84152045a0844811680512045a084448328051120cd0014442f0419110bc0414442e8415110ba0204442e8051110b9102c442e408b110bd0014408704191021)]),(64886928907018,[(47,0x340074088a1054c00e81113003a1054a00a81112802a0444880e81112106a10545012811114049101c50128111110694014441b40071084a10544212500510849101c4212420d1084a1054410a811110429101c410a8111102494014409340070427c0414109e84150427a0444109e6007042794014109e4407042790834109e220d042788424109e20850427a04440c1a210903068213c0c1a8111024a9801c092a5005024a8a024092a2109024a8213c092a811101229801c048a500701228a024048a21090122)]),(15756554514701,[(39,0x310174206c201d081b10174108c201d042310174084c201d021282113002a0844a00b10172202c201c880a82111409a0424481f10171029c201c40a708070a07a0424281e60050a078a04c281e81090448c405c10a2240f04288503c10a34017014ac405c052b0807014ac0444052a840d014aa0424052a6005014a94014052a4405014a8a04c052a240f014a8814c052a140f014a82144052b1017012cc201c04b20891012c)]),(77126388718094,[(35,0x304154081a040c810310071104c203c441310071086c203c421b04151086a080c421a8083108690204421a82031047c203c241304150904a1054241281030904a020c24126019090491004241240810904890542412210d09048823c241284150825a080c20968103082591004209622090825884342096210d044284824110b04150429a080c10a6808304299020410a612090429)]),(22648876780305,[(4,0xa043c141a21190506c4054090e10490243)]),(8836956967698,[(17,0x3020b4206c403d00a708154029c082d00a7020b3008a014cc023020b2048c082c80a2840d2028c082c480e40511100c082c281a40510a06c082c112f020b042ba014c050240510140)]),(55330769830803,[(7,0x221090a0a8825c282b010909028811c240a211701448411c051220970122)]),(3401758163476,[(17,0x3020b4084c082d011f020b280aa011ca02b020b220ba082c80ae8109202bc082c502280471408c082c4212804710849015c4213020b1028a011c2406405709018a0442407020b0823)]),(110751541891222,[(3,0x302091042a0134410b40150906)]),(40900172015002,[(2,0xc200409330413014a)]),(72674262426270,[(2,0xc081c091a12150246)]),(54107193516447,[(1,0x240430244)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 1216, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 584, 1216, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupe29c9db6e9c7N6.H2 := by
  intro m hm
  change m ∈ ([2576, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2576
  · exact verified3328

end E19InsideTwelveTwoGroupe29c9db6e9c7N8

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83776041444609,[(48,0x85064142a104b050ac101c1133020f044ca802411328101044ca013411325003044c9101c11322101044c8485c1132104b044cc101c10b3020f042ca802410b28101042c9400c10b24407042c8840410b21217042cc083c0932a009024ca04040932804d024c9400c09322809024c8840409321217024c8412c09320a15024ce0064052f1019014bc2064052f0407014ba8024052e8419014ba0404052e804d014b9400c052e4407014b90164052e2809014b89064052e2101014b88164052e1419014b8412c052e0859014b),(48,0x8a024283221010a0ce0064242f0819090bc101c242ea009090ba1064242e8101090ba0264242e804d090b9101c242e4099090b90164242e2809090b89064242e2101090b88264242e2059090be0064209708190825c101c2097020f0825a8024209684190825a04042096809908259101c2096409908258a02420962419082588404209620990825e0064142b1019050ac101c142aa009050aa1064142a8101050aa0264142a804d050a9400c142a4407050a90264142a4059050a89064142a2101050a88264142a2059050a),(48,0xa013481330407202cc083c80b2a009202ca040480b380191404c4064501304071404c083c501284191404a0404501280991404a01345012500314049101c501240991404901645013020f120ca04044832804d120c9400c483380191080c4064420308191080c101c4203020f1080a1064420280991080a01344202500310809101c4202409910809016442030407104cc083c41328101104ca013441325003104c9101c41330407102cc083c40b28101102c9400c40b24407102cc083c2832a0090a0ca04042832804d0a0c),(36,0xc4065401308195004c101d4013020f5004c083d083310194080c2065020304074080c083d02030407404cc083d013310194026c2065009b04074026c083d009b80192801c2064a00704072801c083ca006a0092801a1064a00681012801a0264a006804d2801e0064880f10192203c2064880f020f2203a8024880e81012203a0264880e804d2203c101c8133020f204ca802481328101204c)]),(89083423007493,[(48,0xa084488170419210bc0414842e8415210ba0144842f01052045a1054811682112045c041480a684152029a084480a70419110bc0414442e8415110ba0144442e440b110b9022c442e4053110bc0414408684151021a08444086421710219022c408701050a06a0844281a42170a069022c281a40530a068885c281a20430a06c0414142f0105030ca01440c32408b030c9014c0c322043030cc041409328211024c9085c09324053024c8885c09322043024cc106404ab0105012a9102c04aa408b012a8503404aa0499012a),(5,0x30105420ac1065042301054108c041500a301052205)]),(45785645547783,[(45,0x3010d5009c2065082308194101c20650127010d4049c0434a02e8203280be0024842f0819210ba804c842e8093210be0024810308192040e002480af0819202ba024c80af010d140aa080c502a4217140ae0024482308191208c0434482282031208a024c48224217120890204482240571208a080c422a4217108ae002440ab0819102aa024c40ab010d0901c0434209e820308279085c209f08190244c20640492a0130124a10440492809301249405c04922815012489044049221150124)]),(46195264789258,[(19,0x3080f110694014441b080f1042c044c410a84151042a0834410a420d1042c0414109e84150427a0834109e420d042788834109e20850427c203c0c1a50050306884240c1a208503068213c0c1a084f024a)]),(33348773819405,[(12,0xc400d081b10034108c400c840a81092102c400c810b10032022c400c482310031029c205c281f0117014ac400c04b28109012c)]),(50738118040078,[(21,0x310074041c401c441281031104a020c4413100710479014c411e22090825c401c110a820304429014c110a2415044288824110b10070429a020c10a6408104298905410a710070307a040c0c1e808303078412c0c1e08850307)]),(816761118864,[(1,0x31013024a)]),(40897499922,[(9,0x2808b0a068820c281b0109044ba1034112e4211044b85034112e140d04258820c04b20897012c)]),(28263047277461,[(2,0xe0024280780090422)]),(20052537282710,[(1,0x3800f0124)]),(70557737247896,[(1,0x220470442)]),(83219960963225,[(5,0x3800b1044e002c112b800b0306a80240c1a28090306)]),(54165175574943,[(1,0x380170244)]),(80403453106465,[(1,0x3800b1104)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 1216, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 584, 1216, 2816] tree2816 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(38333305077122,[(48,0xd0044111f10190447c101c111f01190447a044c111e8053044790804111e404304478505c111e1201044784144111f80130308c40640c2308190308c04640c2281130308a023c0c2280530308902240c22404303088a0340c22208d03088223c0c2380130140d0044050310190140c2064050304070140c0464050281130140a014c0502404301408a03405021417014084144050380130120d0044048310190120c2064048304070120c0464048281130120a023c0482408901208a0340482208d01208505c0482088f0120),(48,0xe004c282f40110a0bc2064282f01190a0ba044c282e808f0a0ba014c282e42010a0b90224282e40430a0b8a034282e208d0a0be004c240340110900c2064240304070900c0464240281130900a023c240280530900902242402404309008a0342402208d0900e004c20a308190828c101c20a301190828a044c20a2808f08289080420a2408908288a03420a2208d0828e004c142b4011050ac4064142b0407050ac0464142a8113050aa023c142a8053050a90224142a4043050a88234142a1417050a84144142b80130447),(48,0xd004500a710194029c206500a704074029c046500a780132100c4064840308192100c101c840301192100a044c8402808f2100a014c840380132044c4064811308192044c101c811301192044a044c811280532044e004c808710192021c2064808704072021c0464808681132021a023c808780131406d0044501b10191406c101c501b01191406a044c501a808f1406a014c501a4201140690224501a40431406e004c411b40111046c4064411b08191046c101c411b01191046a044c411a8053104690804411a40431046),(9,0x340114089c4065022708194089c101d022740114047c4065011f08194047c101d011f01194047)]),(49498174301701,[(48,0xd002c422b1005108ac2014422a8211108aa0144422a4419108a9085c422a408b108aa0844412a4419104ad002c408710051021c2014408701051021a0844408681071021910644086421710219022c408720030a0ca0844283222170a0c88454283220430a0cc800c142e4419050b88454142e2043050bd002c0c2f2003030b884540c2e2043030bd002c092b2003024ac4014092b0805024ac0414092a8211024aa041c092a8051024a9085c092a2217024a8810c092a0a17024ac800c04aa4419012a8845404ae0495012b),(25,0x3400b4108c800d042310054108c2015042301054108c800d020f20034028c800c88331005220cc201488330105220ca084488328107220ca014488332003210bc800c811682112045d002c442f1005110bc2014442f0105110ba041c442e8051110b91064442e408b110b)]),(55208251497226,[(48,0xc044ca00a80812802e002c880e80812203e002c42128081108494014421250071042e002c409280811024940144092600709069101c241a2109090688124241b4007082b9801c20ae4407082b8842420ae6007044794014111e4407044788424111e20490447e002c109f40070427c0414109e808104279801c109e500504279101c109e4081042788424109e2085042784834109e6007030a940140c2a1057030a8213c0c2b800b024a9801c092a5005024a88424092a120d024a8415c092a084f024a9801c048a50070122),(6,0xe002cc00f080f3003c0414c00e80813003e002ca00b080f2802)]),(41926984272398,[(23,0x302074087c8065010702074041c402cc0330207300ca043cc03302072200c081c810302071086c081c410b02070a0a98064282b20190904c8064209702070825c8064112f0207044bc806410a7100b0429c081c10a6810f04298505410a70207024a)]),(799580741136,[(15,0x282153004a011cc013200d2809a0854a02680472809c803480aa821514059404c501644091405a085420a6280b024ac8034051e600901479404c051e44090147)]),(19882926262545,[(11,0x30413410bc104ca02e810f280ba085c80930413108c90124423250170506a085c111b04130426a085c109a40490249)]),(61613548393234,[(13,0x3020b4029c082ca01f020b2028e0054440304151100a022c4402500f11009014444022201044b90844109622010425884240502084b0140)]),(29790037230100,[(2,0x98044141620510145)]),(20052628738582,[(2,0xc085c501a22090825)]),(79353828107416,[(2,0xc105cc00304171023)]),(106344067248281,[(1,0x3020f1020)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(22,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 1216, 1312] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 584, 1216, 1312] tree1312 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupe29c9db6e9c7N6.H3 := by
  intro m hm
  change m ∈ ([2816, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified2816
  · exact verified1312

end E19InsideTwelveTwoGroupe29c9db6e9c7N9

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N10

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44155632721922,[(48,0xd0024111f10170447c101c111f01190447a8034111e600904479405c111e420104478901c111e10510447d00240c0310170300c20640c0301190300a80340c0280910300980240c0250170300902240c02280d0300882340c02105103008223c0c0340090147c405c051f08190147c101c051f01190147a8034051e600901479405c051e280d01478901c051e10510147d0024048710170121c2064048704070121c04640486a00d0121a02440486600901219405c0486408901218a034048624070121882340486088f0121),(48,0xa8034811340091406c405c501b04071406c0464501a809114069405c501a4201140690224501b40091203c405c480f08191203c0464480e809112039405c480e4201120390224480f40091046c405c411b08191046c101c411b011910469405c411a42011046d002420a308190828c101c20a301190828a803420a28091082b9802420a2420108289022420a2280d08288901c20a2208d0828d0024142b1017050ac101c142b0119050aa8034142a8091050a98024142a5017050a90224142a2407050a88234142a1051050a),(30,0xd0025401b10175006c2065401b04075006c0465401b40094048c405d012308194048c101d012301194048c405cc01308193004c101cc01301193004a0244c0130819280bc101ca02f0119280ba8034a02e8091280bc405c840308192100c101c840301192100a8034840280912100c405c811308192044c101c811301192044)]),(22823786683396,[(48,0xa0164501e44071407a0464482280591208d0034421f08071087c1034421e84111087a022c421e805910879405c421e440710879022c421e84111047a0464411e805910479101c411f200f0821a10442086811908219101c2086210f0821d00341087200f0421c10341086a0070421a1044108681190421a022c1086601704219405c1086440704219022c1086241104218843c1086208f0421c803c0c2681190309a01640c26210f03098210c0c27200f0145a1044051681190145a01640516440701458843c051608430145),(29,0x3400d4208c803d082308074208d00350233200f408cc201d0233040d408cc803d0117400d402cc803d00b30807402cc103500b28411300ba0464c02e8059300bc803ca02e8411280ba0464a02e8059280bc803c880e81192203a022c880e80592203c803c811684112045a0464811680592045a1044501e81191407)]),(27885885761029,[(34,0xc0415082b01054028c041488174005110bc0414442e8415110ba0144442e440b110b9022c442f40051021c04144086841510219102c4086408b1021d0014283320030a0cc0414283280510a0c9802c2832408b0a0c8885c283220430a0cc800c110284150440a01441102440b04408885c1102204304408506411022043030bc800c04a6841501299102c04a614190129)]),(109004862325514,[(23,0x3080f2203a8024880e84152103c203c441a50051106c203c4092500510249081c4092220d082bc0414109e4207042788834109f4007024ac203c092b0105024aa8024092a5005024a9081c092a220d024a88124092a1057024a8213c092a04950122)]),(6960474076173,[(46,0xc400d081b10034084c400c880b20132102a0424840b20132022c400c808b08072022c045c808a840d2022a0424808a404514099011448231003110aa0424442a4045110ac400c40a681091029c201c281e81090a0790814281e40450a078a04c281f4005090ac804c242b0807090ac045c242a840d090aa0424242a4405090a90214242a4045090a8a04c242a2411090a8814c242b20130508a1034142281090508910141422404505088814c1422140f050890114052a2053014a8503c052a8109012c)]),(50738118040078,[(10,0xc1054441280831104c1054241280830904980642412208f0904a040c110a12090442c401c10a612090429)]),(27205038097296,[(7,0x30419202aa024480aa40551048c404c092a8117024a8a02c092a120f024a)]),(80900491729681,[(17,0x310034024c400c42324049108c884642826804909018846424068049050688464141a4049044b88464112e40490302c805c0926804902499012409262119024982834092621190122)]),(35225269588754,[(4,0xa014c841680830a068820c281a140d0425)]),(29790062396052,[(5,0x2a003202b9085c4212808f1028a800c2826a003090a)]),(61762851123224,[(2,0xc105c408e6001024c)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 1216, 3088] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 584, 1216, 3088] tree3088 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55408082139648,[(48,0x8841411061217044184104110780130420c4054108304150420c04541082a00f0420a081c108260110420910441082421104209025c10822207042088414108212170420e004c0c1310150304c04540c12a00f0304a015c0c12601103049025c0c1221050304841040c1208830304821040c1380130143c4054050f04150143c0454050ea00f0143a015c050e6011014391044050e2105014384104050e08410143e004c048f10150123c1054048f01150123a803c048e6011012391044048e4097012388414048e08830123),(48,0xe004c420b10151082c1054420a82071082a015c420a4411108290844420a40971082e004c242f0415090bc0454242ea00f090b98044242e4411090b88414242f80130820c1054208301150820a803c20828207082098044208244110820908442082409708208881c208221050820e004c140f10150503c1054140f01150503a803c140e8057050398044140e441105039025c140e2105050384104140f80130441c4054110704150441c04541106a00f0441a081c1106805704419804411064411044190844110622070441),(40,0xc4055401f04155007c0455401f10154103c1055040f01154103c405500af0415402bc045500af80133008c4054c02304153008c0454c02282073008a015cc02380132208c4054882301152208a803c882282072208a015c882380132108c4054842304152108c04548422a00f2108a015c84238013204bc4054812f0415204bc0454812ea00f204ba081c812f80131103c4054440f04151103c0454440e8057110391044440e40971103)]),(22409551860353,[(48,0xe006440a704071029c083c40a684191029a086440a681011029a026440a6500310299101c40a68419090ba0404242e8099090ba0134242e2053090ba1064142e8101050ba0264142e5003050b8814c142f020f044aa1064112a8101044a9400c112a2053044ac083c10aa8419042aa040410aa8099042a9400c10aa8101030c9400c0c322053030cc083c0932a009024ca04040932804d024c9400c09322101024c8814c09321217024c8285c09320855024ca1064052e8101014b9400c052e2053014ba040404b25003012c),(23,0x3020f5004c083d083304074080c083d02030407404cc083d0133020f4026e0064a00704072801c083ca006a0092801a1064a00682192801a0404a00680992801a0134a007020f2203a0404880e80992203c083c420284191080a0264420250031080)]),(41420166103683,[(39,0x31001408ac4005012a81152041e000480a310012028c105c80a301152028a802c80a281152028a025480a380011041c4004410704171041c04544106811510419104c410640511041c400440aa4083102a9020c242a4051090a8820c242a81150828a025420a22083082890144110620830428a02540c2e4051030b8820c0c2f8001024bc4004092f0115024b90144092e1051024b901440506809501248820c049204970124)]),(40415972727812,[(42,0xd0035400f400d4208c401d082301154208d00350233400d404cc04550133400d402cc084cc02e8411300ba0464c02e8099300bc0454a02f02132045a1044811680592045d0034482310071208c084c482301151208a0464482280991208a01644822501712089022c4823400d1087d0034411f02131047a1044411e805910479405c411f400d090289044240b400d0821c084c208684110821890442087400d044389044110f400d0421890441087400d0309)]),(53896232871429,[(24,0xd001504228415210bd0014442e8415110bd00144087010510219085c408740050a0cc04142832a0110a0ca0844283280510a0c9802c283242170a0c9022c283222170a0c8810c28334005050b85064142e1419044a8506410a74005012aa105404ae1419012a)]),(12110370773770,[(8,0xa0444841a8111110694014441a420d1042d001c092a6007024a90834092a220d024a)]),(15756587917581,[(8,0xe00344822820d1208908144823800d0a07a0424281e21090a0789044052a140f014a)]),(41826061163918,[(6,0xa020c841282031047a020c282a208f0a0aa080c092a24150124)]),(36127834742928,[(6,0xa106480aa8217202aa025c442a4055108190154283240550507)]),(70409641382674,[(3,0x3020b2028901444403020b0a06)]),(54700872715668,[(3,0x24047120889044141740030145)]),(45913607484832,[(1,0x220870504)])] [(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(22,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 584, 1216, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 0 [42, 140, 584, 1216, 2368] tree2368 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupe29c9db6e9c7N6.H4 := by
  intro m hm
  change m ∈ ([3088, 2368] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact verified3088
  · exact verified2368

end E19InsideTwelveTwoGroupe29c9db6e9c7N10

private theorem E19InsideTwelveTwoGroupe29c9db6e9c7N6.checked : E19InsideTwelveTwoGroupe29c9db6e9c7N0.H2 := E19InsideTwelveTwoGroupe29c9db6e9c7N6.main E19InsideTwelveTwoGroupe29c9db6e9c7N7.checked E19InsideTwelveTwoGroupe29c9db6e9c7N8.checked E19InsideTwelveTwoGroupe29c9db6e9c7N9.checked E19InsideTwelveTwoGroupe29c9db6e9c7N10.checked

namespace E19InsideTwelveTwoGroupe29c9db6e9c7N11

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 407,
skip 503,
finish [(41118411567745,[(48,0xc101c10aa900d042aa021410aa5003042a9101c10aa4085042a8840410aa900d030ca02140c32804d030c9400c0c324085030c9014c0c322101030c8814c0c32180b030c822540c320855030cc8064090e900d0243a0134090e500302439014c090e210102438814c090e180b02438285c090e08550243c101c0532900d014ca013405325003014c9101c05324053014c8840405322053014c8602c05320855014cc101c04b2900d012ca021404b25003012c9101c04b24085012c8840404b2180b012c8225404b20487012c),(48,0xc806480a704072029a403480a680852029c101c4202900d1080a02144202804d10809400c42024407108090214420240531080c101c40a6900d1029a021440a6500310299101c40a640851029c8064301704070c05a02143016804d0c059101c301640850c059014c301621010c058814c30172019050bc101c142e900d050ba0214142e804d050b9400c142e4407050b90214142e4053050b88404142e2053050bc8064112b0407044aa4034112a804d044a9400c112a4407044a9014c112a2101044a8814c112b2019042a),(18,0xc8065201b04074806c8065010b04074042c8065009b04074026c8064a00704072801a0214a006804d2801c8064880e900d2203a0214880e804d2203c8064810b04072042a4034810a804d2042)]),(48984828518402,[(48,0xa104c411a82011046a044c411a8053104694044411a40511046c101c208701110821a104c208682010821a044c208680910821980242086408908218a0342086240708218823420871011050ac0444142a8413050aa044c142a6009050a8901c142a208d050a8410c142b10110447c0444111e84130447a0804111e8113044798024111e240704478410c111f10110300c04440c0281130300980240c02280d0300882340c0210430300c4044051f01110147a104c051e8113014798024051e280d01478901c051e10430147),(48,0xc101cc01301113004a405cc01284133004a0804c01281133004a0244c01280533004c0464a02284132808a0804a02281132808c4044811301112044a104c811282012044a044c811310172028c046480a284132028a080480a281132028c4044501b04071406c0444501a90171406a104c501a82011406a044c501a80911406a014c501a5011140690224501a40511406c4044480f01111203a405c480e82011203a044c480e80911203a014c480e5011120390224480e40511203c4044411b04071046c0444411a90171046),(13,0x30111480bc4045082701114209c4045040304074100c0445040310114089c101d022710174048c0465012310114029c044500a710113004)]),(89798709182979,[(25,0x320194104c40048826820922099104c503244131041c400440aa8209102ac8064242b0417090aa022c242a804b090a9804c242a4413090a9020c242a4053090a8a064242a2083090a8485411072019030bc4004092e8209024b9804c092e2819024b84854092f20190141)]),(81647658769412,[(35,0x310055003c1035400f200f4208c803d023281192203a801c8116a0072021c4014421e84111087a0864421e84110c03a0864300e81190c039805c300e24110c038823c300ea0070902a1044240a8119090289044240a210f0902c803c2086a00708219101c2086210f0821c40141086a0070421a1044108682190421a0464108660170421890441086208f0421848141086a0070309)]),(91962432094986,[(18,0xc0414880f10031106c0414441a500511069101c441a40811106c0414409301050c01888343006220d082b8883411030105042788834109f0105024a88834092a1057024ac400c048b01130122)]),(9163750355981,[(27,0x2a0132808a804c880a900d110aa1034442a4045110aa103440a720130a07a804c281e82110a079804c281e40850a0790114281e22150a078844c281e20930a078814c281e2053090a8503c10b2a013014a8503c052b2013012ca804c04b2840d012c9804c04b22411012c8824c04b2140f012c)]),(49638606412302,[(3,0x281031104a020c4413010f0904)]),(32685384932240,[(8,0xc04354016a00b0c09c0434283281170a0ca025c2832280b0a0ca802c092a8117024a)]),(19282258416402,[(4,0xc102c440280531100a014c281a140d044b)]),(49581271567764,[(3,0x2810f1028a043c048e28010123)]),(24367774941981,[(1,0x2a0070448)]),(61702075859362,[(2,0xa8044141214070504)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1703,
finish [(72851565747716,[(48,0x8843c208620870821c40141087040d0421c0454108690050421a0864108681190421a021c1086601704219101c1086408b04218843c10862087042184814108710050309c201c0c2701150309a40140c2688010309a04640c2680870309a011c0c26601703099022c0c26404303098a03c0c26210f03098821c0c26204703098410c0c2608430309c4014092308070248c0454092290050248a2004092282190248a04640922804702489805c0922404302488a03c0922210f02488811c0922120502488410c092208430248),(48,0x9101c421e408b10879010c421f10051043c201c411f040d1043c0454410e90051043a2004410e82191043a0464410e804710479101c411e40431043c4014408f040d1023c0454408e90051023a2004408e82191023a0464408e408b1023c201c240b040d0902c0454240a88010902a0464240a80870902a011c240a601709029101c240a408b09029010c240a280f09028843c240a208709028811c240b08070821c1034208701150821a2004208682190821a04642086808708219805c2086440708219022c2086280f0821),(48,0xa2004c02e8219300ba0464c02e8087300ba011cc02f10052203c0454880e90052203a2004880e82192203a0464880f10052045c201c8117040d2045c0454811690052045a2004811682192045a0464811680472045c4014808708072021c1034808701152021a4014808688012021a0864808681192021a021c808710051407c1034501f01151407a4014501e82191407a0464501e80871407a011c501e440714079022c501e40431407c4014421f08071087c1034421e90051087a2004421e82191087a021c421e80471087),(24,0xc201d200b040d4802c0455200b10054400c1035100301154400c401504330807410cc103504330115410cc401502330807408cc1035023310054043c1035010f01154043c4015008f040d4023c0455008f1005300bc201cc02f040d300bc0454c02e9005300b)]),(45856700015365,[(48,0xa0844281a81070a06a0144281a408b0a068885c281a20430a06a1054241a24190906c4014142f0419050bc0414142e900d050ba1054142e8107050ba0144142e440b050b9022c142e2419050b8810c142e140d050bc4014112b0419044ac0414112a900d044aa1064112a8211044aa041c112a8051044a9102c112a2419044a8885c112a2043044a85034112a120d044a822540c322217024c8285c09331005012ac106404ab0105012aa403404aa8419012aa041c04aa440b012a9022c04aa2419012a8503404aa0499012a),(30,0xc4015082b0815420cc0415082b08154028c2054881680512205a105481171005120cc205448330105120ca403448328211120ca041c48328051120c9022c48331005110bc2054442f0419110bc0414442e900d110ba1054442e8107110ba0144442e440b110b9022c442f08151021a10544086440b1021c2054281b01050a06)]),(67223420470026,[(15,0x301132802a0834a00a50051106940144092220d082b94014141e208505078415c141e500504408415c11025005042788834109e5005030694014092a08810122)]),(76026877090318,[(18,0xc203d01068415300ca020c880284152029a105450328083120a9014c482a808311049014c441284151086a1054411e84150825890542096601904429014c110a210d0442a105410ae2415042b)]),(11585677316882,[(25,0x308152807a1034a01e808b2807a014ca01e500f1203a022c281a60070a0690144281a140d0425c403c050308150140c04240502900f0140a10340502805301409801c0502500f014090144050224070140850340502084b0140c205404b2808b012c9801c04b2500f012c)]),(41979867890579,[(19,0x288012801a2004482e5003108b9400c411a840f0c049805c301224170c048845c3012208d0c04860240c1e8801014491024051a2117014486024051a10490146a2004048a2117012288234048a18090122)]),(5600781290004,[(20,0xc104ca02e8109280ba023c40a304130c0ac0464302a820b0c0aa0424302a808f0c0a9104c302a40850c0a9015c302a22110c0a88144302a808f05059804414164057050588424141704130142a0424050a20510142)]),(89311094524054,[(4,0x94054501a280d0a018824c2806280d0124)]),(98969689395607,[(1,0x22805014c)]),(82706812764569,[(2,0xa0104302a21070a0c)]),(90042953554204,[(1,0x288051105)]),(44805267991715,[(1,0x218170245)]),(74237789648296,[(1,0x2880d0a05)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])]]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 584, 2576] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 584, 2576] tree2576 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroupe29c9db6e9c7N0.H3 := by
  intro m hm
  change m ∈ ([2576] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2576

end E19InsideTwelveTwoGroupe29c9db6e9c7N11

private theorem E19InsideTwelveTwoGroupe29c9db6e9c7N0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := E19InsideTwelveTwoGroupe29c9db6e9c7N0.main E19InsideTwelveTwoGroupe29c9db6e9c7N1.checked E19InsideTwelveTwoGroupe29c9db6e9c7N6.checked E19InsideTwelveTwoGroupe29c9db6e9c7N11.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := E19InsideTwelveTwoGroupe29c9db6e9c7N0.checked
