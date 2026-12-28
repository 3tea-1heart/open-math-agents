import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup4de9902cc63cN0

private def H1 : Prop := ∀ m ∈ [656, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H2 : Prop := ∀ m ∈ [776, 770, 642, 2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H3 : Prop := ∀ m ∈ [832, 1296, 2336, 1284, 2208, 2688, 2816, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H4 : Prop := ∀ m ∈ [784, 1288, 2240], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([642, 656, 770, 776, 784, 832, 1282, 1284, 1288, 1296, 2208, 2240, 2336, 2368, 2688, 2816, 3328] : List Nat).all (fun m => (([656, 1282] : List Nat).contains m || (([776, 770, 642, 2368] : List Nat).contains m || (([832, 1296, 2336, 1284, 2208, 2688, 2816, 3328] : List Nat).contains m || ([784, 1288, 2240] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([548] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 140, 548] [642, 656, 770, 776, 784, 832, 1282, 1284, 1288, 1296, 2208, 2240, 2336, 2368, 2688, 2816, 3328] [112, 112, 112, 0, 0, 112, 0, 0, 0, 0, 8, 8, 112, 112, 112, 112, 112, 112, 112, 112, 112, 0, 0, 0, 0, 112, 112, 384, 112, 384, 1568, 0, 0, 1568, 1568, 0, 0, 112, 112, 112, 0, 0, 112, 112, 112, 112, 112, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup4de9902cc63cN0

namespace E19InsideTwelveTwoGroup4de9902cc63cN1

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup79805a9c7b0eN0

private def H1 : Prop := ∀ m ∈ [656], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H2 : Prop := ∀ m ∈ [1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([656, 1282] : List Nat).all (fun m => (([656] : List Nat).contains m || ([1282] : List Nat).contains m)) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → E19InsideTwelveTwoGroup4de9902cc63cN0.H1 := by
  intro h1 h2
  intro m hm
  change m ∈ ([656, 1282] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr
  · exact h1 m hr
  · exact h2 m hr

end E19StarGroup79805a9c7b0eN0

/- Split the inside-star certificates by the next low mask. -/

namespace E19StarGroup79805a9c7b0eN1

private def H1 : Prop := ∀ m ∈ [1344, 1216, 1284, 2336], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 656] ++ [m])

private def H2 : Prop := ∀ m ∈ [2368, 3088, 2240, 2816], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 656] ++ [m])

private def H3 : Prop := ∀ m ∈ [3328, 832, 1288, 770, 2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 656] ++ [m])

private def H4 : Prop := ∀ m ∈ [1296, 1282, 1312, 776, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 656] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([770, 776, 832, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2208, 2240, 2336, 2368, 2816, 3088, 3328] : List Nat).all (fun m => (([1344, 1216, 1284, 2336] : List Nat).contains m || (([2368, 3088, 2240, 2816] : List Nat).contains m || (([3328, 832, 1288, 770, 2208] : List Nat).contains m || ([1296, 1282, 1312, 776, 1184] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19StarGroup79805a9c7b0eN0.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([656] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 548, 656] [770, 776, 832, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2208, 2240, 2336, 2368, 2816, 3088, 3328] [0, 0, 0, 8, 8, 112, 112, 112, 112, 112, 264, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 0, 0, 1568, 1568, 0, 0, 1600, 1744, 0, 1608, 0, 1744, 1744, 1704, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19StarGroup79805a9c7b0eN1

namespace E19StarGroup79805a9c7b0eN2

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(19977509327361,[(20,0xd003e4033100f840ac101e041e90194206a085d009a4815208189024420220530c0a8412c112a0855014b)]),(35533894570499,[(16,0xe0006200f0815820bc0405202a808b40259804c821a4051104188154302a06170141)]),(100336268936456,[(19,0x7001b20058808c103e0422810d4046a013490064115120788854408a18030a008282c120e08430307)]),(73341298861201,[(21,0x1a00ac8066402f0205808aa103d040a810f404398064822e40570c068505c20920a05044b821240c0a02850122)]),(65756807136147,[(20,0xe0026801310158405c102508328409410ca0444c02e4047120b8845c411a1415082382444121202890122)]),(61935616037269,[(8,0xc0424900a405312068825c111a08450125)]),(31680353083545,[(8,0xc8016041e900b108a88224141e060d0120)]),(18886477752604,[(8,0xd0006102f010142069044480862215044b)]),(53059124449950,[(6,0x28085110488424282a1055044b)]),(1822462466337,[(5,0x1c005a40544412090f0448)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72746819183105,[(23,0x6801f20198807c2056080f020f5004a1065010a8059240a9040c5012240910808814c2832104b050a82454112a0855014b)]),(88310452853251,[(19,0x700031007820bc0856020284174104a022d0096601320869014450322083102a8501c20a206170141)]),(81029258974212,[(16,0xc803e100f02135003a104502328059300789044411e1405082182454110208430308)]),(21666261411333,[(17,0x1a002c800d082a82114048a0144c006410b110b85064209a0a17048a822040c2e0257012a)]),(57029550484234,[(13,0x1c005d001e101f010540888a024441a2109104288124111e060d0122)]),(103511275680781,[(11,0x620070807820ba084502124811202289044140e0911014a)]),(23131276478990,[(7,0x620170407240b88824411e08570307)]),(27022504011280,[(7,0x6201b040d808aa085490120a0f0127)]),(82137391883409,[(8,0xe00564033011541029204480ae0a050424)]),(23205800974866,[(8,0xa080480a2240b10858820c14020897012c)]),(74003128091539,[(3,0x7001624090484)]),(54304249760276,[(5,0x1808ca800c80ae22110125)]),(26751243948437,[(2,0x301091206)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(81550158385665,[(21,0x1a007c8066102b04078107a4065101a840d410ba0134902a4103140a89024442e21010c0a8412c112a0855014b)]),(46732123458946,[(22,0x38013a00cd0046080f01194808a205508268111402898024808628110c0a8505c20a20a15048a8223c0c0e028f0120)]),(61922173637123,[(14,0x380018803c105e020288154104a012cc026410d20288a06440aa06170141)]),(28252700840964,[(13,0x19007c201e04268119300790454482222130a028410c122a08430308)]),(48054540477957,[(16,0xd0016400710054806a10550422410b120c8885c4086180d0a0c8285c122a0889012a)]),(29725487794950,[(8,0xc044d0232480b140a88464142e0845030b)]),(100101520195848,[(12,0xe003620230211808aa205480aa240f110588414409214010421)]),(27187500038281,[(8,0xe003e4003100f8407a044490164049012a)]),(21845060955018,[(4,0xa0444421220490122)]),(1809675036171,[(3,0x6101e48011026)]),(76534174584975,[(2,0x248030a0a)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(6235002085760,[(16,0xe004e201b01155007a404d0126805730089044480822207108b86034121606070120)]),(14299576238595,[(16,0xe000620030805808aa20550412808b40259804c821a405114028826440aa06170141)]),(89825351996420,[(18,0x340178403c084d401ea0074208a046501328059300790454411e1405082182454110208430308)]),(47951482758661,[(20,0xd0016200b0809420aa0845020e809140289800c82162217104a8810c301a140d08268285c122a0257012a)]),(3578574767368,[(15,0x7001b10118105a8015102a808d24019015c442a20450c0185054141608430305)]),(30640990460682,[(13,0x1c005c203e020a900b41058883442122085102485014111e084f0122)]),(10585235367179,[(9,0x18804c081520128215408392004423220850440)]),(88278997118988,[(11,0x6801a900b408a92044808e280110828502c209a088d0123)]),(23757615927951,[(13,0x1808cc040d402e8811420ba015c9006404511018500c122208450144)]),(38567376298128,[(7,0x6022a841940818a02c42061047014a)]),(99729577927825,[(5,0x1a008c0454301a0a0d0142)]),(39368509719443,[(2,0x380190823)]),(105920374444437,[(2,0x2900f014c)]),(84182031900825,[(2,0x3020f1404)]),(81449017435546,[(3,0x500a2210b0509)]),(17754382409883,[(4,0xd0065100e210f0824)]),(72241799476640,[(2,0x2900d0509)]),(45086998855972,[(2,0x288010125)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup79805a9c7b0eN1.H1 := by
  intro m hm
  change m ∈ ([1344, 1216, 1284, 2336] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1344
  · exact verified1216
  · exact verified1284
  · exact verified2336

end E19StarGroup79805a9c7b0eN2

namespace E19StarGroup79805a9c7b0eN3

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(59002969963008,[(19,0x700271015820ac0455401e90134049a015cc022411120208903c440e211710418242c112e06090120)]),(21592416494209,[(20,0xc101e043290194406a1035010a804d240a9040c44322101104c881243016140b050a82454112a0855014b)]),(40767327404675,[(15,0x7000340018800c04554016900b44029804c80a22083102a824140c2e02830124)]),(37048659657092,[(18,0x304118109c0455400e8411408ca0264c01e4115120888454411e141108218241c110208430309)]),(56850633500165,[(19,0x6800b10055008a2045082a82114048a0144c006410b110b8810c2832104d050b8245410a60257012a)]),(56355132900616,[(13,0x1c008c40060422a005440a9200c80ae240f0c0185004141608430307)]),(13048837905290,[(12,0xd001e041b01054802a082d0222220d1084882144092028d0122)]),(97075091189772,[(12,0xd003620170419410aa045490224047120286034209a088d0123)]),(38567376396432,[(8,0xe005e022a841940819011c208e0a0f014a)]),(110027681043229,[(4,0x9801c480e18050145)]),(88219874695838,[(3,0x68026180b044b)]),(92472962417827,[(3,0x6021e48010c0b)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(76603704844544,[(17,0x1880ac1056022aa00f4806a024d00ae6011208890104481e220f108286034121602830120)]),(47831584755074,[(20,0xd0026080f01195006a404d102a84134048a014cc0122811104686054282e1051050a82454111e06070120)]),(23201685085188,[(21,0x1a006c803e100f040d5007a801d082281194045a0164c01e411712088823c28221043048a82204108606110145)]),(30462329267717,[(16,0xd0016400710054806a105501224107110b8810c301a141908268285c122a06170129)]),(65151175590280,[(13,0x19002c4046022a8815208b9015c80aa240f110a8811428020a030421)]),(105957700479882,[(19,0x6800f01054802a102d0222804b24079041c5012220d1084882144092180f082b8283c0c2a028d0122)]),(98566748610827,[(12,0xc8066101e9009404392004480a2219108c8813411020841012a)]),(18150772159628,[(10,0x3100b820ca8035022a4811202388414410a140b0446)]),(4454318715917,[(6,0x308074408a1034808a22151089)]),(102296113777166,[(4,0xc101d100620590142)]),(55749112814737,[(2,0x240570302)]),(53139523080597,[(3,0x6201240531402)]),(91586624886167,[(2,0x2808f1402)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(6226412157440,[(17,0x1c009c1056022aa00f4809a024d00ae6011208890104481e2207108b8823c121606090120)]),(30388509516417,[(18,0x320098207c04052032880d4206a0215009a48152081884044092140b050a82454112a0855014b)]),(44329989689859,[(17,0x1c000c105e0202a00b440aa08250116804b20869014450322083102a8414410a206170141)]),(45844752843140,[(20,0xc803e082302135003a406510328411408ca026500b2600f208a89044411e141108218241c110208430309)]),(12870168651269,[(19,0x6800b02174806a10550422809140289800c48062217102185064209a0a17048a822040c2e0257012a)]),(100335597782280,[(13,0x1c006c80160422a00524019015c481e22150a0084124141608430307)]),(57029433043850,[(13,0x1a003a40150816811130048a024441a210910428812420ae028d0122)]),(14335183456782,[(8,0xd001e040e4817140c89054411e08570142)]),(35818597033488,[(11,0x6801b200b440ba1065042e810320238a02c28320a0f0127)]),(2003642454421,[(7,0x50402810724029014c420e088d0125)]),(40201566789785,[(4,0xe002e041e2115044a)]),(63852533278106,[(2,0x340015005)]),(45274412198172,[(2,0x28805110a)]),(82275602276767,[(2,0x2208b050b)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(20,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(83194325034241,[(17,0x18203a4065101a8085240a9040c502a2409110488404413220490c0a8412c142a0915014b)]),(97106545725955,[(15,0x7000310078402c0405102a82094045a012c821a405114028820c40aa06170141)]),(89825351996420,[(18,0x308078109a803d400e8411408ca026500b24117202189044411e1405082182454110208430308)]),(92144526729989,[(17,0x18802c1065201a84154108a024500a2410b110b8810c301a140d050b824540c2e0257012a)]),(3578573718792,[(17,0x1c006c4046081f02115002a20549006405712078882c408a18030a008282c120e08430307)]),(48233209994122,[(16,0xc1056041b01054805a40150416811114048883442122085102481834051a024d0122)]),(9019668541452,[(18,0x3100b8406c0425401a900b410aa045490224047140089014442e21050c068502c209a084d0123)]),(107254365139213,[(9,0x1c00ba1034900a280710898503c10a20295012c)]),(49519555643918,[(4,0xc101c441220590442)]),(111718546150031,[(8,0xc40060206a017420ba015c900608910144)]),(3376561674384,[(3,0x6022a81030507)]),(82137396594961,[(5,0x1c00788464209208970124)]),(58390083410450,[(2,0x29013044b)]),(23928740024854,[(2,0x2804d1080)]),(90426555520410,[(2,0x28211044a)]),(45464989532452,[(2,0x288010125)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 2816] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 2816]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 2816]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 2816] tree2816 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup79805a9c7b0eN1.H2 := by
  intro m hm
  change m ∈ ([2368, 3088, 2240, 2816] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified2368
  · exact verified3088
  · exact verified2240
  · exact verified2816

end E19StarGroup79805a9c7b0eN3

namespace E19StarGroup79805a9c7b0eN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90712588569986,[(23,0x6803340118203c0806023290134209a08050122805330049010c5022208d0c0a8505c20a20a15048a8223c0c0e028f0120)]),(23175176487427,[(18,0x340018800c105e082a88154104a022d0096601320869014c50322083102a86014120a06170141)]),(48054515312133,[(20,0xd0016200a900d420aa0845020e809140289800c820e2419110b8810c301a141908268285c122a0617012a)]),(38762946856200,[(15,0x62003040f8108a2055011a601724019045480ae240f110a88114280208430307)]),(9114160967692,[(25,0x1a008d0036201704194805a2035081a8215408aa0235009a481120889011c50022405110b88414410a180d0a0584134111a084d0123)]),(75907826321934,[(19,0x6102f080f8103a200d082a810f40429205c821e2415110488434411e205908278221410ae060f0142)]),(32553708950159,[(7,0x60233010344089200c481a22030422)]),(12138294958992,[(6,0x30805480aa083cc01240470a0c)]),(10323793037972,[(6,0x3080180848842440a20a0b0121)]),(26515020813461,[(2,0x308054025)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree832 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(9145615503875,[(17,0x1c000c401e082f0101440aa08250116804b208690144482e2209104c88154141206170141)]),(37048793863172,[(18,0x3200f8403c084d401ea0074208a046501328059208a89044411e1405082182454110208430308)]),(74531402720773,[(19,0x6800b20038202a4035082a82114048a014482162217104a8810c301a1419050b824540c2e0257012a)]),(29967482815752,[(16,0xe0036400b10118207c0845401a88154207a0434481e221510228600c28020a0b0421)]),(89666469868557,[(15,0x7002f40058801c201d201a840d41089011448222109102986044281e0909012c)]),(40723462326798,[(11,0x6800f20078805c203d100620590c0b8413c110a08570142)]),(14409668532754,[(13,0x18206c082d402690134100901444402140f04848225c10960281012c)]),(66100387447699,[(8,0xc1025081e8219108884124108e060f0144)]),(45439512758804,[(16,0xc200608330203808ca800d10028109202388844421218150a018410c1102028b0121)]),(59113112584726,[(7,0x6802b20174087a023d009a404b1080)]),(22884258652313,[(4,0xe002e020a900b082c)]),(10296139897116,[(3,0x60202840d042b)]),(97015964586654,[(2,0x340075002)]),(90938551312799,[(2,0x221010509)]),(72241800000928,[(2,0x380150443)]),(4995418359211,[(2,0x210430505)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified832 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 832] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 832]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 832]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 832] tree832 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(64324279096706,[(23,0x700274019a008c101e023288154209a084d0122805330049010c50222407110088234302a140708288223c0c0e028f0120)]),(67140542106115,[(17,0x18803c1056040301154402a08250106804b30099043480a22819104188144300a0905030b)]),(54640977286148,[(19,0x6401f100d8403c084d082280994043a0164c01e411512088823c410e1405082282454110208430308)]),(48039357425157,[(15,0x6800b20038202a403504224107140189064442e180d0826824540c320257012a)]),(31035723769223,[(16,0xe0026403310058208a204d082282034049a014c90164117120888154121602810124)]),(73968793780488,[(18,0x3800da00ac4046081f0211808aa0234c02e4803208a90154481e2215102485004141608430307)]),(65825526066058,[(8,0xc0836020a900b480298024410a20490146)]),(5610759821966,[(10,0x3080f41019205c4412208f102c8413c110a02850124)]),(11768649795857,[(8,0xc8066402e840f410b9015c20920a0d0424)]),(30572417221523,[(2,0x3080b2023)]),(44343427961237,[(7,0x6100a900f24029014c111a0845014c)]),(101774217851033,[(3,0x5201620890507)]),(65491030795674,[(2,0x280510509)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(32615261480064,[(15,0x6202b0817820ba803d201a8057208889024441e210f104784134121608970120)]),(55160399942145,[(19,0x6801f20198807c2056080f020f480ca021490062815120488404302a104b044a821540c320297012b)]),(81916520709506,[(24,0xe004e802320198203c0465401a90134209a084d0226809120828a044420a208d0c0a8505c20a20a15048a8223c10aa06070120)]),(102500756193795,[(15,0x700034001900ac4006082e88154104a012c821a2819120c88464410606170141)]),(19456607818756,[(12,0xc201e0426a0074208a046500b2411512088822c280a09150440)]),(4162658543109,[(12,0xd0015082a82114048a014490122217104a8603428320a170424)]),(82502045928838,[(8,0xc044d0812811940249202c442e09150145)]),(47559038829832,[(11,0x7001b20058808c0845400a881524018903c442a14010505)]),(80974646714763,[(6,0x3080f4403a08544432104d012a)]),(3350918961421,[(2,0x2140f014a)]),(14406008216974,[(2,0x310074081)]),(100133551365648,[(6,0x31013808aa802d083224190147)]),(97982248835356,[(2,0x301014402)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111788118352256,[(17,0x1c009c202e022aa00f4809a024d00ae6011208890104481e2207108b8602c121606070120)]),(2385322234369,[(20,0xd003e403308158107a4065101a840d4042a0134902a4103140a890244202181508258225410aa0617014b)]),(40767328978307,[(17,0x1c000d0006021a88054045a012cc026410d20288a064410620550c02824140c2e02830124)]),(63437072929796,[(14,0x340178403c084d400e8411408c9803c4822208f082182454110208430308)]),(100831098611205,[(17,0x1a002c800e1012900d4208a08450122805130019042c442e20430c0684134142e0915012a)]),(91558832341256,[(11,0x7001b020b50029200c80aa240f110a8841440920a0b0421)]),(48233071586186,[(8,0xc8026020a811114048883420ae028d0122)]),(110646293800203,[(10,0x38007410392004480a2219108c88134209a08810420)]),(58380072819214,[(4,0xa080c902e28191047)]),(108525670950033,[(11,0x6022a840f410ba043c902240570c0682834112e08490122)]),(23205811853842,[(5,0x14809a080480a22083044b)]),(103679229264915,[(4,0xc802d023240471023)]),(44343424821653,[(2,0x220970502)]),(40201566789785,[(2,0x2a0090147)]),(45136914655516,[(2,0x28805110a)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 2208] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 2208]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 2208]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 2208] tree2208 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup79805a9c7b0eN1.H3 := by
  intro m hm
  change m ∈ ([3328, 832, 1288, 770, 2208] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified3328
  · exact verified832
  · exact verified1288
  · exact verified770
  · exact verified2208

end E19StarGroup79805a9c7b0eN4

namespace E19StarGroup79805a9c7b0eN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4000272915713,[(19,0x640130407480ca2035081a808540269205482022815120388424409218150a058412c142a0915014b)]),(64324259171714,[(21,0x1c009d006680230407808ca404d102a84134048a014cc0122811104686054282e1051050a82454111e06070120)]),(76081455076356,[(21,0x19006c4036100f0213408ca022d010e805930079045c5002208f0a028410c1402091504408210c0c26028b0143)]),(109627187439109,[(10,0x340059001c0815201a841520858810c301a06170129)]),(65151175591176,[(16,0xe0036400b10118207c0845102a808d208a9015c422a20450c0185004140609070421)]),(74621619088266,[(8,0xe002e800f01051084881240c2a028d0122)]),(101211344580877,[(17,0x1c008c400e100f01114806a103502224805202c890444226209310298601c11220851012c)]),(29360833748113,[(9,0x1a00ac0816022a810f24089015c109206050142)]),(83348993180563,[(3,0x700134009120b)]),(26751244013973,[(6,0x3020980849014c500a240d0422)]),(94297526385174,[(3,0x6081a81011209)]),(63395114146081,[(2,0x224010448)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2385348448769,[(23,0x6801f20198807c2056080f020f480ca2035081a821740429800c902a410120218a054481221090c0a8412c112a0855014b)]),(31997778107396,[(18,0x3400d9007c201e081b02134208a04550132600f208b8904441161411082182454110208430308)]),(108890324995462,[(20,0xd00064017040d8089a10250412808930009202c82322815110b8605420960a17048a82254108a06170145)]),(100335598011656,[(17,0x1c006c801620229001440a9200c822a240f110a8824c3006140108208282c120e08430307)]),(65825348328202,[(16,0xe002e800f080f8082a402d0416811130038a024441a210910428243c111e060d0122)]),(1809809514891,[(10,0x320194403a101d020e480120818901444321801012a)]),(38560900210192,[(12,0xe00362027040d808aa025c808e280b0a0c8283c0c2a028f0127)]),(2972554683537,[(6,0x2810f202b8842c282e0a0d0142)]),(56961292927891,[(4,0x9011c412e09090122)]),(10323793038612,[(5,0x18084a2004808e22111042)]),(83335267436696,[(4,0xc4046022e81091203)]),(37468012828058,[(2,0x282110a0c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72754067460609,[(21,0x1a007c8066201f08158203c083d2032880d410ba0215009a481520818a054420220530c0a8412c112a0855014b)]),(36855845113218,[(19,0x700274019a008c101e02329013440aa024500a64043140888234282e1051050a8223c0c22028f0120)]),(67076134371843,[(18,0x380019000c4006082b0115440aa0825021a808b40259804c821a4051140c8820c40aa06170141)]),(28800443388932,[(17,0x19007c201e04268119404ca0164c01e411520238823c280a1043048a82204108606110123)]),(47951482758661,[(20,0xd001640071005480aa0845020e809140289800c82162217104a8810c301a140d08268285c122a0617012a)]),(100335597749512,[(10,0x3800d8207a041c90064057110a8600c280208430307)]),(57029516929802,[(7,0x70017080f808288424409206150122)]),(23131133971086,[(8,0xc203d10064817110488434411e140b0442)]),(3382970656272,[(6,0x30805808a92024808e220f0127)]),(39368526496659,[(4,0x9011c422e09090146)]),(10014622501396,[(4,0xc106442120a0b0480)]),(26751243850133,[(2,0x301090422)]),(110570310967449,[(2,0x301050c0a)]),(70626880213662,[(2,0x380070487)]),(28210741532961,[(2,0x290150487)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree776 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(92024643577089,[(14,0x320098203a4065101a810d4042a013490322409110488124302a0a15014b)]),(70718266659331,[(16,0xe0006200f04178080a20550412810b4045a012c80a62819120b8820c40aa06170141)]),(100919681787397,[(17,0x1a002c800e080a900d420aa084501228051104a8810c301a1419050b824540c2e0257012a)]),(26638667112711,[(13,0x1c004d005e403310194409a080c90164057120885014121606110124)]),(38762945807624,[(20,0xe0036400b10118207c08460222a005440aa02349006405712078882c408a18030a008282c120e08430307)]),(13048967932810,[(19,0x7001740078106c044e020aa00b4802a102d0222804b140489054441a2085082b8243c0c2a028d0122)]),(10875299016973,[(16,0xd005e200708074806a10350422480520288a01c4822208b10298500c10a20295012c)]),(49591227554446,[(17,0x1900cc401e102f080f8104a080d02068083240b89054441220590a058413c110a060f0124)]),(108929644387856,[(5,0x18402c1035401610470507)]),(20564742818065,[(8,0xd0056082701154207a085d021e08970424)]),(17955148900757,[(3,0x5201e40530446)]),(32724833583638,[(2,0x308074026)]),(64756430676383,[(3,0x540168055044b)]),(89825126495648,[(2,0x380150449)]),(98035389235492,[(2,0x288010825)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified776 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 776] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 776]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 776]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 776] tree776 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(90358332051969,[(21,0x1a007c8066201f08158203c083d101a82194042a0164902a4103140a890244202104b044a821540c320297012c)]),(40767345754627,[(18,0x38001a000c4006082f0415808aa20150116804b30099014450322083102a86014120a06170141)]),(63437072929796,[(15,0x6401f08078109a801d023280593007904544822208f082182454110208430308)]),(82743948575496,[(17,0x1c008d0056400b10118207c0845400a810724019045c80ae240f110a8811430060a0b0421)]),(4252992350986,[(15,0x7001740078407c0415041a811140258a024441a210910428812420ae088f0122)]),(6649051197709,[(11,0x6100e82114045a0164c00a480520288844c412618070503)]),(111163476056718,[(9,0x1900ca080d0206808311048823c302e02850124)]),(3376528121360,[(10,0x30805808aa802d042a600920238411c141e028f0127)]),(38672373179537,[(6,0x301152408901244832088d0424)]),(21776325772179,[(3,0x5043209090122)]),(70731703888277,[(2,0x222190482)]),(97912373827868,[(2,0x288051105)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 656, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 656, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 656, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup79805a9c7b0eN1.H4 := by
  intro m hm
  change m ∈ ([1296, 1282, 1312, 776, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified1296
  · exact verified1282
  · exact verified1312
  · exact verified776
  · exact verified1184

end E19StarGroup79805a9c7b0eN5

private theorem E19StarGroup79805a9c7b0eN1.checked : E19StarGroup79805a9c7b0eN0.H1 := E19StarGroup79805a9c7b0eN1.main E19StarGroup79805a9c7b0eN2.checked E19StarGroup79805a9c7b0eN3.checked E19StarGroup79805a9c7b0eN4.checked E19StarGroup79805a9c7b0eN5.checked

namespace E19StarGroup79805a9c7b0eN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 111,
skip 383,
skip 1567,
finish [(186324144641,[(24,0xc8066102b020f480ca2035081a821740429800ca006481520819010c502a2409110b88424302a121708258225410aa0617014b)]),(63333859499012,[(16,0xd0036100f02134208a04550132600f208b8904441161205082182454110208430309)]),(94596673842566,[(21,0x1a000c802e022684094104a0224c002501124059085c82322815110b8840c242e104b050b82454112a0845030b)]),(59121494491400,[(19,0x700234017a00aa4005102a810d28009085c822e4055120788854420a209308208282c120e08430305)]),(30630104603402,[(12,0xe002e4013080f8088a102d041a810b300390834501220850122)]),(79325244924299,[(14,0x3800fa001c806520128807408392004842a410312028846430020881012a)]),(40737824945165,[(5,0x128089201441260907012c)]),(37468678301200,[(6,0x30115480ba040d012e02950127)]),(100392002225043,[(10,0x38009a004c0444808e20970c00848141212028d0144)]),(36158021223700,[(3,0x6023288011208)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(26574604259841,[(21,0x1900cc103e041f0101480ca2035081a821740429800ca006481520819010c502a240910848412c112a0855014b)]),(28149487410180,[(19,0x6801b200f8206c084d203288194208a04550132600f208b8904441161205082182454110208430309)]),(6979341002886,[(23,0x64017040d8109c044d08128209404498004a022480b208c8a00c48062217108185034242e104b050b82454112a0845012b)]),(111899797225736,[(23,0x7001b4017a00ac103e022a9001440aa0234a0024817210b9045480aa240f110a884144126140108208282c120e08430307)]),(56307700800394,[(10,0x3800ba003a203d0222600728029015c501206150122)]),(52830711919117,[(11,0x7002f40054206a08450212420514098503c12220891014a)]),(37467864475024,[(6,0x3200b480aa040c841e0a0f0127)]),(79388612807313,[(2,0x2810f2408)]),(12428924519315,[(3,0x7001240470902)]),(41850835804313,[(4,0xa2044441e20890120)]),(28433531845152,[(3,0x5020a40431104)]),(64156922028324,[(2,0x282051048)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1567,
skip 1567,
finish [(3691970241664,[(19,0x7002b100d840bc081e022a9013440b98044a01a421120888a02c440e2117090b8242c111608570143)]),(96941866963457,[(20,0xc2056041f0119480ca085d010a600924018a05444322109104c86054242e104b044a821540c320297012c)]),(102469734142980,[(21,0x18806c201e042701154208a081d0232809940439803c840e411710458501424261043048a82204108606130143)]),(94837183425926,[(22,0x340018109c044d0812820940449800490164217208c90114442e2103104186044281a121708258285c122a0895030b)]),(6327353836808,[(10,0x3800d4800a2055011a500110498505420820a0b0305)]),(30630104603402,[(9,0x1c005a102d041a810b2803940145012220d0122)]),(9967898042763,[(9,0x1c007c402510028107240088464300a1409090a)]),(91577532002316,[(10,0x3400d8805a402d022a411120238a004410a140b0123)]),(88017227592717,[(5,0x1c00bc201c808a0911012a)]),(19366011878031,[(3,0x51022404f0144)]),(72663250411664,[(5,0x1a004c404d02060a0f0147)]),(90495817188243,[(2,0x301110122)]),(88614672550420,[(2,0x288010125)]),(59809605724565,[(2,0x340130422)]),(18186026618011,[(2,0x340194403)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(17742669993473,[(20,0xc402e080f020f480ca2035081a821740429402c90062419110b88424302a121708258225410aa0619014b)]),(40897082987524,[(26,0x38007a003c4036040f01154403a1045040e8119404ca021cc01e480721039045c4822208b0a028484c20860a07048a82204108606130143)]),(59755899136134,[(19,0x6800301134204a08250112600128089202c82322403110b8840c411618150a068285c122a0895012b)]),(53065590604040,[(20,0xe00462003040f808aa2055081a601728009085c822a4057202a8903c442a2105104985004141609070307)]),(13038052776714,[(5,0x1c005a0444a00a220d0122)]),(63346476989071,[(7,0x5042e811940419013c242608910144)]),(35818597328272,[(13,0x1c006d00362027040d8081a4055102e8117210790124141e02950127)]),(65207764354323,[(2,0x380092401)]),(21213517422999,[(3,0x5201e41170303)]),(66864725172377,[(5,0x1c005a402c481220890c0a)]),(62284602805403,[(2,0x240470c01)]),(81008940820764,[(2,0x302152021)]),(110027681043101,[(5,0x14807a0464c00e1805048b)]),(20176456979364,[(2,0x242090c0c)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 111,
skip 111,
skip 111,
skip 651,
skip 651,
skip 111,
skip 111,
skip 111,
skip 111,
skip 111]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 548, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 548, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19StarGroup79805a9c7b0eN0.H2 := by
  intro m hm
  change m ∈ ([1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1282

end E19StarGroup79805a9c7b0eN6

private theorem E19StarGroup79805a9c7b0eN0.checked : E19InsideTwelveTwoGroup4de9902cc63cN0.H1 := E19StarGroup79805a9c7b0eN0.main E19StarGroup79805a9c7b0eN1.checked E19StarGroup79805a9c7b0eN6.checked

private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN0.H1 := E19StarGroup79805a9c7b0eN0.checked

end E19InsideTwelveTwoGroup4de9902cc63cN1

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup4de9902cc63cN2

private def H1 : Prop := ∀ m ∈ [776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H2 : Prop := ∀ m ∈ [770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H3 : Prop := ∀ m ∈ [642], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H4 : Prop := ∀ m ∈ [2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([776, 770, 642, 2368] : List Nat).all (fun m => (([776] : List Nat).contains m || (([770] : List Nat).contains m || (([642] : List Nat).contains m || ([2368] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup4de9902cc63cN0.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([776, 770, 642, 2368] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup4de9902cc63cN2

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup4de9902cc63cN3

private def H1 : Prop := ∀ m ∈ [3088, 3328, 1312, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 776] ++ [m])

private def H2 : Prop := ∀ m ∈ [1168, 1344, 1284, 2336], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 776] ++ [m])

private def H3 : Prop := ∀ m ∈ [1216, 2240, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 776] ++ [m])

private def H4 : Prop := ∀ m ∈ [1296, 2368, 2576], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 776] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1168, 1184, 1216, 1282, 1284, 1296, 1312, 1344, 2240, 2336, 2368, 2576, 3088, 3328] : List Nat).all (fun m => (([3088, 3328, 1312, 1184] : List Nat).contains m || (([1168, 1344, 1284, 2336] : List Nat).contains m || (([1216, 2240, 1282] : List Nat).contains m || ([1296, 2368, 2576] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup4de9902cc63cN2.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([776] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 548, 776] [1168, 1184, 1216, 1282, 1284, 1296, 1312, 1344, 2240, 2336, 2368, 2576, 3088, 3328] [8, 8, 112, 112, 112, 112, 112, 112, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 1568, 2144, 0, 1568, 0, 0, 0, 1744, 1696, 1608, 0, 1744, 1744, 1704, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup4de9902cc63cN3

namespace E19InsideTwelveTwoGroup4de9902cc63cN4

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(44052016674818,[(24,0xd0026202f0407808ca8035102a84134089a024500a6501721048a044480e208d0c0a8505c20ae1051050a82454111e06010121)]),(18906849553412,[(21,0x19006c4036100ea00f5003a10450232808b402c9401c840e241110478501424261207082282204108606130143)]),(30550912443909,[(17,0x1a002c800e080a900d420aa024500a24217110b882544086180d0a0c8285c122a06170129)]),(106496609833738,[(13,0x1a003c203e020a811128029081c5012220d10248415c109e02810122)]),(102964929339659,[(14,0x320198407c043d20128105404392004480a204d0826822041082060b012a)]),(986178466829,[(18,0x320138801c201e082e900d4408a10350212480720228a01c4822208b10298500c14220911014a)]),(99548140014094,[(10,0x340018805c101d10068085140b8882440b212090442)]),(82549708741393,[(4,0xc045500ae48110901)]),(91045556749203,[(2,0x240470307)]),(59696509494679,[(6,0x304158082a023c808612070424)]),(100905157173663,[(6,0x2a00b24039010c300e120f0483)]),(97499332588072,[(2,0x2180d0141)]),(28051010961705,[(4,0x9203c80862209044c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(20701277422083,[(20,0xd000620030417808aa402d102a82094045a012c84124053140c8905c41062051090a82414110a06170141)]),(48164036453125,[(22,0x340058802c1065201a8419420aa0845020e809140289085c48322217104a8810c301a140d050b824540c2e0257012a)]),(37083037173127,[(19,0x6200b080b8208c0465102684114101a044d01268053280b9202c842e280b120a881542406090b0124)]),(14620305895436,[(21,0x1a004c402e083301094805a2035081a809524089085c808e280112028885c410a18010a0584134111a084d0123)]),(73230719163022,[(16,0xc205e101f0209420aa080d02068083140b890544412208f102c8502c209e08850307)]),(28711860714127,[(11,0x5082a821728059200c4406208d0a018484c112208450144)]),(15471189580688,[(8,0xc2016022a9015202a8414c141e0615014a)]),(57810697106577,[(7,0x6040a810f280b92034301a08490309)]),(55861184660371,[(3,0x5100210470484)]),(3161239865876,[(6,0x3020b40849405c808e0a0b0145)]),(92978126495897,[(4,0xc083d201618150147)]),(27682629495068,[(2,0x302154402)]),(1346510738078,[(3,0x6040e80510485)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3038175089153,[(18,0x32019840ac101e041e90194406a085d009a5003240a8a05440a618150a058412c112a0855014b)]),(65987393716739,[(23,0x7000340159000c4006082f0415808aa20150412810b4045a012ca026420920298a06441062055090a82414110a06170141)]),(33198487278596,[(17,0x19006c4036100f0213404c94014840e404710478501424261045048a82204108606130123)]),(48143123654149,[(16,0xd0016400704054806a024500a24217110b882544086180d0a0a8285c122a0617012a)]),(10694758106503,[(10,0x380098802c04651026811340409202c40aa12030124)]),(99236086121736,[(12,0xe00360222900d408394004902e4057110a85004141608430307)]),(53730715704074,[(10,0x3800ba003c203e020a811121068a02420ae084f0122)]),(44964511494413,[(5,0x18801c201c900a22151048)]),(37975480142350,[(4,0xd001e040e810f0904)]),(6681539094032,[(4,0xc201480aa220f0829)]),(38036374438420,[(2,0x310150505)]),(5188928365720,[(3,0x6022e40410c09)]),(111120068354201,[(2,0x3800b0c0a)]),(61657782969754,[(2,0x22205044a)]),(106845990299932,[(4,0xa2015020e22150c07)]),(99566504084514,[(2,0x2104f0504)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1184 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(93643730380033,[(15,0x6401304078107a8035101a8101404ca0134a006481910448485c20960a15014b)]),(39938419163651,[(17,0x1c000d000620030417808aa802d100a804b20298a064482e2083102a84854120a06170141)]),(92089229026821,[(16,0xd0016400704054404a084500a24217110b8825440861809050b824540c2e0257012a)]),(1805155238151,[(14,0x38009a00bc046540268203404994014901642171208881542406104f0124)]),(81653026881800,[(10,0x3800d880ac0445020e5001240b8903c442a0a0b0307)]),(874732147466,[(14,0x3800b8809c203d041a811128028a024482a220d10428812420ae060d0122)]),(986195244045,[(2,0x30807014a)]),(37975086205454,[(8,0xc203e040e8085140b8905440b2120b0307)]),(27677611313425,[(2,0x2088d0124)]),(14378136109209,[(5,0x1c005c083e020aa0090c08)]),(97910310230300,[(4,0xa041d011a180f014a)]),(93613553552800,[(2,0x224170c07)])] [(0,[(19,0x0)]),(0,[(21,0x70)]),(0,[(22,0x70070)]),(112,[]),(112,[]),(112,[]),(0,[(16,0x70070000000070000000070070070000070000000000000)]),(0,[(18,0x0)]),(0,[(17,0x70000000000000)]),(0,[(17,0x70000000000000)]),(0,[(14,0x70070)]),(0,[(15,0x70000070070070)]),(0,[(13,0x70070000070070)]),(0,[(15,0x70000000070070000070070070)]),(0,[(13,0x70070070000070070)]),(112,[]),(112,[]),(112,[]),(0,[(12,0x70000070070000000000070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(6,0x70000070070000000)]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1184 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1184] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1184]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 1184]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 1184] tree1184 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN3.H1 := by
  intro m hm
  change m ∈ ([3088, 3328, 1312, 1184] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified3328
  · exact verified1312
  · exact verified1184

end E19InsideTwelveTwoGroup4de9902cc63cN4

namespace E19InsideTwelveTwoGroup4de9902cc63cN5

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1168 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111231888305409,[(15,0x6401304078107a20350202808d2801920644812220910248605420960a15014b)]),(44052013530498,[(24,0xe004e80334011880cc101e0232a00d440aa104d0226809140299405c5022208d0c0a8505c20a20a15048a8223c0c0202810120)]),(110311498154499,[(21,0x1c000d000620030417810ac0455100a810b4045a012c84124053140c8905c410620550a0b82414110a06170141)]),(71683407686660,[(20,0xc8036201b08078109a803d400e81194045a0164a02e5007210389044411e1405082282204108606130143)]),(83327496267269,[(11,0x6800b2003420aa0144842e221710218602428320915012a)]),(72847806268680,[(10,0x3800d9002c103e0222a005202b8882c408a0a030421)]),(106537160356877,[(11,0x620070807808ba1034900e4205202288854411620530a01)]),(20454169418382,[(7,0x6101e2817120a88824209e08850124)]),(94636026781200,[(4,0xc2016041a84190147)]),(36507711752465,[(6,0x2840f402b9204410920605012b)]),(84746880286873,[(5,0x1c002a8024902240410c0a)]),(99919516033313,[(2,0x34017042c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1168 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1168] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1168]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 1168]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 1168] tree1168 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23275004028161,[(16,0xc8026080f020f480ca1035042e810140269400c9032208910298605420960a15014b)]),(66330974324099,[(22,0x38001a000c4006102b0209808aa042d0116804b28099014c482e2209104188154242a0a090482822140c2e02830124)]),(99245346193672,[(22,0x3800da00ac8046102b040f8088a0455012a804d280092054842e405512078882c2802120b05058241c112a08430307)]),(88915136041866,[(14,0x3800ba003c804e10270105210388834410a20490c078415c121e060d0122)]),(36168418242829,[(17,0x18801c201e082f01178088a400d081a82112402908144822221510458244411220851012c)]),(45674209053326,[(10,0x30207404289054411e20590a058482c209e08850124)]),(71692033509649,[(8,0xd0055081e8205120984814121a08970424)]),(64657277682579,[(4,0xa1064808e14150144)]),(110719470970263,[(6,0x2901341079010c109206070143)]),(27728983171225,[(2,0x224090c0a)]),(23105078912410,[(4,0xd000d202282110a0c)]),(23488182278428,[(6,0x302154046920448086180f0421)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(84847638406401,[(15,0x6401304078107a4065101a840d410ba0405009a5003240c8605420960a15014b)]),(83923160368515,[(19,0x7000340018800c0826022a88054085a012ca0264053140c8905c40aa12150482822140c2e02830124)]),(48143123654149,[(21,0x1a002c800e080a900d420ca105504228051210b8a0244832221710218603428320a17048a822240c2e0297012a)]),(30824999430918,[(20,0xd0006401702138089a10250412811924059085c502a18150a068485c20960a17048a82254108a0617014b)]),(27738153025799,[(13,0x1c004c8066082301194802a204d08228203210b9015c40aa14050901)]),(99242527785224,[(11,0x7001b040f8088a4035102a5001202a8903c44160a0b0421)]),(47391009427593,[(13,0x1c007c403e101e9005420aa01549016420b20248605424320a03014c)]),(18546391864202,[(5,0x1c005a0444482a220d082b)]),(27374441050381,[(11,0x6200708074108a0424a00a480512078814c28060851012c)]),(64363759536654,[(6,0x3100b840bc203c4412104b0307)]),(44103446669589,[(2,0x2480d110c)])] [(0,[(19,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(6235002085760,[(13,0x1c009c4036022aa00f4809a024d00ae4211110386034242e090b0303)]),(108599073366529,[(17,0x1840ac083d2032880d4080a0234a0064815140a8814c2816121708258285410aa0617014b)]),(13210818807171,[(21,0x1c000d0056200308058104c0455100a810b4045a012ca026405314028826440aa12150482822140c2e02830124)]),(94773151699972,[(18,0x340178806c201e0426a00f5003a104500b2500521038823c280a1207082282454110208430143)]),(48164061618949,[(17,0x1a002c40161012900d420aa084500a24217110b882544086180d0a068285c122a0257012a)]),(2479061894408,[(13,0x1c006c0445400a900d440a94004902e4217202b8882c408a14150421)]),(72233100250377,[(13,0x18806c043d082a8215408a9202c84164049110c8825c302a0843014c)]),(27342354848650,[(7,0x6041aa00b4205a042c5012180f0122)]),(14983281878283,[(3,0x5201282070440)]),(49804677984268,[(9,0x1c00ac04249022421714008885c209a088d0123)]),(108420011205263,[(2,0x280572401)]),(39677951910032,[(8,0xc045540168217280490154502a10530507)]),(55628652628500,[(2,0x3800f0505)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN3.H2 := by
  intro m hm
  change m ∈ ([1168, 1344, 1284, 2336] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified1168
  · exact verified1344
  · exact verified1284
  · exact verified2336

end E19InsideTwelveTwoGroup4de9902cc63cN5

namespace E19InsideTwelveTwoGroup4de9902cc63cN6

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73331754717697,[(20,0xc8066102b04078107a802504328101404ca0134a006481514048902440a6140b090b8412c112a0855014b)]),(44052108557698,[(25,0x1c009d0046203308198203c0465401a84134089a024500a6501720218a044480e208d0a0b8480420a20a15048a8223c0c2202810120)]),(21529359328773,[(17,0x1a005c800e020a84154108a024500a2421720298885c40861419050b8245411020617012a)]),(28193568620807,[(13,0x1c004d005e082301195009a10450226480b210b8a0544822104f0124)]),(53720009757450,[(15,0x7001740078407c0415082a811128029081c5012220d10428812420ae084f0306)]),(97704572137741,[(7,0x620068211240290814411620530428)]),(108344232806926,[(5,0x18805c101e040e22091047)]),(15477631985168,[(2,0x24809030a)]),(67139603341465,[(2,0x3020f0483)]),(27680490924316,[(3,0x6042a84052021)]),(80513492275870,[(2,0x2480b1104)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2386711396864,[(17,0x1c009d005e402f0415808aa803d20268093402b8903c440e2097090b8242c0c1202870123)]),(29289009435265,[(19,0x64013040f8107c0405401a90194406a10350202804d280192054502a20490a058485c112a0855014b)]),(47089522410883,[(20,0xe0006800302098086a20150116804b28099014450322417104188154242a09050442821440c2e02830124)]),(83327496267269,[(17,0x1a002c800e080a900d420aa084501228051210b8885c40861419050b8245411020257012a)]),(99236085105928,[(19,0x7001b20058207c0445400a900d440aa0234a0024217202b8903c4416140108248282c120e08430307)]),(53730763953034,[(11,0x6800e811121038a024482a220d10428415c0c1a028d0122)]),(53758458409485,[(13,0x1808ba10350422810928029201c808a280712088822c28060911012c)]),(11587209693710,[(3,0x6040e104b0442)]),(41865910986256,[(5,0x1420ca085d020610530507)]),(80488126531857,[(7,0x5042e808724088904c209208490302)]),(40751324176537,[(2,0x3800b2408)]),(45272264714524,[(2,0x24811110a)]),(74516878107039,[(2,0x2208b050b)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(99143734641792,[(16,0xe0056802f1015820ac04552026880b14058903c440e180d090b8242c0c1202870123)]),(2900736135553,[(18,0x32009840ac103e041e90194406a101d042e5003240a9010c502a18150a058412c112a0855014b)]),(68172561399170,[(21,0x1c009d0046080e88154209a044d0122501720218a044480e2201104686054282e1051050a82454111e06110120)]),(29248996416516,[(15,0x6801b200d8806c201e04268411408aa02644822208f090282454110208430309)]),(61887019001349,[(15,0x6800b20038202a4035082a821140489085c483220950c0685064142e0915012a)]),(109989836631430,[(16,0xd0006022684094104a022490164217140a8885c281a121708258285c112a0845030b)]),(107451781350791,[(12,0xe0026200b01194409a080d0226501724059085c482a20810124)]),(99236085335304,[(2,0x3800d0421)]),(65264855096074,[(2,0x3080f0122)]),(6207856025995,[(2,0x3080f210a)]),(986161983757,[(2,0x28109014a)]),(41859468647952,[(4,0xc404c80aa120f0507)]),(38070734177556,[(2,0x301092023)]),(40751459034522,[(2,0x308011102)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN3.H3 := by
  intro m hm
  change m ∈ ([1216, 2240, 1282] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1216
  · exact verified2240
  · exact verified1282

end E19InsideTwelveTwoGroup4de9902cc63cN6

namespace E19InsideTwelveTwoGroup4de9902cc63cN7

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(49664340040193,[(19,0x6403308158203c083d2032880d4206a0405009a5003240c8901c40a61815082582854112a0855014b)]),(67622797202818,[(20,0xe004e803340118203c0465102a84134089a024500a62811120388234302a1417090b84144111e06110120)]),(1658185395204,[(23,0x6801b200d8806c201e042690074203a0465011680874023940144822208f0a0384814208e088b04218184c0c0e02870123)]),(109715774809605,[(17,0x1a002c800e080b02054806a105501228051210b882544086180d0a0c8285c122a06170129)]),(99236085335304,[(18,0x3800d9002c103e0222900d4401a0234a0024215202b8903c408a140109058280c120e08430307)]),(71322977245962,[(11,0x6101f021328029083450122085082b8243c111e060d0122)]),(97743185228045,[(20,0xe0046200708078088a40351022840d4084a0244900a420514038822c40a61403050882444052a02910128)]),(80488124952849,[(4,0xc805c902212050302)]),(55861184660371,[(6,0x310098405a103c808e20970144)]),(99918263110164,[(5,0x1810ca0424808e28010441)]),(37133482768799,[(2,0x240430c03)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55163269202432,[(19,0x700274017880ac1056022aa00f4809a024d00ae481712078881c4106121704858225c0c1202870123)]),(20569155232385,[(17,0x18203c083d2032880d4080a0134a0064815120c8822440a6180b0a058485c142a0855014b)]),(38293429912195,[(17,0x1c000d000620030417808aa402d100a4051120b8820c40a212150482822140c2e02830124)]),(83348434232069,[(21,0x1a002c40160832a0114806a2045082a82114048a0144842e2217102186034281a1053050b824540c2e0257012a)]),(55255620224264,[(15,0x7002310018088a8015011a5001210b9015c481e220b0a008282c120e08430307)]),(98559099669769,[(14,0x3800f8088a1055042a811528069202c8416404b12098605424320843014c)]),(14148349533066,[(9,0x1a003c083540168111280188834121e060d0122)]),(102581236117516,[(10,0x34009808492044842e240510428502c209a088d0426)]),(18578381353997,[(6,0x310034206a08450212208b0488)]),(41865911279760,[(4,0xe005d02061053014a)]),(105629634532125,[(3,0x60416808f0820)]),(89307440960158,[(5,0x181039405480a61055044b)]),(49865016707872,[(5,0x18104a1035041a810d0443)]),(94731195537697,[(2,0x280490448)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(93137040105985,[(16,0xe003640330407480ca2035041a810d4042a0134a0064819140a89024242e0855014b)]),(31146602235267,[(20,0xe000640331001808aa20150216808b40259404c80a62819120b8820c40aa12150482822140c2e02830124)]),(36499035448324,[(21,0x1c00cc8036201b08075007a801d08228099402c9401c80862411104785014240a1045048a82204108606130143)]),(30550962775557,[(20,0xc800e202b0405420aa0845020e8091402894054442e20951021860342832120d050b824540c2e0257012a)]),(57213281643014,[(18,0x320139005c044d401290094204a08250232480b0a068485c20960a17048a82254108a06170122)]),(55255621271944,[(14,0x380118207c0445400a900d440a9015c80aa240f110a8811428020a0b0421)]),(954205819786,[(13,0x1c005c1056020aa00b24078a024482a220d104288124301e10570146)]),(14311068251276,[(11,0x62017080d820ca402c901a4047110b882143002088d0123)]),(2807202951437,[(9,0x18403a103504225005202c8a01c40a6140f014a)]),(19526491063574,[(2,0x308074080)]),(41410540405028,[(2,0x28801082c)]),(2397905326513,[(2,0x288151105)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 776, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 776, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 776, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN3.H4 := by
  intro m hm
  change m ∈ ([1296, 2368, 2576] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified2368
  · exact verified2576

end E19InsideTwelveTwoGroup4de9902cc63cN7

private theorem E19InsideTwelveTwoGroup4de9902cc63cN3.checked : E19InsideTwelveTwoGroup4de9902cc63cN2.H1 := E19InsideTwelveTwoGroup4de9902cc63cN3.main E19InsideTwelveTwoGroup4de9902cc63cN4.checked E19InsideTwelveTwoGroup4de9902cc63cN5.checked E19InsideTwelveTwoGroup4de9902cc63cN6.checked E19InsideTwelveTwoGroup4de9902cc63cN7.checked

namespace E19InsideTwelveTwoGroup4de9902cc63cN8

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree770 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 7,
skip 7,
skip 111,
skip 111,
skip 111,
skip 111,
skip 111,
skip 259,
finish [(63953414866048,[(25,0x1c00ad0056202b0817820bc085d40268409402b94034902e421712078881c421e208f0c0b8505c209a0a1704858225c0c1202830123)]),(109002151896321,[(16,0xc8026080f020f4080a021490064217140a88404302a140b082582854122a0297012b)]),(50580363820418,[(24,0xe004e802310198203c0465401a88154209a044d01228053240a9041450222105104686054282e1051050a8223c10aa06070120)]),(103046200287747,[(14,0x34015900ac0805100a808b40259404c8412410d140c89064442a08850141)]),(71683410138116,[(15,0x6401f08078109a04650116805928039084c840e4117120885014108606130143)]),(79479205570053,[(4,0xc800d082a22170424)]),(92947406392710,[(6,0x30113408c94044842e22170145)]),(94086270967312,[(2,0x30115120c)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 371,
skip 371,
skip 259,
skip 979,
skip 1107,
skip 371,
skip 371,
skip 383,
skip 383,
skip 383,
skip 1567,
finish [(108142261379456,[(17,0x1c009c202d401e900d4049a014ca01a480b210890444481e220710878823c242e104d0303)]),(50580975664514,[(18,0x38013a008c0415401a90134048904145022240710468605420a20a15048a8223c10aa06110120)]),(62887317115908,[(22,0x340178403c084d401ea0074208a04650132805928039081c822e241110458481c2086091504408210c0c2602870129)]),(97037031351813,[(17,0x1a002c800e1012900d420aa084500a2480920858885c412a180d050b8245410920619012a)]),(101743499422982,[(21,0x1a000c802e042701134204a08250232808940249404490164217140a8885c4206181508258285c108a0297012b)]),(55822958362888,[(11,0x6802f020b440a94004842e41071207884144126120b0307)]),(29541372337034,[(6,0x3800b90048a02420ae060d0146)]),(85372693094795,[(9,0x1900cc081520128807410389014209a0881012a)]),(53432228551182,[(5,0x1900c8a064441212090442)]),(73530646643220,[(6,0x30801808c88424240608830145)]),(50084773603612,[(3,0x602028805110a)]),(26560934074657,[(2,0x290150148)]),(90174458579373,[(2,0x28807014b)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(5337924188672,[(18,0x380135007a40350126805728069202c8422411112048881c422e208f090b841340c1202870123)]),(50649157877122,[(24,0xe004e802304078082a8035202684134089a024500a6420114088901c411a1417090084144142a091504478210c0c2202810120)]),(45295936541060,[(25,0x19007c10460426a007480ca206508228119404ca0164a00e480721039045c820e2411104585014240e104305038241c110208430303)]),(79479205570053,[(15,0x6800b20038202a10550422809124049042c442e1419048a8220410920617012a)]),(5226994118022,[(21,0x18206c084e022684094104a046501128049240590464502a221710818820c281a121708258285c112a0845030b)]),(99786243572488,[(6,0x34015808a9400420920a0b0483)]),(55929919839114,[(4,0xd001ca00628091084)]),(102947699139211,[(4,0xc8065040e2405014a)]),(11656692538766,[(3,0x5101e22090124)]),(41865910986128,[(4,0xd0036022a8817014a)]),(30619270689312,[(2,0x2880d108b)]),(66355945283876,[(2,0x282052804)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1567,
skip 1567,
skip 1107,
skip 1107,
finish [(107939164791936,[(20,0xe0056401f1015840bc10554026900d402b94034902e421112078881c422e121708268242c112e02870123)]),(32075641049601,[(17,0x1900cc2056081f020f4406a0405011a5003210b88404302a12170825822540c320297012b)]),(50580979334530,[(18,0x380139006c4046080ea00d28088a044480e2105104686054282e1051050a8245410aa06110120)]),(90962211210627,[(7,0x620030209140c84854120a06170141)]),(80479503160324,[(9,0x18400a1045023242070a028481c108602870129)]),(70683112023557,[(12,0xc4056080a900d410892024442e180d0a0c8285c122a0849030b)]),(66559130479110,[(9,0x18109a08250232221710818503420960a170422)]),(19594651110025,[(2,0x30803410a)]),(79827889592974,[(2,0x228190827)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x454454000000000000000000000000000000)]),(0,[(19,0x454000000454000000000000000000000000)]),(1108,[]),(0,[(19,0x454000454454000000000000000000000000)]),(0,[(16,0x454000454454000000000000000000)]),(0,[(18,0x454454000000454454000000000000000000)]),(0,[(15,0x454454000454454454000000000454)]),(0,[(16,0x454454000000454454454000000000000454)]),(0,[(15,0x454454000000454454000454000000454)]),(1108,[]),(0,[(14,0x454454000454454000454000)]),(0,[(12,0x454454000454454454454)]),(1108,[]),(1108,[]),(0,[(12,0x454454454454000454454)]),(1108,[]),(1108,[]),(1108,[]),(1108,[]),(1108,[]),(0,[(4,0x454000000000)]),(1108,[]),(1108,[]),(1108,[]),(1108,[]),(0,[]),(0,[]),(0,[]),(0,[]),(1108,[]),(1108,[])],
finish [(2387260154112,[(20,0xe004e401f1015840bc105d201a8093402994034902e411112078881c420a121708268242c112e02870123)]),(58468198310401,[(16,0xc8066102b0407480ca2035010a5003240c9040c48122101090b8412c142a0297012b)]),(50580442463618,[(26,0x380138808c101e023301115006a104d042681134048a014ca022410514088901c420a208d0c0a8505c20a20a15048a8223c10aa06110120)]),(67964505037315,[(14,0x320158803c0455100a820940459401c410618070a0384854110a06170141)]),(36499038049284,[(13,0x19007c201d401e8411410ca04644116140509038410c108606130143)]),(26702672078341,[(10,0x284154108a041c90122217104a8603428320849030b)]),(57763037456902,[(8,0xc044d4012900924058885c242e0845030b)]),(29417096971528,[(2,0x2900d1049)]),(3153361705866,[(5,0x128018a02420ae06150146)]),(49519513700878,[(2,0x288031104)]),(29550181632532,[(4,0xc4055011e28010901)]),(17891987571222,[(2,0x290111406)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1107,
skip 643,
skip 1107,
finish [(72755954000128,[(20,0xd0056202b0817820ba803d201a8093402994034902e411112078881c420a121708268242c112e02830123)]),(50649086441474,[(24,0xd0026202f0407808ca8035102a841340899205484022811120388414411a18150a0b8415c20a20a15048a8223c10aa06010121)]),(18804578098180,[(13,0x19007c201e081a8411408c9084c822e140509098410c122a08430145)]),(26477211985413,[(11,0x64007010548069041c442e180d0a0c8285c109206170129)]),(22578729332102,[(9,0x18089a0464a0222815110b8485c142a0845030b)]),(108706477972362,[(4,0xc04145012180f0140)]),(102964929599755,[(2,0x3080f0305)]),(83948131393828,[(2,0x288010148)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x454454000000000000000000000000000000000)]),(0,[(19,0x454000454000000000000000000000000000)]),(1108,[]),(0,[(17,0x454454454000000000000000000000000)]),(0,[(18,0x454000454454000000000000000000000)]),(0,[(18,0x454454000454454000000000000000000000)]),(0,[(17,0x454454000454454454000000000000454)]),(0,[(16,0x454454000454454454000000000000000454)]),(0,[(15,0x454454000454454000000454000000454)]),(1108,[]),(0,[(12,0x454454454454000454000)]),(0,[(14,0x454454000454454454454000)]),(1108,[]),(1108,[]),(0,[(10,0x454000000000454454454454454454)]),(0,[(12,0x454454454454000454454)]),(1108,[]),(1108,[]),(1108,[]),(1108,[]),(1108,[]),(1108,[]),(1108,[]),(1108,[]),(1108,[]),(0,[]),(0,[]),(0,[]),(0,[]),(1108,[]),(1108,[])],
skip 1107,
skip 1107,
skip 643,
skip 643]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified770 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 770] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 770]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 548, 770]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 548, 770] tree770 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN2.H2 := by
  intro m hm
  change m ∈ ([770] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified770

end E19InsideTwelveTwoGroup4de9902cc63cN8

namespace E19InsideTwelveTwoGroup4de9902cc63cN9

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree642 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 255,
skip 255,
skip 367,
skip 7,
skip 7,
skip 111,
skip 111,
skip 111,
skip 111,
skip 111,
skip 111,
skip 111,
skip 111,
skip 255,
skip 255,
skip 255,
skip 255,
skip 111,
skip 111,
skip 383,
skip 111,
skip 383,
skip 799,
finish [(106492725502336,[(12,0xe004c840f080b2103c0454840f80130303c202c0c0f01150303a803c0c0e900d0303980440c0e480b03038843c0c0e208f0303)]),(20344406949250,[(35,0x301191408c0464302a24070c0ae004c142b4011050ac0464142aa00d050a8901c142b8013048ad0044122aa00d048a8901c122b8013042ad004410ab0119042aa803410aa2407042a8823410ab40190308860540c22091503088223c0c2208550308e004c048340110120c04640482a00d0120a404c0482809101208a04404822407012088234048218150120824540482088f0120)]),(12443479278083,[(6,0xc043504128209140c908245032881503048a0640c1220550304)]),(66735607813124,[(16,0xa0464840f0807208ac084c822b02130c009081c300241150c00c084c122a600f048a9081c122b02130420a04641082600f04209081c108241150420a04640c2641150309)]),(97601283203717,[(19,0x308094108a0844821720030c06a0844301b2003050b9042c142f2003048aa0844122a2217048ac800c1092821104248885c10932003030cc800c04ab0809012aa105404ae600b012a9202404aa410b012a)]),(98444964539654,[(4,0xc084c502a4119140aa0464142e21030422)]),(21655942487568,[(1,0x28103012a)]),(97082159498259,[(1,0x221170122)]),(39834514276372,[(1,0x288010125)])] [(0,[(21,0x0)]),(800,[]),(0,[(22,0x170170000000000000000000000000000000000)]),(0,[(19,0x170450000000170000000000000000000000320)]),(1104,[]),(0,[(17,0x170450000170170000000000000170170320)]),(0,[(16,0x170450000170170170000000320170170)]),(800,[]),(0,[(19,0x450450000000000170170000450170170170000000000320320170170)]),(368,[]),(368,[]),(800,[]),(800,[]),(368,[]),(0,[(12,0x170170000000170170000170170170000000)]),(0,[(11,0x170170000000170170170170000170170)]),(0,[(11,0x320000000170170170170000170170)]),(368,[]),(368,[]),(368,[]),(368,[]),(368,[]),(0,[(4,0x170170000000)]),(368,[]),(368,[]),(368,[]),(368,[]),(0,[]),(0,[]),(0,[]),(368,[]),(368,[]),(368,[])],
finish [(729155844608,[(48,0xc1054440f01151103e004c422f0415108b9081c422f8013090bc1054242f0115090ba803c242e6011090b8903c242e208f090be004c121740170485c10541216a00f0485a40341216601104859081c1216240f04858881c1216208f04858485c121780130304d005c0c1301150304a803c0c12900d0304980440c12481703048845c0c12208f03048242c0c1208970304e004c048f40170123c1054048f01150123a803c048e900d0123a024c048e601101239205c048e240f01238845c048e208f01238242c048e08970123),(7,0x380132103c1054840f01152103c0454481e42071207e004c440f40171103)]),(47831660772738,[(35,0x304071408c0414502301050a0b8a044282f40110900a044c240228110900e004c140340110500c101c140301050500a8034140290130500a044c140224070500882341402141705008505c122b80130421d0044108704070421c04141086a00d0421a404c1086811304218901c1086208d04218505c108612010421a044c0c2208430308a104c0482811301208a044048214170120)]),(47627849269763,[(35,0x304174104c043504128209140c9082450328209120cd000442328209108ce000440ab4001102ac105c40ab010d102aa082440aa4209102a88464242a2059090aa082410a2601304289082410a221190428a20540c2e2819030b881540c2f80010141d0004050704170141c04340506a00b0141a20540506804b01419804c0506281901418906405062119014188154050608510141)]),(50793494679940,[(23,0x3200f2103a0464840f200f2083c1044820f02132083c084c482241071208c803c280b02130a029081c280a41070a02c803c240e41150903c803c140e600f050390454140f200f0483c084c120f200f0420c084c108241070420c803c0c0e41150303)]),(97395661644421,[(9,0x320034108a08448216410b110ba0844283222170a0ca0844122a22170424c800c04aa410b012a)]),(97586818712840,[(5,0x2411510228811428022045050588114120e88150125)]),(26497281530507,[(5,0x302051026c8064052a9009014a9040c052a1409014a)]),(12685874072078,[(4,0xc081c5032410d140ca043c4412810f102c)]),(39265308287248,[(3,0x284190147a040c051e48050147)]),(73821463101460,[(3,0x221090a0988424141609010145)]),(36421995569305,[(1,0x3020f108a)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x450450000000000000000000000000000000)]),(0,[(21,0x450000000450000000000000000000000000000)]),(1104,[]),(0,[(19,0x450000450450000000000000000000000000)]),(0,[(18,0x450000450450000000000000000000000)]),(0,[(19,0x450450000450450000450000000000000000000)]),(0,[(20,0x450450000000000450450000450450450450450000000000000000450000)]),(0,[(14,0x450450450000000450450000000)]),(1104,[]),(0,[(12,0x450450450000450450450000)]),(0,[(12,0x450450450000450450450000)]),(0,[(13,0x450450000000450450000450450450450000000)]),(0,[(13,0x450450000000000450450000450450450000000)]),(0,[(11,0x450000000000450450450450000450450)]),(0,[(11,0x450450450450000450450)]),(1104,[]),(1104,[]),(1104,[]),(1104,[]),(1104,[]),(0,[(4,0x450000000000)]),(1104,[]),(1104,[]),(1104,[]),(1104,[]),(0,[]),(0,[]),(0,[]),(0,[]),(1104,[]),(1104,[])],
skip 255,
skip 799,
skip 367,
finish [(53505411824128,[(42,0xe004c840f04152103c0454840f04152088e004c121740150485c4054121704150485a803c1216601104859081c1216240f04858881c121780130304d00540c1310150304c04540c12a00f0304a404c0c12601103049205c0c12411103048845c0c12208303048242c0c1208970304e004c048f40150123c4054048f04150123c0454048ea00f0123a404c048e8093012398044048e4817012390444048e240f01238845c048e208301238242c048e08970123)]),(39382183150211,[(6,0xc105d041301154104a0824821a880b030b881540c2e880b0124)]),(35400390447492,[(34,0xa0464840f02132083c1044300f02130c03c0454300e42130c0390454300e24110c03c084c280b01150a029081c280a41070a02c1044140f01150503a0464140e4115050389044140e14050503c084c120e14050483c1044108702130421c04541086a0070421a04641086601704219081c108641070421890441086211504218823c108614050421a04640c0e08430303)]),(53415196533381,[(11,0x282110a0cd0054142f1005050ba8044142e8211048ad0054109310050424a0844109222170424a105404ae1419012a)]),(54705017375366,[(2,0xa082430221811030b)]),(53606353831176,[(1,0x380110505)]),(97624975979148,[(2,0xa0454048e180d0123)]),(61734846990619,[(1,0x380110424)])] [(0,[(21,0x0)]),(800,[]),(0,[(20,0x170170000000000000000000000000000000)]),(0,[(21,0x170450000000170000000000000000000000000320)]),(1104,[]),(0,[(19,0x170450000170170000000000000170170000320)]),(0,[(18,0x170450000170170170000000320170170000)]),(800,[]),(0,[(18,0x170170000000170170000170170170170170000000320320170170)]),(0,[(19,0x450450000000000170170000450170170170000000000320320170170)]),(368,[]),(368,[]),(800,[]),(800,[]),(368,[]),(0,[(11,0x170170000000170170170170000170170)]),(0,[(11,0x320000000170170170170000170170)]),(368,[]),(368,[]),(368,[]),(368,[]),(368,[]),(0,[(4,0x170170000000)]),(368,[]),(368,[]),(368,[]),(368,[]),(0,[]),(0,[]),(0,[]),(368,[]),(368,[]),(368,[])],
skip 111,
skip 111,
skip 111,
skip 255,
skip 111,
skip 111,
skip 111,
skip 111,
skip 111,
skip 255]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified642 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 642] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 548, 642] tree642 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN2.H3 := by
  intro m hm
  change m ∈ ([642] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified642

end E19InsideTwelveTwoGroup4de9902cc63cN9

namespace E19InsideTwelveTwoGroup4de9902cc63cN10

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 111,
skip 111,
skip 1697,
skip 111,
finish [(73854966669568,[(48,0xc0454c02290133008d005c481f10151207c0454481e90131207d005c440f10151103c1024440f01151103a404c440f40171082c4054420b04091082a404c420b0409090bc0454242ea00f090ba020c242e6011090b90444242e240f090b88414242f40170141c4054050704090141c04540506a00f0141a404c050680570141980440506411101418903c0506210501418242c050740170123c4054048f04090123c0454048ea00f0123a404c048e8083012398044048e411101238903c048e210501238242c048e08830123),(4,0xc4055401f01155007c4054c02304093008)]),(19903150201860,[(48,0xa0464411f400d0c03c1034300f01150c03a803c300e84110c03a0464300e808b0c03a0164300e600f0c0389044300e21150c038823c300f400d0909a1044242681190909a01642426208f0909d00342087040d0821c04542086a0070821a1044208681190821a022c2086600f08219045c208624110821884542086208f0821d00340c2710070309c04540c26a0070309a04640c26808b0309a01640c26600f03099045c0c26211503098823c0c26180703098410c0c2609150309a10440516811901458601c051610430145),(7,0x281191208a1044422b400d1047c401c411f040d1047c0454411e84111047)]),(29775671371269,[(30,0xa2044442f400b1021c4014408701051021a4034408688111021a1054408680911021d002c283301050a0ca8044283288110a0ca0244283280510a0c9802c283241070a0c8885c283220430a0cc4014142f0105050ba8044142e600b050b8810c142e1419050ba40340c2e8811030b8810c0c2e88110129a105404a614190129)]),(106507326266250,[(16,0xc0414a006811111069400c441a500310849400c410a811110249400c4092220d0c0788124301e500303069400c050220490140a0444048a5003012288214049a180f0122)]),(75990860708495,[(7,0x2a00d28079403c481a42130a01882342806480309099200c051214030144)]),(53550089755793,[(6,0xa043c280621190a018815c240648110824920440c0a48110122)]),(54198959743383,[(7,0x2880f108ba203c240e880f08228881c208a40430303a203c05324043014c)]),(58522323341982,[(5,0x2880b10449405414162109050588224141610550505)]),(80649328072228,[(2,0xc100c409642090c0c)]),(35297403470885,[(1,0x242110820)]),(50185236096300,[(1,0x22413050a)]),(107630449433648,[(1,0x290071045)])] [(0,[(21,0x0)]),(0,[(23,0x70)]),(0,[(22,0x70070)]),(112,[]),(112,[]),(112,[]),(0,[(20,0x70000070000000070070070070070000000070070000000000000000000)]),(0,[(16,0x0)]),(0,[(17,0x70000000000000)]),(0,[(16,0x70000000070000000000000)]),(0,[(17,0x70070000000000000000)]),(0,[(13,0x70070070)]),(0,[(14,0x70000070070070070)]),(0,[(12,0x70070000070070070)]),(0,[(14,0x70000070070000070070070)]),(0,[(13,0x70000070070000070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(8,0x70000000070070070070070)]),(0,[(9,0x70070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(4,0x70000070000)]),(0,[]),(112,[]),(0,[]),(112,[])],
skip 111,
skip 1705]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 2368] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 548, 2368] tree2368 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN2.H4 := by
  intro m hm
  change m ∈ ([2368] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2368

end E19InsideTwelveTwoGroup4de9902cc63cN10

private theorem E19InsideTwelveTwoGroup4de9902cc63cN2.checked : E19InsideTwelveTwoGroup4de9902cc63cN0.H2 := E19InsideTwelveTwoGroup4de9902cc63cN2.main E19InsideTwelveTwoGroup4de9902cc63cN3.checked E19InsideTwelveTwoGroup4de9902cc63cN8.checked E19InsideTwelveTwoGroup4de9902cc63cN9.checked E19InsideTwelveTwoGroup4de9902cc63cN10.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup4de9902cc63cN11

private def H1 : Prop := ∀ m ∈ [832], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H2 : Prop := ∀ m ∈ [1296], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H3 : Prop := ∀ m ∈ [2336], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H4 : Prop := ∀ m ∈ [1284, 2208, 2688, 2816, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([832, 1296, 2336, 1284, 2208, 2688, 2816, 3328] : List Nat).all (fun m => (([832] : List Nat).contains m || (([1296] : List Nat).contains m || (([2336] : List Nat).contains m || ([1284, 2208, 2688, 2816, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup4de9902cc63cN0.H3 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([832, 1296, 2336, 1284, 2208, 2688, 2816, 3328] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup4de9902cc63cN11

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup4de9902cc63cN12

private def H1 : Prop := ∀ m ∈ [3088, 3080, 2568, 1168], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 832] ++ [m])

private def H2 : Prop := ∀ m ∈ [1296, 2576, 1284], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 832] ++ [m])

private def H3 : Prop := ∀ m ∈ [3200, 1282, 1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 832] ++ [m])

private def H4 : Prop := ∀ m ∈ [3328, 2240, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 832] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1168, 1282, 1284, 1288, 1296, 1312, 2240, 2568, 2576, 3080, 3088, 3200, 3328] : List Nat).all (fun m => (([3088, 3080, 2568, 1168] : List Nat).contains m || (([1296, 2576, 1284] : List Nat).contains m || (([3200, 1282, 1288] : List Nat).contains m || ([3328, 2240, 1312] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup4de9902cc63cN11.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([832] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 548, 832] [1168, 1282, 1284, 1288, 1296, 1312, 2240, 2568, 2576, 3080, 3088, 3200, 3328] [8, 8, 112, 112, 112, 112, 112, 112, 0, 112, 112, 0, 0, 0, 0, 0, 384, 384, 384, 1568, 1840, 0, 1568, 1568, 1844, 0, 0, 1872, 0, 0, 1744, 1744, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup4de9902cc63cN12

namespace E19InsideTwelveTwoGroup4de9902cc63cN13

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(71655943414016,[(18,0x34017880ac1056022aa00f4809a020d00ae411112048881c422e180d090b8242c110602830123)]),(22102173457412,[(20,0xd0036401f08078206a803d400e8411408ca022d00b25005208b8823c24261043048a82204108606130145)]),(31100668257797,[(17,0x1a002c800e080a900d420aa024500a24107110b882544086180d0a0c8285c122a06170129)]),(63502587462024,[(19,0x6802b2005808aa8035201a88034086a023500925001210b9045480aa240f110a8811428020a030421)]),(102415173785867,[(16,0xc203e022290094403a101d020a420512028825c409a18010904841341102060b012a)]),(13825736905868,[(12,0xc402e08330109408a94044808e22170c008502c110208410123)]),(5553872057357,[(15,0x6800b10038403c105d1022840d280890814808a210910498814c281e0a110488)]),(98997578598926,[(2,0x3100b0307)]),(101386193510815,[(4,0xa0144808621010907)]),(84497887207716,[(4,0xa2004809214090148)]),(76124682833190,[(4,0x9012440ae06190144)]),(72031467673897,[(2,0x308011104)]),(105607142346155,[(2,0x210430505)]),(79844734150063,[(2,0x221110306)]),(80463230898609,[(2,0x2210f0424)]),(71796062197815,[(2,0x2210b0821)]),(37192618614328,[(2,0x2220f0823)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3080 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(37743244182915,[(19,0x6800310014402a022d00965013208690144482e211910418816440aa121504828220c0c2e02830124)]),(4407101133828,[(23,0x6801b200f8802c201e081b02135003a401508228099402c94014840e411710478501424261207082182454108606130143)]),(48692183376901,[(16,0xd0016400704055001a4035082a821120838885c412a141908268285c122a0257012a)]),(19542297117448,[(16,0xc200e081ea00d4806a2035081a804928009085c80ae4055120788854408a14010505)]),(5100611308169,[(18,0x308038207c0865200a8415410ca0854a01a420b208590154422218150a098210c05320295012a)]),(23146058101773,[(5,0x19009c400d042240451029)]),(19832741399054,[(11,0x6400f04158103a200d082a2415102c85054209e0885042b)]),(47142451563028,[(11,0x6202aa00f5001a023c808e22111028860541106028b0125)]),(36134721861916,[(12,0xa403d081a808d12028882c420a208b0c078285c11120857030a)]),(83792799506847,[(6,0x34003900cc403d00aa1807050b)]),(31182315174048,[(3,0x5041a42030449)]),(111226013237537,[(2,0x2210f0823)]),(14137464527140,[(2,0x282051206)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3080 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 3080] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 3080]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 3080]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 3080] tree3080 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2568 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(29876619895297,[(20,0xc8066102b040f8107a40350202808d28019014c4812210110428814c242e104b050a82454110a0855014b)]),(48381922524546,[(19,0x70027200d8808c101d102a8091280b9010c480e2105104686054282e1051050a82454111e06110120)]),(106462746084739,[(20,0xe0006200302094402a042d0116804b280990144482e2209104c88154242a0a090482822140c2e02830124)]),(4613259564036,[(22,0x3200f8403c084d400e88014208a04650132805928029081c8086208f0a028484c240e1043048a82204108606130143)]),(110265530622981,[(19,0x6400710158202a4035082a8211408894054842e2217104a8810c301a1419050b824540c2e0257012a)]),(81102063206664,[(10,0x3800d8401c103d400a804d210b8903c442a21050505)]),(22692931570313,[(10,0x3800f8401a1015042a804510888605410860299012a)]),(102415123453963,[(6,0x30205410a90134480a18010826)]),(67126539990029,[(2,0x310034206)]),(81405392554510,[(2,0x3100b042b)]),(21664243950737,[(2,0x282170443)]),(11889376774676,[(5,0x1880aa800c302a028b0125)]),(92534584006945,[(2,0x222090823)]),(82566673473827,[(2,0x222030425)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2568 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 2568] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 2568]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 2568]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 2568] tree2568 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1168 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(106463207457283,[(22,0x38001a000c4006082f0215808aa20150116804b280990824821a4051120b88824413220550a0b82824120a06170141)]),(74981945021444,[(16,0xc803e100f02135007a801d0232808b28029081c822e208f0a028410c0c26028b0143)]),(83877252081157,[(17,0x1a002c800e080a8809420aa024500a2410b110b8810c30121419050b824540c2e0257012a)]),(72307312361736,[(12,0xe0036802b040f808aa80151006500110828812428020a030307)]),(19832741399054,[(10,0x340078805c203e040ea01944018905440b2104f050b)]),(99918951039508,[(19,0x7003310158801c200608070203808ca803d0212501512088842440a2104708218220c0516024b0121)]),(103065704206870,[(2,0x220850125)]),(80608620581017,[(10,0x380058107c041d40122209108388224302a10590147)]),(97398135362972,[(7,0x5081a810711058842c4116180f0822)]),(48609635377567,[(3,0x4842624170c03)]),(64535131216807,[(2,0x284170140)]),(38223825568046,[(2,0x308151107)])] [(0,[(21,0x0)]),(0,[(23,0x70)]),(0,[(22,0x70070)]),(112,[]),(112,[]),(112,[]),(0,[(20,0x70070000000070000000070070070070000070070000000000000000000)]),(0,[(18,0x0)]),(0,[(18,0x70000000000000)]),(0,[(19,0x70070000000000000000)]),(0,[(14,0x70070)]),(0,[(15,0x70000070070070)]),(0,[(13,0x70070000070070)]),(0,[(14,0x70000070070000070070)]),(0,[(14,0x70000070070000070070070)]),(112,[]),(112,[]),(112,[]),(0,[(12,0x70000070070000000000070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(6,0x70000070070000000)]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1168 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1168] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1168]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 1168]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 1168] tree1168 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN12.H1 := by
  intro m hm
  change m ∈ ([3088, 3080, 2568, 1168] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified3088
  · exact verified3080
  · exact verified2568
  · exact verified1168

end E19InsideTwelveTwoGroup4de9902cc63cN13

namespace E19InsideTwelveTwoGroup4de9902cc63cN14

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4407099560964,[(23,0x6801b200d8806c201e081b02134208a046501168087402c94014840e411710478501424261043048a8210c0c26028b0143)]),(110265530623493,[(17,0x1a002c800e080b02054806a1055012280512085882544086180d0a0c8285c122a06170129)]),(98695591428360,[(22,0x3800da00ac8056081f0215808aa200d009a5001210a9045480aa240f1082882544092140105018210c0c1e0295012a)]),(102310878524429,[(15,0x6200708074806a2045081a8109210290114481e210910498814c14220911012c)]),(81038953979025,[(17,0x1a00ac8066040b01154407a103d021e8087208588464301a104905068225c0c0a02850122)]),(66890678502291,[(11,0x70013200b480a9011c482e2111102386054240a10470144)]),(24533527503001,[(5,0x18082a402c840620890c0a)]),(39813542363551,[(7,0x604270101440aa0254808624170907)]),(67243402221857,[(9,0x1c005c4025202a8047280189004121e0891042c)]),(28648611217954,[(6,0x3041920258815c280e12090446)]),(75701794185508,[(2,0x242150440)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2576 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(1287199236352,[(19,0x70027200f880ac1056022aa00f4809a024d00ae411112048881c422e180d090b8242c110602870123)]),(48381385653634,[(24,0xe004e20230407808cc0445102a84134109a044d0122805320829010c480e2105104686054282e1051050a82454111e06110120)]),(27298311538051,[(21,0x1c000c8066200301154402a022d00965013208690144482e2209104c88154242a0a090482822140c2e02830124)]),(107864080423940,[(18,0x3200f8403c1035401ea0074208a04650132805928029045c80862411104784814208608430309)]),(31100718589445,[(11,0x640070405420aa0845020e5015110b8810c301a14190906)]),(20929481812486,[(14,0x301135004a40250812820928088840c281a121708258285c108a060d014b)]),(54706494439816,[(7,0x700230115480690154442a20450421)]),(13761312273548,[(10,0x3100b8406a402c442e210510428502c209a08410123)]),(5553830343693,[(3,0x6100e82111029)]),(29481562819092,[(3,0x6100281090142)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2576 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 2576] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 2576]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 2576]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 2576] tree2576 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(73120397278594,[(24,0xe004e803340118203c0465102a84134089a014c820a4043120388414302a18110a0b84144142a091504888223c10a206110120)]),(80074869671299,[(20,0xe0006800310018104c0455100a804b28099043480a22417110488154242a0a090482822140c2e02830124)]),(31001479910404,[(19,0x6401f08078109a10450232804328029081c822e22130a028484c240e1043048a82204108606130149)]),(48692879468037,[(18,0x340059001c1015201a841541089042c4832221710218603428320a17048a822240c2e0297012a)]),(98695591428360,[(13,0x1c006c103e022a8815410594004842e4055120788414409208430145)]),(31488890392713,[(11,0x64003080f8207c0445200a420b202588444302a12190424)]),(5638641001995,[(8,0xc203e040a900941038901442221801012a)]),(40738196435213,[(8,0xc400e100e840d410890814422620530428)]),(63813198121486,[(4,0xc801d100620590904)]),(75990861232271,[(2,0x282170825)]),(728050229778,[(3,0x6201e810b102c)])] [(0,[(19,0x0)]),(0,[(23,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(23,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN12.H2 := by
  intro m hm
  change m ∈ ([1296, 2576, 1284] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1296
  · exact verified2576
  · exact verified1284

end E19InsideTwelveTwoGroup4de9902cc63cN14

namespace E19InsideTwelveTwoGroup4de9902cc63cN15

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3200 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(12293102424577,[(21,0x1900cc2056080f020f8080a0405010a4103120488424410a20530c0a8485c20960a190442821540c320297012c)]),(97667089269251,[(20,0xd0006021a88054104a022d0096501321049043480a6241711048826440aa1215050482414110a06170141)]),(19530754229512,[(17,0x1a00bc103d401a88154049a0124a0024217208a88854420a2085102285004141608430307)]),(40738244146189,[(17,0x1a002c804e100f04174206a084500b250112102901144212209310298503c20b20911012c)]),(90201485576718,[(10,0x320078407c081d40328803280584824209e08850307)]),(38071421977236,[(6,0x34019808ca800d021e5015202b)]),(63093827829913,[(10,0x320095004a0104808222090c0a84104141e028f012a)]),(106297661597980,[(15,0x6102f02158080a1035042a8107210a9041480a222150c078504c240a0a170444)]),(83787565015455,[(6,0x2a00b440a8503c122e02970129)]),(101537768255648,[(3,0x5081a08450144)]),(41097397666850,[(2,0x3400b0c07)]),(93293980229924,[(2,0x302070480)]),(28046984354089,[(2,0x302174021)]),(61620270337451,[(2,0x282070425)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(12,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3200 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 3200] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 3200]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 3200]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 3200] tree3200 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(3484860076545,[(21,0x1900cc2056080f020f480ca1035042e808528019086482064043120488424410a1815082582864110a0855014b)]),(30898266479620,[(17,0x1a006c803e100f040d8109a1045022a809928029045c41161205082182454110208430309)]),(111639104073094,[(19,0x68003200b8109c044d081282094044940448232240d108186054281a121708258245411160845030b)]),(98695322992904,[(20,0xe0036802b040f808aa4005102a5001210b9045c822a4055120788854420a20930a0084104141608430307)]),(5658100212107,[(15,0x7001f4003900cc203e040a90094403a101d020e410312028825c30020881012a)]),(5553855280141,[(17,0x1c00bc400e100f04174806a103504228109280890814808a240f10848824c281e0911012a)]),(27049888979598,[(13,0x1900cc401e100e810f404190824821e220905048221410ae060f0124)]),(58610560369555,[(8,0xe0026801310152023848141212028d0144)]),(11889376774676,[(11,0x6202b01194400a104d021240471108860542406028b0125)]),(71812527661209,[(2,0x214190147)]),(14455846997147,[(2,0x340051103)]),(32306916721442,[(2,0x222090482)])] [(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(36079338621443,[(19,0x6200f04178100c0455100a808340259404c8412410d20288905c41322051090a82824120a0885030b)]),(57183623091204,[(23,0x6801b200f8806c201e081b02134400a10450132805928029045c440e208f10438501424261207082282454108606130143)]),(48692208543237,[(18,0x340059001c1015201a8419420aa084501222419110b882542832104d050b824540c2e0257012a)]),(72307312361736,[(14,0x3800da00ac0454a0024217208a90154481e2215102485004141608430307)]),(2240552208910,[(7,0x6800f200784078906440b2104f0442)]),(110585388017168,[(17,0x1c006c803620270805808aa4055100a821728049083c80aa2215104a8414c120a02950127)]),(63538438931347,[(8,0xa406508324103120b88124051a02890122)]),(3185608772116,[(19,0x7003380039001c100e023284034047a010c82064047120188844408618010a0a8480c1102028b0125)]),(98200806727833,[(6,0x3020f8082a402c411218150306)]),(110182286533023,[(5,0x14204a084c8426204b0c03)]),(76039495244065,[(3,0x5202a0891042c)]),(47397280646307,[(2,0x290152020)]),(5135204686116,[(2,0x282050440)]),(90581319713706,[(2,0x282030426)]),(107772157601068,[(2,0x3400b0c0b)]),(73716043631154,[(2,0x28205208c)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN12.H3 := by
  intro m hm
  change m ∈ ([3200, 1282, 1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3200
  · exact verified1282
  · exact verified1288

end E19InsideTwelveTwoGroup4de9902cc63cN15

namespace E19InsideTwelveTwoGroup4de9902cc63cN16

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(18502252069379,[(22,0x340018800c105e022a88154104a022d0096501321049043480a6241711048826440aa1215050482414110a06170141)]),(22205385315332,[(23,0x6201b08078109c045508228207408ca0265010e805928029081c822e211510478501424261043048a82204108606130143)]),(48713792267013,[(22,0x340058802c1065201a8419420aa0845020e809140289041c48322217104a8810c301a140d050b824540c2e0257012a)]),(37122940272904,[(10,0x340158207a205480aa240f110a8841428020a0b0421)]),(13830031912972,[(16,0xd0026083301094805a2035081a811520238885c420a204d0c0084134111a084d0123)]),(72609291143694,[(7,0x6101f020744018905440b212090827)]),(32010395597455,[(6,0x30801410b9084c808622030144)]),(3093283752468,[(7,0x61033020b280b9011c302a028b0125)]),(29263799889045,[(5,0x18402a403c8426180f014c)]),(80608620683417,[(2,0x3020f4805)]),(72038155950377,[(2,0x210430507)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2588574530048,[(18,0x38013820ac0455401e90134049a015c8422410512078881c422e2083090b824140c1202870123)]),(44890499679619,[(23,0x7000340018104c0435401688054045a012c821a4051120b8882441322055090a84144141209050442821440c2e02830124)]),(31001479910404,[(21,0x19007c084d400e9019440ca104502328099402c94014840e411710478501424261043048a82204108606130143)]),(83877252081157,[(16,0xd0016400704054806a10550422410b110b8810c28321217050b8245411020257012a)]),(54705823286536,[(15,0x7002320058207a2055081e5001210b9015c481e221510228500420920a0b0421)]),(71151169641354,[(12,0xd001e041b010541069401ca00a405710848821420ae0a0d0122)]),(10486892759566,[(2,0x3010f0a0a)]),(73462028026388,[(12,0xd005e0806880140849011c4822210910288504c240608830125)]),(45821435324821,[(7,0x5201e820d40209014c480621170422)]),(111923328296343,[(3,0x6020a840f1082)]),(44724656384284,[(3,0x5020e2215050b)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(4592212435457,[(21,0x1900cc2056080f020f480ca2035042e808528019040c80b2221710848821440a61217082582854110a0855014b)]),(62139103019523,[(23,0x7000340159000c4006082b01154402a08250116804b280990824822a405111048826440aa1215050482414110a06170141)]),(39797571359748,[(20,0xc8036201b08078109a081d02328087402c94014840e411710478501424261043048a82204108606130143)]),(48692879468037,[(20,0xd0016400704054806a08450122805120858885c420e209510218603428321415050b824540c2e0257012a)]),(40738227598349,[(10,0x380178801c201d201a50112102901144222140f012c)]),(19832598792846,[(8,0xd001d1006810f102c8502c2412104f042b)]),(3932760122896,[(11,0x7001b040d808aa040c80aa22150c098506420a602950127)]),(11648858669588,[(6,0x3011944008811c240608830125)]),(29534382664085,[(5,0x18084a403c8426180f0422)]),(106996899750041,[(2,0x3020f0c0a)]),(106296234486044,[(4,0xe0005020e0a17042b)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 832, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 832, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 832, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN12.H4 := by
  intro m hm
  change m ∈ ([3328, 2240, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3328
  · exact verified2240
  · exact verified1312

end E19InsideTwelveTwoGroup4de9902cc63cN16

private theorem E19InsideTwelveTwoGroup4de9902cc63cN12.checked : E19InsideTwelveTwoGroup4de9902cc63cN11.H1 := E19InsideTwelveTwoGroup4de9902cc63cN12.main E19InsideTwelveTwoGroup4de9902cc63cN13.checked E19InsideTwelveTwoGroup4de9902cc63cN14.checked E19InsideTwelveTwoGroup4de9902cc63cN15.checked E19InsideTwelveTwoGroup4de9902cc63cN16.checked

namespace E19InsideTwelveTwoGroup4de9902cc63cN17

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1296 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 383,
skip 383,
skip 1567,
finish [(21443308672386,[(20,0xe004e80334011840cc0465102a84134089a024500a6600914088901c411a1815090b84144112a06110120)]),(61581704205316,[(19,0x6801b08078109a10450232808b4043a0164c02e4207208b8904424261043048a8210c0c26028b0143)]),(103648592963077,[(13,0x1a002c800e040a900d420aa0144c016410b102184134142e09150129)]),(59123778617608,[(17,0x1c008a200d021a808d402694004902e4215202b884144092120b05018241c1086060f014a)]),(31190643448842,[(7,0x6020a500314048213c0c1a028d0122)]),(41287983412237,[(8,0xa4035081a480521029011442260615012c)]),(107426159320209,[(9,0x1808a92044821621190c0684124141a08970142)]),(102040690852755,[(4,0xe0025202a41030144)]),(46061411740053,[(8,0xa403d101a421320839014c4096088d0422)])] [(0,[(21,0x0)]),(0,[(23,0x860000000000000000000000000000000000000000000000000000000000000)]),(0,[(24,0x860000000000000000000000000000000000000000000860000000000000000000)]),(0,[(17,0x860000000000000000000000000000000860000860000)]),(0,[(19,0x860860860860860860000000000860860000000000860860000000000)]),(0,[(17,0x860000000000000000000000000000860860000000000)]),(0,[(18,0x860000000000000000000000000000000860000860000000)]),(0,[(18,0x860860000000000000000000000000000000860860000860)]),(0,[(19,0x860860860000000000000000000000000000860860000860000)]),(2144,[]),(0,[(14,0x860000860000000000000000000000000000)]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(0,[(10,0x860860860860000000000000000)]),(0,[(9,0x860860860000000000000000)]),(0,[(10,0x860860860000000000000000000)]),(0,[(9,0x860860860860860000000000000)]),(2144,[]),(2144,[]),(0,[(5,0x860860860860860)]),(0,[(5,0x860860860860860)]),(0,[(4,0x860860860860)]),(0,[(5,0x860860860860860)]),(0,[(4,0x860860860860)]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[])],
finish [(47831587902850,[(22,0x38013a00cd0046080f0105440aa104d022680914029980245022240710468505c2402105105008223c108606110120)]),(26397300134916,[(21,0x1a006c803e081b0213480ca2065082281194045a0164c01e411712088821c280a1213082182454108606130143)]),(103442975593989,[(13,0x1a005c800d201a841540489042c40861419050482424110206170129)]),(103084376851720,[(19,0x7001b20058207a40351006808d280090854822a4057120788454408a140108248280c120e08430307)]),(57579056733194,[(14,0x3800ba003c084e020a5003140488424410a2049082b8223c0c1a028d0122)]),(58878025871885,[(13,0x18108c0445081a81094048a0144a00a420520228a04c40a608910148)]),(48462978670096,[(16,0xe0036401b040d808aa405508328103404b92024821228050a0c8414c0c2a02950127)]),(14077613147027,[(4,0x9011c411a20470902)]),(62203240670618,[(5,0x18084a4045009e2109090b)]),(102447277486632,[(4,0xa014c901a20971029)]),(28051551494441,[(7,0x60426480f210889024422e20890902)]),(85268324813739,[(2,0x2840d1089)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1567,
finish [(67073041382786,[(21,0x1c009d006680230815808ca104d0226808f4029980245022208d102186054282e1217082882454111e06110120)]),(87969983271940,[(21,0x1a006c4036100f02134208a046501168087402c9805c840e411710478501424261043048a8210c0c26028b0143)]),(50666417460741,[(16,0xd0056200b08094806a10550122805120858841c4086180d0a0c82824121206170129)]),(6327353836808,[(17,0x1c006c082d201a8803404698054a0024215208a9015c422a20450a0a8280c120e08430305)]),(31190645545866,[(14,0x3800b8106c0415101e840b4085a012ca006280910428603c0c1a028d0122)]),(11134988295435,[(19,0x7000f10098407c081510028407404392004842a4111108c88214409a1805090a841341102060b014b)]),(88828751876108,[(18,0x3100b4805a1035022a810d4026940449022411120238a004410a18010a0582834111a028d0123)]),(92415278723341,[(7,0x6100f0111480694014900a4205202c)]),(39677901578384,[(5,0x1808a9083c500a10530502)]),(76639834261777,[(2,0x301150424)]),(38818753905555,[(2,0x240470902)]),(18304138223771,[(2,0x340194403)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(53720151802368,[(17,0x1c009c4056082b01154806a024d00ae601128068903c422e121704858222c0c1202870123)]),(35193425138692,[(31,0x7000f400da003c4036081b02138103c0455100e8411408ca022d010e8059300b9201c840e4117120888454411e140509098410c140e091504438210c0c26028b0143)]),(59462510482949,[(14,0x3400b8802a40351022841540489042c4086141905048242410a606170129)]),(59103911970056,[(17,0x1c008c4006081e900d4401a0234a0024215202b8903c422a20450a008280c120e08430307)]),(13598593719178,[(14,0x3800ba003c0836020a6007280188424410a20490c0781834051a024d0122)]),(97624844898316,[(16,0xc10652016840d4086a0235009a5011240890444808e2405104286004111a028d0123)]),(79805949313436,[(9,0x1810ac0415020e4811202188114241e1205044b)]),(110027681043229,[(4,0xe00160416900f240b)]),(91927501594659,[(3,0x484021817044b)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1599,
finish [(88121502374657,[(20,0xc8026080e900d4406a1035021a808528019206482024053140a8901c421220490a058482c20960855014b)]),(47831587902850,[(24,0xe004e20230407808cc0445102a84134089a024500a6600928089044480a22811120388234302a1417090b84144111e06110120)]),(30596913529347,[(20,0xe000640331001820bc04550116804b30099404c821a4051140c8843441062055090a82414110a06170141)]),(35193425138692,[(19,0x70033100d8403a10450232808b402c9805c822e404312088823c280a1213082182454108606130145)]),(33074256582149,[(14,0x320038802a1055020e809140289802c821620430c0685064141209090129)]),(72268516575495,[(9,0x1c004c0435200a805330049202c409e090b0124)]),(59103911969160,[(12,0xe0046081f011548069400480aa240f108a88254140608430307)]),(53335142143116,[(7,0x62016900b2408882143002088d0147)]),(6103588778253,[(6,0x30807480694014422620530128)]),(107426159320209,[(6,0x24811108c8603420920a0d0302)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1743,
skip 1695,
finish [(31888669293954,[(23,0x700271011840ac0466022284134089a023d00a6501120829014450222105104686054282e1217082882454111e06110120)]),(93244034687749,[(16,0xc1066040a900d420aa024500a2410b120c8810c301a140d08298285c122a0617012a)]),(6327352788232,[(17,0x1c006c103d201a8803404690854820e4057120788454408a140109058280c120e08430307)]),(20624739667209,[(21,0x1c007c403e1007040f8087a4015082a811128069202c842a411520258905442221815090c8210c0c2a02990124)]),(48782965808010,[(13,0x1820ac0836020a880f28018a0244212208510248243c0c1a028d0122)]),(53648673673228,[(13,0x18805c106520168095402692044808e28011202882142816088f0147)]),(32491890390029,[(9,0x18801a2045081a8109240290814412620530508)]),(4476075399312,[(6,0x3011521048a01420a60a050147)]),(85435927283985,[(4,0x9405c902210490506)]),(42104330789271,[(2,0x280512101)]),(4697931686303,[(7,0x60426810121099010c411618070428)]),(36877634765218,[(4,0xc2036043220510446)]),(39967666282788,[(6,0x3020744009203c842a10490440)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1607,
skip 1743,
skip 1743,
skip 1703]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1296 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 1296] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 1296]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 548, 1296]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 548, 1296] tree1296 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN11.H2 := by
  intro m hm
  change m ∈ ([1296] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1296

end E19InsideTwelveTwoGroup4de9902cc63cN17

namespace E19InsideTwelveTwoGroup4de9902cc63cN18

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 111,
skip 111,
skip 111,
skip 1695,
finish [(3485551927680,[(28,0xa404cc02340110c06a803c301a80930c0698044301a42110c068881c301b4011090ba803c242e8093090b98044242e4111090bd0044209aa00f0826a024c209a6011082690844209a411108268881c209a21170826a404c0c0e80930303980440c0e21170303881040c0e180d0303841340c0e090b0303)]),(57780892219394,[(19,0x340111046c405c411a90131046d0044282e88150a0ba0244282e60090a0b90804282e208d0a0ba205420a2820108288a05420a2208d082898024142a208d050a8505c142a1051050a8a0440c02208d0300)]),(18158252032515,[(15,0x25013104c8a014242a2119090a88264242a5013030bd004c050710010141a20540506804b01419804c0506501301419043405062805014188464050620550141)]),(5504867931140,[(10,0xa801c280a41170a02a1044242684110821a4014048e809901239805c048e208f012385014048e09150123)]),(55613520028677,[(2,0x8885c28322803012a)]),(17893029675784,[(1,0x250010505)]),(5712663546505,[(6,0x9202c24330803014aa4014052a480b014a90124052a1815014c)]),(19645773454218,[(5,0x220850c07a102c051a090f01469400c048a180f0122)]),(35874003064843,[(2,0xa201c24122119012a)]),(76184369213452,[(3,0x221050a0592044209a088d0123)]),(85336709479055,[(1,0x214030144)]),(66186137718928,[(2,0xa802c051e10530147)]),(90263873012372,[(1,0x2a003280b)])] [(0,[(19,0x19c19c19c19c00019c19c00000000019c19c000000000000000000000)]),(0,[(21,0x70)]),(0,[(22,0x19c19c19c19c00019c00019c00000019c19c19c000000000000000000000070070)]),(112,[]),(112,[]),(112,[]),(0,[(16,0x7019c19c0700700700700000000700701ec0001ec000000)]),(0,[(16,0x19c19c000000000000000000000000000000000000000)]),(0,[(15,0x19c00000000000019c0000000000700000000001ec)]),(0,[(18,0x19c19c00000019c00019c0000700000000701ec0000000001ec)]),(0,[(15,0x19c00019c19c00019c0000000700700001ec0001ec)]),(492,[]),(0,[(14,0x19c19c00019c19c19c070000070070070070)]),(492,[]),(492,[]),(492,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(8,0x7019c000070070070070070)]),(0,[(9,0x19c19c19c000070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(412,[]),(412,[]),(112,[]),(412,[]),(112,[])],
finish [(70556390367616,[(48,0xc0414301aa00f0c06a024c301a80570c0698044301a41110c068881c301a21170c06c0414242ea00f090ba024c242e6011090b90444242f40170485c40341216a00f0485a4034121680930485a015c121660110485940341216220704858485c121740170303c40340c0f01050303a803c0c0e900d0303a024c0c0e80570303980440c0e500d0303904440c0e21170303860340c0e090b0303d005c0507100d0141c04140506a00f0141a4034050680570141980440506500d014190444050621170141860340506090b0141),(37,0x340175007c4035401f01055007d005d201b01054806d005d0127100d4049c04150127100d402bc041500af100d3008c0414c022900d3008a024cc02280573008c0414a01aa00f2806a024ca01a80572806c40348222a00f2088a4034822280932088a015c822340171103c4034440f01051103a4034440e80931103a015c440e500d110390444440f100d108ba4034422e8093108b94034422f40170c06)]),(49534533864834,[(48,0xa8034208688150821a104c208681130821a0244208660090821908242086281108218823420874009050ac0464142aa00d050aa104c142a8113050aa0244142a8043050a98024142a208d050a8810c142a1417050a8410c142b08190300a20540c02811303008a0440c02208d03008810c0c0210430300c2064050288150140a104c0502811301408a0440502204301408505c050210430140d0024048308190120c04640482a00d0120a2054048284130120a044c0482809101209802404822811012088234048214170120),(48,0xa104cc01281133004c2064841301192104a8034841288152104a104c841281132104a0244841280432104d0024502301191408a104c502281131408a010c502242091408d0024411b08191046c0464411a88151046a104c411a81131046a010c411a42091046d0024408708191021c0464408688151021a104c408681131021a0244408642091021d0024282f08190a0bc0464282ea00d0a0ba2054282e81130a0ba0244282e80430a0b98024282e42090a0b8a044282e208d0a0b8810c282f40090821c2064208701190821),(13,0x308195006d0025102b0119440ad0025082708194209c0465082740094089c2065022708194048d0025008708194021c2064c01288153004)]),(23201685085188,[(34,0xc201c822e8411208b9045c411f400d0909c201c242684110909a04642426805909098823c242641170821a1044122a208f048a8410c122b400d0440a801c110284110440a04641102805904409803c1102411704408484c110210430440d00341086a0070421a1044108681190421a022c1086600f04219045c1086208f04218484c1086088103098210c0c2608430145)]),(29259734754053,[(24,0xc2025201b1005420ac2024442e8415110bc4014412a900d104ac40144086900d10219042c408684150c0688254301a20430c069042c281a22170a06c4014142e900d050b9042c142e2043048a85034122b10050129a403404a6410b01298603404a609150129)]),(61990138380680,[(23,0x288032800a4034842e8803208ac045480aea005202aa403480aa8803202aa023480aa8803110a9015c442a500110229015c282a500105019015414064217048390154120f01150421a40341086500104219085c10862215042185054108640550305)]),(107606703676298,[(7,0x2840b2801a042ca00650031404a042c441a50031042a042c301e50030122)]),(97447778033931,[(30,0xc4025020b10092400c04449002a0052400a4024900284052400a0414900280872400c4024840a48011102c203c420a8405108c92004420a421510829200440b242050c0092004242a2105090a88164242b10090440c04441102900904409081411022205044088414110220590440c4024108221050420920040c0a4801014a)]),(14611718017036,[(20,0xc402c808e81152023c402c5002900b1400a02545002411114009011c5002481110429011c410a40470c00920442816404709068a004241a481108268885c209a404704478502c111e4047014692044048e088f0123)]),(5553872286733,[(10,0xc400d102308072808c201c808a840d2022d001442228811108990114422221110a078844c14222111012c)]),(96798560553486,[(2,0xa200c24125001044b)]),(71592814197391,[(1,0x280572401)]),(97667993848593,[(1,0x221170824)]),(57497494626711,[(1,0x28051108b)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 111,
skip 1703]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 2336] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 548, 2336] tree2336 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN11.H3 := by
  intro m hm
  change m ∈ ([2336] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2336

end E19InsideTwelveTwoGroup4de9902cc63cN18

namespace E19InsideTwelveTwoGroup4de9902cc63cN19

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 383,
skip 111,
skip 383,
skip 1567,
skip 1671,
skip 1673,
skip 1567,
skip 1567,
skip 1843,
skip 1901,
skip 111,
skip 111,
skip 111,
skip 1695,
skip 1803,
skip 111,
skip 111,
skip 111,
skip 111,
skip 111]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 1284] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 548, 1284] tree1284 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 387,
skip 479,
skip 479,
skip 1599,
skip 1776,
skip 111,
skip 1663,
skip 1607,
skip 2143,
skip 487,
skip 1671]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 2208] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 548, 2208] tree2208 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2688 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 111,
skip 111,
skip 111,
skip 111,
skip 1407]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2688 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 2688] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 548, 2688] tree2688 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2816 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 111,
skip 111,
skip 111,
skip 111,
skip 1411]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2816 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 2816] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 548, 2816] tree2816 (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch []

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 3328] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 548, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN11.H4 := by
  intro m hm
  change m ∈ ([1284, 2208, 2688, 2816, 3328] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact verified1284
  · exact verified2208
  · exact verified2688
  · exact verified2816
  · exact verified3328

end E19InsideTwelveTwoGroup4de9902cc63cN19

private theorem E19InsideTwelveTwoGroup4de9902cc63cN11.checked : E19InsideTwelveTwoGroup4de9902cc63cN0.H3 := E19InsideTwelveTwoGroup4de9902cc63cN11.main E19InsideTwelveTwoGroup4de9902cc63cN12.checked E19InsideTwelveTwoGroup4de9902cc63cN17.checked E19InsideTwelveTwoGroup4de9902cc63cN18.checked E19InsideTwelveTwoGroup4de9902cc63cN19.checked

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup4de9902cc63cN20

private def H1 : Prop := ∀ m ∈ [784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H2 : Prop := ∀ m ∈ [1288], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

private def H3 : Prop := ∀ m ∈ [2240], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 548] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([784, 1288, 2240] : List Nat).all (fun m => (([784] : List Nat).contains m || (([1288] : List Nat).contains m || ([2240] : List Nat).contains m))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → E19InsideTwelveTwoGroup4de9902cc63cN0.H4 := by
  intro h1 h2 h3
  intro m hm
  change m ∈ ([784, 1288, 2240] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr

end E19InsideTwelveTwoGroup4de9902cc63cN20

/- Split the inside-star certificates by the next low mask. -/

namespace E19InsideTwelveTwoGroup4de9902cc63cN21

private def H1 : Prop := ∀ m ∈ [1344, 1288, 1312], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 784] ++ [m])

private def H2 : Prop := ∀ m ∈ [2240, 3328, 1216, 2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 784] ++ [m])

private def H3 : Prop := ∀ m ∈ [2368, 1168, 2336], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 784] ++ [m])

private def H4 : Prop := ∀ m ∈ [3088, 1282, 1284], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 ([42, 140, 548, 784] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([1168, 1216, 1282, 1284, 1288, 1312, 1344, 2208, 2240, 2336, 2368, 3088, 3328] : List Nat).all (fun m => (([1344, 1288, 1312] : List Nat).contains m || (([2240, 3328, 1216, 2208] : List Nat).contains m || (([2368, 1168, 2336] : List Nat).contains m || ([3088, 1282, 1284] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
private theorem main : H1 → H2 → H3 → H4 → E19InsideTwelveTwoGroup4de9902cc63cN20.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([784] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 0 [42, 140, 548, 784] [1168, 1216, 1282, 1284, 1288, 1312, 1344, 2208, 2240, 2336, 2368, 3088, 3328] [8, 8, 112, 112, 112, 112, 112, 112, 0, 112, 0, 0, 0, 0, 0, 0, 384, 384, 384, 1568, 0, 0, 1568, 0, 0, 1600, 1744, 1696, 1608, 0, 1744, 1744, 1704, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end E19InsideTwelveTwoGroup4de9902cc63cN21

namespace E19InsideTwelveTwoGroup4de9902cc63cN22

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1344 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(23283826203137,[(19,0x6403308158203c083d2032821740469400c9032410312038840440a612170825821540c320297012c)]),(65231462696323,[(21,0x1c000d0006200308158104c0455022a808b40259401c80a22417104188154240e0a090482822140c2e02830124)]),(22304600401413,[(21,0x1a002c800e080b02054806a1065082a809140289403482162419104a8810c301a141909068285c122a0617012a)]),(91548764799240,[(16,0xe0036802b040f808aa0134902e4107202a884144092140105058210c0c1e0295012a)]),(99390253052173,[(16,0xc400e100f04178088a4035081a82114084920144226209310298600c280608910428)]),(45671256263182,[(6,0x320198805a043c821e104f0442)]),(22763764506897,[(11,0x6802b2017808aa103d042e810f24088603420920a0d0143)]),(66925038240659,[(8,0xe002640168409410c9011c411a10470484)]),(106871180273047,[(4,0xa404d041e40430442)]),(32779864711321,[(2,0x3800b0c0a)]),(23765216035100,[(2,0x240430c07)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1344 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1344] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1344]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 1344]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 1344] tree1344 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1288 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(65216396757507,[(18,0x31007820bc0806022a88054104a020d0096500720288a064482e208310288481c120a0885030b)]),(72027055232004,[(22,0x3200d8806c201e081b02138086a401d100280994043a0164a00a411714008823c280a1213082282804122a08430309)]),(45393673659909,[(21,0x1a005c800e080a900d420ca10550422809140289403450062419104a85064241a104d050b824540c2e0257012a)]),(19397484009735,[(21,0x1c004d005e40330411808ca080d0126805328029202c809e24111027850142406090b0484818440502024f0124)]),(76167815987464,[(9,0x1c006a4035041a4107202b8903c40920a0b0421)]),(56855394603914,[(12,0xe002e800f020d8082a203c820e2809120a882144092180f0122)]),(2861980228238,[(11,0x6403310078407a080c821e241910298502c209e08850124)]),(106696294948368,[(11,0x7001b40098809c2015202a8805202a8a02c20a608850147)]),(13967671472401,[(15,0x6802b20178209c0455081e82174043920448216180d08248225c109206050143)]),(30022661407635,[(5,0x18804c202d081e40471024)]),(111669824168089,[(4,0xc083d201648111044)]),(108189287463327,[(5,0x18109a102500aa40430c03)]),(2592592435492,[(2,0x310072400)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1312 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72204042691073,[(19,0x6403308158203c083d2032880d410ba0215009a5003240a9040c42022053090b8412c142a0895014b)]),(67636661158403,[(21,0x1c000d005640031001820ac0455100a82094045a012ca00e411520288a064421a2083102a8481c120a08850141)]),(26601478853636,[(19,0x6401f08078109a200502328099402c94014822e404710478501424261043048a82204108606130123)]),(45394344584709,[(17,0x1a005c800e080a900d4108a024500a2410b1083882544086180d0a0a8285c122a0617012a)]),(102534621005064,[(13,0x1c006c103d201a820d40839205c80ae2107102285004141608430307)]),(20382354901646,[(8,0xd001e101e810f0a058413c10ae02890129)]),(1149621216784,[(13,0x1c006c404e100b0115480aa040c9012405514058506420a606150127)]),(31526436773009,[(4,0xc08150216180d0142)]),(67735982578194,[(4,0xc403c902220830425)]),(46027057074581,[(5,0x18104c0425201e28050422)]),(50796062057879,[(3,0x6020a20510303)]),(14912800923801,[(3,0x7001701050c0a)]),(102521175555482,[(3,0x6200301090509)]),(6173029990684,[(2,0x240430c07)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1312 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1312] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1312]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 1312]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 1312] tree1312 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN21.H1 := by
  intro m hm
  change m ∈ ([1344, 1288, 1312] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified1344
  · exact verified1288
  · exact verified1312

end E19InsideTwelveTwoGroup4de9902cc63cN22

namespace E19InsideTwelveTwoGroup4de9902cc63cN23

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2386711396864,[(15,0x700274017820ac0455401e90134049a015c8082240f108b8485c121602870120)]),(32079919225345,[(19,0x64033040f8107c04052032880d40429400c9032410312038840440a612170825821540c320297012c)]),(50372990474755,[(20,0xc105e0403010d5005a20150412808b40259401c821a4051140c8820c40aa1407090a84144120a08850141)]),(26603492119556,[(19,0x6401f02135003a406508228119402c94014822e241110478501424261043048a82204108606130143)]),(98082319541765,[(15,0x680172003420aa084500a24053102185064241a104d04408214c0c2e0257012a)]),(102534619989256,[(17,0x1c006c8016081ea0054806a0835011a500120839015c481e20450a0084124141608430307)]),(11586404387342,[(5,0x1a0038a064411e060f0129)]),(36505791800848,[(10,0x38017808aa405508328103202a8a02c141e08850127)]),(84336415662353,[(9,0x1a00ac805d081e8217408792044141a06050124)]),(32551607867922,[(11,0x5202684134100a014c9022210b10418503c28160a01044b)]),(41301079990425,[(4,0xe002d401248111044)]),(50222214512924,[(2,0x304134083)]),(74632645542434,[(2,0x3400b4400)]),(61957898772772,[(2,0x340091089)]),(58423651771564,[(2,0x281011022)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 2240] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 2240]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 2240]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 2240] tree2240 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3328 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(21251031138819,[(19,0x680031001820bc0455102a82094045a012ca00e4053140c8905c41062055090382414110a06170141)]),(17807397524484,[(24,0xc4036100f0213808aa200508228207408ca0265010e805928029045c4822211510478501424261043048a82204108606130143)]),(45415257383685,[(22,0x340158802c1065201a8419420aa0845020e8091402894034820e2419104a8810c301a140d050b824540c2e0257012a)]),(40961969063176,[(8,0xc103d201a8815202b8811428020a0b0421)]),(76019101863177,[(14,0x308038207c083d082a8205408a9202c809624130c0a8504c24321049014c)]),(9122747756556,[(22,0x340098805c10660212900b4406a0455011a804d24089011c501a21051042881343002140b082682234109a028f0123)]),(73229913857294,[(8,0xc203e0412841520878a06440a6104f0124)]),(106180898871440,[(6,0x308058107c0455202a10530502)]),(31560930729105,[(4,0x9204442320a0d0302)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3328 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 3328] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 3328]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 3328]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 3328] tree3328 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1216 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(72197061267969,[(24,0xc8066102b04078107a802508328219408ca021500b25003240a9040c5012240910808814c283212170825822540c320297012c)]),(79380050252804,[(14,0x3200f8403c084d08228119402c94014411e140509038410c122a06130143)]),(18917482341893,[(14,0x3400b9001a105504224053102185064241a104d050b824540c2e0257012a)]),(28287950274823,[(11,0x700134017202b8a05448222115102a85014240602810127)]),(111092189923854,[(9,0x1a003c402e080e810f120c8823c40a6060f0129)]),(9945714107920,[(10,0x31013808a94024501624190a0c8414c141e02950127)]),(22763764506897,[(5,0x1c00ac0454209206050143)]),(49332868973459,[(2,0x310151088)]),(28434841768341,[(2,0x30109090c)]),(41527368923670,[(2,0x310175007)]),(59595566224791,[(3,0x5401e21170504)]),(67689359155353,[(4,0xe002e020aa0091044)]),(94259788666266,[(5,0x18084a0844412a204b0502)])] [(0,[(21,0x0)]),(0,[(23,0x70)]),(0,[(22,0x70070)]),(112,[]),(112,[]),(112,[]),(0,[(20,0x70070000000070000000070070070070000070070000000000000000000)]),(0,[(18,0x0)]),(0,[(19,0x70000000000000000)]),(0,[(18,0x70000070000000000000)]),(0,[(14,0x70070)]),(0,[(15,0x70000070070070)]),(0,[(13,0x70070000070070)]),(0,[(14,0x70070000070070070)]),(0,[(14,0x70000070070070000070070)]),(112,[]),(112,[]),(112,[]),(0,[(12,0x70000070070000000000070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(6,0x70000070070000000)]),(0,[]),(0,[]),(112,[]),(112,[]),(0,[]),(0,[]),(112,[]),(112,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1216 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1216] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1216]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 1216]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 1216] tree1216 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2208 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(107939827663232,[(16,0xe004e802f080b808aa803d20268093402b90104481e21170c058485c121606070120)]),(5691640158721,[(17,0x1840ac083d2032880d40429400c9032410312038840440a612170825821540c2e0297012c)]),(38843183629699,[(16,0xe00068003010d4402a012ca00e4051140c8820c40aa12070482822140c2e02830124)]),(61787864208388,[(14,0x340178109a801d08228119402c9045c240e1043048a82204108606130143)]),(98136542979589,[(14,0x3400b9001a4035082a82114028940348216405310218285c122a0257012a)]),(93757854351624,[(5,0x1c006a0834902e41070421)]),(84253722516747,[(4,0xa101d042a48010440)]),(55631293749774,[(3,0x7000682030827)]),(110724694728977,[(10,0x301154087a021c9022180d082482834109202870124)]),(46061411740053,[(4,0xa041c80a621170502)]),(41301079990425,[(2,0x2a0090147)]),(14378804995482,[(3,0x70002a00b0509)]),(85952303473055,[(2,0x281011025)]),(36841198596393,[(2,0x280432407)])] [(0,[(21,0x0)]),(0,[(23,0x860000000000000000000000000000000000000000000000000000000000000)]),(0,[(24,0x860000000000000000000000000000000000000000000860000000000000000000)]),(0,[(17,0x860000000000000000000000000000000860000860000)]),(0,[(19,0x860860860860860860860000000000000860000000860860000000000)]),(0,[(17,0x860000000000000000000000000000860860000000000)]),(0,[(18,0x860000000000000000000000000000000860000860000000)]),(0,[(18,0x860860000000000000000000000000000000860860000860)]),(0,[(19,0x860860860000000000000000000000000000860860000860000)]),(2144,[]),(0,[(14,0x860000860000000000000000000000000000)]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(0,[(12,0x860860860860000000000000000000000)]),(0,[(11,0x860860860000000000000000000000)]),(0,[(11,0x860860860860860860000000000000000)]),(2144,[]),(0,[(5,0x860860860860860)]),(0,[(5,0x860860860860860)]),(0,[(4,0x860860860860)]),(0,[(4,0x860860860860)]),(0,[(5,0x860860860860860)]),(0,[(4,0x860860860860)]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[]),(2144,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2208 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 2208] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 2208]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 2208]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 2208] tree2208 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN21.H2 := by
  intro m hm
  change m ∈ ([2240, 3328, 1216, 2208] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact verified2240
  · exact verified3328
  · exact verified1216
  · exact verified2208

end E19InsideTwelveTwoGroup4de9902cc63cN23

namespace E19InsideTwelveTwoGroup4de9902cc63cN24

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2368 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(55163269202432,[(19,0x700274017880ac1056022aa00f4809a024d00ae481720208903c422e2083090b8242c112e02870120)]),(23283826203137,[(21,0x18805c101e041f0119480ca2035010a5003240c9040c480e2101104c8814c301612170825821540c320297012c)]),(38843185726083,[(14,0x38001a000c04554016900b44029401c80a22083102a8481c120a0885030b)]),(90375107810308,[(24,0xd001e200f02138103a803d400e8411408ca026500b2500524039045c4822208f0c0385014240e1043050082204108606130143)]),(82798674223877,[(17,0x1a002c1066040a900d4408a10550422410b104a8810c301a140d08298285c122a0257012a)]),(58554155107592,[(10,0x380118800a0834a0024107202b8903c28020a0b0421)]),(40834729774345,[(12,0xc103e041f0111420aa08150222480b202588444302a1413044b)]),(97083677978636,[(4,0xd0025022a21050123)]),(35818597326992,[(4,0xe005e022a10530502)]),(24512145789335,[(4,0xa1014422e0a090484)]),(105938363949348,[(2,0x281051025)]),(29700278393129,[(4,0xe0035008621170c0b)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2368 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 2368] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 2368]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 2368]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 2368] tree2368 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1168 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(111244756425217,[(15,0x6403308158203c083d101a80852801920648206240710808814c20960855014b)]),(48931096378754,[(24,0xe004e80334011880cc101e0232a00d440aa104d0226809140299041450222105104686054282e1051050a82454111e06070120)]),(109211986526723,[(20,0xe000680031001820bc0856022a88054045a012ca00e4051140c8905c410620550a0b82414110a06170141)]),(70583957230596,[(16,0xc803e100f02135003a046500b2500512088823c280a091504408210c0c26028b0143)]),(40357954893317,[(7,0x640070205420a8810c301a0a17012a)]),(76146341152008,[(8,0xe0036400aa00528009015c481e0a030421)]),(107258660336653,[(9,0x18403a103502225005202289044422620530c03)]),(20382497507854,[(7,0x6800f100b8407a8064482a08570129)]),(89275874041360,[(4,0xa1064501610530147)]),(40356000880913,[(11,0x6402f1015808aa103d021e8057240886034109206050143)]),(41347703511570,[(4,0x920444106140f012c)]),(85281544999065,[(5,0x1c002a8024a00648110120)]),(94274804583834,[(2,0x301091025)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(12,0x0)]),(0,[(7,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1168 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1168] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1168]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 1168]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 1168] tree1168 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2336 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(2386711396736,[(15,0x7002740178806c0455401e90134049a015c808221170c068485c121606070120)]),(111244756425217,[(16,0xc2056041e90194406a0214a006481920818840440a612170825821540c2e0297012c)]),(12111307179395,[(21,0x1c000d0056200308058104c0455100a808b40259401c822a405114028826440aa12070482822140c2e02830124)]),(88176143275012,[(21,0x1a00bc201e0426a0195003a200508228119404ca0164a00a4117104785014240e1043048a82204108606130143)]),(45415282549509,[(19,0x6802b10058404a4035082a82114048a0144a01a410b1083882544086180d0a068285c122a0257012a)]),(5777596777736,[(8,0xe0035400a900d41069205c80ae14150421)]),(58426915818761,[(12,0xc083e022284154102a04449016404b0c0a8504c20920843014c)]),(13883770510603,[(8,0xc402520128215240088464410a08810420)]),(88287584956428,[(4,0xc402d022a48110123)]),(94614276813069,[(7,0x60222900d4206a0844500e20530a07)]),(106770743757455,[(2,0x280572401)]),(35829661212816,[(8,0xc045540168103202a8a014409610530502)]),(40433661608851,[(2,0x380190823)]),(84747552318874,[(2,0x380010509)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2336 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 2336] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 2336]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 2336]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 2336] tree2336 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN21.H3 := by
  intro m hm
  change m ∈ ([2368, 1168, 2336] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified2368
  · exact verified1168
  · exact verified2336

end E19InsideTwelveTwoGroup4de9902cc63cN24

namespace E19InsideTwelveTwoGroup4de9902cc63cN25

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree3088 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(17704185666564,[(21,0x1a006c803e100f040d5003a2005082281194045a0164a00a411712088823c24261043048a82204108606130145)]),(31561836701189,[(18,0x340059001a4035082a809140289041c412a20430c0685064241a104d050b824540c2e0257012a)]),(101865417971979,[(19,0x6401f080f8088a4025100e84074082a021c90022405104b88134300212090826822041082060b012a)]),(18159358948492,[(22,0x340098805c10660212a00d4805a0455012a481120899011c480a21051042860042816104d0500822341082028f0123)]),(99618201312526,[(13,0x1a000c401e101e84154081a020c821a2819102985054209e060f0124)]),(31559857527057,[(13,0x18801c2036022a880d4207a015ca02e4811108c8480c141a06050124)]),(111317234814362,[(6,0x308018200a802ca02e204b0142)]),(101592217690527,[(8,0xc80660202841540289403c808628070907)]),(74261164327842,[(5,0x1880cc2034809609050303)]),(79550084882724,[(3,0x5100240490a04)]),(83821264246054,[(4,0xc10352002280f0144)])] [(0,[(23,0x0)]),(0,[(25,0x0)]),(0,[(24,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(20,0x0)]),(0,[(16,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified3088 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 3088] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 3088]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 3088]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 3088] tree3088 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1282 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(32079919225345,[(20,0xc8066102b04078107a4065101a821740429400c90324103202189024420212170825821540c320297012c)]),(27599731596292,[(19,0x6801b200f8403c103604268411408aa0264822e280112088822c24261043050082454110208430309)]),(110539592445318,[(23,0x68003200b8206c044d0812820940449404490164119140a8840c411e18150a068485c20960a17048a82254108a060d0147)]),(102535022871304,[(17,0x1c008c8016022a9001440aa0434a002410712078824c2802120b08208282c120e08430307)]),(74610703932170,[(7,0x7001740078082a203c501221090122)]),(66661667676555,[(12,0xd000e4033020f4804a101d020e4801104b8601411020295012a)]),(36327550770704,[(17,0x1c006c404e100b0115480aa106502068097202a8a02c483214190507822140c2a028f0127)]),(10033951952148,[(4,0xc0866021240470a0a)]),(59696424555927,[(8,0xc404d041e411720218845c121208490123)]),(3058574575768,[(4,0xc405d102624070c09)]),(76485452079257,[(3,0x7001648110c0a)]),(37006831409441,[(4,0xc4024903240431048)]),(27187349685026,[(2,0x2404b0c07)])] [(0,[(23,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1282 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1282] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1282]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 1282]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 1282] tree1282 (by decide +kernel)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree1284 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  finish [(84856477358593,[(18,0x3200f840ac101e041e90194406a085ca006481920818901c420212170825821540c320297012c)]),(81174381299075,[(20,0xe0006800310018104c0455100a804b28099043480a22819120b8843440aa12150482822140c2e02830124)]),(26603492119556,[(18,0x3200f8403c084d10028411408ca010ca00a4117120885014240e1043048a82204108606130149)]),(45394344584709,[(22,0x3400b9001c1015201a8419420aa084500a2500d20858a024483220430c0685064241a0a17048a822240c2e0297012a)]),(31374755244806,[(17,0x1a000c085e022684094104a04650092480b140a8840c302a140d090b8412c142e08450306)]),(102541062668552,[(10,0x3800d8207c0455201a820b202b8812428020a0b0421)]),(5088885188107,[(6,0x380074804a041c90021801012a)]),(64362954230286,[(4,0xc402e101e2053042b)]),(53919736814736,[(6,0x308058206a1065020640551023)]),(6163331422738,[(5,0x18807a102d02164811102c)]),(45099868596501,[(2,0x380090826)]),(42104281503127,[(5,0x19005c402d041e40430504)]),(58893263413657,[(2,0x240430c0a)])] [(0,[(21,0x0)]),(0,[(25,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(21,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(7,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1284 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1284] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 0 [42, 140, 548, 784, 1284]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 0 0 [42, 140, 548, 784, 1284]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 0 0 [42, 140, 548, 784, 1284] tree1284 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN21.H4 := by
  intro m hm
  change m ∈ ([3088, 1282, 1284] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact verified3088
  · exact verified1282
  · exact verified1284

end E19InsideTwelveTwoGroup4de9902cc63cN25

private theorem E19InsideTwelveTwoGroup4de9902cc63cN21.checked : E19InsideTwelveTwoGroup4de9902cc63cN20.H1 := E19InsideTwelveTwoGroup4de9902cc63cN21.main E19InsideTwelveTwoGroup4de9902cc63cN22.checked E19InsideTwelveTwoGroup4de9902cc63cN23.checked E19InsideTwelveTwoGroup4de9902cc63cN24.checked E19InsideTwelveTwoGroup4de9902cc63cN25.checked

namespace E19InsideTwelveTwoGroup4de9902cc63cN26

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
skip 2143,
finish [(2936467210752,[(17,0x1c009d005e402f0415808aa404d0126804130089045c481e2207104b8485c0c1202870123)]),(47831599961474,[(23,0x700274019a008c101e020a9013440aa104d0122805330049010c5022240710468505c20a20a0104478210c0c22028f0120)]),(48173968099843,[(20,0xc105e0403010d4402a08250106804b30099404c8412410d20288a06441062055090a82414110a0851030b)]),(45639178981764,[(22,0x3200d8208c084d203288014208a026500b2500724039081c822e24111047850142426120708228281c108606130303)]),(99594013976069,[(15,0x6801720034806a1065082a8211140189064442e141908268245411020853012b)]),(101456584245512,[(11,0x7001b4015480694004842e4057110a8812428020a0b0483)]),(57029298836362,[(4,0x9400c4092028d0122)]),(53930223546893,[(4,0xa103440a60911014a)]),(8838424332942,[(6,0x34007240788164241602890124)]),(79938370717969,[(4,0xc042d042e48111102)]),(10779060437907,[(2,0x320092023)]),(41301079990425,[(2,0x3800b240a)]),(40742631998498,[(2,0x288011104)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(18,0x0)]),(0,[(17,0x0)]),(0,[(18,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1567,
finish [(2936467202432,[(15,0x7002740178806c0455202680934020980448422411111038825c301a12170303)]),(67073058160002,[(21,0x1c009d006680230815808ca104d011e805330049010c5022220110468810c302a1417082882854111e06110120)]),(10240815368707,[(19,0x6200f08058100c0455102a82094041a012cc026501321049043480a22819104c88144242a0885030b)]),(91474616816644,[(23,0x6802f100d8109a401d082282074043a0164c01e600728039081c822e2207104385014240e1045048a82204108606130143)]),(47367211819781,[(7,0x6200a8211208586034122a0257012a)]),(4699561230600,[(11,0x7001b0115480694004822a4055110a88124141609070421)]),(58426860997897,[(15,0x7001f08038088a4014a01a480b20258a004443220970c0a8486420920615014c)]),(30640889731978,[(4,0xc0834a006180f0122)]),(13883767104779,[(9,0x18804c081510028207404392004409a12150826)]),(44298532007948,[(8,0xa402d101a840d402692044442e140d0123)]),(57216128322062,[(3,0x6800e88030a0a)]),(30793343777423,[(2,0x220450144)]),(8923701856788,[(2,0x310150505)]),(39102762214810,[(2,0x28807014a)]),(17754382409883,[(2,0x301194403)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(18,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(55713025016320,[(20,0xe004e802f1015820ac045520268093402098044902e411712078881c41061217048b8225c0c1202870123)]),(36094406656643,[(17,0x1c000d000620030417808aa402d100a410d20288826440a212150482822140c2e02830124)]),(36843085795716,[(25,0x18806c1046042701154400a10450132805930079401c900e4207208b89044411e18070a028484c240e1045050382454108606130303)]),(55613548963333,[(15,0x6801710058082a403510228419420aa0844483222170a0684134142e0915012a)]),(57476119363848,[(13,0x1a00aa4035011a5001210b9015c80aa240f110a8812428020a0b0421)]),(102407323487497,[(8,0xe003ca01a420b20258605428260843014c)]),(13048837905290,[(7,0x6800f020d2801888344092180f0122)]),(19564342256023,[(10,0x3800b4202a083cc002420520218411411320849014c)]),(107828657787677,[(9,0x18105a403d041e4817208990104412220410c02)]),(91506522923678,[(4,0xc081ca02a1415044b)]),(45475560131360,[(6,0x38015820aa1035041a20510504)]),(2595522445861,[(2,0x2820b2800)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(21,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1599,
finish [(47831604680066,[(25,0x1c009c4046080f01198088a2055082682134048a014cc012501120889010c50222407110088234302a141708288223c0c22028f0120)]),(30581780482563,[(18,0x32019820bc0455100a82094041a012cc026501320869014450322083102884854120a0885030b)]),(38491925419012,[(24,0xe0066401f100d8403c103508228219404ca0164c01e4117202189044440e208f10438501424261207082282454108606130143)]),(29225965889029,[(15,0x6400710058082a105501228051120c8810c301a141909068285c122a0257012a)]),(72267409284231,[(13,0x1c004c8066200b04198086a10450406480b120a88154240602810124)]),(57454644527496,[(15,0x6400b040f808aa4034c02e5001208a90154481e221510228282c120e08430307)]),(3563440388874,[(4,0xc203ca00620490122)]),(11553700283532,[(10,0x3080d404aa01349022480d110b8821428160a0d0306)]),(1155786453261,[(6,0x3080748069201441160891012c)]),(106326649784593,[(4,0xe003c902210490506)]),(28373393965971,[(2,0x3080b0144)]),(20467704777621,[(5,0x18804a403c500a104d014c)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(11,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1743,
skip 1695,
finish [(98201745590787,[(18,0x310078402c0806022a88154104a020d0096501321049043480a22819104188144242a0885030b)]),(13203184194564,[(20,0xc4036100f040d8109c0435100282074043a0164a00a4207208b8823c280a1213082182454108606130143)]),(64656736035589,[(20,0xc40160832900d420ca10550422809140289405448322217104a8810c301a140d050b824540c2e0257012a)]),(4699560182024,[(17,0x1c006c103e022a900d440a9085c820e405512078882c4092140109058282c120e08430307)]),(76019047042313,[(15,0x7000b08034802940349016420b20258a004480220970c0a8486420920615014c)]),(48233209994122,[(10,0x304158106c04145012241510248603c051a024d0122)]),(9019668541452,[(17,0x1c006c402e101b04198084a2035012a804d24089044c501a22171026860042816104d0123)]),(48482317539854,[(4,0x890644412104f0442)]),(28799907543695,[(11,0x60206841741099200c842641190a018484c112208450144)]),(6675096557712,[(2,0x210530507)]),(79938370717969,[(5,0x1c007a103c209208970124)]),(54761673032595,[(4,0xc202e040a840f2023)]),(37156528464279,[(2,0x2840f1402)]),(85281545101465,[(3,0x6041e900b2408)]),(48792222718241,[(2,0x290150448)]),(46240587973666,[(2,0x304070446)])] [(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(20,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(16,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(15,0x0)]),(0,[(16,0x0)]),(0,[(14,0x0)]),(0,[(15,0x0)]),(0,[(14,0x0)]),(0,[(11,0x0)]),(0,[(11,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(10,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
finish [(43983297199490,[(20,0xd0026080f0119440aa101d011e805330049082450222407104686054282e1051050a82454111e06110120)]),(62482717180419,[(21,0x1a000c4006082f01154402a022d00966013280990824821a4053140c8886441322051090a82414110a06170141)]),(21002659208196,[(22,0x3400d9007c4036100f040d4803a10450116805940239803c822e241110478811c24261047048a82204108606130145)]),(29225244632581,[(12,0xc800e200b01054806a1054820e2803110b85064209a0a170129)]),(109805856969610,[(8,0x9400c820e2415110688124301e02810122)]),(101845955617035,[(17,0x1900cc203e022290094400a021c90024205120288134300a12150826821040c160295012a)]),(1155828396301,[(15,0x6402710038403a4035081a805128029201480b22411110a8822c40a60a110428)]),(6151116725518,[(5,0x1840788164282a08570144)]),(53550091651345,[(2,0x304132408)]),(54761673032595,[(2,0x240470a04)]),(47397280744611,[(2,0x240410c0b)]),(32998814335273,[(2,0x2480f0a02)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(17,0x0)]),(0,[(19,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(16,0x0)]),(0,[(17,0x0)]),(0,[(16,0x0)]),(0,[(15,0x0)]),(0,[(13,0x0)]),(0,[(14,0x0)]),(0,[(14,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(10,0x0)]),(0,[(8,0x0)]),(0,[(8,0x0)]),(0,[(9,0x0)]),(0,[(6,0x0)]),(0,[(6,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[(5,0x0)]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 1743,
skip 1743,
skip 1703]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified1288 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 1288] :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 1288]).mpr
    ((Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_spec 1 0 [42, 140, 548, 1288]).mp
      (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.mixed_path_of_bit_choice_tree 1 0 [42, 140, 548, 1288] tree1288 (by decide +kernel)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN20.H2 := by
  intro m hm
  change m ∈ ([1288] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified1288

end E19InsideTwelveTwoGroup4de9902cc63cN26

namespace E19InsideTwelveTwoGroup4de9902cc63cN27

/- Check the two-block extensions of these low-mask prefixes. -/

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private def tree2240 (α : Type) (skip : Nat → α)
    (finish : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → α)
    (branch : List α → α) : α :=
  branch [skip 387,
skip 1567,
skip 483,
skip 111,
finish [(61760339296768,[(48,0xe004c481f01051207a404c481f80131103c1054440f01051103a404c440f8013108bc1054422e9013108be004c242f0415090bc0414242ea00f090ba024c242e6011090b8903c242f80130304c04140c12a00f0304a404c0c1280930304a015c0c1260110304901040c12211703048242c0c1380130143c1054050f01050143a803c050e90130143a015c050e6011014390104050e240f01438845c050e090b0143e004c048304150120c04140482a00f0120a404c048280930120980440482240f01208845c0482090b0120),(5,0x301055007e004cc02304153008c0414c02290133008)]),(91439322149377,[(35,0x320192801c0404a00650031204a1034420250031080c101c40a701011029a406440a6840d1029a021440a650031029c8064242e840d090ba0134242e4819090b9040c242e2101090b8814c242f20190825c101c209701010825a1034209680850825980242096481908259040c2096240908258840420972019014ba1034052e5003014b92064052e4103014b8814c052e104b014b)]),(33345627587203,[(23,0x380011041c105c4107010d1041a402c410688051041e000440aa8805102aa2014242a2083090ae000420a2a00b0828a201420a220830828a20140c2e410d030b8820c0c2e2055030b841440c2e88050141a20140492410d01248820c049208850124)]),(35846068804612,[(10,0xa0864482281191208a1044411e82191047a0464411e81190902a0864208e81190823c803c0c2681190309)]),(32524500772357,[(17,0x28107110ba0844408681071021c800c283301050a0ca0844283281070a0ca0244283280510a0c9802c2832410b0a0c8885c283220430a0cc800c04aa8415012ba041c04aa1419012a)]),(53055753071110,[(16,0xa08244206a0090a068840c281a20830a06c800c142f0113050ba8024142e6003050b8840c142e2083050b85034142e104b050b9202c0c2e8119014b85034052e480b0122)]),(59103911739784,[(9,0x2a005280094004442b80110a00a2054280222150824940041416240f050588114141650010307)]),(3565545929738,[(10,0xe002c501304151404c04145012500314049400c410a2809082b8a0240c1a280901469400c048a28090122)]),(85372625854731,[(1,0x28805108c)]),(3352663798029,[(2,0xa0844502628130a07)]),(13849851894286,[(1,0x228190904)]),(44096432249362,[(1,0x290131403)]),(31749238443412,[(1,0x288011108)])] [(0,[(21,0x0)]),(0,[(23,0x70)]),(0,[(22,0x70070)]),(112,[]),(112,[]),(112,[]),(0,[(20,0x70000070000000070070070070070000000070070000000000000000000)]),(0,[(18,0x0)]),(0,[(19,0x70000000000000000)]),(0,[(18,0x70000070000000000000000)]),(0,[(12,0x70070)]),(0,[(13,0x70000070070070)]),(0,[(11,0x70070000070070)]),(0,[(13,0x70000070070000070070070)]),(0,[(12,0x70000000070070000070070070)]),(0,[(12,0x70000070070070000070070)]),(112,[]),(112,[]),(112,[]),(0,[(11,0x70000070000000070070070070070070)]),(0,[(10,0x70070070070070070)]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(112,[]),(0,[(2,0x70000)]),(0,[]),(112,[]),(0,[]),(112,[])],
skip 1665,
skip 1609,
finish [(43983297199490,[(48,0xc0414111ea00d0447a104c111e81130447a014c111e6009044790824111e240704478505c111e10510447d0024108704070421c04141086a00d0421a104c108681130421a02441086600904219082410862407042188234108614170421d00240c2301050308a80340c2288150308a044c0c2280530308980240c22208d0308824540c22088f03088210c0c2340090120c101c048301050120a8034048288150120a104c048281130120a02440482600901208a04404822407012088234048214170120824540482088f0120),(48,0xc0414282ea00d0a0ba2054282e81130a0ba0244282e80530a0b98024282e42090a0b8a044282e208d0a0bd002420a304070828c041420a2a00d0828a205420a284130828a044c20a2600908289082420a2240708288823420a34009050ac101c142b0105050aa8034142a8413050aa044c142a8091050aa014c142a6009050a8901c142a208d050a8505c142a1051050ad0024122b0407048aa8034122a8413048aa0244122a8053048a98024122a4209048a8901c122a208d048a8505c122a1051048ad0024111f04070447),(48,0xd0025082701054209d0025022704074089d0025012304074048c0415012340094029c101d00a701054029c101cc01301053004a2054c01284133004a044cc01280913004a014cc01304072104c04148412a00d2104a2054841284132104a044c841280912104a014c841340091408c101c502301051408a104c502281131408a014c502242091408d0024480f01051203a2054480e81131203a0244480e8053120390824480f40091046c101c411b01051046a2054411a84131046a044c411a8053104690824411b40090a0b),(6,0xd0025401b04075006c0415401b4009440ac101d102b0105440a)]),(19353394387972,[(48,0x9045c411f400d0909c803c2427040d0909a801c242688190909a1044242681190909a022c2426805909099803c242641170909890442426208f0909c803c2086808b08219045c2087200f048aa4064122a1213048ac803c1102901904409045c110212130440c803c1086901904219045c108612130421c803c0c2690190309a022c0c26411703098410c0c27400d0145c803c0517040d0145a801c051690190145a2064051684110145a04640516805901459803c0516411701458904405161043014582454051608430145),(20,0xd00352033200f480cc10352033200f440cc803d0823200f408cc803d0117200f402ca4064c01f200f208bc1034822ea007208ba4064822e8819208ba1044822e808b208ba0164822e901912089045c482290191047)]),(26477136487941,[(31,0x301054806d002c442f0105110ba4034442e8415110ba0244442e8051110b9041c442f400b1021c04144086900d1021a10544086809110219041c408720030a0c9041c283222170a0c8810c28330105090b8810c242f2003050ba4034142e4107050b8810c142e2217048a8810c122a221704298810c0c2f20030129a403404a641070129)]),(3352705446413,[(42,0xc804ca00b04172802c0444a00a88112802a1034a00a81092802a0244a00a80512802c804c840b20132022c105c808b01112022a2044808a840d2022a0424808a80912022a02445026500514099011450265005120890114482304171029a204440a6810910299401440a64205102990114281e500505089011414225005048890114122250050448901141122205304489401410a30111014a940140522404501488a04c0522205301488503c052250050128)]),(97348311353870,[(7,0x2410d140cc101c4412281909048a064209e2209082788824110a28190307)]),(101568226902676,[(16,0xa800ca02ea0032023c100c421288011084a023c4212501710849011c421221090a099011c240621090901884241416210904419405c0c2640470309884240c2621090123)]),(59221733288341,[(9,0x2900f2109a403c80a6900f1402a403c420e804110839084c420e210708258841c108a2107014c)]),(40751324074137,[(2,0xa1054420e50031044)]),(6700318141603,[(13,0x320032400c102c9003010f2400a802c900290152400a044c900288171101a044c4406500b11019200444064041110192004240e48010304)]),(83398375514404,[(1,0x240491048)]),(73925659610406,[(9,0x284012405a024c9016804124059202c481b400b108a9202c422a480b0a049202c0512480b012b)]),(59010125744680,[(2,0x92034412e480d0825)]),(31350083756329,[(1,0x2480f1024)])] [(0,[(21,0x0)]),(0,[(23,0x0)]),(0,[(22,0x0)]),(0,[(19,0x0)]),(0,[(21,0x0)]),(0,[(19,0x0)]),(0,[(20,0x0)]),(0,[(18,0x0)]),(0,[(19,0x0)]),(0,[(18,0x0)]),(0,[(12,0x0)]),(0,[(13,0x0)]),(0,[(11,0x0)]),(0,[(13,0x0)]),(0,[(12,0x0)]),(0,[(12,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(10,0x0)]),(0,[(9,0x0)]),(0,[(9,0x0)]),(0,[(8,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[(3,0x0)]),(0,[(4,0x0)]),(0,[(4,0x0)]),(0,[(3,0x0)]),(0,[]),(0,[]),(0,[]),(0,[])],
skip 503,
skip 1673]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private theorem verified2240 :
    Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 [42, 140, 548, 2240] :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_tree 1 [42, 140, 548, 2240] tree2240 (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 18000000 in
private theorem checked : E19InsideTwelveTwoGroup4de9902cc63cN20.H3 := by
  intro m hm
  change m ∈ ([2240] : List Nat) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact verified2240

end E19InsideTwelveTwoGroup4de9902cc63cN27

private theorem E19InsideTwelveTwoGroup4de9902cc63cN20.checked : E19InsideTwelveTwoGroup4de9902cc63cN0.H4 := E19InsideTwelveTwoGroup4de9902cc63cN20.main E19InsideTwelveTwoGroup4de9902cc63cN21.checked E19InsideTwelveTwoGroup4de9902cc63cN26.checked E19InsideTwelveTwoGroup4de9902cc63cN27.checked

private theorem E19InsideTwelveTwoGroup4de9902cc63cN0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := E19InsideTwelveTwoGroup4de9902cc63cN0.main E19InsideTwelveTwoGroup4de9902cc63cN1.checked E19InsideTwelveTwoGroup4de9902cc63cN2.checked E19InsideTwelveTwoGroup4de9902cc63cN11.checked E19InsideTwelveTwoGroup4de9902cc63cN20.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := E19InsideTwelveTwoGroup4de9902cc63cN0.checked
