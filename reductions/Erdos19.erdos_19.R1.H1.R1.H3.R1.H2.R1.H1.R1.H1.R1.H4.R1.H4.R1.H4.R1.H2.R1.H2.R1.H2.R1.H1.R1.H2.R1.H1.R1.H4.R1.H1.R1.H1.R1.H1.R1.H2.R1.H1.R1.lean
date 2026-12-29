import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop := ∀ m ∈ [1344, 1104, 3200, 704, 1168, 2688, 1090], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 0 1 ([42, 140, 530] ++ [m])

def H2 : Prop := ∀ m ∈ [2368, 832, 2240, 1284, 800, 1096, 672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 0 1 ([42, 140, 530] ++ [m])

def H3 : Prop := ∀ m ∈ [3136, 1216, 2816, 2336, 1184, 1288, 584, 776], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 0 1 ([42, 140, 530] ++ [m])

def H4 : Prop := ∀ m ∈ [3328, 1312, 1296, 1092, 1072, 2208, 1282], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 0 1 ([42, 140, 530] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([584, 672, 704, 776, 800, 832, 1072, 1090, 1092, 1096, 1104, 1168, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2208, 2240, 2336, 2368, 2688, 2816, 3136, 3200, 3328] : List Nat).all (fun m => (([1344, 1104, 3200, 704, 1168, 2688, 1090] : List Nat).contains m || (([2368, 832, 2240, 1284, 800, 1096, 672] : List Nat).contains m || (([3136, 1216, 2816, 2336, 1184, 1288, 584, 776] : List Nat).contains m || ([3328, 1312, 1296, 1092, 1072, 2208, 1282] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([530] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_of_low_children 0 1 [42, 140, 530] [584, 672, 704, 776, 800, 832, 1072, 1090, 1092, 1096, 1104, 1168, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2208, 2240, 2336, 2368, 2688, 2816, 3136, 3200, 3328] [112, 147, 0, 0, 0, 181, 0, 0, 0, 49, 120, 0, 0, 0, 0, 0, 264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 1568, 0, 0, 1568, 1568, 0, 0, 400, 496, 531, 0, 0, 408, 433, 504, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
