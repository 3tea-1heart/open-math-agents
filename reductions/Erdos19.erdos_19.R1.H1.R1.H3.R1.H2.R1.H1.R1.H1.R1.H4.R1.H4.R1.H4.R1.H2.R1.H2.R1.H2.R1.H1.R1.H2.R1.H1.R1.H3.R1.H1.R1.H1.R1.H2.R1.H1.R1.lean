import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop := ∀ m ∈ [704, 1104, 1096, 1092, 1168, 2368, 2240, 2208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 560] ++ [m])

def H2 : Prop := ∀ m ∈ [584, 770, 1216, 1296, 1344, 1284, 2688], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 560] ++ [m])

def H3 : Prop := ∀ m ∈ [580, 578, 1184, 1312, 1288, 2816, 2336], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 560] ++ [m])

def H4 : Prop := ∀ m ∈ [776, 832, 772, 1090, 1282, 2624, 3088, 3136, 3200, 3328], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_spec 1 ([42, 140, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([578, 580, 584, 704, 770, 772, 776, 832, 1090, 1092, 1096, 1104, 1168, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2208, 2240, 2336, 2368, 2624, 2688, 2816, 3088, 3136, 3200, 3328] : List Nat).all (fun m => (([704, 1104, 1096, 1092, 1168, 2368, 2240, 2208] : List Nat).contains m || (([584, 770, 1216, 1296, 1344, 1284, 2688] : List Nat).contains m || (([580, 578, 1184, 1312, 1288, 2816, 2336] : List Nat).contains m || ([776, 832, 772, 1090, 1282, 2624, 3088, 3136, 3200, 3328] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([560] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.path_of_children 1 [42, 140, 560] [578, 580, 584, 704, 770, 772, 776, 832, 1090, 1092, 1096, 1104, 1168, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344, 2208, 2240, 2336, 2368, 2624, 2688, 2816, 3088, 3136, 3200, 3328] [0, 0, 0, 800, 0, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 0, 808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 1568, 0, 0, 1568, 1568, 0, 0, 400, 0, 0, 0, 408, 0, 504, 0, 0, 0] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
