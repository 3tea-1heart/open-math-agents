import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ m ∈ [1284, 1288, 776, 1282, 1160], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 0 1 ([42, 146, 560] ++ [m])

def H2 : Prop := ∀ m ∈ [1092, 1216, 1312, 1104, 648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 0 1 ([42, 146, 560] ++ [m])

def H3 : Prop := ∀ m ∈ [772, 832, 1096, 584, 770], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 0 1 ([42, 146, 560] ++ [m])

def H4 : Prop := ∀ m ∈ [580, 1344, 704, 1296, 1184], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 0 1 ([42, 146, 560] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([580, 584, 648, 704, 770, 772, 776, 832, 1092, 1096, 1104, 1160, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344] : List Nat).all (fun m => (([1284, 1288, 776, 1282, 1160] : List Nat).contains m || (([1092, 1216, 1312, 1104, 648] : List Nat).contains m || (([772, 832, 1096, 584, 770] : List Nat).contains m || ([580, 1344, 704, 1296, 1184] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([560] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_of_low_children 0 1 [42, 146, 560] [580, 584, 648, 704, 770, 772, 776, 832, 1092, 1096, 1104, 1160, 1184, 1216, 1282, 1284, 1288, 1296, 1312, 1344] [112, 0, 0, 33, 0, 0, 0, 0, 0, 0, 8, 8, 8, 120, 0, 0, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
