import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop := ∀ m ∈ [578, 642, 336, 274, 770, 832], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_spec 1 ([42, 52, 140] ++ [m])

def H2 : Prop := ∀ m ∈ [580, 322, 656, 530, 772, 800], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_spec 1 ([42, 52, 140] ++ [m])

def H3 : Prop := ∀ m ∈ [584, 592, 324, 704, 146, 784], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_spec 1 ([42, 52, 140] ++ [m])

def H4 : Prop := ∀ m ∈ [194, 208, 328, 672, 776, 2208, 2240, 2320, 2336, 2368, 2120, 2128, 2312, 2192, 2568, 2576, 2592, 2624, 2688, 2816], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_spec 1 ([42, 52, 140] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([146, 194, 208, 274, 322, 324, 328, 336, 530, 578, 580, 584, 592, 642, 656, 672, 704, 770, 772, 776, 784, 800, 832, 2120, 2128, 2192, 2208, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 2688, 2816] : List Nat).all (fun m => (([578, 642, 336, 274, 770, 832] : List Nat).contains m || (([580, 322, 656, 530, 772, 800] : List Nat).contains m || (([584, 592, 324, 704, 146, 784] : List Nat).contains m || ([194, 208, 328, 672, 776, 2208, 2240, 2320, 2336, 2368, 2120, 2128, 2312, 2192, 2568, 2576, 2592, 2624, 2688, 2816] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([140] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.path_of_children 1 [42, 52, 140] [146, 194, 208, 274, 322, 324, 328, 336, 530, 578, 580, 584, 592, 642, 656, 672, 704, 770, 772, 776, 784, 800, 832, 2120, 2128, 2192, 2208, 2240, 2312, 2320, 2336, 2368, 2568, 2576, 2592, 2624, 2688, 2816] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
