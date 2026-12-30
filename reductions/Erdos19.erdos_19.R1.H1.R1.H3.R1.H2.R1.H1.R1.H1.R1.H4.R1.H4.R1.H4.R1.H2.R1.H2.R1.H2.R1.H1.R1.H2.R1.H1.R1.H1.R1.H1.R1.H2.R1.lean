import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! Split the zero-degree inside-star certificates by the next low mask. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop := ∀ m ∈ [208], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.path_spec 2 ([42, 140] ++ [m])

def H2 : Prop := ∀ m ∈ [176], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.path_spec 2 ([42, 140] ++ [m])

def H3 : Prop := ∀ m ∈ [194, 336, 548, 584, 580, 578, 592, 672], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.path_spec 2 ([42, 140] ++ [m])

def H4 : Prop := ∀ m ∈ [322, 530, 328, 560, 704, 832, 2208, 2240, 2368, 2568, 2576, 2592, 2624], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.path_spec 2 ([42, 140] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([176, 194, 208, 322, 328, 336, 530, 548, 560, 578, 580, 584, 592, 672, 704, 832, 2208, 2240, 2368, 2568, 2576, 2592, 2624] : List Nat).all (fun m => (([208] : List Nat).contains m || (([176] : List Nat).contains m || (([194, 336, 548, 584, 580, 578, 592, 672] : List Nat).contains m || ([322, 530, 328, 560, 704, 832, 2208, 2240, 2368, 2568, 2576, 2592, 2624] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([140] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.path_spec 3 [42, 140]).mpr
  refine E19StarZeroBridge12.E19StarInsideZeroPairPrefix.of_children 2 [42, 140] [176, 194, 208, 322, 328, 336, 530, 548, 560, 578, 580, 584, 592, 672, 704, 832, 2208, 2240, 2368, 2568, 2576, 2592, 2624] [33, 0, 0, 0, 37, 800, 800, 800, 0, 800, 0, 0, 0, 800, 0, 0, 0, 0, 0, 0, 800, 800, 0, 0, 800, 800, 800, 800, 800, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 384, 384, 384, 800, 0, 0, 800, 800, 800, 0, 0, 0, 0, 0, 800, 800, 8, 8, 8, 8, 8, 8] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.path_spec 2 ([42, 140] ++ [m])).mp (h1 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.path_spec 2 ([42, 140] ++ [m])).mp (h2 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.path_spec 2 ([42, 140] ++ [m])).mp (h3 m hr)
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.path_spec 2 ([42, 140] ++ [m])).mp (h4 m hr)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
