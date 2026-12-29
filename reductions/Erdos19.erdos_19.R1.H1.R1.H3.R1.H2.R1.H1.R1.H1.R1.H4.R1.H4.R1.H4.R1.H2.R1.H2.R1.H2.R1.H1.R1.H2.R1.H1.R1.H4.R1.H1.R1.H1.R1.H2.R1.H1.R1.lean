import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop := ∀ m ∈ [140, 76], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 1 1 ([42, 52] ++ [m])

def H2 : Prop := ∀ m ∈ [194, 2184, 2208, 2240, 2688, 2120], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 1 1 ([42, 52] ++ [m])

def H3 : Prop := ∀ m ∈ [200, 672, 704], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 1 1 ([42, 52] ++ [m])

def H4 : Prop := ∀ m ∈ [642, 648], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 1 1 ([42, 52] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([76, 140, 194, 200, 642, 648, 672, 704, 2120, 2184, 2208, 2240, 2688] : List Nat).all (fun m => (([140, 76] : List Nat).contains m || (([194, 2184, 2208, 2240, 2688, 2120] : List Nat).contains m || (([200, 672, 704] : List Nat).contains m || ([642, 648] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([52] : List Nat) at hm
  obtain rfl := List.mem_singleton.mp hm
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_of_low_children 1 1 [42, 52] [76, 140, 194, 200, 642, 648, 672, 704, 2120, 2184, 2208, 2240, 2688] [0, 769, 0, 769, 0, 769, 0, 769, 4, 4, 4, 4, 4, 4, 16, 16, 16, 16, 16, 16, 0, 769, 0, 769, 0, 0, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 0, 769, 0, 769, 0, 0, 4, 4, 4, 4, 16, 16, 16, 16, 0, 4, 8, 8, 8, 8, 8, 4] (by decide +kernel) ?_
  intro m hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
