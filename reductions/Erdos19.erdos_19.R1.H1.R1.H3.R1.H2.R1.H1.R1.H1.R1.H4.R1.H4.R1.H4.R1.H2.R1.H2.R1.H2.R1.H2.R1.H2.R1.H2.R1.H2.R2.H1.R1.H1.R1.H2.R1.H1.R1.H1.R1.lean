import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 642] [800, 4144, 4288, 4640])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 642] [1216, 2816, 5122, 5124, 5128, 5152, 5248, 6148, 6208, 6400, 7168])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 642] [1288, 2308, 4356, 4360])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 642] [2116, 2240, 3076])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 642] [800, 1216, 1288, 2116, 2240, 2308, 2816, 3076, 4144, 4288, 4356, 4360, 4640, 5122, 5124, 5128, 5152, 5248, 6148, 6208, 6400, 7168])).mpr
  intro m hm ht
  have hparts : ([800, 1216, 1288, 2116, 2240, 2308, 2816, 3076, 4144, 4288, 4356, 4360, 4640, 5122, 5124, 5128, 5152, 5248, 6148, 6208, 6400, 7168] : List Nat).all (fun m => ([800, 4144, 4288, 4640] ++ [1216, 2816, 5122, 5124, 5128, 5152, 5248, 6148, 6208, 6400, 7168] ++ [1288, 2308, 4356, 4360] ++ [2116, 2240, 3076]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 642] [800, 4144, 4288, 4640])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 642] [1216, 2816, 5122, 5124, 5128, 5152, 5248, 6148, 6208, 6400, 7168])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 642] [1288, 2308, 4356, 4360])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 642] [2116, 2240, 3076])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
