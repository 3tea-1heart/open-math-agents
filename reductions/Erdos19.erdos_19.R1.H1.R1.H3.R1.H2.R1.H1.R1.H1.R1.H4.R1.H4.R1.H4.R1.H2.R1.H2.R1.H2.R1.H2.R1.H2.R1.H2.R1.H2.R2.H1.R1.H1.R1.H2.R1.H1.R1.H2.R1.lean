import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 642] [776, 4116, 4164, 4624])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 642] [1168, 2564, 5136, 5184, 5376, 6160, 6272, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 642] [1312, 2368, 4354, 4416])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 642] [2068, 2192, 3328])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 642] [776, 1168, 1312, 2068, 2192, 2368, 2564, 3328, 4116, 4164, 4354, 4416, 4624, 5136, 5184, 5376, 6160, 6272, 6656])).mpr
  intro m hm ht
  have hparts : ([776, 1168, 1312, 2068, 2192, 2368, 2564, 3328, 4116, 4164, 4354, 4416, 4624, 5136, 5184, 5376, 6160, 6272, 6656] : List Nat).all (fun m => ([776, 4116, 4164, 4624] ++ [1168, 2564, 5136, 5184, 5376, 6160, 6272, 6656] ++ [1312, 2368, 4354, 4416] ++ [2068, 2192, 3328]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 642] [776, 4116, 4164, 4624])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 642] [1168, 2564, 5136, 5184, 5376, 6160, 6272, 6656])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 642] [1312, 2368, 4354, 4416])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 642] [2068, 2192, 3328])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
