import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [52, 642] [772, 1344, 2192, 2308, 2816, 4108, 4114, 4240, 4354, 4416, 5376])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [52, 642] [800, 1288, 1296, 2180, 2320, 4164, 4228, 4256, 4360, 4864, 6148, 6208])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [52, 642] [784, 1282, 1284, 1312, 2128, 4168, 4288, 4356, 4384, 6272])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [52, 642] [776, 832, 2116, 2240, 2368, 3328, 4162, 4176, 4232, 4368, 6160, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [52] [642])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [52, 642] ([772, 1344, 2192, 2308, 2816, 4108, 4114, 4240, 4354, 4416, 5376] ++ [800, 1288, 1296, 2180, 2320, 4164, 4228, 4256, 4360, 4864, 6148, 6208] ++ [784, 1282, 1284, 1312, 2128, 4168, 4288, 4356, 4384, 6272] ++ [776, 832, 2116, 2240, 2368, 3328, 4162, 4176, 4232, 4368, 6160, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [52, 642] ([772, 1344, 2192, 2308, 2816, 4108, 4114, 4240, 4354, 4416, 5376] ++ [800, 1288, 1296, 2180, 2320, 4164, 4228, 4256, 4360, 4864, 6148, 6208] ++ [784, 1282, 1284, 1312, 2128, 4168, 4288, 4356, 4384, 6272] ++ [776, 832, 2116, 2240, 2368, 3328, 4162, 4176, 4232, 4368, 6160, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 642] [772, 1344, 2192, 2308, 2816, 4108, 4114, 4240, 4354, 4416, 5376])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 642] [800, 1288, 1296, 2180, 2320, 4164, 4228, 4256, 4360, 4864, 6148, 6208])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 642] [784, 1282, 1284, 1312, 2128, 4168, 4288, 4356, 4384, 6272])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 642] [776, 832, 2116, 2240, 2368, 3328, 4162, 4176, 4232, 4368, 6160, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [52, 642] ([772, 1344, 2192, 2308, 2816, 4108, 4114, 4240, 4354, 4416, 5376] ++ [800, 1288, 1296, 2180, 2320, 4164, 4228, 4256, 4360, 4864, 6148, 6208] ++ [784, 1282, 1284, 1312, 2128, 4168, 4288, 4356, 4384, 6272] ++ [776, 832, 2116, 2240, 2368, 3328, 4162, 4176, 4232, 4368, 6160, 6400])
    [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [52, 642])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R1
