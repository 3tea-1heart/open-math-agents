import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [140, 656] [770, 1282, 1288, 1296, 2816, 3088, 3200, 4144, 4226, 4288, 4384, 4612, 4672, 5184, 6160, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [140, 656] [800, 1216, 1312, 2240, 2564, 2624, 3328, 4162, 4168, 4354, 4356, 4610, 4864, 5248, 6208, 7168])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [140, 656] [776, 1184, 1344, 2116, 2128, 2368, 3076, 4114, 4164, 4176, 4368, 4616, 5122, 5152, 5376, 6272])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [140, 656] [772, 832, 1284, 2068, 2308, 2320, 3136, 4116, 4132, 4256, 4360, 4416, 4640, 5124, 5128, 5136, 6148, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [656])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [140, 656] ([770, 1282, 1288, 1296, 2816, 3088, 3200, 4144, 4226, 4288, 4384, 4612, 4672, 5184, 6160, 6656] ++ [800, 1216, 1312, 2240, 2564, 2624, 3328, 4162, 4168, 4354, 4356, 4610, 4864, 5248, 6208, 7168] ++ [776, 1184, 1344, 2116, 2128, 2368, 3076, 4114, 4164, 4176, 4368, 4616, 5122, 5152, 5376, 6272] ++ [772, 832, 1284, 2068, 2308, 2320, 3136, 4116, 4132, 4256, 4360, 4416, 4640, 5124, 5128, 5136, 6148, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [140, 656] ([770, 1282, 1288, 1296, 2816, 3088, 3200, 4144, 4226, 4288, 4384, 4612, 4672, 5184, 6160, 6656] ++ [800, 1216, 1312, 2240, 2564, 2624, 3328, 4162, 4168, 4354, 4356, 4610, 4864, 5248, 6208, 7168] ++ [776, 1184, 1344, 2116, 2128, 2368, 3076, 4114, 4164, 4176, 4368, 4616, 5122, 5152, 5376, 6272] ++ [772, 832, 1284, 2068, 2308, 2320, 3136, 4116, 4132, 4256, 4360, 4416, 4640, 5124, 5128, 5136, 6148, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 656] [770, 1282, 1288, 1296, 2816, 3088, 3200, 4144, 4226, 4288, 4384, 4612, 4672, 5184, 6160, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 656] [800, 1216, 1312, 2240, 2564, 2624, 3328, 4162, 4168, 4354, 4356, 4610, 4864, 5248, 6208, 7168])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 656] [776, 1184, 1344, 2116, 2128, 2368, 3076, 4114, 4164, 4176, 4368, 4616, 5122, 5152, 5376, 6272])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 656] [772, 832, 1284, 2068, 2308, 2320, 3136, 4116, 4132, 4256, 4360, 4416, 4640, 5124, 5128, 5136, 6148, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [140, 656] ([770, 1282, 1288, 1296, 2816, 3088, 3200, 4144, 4226, 4288, 4384, 4612, 4672, 5184, 6160, 6656] ++ [800, 1216, 1312, 2240, 2564, 2624, 3328, 4162, 4168, 4354, 4356, 4610, 4864, 5248, 6208, 7168] ++ [776, 1184, 1344, 2116, 2128, 2368, 3076, 4114, 4164, 4176, 4368, 4616, 5122, 5152, 5376, 6272] ++ [772, 832, 1284, 2068, 2308, 2320, 3136, 4116, 4132, 4256, 4360, 4416, 4640, 5124, 5128, 5136, 6148, 6400])
    [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [140, 656])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1
