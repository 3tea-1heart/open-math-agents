import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 672] [770, 1288, 1312, 2068, 2320, 2624, 3136, 4132, 4168, 4240, 4368, 4384, 4612, 4864])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 672] [776, 1282, 1296, 2128, 2192, 2576, 3088, 3200, 4288, 4360, 4416, 5122, 5128, 5152, 5248, 6148, 6208, 6400, 7168])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 672] [832, 1216, 1344, 2240, 2368, 2816, 3328, 4114, 4116, 4164, 4176, 4610, 4624, 5124, 5136, 5184, 5376, 6160, 6272, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 672] [772, 784, 1284, 2116, 2308, 2564, 3076, 4144, 4162, 4226, 4354, 4356, 4616, 4672])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [140] [672])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [140, 672] ([770, 1288, 1312, 2068, 2320, 2624, 3136, 4132, 4168, 4240, 4368, 4384, 4612, 4864] ++ [776, 1282, 1296, 2128, 2192, 2576, 3088, 3200, 4288, 4360, 4416, 5122, 5128, 5152, 5248, 6148, 6208, 6400, 7168] ++ [832, 1216, 1344, 2240, 2368, 2816, 3328, 4114, 4116, 4164, 4176, 4610, 4624, 5124, 5136, 5184, 5376, 6160, 6272, 6656] ++ [772, 784, 1284, 2116, 2308, 2564, 3076, 4144, 4162, 4226, 4354, 4356, 4616, 4672])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [140, 672] ([770, 1288, 1312, 2068, 2320, 2624, 3136, 4132, 4168, 4240, 4368, 4384, 4612, 4864] ++ [776, 1282, 1296, 2128, 2192, 2576, 3088, 3200, 4288, 4360, 4416, 5122, 5128, 5152, 5248, 6148, 6208, 6400, 7168] ++ [832, 1216, 1344, 2240, 2368, 2816, 3328, 4114, 4116, 4164, 4176, 4610, 4624, 5124, 5136, 5184, 5376, 6160, 6272, 6656] ++ [772, 784, 1284, 2116, 2308, 2564, 3076, 4144, 4162, 4226, 4354, 4356, 4616, 4672]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 672] [770, 1288, 1312, 2068, 2320, 2624, 3136, 4132, 4168, 4240, 4368, 4384, 4612, 4864])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 672] [776, 1282, 1296, 2128, 2192, 2576, 3088, 3200, 4288, 4360, 4416, 5122, 5128, 5152, 5248, 6148, 6208, 6400, 7168])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 672] [832, 1216, 1344, 2240, 2368, 2816, 3328, 4114, 4116, 4164, 4176, 4610, 4624, 5124, 5136, 5184, 5376, 6160, 6272, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 672] [772, 784, 1284, 2116, 2308, 2564, 3076, 4144, 4162, 4226, 4354, 4356, 4616, 4672])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [140, 672] ([770, 1288, 1312, 2068, 2320, 2624, 3136, 4132, 4168, 4240, 4368, 4384, 4612, 4864] ++ [776, 1282, 1296, 2128, 2192, 2576, 3088, 3200, 4288, 4360, 4416, 5122, 5128, 5152, 5248, 6148, 6208, 6400, 7168] ++ [832, 1216, 1344, 2240, 2368, 2816, 3328, 4114, 4116, 4164, 4176, 4610, 4624, 5124, 5136, 5184, 5376, 6160, 6272, 6656] ++ [772, 784, 1284, 2116, 2308, 2564, 3076, 4144, 4162, 4226, 4354, 4356, 4616, 4672])
    [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [140, 672])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1
