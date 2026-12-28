import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [140, 704] [770, 1312, 1344, 2068, 2320, 3088, 3328, 4144, 4176, 4240, 4356, 4616, 4864, 5184, 6400])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [140, 704] [776, 1282, 1284, 2308, 2368, 3076, 3200, 4132, 4168, 4226, 4360, 4368, 4612, 5124, 5128, 5376])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [140, 704] [800, 1288, 1296, 2128, 2564, 3136, 4114, 4162, 4164, 4354, 4384, 4610, 4624, 5136, 6148, 6160, 6208, 6272, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [140, 704] [772, 784, 2116, 2192, 2576, 2816, 4116, 4256, 4416, 4640, 5122, 5152, 5248, 7168])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [704])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [140, 704] ([770, 1312, 1344, 2068, 2320, 3088, 3328, 4144, 4176, 4240, 4356, 4616, 4864, 5184, 6400] ++ [776, 1282, 1284, 2308, 2368, 3076, 3200, 4132, 4168, 4226, 4360, 4368, 4612, 5124, 5128, 5376] ++ [800, 1288, 1296, 2128, 2564, 3136, 4114, 4162, 4164, 4354, 4384, 4610, 4624, 5136, 6148, 6160, 6208, 6272, 6656] ++ [772, 784, 2116, 2192, 2576, 2816, 4116, 4256, 4416, 4640, 5122, 5152, 5248, 7168])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [140, 704] ([770, 1312, 1344, 2068, 2320, 3088, 3328, 4144, 4176, 4240, 4356, 4616, 4864, 5184, 6400] ++ [776, 1282, 1284, 2308, 2368, 3076, 3200, 4132, 4168, 4226, 4360, 4368, 4612, 5124, 5128, 5376] ++ [800, 1288, 1296, 2128, 2564, 3136, 4114, 4162, 4164, 4354, 4384, 4610, 4624, 5136, 6148, 6160, 6208, 6272, 6656] ++ [772, 784, 2116, 2192, 2576, 2816, 4116, 4256, 4416, 4640, 5122, 5152, 5248, 7168]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 704] [770, 1312, 1344, 2068, 2320, 3088, 3328, 4144, 4176, 4240, 4356, 4616, 4864, 5184, 6400])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 704] [776, 1282, 1284, 2308, 2368, 3076, 3200, 4132, 4168, 4226, 4360, 4368, 4612, 5124, 5128, 5376])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 704] [800, 1288, 1296, 2128, 2564, 3136, 4114, 4162, 4164, 4354, 4384, 4610, 4624, 5136, 6148, 6160, 6208, 6272, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 704] [772, 784, 2116, 2192, 2576, 2816, 4116, 4256, 4416, 4640, 5122, 5152, 5248, 7168])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [140, 704] ([770, 1312, 1344, 2068, 2320, 3088, 3328, 4144, 4176, 4240, 4356, 4616, 4864, 5184, 6400] ++ [776, 1282, 1284, 2308, 2368, 3076, 3200, 4132, 4168, 4226, 4360, 4368, 4612, 5124, 5128, 5376] ++ [800, 1288, 1296, 2128, 2564, 3136, 4114, 4162, 4164, 4354, 4384, 4610, 4624, 5136, 6148, 6160, 6208, 6272, 6656] ++ [772, 784, 2116, 2192, 2576, 2816, 4116, 4256, 4416, 4640, 5122, 5152, 5248, 7168])
    [0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [140, 704])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H4_R1_H2_R1
