import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 770] [1312, 2068, 2320, 2576, 2688, 4114, 4144, 4226, 4240, 4356, 4612, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6208, 6272, 6400, 6656, 7168])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 770] [1288, 2128, 2240, 2624, 3088, 3200, 4116, 4176, 4360, 4416, 4672])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 770] [1284, 1296, 2368, 2564, 3076, 4132, 4162, 4164, 4288, 4368, 4624])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 770] [1344, 2116, 2192, 2308, 3136, 3328, 4168, 4256, 4384, 4616, 4640, 4736])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [140] [770])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [140, 770] ([1312, 2068, 2320, 2576, 2688, 4114, 4144, 4226, 4240, 4356, 4612, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6208, 6272, 6400, 6656, 7168] ++ [1288, 2128, 2240, 2624, 3088, 3200, 4116, 4176, 4360, 4416, 4672] ++ [1284, 1296, 2368, 2564, 3076, 4132, 4162, 4164, 4288, 4368, 4624] ++ [1344, 2116, 2192, 2308, 3136, 3328, 4168, 4256, 4384, 4616, 4640, 4736])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [140, 770] ([1312, 2068, 2320, 2576, 2688, 4114, 4144, 4226, 4240, 4356, 4612, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6208, 6272, 6400, 6656, 7168] ++ [1288, 2128, 2240, 2624, 3088, 3200, 4116, 4176, 4360, 4416, 4672] ++ [1284, 1296, 2368, 2564, 3076, 4132, 4162, 4164, 4288, 4368, 4624] ++ [1344, 2116, 2192, 2308, 3136, 3328, 4168, 4256, 4384, 4616, 4640, 4736]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 770] [1312, 2068, 2320, 2576, 2688, 4114, 4144, 4226, 4240, 4356, 4612, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6208, 6272, 6400, 6656, 7168])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 770] [1288, 2128, 2240, 2624, 3088, 3200, 4116, 4176, 4360, 4416, 4672])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 770] [1284, 1296, 2368, 2564, 3076, 4132, 4162, 4164, 4288, 4368, 4624])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 770] [1344, 2116, 2192, 2308, 3136, 3328, 4168, 4256, 4384, 4616, 4640, 4736])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [140, 770] ([1312, 2068, 2320, 2576, 2688, 4114, 4144, 4226, 4240, 4356, 4612, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6208, 6272, 6400, 6656, 7168] ++ [1288, 2128, 2240, 2624, 3088, 3200, 4116, 4176, 4360, 4416, 4672] ++ [1284, 1296, 2368, 2564, 3076, 4132, 4162, 4164, 4288, 4368, 4624] ++ [1344, 2116, 2192, 2308, 3136, 3328, 4168, 4256, 4384, 4616, 4640, 4736])
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [140, 770])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H1_R1
