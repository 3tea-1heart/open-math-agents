import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 800] [1344, 2368, 2564, 3076, 4144, 4168, 4176, 4354, 4368, 4672])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 800] [2128, 2192, 2576, 2688, 4114, 4132, 4162, 4240, 4356, 4610, 4612, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6208, 6400, 7168])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 800] [2240, 2308, 2320, 3136, 3328, 4226, 4256, 4360, 4416, 4736])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 800] [2068, 2116, 2624, 3088, 3200, 4116, 4164, 4288, 4616, 4624, 6272, 6656])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [140] [800])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [140, 800] ([1344, 2368, 2564, 3076, 4144, 4168, 4176, 4354, 4368, 4672] ++ [2128, 2192, 2576, 2688, 4114, 4132, 4162, 4240, 4356, 4610, 4612, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6208, 6400, 7168] ++ [2240, 2308, 2320, 3136, 3328, 4226, 4256, 4360, 4416, 4736] ++ [2068, 2116, 2624, 3088, 3200, 4116, 4164, 4288, 4616, 4624, 6272, 6656])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [140, 800] ([1344, 2368, 2564, 3076, 4144, 4168, 4176, 4354, 4368, 4672] ++ [2128, 2192, 2576, 2688, 4114, 4132, 4162, 4240, 4356, 4610, 4612, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6208, 6400, 7168] ++ [2240, 2308, 2320, 3136, 3328, 4226, 4256, 4360, 4416, 4736] ++ [2068, 2116, 2624, 3088, 3200, 4116, 4164, 4288, 4616, 4624, 6272, 6656]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 800] [1344, 2368, 2564, 3076, 4144, 4168, 4176, 4354, 4368, 4672])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 800] [2128, 2192, 2576, 2688, 4114, 4132, 4162, 4240, 4356, 4610, 4612, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6208, 6400, 7168])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 800] [2240, 2308, 2320, 3136, 3328, 4226, 4256, 4360, 4416, 4736])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 800] [2068, 2116, 2624, 3088, 3200, 4116, 4164, 4288, 4616, 4624, 6272, 6656])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [140, 800] ([1344, 2368, 2564, 3076, 4144, 4168, 4176, 4354, 4368, 4672] ++ [2128, 2192, 2576, 2688, 4114, 4132, 4162, 4240, 4356, 4610, 4612, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6208, 6400, 7168] ++ [2240, 2308, 2320, 3136, 3328, 4226, 4256, 4360, 4416, 4736] ++ [2068, 2116, 2624, 3088, 3200, 4116, 4164, 4288, 4616, 4624, 6272, 6656])
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [140, 800])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
