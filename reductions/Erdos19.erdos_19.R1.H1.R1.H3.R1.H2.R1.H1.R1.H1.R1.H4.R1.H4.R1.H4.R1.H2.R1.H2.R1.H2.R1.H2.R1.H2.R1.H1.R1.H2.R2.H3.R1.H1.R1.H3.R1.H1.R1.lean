import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [52, 196] [336, 642, 772, 2192, 2576, 2688, 2816, 4114, 4226, 4416, 4610, 4612, 4736])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [52, 196] [592, 648, 832, 2128, 2308, 4108, 4162, 4232, 4354, 4616, 4624, 6148, 6208, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [52, 196] [672, 776, 800, 2320, 2564, 4176, 4256, 4368, 4384, 4672, 4864])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [52, 196] [656, 770, 784, 2368, 2624, 4168, 4240, 4356, 4360, 4640, 6160, 6272, 6656])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [52] [196])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [52, 196] ([336, 642, 772, 2192, 2576, 2688, 2816, 4114, 4226, 4416, 4610, 4612, 4736] ++ [592, 648, 832, 2128, 2308, 4108, 4162, 4232, 4354, 4616, 4624, 6148, 6208, 6400] ++ [672, 776, 800, 2320, 2564, 4176, 4256, 4368, 4384, 4672, 4864] ++ [656, 770, 784, 2368, 2624, 4168, 4240, 4356, 4360, 4640, 6160, 6272, 6656])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [52, 196] ([336, 642, 772, 2192, 2576, 2688, 2816, 4114, 4226, 4416, 4610, 4612, 4736] ++ [592, 648, 832, 2128, 2308, 4108, 4162, 4232, 4354, 4616, 4624, 6148, 6208, 6400] ++ [672, 776, 800, 2320, 2564, 4176, 4256, 4368, 4384, 4672, 4864] ++ [656, 770, 784, 2368, 2624, 4168, 4240, 4356, 4360, 4640, 6160, 6272, 6656]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 196] [336, 642, 772, 2192, 2576, 2688, 2816, 4114, 4226, 4416, 4610, 4612, 4736])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 196] [592, 648, 832, 2128, 2308, 4108, 4162, 4232, 4354, 4616, 4624, 6148, 6208, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 196] [672, 776, 800, 2320, 2564, 4176, 4256, 4368, 4384, 4672, 4864])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 196] [656, 770, 784, 2368, 2624, 4168, 4240, 4356, 4360, 4640, 6160, 6272, 6656])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [52, 196] ([336, 642, 772, 2192, 2576, 2688, 2816, 4114, 4226, 4416, 4610, 4612, 4736] ++ [592, 648, 832, 2128, 2308, 4108, 4162, 4232, 4354, 4616, 4624, 6148, 6208, 6400] ++ [672, 776, 800, 2320, 2564, 4176, 4256, 4368, 4384, 4672, 4864] ++ [656, 770, 784, 2368, 2624, 4168, 4240, 4356, 4360, 4640, 6160, 6272, 6656])
    [1, 1, 1, 17, 0, 4, 4, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [52, 196])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1
