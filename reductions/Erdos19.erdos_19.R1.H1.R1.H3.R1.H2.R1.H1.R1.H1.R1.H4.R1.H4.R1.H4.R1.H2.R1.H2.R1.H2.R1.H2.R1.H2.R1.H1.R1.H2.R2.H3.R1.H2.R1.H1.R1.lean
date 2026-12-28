import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [84, 140] [146, 274, 560, 584, 770, 2308, 2368, 4114, 4132, 4168, 4368, 4384, 4640, 6160, 6272, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [84, 140] [642, 704, 772, 776, 832, 2320, 2564, 2688, 4226, 4610, 4616, 4672, 4736])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [84, 140] [176, 292, 304, 530, 800, 2240, 2576, 4162, 4240, 4256, 4354, 4416, 4612, 4864])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [84, 140] [328, 548, 656, 672, 784, 2192, 2624, 2816, 4144, 4288, 4356, 4360, 4624, 6148, 6208, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [84] [140])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [84, 140] ([146, 274, 560, 584, 770, 2308, 2368, 4114, 4132, 4168, 4368, 4384, 4640, 6160, 6272, 6656] ++ [642, 704, 772, 776, 832, 2320, 2564, 2688, 4226, 4610, 4616, 4672, 4736] ++ [176, 292, 304, 530, 800, 2240, 2576, 4162, 4240, 4256, 4354, 4416, 4612, 4864] ++ [328, 548, 656, 672, 784, 2192, 2624, 2816, 4144, 4288, 4356, 4360, 4624, 6148, 6208, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140] ([146, 274, 560, 584, 770, 2308, 2368, 4114, 4132, 4168, 4368, 4384, 4640, 6160, 6272, 6656] ++ [642, 704, 772, 776, 832, 2320, 2564, 2688, 4226, 4610, 4616, 4672, 4736] ++ [176, 292, 304, 530, 800, 2240, 2576, 4162, 4240, 4256, 4354, 4416, 4612, 4864] ++ [328, 548, 656, 672, 784, 2192, 2624, 2816, 4144, 4288, 4356, 4360, 4624, 6148, 6208, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [84, 140] [146, 274, 560, 584, 770, 2308, 2368, 4114, 4132, 4168, 4368, 4384, 4640, 6160, 6272, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [84, 140] [642, 704, 772, 776, 832, 2320, 2564, 2688, 4226, 4610, 4616, 4672, 4736])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [84, 140] [176, 292, 304, 530, 800, 2240, 2576, 4162, 4240, 4256, 4354, 4416, 4612, 4864])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [84, 140] [328, 548, 656, 672, 784, 2192, 2624, 2816, 4144, 4288, 4356, 4360, 4624, 6148, 6208, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [84, 140] ([146, 274, 560, 584, 770, 2308, 2368, 4114, 4132, 4168, 4368, 4384, 4640, 6160, 6272, 6656] ++ [642, 704, 772, 776, 832, 2320, 2564, 2688, 4226, 4610, 4616, 4672, 4736] ++ [176, 292, 304, 530, 800, 2240, 2576, 4162, 4240, 4256, 4354, 4416, 4612, 4864] ++ [328, 548, 656, 672, 784, 2192, 2624, 2816, 4144, 4288, 4356, 4360, 4624, 6148, 6208, 6400])
    [0, 0, 24, 0, 0, 0, 25, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [84, 140])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1
