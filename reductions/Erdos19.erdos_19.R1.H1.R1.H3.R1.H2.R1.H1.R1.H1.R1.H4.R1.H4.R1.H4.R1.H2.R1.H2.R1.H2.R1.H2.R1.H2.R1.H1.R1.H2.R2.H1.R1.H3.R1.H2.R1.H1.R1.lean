import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [140, 276] [530, 642, 704, 800, 2576, 2688, 4162, 4288, 4360, 4416, 4864, 6148, 6272])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [140, 276] [548, 592, 672, 2116, 2192, 2368, 2564, 2816, 4144, 4240, 4354, 4616, 4672, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [140, 276] [560, 584, 770, 776, 2240, 4132, 4164, 4168, 4256, 4384, 4624, 4736, 6160, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [140, 276] [578, 580, 656, 832, 2128, 2624, 4114, 4176, 4226, 4610, 4612, 4640, 6208])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [276])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [140, 276] ([530, 642, 704, 800, 2576, 2688, 4162, 4288, 4360, 4416, 4864, 6148, 6272] ++ [548, 592, 672, 2116, 2192, 2368, 2564, 2816, 4144, 4240, 4354, 4616, 4672, 6400] ++ [560, 584, 770, 776, 2240, 4132, 4164, 4168, 4256, 4384, 4624, 4736, 6160, 6656] ++ [578, 580, 656, 832, 2128, 2624, 4114, 4176, 4226, 4610, 4612, 4640, 6208])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [140, 276] ([530, 642, 704, 800, 2576, 2688, 4162, 4288, 4360, 4416, 4864, 6148, 6272] ++ [548, 592, 672, 2116, 2192, 2368, 2564, 2816, 4144, 4240, 4354, 4616, 4672, 6400] ++ [560, 584, 770, 776, 2240, 4132, 4164, 4168, 4256, 4384, 4624, 4736, 6160, 6656] ++ [578, 580, 656, 832, 2128, 2624, 4114, 4176, 4226, 4610, 4612, 4640, 6208]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 276] [530, 642, 704, 800, 2576, 2688, 4162, 4288, 4360, 4416, 4864, 6148, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 276] [548, 592, 672, 2116, 2192, 2368, 2564, 2816, 4144, 4240, 4354, 4616, 4672, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 276] [560, 584, 770, 776, 2240, 4132, 4164, 4168, 4256, 4384, 4624, 4736, 6160, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 276] [578, 580, 656, 832, 2128, 2624, 4114, 4176, 4226, 4610, 4612, 4640, 6208])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [140, 276] ([530, 642, 704, 800, 2576, 2688, 4162, 4288, 4360, 4416, 4864, 6148, 6272] ++ [548, 592, 672, 2116, 2192, 2368, 2564, 2816, 4144, 4240, 4354, 4616, 4672, 6400] ++ [560, 584, 770, 776, 2240, 4132, 4164, 4168, 4256, 4384, 4624, 4736, 6160, 6656] ++ [578, 580, 656, 832, 2128, 2624, 4114, 4176, 4226, 4610, 4612, 4640, 6208])
    [25, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [140, 276])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1
