import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 5 [140] [176, 584, 642, 672, 770, 776, 800, 2128, 2240, 2308])
def H2 : Prop := Classical.choose (cover_form_goal 1 5 [140] [146, 208, 304, 324, 328, 548, 832, 2192, 2688, 2816])
def H3 : Prop := Classical.choose (cover_form_goal 1 5 [140] [274, 276, 532, 592, 656, 772, 2116, 2368, 2564, 2576, 2624, 4114, 4116, 4132, 4144, 4162, 4176, 4256, 4354, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6272, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 1 5 [140] [292, 336, 530, 560, 580, 704, 784, 2068, 2320, 4164, 4168, 4226, 4240, 4288, 4356, 4416, 6208, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 6 [] [140])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 5 [140] ([176, 584, 642, 672, 770, 776, 800, 2128, 2240, 2308] ++ [146, 208, 304, 324, 328, 548, 832, 2192, 2688, 2816] ++ [274, 276, 532, 592, 656, 772, 2116, 2368, 2564, 2576, 2624, 4114, 4116, 4132, 4144, 4162, 4176, 4256, 4354, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6272, 6656] ++ [292, 336, 530, 560, 580, 704, 784, 2068, 2320, 4164, 4168, 4226, 4240, 4288, 4356, 4416, 6208, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 1 5 [140] ([176, 584, 642, 672, 770, 776, 800, 2128, 2240, 2308] ++ [146, 208, 304, 324, 328, 548, 832, 2192, 2688, 2816] ++ [274, 276, 532, 592, 656, 772, 2116, 2368, 2564, 2576, 2624, 4114, 4116, 4132, 4144, 4162, 4176, 4256, 4354, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6272, 6656] ++ [292, 336, 530, 560, 580, 704, 784, 2068, 2320, 4164, 4168, 4226, 4240, 4288, 4356, 4416, 6208, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 5 [140] [176, 584, 642, 672, 770, 776, 800, 2128, 2240, 2308])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 5 [140] [146, 208, 304, 324, 328, 548, 832, 2192, 2688, 2816])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 5 [140] [274, 276, 532, 592, 656, 772, 2116, 2368, 2564, 2576, 2624, 4114, 4116, 4132, 4144, 4162, 4176, 4256, 4354, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6272, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 5 [140] [292, 336, 530, 560, 580, 704, 784, 2068, 2320, 4164, 4168, 4226, 4240, 4288, 4356, 4416, 6208, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 5 [140] ([176, 584, 642, 672, 770, 776, 800, 2128, 2240, 2308] ++ [146, 208, 304, 324, 328, 548, 832, 2192, 2688, 2816] ++ [274, 276, 532, 592, 656, 772, 2116, 2368, 2564, 2576, 2624, 4114, 4116, 4132, 4144, 4162, 4176, 4256, 4354, 4360, 4368, 4384, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6160, 6272, 6656] ++ [292, 336, 530, 560, 580, 704, 784, 2068, 2320, 4164, 4168, 4226, 4240, 4288, 4356, 4416, 6208, 6400])
    [0, 0, 24, 0, 0, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 6 [140])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1
