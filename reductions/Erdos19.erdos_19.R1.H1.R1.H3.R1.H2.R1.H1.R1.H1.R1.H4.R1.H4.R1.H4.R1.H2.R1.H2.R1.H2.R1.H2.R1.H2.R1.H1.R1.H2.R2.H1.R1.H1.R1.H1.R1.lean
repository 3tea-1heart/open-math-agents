import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [140, 176] [292, 324, 530, 592, 776, 2068, 2128, 2240, 2320, 4114, 4116, 4164, 4354, 4616, 4624, 4736, 6272])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [140, 176] [322, 532, 642, 704, 800, 832, 2116, 2368, 2816, 4162, 4176, 4356, 4360, 4640, 6148, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [140, 176] [194, 276, 336, 548, 580, 772, 2308, 2564, 2688, 4132, 4168, 4416, 4610, 4612, 4864, 6160, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [140, 176] [274, 328, 578, 584, 770, 784, 2576, 2624, 4226, 4288, 4368, 4384, 4672, 6208])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [176])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [140, 176] ([292, 324, 530, 592, 776, 2068, 2128, 2240, 2320, 4114, 4116, 4164, 4354, 4616, 4624, 4736, 6272] ++ [322, 532, 642, 704, 800, 832, 2116, 2368, 2816, 4162, 4176, 4356, 4360, 4640, 6148, 6400] ++ [194, 276, 336, 548, 580, 772, 2308, 2564, 2688, 4132, 4168, 4416, 4610, 4612, 4864, 6160, 6656] ++ [274, 328, 578, 584, 770, 784, 2576, 2624, 4226, 4288, 4368, 4384, 4672, 6208])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [140, 176] ([292, 324, 530, 592, 776, 2068, 2128, 2240, 2320, 4114, 4116, 4164, 4354, 4616, 4624, 4736, 6272] ++ [322, 532, 642, 704, 800, 832, 2116, 2368, 2816, 4162, 4176, 4356, 4360, 4640, 6148, 6400] ++ [194, 276, 336, 548, 580, 772, 2308, 2564, 2688, 4132, 4168, 4416, 4610, 4612, 4864, 6160, 6656] ++ [274, 328, 578, 584, 770, 784, 2576, 2624, 4226, 4288, 4368, 4384, 4672, 6208]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 176] [292, 324, 530, 592, 776, 2068, 2128, 2240, 2320, 4114, 4116, 4164, 4354, 4616, 4624, 4736, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 176] [322, 532, 642, 704, 800, 832, 2116, 2368, 2816, 4162, 4176, 4356, 4360, 4640, 6148, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 176] [194, 276, 336, 548, 580, 772, 2308, 2564, 2688, 4132, 4168, 4416, 4610, 4612, 4864, 6160, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 176] [274, 328, 578, 584, 770, 784, 2576, 2624, 4226, 4288, 4368, 4384, 4672, 6208])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [140, 176] ([292, 324, 530, 592, 776, 2068, 2128, 2240, 2320, 4114, 4116, 4164, 4354, 4616, 4624, 4736, 6272] ++ [322, 532, 642, 704, 800, 832, 2116, 2368, 2816, 4162, 4176, 4356, 4360, 4640, 6148, 6400] ++ [194, 276, 336, 548, 580, 772, 2308, 2564, 2688, 4132, 4168, 4416, 4610, 4612, 4864, 6160, 6656] ++ [274, 328, 578, 584, 770, 784, 2576, 2624, 4226, 4288, 4368, 4384, 4672, 6208])
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [140, 176])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1
