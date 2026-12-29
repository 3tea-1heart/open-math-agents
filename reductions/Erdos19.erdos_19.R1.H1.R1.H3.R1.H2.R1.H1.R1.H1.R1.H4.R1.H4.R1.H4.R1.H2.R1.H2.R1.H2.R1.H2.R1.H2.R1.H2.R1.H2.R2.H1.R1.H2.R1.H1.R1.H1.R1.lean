import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 208] [292, 322, 530, 642, 776, 832, 2320, 2816, 4168, 4256, 4610, 4640])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 208] [276, 304, 532, 580, 772, 784, 2068, 2368, 4164, 4354, 4356, 4616, 4672, 4864, 6148, 6208, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 208] [548, 584, 672, 770, 800, 2116, 2576, 2688, 4132, 4144, 4226, 4360, 4368, 4612, 6272])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 208] [274, 324, 328, 560, 578, 2308, 2564, 2624, 4114, 4116, 4162, 4384, 4416, 4624, 4736, 6160, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [140] [208])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [140, 208] ([292, 322, 530, 642, 776, 832, 2320, 2816, 4168, 4256, 4610, 4640] ++ [276, 304, 532, 580, 772, 784, 2068, 2368, 4164, 4354, 4356, 4616, 4672, 4864, 6148, 6208, 6656] ++ [548, 584, 672, 770, 800, 2116, 2576, 2688, 4132, 4144, 4226, 4360, 4368, 4612, 6272] ++ [274, 324, 328, 560, 578, 2308, 2564, 2624, 4114, 4116, 4162, 4384, 4416, 4624, 4736, 6160, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [140, 208] ([292, 322, 530, 642, 776, 832, 2320, 2816, 4168, 4256, 4610, 4640] ++ [276, 304, 532, 580, 772, 784, 2068, 2368, 4164, 4354, 4356, 4616, 4672, 4864, 6148, 6208, 6656] ++ [548, 584, 672, 770, 800, 2116, 2576, 2688, 4132, 4144, 4226, 4360, 4368, 4612, 6272] ++ [274, 324, 328, 560, 578, 2308, 2564, 2624, 4114, 4116, 4162, 4384, 4416, 4624, 4736, 6160, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 208] [292, 322, 530, 642, 776, 832, 2320, 2816, 4168, 4256, 4610, 4640])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 208] [276, 304, 532, 580, 772, 784, 2068, 2368, 4164, 4354, 4356, 4616, 4672, 4864, 6148, 6208, 6656])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 208] [548, 584, 672, 770, 800, 2116, 2576, 2688, 4132, 4144, 4226, 4360, 4368, 4612, 6272])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 208] [274, 324, 328, 560, 578, 2308, 2564, 2624, 4114, 4116, 4162, 4384, 4416, 4624, 4736, 6160, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [140, 208] ([292, 322, 530, 642, 776, 832, 2320, 2816, 4168, 4256, 4610, 4640] ++ [276, 304, 532, 580, 772, 784, 2068, 2368, 4164, 4354, 4356, 4616, 4672, 4864, 6148, 6208, 6656] ++ [548, 584, 672, 770, 800, 2116, 2576, 2688, 4132, 4144, 4226, 4360, 4368, 4612, 6272] ++ [274, 324, 328, 560, 578, 2308, 2564, 2624, 4114, 4116, 4162, 4384, 4416, 4624, 4736, 6160, 6400])
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [140, 208])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
