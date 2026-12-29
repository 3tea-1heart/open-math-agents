import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H3_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [140, 336] [532, 642, 656, 800, 2308, 2816, 4132, 4226, 4288, 4384, 4624, 6148, 6208, 6400])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [140, 336] [580, 584, 770, 776, 2116, 2624, 2688, 4168, 4256, 4356, 4360, 4736, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [140, 336] [530, 560, 704, 772, 2240, 4116, 4144, 4162, 4610, 4612, 4640, 6160, 6272])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [140, 336] [548, 578, 672, 2068, 2192, 2564, 2576, 4114, 4164, 4240, 4354, 4616, 4672, 4864])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [336])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [140, 336] ([532, 642, 656, 800, 2308, 2816, 4132, 4226, 4288, 4384, 4624, 6148, 6208, 6400] ++ [580, 584, 770, 776, 2116, 2624, 2688, 4168, 4256, 4356, 4360, 4736, 6656] ++ [530, 560, 704, 772, 2240, 4116, 4144, 4162, 4610, 4612, 4640, 6160, 6272] ++ [548, 578, 672, 2068, 2192, 2564, 2576, 4114, 4164, 4240, 4354, 4616, 4672, 4864])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [140, 336] ([532, 642, 656, 800, 2308, 2816, 4132, 4226, 4288, 4384, 4624, 6148, 6208, 6400] ++ [580, 584, 770, 776, 2116, 2624, 2688, 4168, 4256, 4356, 4360, 4736, 6656] ++ [530, 560, 704, 772, 2240, 4116, 4144, 4162, 4610, 4612, 4640, 6160, 6272] ++ [548, 578, 672, 2068, 2192, 2564, 2576, 4114, 4164, 4240, 4354, 4616, 4672, 4864]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 336] [532, 642, 656, 800, 2308, 2816, 4132, 4226, 4288, 4384, 4624, 6148, 6208, 6400])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 336] [580, 584, 770, 776, 2116, 2624, 2688, 4168, 4256, 4356, 4360, 4736, 6656])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 336] [530, 560, 704, 772, 2240, 4116, 4144, 4162, 4610, 4612, 4640, 6160, 6272])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 336] [548, 578, 672, 2068, 2192, 2564, 2576, 4114, 4164, 4240, 4354, 4616, 4672, 4864])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [140, 336] ([532, 642, 656, 800, 2308, 2816, 4132, 4226, 4288, 4384, 4624, 6148, 6208, 6400] ++ [580, 584, 770, 776, 2116, 2624, 2688, 4168, 4256, 4356, 4360, 4736, 6656] ++ [530, 560, 704, 772, 2240, 4116, 4144, 4162, 4610, 4612, 4640, 6160, 6272] ++ [548, 578, 672, 2068, 2192, 2564, 2576, 4114, 4164, 4240, 4354, 4616, 4672, 4864])
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [140, 336])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H3_R1_H3_R1_H1_R1
