import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H4_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [140, 274] [548, 704, 2564, 2624, 4116, 4226, 4736, 6148, 6208, 6272])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [140, 274] [578, 672, 2240, 4256, 4612])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [140, 274] [532, 580, 2116, 2688, 4164, 4240, 4288, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [140, 274] [642, 656, 2068, 2192, 4132, 4162, 4610, 4640, 4672])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [274])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [140, 274] ([548, 704, 2564, 2624, 4116, 4226, 4736, 6148, 6208, 6272] ++ [578, 672, 2240, 4256, 4612] ++ [532, 580, 2116, 2688, 4164, 4240, 4288, 6656] ++ [642, 656, 2068, 2192, 4132, 4162, 4610, 4640, 4672])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [140, 274] ([548, 704, 2564, 2624, 4116, 4226, 4736, 6148, 6208, 6272] ++ [578, 672, 2240, 4256, 4612] ++ [532, 580, 2116, 2688, 4164, 4240, 4288, 6656] ++ [642, 656, 2068, 2192, 4132, 4162, 4610, 4640, 4672]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 274] [548, 704, 2564, 2624, 4116, 4226, 4736, 6148, 6208, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 274] [578, 672, 2240, 4256, 4612])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 274] [532, 580, 2116, 2688, 4164, 4240, 4288, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 274] [642, 656, 2068, 2192, 4132, 4162, 4610, 4640, 4672])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [140, 274] ([548, 704, 2564, 2624, 4116, 4226, 4736, 6148, 6208, 6272] ++ [578, 672, 2240, 4256, 4612] ++ [532, 580, 2116, 2688, 4164, 4240, 4288, 6656] ++ [642, 656, 2068, 2192, 4132, 4162, 4610, 4640, 4672])
    [9, 17, 17, 0, 0, 17, 0, 0, 17, 17, 0, 0, 0, 0, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 17, 0, 0, 17, 17, 0, 17, 0, 0, 17, 2, 2, 2, 2, 2, 0, 0, 17, 0, 0, 17, 17, 0, 0, 0, 0, 17, 17, 17, 17, 0, 0, 17, 17, 0, 0, 0, 17, 2, 2, 2, 2, 2, 2, 2, 2, 0, 17, 0, 0, 17, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [140, 274])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H4_R1_H1_R1
