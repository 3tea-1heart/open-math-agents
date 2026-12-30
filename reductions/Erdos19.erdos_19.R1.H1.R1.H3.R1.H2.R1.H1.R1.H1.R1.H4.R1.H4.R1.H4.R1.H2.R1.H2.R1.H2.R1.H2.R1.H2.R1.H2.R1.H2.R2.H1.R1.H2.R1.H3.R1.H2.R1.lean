import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 328] [532, 580, 2564, 2576, 4132, 4240, 4616, 4624, 6148, 6272])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 328] [530, 704, 2116, 2688, 4116, 4256, 4612])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 328] [548, 672, 2192, 4114, 4164, 4226, 4610])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 328] [642, 656, 2068, 2240, 4288, 4736, 6160, 6656])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [140] [328])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [140, 328] ([532, 580, 2564, 2576, 4132, 4240, 4616, 4624, 6148, 6272] ++ [530, 704, 2116, 2688, 4116, 4256, 4612] ++ [548, 672, 2192, 4114, 4164, 4226, 4610] ++ [642, 656, 2068, 2240, 4288, 4736, 6160, 6656])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [140, 328] ([532, 580, 2564, 2576, 4132, 4240, 4616, 4624, 6148, 6272] ++ [530, 704, 2116, 2688, 4116, 4256, 4612] ++ [548, 672, 2192, 4114, 4164, 4226, 4610] ++ [642, 656, 2068, 2240, 4288, 4736, 6160, 6656]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 328] [532, 580, 2564, 2576, 4132, 4240, 4616, 4624, 6148, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 328] [530, 704, 2116, 2688, 4116, 4256, 4612])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 328] [548, 672, 2192, 4114, 4164, 4226, 4610])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 328] [642, 656, 2068, 2240, 4288, 4736, 6160, 6656])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [140, 328] ([532, 580, 2564, 2576, 4132, 4240, 4616, 4624, 6148, 6272] ++ [530, 704, 2116, 2688, 4116, 4256, 4612] ++ [548, 672, 2192, 4114, 4164, 4226, 4610] ++ [642, 656, 2068, 2240, 4288, 4736, 6160, 6656])
    [0, 0, 0, 41, 41, 0, 41, 0, 0, 0, 0, 41, 41, 41, 41, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 41, 0, 0, 41, 41, 0, 0, 41, 0, 41, 2, 2, 2, 2, 2, 0, 0, 0, 41, 41, 0, 41, 0, 0, 0, 0, 41, 41, 41, 41, 0, 0, 0, 0, 41, 41, 0, 41, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 41, 0, 41, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [140, 328])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H2_R1
