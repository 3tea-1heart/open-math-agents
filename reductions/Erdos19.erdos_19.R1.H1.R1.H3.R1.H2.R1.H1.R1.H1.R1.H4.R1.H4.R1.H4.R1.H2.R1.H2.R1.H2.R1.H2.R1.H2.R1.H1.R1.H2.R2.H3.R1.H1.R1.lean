import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [52] [140])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [52] [194])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [52] [76, 196, 2688, 4162, 4164, 4256, 4736, 6208])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [52] [642, 644, 672, 704, 2116, 2180, 2240, 4108, 4226, 4228, 4288, 6148, 6272])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [] [52])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [52] ([140] ++ [194] ++ [76, 196, 2688, 4162, 4164, 4256, 4736, 6208] ++ [642, 644, 672, 704, 2116, 2180, 2240, 4108, 4226, 4228, 4288, 6148, 6272])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [52] ([140] ++ [194] ++ [76, 196, 2688, 4162, 4164, 4256, 4736, 6208] ++ [642, 644, 672, 704, 2116, 2180, 2240, 4108, 4226, 4228, 4288, 6148, 6272]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52] [140])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52] [194])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52] [76, 196, 2688, 4162, 4164, 4256, 4736, 6208])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52] [642, 644, 672, 704, 2116, 2180, 2240, 4108, 4226, 4228, 4288, 6148, 6272])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [52] ([140] ++ [194] ++ [76, 196, 2688, 4162, 4164, 4256, 4736, 6208] ++ [642, 644, 672, 704, 2116, 2180, 2240, 4108, 4226, 4228, 4288, 6148, 6272])
    [0, 16, 0, 16, 0, 0, 16, 16, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 0, 0, 16, 16, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 16, 0, 16, 0, 1, 1, 1, 4, 4, 4, 0, 1, 2, 2, 2, 2, 1, 0, 16, 0, 0, 16, 16, 0, 0, 16, 16, 0, 0, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 16, 0, 0, 1, 4, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [52])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H1_R1
