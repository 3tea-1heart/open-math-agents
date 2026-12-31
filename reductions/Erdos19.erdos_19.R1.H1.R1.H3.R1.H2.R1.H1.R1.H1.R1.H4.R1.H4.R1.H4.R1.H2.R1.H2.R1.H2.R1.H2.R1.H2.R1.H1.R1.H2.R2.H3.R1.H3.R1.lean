import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H3_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [642] [784, 3328, 4116, 4240])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [642] [772, 1282, 2816, 4108, 4114, 4176, 6148, 6272])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [642] [776, 2068, 2128, 2320, 4354, 4356, 4360, 4368, 4864, 5376, 6160, 6400])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [642] [1284, 1288, 1296, 2180, 2192, 2308, 4144, 4228, 4232])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [] [642])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [642] ([784, 3328, 4116, 4240] ++ [772, 1282, 2816, 4108, 4114, 4176, 6148, 6272] ++ [776, 2068, 2128, 2320, 4354, 4356, 4360, 4368, 4864, 5376, 6160, 6400] ++ [1284, 1288, 1296, 2180, 2192, 2308, 4144, 4228, 4232])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [642] ([784, 3328, 4116, 4240] ++ [772, 1282, 2816, 4108, 4114, 4176, 6148, 6272] ++ [776, 2068, 2128, 2320, 4354, 4356, 4360, 4368, 4864, 5376, 6160, 6400] ++ [1284, 1288, 1296, 2180, 2192, 2308, 4144, 4228, 4232]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642] [784, 3328, 4116, 4240])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642] [772, 1282, 2816, 4108, 4114, 4176, 6148, 6272])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642] [776, 2068, 2128, 2320, 4354, 4356, 4360, 4368, 4864, 5376, 6160, 6400])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642] [1284, 1288, 1296, 2180, 2192, 2308, 4144, 4228, 4232])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [642] ([784, 3328, 4116, 4240] ++ [772, 1282, 2816, 4108, 4114, 4176, 6148, 6272] ++ [776, 2068, 2128, 2320, 4354, 4356, 4360, 4368, 4864, 5376, 6160, 6400] ++ [1284, 1288, 1296, 2180, 2192, 2308, 4144, 4228, 4232])
    [0, 0, 0, 8, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 0, 0, 0, 0, 8, 8, 0, 8, 0, 0, 0, 8, 0, 0, 8, 4, 4, 4, 0, 4, 4, 4, 4, 0, 0, 0, 0, 8, 0, 8, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 8, 8, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 8, 0, 0, 4, 4] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [642])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H3_R1_H3_R1
