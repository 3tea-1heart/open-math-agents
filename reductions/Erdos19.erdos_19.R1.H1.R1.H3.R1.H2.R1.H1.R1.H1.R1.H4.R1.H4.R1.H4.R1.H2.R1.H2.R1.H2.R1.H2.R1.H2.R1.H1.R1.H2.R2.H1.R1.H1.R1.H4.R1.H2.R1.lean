import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [140, 548] [656, 1296, 2192, 2240, 4116, 4240, 4360, 4864, 6160])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [140, 548] [770, 1288, 2068, 2320, 2368, 3328, 4356, 4368, 6272])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [140, 548] [642, 776, 1282, 2128, 2688, 4114, 4256, 4288, 4384, 4736, 5376])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [140, 548] [784, 832, 1284, 2308, 2816, 4144, 4176, 4226, 4354, 4416, 6148, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [548])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [140, 548] ([656, 1296, 2192, 2240, 4116, 4240, 4360, 4864, 6160] ++ [770, 1288, 2068, 2320, 2368, 3328, 4356, 4368, 6272] ++ [642, 776, 1282, 2128, 2688, 4114, 4256, 4288, 4384, 4736, 5376] ++ [784, 832, 1284, 2308, 2816, 4144, 4176, 4226, 4354, 4416, 6148, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [140, 548] ([656, 1296, 2192, 2240, 4116, 4240, 4360, 4864, 6160] ++ [770, 1288, 2068, 2320, 2368, 3328, 4356, 4368, 6272] ++ [642, 776, 1282, 2128, 2688, 4114, 4256, 4288, 4384, 4736, 5376] ++ [784, 832, 1284, 2308, 2816, 4144, 4176, 4226, 4354, 4416, 6148, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 548] [656, 1296, 2192, 2240, 4116, 4240, 4360, 4864, 6160])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 548] [770, 1288, 2068, 2320, 2368, 3328, 4356, 4368, 6272])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 548] [642, 776, 1282, 2128, 2688, 4114, 4256, 4288, 4384, 4736, 5376])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 548] [784, 832, 1284, 2308, 2816, 4144, 4176, 4226, 4354, 4416, 6148, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [140, 548] ([656, 1296, 2192, 2240, 4116, 4240, 4360, 4864, 6160] ++ [770, 1288, 2068, 2320, 2368, 3328, 4356, 4368, 6272] ++ [642, 776, 1282, 2128, 2688, 4114, 4256, 4288, 4384, 4736, 5376] ++ [784, 832, 1284, 2308, 2816, 4144, 4176, 4226, 4354, 4416, 6148, 6400])
    [12, 12, 12, 0, 0, 12, 0, 0, 0, 0, 2, 2, 12, 12, 12, 12, 12, 12, 12, 12, 12, 0, 0, 0, 0, 12, 12, 0, 12, 0, 0, 0, 0, 0, 0, 12, 12, 0, 0, 12, 12, 12, 12, 0, 0, 0, 0, 12, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 12, 0, 0, 12, 12, 12, 12, 12, 12, 12, 0, 0, 0, 12, 0, 0, 12, 12] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [140, 548])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1
