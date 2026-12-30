import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [148, 580] [648, 1296, 2308, 2368, 4144, 4176, 4356, 4416])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [148, 580] [770, 1288, 2240, 2688, 2816, 4108, 4114, 4256, 4354, 4384, 4736, 6160, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [148, 580] [642, 776, 1282, 2320, 3328, 4232, 4368, 4864])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [148, 580] [784, 800, 1284, 2128, 4226, 4288, 4360, 5376, 6148, 6272])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [148] [580])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [148, 580] ([648, 1296, 2308, 2368, 4144, 4176, 4356, 4416] ++ [770, 1288, 2240, 2688, 2816, 4108, 4114, 4256, 4354, 4384, 4736, 6160, 6400] ++ [642, 776, 1282, 2320, 3328, 4232, 4368, 4864] ++ [784, 800, 1284, 2128, 4226, 4288, 4360, 5376, 6148, 6272])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [148, 580] ([648, 1296, 2308, 2368, 4144, 4176, 4356, 4416] ++ [770, 1288, 2240, 2688, 2816, 4108, 4114, 4256, 4354, 4384, 4736, 6160, 6400] ++ [642, 776, 1282, 2320, 3328, 4232, 4368, 4864] ++ [784, 800, 1284, 2128, 4226, 4288, 4360, 5376, 6148, 6272]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [148, 580] [648, 1296, 2308, 2368, 4144, 4176, 4356, 4416])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [148, 580] [770, 1288, 2240, 2688, 2816, 4108, 4114, 4256, 4354, 4384, 4736, 6160, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [148, 580] [642, 776, 1282, 2320, 3328, 4232, 4368, 4864])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [148, 580] [784, 800, 1284, 2128, 4226, 4288, 4360, 5376, 6148, 6272])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [148, 580] ([648, 1296, 2308, 2368, 4144, 4176, 4356, 4416] ++ [770, 1288, 2240, 2688, 2816, 4108, 4114, 4256, 4354, 4384, 4736, 6160, 6400] ++ [642, 776, 1282, 2320, 3328, 4232, 4368, 4864] ++ [784, 800, 1284, 2128, 4226, 4288, 4360, 5376, 6148, 6272])
    [0, 0, 12, 0, 0, 0, 0, 2, 2, 2, 2, 2, 12, 12, 12, 12, 12, 12, 0, 0, 0, 0, 12, 12, 0, 0, 0, 0, 0, 12, 0, 0, 12, 12, 12, 12, 0, 0, 0, 12, 0, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 12, 0, 0, 12, 12, 12, 12, 12, 12, 12, 0, 0, 0, 12, 0, 0, 12, 12] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [148, 580])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1
