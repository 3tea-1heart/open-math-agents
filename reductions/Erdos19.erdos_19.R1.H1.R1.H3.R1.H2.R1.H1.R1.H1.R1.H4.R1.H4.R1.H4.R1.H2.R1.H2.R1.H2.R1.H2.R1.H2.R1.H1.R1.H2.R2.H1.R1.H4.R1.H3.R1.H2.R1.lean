import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H3_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [140, 530] [776, 1284, 2116, 2320, 4116, 4226, 4288, 4356, 4864, 6400])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [140, 530] [704, 800, 1344, 2068, 2688, 3328, 4162, 4360, 4416, 5376])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [140, 530] [772, 1282, 2192, 2308, 2816, 4132, 4240, 4354, 4384, 6208])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [140, 530] [672, 832, 1312, 2240, 2368, 4164, 4256, 4368, 4736, 6148, 6272])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [530])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [140, 530] ([776, 1284, 2116, 2320, 4116, 4226, 4288, 4356, 4864, 6400] ++ [704, 800, 1344, 2068, 2688, 3328, 4162, 4360, 4416, 5376] ++ [772, 1282, 2192, 2308, 2816, 4132, 4240, 4354, 4384, 6208] ++ [672, 832, 1312, 2240, 2368, 4164, 4256, 4368, 4736, 6148, 6272])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [140, 530] ([776, 1284, 2116, 2320, 4116, 4226, 4288, 4356, 4864, 6400] ++ [704, 800, 1344, 2068, 2688, 3328, 4162, 4360, 4416, 5376] ++ [772, 1282, 2192, 2308, 2816, 4132, 4240, 4354, 4384, 6208] ++ [672, 832, 1312, 2240, 2368, 4164, 4256, 4368, 4736, 6148, 6272]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 530] [776, 1284, 2116, 2320, 4116, 4226, 4288, 4356, 4864, 6400])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 530] [704, 800, 1344, 2068, 2688, 3328, 4162, 4360, 4416, 5376])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 530] [772, 1282, 2192, 2308, 2816, 4132, 4240, 4354, 4384, 6208])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 530] [672, 832, 1312, 2240, 2368, 4164, 4256, 4368, 4736, 6148, 6272])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [140, 530] ([776, 1284, 2116, 2320, 4116, 4226, 4288, 4356, 4864, 6400] ++ [704, 800, 1344, 2068, 2688, 3328, 4162, 4360, 4416, 5376] ++ [772, 1282, 2192, 2308, 2816, 4132, 4240, 4354, 4384, 6208] ++ [672, 832, 1312, 2240, 2368, 4164, 4256, 4368, 4736, 6148, 6272])
    [12, 20, 20, 0, 0, 0, 0, 0, 0, 20, 14, 20, 20, 20, 20, 20, 20, 20, 20, 20, 0, 0, 20, 20, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 20, 20, 0, 0, 20, 20, 20, 20, 0, 0, 0, 20, 0, 0, 20, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 20, 20, 20, 0, 0, 20, 20, 20, 20, 20, 20, 20, 0, 0, 20, 0, 0, 0, 20, 20] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [140, 530])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1_H3_R1_H2_R1
