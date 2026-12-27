import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [140, 584] [642, 1284, 2068, 2308, 3328, 4164, 4226, 4356, 4384, 6148, 6272])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [140, 584] [656, 770, 2240, 2320, 2368, 4288, 4368, 6160, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [140, 584] [800, 1282, 1288, 2192, 2816, 4114, 4116, 4240, 4360, 4416, 5376])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [140, 584] [772, 784, 1296, 2116, 2688, 4132, 4256, 4354, 4736, 4864])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [584])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [140, 584] ([642, 1284, 2068, 2308, 3328, 4164, 4226, 4356, 4384, 6148, 6272] ++ [656, 770, 2240, 2320, 2368, 4288, 4368, 6160, 6400] ++ [800, 1282, 1288, 2192, 2816, 4114, 4116, 4240, 4360, 4416, 5376] ++ [772, 784, 1296, 2116, 2688, 4132, 4256, 4354, 4736, 4864])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [140, 584] ([642, 1284, 2068, 2308, 3328, 4164, 4226, 4356, 4384, 6148, 6272] ++ [656, 770, 2240, 2320, 2368, 4288, 4368, 6160, 6400] ++ [800, 1282, 1288, 2192, 2816, 4114, 4116, 4240, 4360, 4416, 5376] ++ [772, 784, 1296, 2116, 2688, 4132, 4256, 4354, 4736, 4864]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 584] [642, 1284, 2068, 2308, 3328, 4164, 4226, 4356, 4384, 6148, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 584] [656, 770, 2240, 2320, 2368, 4288, 4368, 6160, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 584] [800, 1282, 1288, 2192, 2816, 4114, 4116, 4240, 4360, 4416, 5376])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 584] [772, 784, 1296, 2116, 2688, 4132, 4256, 4354, 4736, 4864])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [140, 584] ([642, 1284, 2068, 2308, 3328, 4164, 4226, 4356, 4384, 6148, 6272] ++ [656, 770, 2240, 2320, 2368, 4288, 4368, 6160, 6400] ++ [800, 1282, 1288, 2192, 2816, 4114, 4116, 4240, 4360, 4416, 5376] ++ [772, 784, 1296, 2116, 2688, 4132, 4256, 4354, 4736, 4864])
    [0, 0, 44, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 44, 44, 44, 44, 44, 0, 0, 0, 0, 44, 44, 0, 0, 44, 0, 0, 0, 0, 0, 44, 44, 0, 0, 44, 44, 44, 44, 0, 0, 0, 0, 44, 44, 0, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 44, 44, 44, 0, 0, 44, 44, 44, 44, 44, 44, 44, 0, 0, 0, 44, 0, 0, 44, 44] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [140, 584])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H4_R1_H2_R1
