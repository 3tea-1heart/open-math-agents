import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [140, 208] [548, 4162, 4354, 4624])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [140, 208] [580, 2688, 4116, 4144, 4616, 4736, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [140, 208] [274, 784])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [140, 208] [276, 800])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 3 [140, 208] [274, 276, 548, 580, 784, 800, 2688, 4116, 4144, 4162, 4354, 4616, 4624, 4736, 6656])).mpr
  intro m hm ht
  have hparts : ([274, 276, 548, 580, 784, 800, 2688, 4116, 4144, 4162, 4354, 4616, 4624, 4736, 6656] : List Nat).all (fun m => ([548, 4162, 4354, 4624] ++ [580, 2688, 4116, 4144, 4616, 4736, 6656] ++ [274, 784] ++ [276, 800]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 208] [548, 4162, 4354, 4624])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 208] [580, 2688, 4116, 4144, 4616, 4736, 6656])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 208] [274, 784])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 208] [276, 800])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R1
