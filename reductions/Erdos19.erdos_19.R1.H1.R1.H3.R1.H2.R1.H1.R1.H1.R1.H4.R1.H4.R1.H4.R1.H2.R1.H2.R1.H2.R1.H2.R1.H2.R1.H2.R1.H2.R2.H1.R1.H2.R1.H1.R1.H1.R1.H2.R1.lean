import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140, 208] [532, 2368])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140, 208] [580, 2068, 4164, 4354, 4356, 4616])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140, 208] [304, 784, 4672, 4864, 6148, 6208, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140, 208] [276, 772])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140, 208] [276, 304, 532, 580, 772, 784, 2068, 2368, 4164, 4354, 4356, 4616, 4672, 4864, 6148, 6208, 6656])).mpr
  intro m hm ht
  have hparts : ([276, 304, 532, 580, 772, 784, 2068, 2368, 4164, 4354, 4356, 4616, 4672, 4864, 6148, 6208, 6656] : List Nat).all (fun m => ([532, 2368] ++ [580, 2068, 4164, 4354, 4356, 4616] ++ [304, 784, 4672, 4864, 6148, 6208, 6656] ++ [276, 772]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 208] [532, 2368])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 208] [580, 2068, 4164, 4354, 4356, 4616])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 208] [304, 784, 4672, 4864, 6148, 6208, 6656])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140, 208] [276, 772])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
