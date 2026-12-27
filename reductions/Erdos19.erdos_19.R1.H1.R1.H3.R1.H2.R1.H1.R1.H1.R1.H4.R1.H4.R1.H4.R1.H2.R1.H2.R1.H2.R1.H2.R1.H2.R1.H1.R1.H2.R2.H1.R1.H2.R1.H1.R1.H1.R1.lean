import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [140, 208] [530])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [140, 208] [642, 2576, 4114, 4384, 4672])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [140, 208] [328, 2116, 2368, 2816, 4256, 4368, 6148, 6160, 6272])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [140, 208] [304, 770])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 3 [140, 208] [304, 328, 530, 642, 770, 2116, 2368, 2576, 2816, 4114, 4256, 4368, 4384, 4672, 6148, 6160, 6272])).mpr
  intro m hm ht
  have hparts : ([304, 328, 530, 642, 770, 2116, 2368, 2576, 2816, 4114, 4256, 4368, 4384, 4672, 6148, 6160, 6272] : List Nat).all (fun m => ([530] ++ [642, 2576, 4114, 4384, 4672] ++ [328, 2116, 2368, 2816, 4256, 4368, 6148, 6160, 6272] ++ [304, 770]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 208] [530])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 208] [642, 2576, 4114, 4384, 4672])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 208] [328, 2116, 2368, 2816, 4256, 4368, 6148, 6160, 6272])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 1 3 [140, 208] [304, 770])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
