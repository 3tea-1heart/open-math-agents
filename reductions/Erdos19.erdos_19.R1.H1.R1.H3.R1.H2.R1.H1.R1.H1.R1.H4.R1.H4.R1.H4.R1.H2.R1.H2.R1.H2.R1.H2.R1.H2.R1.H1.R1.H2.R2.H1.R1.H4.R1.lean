import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [140] [304, 2068, 2576, 4132, 4168, 4356, 4360, 4624, 6272])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [140] [580, 2128, 2192, 2240, 4162, 4226, 4610])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [140] [530, 592])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [140] [656, 704])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1.H4 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [140] [304, 530, 580, 592, 656, 704, 2068, 2128, 2192, 2240, 2576, 4132, 4162, 4168, 4226, 4356, 4360, 4610, 4624, 6272])).mpr
  intro m hm ht
  have hparts : ([304, 530, 580, 592, 656, 704, 2068, 2128, 2192, 2240, 2576, 4132, 4162, 4168, 4226, 4356, 4360, 4610, 4624, 6272] : List Nat).all (fun m => ([304, 2068, 2576, 4132, 4168, 4356, 4360, 4624, 6272] ++ [580, 2128, 2192, 2240, 4162, 4226, 4610] ++ [530, 592] ++ [656, 704]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140] [304, 2068, 2576, 4132, 4168, 4356, 4360, 4624, 6272])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140] [580, 2128, 2192, 2240, 4162, 4226, 4610])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140] [530, 592])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [140] [656, 704])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1_H4_R1
