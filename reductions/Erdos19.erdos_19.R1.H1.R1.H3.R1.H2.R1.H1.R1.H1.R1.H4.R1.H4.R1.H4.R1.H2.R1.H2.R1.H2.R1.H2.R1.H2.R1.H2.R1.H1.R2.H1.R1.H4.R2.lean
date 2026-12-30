import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2

def H1 : Prop := Classical.choose (cover_form_goal 0 5 [52] [76])
def H2 : Prop := Classical.choose (cover_form_goal 0 5 [52] [196])
def H3 : Prop := Classical.choose (cover_form_goal 0 5 [52] [644])
def H4 : Prop := Classical.choose (cover_form_goal 0 5 [52] [2114, 2308, 2368])

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1.H4 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [76, 196, 644, 2114, 2308, 2368])).mpr
  intro m hm ht
  have hm' : m ∈ ([76] ++ [196] ++ [644] ++ [2114, 2308, 2368] : List Nat) := hm
  simp only [List.mem_append,or_assoc] at hm'
  rcases hm' with h | h | h | h
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [76])).mp h1 m h ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [196])).mp h2 m h ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [644])).mp h3 m h ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [2114, 2308, 2368])).mp h4 m h ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2

/-! Erdős 19 degree-five star branch. -/
